#!/usr/bin/env python3
"""Offline QAOA on the full canonical directed-cut Ising Hamiltonian.

Exact light-cone expectations avoid full 25-qubit allocations during the
optimizer. Only the backward causal cone of each Z/ZZ term is simulated.
At p=2 the largest cone has 21 qubits. No cloud imports or network calls.
"""
from resource_guard import enforce_limits, write_json
GUARD = enforce_limits()

import argparse
from collections import Counter
import gc
import math
from pathlib import Path
import random
import time
from functools import lru_cache

import numpy as np
from scipy.optimize import minimize
from scipy.stats import norm
from qiskit import QuantumCircuit
from qiskit_aer import AerSimulator
from qiskit.quantum_info import SparsePauliOp

from ctl_qubo_183 import (build_window_ctl_graph, build_ising_terms,
                         evaluate_bitstring_energy, audit_hamiltonian, format_abs_config)

BASE = Path(__file__).resolve().parent
GRAPH = build_window_ctl_graph()
N, CONSTANT, FIELDS, COUPLINGS = build_ising_terms(GRAPH)
TERMS = [(c,(q,)) for q,c in sorted(FIELDS.items())] + [(c,e) for e,c in sorted(COUPLINGS.items())]


def qaoa_circuit(gammas, betas, measure=True):
    if len(gammas) != len(betas):
        raise ValueError('Angle vectors must have the same length')
    qc = QuantumCircuit(N)
    qc.h(range(N))
    for gamma,beta in zip(gammas,betas):
        for q,c in sorted(FIELDS.items()):
            qc.rz(2*gamma*c,q)
        for (a,b),c in sorted(COUPLINGS.items()):
            qc.rzz(2*gamma*c,a,b)
        qc.rx(2*beta,range(N))
    if measure:
        qc.measure_all()
    return qc


def safe_aer(method='matrix_product_state', noise_model=None, bond=64):
    if method not in ('matrix_product_state','statevector'):
        raise ValueError('Only bounded MPS or statevector trajectories are supported')
    options = dict(method=method,max_parallel_experiments=1,max_parallel_shots=1,
                   max_memory_mb=8192,max_parallel_threads=1,precision='double')
    if method == 'matrix_product_state':
        if not 1 <= bond <= 64:
            raise ValueError('MPS bond dimension must be <= 64')
        options.update(matrix_product_state_max_bond_dimension=bond,
                       matrix_product_state_truncation_threshold=1e-12,
                       mps_sample_measure_algorithm='mps_probabilities',mps_log_data=True)
    if noise_model is not None:
        options['noise_model'] = noise_model
    return AerSimulator(**options)


def p1_energy(angles):
    gamma,beta = angles
    c,s = math.cos(2*beta),math.sin(2*beta)
    adj = {i:{} for i in range(N)}
    for (a,b),v in COUPLINGS.items():
        adj[a][b] = v
        adj[b][a] = v
    result = CONSTANT
    for i,h in FIELDS.items():
        result += h*s*math.sin(2*gamma*h)*math.prod(math.cos(2*gamma*v) for v in adj[i].values())
    for (i,j),v in COUPLINGS.items():
        a = math.cos(2*gamma*FIELDS.get(i,0))*math.prod(math.cos(2*gamma*w) for k,w in adj[i].items() if k!=j)
        b = math.cos(2*gamma*FIELDS.get(j,0))*math.prod(math.cos(2*gamma*w) for k,w in adj[j].items() if k!=i)
        neighbors = (set(adj[i]) | set(adj[j])) - {i,j}
        diff = math.cos(2*gamma*(FIELDS.get(i,0)-FIELDS.get(j,0)))
        plus = math.cos(2*gamma*(FIELDS.get(i,0)+FIELDS.get(j,0)))
        for k in neighbors:
            diff *= math.cos(2*gamma*(adj[i].get(k,0)-adj[j].get(k,0)))
            plus *= math.cos(2*gamma*(adj[i].get(k,0)+adj[j].get(k,0)))
        result += v*(s*c*math.sin(2*gamma*v)*(a+b)+s*s*(diff-plus)/2)
    return result


class LightConeEnergy:
    def __init__(self,p):
        self.p = p
        adj = {i:set() for i in range(N)}
        for a,b in COUPLINGS:
            adj[a].add(b); adj[b].add(a)
        self.cones = []
        for coefficient,support in TERMS:
            supports = [set(support)]
            for _ in range(p):
                supports.append(supports[-1] | {j for i in supports[-1] for j in adj[i]})
            vertices = sorted(supports[-1])
            mapping = {v:i for i,v in enumerate(vertices)}
            size = 1 << len(vertices)
            indices = np.arange(size,dtype=np.uint32)
            signs = {v:(1-2*((indices>>mapping[v])&1).astype(np.int8)) for v in vertices}
            diagonals = []
            mixers = []
            for layer in range(p):
                active = supports[p-1-layer]
                diagonal = np.zeros(size,dtype=np.float64)
                for q,h in FIELDS.items():
                    if q in active:
                        diagonal += h*signs[q]
                for (a,b),j in COUPLINGS.items():
                    if a in active or b in active:
                        diagonal += j*signs[a]*signs[b]
                diagonals.append(diagonal)
                mixers.append([mapping[v] for v in sorted(active)])
            observable = signs[support[0]].copy()
            for q in support[1:]:
                observable *= signs[q]
            self.cones.append((coefficient,diagonals,mixers,observable))
        self.evaluations = 0

    def __call__(self,angles):
        p = self.p
        total = CONSTANT
        for coefficient,diagonals,mixers,observable in self.cones:
            vec = np.exp(-1j*angles[0]*diagonals[0])/math.sqrt(len(observable))
            for layer in range(p):
                if layer:
                    vec *= np.exp(-1j*angles[layer]*diagonals[layer])
                c = math.cos(angles[p+layer]); s = -1j*math.sin(angles[p+layer])
                for q in mixers[layer]:
                    a = vec.reshape(-1,2,1<<q)
                    low = a[:,0,:].copy()
                    high = a[:,1,:].copy()
                    a[:,0,:] = c*low+s*high
                    a[:,1,:] = s*low+c*high
            total += coefficient*float(np.dot(observable,vec.real**2+vec.imag**2))
        self.evaluations += 1
        return total


def energy(bits):
    return evaluate_bitstring_energy(GRAPH,bits)[0]


@lru_cache(maxsize=32768)
def polish(bits):
    """Strictly decreasing 1-flip descent, fixed index tie-breaking, no oracle."""
    value = int(bits,2)
    current = energy(bits)
    z=[1-2*((value>>q)&1) for q in range(N)]
    adjacency={q:[] for q in range(N)}
    for (a,b),c in COUPLINGS.items():
        adjacency[a].append((b,c));adjacency[b].append((a,c))
    while True:
        candidates=[(-2*z[q]*(FIELDS.get(q,0)+sum(c*z[j] for j,c in adjacency[q])),q) for q in range(N)]
        delta,q=min(candidates)
        if delta>=0:
            break
        value ^= 1<<q
        z[q] *= -1
        current += int(delta)
    final = format(value,f'0{N}b')
    assert current==energy(final)
    return final,current


def uniform_moments():
    return CONSTANT, sum(c*c for c,_ in TERMS)


def summarize_counts(counts, top=100):
    counts = {b.replace(' ',''):int(n) for b,n in counts.items()}
    shots = sum(counts.values())
    values = [(energy(b),b,n) for b,n in counts.items()]
    all_polished=Counter()
    for e,b,n in values:
        _,after=polish(b)
        all_polished[after]+=n
    mean = sum(e*n for e,b,n in values)/shots
    var = max(0,sum(e*e*n for e,b,n in values)/shots-mean*mean)
    mu0,var0 = uniform_moments()
    z = (mu0-mean)/math.sqrt((var+var0)/shots)
    def quantile(q):
        target = math.ceil(shots*q)
        count = 0
        for e,b,n in sorted(values):
            count += n
            if count >= target:
                return e
    # Top 100 observations with multiplicity, ranked only by raw energy.
    remaining = min(top,shots)
    polished = Counter()
    exact_edges = audit_hamiltonian()['cut_edges']
    recovered = 0
    for e,b,n in sorted(values):
        k = min(n,remaining)
        final,after = polish(b)
        polished[after] += k
        _,edges = evaluate_bitstring_energy(GRAPH,final)
        if after == 1 and [list(e) for e in edges] == exact_edges:
            recovered += k
        remaining -= k
        if not remaining:
            break
    return {'shots':shots,'mean_energy':mean,'std_energy':math.sqrt(var),'minimum_energy':min(e for e,b,n in values),
            'quantile_01':quantile(.01),'quantile_05':quantile(.05),
            'uniform_exact_mean':mu0,'uniform_exact_variance':var0,
            'z_vs_independent_uniform_equal_shots':z,'normal_one_sided_p':float(norm.sf(z)),
            'hybrid_top_samples':min(top,shots),'hybrid_optimum_hits':polished[1],
            'hybrid_optimum_rate':polished[1]/min(top,shots),
            'all_samples_polished_optimum_rate':all_polished[1]/shots,
            'all_samples_polished_optimum_hits':all_polished[1],
            'hybrid_best_energy':min(polished),'cegar_cut_recovery_hits':recovered,
            'energy_histogram':dict(sorted(Counter({e:sum(n for ee,b,n in values if ee==e) for e,_,_ in values}).items()))}


def ideal_counts(gammas,betas,shots,seed):
    qc = qaoa_circuit(gammas,betas)
    # Aer supports the explicit rzz/rx gates without a routing stage.
    result = safe_aer().run(qc,shots=shots,seed_simulator=seed).result()
    return result.get_counts(),result.results[0].metadata


def optimize(restarts=10,max_evals=90):
    rng = np.random.default_rng(183)
    log = {}
    winners = {}
    p1_starts = [(g,b) for g in np.linspace(-math.pi,math.pi,9) for b in np.linspace(-math.pi/2,math.pi/2,9)]
    grid = min(p1_starts,key=p1_energy)
    starts = [np.array(grid)] + [rng.uniform([-math.pi,-math.pi/2],[math.pi,math.pi/2]) for _ in range(restarts)]
    results=[]
    for i,start in enumerate(starts):
        result = minimize(p1_energy,start,method='Nelder-Mead',options={'maxfev':350,'xatol':1e-7,'fatol':1e-9})
        results.append({'start':start.tolist(),'angles':result.x.tolist(),'energy':float(result.fun),'nfev':int(result.nfev),'converged':bool(result.success)})
        gc.collect()
    best = min(results,key=lambda r:r['energy'])
    winners['1'] = {'gammas':best['angles'][:1],'betas':best['angles'][1:],'exact_expectation':best['energy']}
    log['1'] = {'random_restarts':restarts,'grid_points':len(p1_starts),'starts':results}
    print('p=1 optimized',winners['1'],flush=True)
    cone = LightConeEnergy(1)
    for angles in ([0.2,0.3],[-0.7,0.4],best['angles']):
        assert abs(cone(angles)-p1_energy(angles)) < 1e-10
    del cone
    gc.collect()
    cone = LightConeEnergy(2)
    g,b = best['angles']
    # Analytical embedding of the p=1 winner is an exact p=2 initial point.
    starts = [np.array([g,0,b,0])] + [rng.uniform([-math.pi,-math.pi,-math.pi/2,-math.pi/2],[math.pi,math.pi,math.pi/2,math.pi/2]) for _ in range(restarts)]
    assert abs(cone(starts[0])-best['energy']) < 1e-9
    results=[]
    checkpoint=Path('/tmp/bb183-optimization-checkpoint.json')
    if checkpoint.exists():
        previous=__import__('json').loads(checkpoint.read_text())
        if previous.get('p1')==winners['1']:
            for i,row in enumerate(previous.get('p2_starts',[])):
                if i>=len(starts) or row['nfev']>max_evals or not np.allclose(row['start'],starts[i],rtol=0,atol=1e-14):
                    raise ValueError('Checkpoint does not match this optimization')
                assert abs(cone(row['angles'])-row['energy'])<1e-9
                results.append(row)
            print(f'Resumed {len(results)} independently re-evaluated starts',flush=True)
    for i,start in enumerate(starts):
        if i<len(results):
            continue
        before = time.monotonic()
        result = minimize(cone,start,method='COBYLA',options={'maxiter':max_evals,'rhobeg':0.35,'tol':1e-5})
        results.append({'start':start.tolist(),'angles':result.x.tolist(),'energy':float(result.fun),'nfev':int(result.nfev),'converged':bool(result.success)})
        print(f'p=2 start {i}/{restarts}: E={result.fun:.8f}, evals={result.nfev}, seconds={time.monotonic()-before:.1f}',flush=True)
        # Resumable bounded checkpoint; never use this file as launch evidence.
        write_json('/tmp/bb183-optimization-checkpoint.json',{'p1':winners['1'],'p2_starts':results})
        gc.collect()
    best = min(results,key=lambda r:r['energy'])
    winners['2'] = {'gammas':best['angles'][:2],'betas':best['angles'][2:],'exact_expectation':best['energy']}
    log['2'] = {'random_restarts':restarts,'analytical_initialization':'p1 embedding','starts':results,'expectation_method':'exact backward causal cones','max_cone_qubits':21}
    del cone
    gc.collect()
    return winners,log


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--restarts',type=int,default=10)
    p.add_argument('--max-evals',type=int,default=90)
    p.add_argument('--shots',type=int,default=4096)
    p.add_argument('--out',default=str(BASE/'evidence/optimization.json'))
    args=p.parse_args()
    if args.restarts<10 or args.shots<4096:
        p.error('At least 10 random restarts and 4096 evaluation shots are required')
    winners,log=optimize(args.restarts,args.max_evals)
    rng=random.Random(183)
    random_counts=Counter(format(rng.getrandbits(N),f'0{N}b') for _ in range(args.shots))
    evaluation={'random_uniform':summarize_counts(random_counts)}
    for depth,angles in winners.items():
        counts,metadata=ideal_counts(angles['gammas'],angles['betas'],args.shots,183+int(depth))
        evaluation[depth]=summarize_counts(counts)
        print('ideal samples',depth,evaluation[depth],flush=True)
        gc.collect()
    data={'epistemic_status':'OBSERVATION','canonical_qubits':N,'winners':winners,'optimization':log,
          'evaluation':evaluation,'resources':GUARD.report()}
    write_json(args.out,data)


if __name__=='__main__':
    main()
