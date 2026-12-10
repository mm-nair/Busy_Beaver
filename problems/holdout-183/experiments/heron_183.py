#!/usr/bin/env python3
"""Authentic Torino patch, routed-circuit audit, noise sweep, and timing model."""
from resource_guard import enforce_limits, write_json
GUARD = enforce_limits()

import argparse
from collections import Counter, deque
import copy
import gc
import hashlib
import json
import math
from pathlib import Path
import time
from functools import lru_cache

import numpy as np
from scipy.stats import norm
from qiskit import QuantumCircuit, qasm2
from qiskit.quantum_info import SparsePauliOp
from qiskit.circuit import Measure, Delay, Parameter
from qiskit.circuit.library import IGate, RZGate, SXGate, XGate, YGate, CZGate
from qiskit.transpiler import Target, InstructionProperties, PassManager, InstructionDurations
from qiskit.transpiler.passes import ALAPScheduleAnalysis, PadDynamicalDecoupling, BasisTranslator
from qiskit.transpiler.preset_passmanagers import generate_preset_pass_manager
from qiskit.circuit.equivalence_library import SessionEquivalenceLibrary
from qiskit_aer.noise import NoiseModel, depolarizing_error, ReadoutError, thermal_relaxation_error, RelaxationNoisePass
from qiskit_ibm_runtime.fake_provider import FakeTorino

from qaoa_183_local import (BASE, N, qaoa_circuit, safe_aer, summarize_counts,
                            uniform_moments, LightConeEnergy, CONSTANT, FIELDS, COUPLINGS)

NOISE = {
 'ideal':{'cz_err':0.,'sq_err':0.,'readout_err':0.,'t1_seconds':None,'t2_seconds':None},
 'nominal':{'cz_err':.0025,'sq_err':.0003,'readout_err':.015,'t1_seconds':250e-6,'t2_seconds':150e-6},
 'pessimistic':{'cz_err':.005,'sq_err':.0006,'readout_err':.025,'t1_seconds':150e-6,'t2_seconds':100e-6}}
BASIS = ['cz','id','rz','sx','x']


def digest_bytes(data):
    return hashlib.sha256(data).hexdigest()


def choose_patch(backend):
    """Connected 25-qubit induced hardware patch chosen without quantum samples."""
    edges = backend.coupling_map.get_edges()
    adj = {i:set() for i in range(backend.num_qubits)}
    for a,b in edges:
        adj[a].add(b); adj[b].add(a)
    choices=[]
    for root in adj:
        seen={root}; queue=deque([root]); order=[]
        while queue and len(order)<N:
            u=queue.popleft(); order.append(u)
            for v in sorted(adj[u],key=lambda q:(-len(adj[q]),q)):
                if v not in seen:
                    seen.add(v); queue.append(v)
        subset=set(order)
        count=sum(a in subset and b in subset for a,b in edges)//2
        choices.append((-count,tuple(sorted(subset))))
    return list(min(choices)[1])


def torino_patch(physical=None):
    b=FakeTorino()  # File-backed snapshot: never refresh or connect to IBM.
    physical=physical or choose_patch(b)
    mapping={old:new for new,old in enumerate(physical)}
    constraints=b.target.timing_constraints()
    target=Target(description='Induced FakeTorino Heron hardware patch',num_qubits=len(physical),dt=b.dt,
                  granularity=constraints.granularity,min_length=constraints.min_length,
                  pulse_alignment=constraints.pulse_alignment,acquire_alignment=constraints.acquire_alignment)
    gates={'id':IGate(),'rz':RZGate(Parameter('theta')),'sx':SXGate(),'x':XGate(),'cz':CZGate(),'measure':Measure()}
    for name,gate in gates.items():
        props={tuple(mapping[q] for q in qs):copy.copy(prop) for qs,prop in b.target[name].items() if qs is not None and all(q in mapping for q in qs)}
        target.add_instruction(gate,props)
    target.add_instruction(Delay(Parameter('t')), {(q,):None for q in range(len(physical))})
    snapshot={'source':'qiskit_ibm_runtime.fake_provider.FakeTorino','backend':'ibm_torino',
              'snapshot_date':b.properties().last_update_date.isoformat(),'hardware_qubits':b.num_qubits,
              'physical_qubits':physical,'physical_edges':sorted([a,b] for a,b in b.coupling_map.get_edges() if a in mapping and b in mapping),
              'basis_gates':BASIS,'dt_seconds':b.dt,
              'rep_delay_seconds':b.configuration().default_rep_delay,
              'calibration_is_current':False}
    snapshot['topology_sha256']=digest_bytes(json.dumps(snapshot['physical_edges']).encode())
    return b,target,snapshot


def circuit_metrics(circuit):
    active={circuit.find_bit(q).index for inst in circuit.data if inst.operation.name not in ('barrier','delay') for q in inst.qubits}
    return {'cz_count':int(circuit.count_ops().get('cz',0)),
            'cz_depth':int(circuit.depth(filter_function=lambda x:x.operation.name=='cz')),
            'total_depth':int(circuit.depth()),'active_qubits':len(active),
            'operation_counts':{str(k):int(v) for k,v in circuit.count_ops().items()}}


def validate_isa(qc,target):
    for inst in qc.data:
        name=inst.operation.name
        if name=='barrier':continue
        qs=tuple(qc.find_bit(q).index for q in inst.qubits)
        if not target.instruction_supported(operation_name=name,qargs=qs):
            raise ValueError(f'Non-native operation {name}{qs}')
    assert qc.num_qubits == N and qc.num_clbits == N
    measured=[qc.find_bit(i.clbits[0]).index for i in qc.data if i.operation.name=='measure']
    assert sorted(measured)==list(range(N))


def route_depth(depth,angles,target):
    qc=qaoa_circuit(angles['gammas'],angles['betas'])
    pre=generate_preset_pass_manager(optimization_level=3,basis_gates=BASIS,seed_transpiler=183).run(qc)
    baseline=circuit_metrics(pre)
    rows=[]
    winner=None
    for seed in range(20):
        isa=generate_preset_pass_manager(optimization_level=3,target=target,seed_transpiler=seed).run(qc)
        validate_isa(isa,target)
        row={'seed':seed,**circuit_metrics(isa)}
        row['cz_overhead_vs_prerouting']=row['cz_count']-baseline['cz_count']
        row['swap_equivalent_overhead']=row['cz_overhead_vs_prerouting']/3
        # The optimizer may also cancel gates: this is an equivalent overhead,
        # not an assertion that the final circuit contains literal SWAP gates.
        rows.append(row)
        key=(row['cz_count'],row['cz_depth'],row['total_depth'],seed)
        if winner is None or key<winner[0]:
            winner=(key,isa,row)
        gc.collect()
    _,isa,row=winner
    path=BASE/'evidence'/f'heron_p{depth}.qasm'
    data=qasm2.dumps(isa).encode()
    path.write_bytes(data)
    return isa,{'depth':depth,'seed_sweep':rows,'winner':row,'prerouting':baseline,
                'qasm':str(path.relative_to(BASE)),'qasm_sha256':digest_bytes(data)}


def xy4_schedule(isa,target):
    durations=target.durations()
    # Y has the same physical pulse duration as X; rz phases are virtual.
    durations.update([('y',[q],target['x'][(q,)].duration,'s') for q in range(N)])
    pm=PassManager([ALAPScheduleAnalysis(durations),
                    PadDynamicalDecoupling(durations, [XGate(),YGate(),XGate(),YGate()],
                         pulse_alignment=target.pulse_alignment,skip_reset_qubits=True)])
    padded=pm.run(isa)
    translated=PassManager([BasisTranslator(SessionEquivalenceLibrary,BASIS+['measure','delay'])]).run(padded)
    return translated


def pauli_twirled(isa,rng):
    """Exact CZ Pauli conjugation and randomized measurement with output mask."""
    qc=QuantumCircuit(isa.num_qubits,isa.num_clbits)
    qc.global_phase=isa.global_phase
    mask=0
    def apply(x,z,q):
        if x:qc.x(q)
        if z:qc.rz(math.pi,q)
    for inst in isa.data:
        name=inst.operation.name
        qs=[isa.find_bit(q).index for q in inst.qubits]
        cs=[isa.find_bit(c).index for c in inst.clbits]
        if name=='cz':
            xa,za,xb,zb=[int(x) for x in rng.integers(0,2,size=4)]
            apply(xa,za,qs[0]);apply(xb,zb,qs[1])
            qc.cz(*qs)
            apply(xa,za^xb,qs[0]);apply(xb,zb^xa,qs[1])
        elif name=='measure':
            flip=int(rng.integers(2))
            if flip:
                qc.x(qs[0]);mask ^= 1<<cs[0]
            qc.measure(qs[0],cs[0])
        else:
            qc.append(inst.operation,qs,cs)
    return qc,mask


def noise_model(kind,target):
    parameters=NOISE[kind]
    if kind=='ideal':return None
    model=NoiseModel()
    durations={name:max(prop.duration or 0 for prop in target[name].values() if prop is not None) for name in ('x','sx','id','cz')}
    t1,t2=parameters['t1_seconds'],parameters['t2_seconds']
    for name in ('x','sx','id'):
        # Convert average infidelity into the depolarizing channel parameter.
        err=depolarizing_error(2*parameters['sq_err'],1).compose(thermal_relaxation_error(t1,t2,durations[name]))
        model.add_all_qubit_quantum_error(err,[name])
    thermal=thermal_relaxation_error(t1,t2,durations['cz']).tensor(thermal_relaxation_error(t1,t2,durations['cz']))
    model.add_all_qubit_quantum_error(depolarizing_error(4*parameters['cz_err']/3,2).compose(thermal),['cz'])
    e=parameters['readout_err']
    model.add_all_qubit_readout_error(ReadoutError([[1-e,e],[e,1-e]]))
    return model


def readout_model(kind):
    if kind=='ideal':return None
    model=NoiseModel()
    e=NOISE[kind]['readout_err']
    model.add_all_qubit_readout_error(ReadoutError([[1-e,e],[e,1-e]]))
    return model


def channel_choices(error):
    """Exact SDK mixture as cumulative probabilities and primitive faults."""
    choices=[]
    for circuit in error.circuits:
        operations=[]
        for inst in circuit.data:
            if inst.operation.name not in ('id','x','y','z','pauli','reset'):
                raise ValueError('Noise channel has no supported discrete unravelling')
            operations.append((inst.operation,tuple(circuit.find_bit(q).index for q in inst.qubits)))
        choices.append(operations)
    cdf=np.cumsum(error.probabilities)
    assert abs(cdf[-1]-1)<1e-12
    cdf[-1]=1.
    return cdf,choices


@lru_cache(maxsize=4096)
def thermal_choices(t1,t2,duration):
    return channel_choices(thermal_relaxation_error(t1,t2,duration))


def presample_noise(circuit,kind,target,rng,channels=None):
    """Sample the exact discrete noise mixture; keep quantum resets in Aer.

    Noise fault operators themselves receive no further physical gate error.
    This avoids compiling hundreds of generic quantum-channel UUIDs per shot.
    """
    if kind=='ideal':return circuit
    if channels is None:
        channels={name:channel_choices(error) for name,error in noise_model(kind,target)._default_quantum_errors.items()}
    out=QuantumCircuit(circuit.num_qubits,circuit.num_clbits)
    out.global_phase=circuit.global_phase
    param=NOISE[kind]
    for inst in circuit.data:
        qs=[circuit.find_bit(q).index for q in inst.qubits]
        cs=[circuit.find_bit(c).index for c in inst.clbits]
        out.append(inst.operation,qs,cs)
        choices=channels.get(inst.operation.name)
        if inst.operation.name=='delay':
            unit=inst.operation.unit
            factors={'dt':target.dt,'s':1.,'ms':1e-3,'us':1e-6,'ns':1e-9,'ps':1e-12}
            duration=float(inst.operation.duration)*factors[unit]
            choices=thermal_choices(param['t1_seconds'],param['t2_seconds'],duration)
        if choices is not None:
            cdf,alternatives=choices
            selected=alternatives[int(np.searchsorted(cdf,rng.random(),side='right'))]
            for fault,relative in selected:
                if fault.name!='id':
                    out.append(fault,[qs[i] for i in relative])
    return out


def run_routed(isa,target,kind,shots,seed=183,bond=64,randomizations=32,trajectories=128):
    """Sequential randomizations, sequential noisy trajectories, no shot copies."""
    if shots<1 or shots%randomizations:
        raise ValueError('shots must be a positive multiple of randomizations')
    if trajectories:
        return run_trajectory_ensemble(isa,target,kind,shots,seed,bond,trajectories)
    rng=np.random.default_rng(seed)
    backend=safe_aer(noise_model=noise_model(kind,target),bond=bond)
    counts=Counter()
    max_truncation=0.
    observed_bonds=[]
    peak_operations={}
    begin=time.monotonic()
    for k in range(randomizations):
        twirled,mask=pauli_twirled(isa,rng)
        scheduled=xy4_schedule(twirled,target)
        peak_operations=circuit_metrics(scheduled)
        if kind!='ideal':
            parameters=NOISE[kind]
            relaxation=RelaxationNoisePass([parameters['t1_seconds']]*N,[parameters['t2_seconds']]*N,dt=target.dt,op_types=[Delay])
            scheduled=PassManager(relaxation).run(scheduled)
        result=backend.run(scheduled,shots=shots//randomizations,seed_simulator=seed+1000+k).result()
        if not result.success:raise RuntimeError(str(result))
        for bits,n in result.get_counts().items():
            counts[format(int(bits.replace(' ',''),2)^mask,f'0{N}b')]+=int(n)
        meta=result.results[0].metadata
        # Keep bounded diagnostic text, not a complete gate-by-gate MPS trace.
        text=str(meta.get('MPS_log_data',''))
        import re
        weights=[float(x) for x in re.findall(r'discarded_value[=:] ?([\deE.+-]+)',text)]
        max_truncation=max(max_truncation,max(weights,default=0))
        del result,scheduled,twirled
        gc.collect()
    return dict(counts),{'method':'matrix_product_state','bond_cap':bond,'randomizations':randomizations,
                         'shots_per_randomization':shots//randomizations,'seed':seed,
                         'xy4':True,'gate_twirling':True,'measurement_twirling':True,
                         'noise_parameters':NOISE[kind],
                         'maximum_reported_discarded_weight':max_truncation,
                         'mps_is_approximate':True,'last_suppressed_circuit_metrics':peak_operations,
                         'elapsed_seconds':time.monotonic()-begin}


def run_trajectory_ensemble(isa,target,kind,shots,seed,bond,trajectories):
    """Conditional measurement sampling with independent noisy pure trajectories.

    Reusing a trajectory induces correlations. Inference uses the variance of
    independent trajectory means, NEVER shots as the effective noise sample size.
    This is a Monte Carlo integration of the noisy channel, not iid QPU shots.
    """
    if kind=='ideal':
        begin=time.monotonic()
        twirled,mask=pauli_twirled(isa,np.random.default_rng(seed))
        scheduled=xy4_schedule(twirled,target)
        result=safe_aer(bond=bond).run(scheduled,shots=shots,seed_simulator=seed+1000).result()
        if not result.success:raise RuntimeError(str(result))
        counts={format(int(b,2)^mask,f'0{N}b'):int(n) for b,n in result.get_counts().items()}
        stats=summarize_counts(counts)
        se=stats['std_energy']/math.sqrt(shots)
        return counts,{'method':'matrix_product_state','bond_cap':bond,'noise_parameters':NOISE[kind],
            'xy4':True,'gate_twirling':True,'measurement_twirling':True,'independent_noise_trajectories':0,
            'iid_ideal_draws':True,'measurement_draws':shots,'cluster_standard_error':se,
            'cluster_robust_z_vs_uniform':stats['z_vs_independent_uniform_equal_shots'],
            'mps_is_approximate':True,'seed':seed,'elapsed_seconds':time.monotonic()-begin}
    trajectories=min(trajectories,shots)
    if shots%trajectories:
        raise ValueError('shots must be divisible by independent trajectories')
    conditional_shots=shots//trajectories
    rng=np.random.default_rng(seed)
    backend=safe_aer(bond=bond)
    measure_backend=safe_aer(noise_model=readout_model(kind),bond=bond)
    measure_backend.set_options(mps_sample_measure_algorithm='mps_apply_measure')
    counts=Counter()
    cluster_means=[]
    max_discarded=0.
    version='v2' if kind=='ideal' else 'presampled-v1'
    checkpoint_key=digest_bytes((qasm2.dumps(isa)+json.dumps(NOISE[kind],sort_keys=True)+f':{version}:{shots}:{seed}:{bond}:{trajectories}').encode())
    checkpoint_path=Path('/tmp')/f'bb183-trajectories-{checkpoint_key}.json'
    previous=json.loads(checkpoint_path.read_text()) if checkpoint_path.exists() else {}
    start_index=int(previous.get('completed',0))
    if start_index:
        counts.update(previous['counts'])
        cluster_means.extend(previous['cluster_means'])
        max_discarded=previous['max_discarded']
        # Preserve the exact RNG stream from completed Pauli randomizations.
        for _ in range(start_index):pauli_twirled(isa,rng)
    begin=time.monotonic()
    channels=None if kind=='ideal' else {name:channel_choices(error) for name,error in noise_model(kind,target)._default_quantum_errors.items()}
    for k in range(start_index,trajectories):
        twirled,mask=pauli_twirled(isa,rng)
        scheduled=xy4_schedule(twirled,target).remove_final_measurements(inplace=False)
        if kind!='ideal':
            scheduled=presample_noise(scheduled,kind,target,np.random.default_rng(seed+1000+k),channels)
        scheduled.save_matrix_product_state(label='trajectory')
        result=backend.run(scheduled,shots=1,seed_simulator=seed+1000+k).result()
        if not result.success:raise RuntimeError(str(result))
        state=result.data()['trajectory']
        measurement=QuantumCircuit(N,N)
        measurement.set_matrix_product_state(state)
        for inst in twirled.data:
            if inst.operation.name=='measure':
                measurement.measure(twirled.find_bit(inst.qubits[0]).index,
                                    twirled.find_bit(inst.clbits[0]).index)
        measured=measure_backend.run(measurement,shots=conditional_shots,seed_simulator=seed+20000+k).result()
        group={format(int(b,2)^mask,f'0{N}b'):int(n) for b,n in measured.get_counts().items()}
        counts.update(group)
        from qaoa_183_local import energy
        cluster_means.append(sum(energy(b)*n for b,n in group.items())/conditional_shots)
        import re
        text=str(result.results[0].metadata.get('MPS_log_data',''))
        weights=[float(x) for x in re.findall(r'discarded_value[=:] ?([\deE.+-]+)',text)]
        max_discarded=max(max_discarded,max(weights,default=0))
        del result,measured,measurement,scheduled,twirled,state
        gc.collect()
        if (k+1)%32==0:
            print(f'{kind}: {k+1}/{trajectories} independent trajectories, {time.monotonic()-begin:.1f}s',flush=True)
        if (k+1)%16==0:
            write_json(checkpoint_path,{'completed':k+1,'counts':dict(counts),'cluster_means':cluster_means,'max_discarded':max_discarded})
    mu0,var0=uniform_moments()
    cluster_se=float(np.std(cluster_means,ddof=1)/math.sqrt(trajectories))
    mean=float(np.mean(cluster_means))
    z=(mu0-mean)/math.sqrt(cluster_se**2+var0/shots)
    return dict(counts),{'method':'matrix_product_state','bond_cap':bond,
         'noise_parameters':NOISE[kind],'xy4':True,'gate_twirling':True,'measurement_twirling':True,
         'independent_noise_trajectories':trajectories,'conditional_measurements_per_trajectory':conditional_shots,
         'measurement_draws':shots,'iid_qpu_shots':False,'cluster_means':cluster_means,
         'cluster_standard_error':cluster_se,'cluster_robust_z_vs_uniform':z,
         'cluster_degrees_of_freedom':trajectories-1,
         'maximum_reported_discarded_weight':max_discarded,'mps_is_approximate':True,
         'seed':seed,'noise_unravelling':'exact discrete SDK mixture with quantum reset trajectories',
         'resumed_trajectories':start_index,
         'elapsed_seconds':time.monotonic()-begin}


def exact_isa_expectation(isa,target):
    """Independent full statevector audit of routing, classical wiring and XY4."""
    twirled,mask=pauli_twirled(isa,np.random.default_rng(183))
    logical_to_wire={twirled.find_bit(inst.clbits[0]).index:twirled.find_bit(inst.qubits[0]).index
                     for inst in twirled.data if inst.operation.name=='measure'}
    terms=[('I',[0],CONSTANT)]
    for q,c in FIELDS.items():
        terms.append(('Z',[logical_to_wire[q]],c*(-1 if (mask>>q)&1 else 1)))
    for (a,b),c in COUPLINGS.items():
        terms.append(('ZZ',[logical_to_wire[a],logical_to_wire[b]],c*(-1 if ((mask>>a)^(mask>>b))&1 else 1)))
    observable=SparsePauliOp.from_sparse_list(terms,num_qubits=N)
    qc=xy4_schedule(twirled,target).remove_final_measurements(inplace=False)
    qc.save_expectation_value(observable,range(N),label='energy')
    result=safe_aer(method='statevector').run(qc,shots=1,seed_simulator=183).result()
    if not result.success:raise RuntimeError(str(result))
    return float(result.data()['energy'])


def timing_estimate(isa,target,shots,randomizations=32):
    # Freeze a representative randomized circuit so DD and twirl gates count.
    twirled,_=pauli_twirled(isa,np.random.default_rng(183))
    padded=xy4_schedule(twirled,target)
    duration=float(padded.estimate_duration(target,unit='s'))
    rep_delay=.00025
    b=FakeTorino()
    reset=max(prop.duration or 0 for prop in b.target['reset'].values())
    seconds=2+(duration+rep_delay+reset)*shots
    return {'estimated_qpu_seconds':seconds,'circuit_seconds_including_xy4_and_twirling':duration,
            'rep_delay_seconds':rep_delay,'reset_seconds':reset,'fixed_subjob_overhead_seconds':2.,
            'executions':shots,'twirling_randomizations':randomizations,
            'shots_not_multiplied_by_randomizations':True,
            'model':'2 + shots * (scheduled circuit + reset + rep_delay)',
            'estimate_only':True,'billing_exact':False,'dollar_cost':None,
            'limitations':'Snapshot durations; service subjobs, current calibration and account rate unavailable offline.',
            'source':'https://quantum.cloud.ibm.com/docs/en/ibm-quantum-compute/estimate-job-run-time'}


def shot_power(stats):
    _,var0=uniform_moments()
    variance=stats['std_energy']**2
    gap=stats['uniform_exact_mean']-stats['mean_energy']
    return [{ 'shots':shots,'projected_z':gap/math.sqrt((variance+var0)/shots),
              'approx_normal_one_sided_p':float(norm.sf(gap/math.sqrt((variance+var0)/shots))),
              'approx_normal_log_p':float(norm.logsf(gap/math.sqrt((variance+var0)/shots))),
              'approx_power_at_5sigma':float(norm.cdf(gap/math.sqrt((variance+var0)/shots)-5)),
              'projection_from_pilot_not_exact_distribution':True} for shots in (1024,2048,4096)]


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--optimization',default=str(BASE/'evidence/optimization.json'))
    p.add_argument('--shots',type=int,default=4096)
    p.add_argument('--pilot-shots',type=int,default=0)
    p.add_argument('--trajectories',type=int,default=128)
    args=p.parse_args()
    opt=json.loads(Path(args.optimization).read_text())
    b,target,snapshot=torino_patch()
    report={'epistemic_status':'OBSERVATION','backend_snapshot':snapshot,'noise_models':NOISE,'depths':{}}
    circuits={}
    for depth in ('1','2'):
        isa,route=route_depth(depth,opt['winners'][depth],target)
        circuits[depth]=isa
        print('routing',depth,route['winner'],flush=True)
        exact=exact_isa_expectation(isa,target)
        expected=opt['winners'][depth]['exact_expectation']
        if abs(exact-expected)>1e-8:
            raise ValueError(f'Routed/twirled/XY4 energy mismatch: {exact} vs {expected}')
        report['depths'][depth]={'routing':route,'noise':{},
             'exact_statevector_audit':{'energy':exact,'causal_cone_energy':expected,'absolute_error':abs(exact-expected),
                 'full_canonical_qubits':N,'includes_xy4_and_twirling':True}}
    for depth in ('1','2'):
        for k,kind in enumerate(NOISE):
            shots=args.pilot_shots or args.shots
            counts,metadata=run_routed(circuits[depth],target,kind,shots,seed=18300+int(depth)*100+k,trajectories=args.trajectories)
            stats=summarize_counts(counts)
            report['depths'][depth]['noise'][kind]={'statistics':stats,'simulation':metadata}
            print('simulation',depth,kind,stats,metadata['elapsed_seconds'],flush=True)
            report['resources']=GUARD.report()
            write_json(BASE/'evidence/heron.json',report)
            gc.collect()
    candidates=[]
    for depth,row in report['depths'].items():
        ideal=row['noise']['ideal']
        difference=abs(ideal['statistics']['mean_energy']-opt['winners'][depth]['exact_expectation'])
        tolerance=max(.15,6*ideal['simulation']['cluster_standard_error'])
        route=row['routing']['winner']
        row['eligibility']={'ideal_sample_error':difference,'ideal_tolerance':tolerance,
             'ideal_reference_passed':difference<tolerance,
             'route_threshold_passed':route['cz_count']<=450 and route['cz_depth']<=180}
        if all(row['eligibility'][k] for k in ('ideal_reference_passed','route_threshold_passed')):
            candidates.append(depth)
    if not candidates:
        write_json(BASE/'evidence/heron.json',report)
        raise ValueError('Neither depth passes the ideal reference and route limits')
    report['eligible_depths']=candidates
    selected=max(candidates,key=lambda d:(report['depths'][d]['noise']['pessimistic']['simulation']['cluster_robust_z_vs_uniform'],
                                              report['depths'][d]['noise']['pessimistic']['statistics']['hybrid_optimum_rate'],-int(d)))
    report['selected_depth']=int(selected)
    stats=report['depths'][selected]['noise']['pessimistic']['statistics']
    report['shot_power']=shot_power(stats)
    report['timing']={str(s):timing_estimate(circuits[selected],target,s) for s in (1024,2048,4096)}
    report['resources']=GUARD.report()
    report['simulation_source_sha256']={name:digest_bytes((BASE/name).read_bytes()) for name in
          ('heron_183.py','qaoa_183_local.py','ctl_qubo_183.py','resource_guard.py')}
    write_json(BASE/'evidence/heron.json',report)
    if args.pilot_shots:
        return
    route=report['depths'][selected]['routing']
    config={'schema_version':1,'machine':'1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF',
            'canonical_qubits':N,'selected_depth':int(selected),'depths':opt['winners'],
            'backend':'ibm_torino','physical_qubits':snapshot['physical_qubits'],
            'topology_sha256':snapshot['topology_sha256'],'shots':2048,
            'seed_transpiler':route['winner']['seed'],'routed_qasm':route['qasm'],
            'routed_qasm_sha256':route['qasm_sha256'],'routed_metrics':route['winner'],
            'suppression':{'xy4':True,'gate_twirling':True,'measurement_twirling':True,'randomizations':32},
            'noise_sweep_shots':args.shots,
            'safe_limits':{'max_cz_count':450,'max_cz_depth':180,'max_single_process_mib':8192,'max_total_mib':10240}}
    from run_ibm_183 import source_manifest
    config['source_sha256']=source_manifest()
    write_json(BASE/'qaoa_183_frozen_config.json',config)


if __name__=='__main__':main()
