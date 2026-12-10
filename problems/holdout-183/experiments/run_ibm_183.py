#!/usr/bin/env python3
"""Frozen #183 experiment. Local by explicit --dry-run; live requires interlocks.

No IBM service is instantiated during imports, validation, or local execution.
A live launch requires --confirm-live, a green matching preflight receipt, a
clean branch, a matching backend topology and current calibration checks.
"""
from resource_guard import enforce_limits, write_json
GUARD=enforce_limits()

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import importlib.metadata
import json
import math
from pathlib import Path
import subprocess
import sys

from qiskit import QuantumCircuit,qasm2
from heron_183 import (BASE, N, torino_patch, digest_bytes, circuit_metrics,
                       validate_isa, run_routed, timing_estimate, NOISE)
from qaoa_183_local import summarize_counts, polish, GRAPH, norm
from ctl_qubo_183 import evaluate_bitstring_energy,format_abs_config

ROOT=BASE.parents[2]
CONFIG=BASE/'qaoa_183_frozen_config.json'


def git(*args):
    return subprocess.check_output(['git','-C',str(ROOT),*args],text=True).strip()


def source_manifest():
    files=sorted(BASE.glob('*.py'))+[BASE/'requirements.lock',BASE/'run_report.schema.json',ROOT/'problems/holdout-183/verify.sh']
    return {str(p.relative_to(ROOT)):digest_bytes(p.read_bytes()) for p in files if p.exists()}


def load_bundle():
    config=json.loads(CONFIG.read_text())
    for package,version in config.get('package_versions',{}).items():
        if importlib.metadata.version(package)!=version:
            raise ValueError(f'Package version changed: {package}')
    if config['canonical_qubits']!=N or config['machine']!=GRAPH.code:
        raise ValueError('Config is for a different problem')
    qasm_path=BASE/config['routed_qasm']
    if not qasm_path.resolve().is_relative_to(BASE.resolve()):
        raise ValueError('Circuit path escaped the problem directory')
    data=qasm_path.read_bytes()
    if digest_bytes(data)!=config['routed_qasm_sha256']:
        raise ValueError('Frozen circuit hash mismatch')
    if config.get('source_sha256')!=source_manifest():
        raise ValueError('Source files changed after freezing; regenerate and verify the launch bundle')
    if not config.get('evidence_sha256'):
        raise ValueError('Launch bundle has not been sealed with evidence hashes')
    for relative,sha in config['evidence_sha256'].items():
        if digest_bytes((BASE/relative).read_bytes())!=sha:
            raise ValueError(f'Frozen evidence changed: {relative}')
    isa=qasm2.loads(data.decode(),custom_instructions=qasm2.LEGACY_CUSTOM_INSTRUCTIONS)
    _,target,snapshot=torino_patch(config['physical_qubits'])
    if snapshot['topology_sha256']!=config['topology_sha256']:
        raise ValueError('Hardware snapshot topology changed')
    validate_isa(isa,target)
    metrics=circuit_metrics(isa)
    if any(metrics[k]!=config['routed_metrics'][k] for k in ('cz_count','cz_depth','total_depth','active_qubits')):
        raise ValueError('Frozen circuit metrics mismatch')
    return config,isa,target,snapshot


def decode_best(counts):
    remaining=min(100,sum(counts.values()))
    candidates=[]
    for raw in sorted(counts,key=lambda b:(evaluate_bitstring_energy(GRAPH,b)[0],b)):
        bits,value=polish(raw)
        candidates.append((value,bits,raw))
        remaining-=min(remaining,counts[raw])
        if not remaining:break
    value,bits,best=min(candidates)
    _,edges=evaluate_bitstring_energy(GRAPH,bits)
    return {'raw_best_bitstring':best,'polished_bitstring':bits,'polished_energy':value,
            'cut_edges':[[format_abs_config(GRAPH.nodes[u]),format_abs_config(GRAPH.nodes[v])] for u,v in edges]}


def local_run(config,isa,target,shots,seed):
    results={}
    for offset,kind in enumerate(('ideal','pessimistic')):
        counts,simulation=run_routed(isa,target,kind,shots,seed=seed+offset*10000,trajectories=128)
        statistics=summarize_counts(counts)
        z=simulation['cluster_robust_z_vs_uniform']
        statistics.update(z_vs_random_baseline=z,
            z_method='iid ideal measurements' if kind=='ideal' else 'independent noise trajectory means',
            normal_one_sided_p=float(norm.sf(z)),normal_log_one_sided_p=float(norm.logsf(z)))
        results[kind]={'counts':counts,'statistics':statistics,
                       'simulation':simulation,'decoded_best':decode_best(counts)}
    return results


def runtime_options(shots,estimated_seconds):
    return {'default_shots':shots,'max_execution_time':max(30,math.ceil(estimated_seconds*2)),
            'dynamical_decoupling':{'enable':True,'sequence_type':'XY4','skip_reset_qubits':True,
                                    'scheduling_method':'alap','extra_slack_distribution':'middle'},
            'twirling':{'enable_gates':True,'enable_measure':True,'num_randomizations':32,
                        'shots_per_randomization':shots//32,'strategy':'active'},
            'execution':{'rep_delay':.00025,'init_qubits':True}}


def live_checks(config,isa,args):
    receipt=json.loads(Path(args.preflight).read_text())
    if receipt.get('all_gates_passed') is not True or len(receipt.get('gates',[]))!=7 or not all(g['passed'] for g in receipt['gates']):
        raise ValueError('No green seven-gate preflight receipt')
    if receipt.get('source_sha256')!=source_manifest() or receipt.get('config_sha256')!=digest_bytes(CONFIG.read_bytes()):
        raise ValueError('Preflight receipt does not match the frozen source and config')
    if git('branch','--show-current')!='bb6/holdout-183' or git('status','--porcelain'):
        raise ValueError('Live launch requires a clean bb6/holdout-183 checkout')
    if args.backend!=config['backend']:
        raise ValueError('A different backend requires a new offline route/noise audit')
    # This is the first operation in the entire module capable of contacting IBM.
    from qiskit_ibm_runtime import QiskitRuntimeService
    service=QiskitRuntimeService()
    backend=service.backend(args.backend)
    physical=config['physical_qubits']
    _,reference,_=torino_patch(physical)
    if backend.dt is None or not math.isclose(backend.dt,reference.dt,rel_tol=1e-12):
        raise ValueError('Backend clock changed; refresh the offline timing audit')
    for q in physical:
        properties=backend.qubit_properties(q)
        if properties.t1 is None or properties.t2 is None or properties.t1<NOISE['pessimistic']['t1_seconds'] or properties.t2<NOISE['pessimistic']['t2_seconds']:
            raise ValueError(f'Coherence calibration is outside the audited envelope: qubit {q}')
        for name in ('x','sx'):
            prop=backend.target[name][(q,)]
            if prop.error is None or prop.error>.0006:
                raise ValueError(f'Suppression pulse calibration exceeds the noise model: {name}{q}')
    for inst in isa.data:
        name=inst.operation.name
        if name=='barrier':continue
        qs=tuple(physical[isa.find_bit(q).index] for q in inst.qubits)
        if not backend.target.instruction_supported(operation_name=name,qargs=qs):
            raise ValueError(f'Backend no longer supports frozen operation {name}{qs}')
        prop=backend.target[name][qs]
        if name in ('cz','sx','x','id','measure'):
            maximum=max(p.duration or 0 for p in reference[name].values() if p is not None)
            if prop is None or prop.duration is None or prop.duration>maximum+1e-12:
                raise ValueError(f'Instruction duration exceeds the offline timing envelope: {name}{qs}')
        if name in ('cz','sx','x','measure'):
            threshold=.005 if name=='cz' else (.025 if name=='measure' else .0006)
            if prop is None or prop.error is None or prop.error>threshold:
                raise ValueError(f'Calibration exceeds the audited pessimistic envelope: {name}{qs}')
    full=QuantumCircuit(backend.num_qubits,N)
    full.compose(isa,qubits=physical,clbits=list(range(N)),inplace=True)
    return backend,full


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--dry-run',action='store_true')
    p.add_argument('--confirm-live',action='store_true')
    p.add_argument('--backend',default='ibm_torino')
    p.add_argument('--shots',type=int,default=None)
    p.add_argument('--out',default='/tmp/bb183-dry-run.json')
    p.add_argument('--seed',type=int,default=983183)
    p.add_argument('--preflight',default=str(BASE/'evidence/preflight.json'))
    args=p.parse_args()
    if args.dry_run and args.confirm_live:
        p.error('--dry-run and --confirm-live are mutually exclusive')
    if not args.dry_run and not args.confirm_live:
        p.error('Live execution is locked. Use --dry-run locally or explicitly supply --confirm-live after reviewing preflight')
    if args.shots is not None and args.shots not in (1024,2048,4096):
        p.error('Audited shot budgets are 1024, 2048, and 4096')
    config,isa,target,snapshot=load_bundle()
    if args.shots is None:args.shots=config['shots']
    if args.shots not in (1024,2048,4096):p.error('Invalid frozen shot budget')
    if args.backend!=config['backend']:
        p.error('Backend differs from frozen bundle; rerun the offline benchmark for that backend')
    estimate=timing_estimate(isa,target,args.shots)
    print(f"Estimated QPU usage: {estimate['estimated_qpu_seconds']:.9f} seconds (offline estimate, not a bill).",flush=True)
    report={'schema_version':1,'mode':'dry-run' if args.dry_run else 'live','utc_timestamp':datetime.now(timezone.utc).isoformat(),
            'git_commit':git('rev-parse','HEAD'),'git_dirty':bool(git('status','--porcelain')),
            'backend':args.backend,'ibm_job_id':None,'live_qpu_submissions':0,
            'shots':args.shots,'selected_depth':config['selected_depth'],'routed_metrics':circuit_metrics(isa),
            'config_sha256':digest_bytes(CONFIG.read_bytes()),'source_sha256':source_manifest(),
            'timing_estimate':estimate,'backend_snapshot':snapshot,
            'packages':{pkg:importlib.metadata.version(pkg) for pkg in ('qiskit','qiskit-aer','qiskit-ibm-runtime','numpy','scipy')},
            'suppression':config['suppression']}
    report['runtime_options']=runtime_options(args.shots,estimate['estimated_qpu_seconds'])
    if args.dry_run:
        report['results']=local_run(config,isa,target,args.shots,args.seed)
    else:
        backend,full=live_checks(config,isa,args)
        from qiskit_ibm_runtime import SamplerV2
        options=report['runtime_options']
        sampler=SamplerV2(mode=backend,options=options)
        # Never reached by any command in this mission or by preflight.
        job=sampler.run([full],shots=args.shots)
        report['ibm_job_id']=job.job_id()
        report['live_qpu_submissions']=1
        write_json(args.out,report)  # Save recovery information before waiting.
        result=job.result()
        counts=result[0].data.c.get_counts()
        statistics=summarize_counts(counts)
        z=statistics['z_vs_independent_uniform_equal_shots']
        statistics.update(z_vs_random_baseline=z,z_method='independent hardware shots',normal_log_one_sided_p=float(norm.logsf(z)))
        report['results']={'live':{'counts':counts,'statistics':statistics,
                                    'decoded_best':decode_best(counts),'simulation':None}}
        report['ibm_usage']=job.usage()
    report['resources']=GUARD.report()
    import jsonschema
    jsonschema.validate(report,json.loads((BASE/'run_report.schema.json').read_text()))
    write_json(args.out,report)
    print(f'Wrote schema-valid {report["mode"]} report: {args.out}',flush=True)


if __name__=='__main__':main()
