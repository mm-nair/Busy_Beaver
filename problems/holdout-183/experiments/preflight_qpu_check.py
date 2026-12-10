#!/usr/bin/env python3
"""Seven fail-closed offline gates. This program cannot submit an IBM job."""
from resource_guard import enforce_limits, write_json
GUARD=enforce_limits()

import argparse
from datetime import datetime,timezone
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import shlex

from ctl_qubo_183 import audit_hamiltonian,audit_leaf_reduction
from run_ibm_183 import (BASE,ROOT,CONFIG,load_bundle,source_manifest,digest_bytes,git,runtime_options)
from heron_183 import NOISE,circuit_metrics

EXPECTED_UPSTREAM='ab67d842db2f8a93efec9419fcdcb9ed19f495df'


def command(args,timeout=1800,env=None):
    result=subprocess.run([str(x) for x in args],cwd=ROOT,capture_output=True,text=True,timeout=timeout,env=env)
    if result.returncode:
        raise RuntimeError(f'{args}: exit {result.returncode}\n{result.stdout[-6000:]}\n{result.stderr[-3000:]}')
    return result.stdout+result.stderr


def verify_probe():
    log=command(['bash',ROOT/'problems/holdout-183/verify.sh'],60)
    classical_path=Path('/tmp/bb183-preflight-classical.json')
    command([sys.executable,BASE/'classical_183.py','--steps','1000000','--out',classical_path],60)
    classical=json.loads(classical_path.read_text())
    assert classical['crosscheck']['steps']>=50000 and classical['crosscheck']['mismatches']==0
    probe=classical['probe']
    assert probe['steps']>=1000000 and not probe['halted']
    assert probe['violations'].get('interior_A010',0)==0 and probe['violations'].get('001_in_bcd',0)==0
    command([sys.executable,BASE/'classical_audit_183.py','--out','/tmp/bb183-preflight-classical-audit.json'],60)
    return {'verify_exit':0,'raw_rle_crosscheck':classical['crosscheck'],'million_step_probe':True,
            'D_visits':len(probe['D_visits']),'verification_output':log.strip()}


def verify_hamiltonian():
    audit=audit_hamiltonian()
    reduction=audit_leaf_reduction()
    assert audit['random_bitstrings']>=1000 and audit['max_abs_error']<1e-9
    assert audit['exact_min_cut']==1 and audit['qubits']==25 and audit['zz_couplings']==44
    assert audit['all_size_one_cuts']==audit['cut_edges']==[[6,11]]
    return {'canonical':audit,'lossless_minimizer_reduction':reduction}


def verify_route():
    config,isa,target,snapshot=load_bundle()
    report=json.loads((BASE/'evidence/heron.json').read_text())
    optimization=json.loads((BASE/'evidence/optimization.json').read_text())
    evaluation=json.loads((BASE/'evidence/evaluation.json').read_text())
    assert evaluation['random_uniform']['shots']>=4096
    for depth in ('1','2'):
        assert optimization['optimization'][depth]['random_restarts']>=10
        assert len(optimization['optimization'][depth]['starts'])>=11
        assert optimization['evaluation'][depth]['shots']>=4096
        assert evaluation['depths'][depth]['shots']>=4096
        assert 'all_samples_polished_optimum_rate' in evaluation['depths'][depth]
        assert config['depths'][depth]==optimization['winners'][depth]
        rows=report['depths'][depth]['routing']['seed_sweep']
        assert sorted(r['seed'] for r in rows)==list(range(20))
        best=min(rows,key=lambda r:(r['cz_count'],r['cz_depth'],r['total_depth'],r['seed']))
        assert best==report['depths'][depth]['routing']['winner']
    metrics=circuit_metrics(isa)
    assert str(config['selected_depth']) in report['eligible_depths']
    assert metrics['cz_count']<=config['safe_limits']['max_cz_count']
    assert metrics['cz_depth']<=config['safe_limits']['max_cz_depth']
    assert metrics['active_qubits']==25
    return {'selected_depth':config['selected_depth'],'selected_metrics':metrics,
            'seeds_per_depth':20,'topology_sha256':snapshot['topology_sha256'],
            'physical_qubits':snapshot['physical_qubits'],'thresholds':config['safe_limits']}


def verify_noise():
    config,_,_,_=load_bundle()
    report=json.loads((BASE/'evidence/heron.json').read_text())
    validation=json.loads((BASE/'evidence/noise_validation.json').read_text())
    assert validation['dense_reference_qubits']==3
    for model in validation['models'].values():
        assert model['max_channel_matrix_error']<1e-12
        assert model['total_variation_distance']<.08
    assert all(digest_bytes((BASE/name).read_bytes())==sha for name,sha in report['simulation_source_sha256'].items())
    for depth in ('1','2'):
        for kind in ('ideal','nominal','pessimistic'):
            row=report['depths'][depth]['noise'][kind]
            assert row['simulation']['noise_parameters']==NOISE[kind]
            if kind!='ideal':assert row['simulation']['independent_noise_trajectories']>=128
            else:assert row['simulation']['iid_ideal_draws']
            assert row['statistics']['shots']>=4096
        assert report['depths'][depth]['exact_statevector_audit']['absolute_error']<1e-8
    row=report['depths'][str(config['selected_depth'])]['noise']['pessimistic']
    stats,simulation=row['statistics'],row['simulation']
    # Grouped conditional measurements are not independent QPU shots.
    # The trajectory-level standard error is the inferential denominator.
    assert simulation['cluster_robust_z_vs_uniform']>5
    assert stats['mean_energy']<stats['uniform_exact_mean']
    assert stats['hybrid_best_energy']==1 and stats['cegar_cut_recovery_hits']>0
    assert simulation['xy4'] and simulation['gate_twirling'] and simulation['measurement_twirling']
    return {'pessimistic_statistics':stats,'cluster_robust_z':simulation['cluster_robust_z_vs_uniform'],
            'noise_unravelling_validation':validation['models'],
            'independent_noise_trajectories':simulation['independent_noise_trajectories'],
            'noise_parameters':simulation['noise_parameters'],'mps_bond_cap':simulation['bond_cap'],
            'mps_is_approximate':True,'conditional_measurements_are_clustered':True}


def verify_dry_run():
    safety=command([sys.executable,BASE/'test_safety_183.py'],120)
    out=Path('/tmp/bb183-preflight-dry-run.json')
    log=command([sys.executable,BASE/'run_ibm_183.py','--dry-run','--shots','2048','--out',out])
    data=json.loads(out.read_text())
    import jsonschema
    jsonschema.validate(data,json.loads((BASE/'run_report.schema.json').read_text()))
    assert data['live_qpu_submissions']==0 and data['ibm_job_id'] is None
    for kind,row in data['results'].items():
        assert sum(row['counts'].values())==data['shots']==row['statistics']['shots']
    pessimistic=data['results']['pessimistic']
    assert pessimistic['simulation']['cluster_robust_z_vs_uniform']>5
    assert pessimistic['statistics']['hybrid_best_energy']==1
    assert pessimistic['statistics']['cegar_cut_recovery_hits']>0
    # Independent ideal validation against exact causal-cone expectation.
    config,_,_,_=load_bundle()
    exact=config['depths'][str(config['selected_depth'])]['exact_expectation']
    ideal=data['results']['ideal']
    assert abs(ideal['statistics']['mean_energy']-exact)<max(.15,6*ideal['simulation']['cluster_standard_error'])
    compact_path=Path('/tmp/bb183-preflight-dry-run-1024.json')
    command([sys.executable,BASE/'run_ibm_183.py','--dry-run','--shots','1024','--seed','983184','--out',compact_path])
    compact=json.loads(compact_path.read_text())
    jsonschema.validate(compact,json.loads((BASE/'run_report.schema.json').read_text()))
    assert compact['live_qpu_submissions']==0 and compact['ibm_job_id'] is None
    for row in compact['results'].values():assert sum(row['counts'].values())==1024==row['statistics']['shots']
    smaller=compact['results']['pessimistic']
    assert smaller['simulation']['cluster_robust_z_vs_uniform']>5
    assert smaller['statistics']['hybrid_best_energy']==1 and smaller['statistics']['cegar_cut_recovery_hits']>0
    assert config['shots']==1024
    lock=subprocess.run([sys.executable,str(BASE/'run_ibm_183.py')],cwd=ROOT,capture_output=True,text=True,timeout=60)
    assert lock.returncode==2 and 'Live execution is locked' in lock.stderr
    # Exercise Runtime's real options validator, with a file-backed fake backend.
    from qiskit_ibm_runtime import SamplerV2
    from qiskit_ibm_runtime.fake_provider import FakeTorino
    sampler=SamplerV2(mode=FakeTorino(),options=runtime_options(2048,data['timing_estimate']['estimated_qpu_seconds']))
    assert sampler.options.dynamical_decoupling.sequence_type=='XY4'
    return {'dry_run_exit':0,'schema_valid':True,'live_interlock_exit':lock.returncode,
            'dry_run_budgets':{str(report['shots']):{
                'pessimistic_z':report['results']['pessimistic']['statistics']['z_vs_random_baseline'],
                'polished_optimum_hits':report['results']['pessimistic']['statistics']['hybrid_optimum_hits'],
                'estimated_qpu_seconds':report['timing_estimate']['estimated_qpu_seconds'],
                'resources':report['resources']} for report in (data,compact)},
            'safety_regression_checks':safety.strip(),
            'independent_dry_run_pessimistic_z':pessimistic['simulation']['cluster_robust_z_vs_uniform'],
            'ideal_exact_expectation':exact,'ideal_sample_mean':ideal['statistics']['mean_energy'],
            'dry_run_report':str(out),'resources':data['resources'],'log_tail':log[-600:]}


def verify_lean_and_cleanliness():
    path=ROOT/'upstream/cryptids'
    top=command(['git','-C',path,'rev-parse','--show-toplevel'],60).strip()
    assert Path(top).resolve()==path.resolve()
    assert command(['git','-C',path,'rev-parse','HEAD'],60).strip()==EXPECTED_UPSTREAM
    assert not command(['git','-C',path,'status','--porcelain'],60).strip()
    pattern=re.compile(r'\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*axiom\b',re.M)
    for f in (ROOT/'formal').rglob('*.lean'):
        if '.lake' not in f.parts:
            assert not pattern.search(f.read_text()),str(f)
    staged=command(['git','diff','--cached','--name-only'],60).splitlines()
    for f in staged:
        assert not any(part in ('.lake','.venv','__pycache__') for part in Path(f).parts)
        assert not f.endswith(('.pyc','.so','.o','.qpy','.bin'))
        content=subprocess.check_output(['git','-C',str(ROOT),'show',':'+f])
        assert len(content)<1024**2,f
    assert git('branch','--show-current')=='bb6/holdout-183'
    root=ROOT/'formal/Holdout183.lean'
    modules=[root]+list((ROOT/'formal/Holdout183').glob('*.lean'))
    theorem_names=[name for file in modules for name in re.findall(r'^\s*(?:protected\s+)?theorem\s+(\w+)',file.read_text(),re.M)]
    audits=re.findall(r'^#print axioms\s+(\S+)',root.read_text(),re.M)
    assert all(any(a.split('.')[-1]==name for a in audits) for name in theorem_names)
    minimum=int(re.search(r'MIN_AXIOM_AUDITS=(\d+)',(ROOT/'problems/holdout-183/problem.env').read_text()).group(1))
    assert minimum>=len(theorem_names)
    # Lean's default worker count exhausted address space on this many-core host.
    # A temporary toolchain view adds -j1 to the same pinned Lean executable.
    discovery=subprocess.run(['nix','develop',str(ROOT),'--command','bash','-c',
        'cd "$1/formal" && lean --print-prefix','bb183',str(ROOT)],cwd=ROOT,capture_output=True,text=True,timeout=600)
    if discovery.returncode:raise RuntimeError(discovery.stderr)
    original=Path(discovery.stdout.strip())
    capped=Path(tempfile.mkdtemp(prefix='bb183-lean-cap-'))
    (capped/'bin').mkdir()
    for name in ('lib','src','include','share'):
        if (original/name).exists():(capped/name).symlink_to(original/name,target_is_directory=True)
    for binary in (original/'bin').iterdir():
        if binary.name!='lean':(capped/'bin'/binary.name).symlink_to(binary)
    wrapper=capped/'bin/lean'
    wrapper.write_text('#!/usr/bin/env bash\nexec '+shlex.quote(str(original/'bin/lean'))+' -j1 "$@"\n')
    wrapper.chmod(0o755)
    env=dict(os.environ,LEAN_SYSROOT=str(capped),LAKE_OVERRIDE_LEAN='true',LEAN_NUM_THREADS='1')
    log=command([ROOT/'scripts/verify_all.sh','--problem','holdout-183'],600,env=env)
    assert 'ALL VERIFICATION CHECKS PASSED SUCCESSFULLY' in log
    assert 'leanchecker Holdout183 passed' in log
    assert f'audited {len(audits)} theorem' in log
    quick=command(['nix','develop',str(ROOT),'--command','bash',str(ROOT/'scripts/check_lean.sh'),str(ROOT/'formal/Holdout183.lean'),'-j1'],600,env=env)
    assert "'Holdout183.lib_ready' does not depend on any axioms" in quick
    return {'upstream_commit':EXPECTED_UPSTREAM,'upstream_clean':True,'forbidden_tokens':0,
            'axiom_audits':len(audits),'minimum_axiom_audits':minimum,'kernel_replay':True,'check_lean_exit':0,
            'machine_nonhalting_theorem':False,'verification_log':log}


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='/tmp/bb183-preflight.json')
    args=p.parse_args()
    result={'schema_version':1,'utc_timestamp':datetime.now(timezone.utc).isoformat(),
            'git_commit':git('rev-parse','HEAD'),'source_sha256':source_manifest(),
            'config_sha256':digest_bytes(CONFIG.read_bytes()) if CONFIG.exists() else None,
            'all_gates_passed':False,'live_qpu_submissions':0,'gates':[]}
    gates=[('Classical verification and million-step cross-check',verify_probe),
           ('Exact Hamiltonian and graph reduction',verify_hamiltonian),
           ('Frozen optimization and authentic heavy-hex routing',verify_route),
           ('Pessimistic noisy signal and exact CEGAR recovery',verify_noise),
           ('Independent 2048-draw dry-run, schema and interlock',verify_dry_run),
           ('Pinned upstream, Lean build, axiom audit and kernel replay',verify_lean_and_cleanliness)]
    for index,(name,check) in enumerate(gates,1):
        print(f'Gate {index}/7: {name}',flush=True)
        try:
            details=check()
            row={'gate':index,'name':name,'passed':True,'details':details}
        except Exception as exc:
            row={'gate':index,'name':name,'passed':False,'error':f'{type(exc).__name__}: {exc}'}
        result['gates'].append(row)
        print('PASS' if row['passed'] else 'FAIL: '+row['error'],flush=True)
        result['resources']=GUARD.report()
        write_json(args.out,result)
    memory=GUARD.report()
    passed=(memory['peak_total_mib']<10240 and memory['peak_process_mib']<8192 and memory['peak_swap_mib']==0)
    result['gates'].append({'gate':7,'name':'Measured process-tree memory, hard limits and no swap','passed':passed,'details':memory})
    result['resources']=memory
    result['all_gates_passed']=all(g['passed'] for g in result['gates'])
    write_json(args.out,result)
    print(f'Gate 7/7: {"PASS" if passed else "FAIL"}: {memory}',flush=True)
    print('GO' if result['all_gates_passed'] else 'NO-GO',flush=True)
    return 0 if result['all_gates_passed'] else 1


if __name__=='__main__':sys.exit(main())
