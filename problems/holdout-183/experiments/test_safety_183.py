#!/usr/bin/env python3
"""High-impact regression checks: routing decode, live interlocks, gate failures."""
from resource_guard import enforce_limits
GUARD=enforce_limits()
import argparse
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

from qiskit import QuantumCircuit
from heron_183 import torino_patch,run_trajectory_ensemble,NOISE
from qaoa_183_local import N,safe_aer
import run_ibm_183 as runner
import preflight_qpu_check as preflight


def rejects(call,exception=ValueError):
    try:call()
    except exception:return
    raise AssertionError('Expected fail-closed rejection')


def main():
    checked=0
    for flags in ([],['--dry-run','--confirm-live']):
        r=subprocess.run([sys.executable,str(runner.BASE/'run_ibm_183.py'),*flags],capture_output=True,text=True)
        assert r.returncode==2
        checked+=1
    rejects(lambda:safe_aer('density_matrix'))
    rejects(lambda:safe_aer(bond=65))
    checked+=2
    # Exercise the real snapshot/trajectory path with a non-identity classical map.
    _,target,_=torino_patch()
    qc=QuantumCircuit(N,N)
    ones={0,2,7,15}
    for q in ones:qc.x(q)
    for q in range(N):qc.measure(q,N-1-q)
    zero={'cz_err':0.,'sq_err':0.,'readout_err':0.,'t1_seconds':1e30,'t2_seconds':1e30}
    # Use the noisy snapshot/restore branch with exactly vanishing channels.
    with patch.dict(NOISE,{'pessimistic':zero}):
        counts,_=run_trajectory_ensemble(qc,target,'pessimistic',32,seed=7183,bond=64,trajectories=2)
    expected=''.join('1' if q in ones else '0' for q in range(N))
    assert counts=={expected:32},(counts,expected)
    checked+=1
    with tempfile.TemporaryDirectory(prefix='bb183-safety-') as temp:
        temp=Path(temp)
        receipt=temp/'bad-receipt.json'
        receipt.write_text(json.dumps({'all_gates_passed':False,'gates':[]}))
        with patch('qiskit_ibm_runtime.QiskitRuntimeService',side_effect=AssertionError('IBM service must never be created')) as service:
            rejects(lambda:runner.live_checks({},None,argparse.Namespace(preflight=str(receipt),backend='ibm_torino')))
            assert not service.called
        checked+=1
        original_manifest=runner.source_manifest()
        if runner.CONFIG.exists():
            with patch.object(runner,'source_manifest',return_value={}):
                rejects(runner.load_bundle)
            checked+=1
        cheap={'verify_probe':lambda:{},'verify_hamiltonian':lambda:{},'verify_route':lambda:{},
               'verify_noise':lambda:{},'verify_dry_run':lambda:{},'verify_lean_and_cleanliness':lambda:{}}
        def failed():raise AssertionError('deliberate negative gate fixture')
        for bad_gate in ('verify_noise','memory'):
            overrides=dict(cheap)
            if bad_gate!='memory':overrides[bad_gate]=failed
            output=temp/f'{bad_gate}.json'
            memory={'peak_total_mib':10240 if bad_gate=='memory' else 100,'peak_process_mib':100,'peak_swap_mib':0}
            with patch.multiple(preflight,**overrides),patch.object(sys,'argv',['preflight','--out',str(output)]),patch.object(preflight.GUARD,'report',return_value=memory),redirect_stdout(io.StringIO()):
                assert preflight.main()==1
            assert not json.loads(output.read_text())['all_gates_passed']
            checked+=1
    print(f'PASS: {checked} routing, memory, interlock and fail-closed preflight checks; no IBM service created.')

if __name__=='__main__':main()
