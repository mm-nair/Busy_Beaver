#!/usr/bin/env python3
"""Seal completed offline evidence; never changes angles, circuits or results."""
from resource_guard import enforce_limits,write_json
GUARD=enforce_limits()
import importlib.metadata
import json
from run_ibm_183 import BASE,CONFIG,source_manifest,digest_bytes


def main():
    config=json.loads(CONFIG.read_text())
    report=json.loads((BASE/'evidence/heron.json').read_text())
    assert config['selected_depth']==report['selected_depth']
    assert digest_bytes((BASE/config['routed_qasm']).read_bytes())==config['routed_qasm_sha256']
    assert all(digest_bytes((BASE/name).read_bytes())==sha for name,sha in report['simulation_source_sha256'].items())
    inputs=['classical.json','classical_audit.json','hamiltonian.json','reduction.json',
            'optimization.json','evaluation.json','heron.json','noise_validation.json']
    config['evidence_sha256']={'evidence/'+name:digest_bytes((BASE/'evidence'/name).read_bytes()) for name in inputs}
    config['package_versions']={p:importlib.metadata.version(p) for p in ('qiskit','qiskit-aer','qiskit-ibm-runtime','numpy','scipy')}
    locked=dict(line.split('==',1) for line in (BASE/'requirements.lock').read_text().splitlines() if '==' in line)
    assert all(locked[p]==version for p,version in config['package_versions'].items())
    config['source_sha256']=source_manifest()
    write_json(CONFIG,config)
    print('Frozen angles/circuit retained; sealed',len(inputs),'evidence files and',len(config['source_sha256']),'source files.')

if __name__=='__main__':main()
