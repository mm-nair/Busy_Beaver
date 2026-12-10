#!/usr/bin/env python3
"""Exact small-channel audit and independent 3-qubit noise cross-check.

The only dense simulation here is hard-locked to THREE qubits. Full canonical
25-qubit experiments use bounded MPS and pure statevector methods exclusively.
"""
from resource_guard import enforce_limits,write_json
GUARD=enforce_limits()
from pathlib import Path
import math
import numpy as np
from collections import Counter
from qiskit import QuantumCircuit
from qiskit.quantum_info import SuperOp
from qiskit_aer import AerSimulator
from heron_183 import (BASE,NOISE,BASIS,torino_patch,channel_choices,thermal_choices,
                       noise_model,readout_model,presample_noise,safe_aer,
                       RelaxationNoisePass,PassManager,Delay,generate_preset_pass_manager)


def matrix_error(error):
    cdf,choices=channel_choices(error)
    probabilities=np.diff(np.r_[0.,cdf])
    reconstructed=np.zeros_like(SuperOp(error).data)
    for probability,operations in zip(probabilities,choices):
        qc=QuantumCircuit(error.num_qubits)
        for operation,indices in operations:
            if operation.name!='id':qc.append(operation,indices)
        reconstructed+=probability*SuperOp(qc).data
    return float(np.max(np.abs(reconstructed-SuperOp(error).data)))


def main():
    _,target,_=torino_patch()
    report={'epistemic_status':'OBSERVATION','dense_reference_qubits':3,'models':{}}
    raw=QuantumCircuit(3)
    raw.h(0);raw.rx(.7,1);raw.x(2);raw.rzz(.6,0,1);raw.cx(1,2);raw.h(1)
    raw.delay(3000,range(3),unit='dt');raw.rx(.4,2);raw.h(0);raw.cz(0,2);raw.id(0)
    base=generate_preset_pass_manager(optimization_level=0,basis_gates=BASIS).run(raw)
    assert base.num_qubits==3
    for index,kind in enumerate(('nominal','pessimistic')):
        model=noise_model(kind,target)
        channels={name:channel_choices(error) for name,error in model._default_quantum_errors.items()}
        errors=[matrix_error(e) for e in model._default_quantum_errors.values()]
        from qiskit_aer.noise import thermal_relaxation_error
        param=NOISE[kind]
        for duration in (0.,32e-9,12e-6):
            errors.append(matrix_error(thermal_relaxation_error(param['t1_seconds'],param['t2_seconds'],duration)))
        assert max(errors)<1e-12
        exact=PassManager(RelaxationNoisePass([param['t1_seconds']]*3,[param['t2_seconds']]*3,dt=target.dt,op_types=[Delay])).run(base)
        exact.save_probabilities(range(3),label='probabilities')
        # Explicit structural limit precedes the sole dense simulator constructor.
        assert exact.num_qubits==3 and exact.num_qubits<=12
        dense=AerSimulator(method='density_matrix',noise_model=model,max_parallel_experiments=1,
            max_parallel_shots=1,max_memory_mb=8192,max_parallel_threads=1)
        distribution=np.asarray(dense.run(exact,shots=1,seed_simulator=183).result().data()['probabilities'])
        observed=np.zeros(8)
        readout=param['readout_err']
        for x,probability in enumerate(distribution):
            for y in range(8):
                observed[y]+=probability*math.prod((1-readout) if ((x>>q)&1)==((y>>q)&1) else readout for q in range(3))
        rng=np.random.default_rng(183+index)
        sampler=safe_aer(noise_model=readout_model(kind))
        counts=Counter()
        for start in range(0,4096,64):
            batch=[]
            for _ in range(64):
                qc=presample_noise(base,kind,target,rng,channels)
                qc.measure_all();batch.append(qc)
            result=sampler.run(batch,shots=1,seed_simulator=5000+start).result()
            for i in range(len(batch)):counts.update(result.get_counts(i))
        empirical=np.array([counts[format(i,'03b')]/4096 for i in range(8)])
        tv=float(np.sum(np.abs(empirical-observed))/2)
        assert tv<.08,(kind,tv)
        report['models'][kind]={'max_channel_matrix_error':max(errors),'independent_trajectory_shots':4096,
             'exact_readout_distribution':observed.tolist(),'presampled_empirical_distribution':empirical.tolist(),
             'total_variation_distance':tv,'limit':.08}
        print(kind,report['models'][kind],flush=True)
    report['resources']=GUARD.report()
    write_json(BASE/'evidence/noise_validation.json',report)

if __name__=='__main__':main()
