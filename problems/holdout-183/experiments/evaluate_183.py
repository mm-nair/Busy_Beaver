#!/usr/bin/env python3
"""Re-evaluate frozen angle winners with full-sample 1-flip baseline statistics."""
from resource_guard import enforce_limits,write_json
GUARD=enforce_limits()
import json
from collections import Counter
import random
from qaoa_183_local import BASE,N,ideal_counts,summarize_counts,energy,polish,gc


def main():
    opt=json.loads((BASE/'evidence/optimization.json').read_text())
    rng=random.Random(183)
    # Independent direct-cut checks of local optimality and accelerated deltas.
    for _ in range(128):
        raw=format(rng.getrandbits(N),f'0{N}b')
        final,value=polish(raw)
        assert value<=energy(raw)
        assert all(energy(format(int(final,2)^(1<<q),f'0{N}b'))>=value for q in range(N))
    rng=random.Random(183)
    counts=Counter(format(rng.getrandbits(N),f'0{N}b') for _ in range(4096))
    report={'epistemic_status':'OBSERVATION','random_uniform':summarize_counts(counts),'depths':{}}
    for depth,angles in opt['winners'].items():
        counts,metadata=ideal_counts(angles['gammas'],angles['betas'],4096,183+int(depth))
        stats=summarize_counts(counts)
        stats['exact_expectation']=angles['exact_expectation']
        stats['simulation']={'method':'matrix_product_state','bond_cap':64,'approximate':True,
                              'maximum_bond':metadata.get('matrix_product_state_max_bond_dimension')}
        report['depths'][depth]=stats
        gc.collect()
        print(depth,stats,flush=True)
    report['resources']=GUARD.report()
    write_json(BASE/'evidence/evaluation.json',report)

if __name__=='__main__':main()
