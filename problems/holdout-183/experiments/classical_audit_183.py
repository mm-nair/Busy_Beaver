#!/usr/bin/env python3
"""Small CTL and block-language induction tests; no universal TM claim."""
from resource_guard import enforce_limits, write_json
GUARD=enforce_limits(512)
import itertools
import argparse
from pathlib import Path
from classical_183 import RLETape
from ctl_qubo_183 import build_window_ctl_graph, exact_min_cut, format_abs_config
from sim_183 import TM_183,STATE_NAMES


def check_block_language():
    tested=0
    counterexample=None
    for nblocks in range(1,5):
        for lengths in itertools.product((3,4,5,7,11),repeat=nblocks):
            ones=set();pos=0
            for length in lengths:
                ones.update(range(pos,pos+length));pos+=length+1
            tape=RLETape(ones);head=pos-1;state=3
            for step in range(5000):
                sym=tape.read(head)
                if state==0 and sym and not tape.read(head-1) and not tape.read(head+1) and tape.runs[-1][1]>head:
                    counterexample={'initial_block_lengths':list(lengths),'initial_head':pos-1,
                        'step':step,'head':head,'state':'A','runs':[list(x) for x in tape.runs],
                        'blank_reachability_claimed':False}
                    break
                w,d,nxt=TM_183[state][sym]
                if nxt<0:
                    counterexample={'initial_block_lengths':list(lengths),'step':step,'halts':True,
                                    'blank_reachability_claimed':False}
                    break
                tape.write(head,w);head+=d;state=nxt
                if state==3:break
            tested+=1
            if counterexample:return tested,counterexample
    return tested,counterexample


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',default=str(Path(__file__).parent/'evidence/classical_audit.json'))
    args=parser.parse_args()
    rows=[]
    for window in (1,2,3):
        g=build_window_ctl_graph(window)
        cut,_=exact_min_cut(g)
        rows.append({'window':window,'nodes':len(g.nodes),'edges':len(g.edges),'minimum_cut':cut,
                     'abstract_halt_reachable':bool(g.halt_indices)})
    tested,counter=check_block_language()
    if counter is not None and not counter.get('halts'):
        ones=set();position=0
        for length in counter['initial_block_lengths']:
            ones.update(range(position,position+length));position+=length+1
        head=counter['initial_head'];state=3
        for _ in range(counter['step']):
            w,d,nxt=TM_183[state][int(head in ones)]
            assert nxt>=0
            ones.add(head) if w else ones.discard(head)
            head+=d;state=nxt
        expanded={p for a,b in counter['runs'] for p in range(a,b+1)}
        assert state==0 and head==counter['head'] and ones==expanded
        counter['independent_raw_replay_passed']=True
    result={'epistemic_status':'OBSERVATION','window_ctl':rows,
      'conjecture_alone_not_inductive':{'before':{'state':'C','head':0,'ones':[0,1,3]},
        'after':{'state':'A','head':1,'ones':[1,3]},'blank_reachability_claimed':False},
      'D_checkpoint_block_language':{'candidate':'all blocks >=3, single-zero gaps, D at right boundary',
        'configurations_tested':tested,'max_steps_per_configuration':5000,'counterexample':counter,
        'finite_test_only':True},'resources':GUARD.report()}
    write_json(args.out,result);print(result)

if __name__=='__main__':main()
