#!/usr/bin/env python3
"""Streaming raw/RLE cross-check and bounded classical invariant probes.

All outputs are finite observations. RLE compression stores maximal one runs;
B1 and F1 may skip through a run without changing its contents. Cross-checking
expands those moves and compares the complete tape after EVERY raw transition.
"""
from resource_guard import enforce_limits, write_json
GUARD = enforce_limits(512)

import argparse
from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass
import hashlib
import random
from sim_183 import CODE_183, TM_183, parse_bbchallenge, STATE_NAMES


class RLETape:
    def __init__(self, ones=()):
        self.runs = []
        for p in sorted(ones):
            self.write(p, 1)

    def read(self, p):
        k = bisect_left(self.runs, (p+1,))-1
        return int(k >= 0 and self.runs[k][1] >= p)

    def write(self, p, value):
        k = bisect_left(self.runs, (p+1,))-1
        inside = k >= 0 and self.runs[k][1] >= p
        if inside == bool(value):
            return
        if inside:
            lo, hi = self.runs.pop(k)
            self.runs[k:k] = ([(lo,p-1)] if lo < p else []) + ([(p+1,hi)] if p < hi else [])
        else:
            pos = k+1
            lo = hi = p
            if k >= 0 and self.runs[k][1] == p-1:
                lo = self.runs.pop(k)[0]
                pos -= 1
            if pos < len(self.runs) and self.runs[pos][0] == p+1:
                hi = self.runs.pop(pos)[1]
            self.runs.insert(pos, (lo,hi))

    def ones(self):
        return {p for lo,hi in self.runs for p in range(lo,hi+1)}

    def skip_span(self, head, state):
        if state not in (1,5) or not self.read(head):
            return 0
        k = bisect_left(self.runs, (head+1,))-1
        lo, hi = self.runs[k]
        return hi-head+1 if state == 1 else head-lo+1


def crosscheck(steps=50_000):
    table,_ = parse_bbchallenge(CODE_183)
    tape = {}
    rle = RLETape()
    head = rhead = 0
    state = rstate = 0
    expanded = 0
    segments = 0
    step = 0
    while step < steps:
        span = min(rle.skip_span(rhead,rstate), steps-step)
        if not span:
            span = 1
        else:
            segments += 1
            expanded += span
        for _ in range(span):
            w,d,nxt = table[state][tape.get(head,0)]
            assert nxt != -1
            if w:
                tape[head] = w
            else:
                tape.pop(head,None)
            head += d
            state = nxt
            rw,rd,rnxt = TM_183[rstate][rle.read(rhead)]
            rle.write(rhead,rw)
            rhead += rd
            rstate = rnxt
            step += 1
            assert (head,state,set(tape)) == (rhead,rstate,rle.ones()), f'mismatch at {step}'
    # Random configurations exercise splits, merges and D1 as well as blank orbit.
    rng = random.Random(183)
    random_moves = 0
    for _ in range(100):
        ones = {p for p in range(-20,21) if rng.randrange(2)}
        rle = RLETape(ones)
        head = rng.randint(-10,10)
        state = rng.randrange(6)
        for _ in range(100):
            assert rle.ones() == ones
            sym = int(head in ones)
            assert rle.read(head) == sym
            w,d,nxt = table[state][sym]
            if nxt < 0:
                break
            rle.write(head,w)
            ones.add(head) if w else ones.discard(head)
            head += d
            state = nxt
            random_moves += 1
    return {'steps':steps,'mismatches':0,'macro_segments_expanded':segments,
            'macro_raw_steps_expanded':expanded,'random_configuration_transitions':random_moves}


def probe(steps):
    rle = RLETape()
    head = state = 0
    counts = Counter()
    d_visits = []
    isolated = []
    failures = {}
    interior_lengths = Counter()
    violations = Counter()
    macro_moves = 0
    skipped = 0
    t = 0
    digest = hashlib.sha256()
    while t < steps:
        sym = rle.read(head)
        counts[STATE_NAMES[state]] += 1
        right = bool(rle.runs and rle.runs[-1][1] > head)
        if state in (1,2,3) and not sym and not rle.read(head+1) and rle.read(head+2):
            violations['001_in_bcd'] += 1
        if state == 0 and sym and not rle.read(head-1) and not rle.read(head+1):
            isolated.append({'step':t,'head':head,'has_right_one':right})
            violations['interior_A010'] += int(right)
        if state == 3:
            lengths = [b-a+1 for a,b in rle.runs]
            gaps = [c-b-1 for (a,b),(c,d) in zip(rle.runs,rle.runs[1:])]
            d_visits.append({'step':t,'head':head,'read':sym,'has_right_one':right,
                             'lengths':lengths,'gaps':gaps})
            interior_lengths.update(lengths[1:-1])
        # These deliberately stronger candidates are tested on every configuration.
        for name, bad in [('all_interior_runs_mod4_3', lambda n:n%4 != 3),
                          ('all_interior_runs_ge3', lambda n:n < 3)]:
            if name not in failures:
                for a,b in rle.runs[1:-1]:
                    if bad(b-a+1):
                        failures[name] = {'step':t,'state':STATE_NAMES[state], 'head':head,
                                          'offending_run':[a,b], 'runs':[list(x) for x in rle.runs]}
                        break
        w,d,nxt = TM_183[state][sym]
        if nxt < 0:
            return {'halted':True,'halt_step':t,'d_visits':d_visits}
        span = min(rle.skip_span(head,state), steps-t)
        if span:
            counts[STATE_NAMES[state]] += span-1
            skipped += span
            macro_moves += 1
            head += d*span
            t += span
        else:
            rle.write(head,w)
            head += d
            state = nxt
            t += 1
        if t % 10000 == 0:
            digest.update(repr((t,head,state,rle.runs)).encode())
    return {'halted':False,'steps':steps,'head':head,'state':STATE_NAMES[state],
            'ones':sum(b-a+1 for a,b in rle.runs),'runs':len(rle.runs),
            'state_counts':dict(counts),'D_visits':d_visits,'A010_visits':isolated,
            'violations':dict(violations),'D_interior_length_histogram':dict(interior_lengths),
            'stronger_candidate_counterexamples':failures,
            'macro_moves':macro_moves,'raw_steps_in_macro_moves':skipped,
            'checkpoint_sha256':digest.hexdigest(),
            'finite_observation_only':True}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--steps',type=int,default=1_000_000)
    p.add_argument('--out',default='problems/holdout-183/experiments/evidence/classical.json')
    p.add_argument('--crosscheck-only',action='store_true')
    args = p.parse_args()
    result = {'epistemic_status':'OBSERVATION','machine':CODE_183,'crosscheck':crosscheck()}
    if not args.crosscheck_only:
        result['probe'] = probe(args.steps)
    result['resources'] = GUARD.report()
    write_json(args.out,result)
    print({k:v for k,v in result.items() if k != 'probe'})
    if 'probe' in result:
        print({k:v for k,v in result['probe'].items() if k not in ('D_visits','A010_visits','stronger_candidate_counterexamples')})


if __name__ == '__main__':
    main()
