# Research handoff, 2026-12-14

## Results

[OBSERVATION] Two families benchmarked across all 510 eligible input rows.
The original job's exhaustive small bit-DFA PDS, bit-oriented CTL and BBR,
fixed-size CPS, and short-word RLE motivated separate variable-length token
and parametric sweep searches. The rerun of the new engines used an Intel
Core i9-10850K with 16 benchmark workers. No holdout emitted a certificate.

| Pass | Attempts | Abstract halts | Resource cutoffs | Verified |
| --- | ---: | ---: | ---: | ---: |
| A/base | 1,530 | 1,530 | 0 | 0 |
| A/features | 2,040 | 2,040 | 0 | 0 |
| P/base | 3,060 | 3,027 | 33 | 0 |
| P/features | 4,080 | 4,068 | 12 | 0 |
| W/base | 1,530 | 1,522 | 8 | 0 |
| W/deep | 1,530 | 1,293 | 237 | 0 |
| B/base | 2,040 | 0 | 2,040 | 0 |
| B/deep | 3,570 | 0 | 3,570 | 0 |
| B/history | 3,570 | 0 | 3,570 | 0 |
| B/frontier | 24 | 0 | 24 | 0 |

[OBSERVATION] The separate raw interpreter cross-checked block exits across
every machine and compared the expanded tape, control state, and halt status
at sweep event boundaries for every tested width, through a cutoff of 4,096
bit steps per orbit. The independent Python checker accepted 10 certificates
across four controls. The long halting control was the BB(5) machine, whose
undefined instruction was reached on attempt 47,176,870. One nonhalting
control closed a 16-event affine return advancing its parameter by one. A
certificate with an altered halt count and three transplanted invariants
were rejected.

[OBSERVATION] A further sweep of 24 machines selected by best local raw-step
reach spent 50 million events per machine. All 24 reached the budget. The
longest result was input ID 269, width 16, with 172,490,356,626,791 successfully
executed bit transitions. The independent Python block interpreter replayed
all 50 million events and obtained the same count. This is a finite survival
bound.

[UPSTREAM-VERIFIED] The pinned `FixedArityReduction` module for the exact
transition table of input ID 269 calls it bbchallenge #424 and reduces it to
an affine rule table on counters in patterns `A(a,c,d)` and `Run(a)`.

[OBSERVATION] Measured wall times for the 16-worker run were 2.22 s and 1.02 s
for A, 4.48 s and 4.54 s for P, and 11.61 s and 52.38 s for W. The B base,
deep, and history passes took 29.96 s, 87.63 s, and 228.96 s. The history
pass used 2,079.66 child CPU seconds, versus 909.01 for the deep pass, and
added no verdicts. The machine also had other local workloads, so the wall
times are descriptive measurements.

## Failed approaches

[OBSERVATION] Adding factor-language guards or small modular counters to the
orbit-derived context DFA yielded no closed graph. Exactness on one tape half
and the two-token window that preserves local turns yielded no closed graph
either. The bulk of attempts reached an abstract halt before the resource
cutoff. Making an edge cap larger affects the cutoff cases and leaves the
existing abstract paths in the same abstraction.

[OBSERVATION] The single-parameter affine return and the multiscale anchor
variant produced no holdout certificate at the tested budgets. These
variants test a fixed return path for all parameter values and reject
parameter-dependent branch changes.

## Open conjecture

[CONJECTURE] Some holdouts may admit a finite collection of affine
tape-expression families with separate proofs on zero and congruence
branches. To test this on a concrete machine, start with a verified
fixed-arity or word-run reduction and use its branch guards to search for a
closed invariant. A reachable branch targeting halt must be ruled out by the
same invariant. Measure success on the full independent checker before
allocating cluster capacity.

## Cluster decision

[OBSERVATION] The local experiments demonstrated exact step reach and checked
certificates on controls. The real holdout verdict count is zero. Increasing
queue resources for these configurations has no demonstrated path to a
verdict, so this handoff does not propose a Hyak submission.
