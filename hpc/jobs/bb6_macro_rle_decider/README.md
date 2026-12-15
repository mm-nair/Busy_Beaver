# BB(6) macro-token and parametric sweep deciders

The input is `../bb6_mega_decider/BB6_unsolved_511.txt` with SHA-256
`183558b31b24ea7cf5e7416d813d413705bb848c1590a27ec4e7f5db1dd89307`.
The engine excludes ID 373, which is at zero-based index 369.

## Deciders

- **A** samples the blank-tape orbit, grows separate complete prefix codes for
  the left and right tape halves, and learns outside-in DFAs from observed
  suffix contexts. It verifies each variable-length block by interpreting its
  constituent bit transitions. Reachability uses both stack summaries and
  branches over every possible predecessor of a token pop. The feature pass
  also tests summaries of tape-wide factors and symbol counts modulo 2 or 3.
- **P** uses the same inferred vocabulary, keeps one half as an exact stack,
  and saturates macro pushdown `post*` on both orientations. A different
  implementation recomputes `pre*(BAD)` for each proof candidate. It accepts
  arbitrary finite zero padding on the exact half when testing the blank
  origin. Any finite counterexample on a true blank tape would use finite
  padding.
- **W** simulates a window made of two variable-length tokens. It preserves
  interior head reversals until the head exits the entire window.
- **B** memoizes first exits from fixed-width bit blocks and batches repeated
  identical blocks when the machine returns to the same state crossing the
  block. It proposes an affine family from successive concrete configurations
  with the same word-run structure. The proof replays the entire return on
  counts of the form `base + slope*n` and checks that the output is the same
  family at `a*n + 1` for an integer `a >= 0`. The history pass tries anchors
  at three event scales. A single-cell decrement whose result depends on
  `n` rejects the proof attempt. This version does not partition such branches
  or infer general mod-k systems.

[INFORMAL-PROOF] A closed A or W position set certifies nonhalting because the
initial summaries are present, every represented concrete successor is
covered, and every macro segment is halt-free. For B, the checker starts at
the blank tape and independently obtains the terminal event or the affine
return. Each batched sweep has the same entry state for every copy of its word,
so induction composes the bit-level first-exit transition for the full count.

A certificate binds its claim to the exact input ID and transition table.
`verify.py` derives bit transitions from that table and does its own
arithmetic and saturation. The log prefix `candidate-` means the verifier
still has to accept the certificate. `abstract-halt` reports a path in an
overapproximation and leaves the machine undecided.

## Reproduce locally

Run from the repository root.

```bash
job=hpc/jobs/bb6_macro_rle_decider
input=hpc/jobs/bb6_mega_decider/BB6_unsolved_511.txt
work=$(mktemp -d)
nix develop --command g++ -O3 -std=c++20 -Wall -Wextra -Werror "$job/decider.cpp" -o "$work/decider"
nix develop --command g++ -O3 -std=c++20 -Wall -Wextra -Werror "$job/crosscheck.cpp" -o "$work/crosscheck"
"$work/crosscheck" "$input"
nix develop --command python3 -B "$job/benchmark.py" "$work/decider" "$input" "$work/results" --workers 16
```

For a quick certificate check, replace the input path in the last command with
`"$job/controls.txt"` and add `--pass A-base --pass P-base --pass W-base --pass B-base`.
The checker reports the attempt number of the undefined instruction for a
halting machine. The output directory contains separate shard logs and verified
certificates for each pass. Sweep columns include the number of processed
events, the number of bit transitions, peak runs, attempted affine replays,
and the number of symbolic events. The abstract search logs count abstract
positions or pushdown edges, depending on the pass.

The deeper frontier probe selected 24 distinct machines by the longest
`B/deep` raw-step count and reused each machine's best block width. This
command reproduces the longest run with a 50-million-event budget.

```bash
rg '^269 ' "$input" > "$work/frontier-269.txt"
"$work/decider" B "$work/frontier-269.txt" "$work" 0 1 50000000 0 width-16
```
