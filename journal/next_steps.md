# Promising Next Steps

1. **Formalize & Kernel-Verify Phase 1 Foundation in `formal/Holdout623/`**:
   - Prove `THM-PARITY-A` (`evalA_parity`, `drainB_even`, `highLevel_reachable_a_even`).
   - Construct the simplified single-exit-gate system `EvenState` (`D(2x, d)`) with `B1` simplified to `some (.D ((d-1)/2) 14)` and Halt Type I completely deleted, proving `is_valid_even_acceleration : IsValidAcceleration target evenStart evenEncode evenNext` and lifting Halt-Type-I unreachability directly to `target` (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`).
   - Prove `THM-EVALA-HALT-IFF`, `COR-SIZE-BOUND`, `THM-DRAINB-SHIELD` ($2b_0 \le 7 \cdot 3^{a_0} \implies \mathrm{drainB}(a_0,b_0,d_0) \ne \mathrm{none}$), and `THM-HALT1-CORRIDOR`.
   - Prove `THM-MASS-CONSERVATION` and `THM-STRICT-LYAPUNOV` ($2a' + d' \ge 2a + d + 5$, hence universal acyclicity / no periodic loops).
   - Run `#print axioms` audit on every theorem and commit Git Checkpoint 2.

2. **Investigate Non-Periodic Global Structures on `EvenState` (`D(2x, d)`)**:
   - **Base-3 / Synchronous Digit Automaton Test**: Since `drainB` acts as a base-3 transducer reading $2b - 1$ from LSB to MSB, test computationally whether the joint MSB/LSB base-3 (or base-2, or $(a, d, 2a+d)$) automaton state graph of `.D 0 7` stabilizes to a proper regular/context-free language disjoint from $\mathcal{H}_1$, OR prove that digit states also mix completely.
   - **Exact Cascade Macro-Acceleration (Collapsing Entire $3^r$ Runs)**: Notice that when $a \gg d$, iterating `B3`/`B4` $r$ times multiplies $d$ by $\sim 3^r$ and subtracts $\sim \frac{3^r - 1}{2} d$ from $a$! Can we collapse an entire $3^r$ cascade from turnaround (`B7`/`B8`) to the next turnaround into a single macro-step, and analyze the return map on turnaround states?
   - **Backward Tree / Preimage Structure of $\mathcal{H}_1$**: Analyze why `.D 0 8`, `.D 0 73`, `.D 0 345` land in $\mathcal{H}_1$ while `.D 0 7` avoids it, and characterize exact 1-step and 2-step preimages of $\mathcal{H}_1$.
   - **Generalization to Sibling Cascade Holdouts**: Check whether `THM-PARITY-A` and `THM-DRAINB-SHIELD` apply verbatim to `#568` (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`, which shares the exact `D(6, 14)` orbit!) and inspect the other 8 unresolved BB(6) cascade holdouts in `BusyBeaver/BB6/Hardness.lean`!
