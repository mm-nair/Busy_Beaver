# Failed Approaches: BB(6) survey, indices 151..510

- **`FAIL-S01`**: `bb6_mega_decider` (small parameters) on the 28 smallest log-growth machines without upstream reduction: 0 solved (`results.md` `OBS-S05`). Larger parameters were not run locally (the job is sized for Hyak).
- **`FAIL-S02`**: Finite-automaton closure certificates with 2 to 6 DFA states: UNSAT for all 359 machines (`OBS-S06`).
- **`FAIL-S03`**: Hand-built run-length DFAs (state = last symbol plus run length modulo `a` for ones or `b` for zeros, `a, b <= 12`) are never closed for `#167` (`OBS-167-08`).
- **`FAIL-S04`**: Accidental side effect. A `pkill -x kissat` issued to stop my own sweep also killed two `kissat` children of another session's `ctlsat.py` jobs on the same host. Their parent scripts kept running. Never kill solvers by name on this host; kill by PID from your own process tree.
- **`FAIL-S05`**: The first guess that `#167` is a counter on a fixed-width word that never overflows is wrong: the word overflows at t = 4,073,104 and t = 8.59×10^9 and the machine then builds a wider word.
