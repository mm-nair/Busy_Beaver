# Grover search over halting tape windows

`grover_window.py` asks a finite question about holdout `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC`. With the head at a given cell in a given state, which `w`-cell tape windows make the machine halt within `T` steps without leaving the window? The resets studied in `journal/results.md` (`OBS-026` to `OBS-038`) reduce to questions of this local kind.

The script answers the question classically, builds a Grover circuit with that answer as a diagonal phase oracle, and checks the measured outcomes against the classical set.

## What it shows and what it does not

- The oracle is built from a classically computed truth table, so there is no quantum speedup. The classical answer is exact and instant.
- The experiment checks how well IBM hardware amplifies a known sparse set (default: 2 of 64 windows).
- It does not decide any holdout and does not replace the Lean work.

## Running

Local simulator:

```
nix shell --impure --expr 'with import <nixpkgs> {}; python3.withPackages (p: [p.qiskit])' -c python3 grover_window.py
```

On the default question, the simulator puts 99.9% of shots on the two halting windows `001100` and `101100`. Uniform guessing gives 3.1%.

IBM Quantum hardware:

1. Install `qiskit-ibm-runtime` in your Python environment.
2. Save your IBM Quantum account once with `QiskitRuntimeService.save_account(...)`.
3. Run the script with a backend name:

```
python3 grover_window.py --ibm-backend ibm_brisbane
```

Other questions: `--width`, `--state`, `--pos`, `--steps`, `--shots`.
