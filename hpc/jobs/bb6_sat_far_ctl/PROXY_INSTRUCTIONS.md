# UW Hyak (Klone) Instructions — Job #3 (`bb6_sat_far_ctl`, 192 Cores)

Runs **192 parallel Kissat CDCL SAT workers** searching for exact, independently verified **FAR** (`m = 7..14`) and **Two-DFA CTL** (`9×9..14×14`) non-halting certificates across `#10`, `#431`, `#167`, and all 22 log-growth holdouts with no upstream reduction.

Any `SOLVED_NONHALT` hit exports a verified JSON DFA certificate that compiles directly into a kernel-checked Lean 4 `IsNotHalt` proof.

## Direct On-Hyak Workflow (via GitHub — No `scp` Needed)

Run directly on a Klone login node (all compilation runs inside compute jobs on `/scr`, never on the login node):

```bash
BASE=/gscratch/scrubbed/$USER/busy_beaver
mkdir -p "$BASE/logs" "$BASE/results"

# First time: shallow-clone without submodules; afterwards just pull
if [ -d "$BASE/repo/.git" ]; then
  git -C "$BASE/repo" pull --ff-only
else
  git clone --depth 1 https://github.com/mm-nair/Busy_Beaver.git "$BASE/repo"
fi

# Clone Kissat source once (compiled on the compute node during the job)
[ -d "$BASE/kissat" ] || git clone --depth 1 https://github.com/arminbiere/kissat.git "$BASE/kissat"

# Stage job files & submit
cp "$BASE/repo/hpc/jobs/bb6_sat_far_ctl/"{sat_decider.py,targets_sat.txt,run_sat_192c.slurm} "$BASE/"
cd "$BASE"
sbatch run_sat_192c.slurm
```

*(If `cpu-g2` is busy, use `sbatch -p cpu-g2-mem2x run_sat_192c.slurm` or `sbatch -p ckpt-g2 --requeue run_sat_192c.slurm`.)*

## Monitor & Inspect Results (on Hyak)

```bash
squeue -u $USER
tail -n 25 /gscratch/scrubbed/$USER/busy_beaver/logs/bb6_sat_192c_*.out
grep -E "SOLVED_NONHALT|HALT" /gscratch/scrubbed/$USER/busy_beaver/results/sat_192c_*_summary.tsv
```
