# UW Hyak (Klone) Copy-Paste Proxy Instructions (`mmnair01`)

You do **not** need to understand any Busy Beaver math. Just follow Steps 1–5 below to run the jobs on Hyak Klone and drop the tiny result files back into this repo so I can analyze them and formalize any solved holdouts in Lean 4.

---

## Step 1 — Upload the job folder to Hyak `/gscratch/scrubbed` (from your local machine)

Run this from your **local terminal** (never store jobs in `$HOME` on Hyak because `$HOME` has a 10 GB limit; `/gscratch/scrubbed/$USER` has 5 TB):

```bash
ssh hyak "mkdir -p /gscratch/scrubbed/mmnair01/busy_beaver/logs /gscratch/scrubbed/mmnair01/busy_beaver/results"

scp /mnt/harddrive/Projects/Scraps/Busy_Beaver/hpc/jobs/bb6_mega_decider/{enumpds_fast.cpp,bb6_mega_decider.cpp,BB6_unsolved_511.txt,run_pds_n7_mem2x.slurm,run_mega_mem2x.slurm,run_pds_ckpt_array.slurm} \
    hyak:/gscratch/scrubbed/mmnair01/busy_beaver/
```

---

## Step 2 — Submit Job #1 (and optionally Job #2) on Hyak

SSH into Klone and submit from `/gscratch/scrubbed/mmnair01/busy_beaver`.
*(Do **NOT** compile or run anything directly on the login node — the Slurm scripts compile automatically on the compute node's local `/scr` disk.)*

```bash
ssh hyak
cd /gscratch/scrubbed/mmnair01/busy_beaver

# JOB #1 (Fast, ~25-35 min, 48 CPUs, 32G RAM):
# Exhaustive 7-state Pushdown post* across all 511 unsolved BB(6) holdouts (24.36 billion checks)
sbatch run_pds_n7_mem2x.slurm

# JOB #2 (Heavier, ~1-4 hrs, 48 CPUs, 512G RAM — submit now or right after Job #1 finishes):
# Massive-RAM 4-engine sweep (Bigram CPS B=6 + CEGAR-CTL 1024x1024 + Pruned BBR 8M frontier + Multi-Wall MacroRLE)
sbatch run_mega_mem2x.slurm
```

> **Tip if `cpu-g2-mem2x` is busy (Job #1 sits in `PD` queue):**
> Cancel Job #1 (`scancel <JOBID>`) and run the checkpoint-partition array version instead (~10 min across 10 idle `ckpt-all` shards):
> ```bash
> sbatch run_pds_ckpt_array.slurm
> ```

---

## Step 3 — Monitor progress (polite polling, no tight loops)

```bash
squeue -u mmnair01
# Once running, peek at live output:
tail -n 20 logs/bb6_pds_n7_*.out
tail -n 20 logs/bb6_mega_511_*.out
```

When `squeue -u mmnair01` shows the job is gone (finished), check the end of the `.out` log:
```bash
tail -n 15 logs/bb6_pds_n7_*.out
tail -n 15 logs/bb6_mega_511_*.out
```
If **any** holdout was solved, you'll see a `SOLVED` line right under `=== SOLVED HOLDOUTS ===`!

---

## Step 4 — Copy results back to this repo (from your local machine)

Run this on your **local terminal**:

```bash
mkdir -p /mnt/harddrive/Projects/Scraps/Busy_Beaver/hpc/results
scp "hyak:/gscratch/scrubbed/mmnair01/busy_beaver/results/*" \
    /mnt/harddrive/Projects/Scraps/Busy_Beaver/hpc/results/
```

Then just tell me **"results are in `hpc/results/`"** (or paste the `=== SOLVED HOLDOUTS ===` lines) — I'll unpack them, inspect every hit/near-miss, formalize any solved holdout in Lean 4, and design the next wave if needed!

---

## Step 5 — Hyak cleanup etiquette (once results are safely copied back)

Every job automatically wipes its compute-node `/scr` directory on exit. Once you've copied `results/*` back locally (or whenever we finish a wave), free `/gscratch/scrubbed` space cleanly:

```bash
ssh hyak "rm -rf /gscratch/scrubbed/mmnair01/busy_beaver/results/* /gscratch/scrubbed/mmnair01/busy_beaver/logs/*"
```
*(Or remove the entire `/gscratch/scrubbed/mmnair01/busy_beaver` folder when we're completely done.)*

## Holdout list corrections

[OBSERVATION] The 511-machine input is a historical snapshot. These IDs match blank-tape theorem statements in busycoq at commit `fbb758736ad55699bba8c4262d6ab36ff7ae5fd7`. This source check did not rerun Coq. The list below is partial.

| Input IDs | Upstream result | Coq source |
|---|---|---|
| 436 | halt | [Return436.v](https://github.com/ccz181078/busycoq/blob/fbb758736ad55699bba8c4262d6ab36ff7ae5fd7/verify/Return436.v) |
| 485 | halt | [Halt_1RB1LB_1RC0RD.v](https://github.com/ccz181078/busycoq/blob/fbb758736ad55699bba8c4262d6ab36ff7ae5fd7/verify/Halt_1RB1LB_1RC0RD.v) |
| 493 | halt | [Sk1_106.v](https://github.com/ccz181078/busycoq/blob/fbb758736ad55699bba8c4262d6ab36ff7ae5fd7/verify/Sk1_106.v) |
| 122, 335, 161, 234 | nonhalt | [SOC199.v](https://github.com/ccz181078/busycoq/blob/fbb758736ad55699bba8c4262d6ab36ff7ae5fd7/verify/SOC199.v) |
| 59, 73, 348 | nonhalt | [SOBC157.v](https://github.com/ccz181078/busycoq/blob/fbb758736ad55699bba8c4262d6ab36ff7ae5fd7/verify/SOBC157.v) |

[INFORMAL-PROOF] For 493 the source swaps every L and R. Reflecting cell indices through zero preserves the blank start, scanned symbol, write and next state at each step. The reflected head moves in the opposite direction, so both machines halt together. All other entries match directly.
