# UW Hyak (Klone) HPC Workflow & Etiquette Guide

This directory contains self-contained, turnkey Slurm job packages for running high-memory / high-CPU / GPU Busy Beaver computations on **University of Washington's Hyak Klone cluster** under the **`stf`** (Research Computing Club) account.

---

## 1. Available Resources (`stf` Account on Klone)

| Partition | Max Per Node | Best For | Preemptible? |
|---|---|---|---|
| `cpu-g2-mem2x` | 192 AMD EPYC Genoa cores, **3,072 GB RAM** | **Primary target** for massive RAM deciders (CEGAR-CTL, Deep BBR, CPS, SAT, large Lean builds) | No (`stf` priority) |
| `cpu-g2` | 192 AMD EPYC Genoa cores, **1,536 GB RAM** | Multi-core CPU sweeps & Lean builds | No (`stf` priority) |
| `gpu-l40s` | 128 cores, 1,536 GB RAM, **8× NVIDIA L40S (48 GB VRAM)** | GPU-accelerated counter / halting searches (CUDA) | No (`stf` priority) |
| `gpu-l40` | 128 cores, 1,536 GB RAM, **8× NVIDIA L40 (48 GB VRAM)** | Secondary GPU workloads | No (`stf` priority) |
| `compute-hugemem` | 40 Intel cores, 750 GB RAM | Legacy G1 high-memory jobs | No (`stf` priority) |
| `compute` | 40 Intel cores, 192 GB RAM | Small CPU jobs | No (`stf` priority) |
| `ckpt-all` | Mixed G1/G2 idle pool across cluster | Embarrassingly parallel array sweeps with `< 3.5h` chunks + `--requeue` | **Yes** (CPU: 4–5h, GPU: 8–9h) |

> **Architecture note**: G1 (`compute`, `ckpt`) nodes are Intel; G2 (`cpu-g2*`, `gpu-l40*`, `ckpt-g2`) nodes are AMD EPYC Genoa. Always compile C/C++/Rust binaries **inside the compute job** (never on the login node, and never reuse a `-march=native` binary compiled on G1 on a G2 node or vice versa).

---

## 2. Hyak Guidelines & Cluster Etiquette (Strictly Enforced)

1. **NEVER compute or compile on login nodes (`klone-login*`)**:
   - Login nodes are shared and monitored by **Arbiter 3**, which silently throttles or kills compute/compilation workloads.
   - All compilation (`g++`, `cargo`, `lake`, `apptainer`) and execution happens **inside `sbatch` jobs** on compute nodes.
   - Login nodes are strictly for `scp`/data transfer (40 Gbps uplink!), `sbatch`, `squeue`, `scancel`, `sacct`, and lightweight shell commands.
2. **NEVER put jobs, caches, or environments in `$HOME` (`~`)**:
   - `$HOME` has a hard **10 GB** quota.
   - All job files, inputs, and outputs live in **`/gscratch/scrubbed/$USER/busy_beaver/`** (5 TB quota, auto-purged after 21 days untouched).
3. **Protect shared `/gscratch` I/O**:
   - Write all intermediate scratch/temp files to node-local NVMe SSD (`/scr` or `$TMPDIR`), which is automatically wiped when the job ends.
   - NEVER write thousands of tiny files directly to `/gscratch` (heavy metadata load triggers cluster-wide `ckpt` throttling!).
   - Pack job outputs into a **single `.tar.gz` bundle** + compact `summary.tsv` in `/gscratch/scrubbed/$USER/busy_beaver/results/`.
4. **Always request `--nodes=1` for shared-memory OpenMP/Python/Lean jobs**:
   - Prevents Slurm from splitting cores across separate physical servers.
5. **No backups on Klone**:
   - `/gscratch` is **not backed up**. Copy important results back to this git repo immediately after job completion.
6. **Clean up after retrieving results**:
   - Delete finished scratch folders on `/gscratch/scrubbed/$USER/busy_beaver/` once results are safely downloaded, and check disk/inode usage with `hyakstorage`.
7. **Monthly maintenance**:
   - Klone has monthly maintenance (typically the 2nd Tuesday of the month). Jobs whose `--time` overlaps a reservation will stay pending until after maintenance; keep `--time` reasonable (e.g., `04:00:00`–`08:00:00`).

---

## 3. Standard Proxy Workflow (4 Steps)

Every job in `hpc/jobs/<job_name>/` includes a copy-paste `PROXY_INSTRUCTIONS.md`:

1. **Upload** (from local machine -> Klone login node):
   ```bash
   ssh mmnair01@klone.hyak.uw.edu "mkdir -p /gscratch/scrubbed/mmnair01/busy_beaver/jobs"
   scp -r hpc/jobs/<job_name> mmnair01@klone.hyak.uw.edu:/gscratch/scrubbed/mmnair01/busy_beaver/jobs/
   ```
2. **Submit** (on Klone login node):
   ```bash
   cd /gscratch/scrubbed/mmnair01/busy_beaver/jobs/<job_name>
   sbatch run_stf_mem2x.slurm
   ```
3. **Monitor** (on Klone login node):
   ```bash
   squeue -u mmnair01
   # After completion, inspect efficiency (peak RAM & runtime):
   sacct -j <JOB_ID> --format=JobID,State,Elapsed,MaxRSS,AllocCPUS
   ```
4. **Return results & clean up** (from local machine):
   ```bash
   mkdir -p scratch/hyak_results/<job_name>
   scp mmnair01@klone.hyak.uw.edu:/gscratch/scrubbed/mmnair01/busy_beaver/results/<job_name>_results.tar.gz scratch/hyak_results/<job_name>/
   # Optional cleanup on Hyak once downloaded:
   ssh mmnair01@klone.hyak.uw.edu "rm -rf /gscratch/scrubbed/mmnair01/busy_beaver/jobs/<job_name>"
   ```

Then simply tell the agent: *"Results downloaded to `scratch/hyak_results/<job_name>/`"* (or paste the `summary.tsv` / terminal output).
