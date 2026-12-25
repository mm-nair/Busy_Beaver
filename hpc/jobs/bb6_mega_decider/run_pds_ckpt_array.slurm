#!/bin/bash
#SBATCH --job-name=bb6_pds_ckpt
#SBATCH --account=stf
#SBATCH --partition=ckpt-all
#SBATCH --requeue
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=16
#SBATCH --mem=16G
#SBATCH --time=04:00:00
#SBATCH --array=0-9
#SBATCH --output=logs/bb6_pds_ckpt_%A_%a.out
#SBATCH --error=logs/bb6_pds_ckpt_%A_%a.err

# ============================================================================
# OPTIONAL / WAVE-2: Sharded Pushdown post* on Hyak's idle ckpt-all partition!
#
# Default (N_DFA=7, 10 shards): runs all 511 holdouts at n=7 in ~7-10 min per
# shard using idle checkpoint CPUs (great if cpu-g2-mem2x is busy).
#
# To launch WAVE-2 at n=8 (1+ TRILLION pushdown proofs across 40 shards!):
#   sbatch --array=0-39 --mem=32G --export=ALL,N_DFA=8,N_SHARDS=40 run_pds_ckpt_array.slurm
# ============================================================================

set -euo pipefail

N_DFA="${N_DFA:-7}"
N_SHARDS="${N_SHARDS:-10}"
SHARD_ID="${SLURM_ARRAY_TASK_ID}"

WORK_DIR="${SLURM_SUBMIT_DIR:-/gscratch/scrubbed/${USER}/busy_beaver}"
RES_DIR="${WORK_DIR}/results/ckpt_n${N_DFA}_${SLURM_ARRAY_JOB_ID}"
mkdir -p "${RES_DIR}" "${WORK_DIR}/logs"

# Skip if this shard already completed before a preemption requeue
DONE_MARKER="${RES_DIR}/shard_${SHARD_ID}.done"
if [[ -f "${DONE_MARKER}" ]]; then
    echo "Shard ${SHARD_ID}/${N_SHARDS} already completed; exiting cleanly."
    exit 0
fi

if [[ -d /scr && -w /scr ]]; then
    SCR_DIR="/scr/${USER}_bb6_pds_n${N_DFA}_${SLURM_ARRAY_JOB_ID}_${SHARD_ID}"
else
    SCR_DIR="/tmp/${USER}_bb6_pds_n${N_DFA}_${SLURM_ARRAY_JOB_ID}_${SHARD_ID}"
fi
mkdir -p "${SCR_DIR}/out"
trap 'rm -rf "${SCR_DIR}"' EXIT

echo "=== Array ${SLURM_ARRAY_JOB_ID}[${SHARD_ID}/${N_SHARDS}] n=${N_DFA} on $(hostname) ($(date)) ==="

module purge || true
module load gcc/15.2.0 2>/dev/null || module load gcc

cp "${WORK_DIR}/enumpds_fast.cpp" "${WORK_DIR}/BB6_unsolved_511.txt" "${SCR_DIR}/"
cd "${SCR_DIR}"

g++ -O3 -march=native -std=c++20 -fopenmp enumpds_fast.cpp -o enumpds_fast

export OMP_NUM_THREADS="${SLURM_CPUS_PER_TASK}"
export OMP_PROC_BIND=spread
export OMP_PLACES=cores

./enumpds_fast \
    --input "${SCR_DIR}/BB6_unsolved_511.txt" \
    --outdir "${SCR_DIR}/out" \
    --min-n "${N_DFA}" --max-n "${N_DFA}" \
    --dfa-shard "${SHARD_ID}" --dfa-nshards "${N_SHARDS}" \
    --threads "${SLURM_CPUS_PER_TASK}"

cp "${SCR_DIR}/out/summary_pds.tsv" "${RES_DIR}/shard_${SHARD_ID}_summary.tsv"
if ls "${SCR_DIR}/out/proofs/"*.json >/dev/null 2>&1; then
    tar -czf "${RES_DIR}/shard_${SHARD_ID}_proofs.tar.gz" -C "${SCR_DIR}/out" proofs
fi
touch "${DONE_MARKER}"

echo "=== Shard ${SHARD_ID} SOLVED (if any) ==="
grep -v "UNDECIDED" "${RES_DIR}/shard_${SHARD_ID}_summary.tsv" || true
