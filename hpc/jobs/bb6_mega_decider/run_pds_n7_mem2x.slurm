#!/bin/bash
#SBATCH --job-name=bb6_pds_n7
#SBATCH --account=stf
#SBATCH --partition=cpu-g2-mem2x
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=48
#SBATCH --mem=32G
#SBATCH --time=03:00:00
#SBATCH --output=logs/bb6_pds_n7_%j.out
#SBATCH --error=logs/bb6_pds_n7_%j.err

# ============================================================================
# JOB #1: Exact Pushdown post* (Stack x 7-state DFA) across ALL 511 unsolved
# BB(6) holdouts (23,836,540 canonical DFAs x 2 orientations x 511 machines
# = 24.36 BILLION exact invariant checks).
#
# Expected runtime on 48 EPYC Genoa cores: ~25-35 minutes.
# Expected peak RAM: < 8 GB (32G requested for generous headroom).
# Hyak etiquette: compiles & runs on compute-node /scr; writes only one
# compact .tar.gz + .tsv to /gscratch/scrubbed/$USER/busy_beaver/results/.
# ============================================================================

set -euo pipefail

WORK_DIR="${SLURM_SUBMIT_DIR:-/gscratch/scrubbed/${USER}/busy_beaver}"
RES_DIR="${WORK_DIR}/results"
mkdir -p "${RES_DIR}" "${WORK_DIR}/logs"

# Prefer fast node-local /scr; fall back to /tmp if unavailable
if [[ -d /scr && -w /scr ]]; then
    SCR_DIR="/scr/${USER}_bb6_pds_n7_${SLURM_JOB_ID}"
else
    SCR_DIR="/tmp/${USER}_bb6_pds_n7_${SLURM_JOB_ID}"
fi
mkdir -p "${SCR_DIR}/out"
trap 'rm -rf "${SCR_DIR}"' EXIT

echo "=== Job ${SLURM_JOB_ID} on $(hostname) ($(date)) ==="
echo "CPUs: ${SLURM_CPUS_PER_TASK} | Work: ${WORK_DIR} | Scratch: ${SCR_DIR}"

module purge || true
module load gcc/15.2.0 2>/dev/null || module load gcc
g++ --version | head -n 1

cp "${WORK_DIR}/enumpds_fast.cpp" "${WORK_DIR}/BB6_unsolved_511.txt" "${SCR_DIR}/"
cd "${SCR_DIR}"

echo "Compiling enumpds_fast on compute node..."
g++ -O3 -march=native -std=c++20 -fopenmp enumpds_fast.cpp -o enumpds_fast

export OMP_NUM_THREADS="${SLURM_CPUS_PER_TASK}"
export OMP_PROC_BIND=spread
export OMP_PLACES=cores

echo "Running Pushdown post* n=7 across all 511 unsolved BB(6) holdouts..."
./enumpds_fast \
    --input "${SCR_DIR}/BB6_unsolved_511.txt" \
    --outdir "${SCR_DIR}/out" \
    --min-n 7 --max-n 7 \
    --threads "${SLURM_CPUS_PER_TASK}"

TAG="pds_n7_${SLURM_JOB_ID}"
cp "${SCR_DIR}/out/summary_pds.tsv" "${RES_DIR}/${TAG}_summary.tsv"
tar -czf "${RES_DIR}/${TAG}.tar.gz" -C "${SCR_DIR}/out" .

echo ""
echo "========================================================================"
echo "DONE! Results saved to:"
echo "  ${RES_DIR}/${TAG}.tar.gz"
echo "  ${RES_DIR}/${TAG}_summary.tsv"
echo "=== SOLVED HOLDOUTS (if any) ==="
grep -v "UNDECIDED" "${RES_DIR}/${TAG}_summary.tsv" || true
echo "========================================================================"
