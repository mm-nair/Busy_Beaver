#!/bin/bash
#SBATCH --job-name=bb6_mega_511
#SBATCH --account=stf
#SBATCH --partition=cpu-g2-mem2x
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=48
#SBATCH --mem=512G
#SBATCH --time=08:00:00
#SBATCH --output=logs/bb6_mega_511_%j.out
#SBATCH --error=logs/bb6_mega_511_%j.err

# ============================================================================
# JOB #2: Massive-RAM 4-Engine BB(6) Decider across ALL 511 unsolved holdouts:
#   1. Phase-Shifted Bigram CPS up to B=6 (4096 bigrams x 6 phases)
#   2. Adaptive CEGAR Context-Tree CTL up to 1024x1024 leaves, 200 iters
#   3. Forward-Pruned Deep Backward Reasoning (fwd=7, depth=100, frontier=8M)
#   4. Multi-Wall Chain-Accelerated MacroRLE (p=2..8, 25M macro steps)
#
# Uses cpu-g2-mem2x (512G RAM requested; ~100G worst-case peak across 48 cores)
# so it NEVER OOM-dies. Compiles & runs on node-local /scr; saves 1 compact
# tarball + summary TSV to /gscratch/scrubbed/$USER/busy_beaver/results/.
# ============================================================================

set -euo pipefail

WORK_DIR="${SLURM_SUBMIT_DIR:-/gscratch/scrubbed/${USER}/busy_beaver}"
RES_DIR="${WORK_DIR}/results"
mkdir -p "${RES_DIR}" "${WORK_DIR}/logs"

if [[ -d /scr && -w /scr ]]; then
    SCR_DIR="/scr/${USER}_bb6_mega_${SLURM_JOB_ID}"
else
    SCR_DIR="/tmp/${USER}_bb6_mega_${SLURM_JOB_ID}"
fi
mkdir -p "${SCR_DIR}/out"
trap 'rm -rf "${SCR_DIR}"' EXIT

echo "=== Job ${SLURM_JOB_ID} on $(hostname) ($(date)) ==="
echo "CPUs: ${SLURM_CPUS_PER_TASK} | Mem: ${SLURM_MEM_PER_NODE:-512G} | Scratch: ${SCR_DIR}"

module purge || true
module load gcc/15.2.0 2>/dev/null || module load gcc
g++ --version | head -n 1

cp "${WORK_DIR}/bb6_mega_decider.cpp" "${WORK_DIR}/BB6_unsolved_511.txt" "${SCR_DIR}/"
cd "${SCR_DIR}"

echo "Compiling bb6_mega_decider on compute node..."
g++ -O3 -march=native -std=c++20 -fopenmp bb6_mega_decider.cpp -o bb6_mega_decider

export OMP_NUM_THREADS="${SLURM_CPUS_PER_TASK}"
export OMP_PROC_BIND=spread
export OMP_PLACES=cores

echo "Running 4-engine massive-RAM decider across all 511 unsolved BB(6) holdouts..."
./bb6_mega_decider \
    --input "${SCR_DIR}/BB6_unsolved_511.txt" \
    --outdir "${SCR_DIR}/out" \
    --threads "${SLURM_CPUS_PER_TASK}" \
    --max-b 6 \
    --ctl-init-depth 5 \
    --ctl-max-leaves 1024 \
    --ctl-iters 200 \
    --ctl-max-states 2000000 \
    --bbr-fwd 8 \
    --bbr-depth 100 \
    --bbr-max-frontier 8000000 \
    --macro-steps 25000000

TAG="mega_511_${SLURM_JOB_ID}"
cp "${SCR_DIR}/out/summary.tsv" "${RES_DIR}/${TAG}_summary.tsv"
tar -czf "${RES_DIR}/${TAG}.tar.gz" -C "${SCR_DIR}/out" .

echo ""
echo "========================================================================"
echo "DONE! Results saved to:"
echo "  ${RES_DIR}/${TAG}.tar.gz"
echo "  ${RES_DIR}/${TAG}_summary.tsv"
echo "=== SOLVED HOLDOUTS (if any) ==="
grep -v "UNDECIDED" "${RES_DIR}/${TAG}_summary.tsv" || true
echo "========================================================================"
