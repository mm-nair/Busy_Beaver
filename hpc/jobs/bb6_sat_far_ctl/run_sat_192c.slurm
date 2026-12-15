#!/bin/bash
#SBATCH --job-name=bb6_sat_192c
#SBATCH --account=stf
#SBATCH --partition=cpu-g2
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=192
#SBATCH --mem=256G
#SBATCH --time=06:00:00
#SBATCH --output=logs/bb6_sat_192c_%j.out
#SBATCH --error=logs/bb6_sat_192c_%j.err

# ============================================================================
# JOB #3: 192-Core Parallel Kissat SAT-FAR & Two-DFA SAT-CTL Decider Sweep
# Targets: #10 (m-1RB1LF_1LC1RD), #431 (m-1RB0RE_1LC0RA), #167 (m-1RB1LA_1LC1RD),
#          and all 22 log-growth holdouts with no upstream reduction.
#
# Runs 192 independent Kissat CDCL solvers in parallel (1 per EPYC Genoa core).
# Every SAT hit is independently re-verified by exact closure before saving
# a Lean-ready JSON certificate to results/.
# ============================================================================

set -euo pipefail

WORK_DIR="${SLURM_SUBMIT_DIR:-/gscratch/scrubbed/${USER}/busy_beaver}"
RES_DIR="${WORK_DIR}/results"
mkdir -p "${RES_DIR}" "${WORK_DIR}/logs"

if [[ -d /scr && -w /scr ]]; then
    SCR_DIR="/scr/${USER}_bb6_sat_${SLURM_JOB_ID}"
else
    SCR_DIR="/tmp/${USER}_bb6_sat_${SLURM_JOB_ID}"
fi
mkdir -p "${SCR_DIR}/out"
trap 'rm -rf "${SCR_DIR}"' EXIT

echo "=== Job ${SLURM_JOB_ID} on $(hostname) ($(date)) ==="
echo "CPUs: ${SLURM_CPUS_PER_TASK} | Work: ${WORK_DIR} | Scratch: ${SCR_DIR}"

module purge || true
module load gcc/15.2.0 2>/dev/null || module load gcc
module load python/3.12 2>/dev/null || module load python3 2>/dev/null || true
python3 --version

# Build Kissat on compute-node /scr (never compile on login node!)
cp -r "${WORK_DIR}/kissat" "${SCR_DIR}/kissat"
cd "${SCR_DIR}/kissat"
./configure --quiet
make -j "${SLURM_CPUS_PER_TASK}" kissat
KISSAT="${SCR_DIR}/kissat/build/kissat"
"${KISSAT}" --version

cp "${WORK_DIR}/sat_decider.py" "${WORK_DIR}/targets_sat.txt" "${SCR_DIR}/"
cd "${SCR_DIR}"

export TMPDIR="${SCR_DIR}"
python3 sat_decider.py \
    --targets "${SCR_DIR}/targets_sat.txt" \
    --outdir "${SCR_DIR}/out" \
    --solver "${KISSAT}" \
    --workers "${SLURM_CPUS_PER_TASK}" \
    --far-sizes "7,8,9,10,11,12,13,14" \
    --ctl-sizes "9,10,11,12,13,14" \
    --start-steps 2000 \
    --timeout 1800

TAG="sat_192c_${SLURM_JOB_ID}"
cp "${SCR_DIR}/out/summary.tsv" "${RES_DIR}/${TAG}_summary.tsv"
tar -czf "${RES_DIR}/${TAG}.tar.gz" -C "${SCR_DIR}/out" .

echo ""
echo "========================================================================"
echo "DONE! Results saved to:"
echo "  ${RES_DIR}/${TAG}.tar.gz"
echo "  ${RES_DIR}/${TAG}_summary.tsv"
echo "=== SOLVED HOLDOUTS (if any) ==="
grep -E "SOLVED_NONHALT|HALT" "${RES_DIR}/${TAG}_summary.tsv" || true
echo "========================================================================"
