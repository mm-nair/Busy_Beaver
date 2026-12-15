#!/usr/bin/env bash
set -euo pipefail

# Scaffolds an isolated problem directory under problems/<slug>/ and a matching
# Lean 4 library stub under formal/<LeanLib>.lean + formal/<LeanLib>/.
#
# Usage:
#   ./scripts/new_problem.sh <slug> <LeanLib> "<Display Title>" "<TM Spec>"
# Example:
#   ./scripts/new_problem.sh m-1RB1LF_1LC1RD M1RB1LF1LC1RD "BB(6) m-1RB1LF_1LC1RD" "1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC"
#   ./scripts/new_problem.sh antihydra Antihydra "Antihydra (BB(6))" "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"

if [[ $# -lt 4 ]]; then
  echo "Usage: $0 <slug> <LeanLib> \"<Display Title>\" \"<TM Spec>\"" >&2
  exit 2
fi

SLUG="$1"
LEAN_LIB="$2"
TITLE="$3"
TM_SPEC="$4"

if [[ ! "$SLUG" =~ ^[A-Za-z0-9][A-Za-z0-9_-]*$ ]]; then
  echo "ERROR: slug must match ^[a-z0-9][a-z0-9_-]*\$ (got '$SLUG')" >&2
  exit 1
fi
if [[ ! "$LEAN_LIB" =~ ^[A-Z][A-Za-z0-9_]*$ ]]; then
  echo "ERROR: LeanLib must be PascalCase matching ^[A-Z][A-Za-z0-9_]*\$ (got '$LEAN_LIB')" >&2
  exit 1
fi

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TARGET_DIR="$REPO_ROOT/problems/$SLUG"
TEMPLATE_DIR="$REPO_ROOT/problems/_template"
LEAN_ROOT="$REPO_ROOT/formal/${LEAN_LIB}.lean"
LEAN_DIR="$REPO_ROOT/formal/${LEAN_LIB}"

if [[ -e "$TARGET_DIR" ]]; then
  echo "ERROR: $TARGET_DIR already exists." >&2
  exit 1
fi
if [[ -e "$LEAN_ROOT" || -e "$LEAN_DIR" ]]; then
  echo "ERROR: formal/${LEAN_LIB}(.lean) already exists." >&2
  exit 1
fi

cp -r "$TEMPLATE_DIR" "$TARGET_DIR"
mkdir -p "$LEAN_DIR"

while IFS= read -r -d '' file; do
  content="$(<"$file")"
  content="${content//__SLUG__/$SLUG}"
  content="${content//__LEAN_LIB__/$LEAN_LIB}"
  content="${content//__TITLE__/$TITLE}"
  content="${content//__TM_SPEC__/$TM_SPEC}"
  printf '%s\n' "$content" > "$file"
done < <(find "$TARGET_DIR" -type f ! -name '.gitkeep' -print0)

cat > "$LEAN_ROOT" <<EOF
/-!
# ${TITLE} (\`${TM_SPEC}\`)

Root import and transitive-check manifest for \`${LEAN_LIB}\`.
Import problem modules from \`formal/${LEAN_LIB}/\` below and add
\`#print axioms <TheoremName>\` for every exported theorem.
-/

namespace ${LEAN_LIB}

/-- Placeholder sentinel; replace with real problem theorems and update MIN_AXIOM_AUDITS. -/
theorem lib_ready : True := trivial

end ${LEAN_LIB}

#print axioms ${LEAN_LIB}.lib_ready
EOF

chmod +x "$TARGET_DIR/verify.sh"

cat <<EOF
Scaffolded problem '$SLUG' (Lean library '$LEAN_LIB'):
  - problems/$SLUG/
  - formal/${LEAN_LIB}.lean
  - formal/${LEAN_LIB}/

Next steps on your problem branch:
  1. Add to formal/lakefile.toml (append at bottom to minimize merge conflicts):
       [[lean_lib]]
       name = "${LEAN_LIB}"
  2. Add an entry for '${SLUG}' in PROBLEMS.md when opening a PR or claiming work.
  3. Verify locally:
       ./scripts/verify_all.sh --problem ${SLUG}
EOF
