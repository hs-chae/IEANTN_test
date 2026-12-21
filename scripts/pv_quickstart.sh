#!/usr/bin/env bash
# Quick start for the IEANTN program-verification checkout (docs/pv/README.md).
#
#   bash scripts/pv_quickstart.sh            # all steps
#   PV_SKIP_BUILD=1 bash scripts/pv_quickstart.sh   # metadata checks only (about 20 s)
#
# Steps: Mathlib cache, core build, the worked example (Solutions/FKS2Numerics.v5), its build record re-derived and
# compared with the committed one, and the repository's own `check`. The tree is left as it was found: the re-derived
# build record is compared in a temporary file and the committed one is restored.
# Needs: git, elan (lake), python3 with pyyaml. Network for `lake exe cache get` unless ~/.cache/mathlib already holds
# the files. No GPU.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"
PY=${PYTHON:-python3}
say() { printf '\n== %s (%s)\n' "$1" "$(date -u +%H:%M:%S)"; }
fail() { echo "QUICKSTART FAILED: $1"; exit 1; }

command -v lake >/dev/null || fail "lake not found (install elan: https://github.com/leanprover/elan)"
$PY -c "import yaml" 2>/dev/null || fail "python3 needs pyyaml (pip install pyyaml)"
echo "checkout $(git rev-parse --short HEAD) on $(git rev-parse --abbrev-ref HEAD); toolchain $(cat lean-toolchain)"

if [ -z "${PV_SKIP_BUILD:-}" ]; then
  say "1. Mathlib cache (root workspace)"
  lake exe cache get || fail "lake exe cache get"
  say "2. core build (statements, vocabulary, challenges)"
  T=$(date +%s); lake build || fail "core lake build"; echo "core build: $(( $(date +%s) - T )) s"
  say "3. worked example: Solutions/FKS2Numerics.v5 (its own Lake workspace, so it needs its own cache step)"
  ( cd Solutions/FKS2Numerics.v5 && lake exe cache get && T=$(date +%s) &&
    lake build Solution FKS2Table4.Replay FKS2Table4.Comparison && echo "example build: $(( $(date +%s) - T )) s" ) \
    || fail "worked example build"
  say "4. re-derive the build record of FKS2Numerics.v5.numerical_pi and compare with the committed one"
  REC=build-records/FKS2Numerics.v5.numerical_pi.json
  SAVED=$(mktemp); cp "$REC" "$SAVED"
  $PY scripts/ieantn.py build-record FKS2Numerics.v5 --conclusion numerical_pi || { cp "$SAVED" "$REC"; fail "build-record"; }
  $PY - "$SAVED" "$REC" <<'EOF' || { cp "$SAVED" "$REC"; fail "re-derived build record differs from the committed one"; }
import json, sys
old, new = (json.load(open(p)) for p in sys.argv[1:3])
keys = ["status", "statement_matches_challenge", "statement", "axioms", "theorem", "conclusion"]
diff = [k for k in keys if old.get(k) != new.get(k)]
print("committed:", {k: old.get(k) for k in ("status", "statement_matches_challenge")}, "axioms", old.get("axioms"))
print("re-derived:", {k: new.get(k) for k in ("status", "statement_matches_challenge")}, "axioms", new.get("axioms"))
sys.exit(1 if diff or new.get("status") != "passed" else 0)
EOF
  cp "$SAVED" "$REC"; rm -f "$SAVED"
  echo "build record: re-derived record agrees with the committed one (status, statement, axioms)"
fi

say "5. repository check (scripts/ieantn.py check)"
OUT=$(mktemp); $PY scripts/ieantn.py check > "$OUT" 2>&1; E=$?
FAILED=$(grep -E '^FAIL ' "$OUT" | sed 's/^FAIL //' | sort | tr '\n' ';')
grep -E '^(ok|FAIL) ' "$OUT"
echo "check exit $E; failing sections: ${FAILED:-none}"
EXPECTED="computations and build records;receipt provenance;"
if [ "$E" -ne 0 ] && [ "$FAILED" != "$EXPECTED" ]; then
  echo "check fails in a section not documented in docs/pv/README.md; see $OUT"; exit 1
fi
[ "$E" -ne 0 ] && echo "only the two documented sections fail (docs/pv/README.md, 'Known gaps')"
rm -f "$OUT"
echo; echo "QUICKSTART OK"
