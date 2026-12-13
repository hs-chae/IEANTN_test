#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use the compiler search path of the pinned integrated semantic_closure replay}"
# Rebuild the changed proof roots from the actual checkout. Dependencies are
# supplied by the integrated replay, including the predecessor FFT reductions.
case $(lean --version) in *4.34.0-rc2*) ;; *) exit 2;; esac
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
mkdir -p "$out/OriginalClosure"
export LEAN_PATH="$out:$LEAN_PATH"
(cd ../../hol_bridge && lean -s 65536 -o "$out/FetchedMemory.olean" FetchedMemory.lean)
for m in Logical BitMask Periodic FFTMask FFTApplication FFTVisit FFTGuard FFTTerminal; do
  (cd ../.. && lean -s 65536 -o "$out/OriginalClosure/$m.olean" "OriginalClosure/$m.lean")
done
(cd ../.. && lean -s 65536 OriginalClosure/FFTAudit.lean)
(cd ../.. && lean -s 65536 OriginalClosure/OriginalRows.lean)
for m in Memory FFT; do
  lean -s 65536 -o "$out/$m.olean" "$m.lean" | tee "$out/$m.log"
  if rg 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$out/$m.log"; then exit 1; fi
done
(cd "$out" && leanchecker -v Memory FFT)
