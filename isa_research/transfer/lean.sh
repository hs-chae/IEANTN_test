#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2
dm=${DM_ROOT:-/tmp/lcm-isa-upstream-1212/arm64-semantics}
fresh=${FRESH_ROOT:-/tmp/primecover-independent-1213}
out=${TRANSFER_OUT:-/tmp/isa-transfer-1213-oleans}
mkdir -p "$out/Transfer" "$out/ProofLib/BV"
app=${FRESH_APP_ROOT:-/tmp/primecover-independent-app-1213}
mkdir -p "$out/ISAIndependent"
for artifact in "$fresh"/.lake/build/lib/lean/ISAIndependent.*; do
  ln -sfn "$artifact" "$out/"
done
for artifact in "$fresh"/.lake/build/lib/lean/ISAIndependent/*; do
  ln -sfn "$artifact" "$out/ISAIndependent/"
done
for artifact in "$app"/.lake/build/lib/lean/ISAIndependent/Application*; do
  ln -sfn "$artifact" "$out/ISAIndependent/"
done
export LEAN_PATH="$out:${FRESH_APP_ROOT:-/tmp/primecover-independent-app-1213}/.lake/build/lib/lean:$fresh/.lake/build/lib/lean:$dm/Arm64/.lake/build/lib/lean${TRANSFER_EXTRA_LEAN_PATH:+:$TRANSFER_EXTRA_LEAN_PATH}"
if [[ ! -f "$out/ProofLib/BV/Flags.olean" ]]; then
  lean -R "$dm" -o "$out/ProofLib/BV/Flags.olean" "$dm/ProofLib/BV/Flags.lean"
fi
if [[ $1 == --checker ]]; then
  shift
  exec leanchecker -v "$@"
fi
if [[ $1 == --scratch ]]; then
  shift
  exec lean "$@"
fi
exec lean -o "$out/$1.olean" "$1.lean"
