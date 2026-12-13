#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
: "${1:?pass the extracted official XML directory}"
python3 scripts/extract.py "$1"
sha256sum input/primecover.elf
lean --version
lake build
lake env leanchecker -v ISAIndependent
lake env lean audit/Axioms.lean
