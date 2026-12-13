#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 tools/fft_image.py
lake build FreshFP.FFTEntry FreshFP.FFTReplay
python3 tools/fft_certificate.py
for ((start=0; start<18; start+=2)); do
  lake build "FreshFP.FFTCertificates.Block$start" "FreshFP.FFTCertificates.Block$((start+1))"
done
lake build FreshFP.FFTComplete
lake env lean audit/FFTCompleteAxioms.lean
