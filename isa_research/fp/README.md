# Independent A64 floating-point artifacts

Run from this directory with its pinned Lean.

```sh
python3 tools/images.py fftw
python3 tools/elf.py inputs/fftw-output.elf fftw_output
lake build FreshFP
lake env lean audit/FoldedFFTW.lean
lake env leanchecker -v FreshFP.Flat
```

For folded FKS2, run `python3 tools/images.py nu`, `lake build FreshFP.Nu`, and `lake env leanchecker -v FreshFP.Nu`. The source form for the scalar load is LDR_D_ldst_pos from ldr_imm_fpsimd.xml in the same pinned Arm archive; the other two encodings are shared with the FFTW theorem.

For the strict run, regenerate the raw images with `python3 tools/strict_images.py`, build `lake build FreshFP.Strict`, then run `python3 tools/strict_certificate.py` to regenerate untrusted checkpoint constants. Build the certificate modules in groups if memory is limited, then `lake build FreshFP.StrictReturn FreshFP.FFTStrict` and `lake env lean audit/StrictAxioms.lean`.

For the 4,959-step strict FFTW numerical body, run `tools/check_fftw.sh`. Direct kernel reductions check every 24-step checkpoint and the extracted little-endian decode table. `python3 tools/coverage.py` regenerates the same-model visit counts.

For the complete fixed scalar FFTW return, run `python3 tools/scalar_image.py`, `lake build FreshFP.Scalar`, and `python3 tools/fft_certificate.py --scalar`. Then run `lake build FreshFP.ScalarComplete FreshFP.ScalarInventory` and `lake env lean audit/ScalarAxioms.lean`. `python3 tools/scalar_coverage.py` regenerates the concrete per-site counts.
