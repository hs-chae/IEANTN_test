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
