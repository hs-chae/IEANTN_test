# Independent A64 floating-point artifacts

Run from this directory with its pinned Lean.

```sh
python3 tools/images.py fftw
python3 tools/elf.py inputs/fftw-output.elf fftw_output
lake build FreshFP
lake env lean audit/FoldedFFTW.lean
lake env leanchecker -v FreshFP.Flat
```
