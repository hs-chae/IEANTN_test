# Folded FFTW under the original AWS HOL Light ARM model

The HOL Light kernel proves that all 17 binary64 coefficient words match the numerical reference after exactly 26 original `arm` steps from the linked `fftw_output` symbol, including its final `RET`. The result occupies 136 bytes. The theorem allows any LR and any initial output contents.

## Public statements

- `FFTW_FOLDED_ORIGINAL_26` in [final.ml](final.ml) proves [the full postcondition](public_goal.ml). Its entry predicates require the 104 ELF code bytes at PC `0x400088`, the 128 ELF constant bytes at `0x420000`, the output pointer X0 at `0x440000`, and X30 equal to the caller’s LR. At step 26 PC equals that LR. The frame allows changes to PC, X8, Q0–Q2, the 136 output bytes and the model’s event trace. It preserves all other represented components, including NZCV and SP.
- `FFTW_FOLDED_ORIGINAL_ENTRY` in [witness.ml](witness.ml) constructs a caller satisfying every entry predicate for arbitrary LR and arbitrary underlying state. It installs the ELF code, constants and specified registers.
- [proof.ml](proof.ml) uses the upstream `ARM_MK_EXEC_RULE`, `ARM_SIM_TAC` and `ensures_n` rules. Four pairs of closed, kernel-proved memory disjointness facts allow the stock simulator to read both halves of each paired SIMD store. [fft_data.ml](fft_data.ml) reconstructs the constant-pool readbacks from the full byte list. The public output words are generated independently from the numerical reference.

The code executes eight ADRPs, eight 128-bit loads, four paired 128-bit stores, four move-wide instructions, one 64-bit store and one RET. The first 16 coefficients come from the constant pool. Four move-wide instructions materialize coefficient 16. The procedure performs zero floating-point arithmetic operations. The original `armstate` represents SIMD registers and NZCV. It has no FPCR or FPSR. The current theorem covers this folded whole procedure at a fixed output address.

## Inputs and replay

The compiler-validation artifacts are pinned by commit `0d24bff350f409b89e80e781edcfa56eeea22203`. The SHA-256 of [fftw-output.elf](../fp/inputs/fftw-output.elf) is `91545fcab63699326eac336d0438198d7f77aa4957b12faceb0dd9e7acd3aa5d`. The SHA-256 of [the 17-word numerical reference](../fp/inputs/fftw-fixed-native.txt) is `6e3fb5a7b4519386f02d2f058606cb55db58d30c16949bded025416d4efa49ca`.

Use a clean [s2n-bignum](https://github.com/awslabs/s2n-bignum/tree/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0) checkout and a clean, built [HOL Light](https://github.com/jrh13/hol-light/tree/a4e3638841f84c246c7fd58f092f1f2734a0514d) checkout at those revisions. With the HOL build’s OCaml environment active, run the following from this directory.

```sh
python3 replay.py "$S2N_CHECKOUT" "$HOL_CHECKOUT" "$OUTPUT_DIRECTORY"
```

[replay.py](replay.py) checks both Git revisions and both input digests, regenerates the HOL literals in memory, and invokes a fresh HOL Light process. It records the complete HOL log and both public theorem conclusions. [receipt.json](receipt.json) records the validated module digests and measured elapsed time. The clean replay took 170.81 seconds. Both public declarations have zero open hypotheses.

## Attribution and related comparison

The fresh ISA application worker authored this post-freeze HOL proof. The upstream AWS model and HOL Light kernel checked it. This is execution evidence for a second ISA implementation. No independent mathematical or compiler-correctness audit was performed here. The original-HOL worker separately proved the three-step folded FKS2 ν result in `af835cb5`, including D0 equal to `0x3ea54461706c938b` and the caller LR restored to PC.
