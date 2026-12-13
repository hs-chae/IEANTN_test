# Independent fixed-input floating-point artifacts

The fresh ELF execution theorem for fftw_output returns all 17 reference binary64 words. All 136 output bytes and the outside-memory frame are kernel-checked for the pinned caller family. This is a folded load/store endpoint. See audit/FFTW.md for the public declarations, scope, source forms, author and remaining dynamic arithmetic gap.

The fks2_value symbol in nu-folded.elf executes ADRP, LDR D0 and RET. The public nuReturned, nuD0, nuNoStores and nuRegEffects theorems cover arbitrary inputs except the pinned LR 0x430010 and ELF contents. The returned D0 is 0x3ea54461706c938b, matching the independent public numeric reference. There are zero data stores and the upper 64 bits of V0 are zero. This folded procedure does not exercise binary64 arithmetic.

The independent strict FKS2 certificate closes its entire 12,245-step first return on the finite-normal/signed-zero FPCR=0 model, with D0=0x3ea54461706c938b and FPSR.IXC set. A strict FFTW two-instruction codelet test also closes, including a ties-to-even addition. See audit/STRICT.md for model restrictions, checker and remaining strict FFTW scope.

The expanded strict FFTW body spans 4,959 instructions from after memset to coefficient placement, including both transforms. Independent execution reproduces all 17 words with FPSR=0x10. The kernel proves the entire interval and the 17-word readback. See audit/STRICT_FFTW.md, FreshFP.FFTCore.strictFFTBody and strictFFTValues.

The fixed scalar FFTW procedure is now kernel-checked through its first return. Its 5,395 steps execute 2,993 scalar FP arithmetic instructions across its complete 555-site routine/callee set, reproduce all 17 output words and set FPSR=0x10 with the callee-saved ABI restored. The distinct byte-pinned ELF and its initial compiler-provenance status are recorded in audit/SCALAR.md. The folded control and register frames are explicit in FreshFP.FoldedFrame.
