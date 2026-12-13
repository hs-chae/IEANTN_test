# Independent fixed-input floating-point artifacts

The fresh ELF execution theorem for fftw_output returns all 17 reference binary64 words. All 136 output bytes and the outside-memory frame are kernel-checked for the pinned caller family. This is a folded load/store endpoint. See audit/FFTW.md for the public declarations, scope, source forms, author and remaining dynamic arithmetic gap.

The fks2_value symbol in nu-folded.elf executes ADRP, LDR D0 and RET. The public nuReturned, nuD0, nuNoStores and nuRegEffects theorems cover arbitrary inputs except the pinned LR 0x430010 and ELF contents. The returned D0 is 0x3ea54461706c938b, matching the independent public numeric reference. There are zero data stores and the upper 64 bits of V0 are zero. This folded procedure does not exercise binary64 arithmetic.
