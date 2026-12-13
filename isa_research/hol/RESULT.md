# Original s2n-bignum findings

The pinned original AArch64 decoder accepts **987,435,042 of 4,294,967,296 encodings** and rejects 3,307,532,254. HOL Light derives a universal support predicate for each of its 207 disjoint outer patterns, then evaluates every one of the 52,038 surviving field controls. The native decoder defaults to NONE off those patterns. The external disjointness, packing and weighted sum are reproducible from `domain_check.py` and `control_table.tsv`. There are zero unresolved domain cases.

At PrimeCover's four historical numerical inputs, original HOL proves that every admissible initial state reaches the first UDIV after 15 native steps and has no successor there. Both complete 65,536-encoding UDIV and SDIV cubes are rejected. The 41 linked sites have 38 supported instances and three unsupported UDIVs. Two concrete starts per site give 76 singleton and six empty outcome sets.

The 7,692 common raw probes give 1,368 accepts and 6,324 rejections. On both prescribed seeds, every accepted probe has a determined outcome set: 2,620 singleton updates and 116 all-state outcomes. All scalar and vector register projections and the original updates including side-channel events are retained. All 2,620 eight-byte memory windows have native kernel numeral projections. Of these, 2,208 reduce in the ordinary native evaluator. On the 412 overlapping-store cases, a supplementary kernel pass recomputes the original transition and proves the corresponding byte reads for native stores of every width, agreeing with the separate parser of the exported state updates. Supplemental native decoding covers every one of the 207 outer patterns and all 341 feasible pattern/action combinations across 187 direct actions. The source inventory contains 229 action definitions including aliases and helpers.

The native kernel proves fetched-step laws for every B, BL and RET field, and raw decoding laws for all sixteen add/subtract-immediate control combinations over arbitrary operands. All 16,384 logical-immediate control combinations at the chosen AND registers have checked native decodes. All 6,636 canonical masks and 4,692 rotation aliases agree with the supplied reference masks. All 5,056 reserved combinations are rejected. Native HOL proves rotation congruence and equates the canonical and alias of AND W0,W0,#0x55555555, generalized to every W-form logical opcode and register pair.

The five supplementary IEEE-754-related binary manifests contain 807 distinct instruction words. HOL accepts 454 and rejects 353. The coded images share instruction words, so per-image coverage does not sum to this joint count.

| Image | Unique accepted / rejected | Static sites accepted / rejected |
|---|---:|---:|
| fftw-strict.elf | 285 / 250 | 304 / 255 |
| fftw-scalar.elf | 297 / 243 | 305 / 250 |
| nu-fenv-strict.elf | 22 / 88 | 34 / 135 |
| fftw-output.elf | 19 / 0 | 26 / 0 |
| nu-folded.elf | 3 / 0 | 3 / 0 |

For the folded ν producer, original HOL additionally proves a total-correctness theorem over the complete linked routine: all three instructions return to the caller with Q0 equal to the zero-extended contents of the 64-bit constant address. The linked ELF specializes that constant to `0x3ea54461706c938b`. Arbitrary initial values of the other registers, flags and memory are allowed under the code and data preconditions. Only PC, X8, Q0 and events may change. This result concerns the compiled constant-return function. For the strict ν producer, original HOL proves that every initial caller state consistent with the two loaded entry words reaches a dead end after one ADRP, at raw word `0x1e6e1002`.

The original HOL lane author and replay operator is Codex. The integration coordinator and the post-freeze domain-census author adjudicate the cross-model comparison separately. The original HOL kernel checks the native proof objects. ELF extraction, finite partition arithmetic, result serialization, memory-window parsing and inter-prover translation remain outside that kernel. Exhaustive single-step semantic agreement across models remains open. The FP-image matrix measures decode coverage only.

A fresh combined HOL process completed the full gate in 688.41 seconds with 16 synchronously joined workers. All 21 exported artifacts matched their committed data byte-for-byte. Separate fresh core, FP-decode, ν-proof and overlapping-window runs also reproduced their files. The SHA-256 values, source revision and CPU times are in `replay_receipt.json`.

For `fftw-scalar.elf`, original HOL proves a timed total-correctness theorem. From PC `0x400044`, SP=X0=`0x701070` and X30=`0x430018`, all states consistent with the loaded code reach an empty transition relation **after exactly 177 native steps**, at PC `0x40040c`. The first rejected word is `fc717a04`, the shifted-register load `LDR D4,[X16,X17,LSL #3]`. All other initial register values, flags and data contents are arbitrary. The generic theorem also allows other aligned stack pointers and code locations satisfying the stated nonoverlap. `fp_scalar_path.tsv` records every fetched word and its original native decoder result. A fresh process reproduced both new files byte-for-byte in 224.52 seconds.
