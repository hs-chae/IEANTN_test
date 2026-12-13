# Original s2n-bignum AArch64 lane

The HOL Light kernel checks `decode (word n) = SOME i` or `decode (word n) = NONE` against the original pinned definitions for every reported raw decode. At PrimeCover's numerical inputs, the original model executes 15 instructions, reaches its first UDIV at routine offset 60, and admits no successor there. The caller's remaining registers, flags, SIMD state and initial data contents are universally quantified.

## Pinned inputs and method

- [s2n-bignum](https://github.com/awslabs/s2n-bignum/tree/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0), including the original `arm/proofs/base.ml`, `instruction.ml`, `decode.ml` and `arm.ml`. The code/data/event state and addressed-memory conventions are in `model.json`.
- [HOL Light](https://github.com/jrh13/hol-light/tree/a4e3638841f84c246c7fd58f092f1f2734a0514d), the commit recorded in the pinned s2n `tools/hol-light-version.env`. Build used Linux amd64, OCaml 5.5.2, camlp5 8.05.03, Zarith 1.14, and interpreted HOL with `HOLLIGHT_USE_MODULE=0`. No persisted theorem heap is required.
- `workload.py` reads the AArch64 little-endian ELF program headers and extracts its 164-byte executable segment at virtual address 0x400000. Its SHA-256 is `9efd84878b30469f0331dfc0164ce277a5ffc718c1ab45f76cfa3c236738f624`. ELF SHA-256 is `00aa604ff00cb0f45ec7750281815900c9a4e76a9cbff04f5b35e93d402a1e1e`. Hashes bind the extracted code, which differs from the ELF harness entry at 0x410000.
- `census.py` reads all literal decoder patterns in order, including the unusually indented pattern at line 1060 and the default at line 1593. The inventory pins both complete source hashes and records each guard, operand span and action helper. `action_candidates` is a syntactic overapproximation when a helper is specialized. In particular logical immediate calls `arm_logop opc F`, making the four inverted alternatives impossible there. All 229 instruction definitions, including aliases/helper operations that never appear as top-level decoded names, are indexed.
- `gate.ml` first tries the original positive conversion. For negative cases it combines the original bitmatch tree with the HOL sequential bitmatch conversion; `prepare_gate.py` exposes the upstream proof-producing CBV reducer before its positive-result filter. A failed conversion gets `unresolved`. Both acceptance and rejection require the expected closed equality, with an empty HOL assumption list.

## Checked results

| File | Original-model evidence |
|---|---|
| `probes.tsv` | All 7,692 common raw words: 1,368 accepted, 6,324 rejected, zero unresolved. Canonical input SHA-256 `e89935e353fad329c3861cbf94cc1f0f5f522327a7e9e5fe2edfa066672434c9`. |
| `sites.tsv`, `symbolic.tsv` | All 41 ELF sites, with 38 distinct raw words. Each symbolic theorem relates the original loaded bytes and `arm` full step, including the implicit preincrement of PC. Site numbers 15, 21 and 25 have no successors. The other 38 sites have exact functional state updates. |
| `observations.tsv` | Both numerical seeds for all 41 sites. Six empty and 76 singleton outcome sets. The full writes, PC, all 31 X registers and four NZCV bits are exported. Native store at site 34 writes `0x000000000000000c` at 13 under seed 0 and `0xfffffffffffffff4` at `0xfffffffffffffff3` under seed 1, and prepends a corresponding 8-byte event. |
| `prefix.tsv` | `ISA_PREFIX_STUCK` proves total correctness to the first dead end, for arbitrary aligned address, arbitrary loaded suffix and all other caller fields. The precondition fixes only X0=3273, X1=89693, X2=125, X3=512. The frame includes PC, five GPRs, NZCV and events. The proof invokes 15 original `arm` steps, plus `ISA_FETCH_NONE` at raw word 0x9ac2096b. |
| `families.tsv` | Nineteen closed original-model theorems, including no decode for either complete integer divide cube (65,536 encodings per opcode), no fetched UDIV successor, no step with misaligned PC, arbitrary successors for equal-destination LDP and for a store through misaligned SP, and normal relational forms of B/BL/RET, ADD/ADDS and FCSEL. Branch actions consume an already incremented PC. |
| `add_immediate.tsv` | All 16 variants of ADD/ADDS/SUB/SUBS immediate, in W/X width and with shift 0/12. For all operand-field values the raw encoding decodes to the specified native action and roles. Together they cover 67,108,864 words. Flag-setting and non-flag-setting forms use distinct register-31 destination semantics. |
| `domain_facts.tsv`, `domain.tsv`, `control_table.tsv` | For each of the 207 disjoint outer patterns, the kernel derives the exact support predicate, eliminating irrelevant fields, and evaluates all 52,038 remaining control settings. Raw-field weights give 987,435,042 accepted and 3,307,532,254 rejected 32-bit encodings. Of the rejected words, 3,137,043,422 fall outside every outer pattern. |
| `supplement_results.tsv`, `action_witnesses.json` | The 1,136 additional concrete kernel decodes give witnesses for all 207 patterns and all 341 feasible pattern/action pairs across 187 direct actions. |
| `raw_branches.tsv` | Six closed kernel facts connect all raw B and BL 26-bit fields and all 32 RET register fields to their original decoded actions and complete fetched-step relations. The B/BL target sign-extends the 28-bit scaled offset. BL also saves the incremented PC in X30. |
| `logical.tsv.gz`, `logical_facts.tsv`, `rotated_fields.tsv` | Across 16,384 raw logical-immediate field combinations, native decoding accepts all 6,636 canonical and 4,692 rotation aliases and rejects all 5,056 reserved combinations. Every accepted mask agrees with the pinned-input expected value. The kernel proves native rotation congruence and the canonical/alias action equivalence for all four W-form logical opcodes and every pair of register fields. |
| `broad_steps.tsv.gz`, `memory_windows.tsv.gz` | All 1,368 accepted broad words on two seeds: 2,620 singleton post-states and 116 unrestricted post-state sets. Every singleton has numerical X, Q, PC, SP and NZCV projections, and the complete native update including memory and event writes. The native evaluator directly solves 2,208 memory windows. For the remaining 412, `window_proofs.tsv` recomputes the raw transition and reduces the overlapping memory reads in the kernel, agreeing with the independent parser of the explicit memory writes. All 2,620 singleton windows have native numeral equalities. |
| `fp_probes.tsv` | Native decoder verdicts at all 807 distinct raw words in the five supplementary IEANTN ELF images: 454 accepted and 353 rejected, zero unresolved. This table concerns static instruction coverage. |

The optional `fp_folded.tsv` contains an original native total-correctness theorem for the three-instruction `fks2_value` producer. With arbitrary caller registers and return address, the kernel proves Q0 is the zero-extension of the 64 bits loaded at page(PC)+0x20000 and that PC returns to X30. The linked ELF specialization reads the instruction and constant segments from the SHA-pinned `nu-folded.elf`. Loaded at 0x400000, the function returns `0x3ea54461706c938b` in Q0. The only frame exceptions are PC, X8, Q0 and events.

For `nu-fenv-strict.elf`, `fp_strict_nu.tsv` proves that at any aligned address and on every initial register and data-memory state consistent with the first two instruction words, the original model executes one ADRP then reaches an empty transition relation at the second word, `0x1e6e1002`. Only PC and X8 can change.

The optional scalar FFTW proof in `fp_scalar.tsv` uses the 1,420-byte text slice beginning at linked address 0x400044, read from the whole-file SHA-256-pinned scalar ELF. The original native fetched-step relation reaches 0x40040c after exactly 177 steps with SP=X0=0x701070 and LR=0x430018. The next raw word, 0xfc717a04, decodes to NONE. Each of the 177 intermediate PC equalities is checked during the native proof, and `fp_scalar_path.tsv` records the address/action sequence plus the rejected word. The caller can vary the other state components and the data memory. The conditional register branch after CMP X6,#1 falls through because MOV W6,#8 set its value earlier.

The domain count uses the original decoder's final `NONE` arm, kernel-proved field erasure, and kernel reductions for each remaining Boolean guard. The disjoint mask count, free-field weights, table serialization and summation are audited in `domain_check.py`. A single internal HOL cardinality theorem is outside the evidence supplied here. On the build host, a timed warm single-kernel stride-16 sample of the common probes used 3.469 CPU seconds for 89 accepted words and 5.728 CPU seconds for 392 rejected words. The full-domain result uses field partitioning.

The `ensures` certificate for the dead end quantifies over every state satisfying its byte-loading and register preconditions. Its ELF-to-HOL connection uses the byte extractor and hash check. It establishes an obstruction to executing this routine all the way through the pinned original s2n model. It neither exports a foreign proof to Lean nor certifies DeepMind equivalence.

### State observations and nondeterminism

Seed 0 uses X[i]=i+1 and NZCV=0. Seed 1 uses X[i]=2^64−1−i and NZCV=15. Both set SP=0x430000 and initialize every Q register to zero. Each isolated step begins at its site address or, in the broad data, 0x400000. Broad byte memory is filled with 0xa5 with the four fetched code bytes overlaid. The workload's only data-memory access is a store. Its proof can therefore leave all other memory bytes arbitrary. The raw HOL outcome includes the event list. A comparison to a model lacking event or FP-state components has to identify its observation projection explicitly. No permission or exception state occurs in `armstate`.

For raw 0xa9407c1f (LDP XZR,XZR,[X0]), the native theorem permits **every entire post-state** when the code is loaded. This is a deliberate HAVOC rule for duplicate destinations. The Arm December 2019 reference admits an UNKNOWN-result load, an undefined-instruction path, or a NOP when `t=t2`; see the `Unpredictable_LDPOVERLAP` block in `ldp_gen.xml` (SHA-256 `8785e1532f45d38c9cc63a3e8e6e86a82157a05fe8918fcc166bf5d9b9489384`). Its normal load or NOP on the XZR/XZR word preserves unrelated GPRs and memory. A HOL normal successor can change an unrelated register such as X1, witnessing strictness on common normal observations. Mapping tagged faults and memory events into a common alphabet requires a separate contract. The bare HOL relation contains no distinguished fault tag. The source adjudication of the official alternatives here is a human-readable reading of pinned XML, distinct from the HOL theorem about the native model.

### Reproduction

Use a checkout of each pinned revision. An ordinary Linux setup needs opam, a C compiler, make, m4, pkg-config, libgmp-dev, and libpcre2-dev. The following commands build the same interpreted prover once opam is initialized.

```bash
git -C "$S2N" checkout --detach aa59eba476b9f08fd1f09b6db5ede656f2f48eb0
git -C "$HOL" checkout --detach a4e3638841f84c246c7fd58f092f1f2734a0514d
(cd "$HOL" && make switch-5)
eval "$(opam env --switch="$HOL" --set-switch)"
(cd "$HOL" && make HOLLIGHT_USE_MODULE=0)
python3 isa_research/broad/bitmask.py /tmp/hol-logical.tsv
python3 isa_research/hol/replay.py "$S2N" "$HOL" \
  isa_research/broad/data/probes.tsv /tmp/hol-replay \
  --logical /tmp/hol-logical.tsv --fp-words isa_research/fp_comparison/words.tsv \
  --folded-elf isa_research/fp/inputs/nu-folded.elf \
  --strict-nu-elf isa_research/fp/inputs/nu-fenv-strict.elf \
  --scalar-elf isa_research/fp/inputs/fftw-scalar.elf
```

The runner reports output hashes, keeps the HOL transcript under the requested output directory, checks the input/output word order, and requires an explicit completion marker. The broad pass defaults to eight forked kernel processes and synchronously waits for all of them; `ISA_HOL_WORKERS=1` selects a serial run. The theorem-producing rules run in every worker. The CSV/TSV exporters, native executable, XML selection, state normalization, byte extractor and inter-prover comparison belong to the surrounding measurement code.

The HOL model, HOL proof scripts and source format reproduced in inventory metadata are by their upstream authors. The s2n-bignum source uses Apache-2.0 OR ISC OR MIT-0. Original-model lane author and replay operator: Codex, original HOL lane. Re-running the kernel is a reproducibility check by the same operator. Cross-model adjudication is a separate coordinator task.
