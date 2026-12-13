# Arm-source correspondence for the historical LCM binary

The routine at `0x400000` takes the fixed inputs **3273, 89693, 125, 512** and returns **454 primes** in order, from **3299 to 90281**. The proof covers every valid caller in the stated reference environment, including arbitrary initial scratch registers, flags and output contents. The AArch64 ELF and its 164 routine bytes are identical to the original LCM artifacts. The Linux harness is a separate executable diagnostic.

For every real **3273 ≤ x < 89693**, the returned buffer contains a prime **x < p < x + x/125**. Applying the historical six-prime argument to that same buffer, with `Dusart2018.v1.proposition_5_4` as the explicit analytic input, proves that for every **n ≥ 10,712,529** there exists **0 < m < Lₙ** satisfying **σ(m) > (1 + 1/(10n)) σ(Lₙ)**, where Lₙ = lcm(1,…,n).

## What the reference executes

The release is Arm's A64 v8.6-A XML of December 2019 (ISA 31.05b). The modeled PE implements Armv8.0-A at AArch64 EL0 under EL1, with 48-bit physical addressing, little-endian normal memory, stable mappings, one thread, and no asynchronous events. The package includes later instructions and other control paths. For this executable the verification covers **41 sites, 38 distinct raw words and 16 selected encodings**. The 33 core sites, six multiply/divide sites, indexed store and return account for all 41. [Source and license](source/README.md) · [Platform and configuration](PLATFORM.md) · [Per-word coverage](coverage.csv).

`Reference.tick` links the source library, fetches the actual bytes via the Arm memory-read procedure, walks the official XML decoder, runs Decode/Postdecode, checks the Execute body, and applies its interpreted state transition. The source index inventories 33 decode/postdecode/execute passages and 274 conservatively reached shared bodies. The checked linker resolves the 57 shared-source bindings used by the interpreters. Each reached conditional takes the branch determined by the decoded fields, caller state or stated platform. The coverage proof maintains executable bytes across output writes. Each live step has exactly one successful successor, and finite trace induction proves the first return. [Source interpretation](source/README.md) · [Integer and flag meanings](ARITHMETIC.md).

## Proof boundaries

| Link | Evidence tier | What is established |
| --- | --- | --- |
| Official input and loaded image | Tested | SHA-256 pins Arm's archive and individual members. The original replay relinks the ELF, compares it byte-for-byte, extracts the 164 bytes and compares the returned buffer under QEMU. External file I/O, XML physical decoding into its ordered elements, and identifying host bytes with the pinned files are trusted interfaces. |
| Formal foundations | Assumed | Lean's kernel and its standard logical axioms, plus adequacy of the newly written formal ASLv0 fragment and its primitive meanings for this use. The language and platform received an in-team source review. It is a workload-specific formal foundation. |
| Source meaning, translation and selection | Proved | From the loaded ordered XML data, Lean checks hierarchy/table selection, operand fields, source passages, helper lookup, ASL parsing, reached local executions and specialization. Arbitrary translator output is insufficient. Helper calls operate under the named language and platform semantics. |
| Fetched instruction and data effects | Proved | `xml_decode_parameters`, `step_agrees` and the site proofs relate the actual words, all used widths, X/W registers, NZCV, PC, branches, and the indexed store. Read/write permissions and code bytes survive all reached writes. |
| Initialization and execution | Proved | `initialEntry` exhibits a caller. `producer_correct` and `actual_termination` cover every `ValidEntry`. They prove first return, count 454, exact output, preserved SP, X19–X30 and SIMD registers, and the specified memory frame. The caller supplies the frozen code, permissions, arguments, buffer address and return address. |
| Returned finite cover and historical theorem | Proved | `realized_cover` reads the exact returned state. `execution_and_quantitative` uses that list in the six-prime argument. `quantitative_positive` exports its positive witness. The original Dusart proposition remains an explicit argument of the two quantitative results. |
| Environment | Assumed | Stable identity-mapped, permitted memory through the FirstStageTranslate port and the physical byte-memory primitive. The source wrappers above this interface include FullTranslate, TranslateAddress and the relevant debug/fault checks. The fetch/advance scheduler, absence of asynchronous events, physical branch hints and access-descriptor MPAM metadata follow the platform contract. The access-class projection is proved independent of the metadata value. |
| Physical implementation and broader adequacy | Not established | Physical hardware, Linux, timing, speculation, concurrency, a general Armv8 interpreter, and independent validation that this newly written ASLv0 semantics captures Arm's intentions in all cases. Other numerical arguments and return paths retain their original evidence tier. |
| Pipeline mutation diagnostics | Tested | Original and changed inputs are exercised for actual word decoding, arithmetic/flags, unsupported helpers, and a mutation of the official carry expression. The raw proof dependencies and negative logs are retained with the replay. |

The four proof roots are in [DecodeEndpoint](ASL/DecodeEndpoint.lean), [Producer](ASL/Producer.lean) and [Consumer](ASL/Consumer.lean). [Transport](ASL/Transport.lean) contains the trace induction and full postcondition. The [audit](ASL/Audit.lean) checks the elaborated statements, permitted kernel axioms, required transitive proof dependencies and absence of the old finite-cover shortcut.

## Reproduction and review

Run `python3 binary_lcm/asl/verify.py` in a clean checkout. See [replay instructions](README.md) and the [upstream pins and prior work](PRIMARY_SOURCES.md). The first unmodified branch replay took 267.176 seconds. A separate checkout with the baseline trace accessors rebuilt in 279.231 seconds. The final result and costs are recorded below.

Codex implemented and reviewed this work. The source/decoder, architecture and arithmetic/language workers and the integration reviewer belong to the same model team. The arithmetic worker cross-read the platform and endpoint proof and checked the 32-bit MOVZ and full NZCV behavior. No independent human or external mathematical auditor participated. [Platform review](PLATFORM_REVIEW.md) · [Endpoint review](ENDPOINT_REVIEW.md).

### Final clean replay

The combined command passed at proof revision `864bce23ba44d4d2ba9006089c5d0b919bb59923`. It rebuilt the original task proofs in 269.243 seconds and compiled 72 ASL modules in fresh output. The entire run took **921.549 seconds** wall time with 12 parallel modules. The kernel mutation suite took 59.593 seconds. All 11 audited roots used only `propext`, `Classical.choice` and `Quot.sound` or a subset. The checked dependency list reaches the helper linker, reference steps, trace, readback, finite cover and historical LCM argument. The earlier native byte-load proof was replaced by bitvector lemmas checked by the kernel.

The final replay used the SHA-256-pinned local Arm archive and QEMU executable documented in the image manifest. `LCM_PACKAGE_DIR` and `UPSTREAM_DIR` supplied the pinned generic dependencies and DeepMind checkout. Exact invocation from the clean detached checkout:

```sh
LCM_PACKAGE_DIR=/ryu/hyunsik/playground/independence/codex/jason/ieantn_binary/.lake/packages \
UPSTREAM_DIR=/tmp/lcm-isa-upstream-1212 \
QEMU_AARCH64=/tmp/ieantn-lcm-binary-image-tools/x/usr/bin/qemu-aarch64-static \
python3 binary_lcm/asl/verify.py --archive /tmp/A64_ISA_xml_v86A-2019-12.tar.gz \
  --out /tmp/ieantn-lcm-asl-audited --jobs 12
```

[Standalone report](REPORT.html) · [Timings and proof revision](evidence/replay.json) · [Elaborated types and dependencies](evidence/axioms-and-dependencies.txt) · [Original image and output](evidence/original-image.txt) · [Kernel mutations](evidence/kernel-mutations.txt) · [Decoder mutations](evidence/decoder-negatives.txt).
