# Independence and proof ancestry

| Author or checker | Inputs and scope | Comparison exposure |
|---|---|---|
| fresh_isa_engine, first freeze fb0e7dc3 | Raw ELF, sanitized platform contract, ordinary pinned Arm XML, Lean foundations | No candidate implementation or prior proof. A high-level prefix description arrived during API coordination; the author recorded it and did not use it to construct the decoder. |
| fresh_isa_app, first freeze 1fb72b4f | Same artifact, numeric contract, independent engine interface and its clean source | Independently generated the 454 rows, not an old execution trace. Frozen before receiving comparison results. |
| fresh_isa_engine, post-freeze transfer | Both frozen fresh sources and actual original DeepMind sources | Deliberate comparative exposure after the freeze. The transferred result is additional to the independent application proof. |
| original_hol | Original AWS Git blob, native HOL Light, raw words and observation contract | No Lean reconstruction stands in for this lane. Native ML conversions return theorems checked by the original HOL kernel. |
| fresh_isa_app, FP extension | New AArch64 images and fixed numerical reference words from the compiler branch; Arm source | The author derived the fresh FP and byte semantics. The diagnostic disassembler, checkpoint printer and assembler may propose data; actual byte-decoder/transition checks validate reached data. |
| Integration author | All lanes, original references, callers, outputs and regression controls | Joined and independently replayed the native artifacts, inspected theorem bodies/types and constructed the realized math consumer. |
| final_review | Frozen engine, scalar ELF and original-model evidence | Independently reviewed the main work, replayed scalar results and counted decoded support. Later authored the process-entry extension using the frozen scalar core. Its own extension has a new implementation author, with orchestrator review and separate clean kernel replay. |
| Original proof kernels | Lean 4.34.0-rc2 and the pinned HOL Light under its own runtime | Leanchecker replay is a separate executable. These are not independent human re-derivations of the mathematical or architectural specification. |

The application audit visits elaborated declaration values across every namespace from ISAConsumer.quantitative_positive. Its 21,603-constant closure includes the raw fresh fetch/decode/execute, checked steps, returned-buffer and prime checks, and the original analytic consumer. It excludes both original machine definitions, the former finite and machine proof providers, and sorryAx. The numerical check itself has no axioms. The final theorem uses propext, Classical.choice and Quot.sound. The analytic Dusart premise is explicit in the theorem type. Optional original code, ports and diagnostic emulation take no part in that proof.

scope.csv and ledger.csv audit eleven named mathematical and semantic roots. This is a named-root review. The per-site source maps, original HOL roots and machine-readable inventories account for wider implementation scope. Source-to-language and hardware fidelity remain external boundaries.

The complete public/private Lean object set of the eight original DeepMind execution modules, and their seven native dependency libraries, were freshly compiled in an isolated original source checkout. All 23 hashes match the objects used for the numerical queries and original-state transport. audit/original_objects.py and evidence/original-object-binding.tsv record the binding.
