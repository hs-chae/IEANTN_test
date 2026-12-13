# Original HOL and Lean memory semantics

**INCOMPLETE.** At `a8e72973`, the original HOL and Lean kernels check six shared terms. Two are original decoded instruction actions, NOP and BTI c. The two memory kernels characterize every lane of 64-bit loads and the complete successor byte map of stores, for arbitrary addresses (including wrap), words and memory contents. A common checked formula connects both characterizations. They separately establish which numbers their address and data ports denote. A single original-to-original instruction theorem covering the concrete state relation, fetch, faults, complete events and successor relation remains open.

## Evidence at the pinned revision

- The immutable clean replay rebuilt the original Lean modules and used `leanchecker` on all bridge modules. Native HOL loaded the pinned SB ARM machine, proved its characteristic formulas, regenerated the closed ASTs, and checked them against the same Lean data file. Both kernels passed in 189.664 seconds. The checker was implemented and run by the same worker, Codex `closure_hol`. Independent mathematical or implementation audit is pending.
- `Export.ml` recursively proves original HOL constant unfolding with primitive definition, type instantiation, reflexivity, application, congruence, abstraction and transitivity. Only equality, a bound variable, typed abstraction and application may remain. HOL reconstructs the AST from the exact data literals in `Tokens.lean` and constructs a closed equation against its original definition. Lean's six `*_checked` theorems equate the serialization of an intrinsically typed term to these same tokens. `emit.py` is an untrusted authoring aid. `Preservation.lean` proves the equality/lambda interpretation commutes with any carrier bijection for the entire fragment.
- `CLOSURE_LDR_ALL` and `CLOSURE_STR_ALL` characterize every original HOL successor for every word width, register component, offset constructor and state. A successful successor performs the data update, prepends the access event using the old log and optionally writes back the base. An invalid SP/writeback-overlap guard admits every state. `CLOSURE_DECODED_STEP` connects a successful original fetch to the pre-incremented PC and original action. There is no byte permission tag in SB.
- `DeepMind.load64`, `store64`, `load_access`, and `store_access` characterize the original Lean immediate-offset 64-bit actions for arbitrary registers, including source/base aliasing, every memory and all success, SP-fault and permission-fault branches. The observer retains every memory-access direction, address and byte count in the full original `instEffects` stream. It omits the separate DIT/data observation. `bytes_onto` covers every total byte map with arbitrary independent per-cell permissions/metadata. Successful state equality includes the whole updated original structure.
- `CLOSURE_STORE64_BUS` and `DeepMind.write64_graph` describe the unique complete resulting byte map with the same shared `bus` term. `CLOSURE_LOAD64_BUS` and `DeepMind.read64_graph` characterize the loaded word through the same graph with unchanged memory. Both quantify over all eight lane indices, and each equality of memories is extensional over all 64-bit addresses.
- `CLOSURE_NOP_RAW_STEP` and `CLOSURE_BTI_RAW_STEP` are original native fetch-to-successor theorems. `nop_decoded_graph` and `bti_decoded_graph` use the actual imported instruction ASTs, original decoder and evaluator. `hint_effects` shows both original Lean effect streams are empty for any input state and DIT setting. Matching the concrete PC/register/fetch encodings remains a dependency of a full instruction simulation.

## HINT and unconditional branch partitions

The immutable `ae6f8abc` replay passed both original kernels in 195.613 seconds. For all 128 HINT control values, `CLOSURE_HINT_STEP` proves a unique PC+4 successor for controls 0 and 34 and no successor for the other 126. The original Lean decoder/evaluator advances the PC for all 128 with an empty instruction effect stream.

`Branches.ml` and `Branches.lean` characterize both directions of the complete one-step relations for every direct branch and branch-with-link immediate. The inverse encoding identifies exactly 2 × 2²⁶ raw words. Both kernels express the signed offset in the same integer coordinates. With matched running, aligned and executable fetch assumptions, SB prepends one taken jump with the old PC and target, while the original DM full step stream is exactly one fetch-PC event. The native HOL existence theorem is explicit. DM execution writes the link register only for BL. For misaligned fetch SB admits no successor and DM returns a unique halted state. DM execute denial also halts. SB has no execute-permission component. These theorems characterize complete native states in each kernel. A bidirectional cross-language relation on the full state and a single formal theorem composing these results are still open.

## Replay

Use a fresh output directory and an immutable checkout of the desired proof revision.

```sh
source /tmp/isa-hol-tools/env
python3 isa_research/semantic_closure/hol_bridge/replay.py --out /tmp/hol-bridge-new
```

Flags `--dm`, `--hol`, and `--sb` override the original checkouts. The script checks their exact commit IDs and tracked sources. Baseline proofs and this worker's follow-up cover selected subobligations. They do not close G4, G5 or the G6 denominator. A repeat of the read-only revision on a mutable development tree failed when its certificate grew from four entries to six during the replay. The immutable replay above fixes the provenance of the six-entry result.
