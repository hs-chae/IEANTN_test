# Original HOL and Lean memory semantics

All 262,144 W32/X64 UXTX register-offset LDR/STR encodings in the frozen dm.679/sb.339 row have a bidirectional fetched-step proof under their exact shared success conditions. The correspondence includes wrapping byte-addressed memory, arbitrary operand aliases, every architectural register, complete original events and explicit fault complements. The two transfer widths each cover 131,072 encodings. G4, G5 and the full G6 target remain open. Codex `closure_hol` authored and ran these proofs. An independent mathematical audit is pending.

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

The immutable direct-branch proof revision `b7107d6c` passed the complete dual-kernel replay in 199.524 seconds. For the separate register-branch mask `0xff9ffc1f`, the original encodings comprise exactly 128 words. Native SB accepts precisely the 32 RET words and logs a taken jump with both PCs. DM accepts all 32 BR, 32 BLR and 32 RET words. It halts on the 32 reserved words after an aligned executable fetch. Thus 64 words have different decoder and Step support on those entries and 32 further reserved words have a stuck-versus-halt distinction. The `regBranchStep` biconditional includes running status and the complete fault complement. `regBranchTrace` covers the full DM trace on all inputs. Successful branches give a fetch-PC event and additionally a register-operand leakage event when DIT is off.

The original register-branch sources at `99a7c479` passed a fresh dual-kernel replay in 202.409 seconds. The subsequent state-representation proofs establish jointly onto/inverse coordinates for every native SB record, including its event history. NOP/BTI successors are characterized by the outcomes of all six original fields. The DM common architectural projection admits all independently chosen PC, scalar registers with SP, 32 full SIMD registers, NZCV and total byte maps. Original CPU private fields and byte metadata can be supplied independently. Both kernels also establish injectivity and surjectivity of 8- and 64-bit words represented by the corresponding complete Boolean truth tables. `advance_related` preserves these common architectural observations in the packed SB coordinate image and actual DM state. Its native arithmetic/fetch interpretation is a separate bridge obligation.

## Two shared positive HINT cells

`CLOSURE_NOP_TOTAL` and `CLOSURE_BTI_TOTAL` classify the raw fetch and every original SB successor from the four independently checked bytes, including misaligned entries. Four further closed data terms extend the six-term certificate: the one-bit adder law, the bounded wiring of its 64 digits, the complete state frame equality, and the lifted existential successor on the frame. Original SB checks these terms against the same `Tokens.lean` data as Lean. Their connections include actual modular word addition in both directions, concrete bit-number coordinates, full native record coverage, all original SB frame fields and original DM memory/step semantics.

`positive_outcomes` quantifies both ways over successors for both words, every related state, every permitted aligned 4-byte fetch and every running status in that domain. The common observation includes PC, all integer registers including SP, every full SIMD register, NZCV and total byte memory. Original private state is preserved. `executable_coverage` supplies a real executable running DM representative for each such architectural image, every prior SB history and arbitrary VM metadata. `positive_events` records both complete event behaviors: SB adds no event; DM emits exactly the fetch-PC event. Hence the common architectural post-state agrees, and the raw event streams differ. `dmHintTotal` covers all statuses, permissions and alignments, including the halted-versus-stuck and permission-only cases. Cross-kernel interpretation uses the ordinary standard finite binary-word and natural index coordinates with matching quotient/remainder and representation proofs. The SB local event type is opaque on this slice since equality of the entire unchanged prior history is proved.

The ten-term immutable `ab35c3af` replay passed both original kernels. See `replay-ab35c3af.json` for the exact revisions and elapsed time. `FetchedMemory.ml` and `FetchedMemory.lean` now characterize the complete native and DM fetched steps of the PrimeCover store at site 34 (PC 0x400088, word `0xf820788b`) and companion load `0xf860788b`. Source X4, scaled X0, X11, all 8-byte data lanes, PC, the full register/vector/flags/memory state and native access event are present in the native graph. DM classifies every execution status, fetch alignment, execute permission, data permission, and DIT value, including the exact eight-byte payload observation. No data-address alignment restriction appears for these ordinary register-offset accesses.

## Fetched memory and event comparison

`MemorySimulation.raw_outcomes` proves both successor directions for both selected raw words and every related entry with independently identified instruction bytes, aligned permitted fetch, running status and data permission. The eleventh shared term assembles the complete successor from an address, next PC, transferred word and total successor byte map. Native `CLOSURE_SITE_STR_TOTAL` and `CLOSURE_SITE_LDR_TOTAL` bind that term to the full original SB `arm` relation after recovering the four physical instruction bytes. The component laws cover all integer and vector registers, flags, all memory addresses and the exact prior/event-list update.

`matched_entries` proves surjectivity for the admitted shared inputs. With unit VM metadata, every running aligned byte image admits LDR. STR admits such a representative exactly when all four fetch addresses are disjoint from all eight data addresses, with 64-bit wrap included. This restriction follows from the original DM W^X policy. SB also permits the self-modifying overlaps. `denied_divergence` and `fetch_denied_divergence` exhibit successors in both machines and prove that none of their architectural post-states are related, using the different PCs. Misaligned SB fetch has no successor; running DM fetch failure yields exactly the halted state. `event_correspondence` compares the complete streams and proves their address/size/direction observations agree on success; DM also emits its fetch PC and, with DIT disabled, packs the eight transferred bytes into a data event. Neither model imposes a data-address alignment requirement at these two words. The quantifiers here cover the exact PrimeCover word and the matching load encoding. The other register/S-bit field combinations remain separate obligations.

The fixed-site eleven-term `d94207c6` revision passed both original kernels and clean Lean replay in 261.856 s. The next family proofs bind all 131,072 UXTX register-offset LDR/STR words to the same native full-state certificate: two directions × two shift controls × all three five-bit register fields. The mask `0xffa0ec00 == 0xf8206800` is iff field reconstruction in the original Lean kernel and the four native decoder leaves are universally quantified. Native SP alignment failure admits every successor, whereas register 31 denotes zero for the data or index port. Both facts follow from the original HOL components.

## Complete X64 register-offset family

`FamilyDecode.word_eq_iff` and `complete` prove the 131,072 raw encodings are distinct and exactly exhaust mask `0xffa0ec00 = 0xf8206800`. In Lean these roots use the namespace `HOLBridge.FamilyMemory`. `word_numeric` gives the same field arithmetic as the four native decoder roots, and `byte_coordinate` agrees with the native quotient/remainder interpretation of the four fetch bytes. All four `CLOSURE_FAMILY_{LDR,STR}{0,3}_TOTAL` classify the original SB `arm` relation for precisely those raw bytes; aligned entries with an invalid SP admit every state, and misaligned fetch has no successor.

`FamilyMemory.outcomes` gives both successor directions for original `Arm64.Step` and the transported complete native result. `matched_entries` proves that every aligned, physically matched architecture has a running executable and permitted representative exactly when the base SP guard passes and, for stores, the fetch and data byte intervals are disjoint. `native_total`, `fullStep` and `fullTrace` characterize every remaining case. `excluded_mismatch` constructs an unmatched native successor for every excluded aligned input, and `rejectedSP` gives all native successors and the exact original DM exception. `events` matches direction, address and size while retaining the full original event streams and prior native history. Data operands can be unaligned. All register roles are independent, including SP as base, zero as index/data and register aliases.

## Whole dm.679/sb.339 row

The immutable X64 revision `e44dc7ad` passed both original kernels and leanchecker in 269.617 seconds. `FamilyMemory.row_complete` and `row_fields` establish both directions over the complete raw-word domain `0xbfa0ec00 = 0xb8206800` and recover all six operands. `row_decode` binds the union to the original DM decoder. `Word32Memory.ml` proves the four W32 native fetch-to-successor roots for both directions and shifts 0 and 2, including the original low-32 read/zero-extend write and an exact four-byte memory graph. The X64 roots use shifts 0 and 3. Thus the unified coverage is 2 widths × 2 directions × 2 shift controls × 32³ register tuples = 262,144 words.

`HOLBridge.RegisterOffset.outcomes` proves mutual inclusion of all successors on matched runnable, permitted, SP-valid aligned inputs. `normal_iff` binds every byte of both original memory graphs through the checked typed term. `matched_entries` gives the exact common-domain image at each width, including the original W^X store exclusion for four or eight bytes. `native_total`, `fullStep`, `fullTrace`, `events`, `rejectedSP` and `excluded_mismatch` give the complete success/failure and event cases for all 262,144 encodings. Lean's private CPU fields and byte permissions have no native counterparts. Common events agree on direction, address and width; full native histories prepend the access, and original DM traces additionally record the PC and DIT-dependent data.

## Whole direct B/BL row

`CLOSURE_B_TOTAL` and `CLOSURE_BL_TOTAL` characterize complete original HOL steps for each of the 134,217,728 immediate branch words, using physical input bytes, alignment, target PC, optional link-register write, every other register/flag/memory frame and the full jumped event. Their 64-bit sums and frame assembly use the source-checked typed roots. The Lean namespace `HOLBridge.DirectBranch` contains `raw_complete` and `raw_fields` for the full `0x7c000000 = 0x14000000` mask, and `all_outcomes_iff` classifies bidirectional architectural agreement on every related pair with those bytes. Every aligned shared input is represented by `representatives` with freely chosen VM/CPU seed information. `fullTrace` and `events` show native SB prepends Jump(old PC, target, true) while original DM always yields one fetch-PC observation.

The failed-fetch complement includes a degenerate agreement. On aligned execute-denied running inputs, the halted DM projection equals the SB branch post-state exactly for a zero displacement with either B or a BL whose old X30 already equals PC+4. On misaligned inputs, mutual successor coverage holds exactly when the original DM status is nonrunning and both relations are empty. `unchanged_iff` and `all_outcomes_iff` prove these cases. The full source event observations remain distinct on aligned self-loops.

## Complete native event histories

`EventPorts.ml` proves a two-sided encode/decode bijection on the actual original seven-constructor SB event type and arbitrary lists. Its nested sum-of-products retains every operand of Load, Store, Jump, DIV, X86PEXT, X86POPCNT and X86Opmask, including histories that are possible under the original nondeterministic fault case. `EventPorts.history_isomorphisms`, `memory_event` and `jump_event` identify the same sum-of-products as the simultaneous concrete carrier for the memory and direct-branch histories. The native and Lean constructor coordinate tuples match, and their source kernels each check both inverses.

The immutable all-width memory row revision `b198558f` passed original HOL, Lean and leanchecker in 277.079 seconds. Its complete receipt is retained at `replay-b198558f.json`.

## Complete dm.517/Outside division and reserved-encoding row

For all 3,407,872 physical words in the original DM two-source data processing row outside both the earlier CRC row and the SB variable-shift cube, `CLOSURE_DP_OUTSIDE_TOTAL` proves that SB has no successor, for all alignments and states. `CLOSURE_DIV_PHYSICAL_STUCK` directly consumes the existing original `ISA_UDIV_NONE` and `ISA_SDIV_NONE` kernel theorems for the accepted divisions. Lean `Division.raw_complete`, `outside_fields`, `raw_fields` and `raw_counts` characterize the 52 applicable opcode values and every width/operand tuple. The 131,072 unsigned or signed division encodings execute at matched running, aligned, executable entries. The other 3,276,800 words halt there. `fullStep` gives the original zero-denominator behavior, source/destination overlap, zero register, private/architectural frame, bad-fetch halt and nonrunning empty relation. `fullTrace` gives the original exact fetch-PC and, only for fetched divisions, signedness, width and both width-masked operand values regardless of DIT. `empty_agreement_iff` proves step-support agreement occurs exactly at nonrunning DM states. `primecover_words` binds both distinct raw UDIV words at PCs 0x40003c, 0x400054 and 0x400064. `unsigned64_nat` identifies the actual 64-bit unsigned result with natural division, including zero.

The direct-branch `89f4a050` immutable revision passed both original kernels and leanchecker in 280.293 seconds. Its receipt is `replay-89f4a050.json`.

## Complete dm.517/sb.294 variable shifts

The remaining 262,144 data-processing words in this source row are the four variable shifts LSLV, LSRV, ASRV and RORV, at both widths, with three unrestricted register fields each. `VariableShift.raw_complete`, `raw_fields`, `raw_decode` and `word_numeric` characterize the full mask `0x7fe0f000 = 0x1ac02000`. The eight original native `CLOSURE_{W,X}{LSLV,LSRV,ASRV,RORV}_TOTAL` roots connect fetched instruction bytes to the full native step. The native digit laws and Lean `ShiftBits.bitGraph_iff` interpret the same source-checked frame term as equality of complete bit functions on all indices, including sign fill, rotation, shift-by-zero and counts at or exceeding the width. The original W32 instruction clears the upper half on write. Both kernels establish scalar register 31's discard/zero behavior.

`HOLBridge.VariableShift.graph_iff` and `all_outcomes_iff` compare every related architectural record. At aligned inputs, bidirectional agreement holds exactly if DM is running and allows fetch. At misaligned inputs it holds exactly if DM is nonrunning and both relations are empty. `events` retains the entire unchanged native history, and DM's fetch-PC and two operand data observations when executable with DIT disabled. `fullTrace` enumerates all cases. `Division.representatives` supplies arbitrary real executable entries for every matched byte image for these words. Immutable revision `41811355` (division and history isomorphisms) passed both source kernels in 285.315 seconds, with receipt `replay-41811355.json`.

The immutable variable-shift revision `4708e341` passed both original kernels and leanchecker in 292.978 seconds. Receipt `replay-4708e341.json` retains the full proof set. The next native proofs classify all eight W/X, CCMN/CCMP, register/immediate fetched leaves with symbolic operands, flag inputs, condition and fallback NZCV. `Conditional.source_flags` identifies the original Lean AddWithCarry flags with the native arithmetic definitions for every positive bit width, including signed overflow and unsigned borrow. It imports and rechecks the original pinned `ProofLib.BV.Flags` module. `Conditional.test_iff` classifies all 16 conditions over all 16 flag assignments.

## Complete conditional-compare register and immediate cells

The original physical decode cells `G6.pair.dm.465.sb.271` and `G6.pair.dm.465.sb.274` each contain 1,048,576 words. They split the common mask `0x3fe00410 = 0x3a400000` on bit 11. `Conditional.raw_complete`, `raw_cell`, `raw_fields`, `numeric` and `raw_decode` identify the exact operand tuples and original decoder output. The original HOL roots `CLOSURE_{W,X}{CCMN,CCMP}_{REG,IMM}` give physical little-endian fetch and successors on every source state. The eight roots include the complete register/vector/memory/history frame, all four written flags and the PC increment. The flag formula and condition lookup use the native arithmetic and condition definitions proven above, with zero registers, aliased source registers, immediate zero, and AL/NV in their original semantics.

`Conditional.graph_iff`, `all_outcomes_iff`, `fullStep` and `events` prove the state and trace partitions against original Lean executions. At aligned PCs state agreement in both directions holds exactly when the Linux machine is running and fetch is permitted. At misaligned PCs it holds exactly for nonrunning machines. The native history stays unchanged. Linux records the fetch PC and, for executable fetch with DIT disabled, the width-truncated operand values and initial NZCV. A register instruction records both source values and an immediate instruction records the first register. `Division.representatives` supplies the bidirectionally represented matched inputs for each word. The two native theorem exports, in WCCMN, WCCMP, XCCMN, XCCMP order, have SHA-256 `19650b3f125d1516ad37706660ca52f7e6fd9901d72526338fd96cccbacd720a` (register) and `de39ae9d6472d81e4b0f403953f62ad3835256f5dc26042408613f1590a887a2` (immediate).

## Complete conditional-select cell

The original physical cell `G6.pair.dm.478.sb.267` contains 4,194,304 words. Every W/X CSEL, CSINC, CSINV and CSNEG, including their conditional set, set-mask, increment, negate and invert aliases, is covered for all source/destination fields, all original four-bit conditions, zero/discard registers and all original flags. `Select.raw_complete`, `raw_fields`, `raw_decode` and `numeric` prove exact coverage of the physical mask `0x3fe00800 = 0x1a800000`. Native `CLOSURE_{W,X}{CSEL,CSINC,CSINV,CSNEG}_TOTAL` and Lean `Select.numberGraph_iff` identify the actual native selected result with its full unsigned natural value on the same typed frame term. They account for width truncation, modular negation/increment and bitwise inversion. The eight assumption-free native theorem strings in that order have SHA-256 `a2223856597cb441282901077a3c6d7459bd4d010e5f59e0e7bf8cc8647df588`.

`Select.graph_iff`, `all_outcomes_iff`, `fullStep`, `fullTrace` and `events` cover both successor directions and every Linux status, fetch permission and alignment. The native history is preserved. The full Linux observation includes the source PC plus both width-masked inputs and old NZCV when permitted by the DIT policy. Matched executable initial states use the same `Division.representatives` coverage proof as the preceding rows.

## Complete conditional branch cells

Three exact source-selected cells contain 142,606,336 words. `G6.pair.dm.393.sb.256` contains 8,388,608 B.cond encodings with all 16 conditions and signed 19-bit displacements. `G6.pair.dm.373.sb.258` contains 67,108,864 W/X CBZ and CBNZ encodings with 19-bit displacements. `G6.pair.dm.381.sb.262` contains 67,108,864 TBZ/TBNZ encodings with bit positions 0 through 63 and signed 14-bit displacements. `TestBranch.flags_complete`, `compare_complete`, `bit_complete`, their `*_fields` inverses, `raw_decode`, `numeric` and `raw_counts` identify all physical words. `CLOSURE_BRANCH_OFFSET19` and `CLOSURE_BRANCH_OFFSET14` bind the native sign extension to the signed integer displacement on the Lean side.

The nine native `CLOSURE_BCOND_TOTAL` and `CLOSURE_{W,X}{CBZ,CBNZ,TBZ,TBNZ}_TOTAL` roots consume all four fetched bytes and characterize each full native state successor. They always record a jump, including for fall-through, and preserve all registers, NZCV and all memory bytes. `TestBranch.graph_iff`, `all_outcomes_iff`, `fullStep`, `fullTrace` and `events` classify the Linux state and exact DIT-dependent observations. With aligned fetch addresses, state agreement requires running status and either permission to fetch or a taken zero-displacement branch, whose projected PC coincides with a denied-fetch halt. At a misaligned PC, both successor sets are empty precisely for nonrunning Linux inputs. The native event retains the source address, selected destination and taken flag. For an executed branch with DIT disabled, Linux observes the old NZCV or the width-masked operand in addition to the source PC. `Division.representatives` covers matched inputs.

The immutable conditional-compare revision `8638ffe0` passed both original kernels and leanchecker in 305.234 seconds. Receipt `replay-8638ffe0.json` records the module set.

## Complete original multiply and multiply-accumulate cells

The complete original shared row `G6.pair.dm.533.sb.310` has 4,194,304 W/X MADD and MSUB words. The unsigned widening accumulator row `G6.pair.dm.533.sb.325` has 2,097,152 UMADDL and UMSUBL words. The signed and unsigned high-half rows `G6.pair.dm.533.sb.321` and `.323` each have 32,768 words. `Multiply.acc_complete`, `long_complete`, `signed_high_complete`, `unsigned_high_complete`, `raw_fields`, `raw_counts` and `numeric` establish exact whole-cell raw coverage. The eight original native `CLOSURE_{W,X}{MADD,MSUB}_TOTAL`, `CLOSURE_{S,U}MULH_TOTAL` and `CLOSURE_{UMADDL,UMSUBL}_TOTAL` roots consume the four physical fetch bytes and quantify every initial state, register field and successor. Native fetch and Lean `Multiply.integerGraph_iff` identify the result as the least nonnegative modular representative of an explicit mathematical integer expression. UMULH gives the exact natural quotient `x*y/2^64`. SMULH gives the residue of the signed floor quotient including for negative products. The source-checked `ProofLib.BV.Norm` theorem supplies the unsigned high-half identity.

`Multiply.graph_iff` and `all_outcomes_iff` prove exact full-architecture agreement and both mismatch complements on arbitrary related original states. `fullStep`, `fullTrace` and `events` cover every fetch, permission, source status and DIT case. The native history remains unchanged. With DIT disabled the Linux high-half instruction additionally records both input register values and a third, zero-register value. `primecover_words` identifies the exact words at PCs 0x40002c, 0x400038 and 0x400058. The four native theorem files have SHA-256 `b3ddcbbbc27d9026637354fc63649936c341f969ec4675917499fe541b269296` (MADD/MSUB), `a9f0d4ea58fd91114620f2b0515542e907b55a7c90830614515b1c276187a252` (UMULH), `a9ea90d0bfcfffffcfe5334e6ef15e3303c866c070d011563c06cc3969ae47a1` (SMULH), `3d66f15979e539e0f2a5d394dfafe2a30c164ea6a9d3e638eaed4becd9398e07` (UMADDL/UMSUBL).

The immutable conditional-select revision `018d6d5e` passed both kernels and leanchecker in 323.615 seconds and conditional-branch revision `b9b990a6` in 329.173 seconds. Receipts are saved under their revision IDs.

The workload-level `Multiply.PrimeCover.source_step` theorem proves existence and uniqueness in both successor sets at the three binary PCs, equality of architectural outputs, the PC increment, preserved native history and the exact mathematical destination. `high_zero` characterizes the high-half overflow test, `add_minus_one` proves the guarded product-minus-one recurrence with X10 all ones, and `trial_remainder` proves the subtraction at 0x400058 computes the mathematical remainder when X13 holds the trial quotient. Native `CLOSURE_PRIME_{UMULH,MADD,MSUB}_STEP` retains each physical word's four byte conditions and full original successor relation.

## G4 full physical successor formulas

The proof-producing importer now binds all three original PrimeCover multiply successor propositions. `PhysicalFormula.ml` takes the actual kernel theorems `CLOSURE_PRIME_UMULH_STEP`, `CLOSURE_PRIME_MADD_STEP` and `CLOSURE_PRIME_MSUB_STEP`. It serializes each entire quantified conclusion, including the physical four-byte image, the original `arm` relation on the left, alignment, existential PC/result witnesses, the ordered arithmetic, destination register, all six native state coordinates and the original event history. The ranked de Bruijn tree carries explicit binder and equality types. The original kernel reparses the literal Lean token lists, checks the applications and binders, and obtains the reconstructed propositions using `EQ_MP` on the existing closed native proofs. The three full root literals have certificate SHA-256 `66d0f40b9e6bf855e3cd1311ef1f9e492179c0561a7e67ba987e59c248101381`.

Lean's `PhysicalLanguage` gives each checked source operator a typed meaning, with complete register/vector/memory functions plus the seven-constructor event history. `PhysicalTerms` kernel-checks literal serialization and the split into the retained four-byte guard and successor expression. `Physical.original_iff`, `original_comparison_iff`, `observations`, `deterministic` and `all_coordinates` consume that exact structure to prove full forward/backward step and trace comparison with the original DeepMind machine. The typed source relation on the left of `original_comparison_iff` is constrained by the precise full proposition replayed in the native kernel. The native kernel establishes source theoremhood, while Lean checks the denotation and transport against its own original model.

The semantic controls apply typed AST transformations to the imported MSUB outcome. `Physical.swapped_operands_fail` provides aligned physical bytes and real coordinate inputs giving 8 for X11-X13*X12 and -8 modulo 2^64 for X13*X12-X11. `dropped_alignment_fails` provides a misaligned physical image for which the mutation adds a spurious successor. The HOL checker also rejects substituting IADD for ISUB at the original proof inference itself. This complete-conclusion binding covers these three physical words. The four multiply-family rows retain their source-family results above; extending the same full-proposition binding to every symbolic operand and the broader language remains open.

The immutable `f531e7d7` multiply-family revision completed in 354.079 seconds, including both original kernels, upstream `ProofLib.BV.Norm` and leanchecker.

## G4 symbolic multiply-family formulas

All eight original multiply-family propositions now receive the same checked full-conclusion transport as the workload words. Their frozen cells collectively contain 6,356,992 words. `multiply-formulas.cert` (SHA-256 `aeaa334afcb07c2f9e45e82473366bd7f074eef050beb32ef5ca92b7c53a6a90`) retains source-order quantification over every register bitfield and both states. Original `EQ_MP` replays all eight closed proofs against `MultiplyFormulaTokens.lean`. The typed code includes the exact natural numeral arithmetic that reconstructs the physical instruction bytes, 32/64-bit conversion and arithmetic, the zero-register read/discard branches, and the complete six-coordinate successor.

`Physical.MulFamily.guard_iff` proves that the entire source byte predicate equals the original DeepMind memory-image predicate for every raw operand tuple. `outcome_iff` proves that the extracted graph agrees with the original operational partition including W32 zero extension and universal frames. `exact_original`, `comparison_iff`, `original_comparison_iff` and `observations` compose the imported formula itself with original Linux outcomes and DIT-dependent events on all states. Each high multiply quantifies exactly three source fields. Its unused Lean uniform argument is removed by the two-way schema proof. Other G4 opcode families remain outside this result.

## G4/G5 full PrimeCover memory formulas

The original HOL kernel checked both complete fetched STR/LDR propositions against `MemoryFormulaTokens.lean`. The certificate `memory-formulas.cert` has SHA-256 `6f185c0f2030459539c0d6072f0419ec1787a0ba787ec665ca34f25bb020b181`. The STR word is `0xf820788b` at actual PrimeCover address `0x400088`. The companion LDR `0xf860788b` supplies the opposite memory direction. The formula preserves the original physical base, shifted offset, operand, total byte memories, complete register/vector/flag value, PC and all seven history constructors. `CLOSURE_PHYSICAL_FIXED_REGISTERS` checks the three physical register accessors against the native register coordinate.

`Physical.MemSite.exact_original`, `deterministic`, `comparison_iff`, `original_comparison_iff` and `observations` connect the extracted formula with the original DeepMind step and full trace. Exact projected agreement requires both actions to be empty on a misaligned PC, or running, executable and appropriately readable/writable state on an aligned PC. Denied fetch and denied data access can therefore be distinguished even with identical instruction bytes. The latter theorem retains all original DIT-dependent effects and untruncated prior native event payloads. Isomorphisms `pack_unpack` and `unpack_pack` cover every history. The physical three-multiply-site predecessor `427972e6` passed independent immutable replay of the same author's proof sources in 367.874 seconds. No independent mathematical auditor has reviewed these additions.

## Replay

Use a fresh output directory and an immutable checkout of the desired proof revision.

```sh
source /tmp/isa-hol-tools/env
python3 isa_research/semantic_closure/hol_bridge/replay.py --out /tmp/hol-bridge-new
```

Flags `--dm`, `--hol`, and `--sb` override the original checkouts. The script checks their exact commit IDs and tracked sources. Baseline proofs and this worker's follow-up cover selected subobligations. They do not close G4, G5 or the G6 denominator. A repeat of the read-only revision on a mutable development tree failed when its certificate grew from four entries to six during the replay. The immutable replay above fixes the provenance of the six-entry result.

## Paused at the usage guard, 2026-12-13

The last fully checked development commit is `8953b4d0` (two physical memory source theorems); the latest complete immutable dual-kernel receipt is `replay-427972e6.json` (three physical multiply sites, 367.874 seconds). Clean runs for `14684f2a` and `8953b4d0` were interrupted at the explicit stop. Both receipts are empty and must not be counted. Their partial logs are `/tmp/jason-semantic-hol-clean-14684f2a/` and `/tmp/jason-semantic-hol-clean-8953b4d0/`.

Unfinished successor on `semantic-hol` in `/tmp/jason-semantic-hol`: `reg-memory-formulas.cert` (SHA-256 `57b45e88d01d32d8b4b6f0c5fe0d8169c892502a006cbc0a0a2ab48d049c0b30`) holds the actual eight complete W32/X64 register-offset source statements. Source HOL `CLOSURE_REG_MEMORY_FORMULAS_IMPORTED` checked all eight Lean literals with `EQ_MP`; `RegMemoryFormulaTokens.lean` and `RegMemoryFormulaTerms.lean` elaborate. `RegMemoryFormulaTransfer.lean` does **not** compile. Resume at lines 59 (numeral of the concatenated raw word), 90 (W32 existential binder syntax), 108 (event history map equality), and 128 (port types); see `/tmp/jason-regmemory-dev.log`. Attach its replay hook only after proving the Linux comparison, full event/fault partition and final cross-kernel check. These eight family formulas add zero verified cells. Same-agent work; no independent mathematical audit. No push.

## Full register-offset memory formulas

The previously paused general transfer now elaborates. All eight symbolic native
W32/X64, load/store and scale propositions have complete typed translations.
`RegMemoryComparison.original_comparison_iff` determines the exact agreement
domain of original DeepMind Step and the imported HOL proposition, including
denied fetch/data access, misaligned PC, bad SP and stopped inputs. Native
successors on a bad SP at an aligned PC are unrestricted. On a good SP the
native history prepends the exact event to the complete prior list.
`observations` retains the DeepMind fetch, data and DIT-dependent trace.

`RegMemoryDispatch.all_source_roots` builds a single relation satisfying all
eight transported propositions by fetching four physical bytes and recovering
the raw operands. `raw_comparison_iff` compares this relation on the entire
0xbfa0ec00/0xb8206800 row (262,144 encodings) without an assumed source
proposition. It uses no theorem about opcodes outside this row. This strengthens
the source-formula evidence for the already classified row and adds zero new
denominator cells. The typed operator interpretation, original-HOL proof and
Lean theorem are separate parts of the cross-kernel evidence. Codex
`native_memory` authored and checked this continuation; independent mathematical
review is pending.

Immutable proof revision `3b420dee` passed both original kernels and
leanchecker in 467.428 seconds. The original native kernel reconstructed the
eight complete formulas, regenerated the retained 15,236-byte certificate, and
rejected changing the first store event into a load. The clean replay also
checked the previous symbolic multiply and physical PrimeCover memory
conclusions. The exact source pins and certificate digests are in
`replay-3b420dee.json`.

## Finite memory paths and discarded data

For any finite list of fetched W32/X64 register-offset memory instructions,
`CLOSURE_MEMORY_FETCHED_PATH` equates the actual HOL ARM path with the path
through the selected original formulas. Both sides check every physical fetch
at its current source state. In Lean, `RegMemory.native_path`,
`linux_path` and `access_projection` establish unique final states and
an original complete Linux `StepsTrace` under the success conditions at every
step. Prior native history is arbitrary. Its newly prepended events appear in
reverse chronological order; the Linux memory-access projection lists exactly
the same accesses chronologically.

One physical word, `0xf87f681f` (LDR XZR,[X0,XZR]), distinguishes all
2^64 input words in the original Linux one-step observation when DIT is off.
At PC zero with X0=8, arbitrary data at address 8, and ordinary executable,
readable bytes, native SB always prepends just the eight-byte load at 8.
Linux observes the precise input word despite discarding the destination.
With DIT on its whole observation is the same two events for every input.
`CLOSURE_DISCARDED_LOAD` specializes the original arm theorem.
`DataTrace.discarded_load` and `distinct_values` certify the unique steps,
complete Linux traces and injectivity. The initial byte memory varies with the
input. Codex `native_memory` authored these proofs. Independent audit is pending.

## Unsigned immediate W32/X64 memory

The full `G6.pair.dm.668.sb.336` cell has 16,777,216 encodings (8,388,608
loads and 8,388,608 stores). Its native outer leaf is
`G6.sb.336.bf800000.b9000000`. The four native roots `CLOSURE_IMM_XSTR`,
`CLOSURE_IMM_XLDR`, `CLOSURE_IMM_WSTR` and `CLOSURE_IMM_WLDR` derive
from the pinned original decoder and `arm` relation. They quantify separately
over Rn, all 12 immediate bits, Rt, and both full states. Byte order, scaled
offset, modular address/PC, register-31 roles, full byte-map updates, retained
native events, and the unrestricted successor set for a bad SP all remain in
the actual proof. The native kernel accepted `EQ_MP` on the four closed
complete root literals.

Lean proves the encoding mask in both directions and recovers every field.
`Physical.ImmMemory.all_source_roots` gives a single fetched relation
satisfying the four source statements. `raw_comparison_iff` identifies exactly
when the two complete projected successor sets agree, including misaligned
fetch, halted status, failed SP, denied execution and denied data access.
`observations` retains the complete original Linux trace and prior native
history on successful SP entries. `matched_entries` proves when a total shared
byte map has a permitted original representative, including executable/writable
non-overlap for stores. The larger DeepMind outer leaf includes additional
cells. Same-author extension and validation by Codex `native_memory`; independent
mathematical audit is pending.

The clean `d7edecf2` path and discarded-load revision passed native HOL and
Lean/leanchecker in 469.244 seconds. The run reconstructed the source-selected
list theorem, looked up the actual fixed load, and audited the conditional-DIT
observation theorem and raw memory family. See `replay-d7edecf2.json`.

The immutable `f3d98349` immediate-family revision passed both original kernels
and leanchecker in 510.282 seconds. Its four regenerated source propositions
have SHA-256 `b137174b11e63dd1c505d09f01c924e3bc23617f82c81e60325e63a53637f39f`.
The exact revisions, module list and digests are in `replay-f3d98349.json`.

## Byte and halfword unsigned-immediate addressing

Another 33,554,432 words form four 8,388,608-word cells intersecting DM outer
668 with SB 347, 367, 392 and 413. These are the unsigned byte and halfword
loads/stores, and the signed byte and halfword loads to W32 or X64. The source
roots in `NarrowMemory.ml` preserve every register bit, address, immediate,
destination alias, wrapping halfword update, SP and event input. Native
`CLOSURE_NARROW_READ8/WRITE8/READ16/WRITE16` independently connect the typed
byte-map primitives to native components, including the two wrapping locations
of a halfword. Their comparison uses the original model sources and retains the
physical distinction between sign extension to 64 bits and sign extension to
32 bits followed by zero extension.

`NarrowMemory.complete` and `decode_word` identify the joint raw mask
0xbf000000/0x39000000 and the original decoder result. `Physical.Narrow`
proves the exact forward/backward successor condition for all states, joint
executable representatives and full native/Linux memory effects.
`all_source_roots` satisfies all eight source statements with one fetched
relation; `raw_comparison_iff` uses it directly. The proof author and
development checker is Codex `native_memory`. Independent review is pending.

## Complete unsigned-immediate load/store mask

All 67,108,864 words matching 0x3f000000/0x39000000 now have a single fetched
comparison. `ImmediateMemoryPartition.all_roots` satisfies the twelve shared
full original HOL memory formulas and the remaining native stuck formula.
`comparison` establishes the exact bidirectional successor criterion for any
relation interpreting those formulas, every related entry state, and the
original Linux `Step`. `fetched_comparison` instantiates it directly.
`split`, `field_bijection`, `low_independent` and `counts` check the
partition of words and the counts using Lean's kernel.

Effective Linux row 668 has 62,914,560 words. Its five shared cells contain
50,331,648 words. Another 12,582,912 are SB-outside, of which 4,194,304 are
Linux LDRSW and 8,388,608 are reserved. The 4,194,304-word priority prefetch
row 613 is also SB-outside. On all 16,777,216 outside words an original SB
state has no successor. Every running Linux state has the exact successor
in `MemOutside.fullStep`, including failed fetch, reserved decode, SP faults
and permission faults. `fullTrace` computes every Linux effect. In particular
an executable, aligned instruction fetch for PRFM advances the PC and emits
the target address as a zero-byte read for every hint, DIT state, data
permission and SP alignment (`prefetch_hint`).

The original HOL decoder rejection and byte-guarded `arm s t <=> F` are in
`MemoryOutside.ml`. The native kernel reconstructed the source proposition
from the identical typed literal consumed by Lean. The certificate SHA-256 is
`39fcf97cbe1251cd6a8552e6122ae4a03ab407cc03c92c26858179e3ed5fda71`.
Codex `native_memory` authored and development-checked these proofs. Independent
mathematical audit and other instruction families remain open.

The clean immutable `b0df3d37` byte/halfword revision passed the original
HOL kernel, original Linux Lean sources and leanchecker in 538.918 seconds.
All eight regenerated source formulas were checked and every formula artifact
was reproduced. The original revisions and hashes are in `replay-b0df3d37.json`.

## Unscaled and register-offset prefetch

DM outer rows 621 and 625 each cover 524,288 words. Every word is outside
the original SB decoder. The full HOL byte-guarded roots in `Prefetch.ml`
were reimported into the original kernel from the same typed literals that
Lean interprets. The unscaled form accepts all signed imm9 fields. Half of
the register-offset encodings yield Linux PRFM and half are reserved. The
raw inverse, arbitrary operand fields and exact 262,144/262,144 split are
kernel-checked in `PrefetchDecode.lean`.

`PrefetchRow.fullStep` and `fullTrace` characterize all original Linux
successors and observations on both rows, including failed code fetch,
reserved extend options and nonrunning states. `fetched_comparison` gives
the exact two-sided native comparison. For one fixed word, 0xf8bf6800,
`all_addresses` constructs original Linux states with every memory byte
data-unreadable. With either DIT setting the machine still advances and emits
any chosen one of the 2^64 distinct zero-length read addresses. The matched
native word has no SB successor for any prior history. Same-author proof
and development verification by Codex `native_memory`. Independent audit
remains open.

The immutable `4d51f91d` whole-mask revision passed original HOL and original
Linux Lean/leanchecker in 549.575 seconds. All thirteen complete source
propositions were regenerated. The integration Lean audit reproduced its
complete types, standard axiom lists and proof-dependency export from that
clean build. The same-author twelve-row validator reproduced the two original
first-match tables on every low-field completion. Evidence is recorded in
`replay-4d51f91d.json` and `../evidence/immediate-partition.json`.

## Scalar and SIMD PC-relative literal memory

The complete raw mask 0x3b000000/0x18000000 has 134,217,728 words. Original
DM outer 720 (scalar) and 732 (SIMD) each contain 67,108,864 and each lies
entirely outside SB. The genuine universal HOL `arm` rejection and exact
typed import are in `LiteralMemory.ml`, `LiteralMemoryTerms.lean` and
`LiteralMemoryComparison.lean`. Lean checks the physical encoding in both
directions, all 19 signed displacement bits, every destination and the eight
equal-size width/action classes. In Linux, six load classes select 32, 64 or
128 data bits, one class prefetches and the final SIMD class is reserved.
`fullStep` and `fullTrace` retain every successor, failed instruction fetch,
data fault, register update, wrapping PC-relative address and original effect.
`fetched_comparison` gives the exact two-way comparison on all related entries.

`LiteralRow.dit_addressing` proves the original Linux effect distinction
on actual fetched bytes from the two discarded loads 0xf87f681f and
0x5800005f. Both read the same arbitrary 64-bit value at address 8 from PC
0. With DIT enabled the register-offset trace contains the PC and access.
The literal-load trace also contains all 64 data bits, even though XZR
discards the data. The original SB kernel accepts the former word and has no
successor for the latter. Same-author proof and development checking by
Codex `native_memory`; independent audit remains open.

The immutable `e9c3950b` prefetch revision passed original HOL and original
Linux Lean/leanchecker in 556.248 seconds. The four complete original
rows have the exact normalized exports in `../evidence/prefetch.json` and
the native receipt is `replay-e9c3950b.json`.

The immutable `8ef8cfb7` literal-memory revision passed original HOL and
original Linux Lean/leanchecker in 572.549 seconds. The audited value
paths and normalized complete original proposition are recorded in
`../evidence/literal-memory.json` and `replay-8ef8cfb7.json`.

## Pre/post-indexed W32 and X64 writeback

The two complete original SB selectors 332 and 334 under DM 679 each cover
2,097,152 words. The real decoded signed nine-bit displacement, pre/post
mode, load/store direction, widths, independent Rn and Rt, memory bytes,
base writeback and native history are preserved. `WritebackPorts.ml` proves
the component orthogonality condition in original HOL for both widths.
`WritebackMemory.ml` derives eight complete native `arm` formulas and
`WritebackComparison.lean` proves one raw byte-fetched relation satisfies
all eight. Native `d=n ⇒ d=31` is the exact alias guard.

Each mode contains 63,488 encodings with the same non-31 base and destination.
At an aligned PC the original SB semantics admits every successor for such
a word. The original Linux decoder rejects both store and load forms; a running
machine halts with only the PC event, and a stopped machine has no successor.
For the equal field value 31, Rn is SP while Rt is XZR/WZR. The normal
writeback remains enabled provided SP alignment and access permissions hold.
The original-model comparison covers both directions, full traces, all faults
and stopped states. It checks when a representative exists for each admitted
byte map, including the executable/writable disjointness condition for stores.
Codex `native_memory` authored and development-checked this proof. Independent
audit remains open.

Immutable W/X writeback replay of `c29b6342` passed in 644.690s. The clean original HOL byte-for-byte export and exact Lean audit/leanchecker export match `evidence/native-writeback.txt` and `evidence/writeback-lean.txt`. The four complete SB 332/334 pair and outer rows validate over 4,194,304 words. Auditor: Codex native-memory lane, original HOL Light and Lean 4 kernels. The whole DM 679 outer and the other addressing modes remain separate.

## Complete pre/post-indexed signed-imm9 partition

The Lean theorem `WritebackPartition.fetched_comparison` links a single
byte-fetched relation to all 25 original HOL Light conclusions and the original
Linux `Step` over 16,777,216 words (`0x3f200400 = 0x38000400`). The
three disjoint raw subdomains contain 8,388,608 narrow shared encodings,
4,194,304 W/X shared encodings and 4,194,304 original-SB-stuck encodings.
Each narrow source cell contains 1,048,576 encodings, including 31,744
unpredictable non-SP alias encodings. The original Linux decoder rejects the
alias in stores, unsigned loads and signed-to-W or signed-to-X loads. For
valid shared operations, the theorem gives both directions of successor
matching, register and byte-map updates, exact permissions, all indexing
modes and the data-dependent versus DIT-masked event sequence. In the
SB-stuck complement Linux decodes 1,016,832 signed word-to-X load encodings
and rejects 3,177,472. Its original signed load applies writeback, memory
and stack checks and reveals its four-byte payload exactly when DIT is off.
Nonrunning endpoints have no original Linux transition throughout.

Auditor: Codex native-memory lane. Development original HOL reconstruction,
Lean kernel and proof-value dependency audit passed. The signed-to-W versus
unsigned mutation was deliberately rejected by the original HOL kernel.
Immutable fresh replay and the 16 narrow ledger bindings will be recorded
after the frozen source replay. The full DM 679 outer includes unscaled and
register-offset modes and remains a separate obligation.

Immutable replay of `3fe99696` passed both original kernels in 693.179s. All 25 reimported original HOL formulas matched byte-for-byte. Lean kernel-checked the common fetched comparison and 16 row bindings; the proof-value audit reached all 25 literals, the three original Linux decode theorems and actual original step. All 16 complete narrow original pair/outer obligations validate.

## Complete unscaled signed-imm9 memory family

The original models now have a single typed, byte-fetched comparison for all
8,388,608 unscaled words (`0x3f200c00 = 0x38000000`). Native ARM and Linux
share five complete original selectors covering 6,291,456 words. The other
2,097,152 have no original native successor. Linux decodes 524,288 LDURSW
and 524,288 PRFUM forms there and rejects the remaining 1,048,576. The
effective DM 679 share of this mask is 7,864,320 after earlier DM 621
prefetch dispatch. Coincident data and base registers are permitted across
all twelve shared leaves, including stores; each state, fault, permission and
DIT trace case is explicit. The permission realization is necessary and
sufficient for every byte image and register assignment.

Auditor: Codex native-memory lane. Development original HOL reimport and
Lean kernel checked 12 full native load/store roots plus the unsupported
complement. The well-typed substitution of Rt for Rn in the store address
failed original HOL reconstruction. Clean dual replay and ledger receipts
are pending. The remaining DM 679 register addressing and its complete
outside pair are separate.

Immutable replay of `f88d830b` passed both original kernels in 750.163s. The 13 reimported HOL formulas, exact Lean types, legal axiom sets and dependency paths matched the normalized records. The frozen validator passed on all ten complete unscaled pair and outer rows.

### Complete register-offset addressing mask

Original HOL Light reconstructed 46 byte/halfword formulas and five disjoint
unsupported formulas, supplementing the eight W/X roots. Lean checked the
universal bidirectional fetched comparison, every original Linux step and DIT
trace, and permission realization for arbitrary byte images and independent
Rn, Rm and Rt. Kernel counts over 8,388,608 words give 1,441,792 with a
successor instruction in both decoders, 327,680 only in native HOL, 1,703,936
only in Linux and 4,915,200 in neither. All ten native-only variants are byte
transfers with S=1. Their native outcome still executes the transfer on an
aligned ready base; the original Linux step halts a running machine and its
trace contains only PC. The register family is checked in development by the
Codex native-memory lane; immutable replay and the 24 frozen row receipts
are pending. The complete effective DM 679 row additionally needs the two
remaining reserved addressing cubes and cross-mode composition.

### Entire original Linux DM 679 dispatch row

One byte-fetched relation satisfies all 99 original HOL formulas. The Lean
kernel proves its full bidirectional comparison on every one of the
57,671,680 effective DM 679 words. The 37,027,840-word exact outside pair
has no native ARM successor on any entry; both successor sets correspond
exactly when the Linux state is non-running. Full Linux halts, exceptions,
moves and effects follow the six routing cases and their original step roots.
The complement comprises 4,194,304 writeback, 1,572,864 unscaled, 6,094,848
register, 8,388,608 unused immediate and 16,777,216 unused register words.
The census uses a kernel-checked bijection with eleven selector bits and
three independent five-bit physical fields, retaining earlier LSE and PRFM
selector priorities. The two new reserved HOL formulas reimported against the
original native relation. Auditor: Codex native-memory lane. Development
kernel checks passed through the total comparison and counts. Immutable
dual-kernel replay and full-outer frozen receipts are pending.

Immutable original dual replay of register-offset source revision
`ff4dbad4` passed in 828.156s. All 59 formulas reproduced exactly;
substituting unsigned for signed W-index extension failed native
reconstruction. A separate clean `leanchecker` pass checked the exact
root types and value dependencies, including every original formula.
All 24 new frozen pair/outer rows passed the validator.

### Original AdvSIMD structure-memory complement

For DM 949, both raw first-match masks, every field, the original Linux
decoder, all successors and DIT effects reduce in the Lean kernel. The
raw 8,650,752-word union contains 6,201,344 words outside every native
selector. Twelve original HOL raw no-successor formulas cover that entire
complement and reconstructed from their typed literals. Its two-way
transition comparison holds exactly at non-running Linux entries. The
remaining 2,449,408 words intersect nineteen native selectors. They include
several distinct contiguous and interleaved vector operations. The native
successor comparisons on these shared selectors remain open. Development
auditor: Codex native-memory lane; the complement's cold replay is pending.

Immutable DM679 source revision `30c7ac5a` replayed both original kernels
in 877.406s. The 99 typed native propositions and normalized original-root
dependency audit matched the stored evidence. The frozen dispatch validator
exhausted 2,048 physical key assignments, checked register independence and
all 29 first-match pairs. Both the full effective outer and its complete
outside pair passed.

### AdvSIMD single-register structure transfers

The eight complete original native LD1/ST1 formulas now cover every
one-register D or Q transfer on the four selectors SB 548, 553, 558 and
563. The 540,672 words include 524,288 post-index words and 16,384 with
no offset. Every size field, data and base register, post-index register,
immediate sentinel, wraparound byte and vector high half is quantified.
The new byte ports have original checked HOL read/patch characterizations
and checked Lean read64/write64/read128/write128 correspondences. This gives
the full architectural and history relation, Linux status/fetch/permission
and DIT complements, and necessary and sufficient matched entry permissions
even at wrapped memory addresses. Development auditor: native-memory Codex
lane, both original kernels checked all eight roots. The clean replay and
eight new frozen pair/outer rows are pending.

### Immutable multiple-structure outside receipt

Source `f0d73bec` replayed the two original kernels in 895.627 seconds.
All 12 native stuck roots and the unrestricted actual fetch, step and
trace partition passed. The external Lean audit compiled twice against
the immutable proof objects with identical stdout and passed `leanchecker`.
The frozen selector audit checked all 1,056 cubes, all 19 nonempty
source overlaps and the 6,201,344-word outside pair. Auditor was the
native-memory Codex lane. Residual shared operations remain separately tracked.

### Contiguous two-, three- and four-vector LD1/ST1 selectors

Twenty full original HOL transfer propositions cover the ten original SB
rows for the supported Q pair, D/Q triple and D/Q quadruple in bare and
post-index modes. The checked Lean census is 1,351,680 words, including
1,310,720 post-index words and 40,960 bare words. The original physical
register sequence wraps modulo 32. Generic byte-map and SIMD-register
inductions connect each projected memory transfer to real Linux execution.
The checked fetched comparison includes all status, fetch, SP and permission
complements, the whole contiguous event, DIT and source history, and the
necessary and sufficient common entry permissions. Development auditor:
native-memory Codex lane with original HOL and Lean kernels. Immutable
replay and twenty frozen pair/outer rows are pending. Five interleaved
selectors remain for full DM 949 closure.

### Immutable single-vector LD1/ST1 receipt

Source `85dbc00d` replayed both original kernels in 915.255 seconds.
All eight native propositions and the well-typed store-Rt/Rn mutation
control passed. The imported external comparison passed its independent
Lean kernel registration and dependency audit. The frozen validator
checked all four complete SB cubes, their four DM 949 pairs and
540,672 raw words. Auditor was the native-memory Codex lane.

### All interleaved original LD2/ST2 and LD3/ST3 rows

The last five shared AdvSIMD structure selectors contain 557,056 words.
Forty-two positive source propositions cover the two- and three-register
lane permutations and six original NONE propositions cover the 69,632
D-register size=3 words. The kernel census gives 487,424 positive words.
The HOL proof derives every lane circuit from original symbolic bit
identities, including three-way row/column indexing. Lean checks the same
circuits against both original interleave functions and proves disjoint
wrapped byte patches commute. The comparison includes actual fetched
steps, DIT traces, alignment/status/permission faults, bare/immediate and
general register postindex, and all physical operands including R31.
The matched entry theorem requires the actual source decode to succeed.
Development auditor was the native-memory Codex lane using the HOL and
Lean kernels. Immutable replay and ten frozen pair/outer rows are pending.

### Immutable two-, three- and four-register LD1/ST1 receipt

Source `3242b47f` passed both original kernels in 995.383 seconds.
All twenty native propositions, the retyped fourth-register mutation
control, and the imported external comparison audit passed. The frozen
validator checked all twenty pair and source rows, totalling 1,351,680
words. Auditor was the native-memory Codex lane.

### Entire original AdvSIMD multiple-structure selector

The full DM 949 comparison now covers all 8,650,752 words in its two
physical masks, 262,144 bare and 8,388,608 post-index. The kernel proves
the exhaustive partition into 6,201,344 source-outside, 540,672 one-register,
1,351,680 multi-register contiguous, 487,424 legal interleaved and 69,632
reserved interleaved words. The full fetched relation satisfies all 88
typed native action propositions, including unavailable encodings. Every
related starting state has an exact forward-and-backward agreement criterion.
Where a source successor exists, the native history theorem recovers its
corresponding event, and the original DM trace theorem covers every fetched
word including outside and reserved paths. Development auditor was the
native-memory Codex lane. Immutable kernel receipts and both frozen DM
outer-mask entries are pending.

### Interleaved AdvSIMD immutable original replay

Both pinned original kernels passed at `af39371e` in 1390.714 seconds. The five shared pairs and five complete SB masks cover 557,056 words. The 42 positive roots cover 487,424 words and six reserved roots cover 69,632. Native HOL rejected the changed byte-lane placement at typed proof comparison. Lean checked the exact fetched action, failure complements, histories, matched entries and original data-dependent trace. The separate dependency audit and `leanchecker` invocation used the same author's proof, with ordinary Lean foundations. The encompassing two DM949 masks have their own proof and receipt.

### Both AdvSIMD structure outer masks, immutable replay

The immutable two-kernel replay at `fb4669bf` passed in 1406.686 seconds. The two original DM949 mask entries now have a normalized receipt, audited proof paths through all four subfamilies and an independent kernel executable check. Every one of the 8,650,752 raw words lies in the proved partition, with the 262,144 bare and 8,388,608 post-indexed counts verified separately. All source checking and audit code in this lane has the same author.
