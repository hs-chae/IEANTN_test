# Unsigned-immediate memory rows

The new whole-row validator covers twelve previously open G6 rows. The four
paired narrow cells and four complete SB outer selectors are 347, 367, 392
and 413. Each selects 8,388,608 distinct words. Two more paired rows are
`G6.pair.dm.613.outside` and `G6.pair.dm.668.outside`. The complete outer
rows are `G6.dm.613.ffc00000.f9800000` and `G6.dm.668.3f000000.39000000`.
The existing evidence for SB 336 and its paired cell is already in the ledger.

Import `memory_partition_rows` in the integration verifier. Dispatch entries
in its `KEYS` to `validate(spec, row)`. Use `evidence/immediate-partition.json`
for all twelve rows, `PROVED_UNSUPPORTED` for the two original SB-outside
pairs, and `PROVED_DISCREPANCY` for the other ten.

The ordinary original-kernel replay regenerates `narrow-memory-formulas.cert`,
`imm-memory-formulas.cert` and `outside-memory-formulas.cert`. After this,
compile `OriginalClosure.ImmediatePartitionAudit` with the existing
`compile . OriginalClosure.ImmediatePartitionAudit` function and replay it
with `leanchecker -v OriginalClosure.ImmediatePartitionAudit`. Call
`memory_partition_rows.replayed(out)` at the same stage as the other recorded
exports. It compares exact audited proposition types, allowed axioms and
transitive proof-value dependencies, plus all thirteen complete native
formulas in binder order. Its inputs are the captured audit log and the three
certificates in `out/original-kernels`.

`memory_partition_rows.receipt(spec)` rebuilds the evidence object from local
files. The validator rechecks all original first-match dispatch guards against
all free low fields and verifies the frozen census rows, original source pins
and immutable certificate digests.

## Unscaled and register-offset prefetch

The adjacent four original rows use `prefetch_rows.KEYS` and
`evidence/prefetch.json`. The two `.outside` pairs have status
`PROVED_UNSUPPORTED`; the DM 621 and 625 outer rows have status
`PROVED_DISCREPANCY`. Import `prefetch_rows`, dispatch its `validate(spec,row)`,
compile and leancheck `OriginalClosure.PrefetchAudit`, and call
`prefetch_rows.replayed(out)` on the full replay output directory. This
compares the normalized original HOL and exact Lean exports recorded in
`evidence/native-prefetch.txt` and `evidence/prefetch-lean.txt`.

## PC-relative scalar and SIMD literal memory

The four complete raw literal-memory rows use `literal_memory_rows.KEYS`
and `evidence/literal-memory.json`. Set the two `.outside` pairs to
`PROVED_UNSUPPORTED` and the complete DM 720 and 732 outer rows to
`PROVED_DISCREPANCY`. Import `literal_memory_rows`, register its
`validate(spec,row)`, compile and leancheck `OriginalClosure.LiteralMemoryAudit`,
and call `literal_memory_rows.replayed(out)`. This compares the normalized
original HOL proposition and Lean types, axiom lists and value dependencies
in `evidence/native-literal-memory.txt` and `evidence/literal-memory-lean.txt`.

## W/X pre/post-indexed writeback

Register the four keys in `writeback_rows.KEYS` as `PROVED_DISCREPANCY`
with `evidence/writeback.json`. Import `writeback_rows`, dispatch
`validate(spec,row)`, compile and leancheck `OriginalClosure.WritebackAudit`,
and call `writeback_rows.replayed(out)`. The value-path audit binds both
original sources, the eight full native formulas, the alias complement,
matched entries, and traces. The frozen top-level selector check proves
the complete SB 332 and 334 cubes each lie in original DM 679.

## Complete pre/post-indexed signed-imm9 partition

Register the 16 keys in `narrow_writeback_rows.KEYS` as `PROVED_DISCREPANCY`
with `evidence/narrow-writeback.json`. Compile and leancheck
`OriginalClosure.NarrowWritebackAudit`, register its normalized stdout in
`OriginalClosure.NarrowWritebackAudit.log`, and call
`narrow_writeback_rows.replayed(out)` and `validate(spec,row)`. The
25-root partition contains all 16,777,216 pre/post-indexed words, including
the 4,194,304-word SB-stuck complement lying inside the wider DM 679
`.outside` pair. The latter entire pair contains 37,027,840 words.

## Complete unscaled signed-imm9 partition

Register the ten keys in `unscaled_rows.KEYS` as `PROVED_DISCREPANCY`
with `evidence/unscaled.json`. Compile and leancheck
`OriginalClosure.UnscaledAudit`, register its stdout in
`OriginalClosure.UnscaledAudit.log`, and call `unscaled_rows.replayed(out)`
and `validate(spec,row)`. The 13-root partition covers 8,388,608 raw words,
including the earlier 524,288-word DM 621 PRFUM selection.

## Complete register-offset grid

Register the 24 keys in `register_grid_rows.KEYS` as `PROVED_DISCREPANCY`
with `evidence/register-grid.json`. Compile and check
`OriginalClosure.RegisterGridAudit`, retain its exact stdout as
`OriginalClosure.RegisterGridAudit.log`, then call `register_grid_rows.replayed(out)`
and `validate(spec,row)`. The immutable source revision is `ff4dbad4`.
The raw mask includes the eight older W/X roots and the earlier DM625 hint.

## Whole DM 679 addressing selector

For the two keys in `addressing_rows.KEYS`, mark the effective DM outer
`PROVED_DISCREPANCY` and the full outside pair `PROVED_UNSUPPORTED` with
`evidence/addressing.json`. Compile and leancheck `OriginalClosure.AddressingAudit`,
retain its stdout in `OriginalClosure.AddressingAudit.log`, and call
`addressing_rows.replayed(out)` plus `validate(spec,row)`.
The validator independently binds all 29 original dispatch pairs and the
three earlier first-match exclusions to the kernel census.

## AdvSIMD multiple-structure outside pair

Register `structure_outside_rows.KEYS` as `PROVED_UNSUPPORTED` with
`evidence/structure-outside.json`. Compile and leancheck
`OriginalClosure.StructureOutsideAudit`, preserve its exact stdout in
`OriginalClosure.StructureOutsideAudit.log`, and invoke `replayed(out)`
and `validate(spec,row)` in `structure_outside_rows`. The validator
checks 1,056 cubes of 8,192 instructions against both ordered frozen
decoders and all 20 DM 949 pairs. The outside evidence covers 6,201,344 words.

## AdvSIMD contiguous one-vector LD1/ST1

Register the eight keys in `structure_one_rows.KEYS` as `PROVED_DISCREPANCY`
with `evidence/structure-one.json`. Compile and leancheck
`OriginalClosure.StructureOneAudit`, preserve its stdout in
`OriginalClosure.StructureOneAudit.log`, and invoke `replayed(out)` and
`validate(spec,row)` from `structure_one_rows`. This covers the complete
selected cubes for 548, 553, 558 and 563 and their four DM 949 pairs.

## AdvSIMD contiguous two-, three- and four-vector LD1/ST1

Register the twenty `structure_many_rows.KEYS` as `PROVED_DISCREPANCY`
with `evidence/structure-many.json`. Compile and leancheck
`OriginalClosure.StructureManyAudit`, preserve stdout as
`OriginalClosure.StructureManyAudit.log`, and invoke `replayed(out)`
and `validate(spec,row)` from `structure_many_rows`. This binds ten
complete SB cubes and the ten corresponding DM 949 pairs.

### Interleaved AdvSIMD structure pairs

Import `interleaved_rows` in the main validator, select its ten `KEYS` with status `PROVED_DISCREPANCY`, and check `interleaved_rows.replayed(out)`. Compile `OriginalClosure/InterleavedAudit.lean` against the freshly replayed originals and pass its output to `OriginalClosure.InterleavedAudit.log`. The normalized native transcript retains all 48 original propositions. Four LD2/ST2 selectors and one LD3/ST3 selector cover 557,056 raw words, including 69,632 reserved doubleword arrangements. The native checker also rejects moving the first interleaved byte into its neighboring lane.

### Both AdvSIMD structure outer masks

Import `structure_partition_rows` after the four structure subfamilies and wire its two keys to `PROVED_DISCREPANCY`. Rerun `OriginalClosure/StructurePartitionAudit.lean` on the original-kernel output, save the normalized checker output as `OriginalClosure.StructurePartitionAudit.log`, and run `structure_partition_rows.replayed(out)`. Its evidence includes all 88 native propositions and the frozen first-match counts for each raw mask.
