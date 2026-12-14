# Revision-pinned proof ancestry

Independent reviewer Codex trace_review measured 15 proof values, including all five round-seven, five round-nine and five round-ten roots. All 15 positive-path and exclusion checks pass at each of three scoped source-interpreter revisions. All four round-ten modules were compiled afresh and replayed by leanchecker for each revision. counts.tsv gives every result. Each complete log includes the SHA-256 hashes of the four interpreter objects and the proof-value paths.

| Interpreter source | ASL Git tree | Source of the four audited interpreter objects |
| --- | --- | --- |
| c1d55375e60add6225b22d38d0251762c03fc5fb | 951221c996c75ebd99c0d5940a677c0ca47526fd | Pinned full verifier archive; same ASL tree at public 155fd620. |
| 827b2a03ab64c75d2477892e02214ffe10f12bc7 | ca44dd84f01643d4ac0ca7cb2f12e601bc915c4e | Same ASL tree as ad1921fa and public 7abb08b9. Rebuilt StagePort, Machine, StagePages and PageReturn from this tree, reusing identical upstream sources and objects from the full 1374b1f9 build. The two later-only modules were removed. |
| 1374b1f9e4ac83b2966838d1f7768a0afd4989a7 | 21dc147d8df54e6e2197bf7adb7e494160ddf37f | Pinned full verifier archive. |

The common original machine, arithmetic and predecessor proof objects were retained for this controlled comparison, including one frozen copy of each mutable review dependency directory. The new kernel replays cover the four round-ten objects per revision. Round seven and nine used the same existing proof objects and freshly elaborated their audit programs. This comparison isolates the interpreter; it is not a fresh rebuild of every external original or mathematical library.

Round seven and nine show zero changes in all ten counts. The five round-ten counts agree at c1d55375 and 827b2a03. At 1374b1f9 they increase by 166 for the historical inequality, 175 for the original buffer and its optimality comparison, 174 for the postcondition collision, and 176 each for full returned memory and page commutation. At 827b2a03 the application tick, historical inequality and whole-memory proof each exclude both the two-level walker and its actual table-word fetch even when both declarations are loaded. At 1374b1f9 all three reach both. The earlier 28,044-lineage provisional figure concerned a discarded draft theorem called all_final_bytes. There is no corresponding public declaration or pinned count in this table. Counts measure named constants in proof values and do not measure how many table reads an execution performs.
