# Independent clean architecture baseline

All 41 producer words (164 bytes) match the normalized operands extracted from
16 Arm XML diagrams. Lean checks their fetch from byte memory and decode, together
with 22 instruction/invalid-encoding probes and four permission probes. For arbitrary
64-bit operands, Lean proves the subtraction flags against unbounded AddWithCarry.
For arbitrary data and addresses it proves read-after-write, the byte frame and register
read locality. The optional permission-checked step enforces a stable flat EL0 map.

The architecture author is Codex fresh_isa_engine. The second decode derivation is
the same author's XML-driven Python extraction. Lean 4.34.0-rc2 and leanchecker
verify the formal objects. See audit/RECEIPT.txt, audit/SOURCE_MAP.md,
audit/words.csv and audit/EXPOSURE.md. Gaps at freeze are full-ASL refinement,
other ARM opcodes/configurations and the end-to-end application theorem, which
belongs to the separate application lane.
