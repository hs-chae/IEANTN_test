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

## Fresh application proof

Codex fresh_isa_app proved machine_returns for every caller satisfying the specified entry registers and ELF memory image. The first return occurs at 0x410020 under raw execution and every mapping satisfying the specified executable and read/write spans. X0 is 454. Reading the returned slots gives exactly the 454 independently computed candidates, from 3299 to 90281. The theorem preserves all memory outside those 3,632 written bytes, every SIMD register, SP, and each GPR outside X0 and X8–X13. Each returned slot also has a checked read through the mapping. The fixed input and concrete least-privilege mapping have checked realizations. The endpoint is kernel checked on the fresh reduced A64 semantics. The application lane supplies the finite buffer to the coordinator's separate prime and real-interval coverage proof. See audit/APPLICATION_EXPOSURE.md and audit/APPLICATION_RECEIPT.md.

The post-freeze supplement constructs the canonical image-bearing entry. It establishes uniqueness for every fuel returning a result, and checked, aligned readback of each of the 454 slots. The 82 original-state single-step diagnostic records are in diagnostic/steps.tsv. Code and evidence remain in their separate tiers as described in diagnostic/README.md.
