# Exact tiny sums and the complete normal-input FADD domain

Independent review of published `320a40b4291a4aacc1c71224eb4ed37edb3464d5` by OpenAI Codex `/root/trace_review`. The review uses the archived AArch64 source specialization at FPCR zero, exact rational arithmetic and a standalone Lean kernel. The source-lane theorem is in `521d92e76fe83bf9df916328aa0bf887e0abba84`. Eleven of eleven review objects passed standalone kernel replay. The first positive-repair commit was produced at 18:48:15 PST and the last two-object replay finished at 19:05:51 PST on December 13, 2026. The source identities, checked object hashes, value-dependency paths and axiom receipts are in [kernel.txt](kernel.txt).

## Manuscript result

For two finite **normal** binary64 operands at FPCR zero, the repaired FADD lane returns exactly when
$$
  |x+y| < (2^{53}-\tfrac12)2^{971}.
$$
For every opposite-sign normal pair it returns unconditionally. The returned word decodes to a finite value attaining minimum absolute error among all finite binary64 words. These quantifiers cover arbitrary exponent gaps, either sign and any entering FPSR. A same-sign counterexample at the exact upper threshold uses raw words `7fefffffffffffff` and `7c90000000000000`. The aligned scalar-word and two-lane-word theorems lift the iff to typed transitions. The vector condition is the conjunction of the two lane bounds, with the actual intermediate FPSR passed from the lower lane to the upper. See [TinyTotal.lean](TinyTotal.lean) and [TinyBoundary.lean](TinyBoundary.lean).

The novel lower-end result explains why one repair suffices. Every finite normal input lies on the integer lattice of quantum `2^-1074`. Every nonzero tiny sum of two normals is therefore exact and has opposite-signed inputs. For every representable subnormal fraction from 1 through `2^52−1` and both signs, two finite normal operands produce that exact signed word and preserve every bit of the starting FPSR. This covers exactly **9,007,199,254,740,990** distinct outputs. Exact cancellation to zero continues through the old path as positive zero. The repaired path preserves every previously returned scalar or vector step. See [Lattice.lean](Lattice.lean), [TinyWords.lean](TinyWords.lean) and [TinyStep.lean](TinyStep.lean).

## How the proof reaches the source

[The addition](TinyAdd.lean) consumes both unpack-status operations, the source NaN decision, the FADD finite action and its ordinary arithmetic assignment. [The rounder](TinyRound.lean) consumes operational normalization, the zero biased-exponent rescaling, the integer mantissa and exact error, the source underflow and inexact guards, the ties-even clause, and signed exponent-zero packing. The returned word is unpacked by the source again. The normal-input completeness proof uses the prior rounding-domain characterization at the upper midpoint, source-word accuracy on its old route, and the exact-tiny readback on the new route.

[The flag projection](TinyFlags.lean) checks a distinction outside the repaired caller: the parsed FPRoundBase suffix tests underflow when the biased exponent is zero and either the error is nonzero or the underflow-enable bit is set. At zero error, UFE alone reaches the source's implementation-defined trap outcome. IXE alone preserves the starting FPSR. At nonzero error and FPCR zero, the successive exception calls set UFC then IXC. This projection assumes the non-flushing zero-exponent path and takes the computed rounding error as input. The transition extension itself accepts FPCR zero.

## Executed instruction evidence

At the physical strict ν scalar FADD `0x1e602840`, [the repaired typed state](TinyExamples.lean) advances to PC `0x400028` with D0 equal to raw word 1. At the strict FFT two-lane FADD `0x4e62d480`, the repaired state advances to `0x210b38` and returns raw 1 below 2.0. Both theorems quantify the input FPSR. [The mixed-lane theorems](TinyMixed.lean) cover exact tiny in either lane paired with an existing exact or inexact old operation, as well as two exact tiny lanes.

A separate QEMU 6.2 run extracted both raw words from the hosted source ELFs. Across 24 scalar and 24 vector cases, signed least/greatest subnormals retained entering status `0`, `0x89` or `0x9f`, while the accompanying vector operation `1+2^-53` set IXC in either lane order. The 960 returned bytes have SHA-256 `c0461b88c2dd64cc550852acc7cd0f41129341ebdb704b3e74e8de639a38ea43`. Three additional scalar controls put the result below, at and at the negative of the overflow midpoint. QEMU returned the greatest positive finite word with IXC below the midpoint, and the corresponding signed infinity with OFC and IXC at either signed tie. The executable tests and Lean proofs were authored by the same reviewer. The former check an independently implemented emulator for these fixtures. See [status_probe.py](status_probe.py) and [status_probe.json](status_probe.json).

## IEANTN scope and remaining gap

The strict ν return and the 17 FFT coefficient enclosures can reuse all previously admitted instructions. A future certificate involving cancellation between arbitrary opposite-sign normals can now discharge FADD existence and nearest-word accuracy from its operand classes alone. Both source-word dispatches expose the exact scalar or vector domain for other normal-input additions. The work supplies an instruction guarantee and preserves successful paths. Identifying which existing binary run actually needs a newly admitted case requires its own trace.

Subnormal inputs, arbitrary FPCR modes, same-sign overflow results and their full exception/trap transitions, other arithmetic operators, and target-hardware conformance remain open. The source explicitly leaves the enabled trap handler implementation-defined. A fixed 17-output computation and a single DUP ELF amendment were checked in [round 15](../round15/RESULT.md).
