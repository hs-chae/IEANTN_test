# Original PrimeCover division trace and the returned prime cover

Every admitted first return of the original DeepMind machine executes **179,993 unsigned divisions**. Its complete ordered sequence of instruction sites, numerators and denominators can be recovered from **92,340 records**. The shorter sequence preserves every remainder test. Its 454 surviving guard numerators, in order, are exactly the 454 prime words in the original returned buffer.

| Original PC | Role | Executions |
| --- | --- | ---: |
| 0x40003c | Compute the next candidate bound | 454 |
| 0x400054 | Test a candidate and divisor | 91,432 |
| 0x400064 | Compare the next divisor with its quotient | 88,107 |

The 3,779 divisor-two tests begin 3,779 candidate trials. Of all remainder tests, 64,190 use the word actually returned for that row and 27,242 test rejected candidates. Exactly 87,653 guards have both operands repeated in the immediately following trial test. To expand the short sequence, insert a guard with the same operands before each test whose divisor differs from two. The decoder only copies operands and compares the divisor with two. This gives an explicit encoding length. Minimal encoding length is open.

## Evidence

Independent Codex reviewer trace_review used the public source at 015d51aed98b85a212e6b50c81d6c702df903c82 and the pinned PrimeCover ELF with SHA-256 00aa604ff00cb0f45ec7750281815900c9a4e76a9cbff04f5b35e93d402a1e1e. The earlier all-caller result gave an injective 64,190-state lower bound on returned candidates. Earlier finite arithmetic and one emulation gave the larger counts. RoundFourteen.first_schedule now obtains the full ordered operand stream from original stepEffects on every admitted first return. Its proof composes the 41-site instruction interface, a trial loop, rejected-candidate descent, stores and checked output rows. RoundFourteen.exact_return reads the output words when classifying tests. RoundFourteen.encoded_first proves the encoding and round trip, with no assumption about the caller's DIT bit.

A separate QEMU 6.2.0 Linux execution verified all 179,993 ordered triples against an independent arithmetic generator driven by its own returned buffer. The SHA-256 of the ordered triples is 6537e877879da11035d6dc266a17def69efe7d447971fc8425ae3ff9263ff7b0. The physical.py script also checks the expanded triples and the 454 recovered outputs. This executable cross-check was written by the same reviewer. physical.json records the ELF, returned bytes and both sequence digests.

Changing the first guard's divisor from 3 to 4 preserves every site label and every one of the 91,432 test operands. The count of adjacent equal guard/test pairs drops to 87,652. Mutation.lean formally rejects this edited claim on the authenticated trace. The sparse 15,244-pair primality verifier uses branch outcomes from the original effect trace. The lossless encoding theorem concerns its UDIV site/operand projection.

## IEANTN

RoundFourteen.guard_cover obtains a prime in the strict interval (x, x + x/125) from the retained guard numerators for every real 3273 ≤ x < 89693. Primality is supplied by the checked returned cover. RoundFourteen.historical consumes these operands to establish the existing divisor-sum surplus endpoint at n ≥ 10,712,529, under Dusart 2018 Proposition 5.4. The proof-value audit reaches the guard readback, the original machine walk, original effect classification and the finite-cover quantitative argument. It excludes the earlier RoundSeven.historical endpoint.

## Published floating-point checkpoint

At 015d51ae the strict ν dispatcher tests the physical control masks directly. Its remaining instructions enter Scalar.nuStep. The two form rows record workload refinement. General source-language correctness remains open. PublicFPBoundary.lean checks the boundary on this exact raw dispatcher. At the actual FCMPE PC 0x400068, D20 = quiet NaN and D5 = +0 give no Strict.tick successor and violate Nu.nuValid. Both modeled raw choices advance to 0x40006c with NZCV 3 and FPSR 1. The published threshold theorem obtains D0, FPSR and its numerical bounds from the fixed first return.

## Replay

replay.sh rebuilds the 15 review modules and runs Lean's separate declaration checker. kernel.txt records the compiled-source hashes, object hashes, root axiom sets, required paths and checker exits. The earlier native HOL UDIV decoder gap, general physical-memory interpretation, changes to the admitted image and any hardware observation claim remain outside these checked results. All proof and review work is local on semantic-independent-review-14.
