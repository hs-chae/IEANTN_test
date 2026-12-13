# Original s2n-bignum results

Original HOL Light proves that PrimeCover, on its historical numerical inputs and arbitrary scratch state, must reach its first UDIV after 15 native steps and has no successor there. It proves no decode for both complete 65,536-encoding UDIV and SDIV cubes. The 41-site study has 38 supported sites and three UDIV sites; the 82 isolated seed cases give 76 singleton outcomes and six empty outcome sets.

The pinned native decoder produced 1,368 accepts and 6,324 rejections on the independent common 7,692-word set. Supplemental native decoding gave an accepted witness in every one of the 207 source patterns, covering 341 branch/action alternatives and all 187 directly selected actions. The 229 indexed definitions include aliases and helper actions. All 16 add/sub-immediate control combinations have universal raw-to-action theorems, including both widths, shifted immediates and the flag-setting register-31 rule.

The original HOL model equates the rotated and canonical logical immediates 0x1202f000 and 0x1200f000. The concrete result is AND W0,W0,#0x55555555. The same equality is proved for all four W-form logical-immediate opcodes and every register pair. The general native bitmask decoder respects congruence modulo the selected element width.

The original-model author and replay operator is Codex's HOL lane. The coordinator independently adjudicates the comparison to original DeepMind. The evidence here uses the original HOL kernel; CSV generation, presentation, state projection and the inter-prover bridge are separate trust boundaries. An exhaustive comparison of allowed outcomes between the two original transition systems remains open.
