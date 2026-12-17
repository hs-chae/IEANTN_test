# Quantitative divisor sum and fixed valuations

**Complete.** The root-level theorem `deliver` is in `/work/Answer.lean` at line 553 with the requested statement. No additional hypothesis, no RH (nor prime-gap input), no remaining mathematical or Lean obligations.

## Build and check

I ran Lean in the assigned offline environment: Lean 4.34.0-rc2, x86_64-unknown-linux-gnu, commit 6a10ac8c22beadecabdbb0919c2b50214762f91d. From scratch for this proof, using the supplied Lean and prebuilt Mathlib installation:

```sh
cd /work
export LEAN_PATH=/work:/generic/batteries:/generic/Qq:/generic/aesop:/generic/proofwidgets:/generic/LeanSearchClient:/generic/plausible:/generic/mathlib
rm -f Answer.olean
lean -o Answer.olean Answer.lean > build.log 2>&1 && cat build.log
printf 'import Answer\n#check deliver\n#print axioms deliver\n' | lean --stdin
```

The clean compilation exited 0. Its entire output (also in `build.log`) was:

```text
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The import check also displayed the theorem type and the same axiom list. There are no project axioms, placeholders, native decision procedures or unsafe proof shortcuts. All project-specific proof source is inline; the only imports are Mathlib.NumberTheory.Chebyshev, Mathlib.Analysis.Complex.ExponentialBounds and Mathlib.NumberTheory.ArithmeticFunction.Misc. No need to compile any network module.

## Sources and edits

- The task supplied the statement. I consulted /network/GUIDE.md and searched the offline library for lcmUpto. The proof uses substantial code from **Terence Tao, /network/Solutions/Lcm.v2/LcmDev.lean**, copyright 2026 IEANTN contributors, Apache 2.0. Exact source saved unchanged as `LcmDev.lean.txt` (reference only), with /network/LICENSE copied to `LICENSE`. The historical attribution in the original header is retained. I inspected the start of /network/IEANTN/Nodes/Lcm/v2/Conclusions.lean for context and imports; no code or results of that node are required. No paper or external service was used.
- After a six-line change notice, Answer.lean contains original lines 1–24, a direct ArithmeticFunction.Misc import instead of line 25, then original lines 26–31, 34–37, 42–43, 48–343, 348–377 and 430–551, in order, then a namespace close. Thus the local arithmetic construction and normalized sigma estimates are reused as proved, not assumed. The old HighlyAbundant definition, an unused ratio lemma, the non-abundance finish, prime selection, threshold and later results are omitted.
- The new endgame (line 494 onward) adds Criterion.stable, Criterion.gain and deliver. The comparison uses the normalized multiplication and inverse-ratio ideas of the original lines 379–429, but retains the gain, proves strict improvement directly, and returns the explicit witness with its valuation certificate.
- SHA-256: `LcmDev.lean.txt` = `8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e`; `Answer.lean` = `701c9cfcb847692a07fa773e031d45165cdbd4fc39cfbca7d4daa71a7101b937`.

## Derivation and proof engineering

Write L = lcm(1,…,n), P = ∏pᵢ, Q = ∏qᵢ, B = L/Q, t = ⌊Q/(4P)⌋, a = 1+g/n. Use **M = 4PtB** (the source calls t `c.m` and the actual witness `c.M`). Since a ≥ 1, dropping it gives the original Criterion inequality, which forces R = 1−4P/Q > 0. Thus t ≥ 1. The remainder Q−4Pt is positive since no pᵢ divides Q, and less than 4P, so R < M/L < 1. For each fixed s, primality and the exclusions imply s divides neither 4Pt nor Q. Additivity of factorization on nonzero products reduces both valuations to that of B.

For F(x) = σ₁(x)/x, the prime factors contribute sums of reciprocal powers through their exponents. Each listed prime occurs just once in L since it exceeds √n and is below n. Thus F(L) = F(B)∏(1+1/qᵢ). Passing from B to M raises each pᵢ exponent from one to at least two, yielding factors ≥ 1+1/(pᵢ(pᵢ+1)). At 2 the exponent k = ⌊log₂ n⌋ rises by at least two: the added terms sum to 3/(4·2ᵏ), the old sum is ≤ 2, and 2ᵏ ≤ n. This gives a factor ≥ 1+3/(8n). Other factors cannot decrease. These product estimates are the main technical work in the reused lemmas.

The difficult interface is strictness with a non-strict hypothesis. The old negation of high abundance alone would lose both the gain and control of the witness. Instead, apply the **original strengthened hypothesis** after forming the weaker Criterion record. Multiplying by F(B) and using the lower bound for F(M) gives aF(L) ≤ F(M)R < F(M)M/L, as F(M) > 0. In Lean, prod_natCast aligns real products with casts of natural products, lt_inv_comm₀ turns the source's reciprocal bound into the strict rounding bound, and field_simp clears positive denominators. L and σ in the source are definitionally Nat.lcmUpto and sigma 1.

**Attempts and gaps:** I first compiled the extracted arithmetic part separately and checked definitions and supporting lemma signatures. The new endgame compiled against it, then I combined the files, trimmed unused declarations and rechecked without any local dependency. No failed Lean proof runs or unresolved steps. The original non-abundance result was insufficient as an endpoint, not a failed Lean check.
