# Quantitative stability: verification record

**Complete.** The public theorem `deliver` in `/work/Answer.lean` has the supplied statement. All non-Mathlib proof dependencies are included as source in the same file. No conjecture, prime-gap input, additional axiom, proof placeholder, native decision procedure or unsafe shortcut is needed.

## Build and checks

Use the assigned offline environment with its preinstalled Mathlib on LEAN_PATH. From scratch for this submission:

```sh
set -e
cd /work
export LEAN_PATH=/work:$LEAN_PATH
rm -f Answer.olean
lean --version
lean -o Answer.olean Answer.lean
lean --stdin <<'LEAN'
import Answer
#check deliver
#print axioms deliver
LEAN
```

I ran the clean build and reimport check (both exit 0). Lean was 4.34.0-rc2, x86_64-unknown-linux-gnu, commit 6a10ac8c22beadecabdbb0919c2b50214762f91d, Release. The source itself ends with the axiom check. Both checks reported:

```text
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are standard Lean foundations. The reimported type includes both the valuation equalities for the same witness and the strict real inequality with multiplier 1 + g/n.

## Source use

* Answer.lean SHA-256: `3c66d431760e9f1da4752bfdfe610e5343c78766cb2abdfc43c38fdd03af17c7`.
* I searched the assigned /network library for lcmUpto, inspected GUIDE.md and the Lcm.v2 conclusions/imports, and used Terence Tao's Criterion development in `/network/Solutions/Lcm.v2/LcmDev.lean` (SHA-256 `8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e`). The upstream notice and history are retained. The accompanying LICENSE is copied from /network/LICENSE (Apache 2.0). No paper or external repository was needed.
* Exact extraction: keep original lines 1–24, replace line 25 (IEANTN conclusions import) by `import Mathlib.NumberTheory.ArithmeticFunction.Misc` and a modification comment, keep lines 26–378 and 430–554, then close namespace LcmDev. In particular the definitions, witness construction and estimates through `Criterion.σnorm_M_ge_σnorm_L'_mul` used here are upstream proofs, not new results claimed here. The qualitative conclusion steps and threshold development are omitted. The other direct imports are Mathlib.NumberTheory.Chebyshev and Mathlib.Analysis.Complex.ExponentialBounds. No IEANTN module or supplied binary is imported.
* I first built that extraction as Estimates.lean and checked the new proofs against it, then inlined it and removed the temporary module and its object before the clean build. The new section after the first `end LcmDev` proves `Criterion.stable`, `Criterion.size_bound`, `compare_gain`, `Criterion.gain`, and `deliver`. The size bound uses the reciprocal comparison from upstream, as in the size step of the omitted qualitative argument. The quantitative comparison and valuation statement are proved directly.

## Derivation and difficult steps

Write L = lcm(1,…,n), P = ∏ pᵢ, Q = ∏ qᵢ, U = L/Q, k = ⌊Q/(4P)⌋, M = 4PkU. Here LcmDev.L is definitionally Nat.lcmUpto; k is Criterion.m and the output witness is Criterion.M. Let A and B denote respectively the q and p products of real factors in h, D = 1 + 3/(8n), R = 1 − 4P/Q, t = 1 + g/n.

Since t ≥ 1, the hypothesis tA ≤ BDR implies the upstream criterion A ≤ BDR. Positivity gives Q > 4P. The distinct qᵢ divide L and Q = 4Pk + r with 0 < r < 4P (if r = 0 then p₂ divides Q, impossible). Hence 0 < M < L and 0 < R < M/L. For any s in S, primality and the exclusions give s ∤ 4Pk and s ∤ Q. Additivity of factorization on nonzero products reduces the valuations of M and L at s to that of U; no restriction on s dividing U is needed.

Put F(x) = σ₁(x)/x. The substantial local estimates are the upstream equalities/bounds F(L) = F(U)A and F(M) ≥ F(U)BD. Indeed each qᵢ occurs just once in L, and each pᵢ goes from exponent one in U to at least two in M, giving the corresponding factor of B. At 2 the exponent increases by at least two from e = floor(log₂ n). The extra geometric terms sum to 3/(4·2^e), the old sum is at most 2, and 2^e ≤ n, giving the factor D. All other local factors are nondecreasing from U to M.

The qualitative non-abundance conclusion alone would lose the multiplier and the specific witness. Instead the new proof keeps tA ≤ BDR and uses

    t σ₁(L)/L = F(U)tA ≤ F(U)BDR ≤ F(M)R < F(M)M/L = σ₁(M)/L.

The strict step uses F(M) > 0 and the strict remainder bound, so h need not itself be strict. The separate real lemma avoids expanding number-theoretic products while cancelling denominators. Converting the reciprocal bound requires matching casts of natural products with products of casts via Nat.cast_prod.

## Failed attempts and remaining work

A scratch API probe for Nat.Prime.dvd_prime returned “Unknown constant”; the proof uses Nat.Prime.dvd_iff_eq and Nat.Prime.dvd_of_dvd_pow instead. No proof obligations remain.
