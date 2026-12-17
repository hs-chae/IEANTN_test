# Quantitative stability: completed

`Answer.lean` proves the given global theorem `deliver` with the statement as supplied.
The dependency `CoreLcm.lean` is next to it. No RH, prime-gap input, threshold,
or additional assumption is used. In particular, this proof does not need to
establish the existence of the two prime triples.

## Rebuild and check

Ran in the assigned offline environment, Lean 4.34.0-rc2 (commit
6a10ac8c22beadecabdbb0919c2b50214762f91d), using the preinstalled Mathlib
and dependencies on the original LEAN_PATH:

```bash
cd /work
set -e
export LEAN_PATH=/work:$LEAN_PATH
rm -f CoreLcm.olean Answer.olean
lean --version
lean -o CoreLcm.olean CoreLcm.lean
lean -o Answer.olean Answer.lean
printf 'import Answer\n#check deliver\n#print axioms deliver\n' | lean --stdin
```

Both source builds succeeded. The print in Answer.lean and the check after
import agreed:

```
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are standard Lean axioms. No placeholders, native decision proofs or
other trust extensions are needed. Ordinary `decide` is used for small
decidable facts. The import check also printed the full type with the
given hypotheses, the factorization equality and the strict weighted inequality.

## Source use

* The non-Mathlib proof source is the supplied
  `/network/Solutions/Lcm.v2/LcmDev.lean`, credited to Terence Tao, IEANTN
  contributors, Apache 2.0 (original header retained, including its earlier
  provenance; `LICENSE` copied from `/network/LICENSE`). SHA-256 of that input:
  `8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e`.
  Located via the library guide and search for lcmUpto. Consulted the v2
  Solution bridge for definitional equality, and the v2 Conclusions and
  PrimeGaps imports for dependency selection. None of those modules is imported.
  No external papers used.
* CoreLcm.lean retains lines 1–378 and 430–553 inclusive. Replaced
  the Conclusions import by its arithmetic-function Mathlib import, marked
  the adaptation and closed the namespace. The other two Mathlib imports
  remain. All retained proof bodies are unchanged. Omitted the final
  non-abundance arguments and the downstream threshold material. Exact
  extraction (not required to build):
  
  ```bash
  sed -n '1,378p;430,553p' /network/Solutions/Lcm.v2/LcmDev.lean |
    sed 's/^import IEANTN.*/import Mathlib.NumberTheory.ArithmeticFunction.Misc\n-- Adaptation: just criterion lemmas, with Mathlib imports only./' > CoreLcm.lean
  echo 'end LcmDev' >> CoreLcm.lean
  ```
* Answer.lean adds `Criterion.unchanged`, `Criterion.weighted`, and the
  requested theorem. The weighted comparison adapts the reciprocal step
  of the source's `not_highlyAbundant_1` and the normalized-product
  comparison of `not_highlyAbundant_2`, but proves a direct strict
  inequality for the explicit witness. The valuation argument is new here.
  Output source SHA-256:
  - CoreLcm.lean: `b35b3734d4e737d56b5437a3f0bcb1a66cc1a944494f6218bd260740132fb147`
  - Answer.lean: `f93b3b3d1ab7f666c1b1be5167b61ce406794a904cef180cd52fd11a9bed1b9d`

## Derivation and difficult steps

Write L = lcm(1,…,n), P = ∏ pᵢ, Q = ∏ qᵢ, A = 1+g/n, R = 1−4P/Q,
D = ∏(1+1/qᵢ), B = ∏(1+1/(pᵢ(pᵢ+1))) · (1+3/(8n)).
Since A ≥ 1 and D ≥ 0, the input AD ≤ BR implies D ≤ BR. This
instantiates the library Criterion; in particular R > 0. Retain the
stronger input separately.

The construction uses T = L/Q (exact), t = floor(Q/(4P)), and
**M = 4PtT** (the library's lowercase m is t, not the final witness).
The remainder r = Q−4Pt is strictly between 0 and 4P: divisibility by
4P would force p₂ to divide some qᵢ. Thus t ≥ 1, M > 0 and
R < M/L = 1−r/Q < 1. For every specified s, primality and s ≠ 2
exclude s from 4, and the other exclusions give s ∤ 4Pt and s ∤ Q.
Factorization of the two nonzero products M and L = QT at s therefore
gives the same exponent, that of T. No coprimality with T is required.

For F(x) = σ(x)/x, the difficult multiplicative estimates in CoreLcm are
`σnorm_ln_eq` and `σnorm_M_ge_σnorm_L'_mul`: F(L) = F(T)D and
F(M) ≥ F(T)B. The large primes occur to exponent one in L; removing the qᵢ
removes their entire factors. Increasing each pᵢ exponent from one to at
least two gives the displayed pᵢ gain by taking ratios of reciprocal
geometric sums. At 2, the exponent k in T satisfies 2^k ≤ n; two more
terms add 3/2^(k+2) to a sum at most 2, giving relative gain at least
3/(8n). Other prime factors can only help.

In Lean, cast the natural products in `Ln_div_M_lt` to real products
and use positivity to turn the reciprocal bound into R < M/L.
Then
```
Aσ(L)/L = F(T) AD ≤ F(T) BR ≤ F(M) R < F(M) M/L = σ(M)/L.
```
Strictness comes from F(M) > 0 and the strict size estimate even when
the numerical hypothesis holds with equality. Cancel the common positive
denominator. LcmDev.L and Nat.lcmUpto are definitionally the same.

## Attempts and gaps

The existing terminal non-abundance result alone is insufficient: it
does not certify a positive relative gain or control the valuations.
Used the intermediate witness estimates instead. A source-only Mathlib
search did not locate lcmUpto in the installed compiled library; Lean's
`#print Nat.lcmUpto` confirmed the definition. No failed proof obligations
remained: the extracted module and the extension both compiled on their
first Lean runs and again in the clean build. No open gaps.
