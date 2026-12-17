# Quantitative stability: verification record

**Complete.** The requested statement is `deliver` at Answer.lean:522. All non-Mathlib proof source is included directly in that file. No remaining proof obligations. There is no prime-gap, RH, QRH, or other external mathematical assumption.

## Clean check

In the supplied offline environment (Lean 4.34.0-rc2, commit 6a10ac8c22beadecabdbb0919c2b50214762f91d, x86_64 Linux), with the supplied prebuilt Mathlib on the original search path:

```sh
set -e
cd /work
export LEAN_PATH=/work:$LEAN_PATH
lean --version
sha256sum Answer.lean
lean Answer.lean > build.log 2>&1
cat build.log
```

Ran after removing the scratch modules and local compiled objects. Exit 0. The entire log, from `#print axioms deliver`, was:

```text
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no added axioms, placeholders, unsafe proofs or native decision procedures. The finite checks in the extracted source use ordinary Lean proof tactics including `decide`. No custom options are required.

SHA-256 of the checked source and identification of the three direct imports (hashes of supplied public .olean files, not a rebuild of Mathlib):

```text
e9d797826019db5966ffec6b1b71c4018dfdb600cebc6c597d5951a59e9ea6f6  Answer.lean
825e6d16cb896df98070e805988a9fe9ccd18f092e9f58bf8122ebb84e56aac5  Mathlib/NumberTheory/Chebyshev.olean
db2b43ecb80a03bf34cf5bd7d47aa50c096e2a7dff03ddd9a29c9ff7fc83dced  Mathlib/Analysis/Complex/ExponentialBounds.olean
f03f83f97e863c419d5a6d6ceeaca06397b3ee36228bc275756803f6d9a653fe  Mathlib/NumberTheory/ArithmeticFunction/Misc.olean
```

## Source and modifications

The proof uses substantial existing Lean code. I searched the assigned /network solution sources for lcmUpto and used Terence Tao's criterion development in
`/network/Solutions/Lcm.v2/LcmDev.lean` (SHA-256
`8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e`).
Preserved the upstream provenance header and copied /network/LICENSE (Apache 2.0) to /work/LICENSE. The header's threshold discussion describes the original, not the retained excerpt.

Specifically, the verbatim source ranges (one-based, inclusive, in order) are
1–22, 23–24, 27–31, 34–37, 42–43, 48–343 and 430–551. I added the modification notice and replaced the Conclusions import with a direct Mathlib arithmetic-function import, identified by reading /network/IEANTN/Nodes/Lcm/v2/Conclusions.lean. Kept the unweighted Criterion structure, witness construction, factorization and normalized divisor-sum estimates. Omitted HighlyAbundant, reciprocal comparisons, qualitative conclusion, threshold argument and subsequent results. No /network module or paper is needed to build.

The section beginning at Answer.lean:461 is new for this task: `keep_exp`, `Criterion.stability`, `Criterion.weighted`, and the requested `deliver`. The weighted comparison uses the normalization strategy of the original lines 379–429 but proves the strict weighted inequality directly. The unweighted field of Criterion is derived, not postulated. The witness for the user is `c.M`, not the auxiliary quotient `c.m`. The excerpt's L and σ are definitionally Nat.lcmUpto and sigma 1.

## Derivation and difficult points

Write P and Q for the p and q products, L for the lcm, w = 1 + g/n and R = 1 − 4P/Q. Since w ≥ 1, h implies the old criterion. Its positive left side forces 4P < Q. Put Q = 4Pt + r by Euclidean division. Then t > 0 and 0 < r < 4P: r = 0 would force p(2) to divide one of the strictly larger primes q(i). Set B = L/Q and M = 4PtB. The distinct q(i) divide L, so L = QB. Consequently 0 < M < L and R < M/L. For each fixed s, primality and the exclusions give s ∤ 4Pt and s ∤ Q. Additivity of factorization therefore gives the same exponent in both numbers, namely the exponent in B, even if s divides B.

For F(x) = σ(x)/x the local factor at a prime u of exponent a is the sum of u^(-j) for 0 ≤ j ≤ a. The six primes lie above √n and below n, hence have exponent one in L. Removing Q gives F(L) = F(B) times the product of 1 + 1/q(i). From B to M the p exponents increase from one to at least two, giving local ratios at least 1 + 1/(p(i)(p(i)+1)). The exponent k of 2 increases by at least two, with 2^k ≤ n. The two extra terms total 3/(4·2^k), and the old geometric sum is at most 2, giving ratio at least 1 + 3/(8n). The primes p(i) are distinct from 2; other local factors cannot decrease. This last monotonicity matters because t need not be coprime to B or 4P.

Using h with its full weight now gives
w F(L) ≤ F(M) R < F(M) M/L.
The second inequality is strict even at equality in h, since F(M) > 0 and r < 4P. Cancelling denominators proves the claim.

## Development checks and failed attempts

I first compiled the criterion estimates separately. An exploratory name check for Nat.factorization_mul_apply_of_coprime_left failed; the final exponent proof uses Nat.factorization_mul and Nat.factorization_eq_zero_of_not_dvd instead. An initial reciprocal-bound rewrite also failed: the extracted bound cast a natural product, whereas R used a product of real casts. That failed elaboration reported sorryAx and was discarded. Normalizing with Nat.cast_prod fixed the split build. For the final single-file proof I instead cleared the positive denominators and reduced the strict size comparison directly to Q < 4Pt + 4P using prod_q_eq and r_le. The final clean check above is for this version only.
