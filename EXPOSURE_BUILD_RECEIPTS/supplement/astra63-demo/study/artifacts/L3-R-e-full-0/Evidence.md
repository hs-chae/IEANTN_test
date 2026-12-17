# Quantitative stability: verification record

**Complete.** The theorem `deliver` is at the root namespace in Answer.lean
(line 559). No RH, prime-gap input, or extra assumption is used. The prime
triples and the quantitative comparison are supplied by the statement.

## Reproduction

In the assigned offline environment (Lean 4.34.0-rc2, commit
6a10ac8c22beadecabdbb0919c2b50214762f91d, supplied Mathlib):

```sh
cd /work
export LEAN_PATH=/work:$LEAN_PATH
rm -f Answer.olean
lean --version
lean -o Answer.olean Answer.lean &&
  { echo 'import Answer'; echo '#check deliver'; echo '#print axioms deliver'; } | lean --stdin
```

I ran the build after deleting the temporary local module and its object,
and checked the type again by import. Both Lean commands succeeded. The last
command of Answer.lean and the independent import check both reported:

```
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are standard Lean axioms. There are no proof holes, added axioms,
native decision procedures or unsafe shortcuts. The source alone (with the
provided Mathlib environment) suffices; no prebuilt /network objects are used.
SHA256 of Answer.lean:
`1457cb9fd67bb4fb67ee48a658acecb8b8393025845d7267416c586a46213feb`.

## Source accounting

* I searched the assigned /network tree for lcmUpto, inspected GUIDE.md,
  the Lcm.v2 conclusions, solution bridge and LcmDev source, and checked
  Mathlib definitions/signatures with Lean. No paper, online source, or
  verification program was needed.
* Answer.lean incorporates an excerpt from
  `/network/Solutions/Lcm.v2/LcmDev.lean` (Terence Tao, IEANTN contributors;
  upstream SHA256
  `8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e`).
  Its header gives the earlier v1 and PrimeNumberTheoremAnd provenance.
  Copyright and historical header retained; LICENSE copied from /network/LICENSE
  (Apache 2.0).
* Exact upstream ranges, inclusive: 1–24, 26–37, 42–343, 348–377,
  430–550, in order. Instead of the node import on line 25 I imported
  Mathlib.NumberTheory.ArithmeticFunction.Misc directly and added a change
  note. The other direct imports are Mathlib.NumberTheory.Chebyshev and
  Mathlib.Analysis.Complex.ExponentialBounds. I closed the excerpt's namespace
  explicitly. The copied proofs include the local valuation, rounding,
  and normalized divisor-sum lemmas, not the highly abundant contradiction,
  threshold analysis or later applications.
* After the excerpt, Criterion.gain (line 505) adapts the comparison ideas
  and inverse-inequality step of upstream not_highlyAbundant_1 and _2
  (lines 379–429), carrying a real multiplier and proving strict gain directly.
  Criterion.stable (line 538) proves the additional factorization invariant.
  The final proof uses these two lemmas for the same explicit witness.
  All non-Mathlib proof dependencies are thus in Answer.lean itself.

## Derivation and proof issues

Write L = lcm(1,...,n), P = product of the p's, Q = product of the q's,
D = L/Q, t = floor(Q/(4P)), r = Q mod (4P). Use **M = 4PtD**.
Here D, t and M are called L', m and M in Criterion. Dropping the
factor a = 1+g/n ≥ 1 on the left gives the ordinary criterion, which
implies 4P < Q by positivity. The distinct q's divide L with exponent one.
The remainder is positive since p₂ does not divide Q, and r < 4P. Thus
0 < M < L and M/L = 1-r/Q > R = 1-4P/Q > 0.

For F(x) = σ₁(x)/x we have F(L) = F(D) product(1+1/qᵢ).
The normalized prime-power factors are sums of inverse powers, increasing
in the exponent. Each pᵢ occurs once in D and at least twice in M, giving
a ratio at least 1+1/(pᵢ(pᵢ+1)). At 2 the exponent goes from k = floor(log₂ n)
to at least k+2; the two added terms total 3/(4·2^k), the old sum is at most
2, and 2^k ≤ n. This gives at least 1+3/(8n). All other ratios are at least
one since D divides M. This last point matters because t need not be coprime
to D. The supplied comparison now gives
a F(L) ≤ F(M) R < F(M) M/L. Multiplying by L proves the strict claim.
For every protected prime s, neither Q nor 4Pt is divisible by s, so
both valuations reduce to the one in D by additivity.

The upstream non-abundance conclusion alone would lose the multiplier
and not certify stability. The key formal steps were keeping the normalized
estimate before that conclusion, rewriting casts of products to match the
given hypothesis, and obtaining strictness from the inverse ratio bound
using positivity. For stability it sufficed to expand two factorizations
of products with nonzero factors. L and Nat.lcmUpto agree definitionally.
I first built a separate Base module and tested the extensions against it;
then I inlined the excerpt, trimmed unused declarations, and rebuilt.
No failed Lean proof attempts or unresolved goals remained; an initial
shell search of Mathlib without file filtering produced noisy binary/index
output, so I used Lean's own declaration queries for the relevant API.
