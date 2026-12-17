# Quantitative stability: build and evidence

Complete: `/work/Answer.lean` states and proves `deliver` with the given binders
and conclusion. There are no outstanding proof obligations. No RH, prime gap
hypothesis, or existence theorem for the triples is used.

## Reproduce

Run in the assigned environment with its offline Mathlib and Lean
4.34.0-rc2 (6a10ac8c22beadecabdbb0919c2b50214762f91d). The only local
dependency of Answer is Criterion; no network library on the import path is
needed.

```sh
set -e
cd /work
export LEAN_PATH=/work:$LEAN_PATH
rm -f Criterion.olean Answer.olean
lean --version
lean -o Criterion.olean Criterion.lean
lean -o Answer.olean Answer.lean
printf 'import Answer\n#check deliver\n#print axioms deliver\n' | lean --stdin
```

Clean rebuild and reimport succeeded. The print command at end of Answer
and the separate reimport both reported:

```
'deliver' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are standard Lean axioms. No added axioms, sorry, unsafe or
native_decide. Also checked that Mathlib's Nat.lcmUpto unfolds to
`fun n => (Finset.Icc 1 n).lcm id`, definitionally the same as LcmDev.L.

## Sources and changes

* Used the supplied /network library. Inspected GUIDE.md, the Lcm.v2
  Solution bridge and node Conclusions for context. The proof dependency
  comes from **/network/Solutions/Lcm.v2/LcmDev.lean**, Terence Tao,
  copyright 2026 IEANTN contributors (Apache 2.0, /network/LICENSE
  copied to /work/LICENSE); its header describes earlier sources.
  Original SHA256:
  `8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e`.
* Criterion.lean retains lines 1–24, replaces line 25's node import by
  Mathlib.NumberTheory.ArithmeticFunction.Misc and a modification comment,
  retains lines 26–378 and 430–552 unchanged, and closes the namespace.
  This keeps the local construction and estimates, not the contradiction
  proofs, prime selection or asymptotic application. Exact regeneration:

```sh
cd /work
sed -n '1,24p;25c\import Mathlib.NumberTheory.ArithmeticFunction.Misc\n-- Modified for stability: only the local criterion estimates retained.
26,378p;430,552p' /network/Solutions/Lcm.v2/LcmDev.lean > Criterion.lean
echo 'end LcmDev' >> Criterion.lean
```

* Answer.lean adapts the comparison in lines 379–429 of that source
  (not_highlyAbundant_1 and _2) into Criterion.gain, retaining an arbitrary
  real multiplier and proving a strict inequality directly. Criterion.keep
  proves the valuation assertion pointwise. The final proof constructs
  the criterion from a weakening of h and applies gain to **h itself**.
  No other proof source or literature used.

SHA256 of local sources:

```
c40308341dd7260eed253f065fd9ab04e346ef190e221ac5cee0e99397a4a6a7  Criterion.lean
33e3251ac59f0da60ecee687108d7185c5e94bc872e577adba7008331c797add  Answer.lean
```

## Derivation and difficult steps

Write L = lcm(1,...,n), P and Q for the products of the p and q triples,
B = L/Q, t = floor(Q/(4P)), and r = Q mod (4P). Use M = 4PtB.
Since a = 1 + g/n ≥ 1, the input implies the old criterion; positivity
forces 4P < Q. Each q divides L, and their distinctness gives Q | L.
Also 0 < r < 4P since otherwise a p would divide Q. Hence M is positive
and R = 1 − 4P/Q < M/L = 1 − r/Q < 1. At every fixed s, the factors
Q and 4Pt both have valuation zero (including the check s does not
divide 4), so both L and M have the valuation of B.

For F(x) = σ(x)/x let D be the product of (1+1/q) and E the product of
(1+1/(p(p+1))) times (1+3/(8n)). The difficult local estimates in Criterion
are F(L) = F(B)D and F(M) ≥ F(B)E. The primes in both triples occur
exactly once in L by the square-root condition. For M versus B, each p
goes from exponent 1 to at least 2; at 2 the exponent k = floor(log₂ n)
increases by at least two. The added terms in its reciprocal geometric
sum total at least 3/(4·2^k); dividing by the old sum (≤ 2) gives a
relative increment ≥ 3/(8n). All other factors are nondecreasing.

The qualitative non-abundance conclusion alone would lose both the
multiplier and control of the witness. Instead use aD ≤ ER to obtain
aF(L) ≤ F(M)R < F(M)M/L, strict by F(M)>0. The proof converts the
library's inverse ratio estimate using positivity and aligns casts of
products, then cancels the positive denominators. This yields precisely
aσ(L) < σ(M) even in the equality case of h.

No failed Lean proof builds: the extracted dependency and comparison
compiled on the first run.
