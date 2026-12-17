# Evidence and scope

* External premise: the task's unconditional real-y occupancy statement,
  R=101/100, T=11562, K=9, open left and closed right, including y=T.
  Accepted directly, not reconstructed from the quoted sieve and Dusart.
  No other external theorem beyond elementary arithmetic is required.
* Consulted /papers/catalogue.json (listing), /network/GUIDE.md,
  Lcm navigation listing and /network/Solutions/Lcm.v1/LcmDev.lean
  (header), /network/Solutions/Lcm.v2/LcmDev.lean (declaration listing,
  lines 1–75 and 430–467). The latter, credited to Terence Tao,
  supplied the model of exchanging triples, boosting two and rounding,
  and comparing normalized sigma, in particular Criterion and
  Criterion.σnorm_M_ge_σnorm_L'_mul. No imported result or proof code
  from those files; no reliance on conditional nodes.
* New work here: adjustable equal-size exchanges with multiple bands,
  protected interval counting, pool-based decoding and a parameter
  criterion for arbitrary base integers, plus both quantitative instances.
  A single floor filler can introduce protected factors. Merely deleting
  protected pool primes does not fix that; the longer exchange permits
  enough room to sieve the filler too. Counting different exchanges
  without excluding pool primes from the filler risks ambiguity.
  The elementary union bound deteriorates for larger sets; the second
  count uses inclusion-exclusion instead.

## Reproduction in /work

    lean -j2 Transfer.lean
    /usr/bin/python3 test.py

Lean 4.34.0-rc2 with supplied Mathlib path, no local imports.
Both Stability.transfer and Stability.checks printed only
[propext, Classical.choice, Quot.sound]. The former proves the general
real product comparison: M=T², b=two-factor gain, r=f/z,
g and l the individual lower-pool increments and upper-pool losses.
The latter checks the exact rational inequalities including the two
second-formula counts (natural division for the large ceiling).
These are partial formalizations; number theory, selection, counting,
and instantiation are proved on paper.

Python is an independent smoke test, not source-verified or required
by the theorem. At n=T² it uses trial division and exact rational
bands, strikes multiples via offsets from ceil(z)-1, and checks the
normalized-product lower bound at the smallest surviving filler per
pair (hence all surviving sizes); it does not expand L. For six low
deletions, six high, five low plus one high, and the first six odd
primes, respectively, observed (pairs, minimum survivors) were
(1134,4083), (1134,4083), (70,4086), (15876,1468).
It also enumerates band deletion totals within the budgets to test
the minimum pair count and the extension's index constraint.
Both commands passed. No benchmark gap remains; optimal constants
and full formal verification are not claimed.
