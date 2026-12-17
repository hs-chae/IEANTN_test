# Evidence and scope

* Proof.md is the proof. The real-y seven-prime occupancy for y >= 9968 is taken exactly as granted in the question; no reliance on extending its domain. /network/GUIDE.md (Least common multiples) gave the comparison via sigma/N and rounding after exchanging two triples. That alone does not ensure the multiplier avoids protected primes, and merely avoiding them in the triples does not fix this. The proof instead exchanges unequal batches, leaves exponentially large rounding room in the growing regime, and counts coprime multipliers by inclusion-exclusion. No change at 2 is required.
* /papers/catalogue.json identifies the editions. /papers/Dusart2018.txt (published Ramanujan J 45, DOI 10.1007/s11139-016-9839-4), p. 242 Corollary 5.3 (5.5) is used as a published unconditional theorem exactly as displayed in Proof.md, for the growing and asymptotic results. The supplied /papers/Dusart2018Corrigendum.txt addresses Theorem 3.5, not a replacement of (5.5). Proposition 5.4 is background to the grant, not independently needed. No conjectural estimates used.
* Further contributions here: the explicit occupancy transfer and multiplicity, growing protection and gain, and matching limiting profile via an upper bound on local changes after division by a small power of N. No priority claim. The profile concerns normalized leading order, not exact finite optima. For odd-only sets the obstruction theorem does not settle the minimum blocking size for fixed strength below 1: leaving 2 free allows an order 1/n gain in h.

## Reproduction

Run in /work: `/usr/bin/python3 test.py` (no optimization flags). No dependencies beyond standard Python; integers and Fraction operations are exact. This is ordinary computational checking, not formal execution verification; no universal proof step depends on the run.

Trial division through isqrt is exact by pairing factors. For occupancy it suffices to test 9968 and primes through 89693 because the next seven primes stay unchanged until the next prime and the upper endpoint increases. The list to 100000 suffices by successful indexing. The constant checks include positivity and monotonicity of the cleared quadratics at their lower endpoints. Witness tests use the specified ordered prime selections and largest coprime integer strictly below Q/P. They check the size interval, exclusions by construction and gcd, multiplicity bound and sigma ratio lower bound directly from prime-power divisor sums (the extra u multiplies sigma by at least u by monotonicity of h). No giant L or factorization of u is needed.

Observed finite occupancy OK, initial seven 9973, 10007, 10009, 10037, 10039, 10061, 10067. Rows (n,r,s,floor of certified lower bound on strength):
* 99361024,8,4,27
* 99361025,8,24,27
* 99361024,10,21,30

Cases include small protected primes, both exchange regions and a prime larger than n. These tests are samples, not extrapolated.
