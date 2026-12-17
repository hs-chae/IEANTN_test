# Evidence and scope

* Proof.md contains the mathematical proof. The benchmark uses the **assigned statement** for every real y >= 11562, at least nine distinct primes in (y,1.01y], without extrapolating below threshold or independently rechecking its sieve or Prop. 5.4 provenance. No other paper is needed for that part.
* For the growing explicit choice and the sharp asymptotic, the external result is Dusart, DOI 10.1007/s11139-016-9839-4, published edition /papers/Dusart2018.txt (counterpart /papers/Dusart2018.pdf), Cor. 5.2 p. 241, display **(5.3)**, not Proposition 5.3: pi(z) between z/log z times 1+1/log z and z/log z times 1+1.2762/log z for z >= 599 (upper valid for z>1). Used for differences and by squeezing for the prime number asymptotic. /papers/Dusart2018Corrigendum.txt addresses Theorem 3.5, not a change to that corollary. No conjectural zero assumption or conditional estimate used.
* Contributions here: a two-band exchange inequality with coprime completion and explicit multiplicity; a uniform family including even protection; a matching leading-order minimax law via marginal contributions minus a logarithmic size charge. No claim of priority. A bare exchange can miss the required relative size precision; ordinary rounding may also violate protected valuations. Leaving a large quotient allows many nearby coprime completions by inclusion-exclusion. Requiring the multiplier to be coprime to the entire base would be problematic and is unnecessary: monotonicity under divisibility suffices. The upper bound must also handle new primes above n; the n+1 in the charge and integrality address this endpoint.

## Reproduction

In /work run:

    /usr/bin/python3 witness.py

Standard library only, assertions enabled. This is a reproducible construction and test, **not** source-level formal verification. No program result is required for the universal proof.

For integral n,r satisfying the uniform theorem and a set S of at most 2r primes, witnesses(n,r,S) yields tuples (ps,qs,d) encoding exactly d times product(ps) times L divided by product(qs). The ranges use floor square roots and integer division for the exact closed upper and open lower endpoints, descending for the removal band. Trial division is exact since every composite has a divisor from 2 through its floor square root. Selection takes the first required number after exclusions. The starting d is the largest integer with dP<Q; the loop visits precisely the completion interval in decreasing order and the gcd test implements all exclusions. Thus taking a prefix does not require factoring d or constructing L. check tests the support, coprimality, size and counting inequalities and computes the exact rational lower bound on n times relative gain ignoring the extra normalized gain from d. The uniform proof proves correctness independently of testing.

The run exited 0. Each test checked 32 distinct outputs; columns below are floors of 1000 times the minimum certified coefficient in that sample. In order: S={3,5,7,11,13,2147483647}; first 2r primes in the lower band; largest 2r primes in the upper band; smallest 2r primes overall.

    n            r     mixed  lower  upper  small
    133679844    8     27813  26151  27813  27813
    133679845    8     27813  26151  27813  27813
    2499999999  20     73152  70229  73152  73152

For example the first mixed case started with d=36383620136685280135462244026219. The script also asserts the rational constant comparisons used for the explicit bounds. These finite checks do not test convergence of the asymptotic profile. No benchmark gap remains; neither the optimal finite coefficient nor lower-order behavior where the limiting profile vanishes is determined.
