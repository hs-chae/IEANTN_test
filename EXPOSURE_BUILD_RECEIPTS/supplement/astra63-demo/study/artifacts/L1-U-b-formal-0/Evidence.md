# Evidence and reproducibility

## Dependencies and attribution

* Proof.md uses the supplied unconditional seven-prime occupancy statement exactly as granted (real y from 9968, strict left, inclusive right). The last section separately uses Dusart (2018), DOI 10.1007/s11139-016-9839-4, Theorem 4.2, k=2, eta=0.2, threshold 3594641, not an RH estimate. Sources: /papers/catalogue.json, /papers/Dusart2018.txt (title, lines 948 ff., 1394 ff. for Prop. 5.4), /papers/Dusart2018Corrigendum.txt (correction to Theorem 3.5, not a replacement of either cited statement). Trust is at published theorem level; no audit of the internal analytic computations.
* Methodological precedent: /network/Solutions/Lcm.v2/LcmDev.lean (T. Tao, Criterion, Criterion.m, Criterion.σnorm_M_ge_σnorm_L'_mul), also the v1 header and criterion and /network/IEANTN/Nodes/Lcm/v2/Conclusions.lean. This supplied the two-scale prime exchange and normalized divisor-sum approach, not a black-box result. No proof status of these files is needed or asserted. Their triple construction forces an extra factor 4; just avoiding protected primes in the two triples would still leave the quotient multiplier free to spoil their valuations. Also a gain estimate based on equal numbers of added and removed primes without a small-prime bonus loses to interval errors.
* New here: unequal block sizes, separate bounds by rank after deletions, and a whole interval of sieved multipliers. These give both surplus and multiplicity without any forced small prime. Extra factors of selected primes from the multiplier cannot invalidate the lower bound: the proof uses divisibility, not coprimality, at that step. The local valuation variant and growing-protection result use the same transfer theorem.

## Checks

From /work, with the supplied environment (Lean 4.34.0-rc2):

    /usr/bin/python3 check.py
    LEAN_PATH=/work:$LEAN_PATH lean -j2 Gain.lean

Both passed. Python uses arbitrary precision integers and fractions; do not disable assertions. The sieve marks multiples from max(k², first multiple in range) through the upper endpoint for every k through its integer square root. This removes exactly composites on the tested intervals (use a least prime factor). For y from 9968 through 89693, testing integer left endpoints suffices: from floor(y) to y the lower cutoff loses no primes and the upper cutoff only increases. All right endpoints are below 100000. Observed minimum 7, versus 6 at 9967. The analytic join also follows by applying Dusart Prop. 5.4 at seven successive lower endpoints in ratio 1.001 (log 89693 > 10 and 1.001^7 < 1.01).

The script checks the table inequalities and count margins; at n=9968² the floors of 1000D were 30520 and 4158. It constructs witnesses symbolically as m/L=Pt/Q at that n, using the largest allowed t below Q/P. Test sets respectively protect the smallest h primes, first h above the root, last h through n, and a mixed four including 2 and a prime above n. Floors of n times the excess over one of the computed ratio lower bound were (53,51,53,53) and (37,26,37,37). These tests do not require constructing L.

Lean checks the general finite product and strict gain step, with f and g the individual bonus and loss fractions and r the divisor-sum ratio. Output: 'gain' depends on axioms: [propext, Classical.choice, Quot.sound]. This is partial formalization, not source verification of Python or a formal proof of prime selection, counting, divisor identities, or the numerical applications. Those are supplied mathematically. No benchmark case remains open; optimal constants were not sought.
