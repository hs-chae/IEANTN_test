# Evidence and scope

## Inputs

* The occupancy premise used in Proof.md is the exact all-real, left-open right-closed assertion supplied in the question, with (9968,1.01,7). No extrapolation to smaller arguments or narrower intervals; no reliance on independently reconstructing its sieve or analytic provenance.
* /papers/catalogue.json (edition listing), /papers/Dusart2018.txt, corresponding to /papers/Dusart2018.pdf, DOI 10.1007/s11139-016-9839-4. Only external paper result needed: Cor. 5.2, (5.3), p. 241: for z >= 599, pi(z) lies between z/log z times (1+1/log z) and z/log z times (1+1.2762/log z). Used only for the prime number theorem in the asymptotic extension. /papers/Dusart2018Corrigendum.txt concerns Theorem 3.5, not the stated bounds. Prop. 5.4 was inspected for context only. No RH, numerical zero hypothesis or additional conjecture used.
* No optional statement database used. The transfer, parameter choices, multiplicities and matching asymptotic bounds are derived here, not claims of historical priority.

## Checks

From /work run

    /usr/bin/python3 check.py

No dependencies beyond Python 3.10 standard library. No build. Tested with assertions on; the program rejects disabled assertions. No floating point decisions. It prints the integer parts of the lower bounds for multiplicity/n (496 and 24681532), then four sample witnesses encoded via the deterministic prime selections and the multiplier t. Output reproduced below.
~~~
s,c, guaranteed multiples of n: 4 15 496
s,c, guaranteed multiples of n: 24 9 24681532
n, |S|, last q, last p, t, floor of certified c: 99361024 4 10607 99360511 120108080234871069372389 25
n, |S|, last q, last p, t, floor of certified c: 99361025 4 10627 99360497 106279308443494289935489 25
n, |S|, last q, last p, t, floor of certified c: 99373369 4 10607 99372659 120642406174567405657936 25
n, |S|, last q, last p, t, floor of certified c: 99361024 24 10667 99360413 7062677414254401419921282642237 27
~~~

The first function checking parameters uses exact rationals, substituting the smallest allowed square root for H. It verifies B > n^k/C by cross multiplication and evaluates the increasing lower bound n^(k-2)/(4 C (s+1)) - 2^s/n for multiplicity/n at threshold. These checks duplicate simple arithmetic in the proof.

The sample generator uses exhaustive division through the integer square root (a composite has a factor there), scanning upwards from just above sqrt(n) and downwards from n, skipping protected primes. Its separation check ensures disjoint exponent-one sets. Starting at the largest integer strictly below D/Q it scans down to coprimality, then tests the rounding interval. It verifies the sigma ratio lower bound directly as an exact rational: size ratio times the product of normalized local ratios, ignoring any further normalized gain from t. The last column floors n times the excess of that bound above one. This tests small protected primes, simultaneous interference with both pools, protection above n and a larger budget. Neither L nor its full divisor sum must be materialized. The program is for reproduction, not formal verification or a premise in the proof.

## Pitfalls and limits

* Two primes above sqrt(n) already have product above n, so direct two-for-one swaps cannot give the required strict size decrease. Extra removals fund a large rounding interval. Assuming a coprime multiplier is automatically near its upper endpoint would be unsafe; inclusion-exclusion controls even arbitrary protected primes. No coprimality with the unprotected part of L is needed.
* For the matching upper bound, a price of exactly 1/(n log n) could incorrectly favor removal at p=n. The logarithmic price used in the proof handles this endpoint. Counting only gains from squares without bounding all other increments would not suffice.
* No optimal finite constant claimed. The profile is first-order only; it does not classify strict improvement in the critical window or resolve all smaller-scale gains for odd-only protection above the transition. No Lean or source-to-formal verification claimed.
