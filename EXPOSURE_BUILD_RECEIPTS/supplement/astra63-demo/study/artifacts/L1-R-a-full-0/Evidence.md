# Evidence and scope

* Benchmark input used exactly as granted in the question (all real starts from 9968, factor 1.01, seven primes). No re-certification of its sieve or analytic provenance is claimed or required. The growing version independently uses Pierre Dusart, DOI 10.1007/s11139-016-9839-4, Corollary 5.2 (5.3), as stated in /papers/Dusart2018.txt lines 1291–1316 (edition /papers/Dusart2018.pdf, catalogue /papers/catalogue.json). Both arguments of the counting estimates exceed 599. /papers/Dusart2018Corrigendum.txt concerns typos in a different estimate, not (5.3). No RH, network theorem, or other research result used.
* Contributions here: two-count exchange and occupancy transfer, quantitative many-witness guarantee in a narrow interval, growing protection and gain. Simply replacing a large prime by two above the square root goes in the wrong size direction. The surplus removal in the 5:3 trade creates rounding room; arbitrary refill need not be coprime to the base, so use divisibility monotonicity rather than asserting multiplicativity there. Inclusion-exclusion handles even protected primes of unbounded size without a modulus-size requirement.

## Reproduction in the supplied environment

From /work with the supplied Mathlib path (Lean 4.34.0-rc2):

    lean -j2 Exchange.lean
    /usr/bin/python3 test.py

Both Lean declarations transfer and gain printed axioms [propext, Classical.choice, Quot.sound]. This verifies the product comparison and numerical gain step via an alternative bound: take u=1/n, f the individual numerator factors and g the reciprocal denominator factors in the proof. Each g=q/(q+1) exceeds 1-1.07u. Thus gain gives the required strict comparison directly. It does not formalize the number theory, selection, or counting.

The Python test uses exact integer and rational operations, trial division through integer square root, the largest 50 first-band primes and last 30 of the 40 largest second-band primes. It protects six small primes and two skipped from each list. It counts permissible integers from floor(lower endpoint)+1 through ceil(upper endpoint)-1 by inclusion-exclusion and bounds the gain using the smallest integer before protection filtering. Output columns: n, first-band population, decimal digits of count, floor of 1000 times the certified lower coefficient in 1+c/n.

    99361024 103 29 13143
    99361025 103 29 13143
    100140048 107 29 13085
    100140049 106 29 13085

These are ordinary execution checks, not source verification or premises of the theorem. No benchmark gap remains; optimal constants are not addressed.
