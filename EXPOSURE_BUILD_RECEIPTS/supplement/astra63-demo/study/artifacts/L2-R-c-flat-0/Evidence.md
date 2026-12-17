# Evidence and scope

Proof.md is standalone. Benchmark input: directly assume the granted real-endpoint occupancy (9, 1.01, 11562), without relying on any further computational extrapolation or independently certifying its sieve. The general transfer proof is elementary. For the stronger growing-protection and matching-order results only, use /papers/Dusart2018.txt (edition identified from its header and /papers/catalogue.json, DOI 10.1007/s11139-016-9839-4), Corollary 5.3 (5.5), p. 242, lower bound from 5393 and upper for arguments above exp(1.112). /papers/Dusart2018Corrigendum.txt addresses Theorem 3.5, not this statement. No RH or other conjecture used.

Contributions here: a parameterized two-interval exchange, a long interval of admissible integer multipliers giving multiplicity even with growing protection, and a matching scale upper bound. Directly exchanging one prime near n for two above sqrt(n) overshoots L. The surplus of removed log size allows fine adjustment; the multiplier need not be prime or coprime to the base since normalized sigma is monotone under divisibility. In the upper bound a positive size coefficient would leave additions uncontrolled; use a negative coefficient, valid because m<L.

From /work in the supplied environment run:

    LEAN_PATH="/work:$LEAN_PATH" lean -j2 Stability.lean
    /usr/bin/python3 test.py

Lean 4.34.0-rc2, import Mathlib. Output:
    
    'Stability.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]

This verifies the two finite-product bounds and quantitative final transfer from local factors (u=1/n, h*u <= 1/10000 follows from h<=x/100). It does not formalize the number theory or multiplier count.

Python output:

    133679844 9 6 224 14531
    100000000 9 36 221 15333
    133679845 10 40 249 16718

Columns: n, h, s, multiplier bit length, floor of 1000 n (R-1), where R is the rigorous lower bound obtained using kP/Q instead of 1-1/n in the product formula. These are exact sample tests, not universal verification. Trial division through integer square root gives primes (a composite has a divisor in that range). Scans start at the least favorable interval edges, protecting one candidate of each type, one prime above n and the smallest remaining primes including 2. The multiplier search descends from the greatest integer strictly below Q/P; assertions check the ranges, exclusions, distinctness and gain using integers and rational arithmetic. No need to expand L. No source-level formal verification claimed. The benchmark is resolved; optimal constants and maximal protection are not determined.
