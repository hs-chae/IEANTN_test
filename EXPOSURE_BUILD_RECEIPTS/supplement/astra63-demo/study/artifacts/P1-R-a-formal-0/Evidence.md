# Evidence and scope

## Inputs

* The assigned unconditional strict bracket for every real argument from exp(3400), used verbatim after multiplying by log(y)/y. The stated provenance is Fiori–Kadiri–Swidinsky arXiv:2206.12557v2 (3); checked version and statement in /papers/FKS2-2206.12557v2.txt, introduction (1) and (3), via /papers/catalogue.json. Their Li starts at 2. No independent derivation or validation of the supplied bracket is claimed or needed.
* Only for the precision section: full RH as authorized, and Schoenfeld (1976), Corollary 1 as quoted in /papers/Johnston2109.02249v2.txt introduction (1.1), with count convention discussed at (2.1). Used at exp(s), s >= 1600, well above 2657; not using any extrapolation of finite-height RH. The anchor estimate absorbs normalization of li. No other mathematical inputs beyond elementary calculus and algebra.

## Contribution and checks

The endpoint transfer with independent errors and optional factorial tails, true minimum reduction, and high-precision RH critical budgets/localization are derived here. No literature priority claim. A pointwise extremizer cannot simply be assumed simultaneous at all arguments; fixing one pair suffices for the global infimum. Sharpness for abstract bands is not sharpness about the true prime count. In particular treating a failed lower bound at 625 as an actual obstruction would be wrong. Nor does smooth-envelope monotonicity imply the prime optimum is exactly at the endpoint: prime jumps remain possible.

Run from /work:

    /usr/bin/python3 -I check.py

No build or dependencies outside standard Python 3. Use assertions enabled. The checks use unbounded integers, factorial and exact rational arithmetic only. After processing index j, base's accumulator is the sum of i! times t^(j-i) over i=0..j excluding 5, by induction; division by t^N and restoration of the free coefficient therefore give exactly the polynomial in the proof. h evaluates the stated difference without rounding. The script checks both geometric derivative majorants at their largest argument, all scaled open intervals used in the proof (including the tail cutoff), and all three comparisons for the RH error. Bisection halves the integer search interval up to rounding; the final pairs are checked directly with the delta offsets independently of search correctness. Their signs are used with the analytic sandwich to certify the floors. This is ordinary reproducible computation, not formal source verification. The proof covers the continuum, not sampled primes.

The actual unconditional critical budgets are enclosed, not numerically resolved without RH; even under RH the exact minimizing argument is not identified. No large prime enumeration is required.
