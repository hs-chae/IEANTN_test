# Evidence and scope

* The prime bracket is exactly the stipulated input (all reals from exp(3400), strict, coefficients −166,406). No recomputation of it is needed. No RH used.
* For the separate critical-scale application: /papers/catalogue.json and /papers/FKS2-2206.12557v2.txt, Fiori–Kadiri–Swidinsky, arXiv:2206.12557v2, May 2023, definition at (1), estimate (3) for x ≥ 2. Corollary 22 (43) has 0.84768363; (3) uses the weaker 0.8476. Used only from log x = 10000. Taken at theorem trust, not reverified.
* New here: two-variable positive-coefficient decomposition and asymmetric endpoint transfer, sharpness under bracket-only information, exact budget comparisons and critical two-term error classification including a strict residual bound. In particular a leading asymptotic alone would not certify the finite endpoint or decide double equality. Keeping the exact rational tail handles the first issue; the separate seventh-order estimate handles the second. Bracket-only failures are **not** failures for pi; the best constant and budget for actual pi at this finite cutoff remain undetermined. Necessity at the asymptotic scale uses disjoint pairs rather than assuming independent choices on overlapping pairs.
* /work/Proof.md gives the mathematical argument. /work/Stability.lean uses Mathlib (Lean 4.34.0-rc2). Stability.endpoint works on the two samples, Stability.transfer takes arbitrary real reference and perturbation functions with the stated pointwise inequalities, Stability.benchmark takes the given bracket as hypothesis (instantiate primes with real-valued prime count, extend functions arbitrarily outside positive arguments). No formal prime estimate is asserted. The sharpness, budget table beyond benchmark and critical-scale analysis are paper proofs, not Lean claims.
* Reproduce in the assigned shell:
```
cd /work
LEAN_PATH=/work:$LEAN_PATH lean -j2 Stability.lean
/usr/bin/python3 check.py
```
Both exited zero. Each of the three #print axioms returned [propext, Classical.choice, Quot.sound]. The initial Lean draft had an unavailable subtraction lemma; the final proof uses linear arithmetic on the two inequalities instead. No native evaluation required. check.py uses exact integer and rational arithmetic with assertions enabled: direct evaluation of H (prints reduced fractions), strict millionth intervals, exponential surrogate comparisons, binomial transform minus convolution and tail bounds at double equality. Output ended “checks passed”. This is auxiliary arithmetic replication, not source-level program verification.
