# Evidence and scope

* Input: the problem's strict 112/129 bracket for all real arguments from exp(4096), used as granted, not rederived. This is the only prime-number input to the finite stability theorem and converse test.
* For the separate asymptotic refinement only: /papers/catalogue.json and /papers/FKS2-2206.12557v2.txt (edition /papers/FKS2-2206.12557v2.pdf), Fiori–Kadiri–Swidinsky v2, printed pp. 1–2, Li convention and (3) for x ≥ 2. Only the unconditional estimate as stated is used, not any zero hypothesis.
* Contributions here: the two independent scaled samples, polynomial remainder bound, variable and constant budget rules, adversarial tests and critical affine intercept including equality. Proof.md contains the standalone argument. Nonnegative current values are essential for the square comparison. In particular one cannot assume cancellation of errors at neighboring arguments. For checking the polynomial, note that b uses the common divisor t on the residual coefficient, not t−1; also the a² term only starts in degree eight before division by z⁴. The fixed bracket alone leaves uncertainty at order 1/t, so it is not used to decide the critical intercept.
* In /work with the supplied environment, run
  `LEAN_PATH=/work:$LEAN_PATH lean -j2 Stable.lean`
  (or bash run, which records output and appends exit status in build.log).
  Lean 4.34.0-rc2 checked Robust.stable and Robust.benchmark with status 0; each reports only propext, Classical.choice, Quot.sound. The former permits 18+3B ≤ T. The formal proof uses an alternative one-sided Horner bound (control), and link clears the original logarithmic denominators. Both theorems take an abstract real function p satisfying bracket; instantiate with prime counting on positives, extending functions arbitrarily elsewhere. The input itself, the variable-budget generalization, converse and asymptotic results are not formalized.
* Run `/usr/bin/python3 test.py` from /work. This independent sanity check uses exact integer and Fraction arithmetic. Horner evaluation divides by s at each step to obtain U(exp(s),c)/exp(s), cancelling all exponentials from Y. It prints B and floors of one million times the two bounding values at t=4097 for full adverse errors with actual prime counts replaced by the bracket corners. Observed:
  
      950 301034 313490
      1086 201384 213840
      1359 1352 13808
      1378 -12570 -114

  These are not evaluations of prime counts. The tests are not used as proof or claimed as verified software. The exact largest tolerable constant budget for the actual prime counts is not determined; no explicit cutoff is claimed for the asymptotic classification.
