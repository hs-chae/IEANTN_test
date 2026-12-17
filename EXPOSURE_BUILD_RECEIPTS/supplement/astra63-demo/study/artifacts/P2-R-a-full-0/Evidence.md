# Evidence and scope

- The supplied strict real-argument bracket with A=4096 suffices for the benchmark. Proof.md also rederives it. Catalogue /papers/catalogue.json; /papers/FKS2-2206.12557v2.txt, introduction (1),(3), Corollary 22 (43): use the weaker printed 0.8476 exponent, x times sqrt(log x), integral from 2, x>=2. This is a theorem-level invocation, not an audit of its underlying computations.
- RH is invoked only via Schoenfeld (1976), Corollary 1, as quoted in /papers/Johnston2109.02249v2.txt introduction (1.1), x>=2657. No extrapolation of finite RH verification. Even a half-weight convention at primes could cost at most 1/2, absorbed by the displayed error slack.
- Contributions: reciprocal shifted variable and one-endpoint sign test, adversarial two-point reverse test, exact integer cutoffs under RH, critical growing-budget intercept including its equality case. No novelty priority claim.
- Pitfalls: the FKS error scaled by t^7/x is not certified small enough at 4096 by (3); use 6400 unconditionally or RH at 4096. The fixed bracket alone does not decide the critical intercept; resolving it uses the seventh term. The lower comparison failing is not a counterexample for actual primes; use the reverse comparison with explicit perturbations. Exact real constant-budget thresholds for primes and unconditional optimal integer cutoffs at 4096 remain open here.

## Reproduction

    cd /work
    /usr/bin/python3 check.py

Ran successfully (exit 0, benchmark floor 301034, critical leading coefficient 428/9). Use normal assertions, not -O. No packages needed. This is arithmetic replication, not Lean or source verification. Integers and Fraction are exact; //1 floors even negatives. Arrays are ascending coefficients. lift expands each monomial by the binomial theorem; mul adds each product at the sum of indices. Thus diff computes the cleared numerator for degree h by subtracting the square from the product with (1+v)^(2h+1). The endpoint tests also compare direct evaluation with the separate R formula. The growing coefficient tests at three distinct c suffice by degree at most two. Assertions check the tabulated floors, signs and exponential-series arithmetic. The mathematical justification of global bounds is in Proof.md, not sampling.
