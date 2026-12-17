# Evidence and scope

* Sole analytic input: the problem's unconditional strict 112/129 bracket for every real argument at least exp(4096), not just integers. M(y,b) in the formalization is exactly S(y)+by/log(y)^6 by distributing the powers. The paper attribution in Proof.md is from the problem; consulted /papers/catalogue.json and opening of /papers/FKS2-2206.12557v2.txt (version header and (3)) for identification. No independent derivation of the bracket or other reliance on that paper. No optional statement library used.
* Derived here: two-point residual comparison, sign-based endpoint test for variable constant envelopes, near-threshold budget tests with distinct bracket and actual-prime obstructions, affine envelope theorem and sharp limiting obstruction on disjoint pairs. No assertion of bibliographic priority.
* Reproduce in the supplied environment (Lean 4.34.0-rc2, preconfigured Mathlib):

      cd /work
      export LEAN_PATH="/work:$LEAN_PATH"
      lean -j2 Stability.lean
      /usr/bin/python3 check.py

  Both checks passed (no local Lean imports needed). Test.lean is just scratch signature queries. Each of Stability.poly, transfer, robust, benchmark printed only [propext, Classical.choice, Quot.sound]. The first certificate writes 9D as the endpoint at 1/3 plus (1-3a) times the difference of endpoints plus the quadratic correction. The remaining proofs carry through real logs, domains, errors and scaling; benchmark yields 1231/4096 > 1/5 via a=955/4096. The centre p is universally quantified with exactly the bracket hypothesis; take p to be the prime count. Functions may be extended by zero at nonpositive inputs. The prime estimate itself is not formalized.
* The stronger decimal bound, constant-envelope theorem and counterexamples are paper proofs, not Lean claims. check.py cross-checks the exact polynomial coefficients in the indeterminate s by SymPy expansion, checks the worst sign corner, prints the two affine lists (matched Proof.md), and tests the table with arbitrary-precision Python integers (// floors even negative quotients). No source verification claimed. Exploratory floating-point expansion at slope 1/3 produced spurious high-degree terms; only exact rational identities are used here.
* A failing lower certificate alone cannot refute a prime-count guarantee. The opposite envelope and 17-unit budget increase repair that inference; exact constant-budget cutoffs for the actual primes inside the remaining gaps are not determined. The slope obstruction concerns a uniform bound, not a claim that equality is attained.
