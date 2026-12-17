# Evidence and scope

- Input for the finite benchmark: exactly the granted strict two-sided bracket from the problem, for all real y >= exp(3400), with coefficients -166 and 406. No rederivation or audit of this input is claimed. No RH.
- External input for the extra asymptotic theorem: /papers/catalogue.json entry FKS2-2206.12557v2.pdf; checked /papers/FKS2-2206.12557v2.txt, Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2, definition of Li after (1), bound (3) on page 2, also Corollary 22 (43) (text lines 1356ff., stronger exponent). Domain x >= 2; used the weaker 0.8476 in (3). No additional paper required.
- Contributions here: the common polynomial subtraction and two different reciprocal variables yield a coefficientwise monotone exact loss, giving an endpoint theorem for asymmetric errors. Five rational tests locate two integer transitions for the abstract bracket. A separate critical-scale theorem uses actual prime asymptotics and resolves double cancellation. No literature priority claim.
- Pitfalls and repairs: monotonicity of f cannot justify replacing either value, and squaring an uncontrolled signed value would be invalid. The proof instead uses two independent one-sided inequalities with the nonnegative upper-site value. A failed lower-bound test at 625 or 852 would not disprove a prime inequality. The near-extremizers show sharpness only over varying reference functions. At the critical slope 1/3 the limiting value zero alone cannot decide strict positivity; two further coefficients settle it. The eventual theorem gives no explicit onset.

## Reproduction

In the provided environment (Lean 4.34.0-rc2, Mathlib already in LEAN_PATH):

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Stability.lean
    /usr/bin/python3 series.py

Lean checked successfully. The #print axioms commands for Stability.transfer, Stability.robust, Stability.benchmark and Stability.enclosures each reported exactly [propext, Classical.choice, Quot.sound]. The first theorem is the normalized algebraic comparison; robust proves the raw log/exp theorem with error parameters B and E. In benchmark take g to be the prime count on positive reals (extend arbitrarily elsewhere); Bracket is a hypothesis, not a new axiom. Its S spells out the five factorial terms. The result uses exact 26618/100000 and the original absolute error. enclosures verifies the entire table scaled by 100000. This is direct theorem proving, not source-to-execution verification.

The sharpness constructions and the asymptotic result are paper proofs only. As an independent diagnostic, series.py uses SymPy over symbolic rational expressions to expand the unscaled worst numerator from factorial sums directly through degree 6 at z=0, discards higher orders, divides by z^4, and asserts the stated coefficients. It passed and printed 968*z**2/9 at the critical parameters. The omitted analytic errors are justified in Proof.md, not by that test.
