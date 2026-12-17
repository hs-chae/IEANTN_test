# Evidence and scope

- Input: the problem's strict two-sided bracket on all real arguments with log at least 3400, accepted as granted, not rederived. This alone supplies the prime input for every constant-budget conclusion. No assumptions on errors below that point, on dependence, or on zero locations.
- Additional source for the growing-budget result only: Fiori–Kadiri–Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2 (17 May 2023), /papers/FKS2-2206.12557v2.txt (catalogue /papers/catalogue.json), introduction (1) and (3), Corollary 22 (43), unconditional for real x ≥ 2. Used only the weaker asymptotic O(x sqrt(log x) exp(-0.84 sqrt(log x))) for the error relative to the integral from 2. No separate finite verification assumed.
- Contributions: exact endpoint reduction via coefficient signs, sharpness in the bracket model, explicit robustness tests, and a critical slope/intercept result using the actual prime asymptotics. A second finite algebraic endpoint proof for a ≥ 206 is formalized.

## Reproduction in the assigned environment

    cd /work
    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Stability.lean
    /usr/bin/python3 check.py

Lean 4.34.0-rc2, environment Mathlib. Final build exit 0. The four printed axiom lists (Stability.transfer, robust, benchmark, tests) contain only propext, Classical.choice and Quot.sound. This is a direct proof over reals, not verification of Python. Input p is exactly the granted bracket for any real function p; specialize to the prime count extended arbitrarily to nonpositive arguments. S uses the common denominator log^6. Only nonnegativity at the squared argument is needed. The formal identity expresses the endpoint as 1 minus D, a sum of powers of the two reciprocals with nonnegative coefficients for a ≥ 206, b ≥ 0; mono then uses order alone. Transfer includes both real domain checks, robust composes the perturbation for R ≥ 40, benchmark proves the strict rational bound, and tests proves the four adjacent-budget comparisons. The larger parameter range, sharpness and growing-budget analysis are proved on paper, not in Lean.

The independent script uses exact integers (// rounds toward minus infinity) and rational fractions. It computes the scaled floors by the cleared endpoint formula, and subtracts the ordinary square convolution from the binomial transform through degree six. Those coefficients are affine in the two parameters because parameter terms begin at degree four, so checking the origin and both unit vectors suffices. Exit 0; floors 2661823, 2008562, 1999734, 4638, -4190; at the double cancellation the final coefficient is 968/9.

## Pitfalls and limits

A truncation ignoring the shifted negative tail need not give a lower bound. The series proof instead controls every coefficient; the finite proof keeps both denominators. A draft degree-six expansion incorrectly assigned multiplier 15 to the shifted fifth-order term: it is 6, as checked by the convolution. In formalizing perturbation addition the divided sums needed explicit distribution before linear arithmetic. Endpoint sharpness for free bracket values cannot establish failure at 625 or 852 for the prime count. The exact best constant budget for the actual primes is not determined; the growing-budget tail result gives no numerical onset.
