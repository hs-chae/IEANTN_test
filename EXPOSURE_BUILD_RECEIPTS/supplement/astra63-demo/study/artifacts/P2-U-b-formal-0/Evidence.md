# Scope and reproduction

* Sole analytic input: task's granted strict prime bracket on real y ≥ exp(4096), both endpoints of the two-point application in range. Checked attribution context in /papers/FKS2-2206.12557v2.txt (definition (1) and display (3), pp. 1–2, corresponding PDF /papers/FKS2-2206.12557v2.pdf). Display (3) is a Li error bound, not itself the bracket. No derivation from it, zeta-zero input or network theorem is needed.
* New here: general asymmetric transfer, coefficient sign endpoint criterion, numerical guarantees and two-point obstructions, critical affine budgets and sharpness for bracket-only centers. Exact optimal prime thresholds remain undetermined. Failed lower tests alone do not refute the prime guarantee: the reverse bracket costs 17 extra units. Also an asymptotic slope estimate alone misses finite-endpoint losses; the offset in the clipped family permits an all-domain proof.

In /work, run:

    /usr/bin/python3 check.py
    cat Loss.lean Main.part > Gap.lean
    LEAN_PATH=/work:$LEAN_PATH lean -j2 Gap.lean

Gap.lean also builds standalone by the last command. Tested successfully (Lean 4.34.0-rc2 with supplied Mathlib); endpoint, transfer, budget950 and benchmark each print only propext, Classical.choice, Quot.sound. The last theorem takes the given bracket as a hypothesis on any g, in equivalent form since y P(s,c)/s^6 = S(y)+cy/s^6. It proves the real exponential/logarithmic conclusion including equality at the threshold of the domain. The endpoint lemma uses a=-100-u, b=100+v; identityH proves the generated loss polynomial correct by field and ring normalization. No trust in generation is required for these Lean results.

Other consequences are paper proofs. The auxiliary Python script uses integer and rational arithmetic: binomial convolution for the numerator (explicit replacements for q degrees four and five), printing coefficients for comparison to the proof, integer cross-product assertions for all five rows and a rational check for 800. Outputs matched. It generates loss coefficients by differencing in b, removing the unit quadratic contribution in degree ten. This is a reproduction aid, not verified Python execution.
