# Evidence and scope

Inputs: the granted strict 112,129 bracket for every real log argument
at least 4096 is used as stated, without rederiving it. For the growing
budget extension only, /papers/FKS2-2206.12557v2.txt (arXiv header,
pp. 1–2, definition after (1), bound (3), all x at least 2) supplies the
unconditional integral approximation. No RH or optional statement database.

Contributions in Proof.md: two-denominator loss decomposition and asymmetric
transfer, endpoint benchmark, bracket-only optimality, and a separate
critical affine-budget theorem for actual primes. A leading-order estimate
alone cannot decide equality at the critical slope or intercept; the extra
integral estimate and degree-six comparison handle this. A negative
endpoint certificate at larger budgets is not a counterexample for primes;
the exact finite-start prime-specific optimal budget remains undetermined.

Reproduction in the supplied environment (Lean 4.34.0-rc2, preconfigured Mathlib):

    cd /work
    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Stability.lean
    /usr/bin/python3 checks.py

Both passed (no local imports needed). Stability.transfer checks the
normalized inequalities, Stability.stability proves the general function
theorem, Stability.test checks 950 and 1087, Stability.benchmark consumes
the general theorem and the 950 comparison with the prime bracket as an
explicit hypothesis on an arbitrary real function. Each printed axiom
list was [propext, Classical.choice, Quot.sound]. The input theorem itself,
optimality and the growing-budget extension are not formalized.

checks.py is supplementary ordinary exact arithmetic, not verified source:
it computes the unexpanded endpoint expressions with rational division,
checks the five open intervals via scaled integers, and independently
checks the critical binomial and convolution coefficients, tail margin
and an exponential comparison. It does not sample primes or infer
continuum bounds from samples.
