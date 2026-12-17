# Evidence and scope

* Input for the benchmark: exactly the supplied strict two-sided
  S-band with coefficients -166 and 406 on the closed ray starting at
  exp(3400). This was taken as granted, not rederived. The proof works
  for every real-valued center satisfying that statement.
* For the separate asymptotic result in Proof.md, the outside estimate
  is Fiori, Kadiri, Swidinsky, arXiv:2206.12557v2, (3), all real x >= 2.
  Checked /papers/FKS2-2206.12557v2.txt (version line, definition (1),
  introduction (3), Corollary 22 (43)); PDF edition
  /papers/FKS2-2206.12557v2.pdf. The introduction uses 0.8476, weaker
  than 0.84768363 in (43); only the former is used. This is the
  unconditional bound, not an estimate requiring a hypothesis about
  zeros. No other prime estimates used.
* Contributions here: exact normalized polynomial cancellation, separation
  of two directional costs, endpoint theorem including converse for the
  abstract band, numerical margins and budget tests, and classification
  for linearly growing budgets through the second-order tie.

## Reproduce

From /work with supplied offline environment (Lean 4.34.0-rc2, Mathlib
on LEAN_PATH):

    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Stability.lean
    /usr/bin/python3 check.py

Lean succeeded. Stability.transfer proves the reusable normalized
inequality via identity and compare; H is 1-N. budget550, budget624
and budget625 check the indicated strict comparisons by rational
normalization. Stability.benchmark proves the full real-variable
benchmark with 266182/1000000, including log shift, squaring and scaling,
from Stability.band p, nonnegativity and the error hypothesis. Instantiate
p with the real count of primes using the supplied input. Each printed
axiom list (transfer, three budgets, benchmark) was exactly
[propext, Classical.choice, Quot.sound]. No native evaluator or external
certificate is required. The band input itself, its instantiation for
prime counts, the converse and the growing-budget consequence are not
formalized.

check.py is an independent ordinary computational check, not verified
program execution. Python arbitrary-precision integers, binomial
coefficients and Euclidean divmod suffice. It expands the cleared
numerator by convolution, checks four vanishing coefficients, prints
the remaining list, computes strict enclosures by nonzero remainders,
and prints both asymptotic series through degree six. Output matched
Proof.md; millionth floors were 751714, 266182, 200856, 199973.

## Objections and limits

Comparing the nominal numerator and denominator separately without
a sign check would not justify the ratio comparison. Nonnegative
endpoint margin supplies exactly the needed sign. Also, the two errors
cannot be treated as a shared constant perturbation: opposite choices
are possible without regularity. Conversely, a failed band test is not
a counterexample for the actual prime center. The largest constant
budget there is not determined here. The growing-budget classification
is eventual, not an explicit starting point for its asymptotic claims.
