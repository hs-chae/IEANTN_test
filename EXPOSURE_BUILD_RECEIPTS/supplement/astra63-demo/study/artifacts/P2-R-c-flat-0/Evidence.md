# Reproduction and scope

* Sole number-theoretic input: the problem's granted strict bracket (112,129) at log x >= 4096. Fiori–Kadiri–Swidinsky 2206.12557v2 (3) is provenance supplied for that grant, not independently invoked or reverified. No other papers, network lemmas, or RH used.
* Proof.md gives the proof. New here are the polynomial endpoint reduction for affine budgets, quantitative bounds, extremal comparisons and limiting slope result.
* Stability.lean imports Mathlib. Bracket is the input in factored form (distribute x/log^6 through P to recover S at positive log). No identification with primes is needed in the code. In namespace Stability, test proves the polynomial equivalence, increasing and uniform propagate the endpoint, envelopes and transfer handle arbitrary real functions including the log shift, robust combines them (A = T-1, actually any A > 0 given the bracket), numbers checks all strict rational enclosures, benchmark consumes the first for 950. No numerical evaluation oracle. The necessity, failure and asymptotic arguments are on paper only. The exact optimal budgets for the actual primes within the indicated intervals are not determined.
* Build in provided environment (Lean 4.34.0-rc2):
  
      cd /work
      export LEAN_PATH=/work:$LEAN_PATH
      lean -j2 Stability.lean
      /usr/bin/python3 explore.py

  No local imports. Clean Lean run recorded in Build.log. For uniform, numbers, robust and benchmark each axiom list is [propext, Classical.choice, Quot.sound].
* explore.py reproduces exploratory coefficient checks (binomial convolution for the cleared numerator), first crossing searches and scaled floors by exact integer and rational arithmetic; not required for trust. A sign argument starting at budget zero would encounter mixed signs (quadratic coefficient +754); expanding instead around 132 resolves this. One cannot assume a worst-case negative value of f is attainable; the extremal examples clip only the shifted value and check that case separately. No claim of source verification of Python.
