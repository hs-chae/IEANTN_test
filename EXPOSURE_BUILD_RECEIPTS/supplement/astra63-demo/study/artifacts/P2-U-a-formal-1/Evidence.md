# Evidence and scope

Input used: the problem's granted real bracket
112 < (π(x)−S(x))(log x)^6/x < 129 for x ≥ exp(4096).
Its stated provenance is Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2
(3) plus integration by parts. The bracket itself, not the paper or
a new derivation of it, is the premise. No PDF, optional statement
library, prime computation or zero hypothesis was used.

Proof.md gives the new two-variable expansion, endpoint transfer,
bracket-only optimality under a positivity condition, numerical
guarantees, reverse tests and critical-scale consequence. Squaring a
lower estimate could fail when negative; only the upper estimate is
squared using nonnegativity. A sign-only approach to the tails does
not work at small budgets; derivative domination handles these.
Sharpness over all bracket functions does not supply prime examples;
reversing the endpoints instead costs 17 in budget. Exact prime
thresholds within the resulting gaps remain open here.

Reproduce in the supplied environment (Lean 4.34.0-rc2):
    
    cd /work
    LEAN_PATH=/work:$LEAN_PATH lean -j2 Stable.lean
    /usr/bin/python3 test.py

Stable.lean imports Mathlib.Analysis.SpecialFunctions.Log.Basic and
Mathlib.Tactic. Stability.transfer proves the c=0 case for B=318+q,
q ≥ 0, assuming Bracket g A for any A > 0. Bracket is the additive
form with S expanded. The theorem takes the original pointwise Error
and positivity-domain nonnegativity hypotheses and concludes an
endpoint bound for the original Y. Here D is minus the shifted tail,
J the square tail, and expand proves exact cancellation. Both tails
are increasing in their respective reciprocal arguments in this
regime. Stability.benchmark specializes this to 950 and 301/1000;
instantiate g with real-valued prime counting using the supplied
bracket externally. Stability.checks verifies the four additional
endpoint comparisons. All three #print axioms reports were exactly
[propext, Classical.choice, Quot.sound]; build exit 0. No formal
claim is made for the prime input, counterexamples, small budgets
or two-scale extension.

test.py independently evaluates the defining formula using exact
rational arithmetic, checks the expansion and (when c=0) the integer
formula, and samples strict increase at four arguments for 15 parameter
pairs. Run without optimization to enable assertions. Exit 0; floors
of one million times the bound:

    950 301034
    1087 200651
    1088 199919
    1360 619
    1361 -114

These are reproducibility checks, not source verification or an
inference from finite samples to the continuum.
