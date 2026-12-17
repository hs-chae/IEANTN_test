# Evidence and scope

* Proof.md is standalone. Sole prime-specific input: the problem's granted strict 112,129 bracket on the closed ray starting at exp(4096), accepted as stated including its computational trust. RBracket is exactly its normalization by positive log(y)/y. Attribution checked against /papers/FKS2-2206.12557v2.txt, opening pages, Fiori–Kadiri–Swidinsky (3); no separate derivation of the grant or audit of that paper is claimed. No conditional input.
* Background: /network/GUIDE.md, Prime counts, suggests comparing the squared expansion with the shifted factorial sum and warns about negative sixth coefficients. No criterion from it is assumed. In particular simply replacing a negative shifted coefficient's multiplier by 1 would give the wrong direction. The new step keeps the shift exact in two reciprocal variables: the negative coefficient absorbs every positive shifted remainder for m ≤ -206. This gives endpoint optimality for the stated feasible envelopes, an affine-error transfer, critical leading scale, and a 17-wide uncertainty bound for actual constant-budget thresholds. Independent endpoint extremes cannot be assigned to the actual prime counts; the reverse tests instead perturb the actual counts and use opposite bracket sides.
* Exploratory arithmetic used symbolic expansion and numerical root estimates only for discovery. Here is a standalone reproduction of the integer checks:

Run from /work with the supplied environment:
```
/usr/bin/python3 check.py
export LEAN_PATH=/work:$LEAN_PATH
lean -j2 Stable.lean
```
The Python script prints B, four times c, and the floor from Proof.md by arbitrary-precision signed integer arithmetic and floor division. It is just a cross-check, not a verified program. Stable.lean (Lean 4.34.0-rc2, supplied Mathlib) independently proves the comparisons by rational normalization and checks the real inequalities. The #print axioms results for stable, transfer, benchmark and comparisons are each [propext, Classical.choice, Quot.sound]. No native evaluation or extra axioms.

endpoint and identityGap establish monotonic comparison and exact expansion; stable consumes a strict lower and weak upper envelope at the two points. transfer includes the logarithmic domain and scaling steps for any centre satisfying RBracket, and benchmark specializes directly at 950. Use p equal to the prime count and extend functions arbitrarily off positive arguments. The formal proof starts at the granted bracket, not its provenance. Closed-envelope equality, counterexamples, threshold and limiting arguments are mathematical proofs only. The exact critical budgets for the actual primes remain undetermined within the stated intervals.
