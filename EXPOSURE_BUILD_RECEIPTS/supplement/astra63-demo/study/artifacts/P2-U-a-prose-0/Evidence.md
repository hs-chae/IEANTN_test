# Evidence and scope

* Primary input: the question's strict real prime bracket at log ≥4096, coefficients 112,129. Taken as granted; no numerical PNT estimates are needed for the finite-budget results beyond that input.
* Additional input for growing budgets only: /papers/catalogue.json entry FKS2-2206.12557v2.pdf, read via /papers/FKS2-2206.12557v2.txt, (1), (3), Corollary 22 (43), unconditional for x ≥2. Used only the weaker rounded (3) for a power-saving in log. Neither external result was reverified.
* New work here: asymmetric transfer by an exact positive polynomial loss decomposition, sharp envelope and integer thresholds, actual-centre counterexamples using bracket width, and critical growing-budget classification. The bracket extremizers alone would not disprove anything for primes; reversing the bounds at a cost of 17 repairs that objection but leaves the exact prime thresholds open. The limit 1−3c alone is inconclusive at equality; two further terms decide it.

Run in /work with supplied environment (Lean 4.34.0-rc2):

    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Count.lean
    lean -j2 Stability.lean
    /usr/bin/python3 check.py

Count prints the inclusive convention (count primes below n+1).
Stability.lean proves expandD, monoD, transfer, robust (generic explicit S and centre), and benchmark with the granted Bracket as a hypothesis on real-floor prime counting. test proves the exact numerical inequality consumed by benchmark. Both robust and benchmark printed only propext, Classical.choice, Quot.sound. The hypotheses require no assumptions on f at nonpositive inputs; extend arbitrarily there.
The remaining conclusions are mathematical proofs only. check.py independently tests all five rows by exact integers and rational arithmetic: P uses factorial coefficients, N clears the fifth power denominator, and the two assertions compare the formulas and certify the open millionth interval, respectively. Run without optimization so assertions execute. All passed. No claim of formal program verification.
