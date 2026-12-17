# Evidence and scope

The only external mathematical input is the problem's unconditional real two-sided bracket (112,129; log at least 4096), not a numerical extrapolation or a separately inferred prime theorem. Provenance checked against /papers/catalogue.json and the header and (3) in /papers/FKS2-2206.12557v2.txt; no rederivation from (3) claimed.

Proof.md gives the new signed two-site estimate, variable budgets, constant-budget guarantee and obstruction, and sharp fifth-power asymptotic result. The negative shifted coefficient need not permit discarding higher-order terms of its multiplier for a lower bound: the proof keeps the multiplier exact and controls its deviation separately. Opposite errors at adjacent sites might not be sustainable everywhere; alternating integer logs realize them on the required subsequence. No claim of optimal constant sixth-power budget within the remaining gap [1084,1110].

Reproduce from /work with the supplied environment (Lean 4.34.0-rc2):
    
    LEAN_PATH=/work:$LEAN_PATH lean -j2 Stability.lean
    /usr/bin/python3 test.py

Lean completed successfully. All four printed dependency lists (local_error, transfer, robust, benchmark) contain only propext, Classical.choice, Quot.sound. The algebraic estimate uses expansion after translation by 4097 to prove polynomial signs. transfer proves the signed estimate; robust and benchmark include the real log and exponential domain and ordinary absolute-error hypotheses. Instantiate p with prime counting on positive inputs extended arbitrarily elsewhere: Bracket is exactly the supplied premise since S expands to the given sum. No formal prime-counting facts are assumed globally. Counterexamples and the asymptotic corollary are on paper only.

The optional Python check uses exact rational arithmetic at log 4097. It substitutes opposite signed errors (-H,+H) with bracket endpoints (112,129) and (129,112), checks both against the signed bounds and prints floors of a million times the resulting values:
    
    950 301034 313490
    1084 202850 215306
    1110 183799 196255

These are synthetic endpoint tests, not prime counts or proof by sampling. No program verification claim.
