# Evidence and scope

## Inputs

* Benchmark and granted real-interval occupancy (9, 1.01, 11562) from the problem. The finite theorem in Proof.md takes this directly; no additional analytic prime estimates are needed for it.
* /papers/catalogue.json, /papers/Dusart2018.txt (text edition of /papers/Dusart2018.pdf), P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45, 227–251 (2018), DOI 10.1007/s11139-016-9839-4. Corollary 5.2 (5.3), p. 241, gives the two unconditional bounds recorded in Proof.md and hence the prime number theorem used only for the further consequence. Proposition 5.4, p. 242, supplies the independent occupancy cross-check below. Checked /papers/Dusart2018Corrigendum.txt: its correction to Theorem 3.5 is not a change to either cited statement. Published-theorem trust, not a re-verification of analytic proofs. No conditional estimate used.
* Otherwise elementary divisor arithmetic, counting and calculus. No network library or further papers required.

## Contributions and pitfalls

The transfer bound uses surplus removed factors to create a long interval of integer multipliers. Rounding a single ratio can violate a protected valuation, or leave too large a relative error. Reserving two powers of n in Q/P up to a constant makes even the elementary inclusion-exclusion error negligible for the six protections. Requiring the multiplier also to avoid every factor of the modified LCM would be unnecessary: the normalized divisor sum cannot decrease, even when the multiplier undoes a removal. This gives a multiplicity result, not merely one witness.

The further result matches a prime-by-prime upper estimate with a construction using extra removals of lower order and gives a worst-case protection profile. The price per unit log-size is chosen so that even removal of a large prime is charged correctly. The zero part of the limiting profile alone does not prove absence of smaller gains. The final exact blocking result explicitly permits protecting 2; no exact blocking threshold is claimed for odd-only protection. No requested benchmark case remains open.

## Reproduction

In /work run (bash):

    /usr/bin/python3 check.py > rerun.txt && diff -u checks.txt rerun.txt

Tested with Python 3.10.12. No build, packages or input data needed. checks.txt is the observed stdout. This is a reproducible ordinary-computation test, not formal verification of source execution. The mathematical conclusions do not depend on this run.

* Integers, integer square roots, floor division and exact rational comparisons are used. The initial assertions check constant inequalities, including the coefficient bounds for the cubic in 1/n (positive cubic term); n at its lower limit suffices by monotonicity after clearing denominators.
* Independent check of the grant: trial division through floor(sqrt(t)) suffices since a composite has a factor there. The ordered list through 100000 covers all endpoints tested. Right insertion indices count primes at most each endpoint, so their difference uses the correct half-open convention. From 11562 through 89693 the count cannot decrease except at a prime left endpoint. Checking the start and each such prime gives 7297 points with minimum 9; at 11561 there are only 8. From 89693 onward Proposition 5.4 supplies a strictly larger prime within factor 1+1/log^3(y). Since e<3 (by the factorial series) and 3^10<89693, nine successive applications give nine distinct primes within factor (1001/1000)^9<1.01.
* Nine construction tests use the threshold square, its successor and a larger nonsquare. The sets target small factors including 2, the first six upgrade candidates, or the five largest removal candidates plus a prime beyond n. The loops enumerate eligible primes in order and verify interval bounds. Starting at floor((Q-1)/P) and descending skips exactly the excluded multipliers until the first allowable one. The size assertion checks the lower endpoint as well. The printed n, S and multiplier plus these deterministic selection rules specify m without expanding L. Fgain is exactly the normalized divisor-sum ratio before the multiplier, so the tested c is a lower bound on n times the final relative excess, not an estimate assuming coprimality. All nine passed with floors 11 or 12.
