# Evidence and reproduction

The finite theorem takes exactly the question's granted real-interval
occupancy as input. It does not depend on RH or on the optional library.
Source of inspiration: /network/Solutions/Lcm.v2/LcmDev.lean
(Criterion, definitions of m and M, normalized sigma strategy; credits
in that source). No Lean result is imported or assumed. The old triple
trade with a factor 4 and direct flooring does not guarantee protected
valuations: even if the named primes avoid S, the quotient multiplier
can hit S. Here unequal block sizes generate ample rounding space,
inclusion-exclusion counts safe integers and a half-open interval
ensures strict size. The block test, quantitative applications, and
priced optimum with growing-set rounding, minimax and cube refinement
are contributions of this solution; no priority claim.

Sources in /papers (editions per catalogue.json):
* Dusart2018.txt, (5.1), pp. 239–240, for the classical unconditional
prime count with exponential square-root-log remainder. Prop. 5.4
is used only for corroborating occupancy. Dusart2018Corrigendum.txt
concerns Theorem 3.5, not these statements.
* Johnston2109.02249v2.txt, introduction (1.1), quoting Schoenfeld
1976 Cor. 1 under full RH; see also §2 on endpoint normalization.
No extrapolation of a finite verification. RH buys precision in both
the supply of large primes and the square and cube prime sums.
Dropping the cube terms is justified for the unconditional error but
would not be justified at the finer integral precision.

## Check

In /work run (assertions enabled):

    /usr/bin/python3 check.py

No dependencies beyond standard Python. Ordinary execution trust,
not source-first verification or a Lean build. Integers and Fraction
are exact; floats are for display only. First assertions verify the
block inequalities and multiplicity margin (G about 152.742031 and
D about 112.638232). Independently, the sieve marks composites from
each prime's square through 100000; every composite has a prime divisor
at most its square root. The moving index gives the ninth prime
strictly after each integer k. For k <= y < k+1 the left exclusion
is identical and the right endpoint only increases. Minimum slack
101k minus 100 times that prime was 62 at k=11562. For y >= 89693,
log y > 11 by the exponential series check, and nine iterations
of Prop. 5.4 at successive primes give distinct primes with overall
factor at most (1+1/1331)^9 < 1.01.

Finally 16 trials use exact block endpoints for four square arguments
and protections targeting either pool, small primes including 2,
or a mixture. Trial division uses the complete sieved list up to the
needed square root. The final assertion evaluates a lower bound on
the actual ratio via the known local changes, ignoring any extra
normalized gain from u; no expansion of L needed. All passed; smallest
displayed scaled lower gain about 42.988 at 11563 squared with the
first six small-pool candidates protected. Tests supplement, not
replace, the uniform proof. No finite benchmark gap remains. The
asymptotic error constants are not made effective here, nor is 40
claimed best uniformly down to the threshold.
