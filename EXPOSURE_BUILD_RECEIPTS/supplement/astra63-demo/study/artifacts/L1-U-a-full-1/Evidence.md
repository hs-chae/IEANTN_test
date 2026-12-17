# Evidence and scope

Proof.md is the standalone proof. The sole prime input is the problem's
granted assertion for **all real** y >= 9968 with open left endpoint,
closed right endpoint and parameters (7,101/100). Neither the attributed
sieve nor Dusart was needed separately or reverified. No conditional
result used.

Background credit: /network/GUIDE.md and the Lcm navigation index
identified /network/Solutions/Lcm.v2/LcmDev.lean (header credits
Terence Tao and IEANTN contributors). Its Criterion, displayed
comparison and construction declarations (notably Criterion.m,
Criterion.r and Criterion.prod_q_eq) motivated exchanging two triples,
boosting 2 by a factor 4 and rounding down. No library theorem or code
is imported into the mathematical proof; we rederive the comparison.
Plain rounding can insert a protected prime; merely choosing the triples
outside S does not repair that. Here the new steps are bounded
block sieving with quantitative rounding loss, general boost and
occupancy parameters, and a second sieve on both pools to make
valuation changes decodable (unrestricted multipliers could cancel
a removed prime). The divergent reciprocal sum gives the further
uniform arbitrary fixed gain/protection result. The thresholds there
are effective but not optimized.

## Reproduction

From /work in the supplied environment:

    LEAN_PATH=/work:$LEAN_PATH lean -j2 Stability.lean
    /usr/bin/python3 test.py

Lean 4.34.0-rc2 with supplied Mathlib: successful. Each of block,
transfer_end and benchmark reports exactly propext, Classical.choice,
Quot.sound via #print axioms. Check.lean is only a scratch API query.
block uses offsets in [0,d), any natural start a and any bounds
k(p) with d <= k(p)*p. It proves the sieve by injection into quotient
buckets and the union bound. transfer_end is the real strict comparison
with t=T², E=3R, r=m/L and f the normalized divisor-sum ratio;
benchmark checks both final coefficient inequalities for powers of two
by rational normalization. These are partial formalizations, not
a formal proof of the construction, its arithmetic factors or its
instantiation from occupancy.

Python test: no optimization flags (assertions required). At n=99361024
first seven primes in each window are found by trial division: factors
are stripped in increasing order until the remainder has no possible
divisor up to its square root. The program enumerates triples and the
last d multipliers below the strict cutoff, stopping at target count.
Exact fractions m/L certify distinctness and size. Counter entries give
signed exponent changes, including subtractions; only affected prime
powers need comparing because all other geometric sums cancel.
The script checks the exact sigma inequality, integrality by nonnegative
final exponents and protection. It passed with counts 1 and 245
respectively for each of: first four odd primes; first four lower pool
primes; first four upper pool primes; and {3,9973,98377337,1000000007}.
These are ordinary computational tests only, not source verification
or premises of the universal proof. No benchmark gap remains.
