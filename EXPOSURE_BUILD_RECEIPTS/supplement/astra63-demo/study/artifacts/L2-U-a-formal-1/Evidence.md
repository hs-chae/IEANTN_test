# Evidence and provenance

## Inputs

* The occupancy statement in the question, **all real** y >= 11562,
  (y,1.01y] with at least 9 distinct primes, is used as granted, not
  re-certified. In particular there is no inference of a nine-prime count
  from just one application of a one-prime gap bound.
* /network/IEANTN/Nodes/Lcm/v1/Conclusions.lean (the statement
  lcmUpto_not_highlyAbundant and attribution of the basic exchange to Tao)
  and /network/Solutions/Lcm.v1/LcmDev.lean (notably Criterion, Criterion.m,
  Criterion.r and Criterion.σnorm_M_ge_σnorm_L'_mul) provided the
  normalized sigma exchange and quotient rounding precedent. No Lean result
  is assumed. In particular the analytic hypothesis at lines 580ff of
  that solution is not used. The later box growth alias in
  /network/IEANTN/Nodes/Lcm/v6/Conclusions.lean was not used.
* For the **asymptotic extension only**, /papers/Dusart2018.txt,
  Cor. 5.2 (5.3), lines 1291–1315, from the 2018 Ramanujan Journal
  article DOI 10.1007/s11139-016-9839-4, supplies the ordinary
  unconditional prime number theorem by squeezing with relative factors
  1+1/log y and 1+1.2762/log y. The supplied
  /papers/Dusart2018Corrigendum.txt concerns Theorem 3.5.
  Prop. 5.4 (lines 1394ff of the article text) is background to the
  assigned input, not a separate premise. No zero hypothesis is used.

## Contributions and checks

The block-index bounds permit different numbers of additions and removals,
and give simultaneous control of normalized gain and rounding interval.
Merely avoiding S in the exchange primes would fail to protect against
the quotient having a forbidden divisor. A whole interval of multipliers
plus inclusion-exclusion repairs that, with enough slack to avoid even
2 and to give multiplicity. No independent-gain assumption for repeated
prime factors of the multiplier is needed: the proof uses monotonicity.
For growing S, the extra (C+2)H in the log budget pays for this sieve,
while charging marginal prime powers gives a matching upper estimate.
The profile and explicit transfer estimates are derived here; no claim
of literature priority.

Build/run (no packages or build step):
    
    cd /work
    /usr/bin/python3 check.py

The program uses exact integers and Fraction, no floats. The first
part implements the displayed rational loop; the floors printed were
177290348, 137230780 and 19525967661964160701. Only the inequalities
of this part are needed, and can be checked independently as in Proof.md.

The second part tests four n and five protected sets per n, including
blocking an entire selected first row of nine, small primes including
2, and a mixed odd case. It uses floor endpoints (isqrt of floor
equals floor of square root), testing divisors through the square root
since any composite has such a divisor. It takes nine per block before
exclusions; the index proof applies unchanged to these restricted lists.
It searches down from the greatest integer strictly below Q/P. Each
test checks protection of the factors, size, and the exact integer
cross-product comparison for (Pt/Q) times the normalized local factors
before multiplying by t. This lower bound need not factor t or build L.
All 20 passed. Columns after the first output line are n, zero-based
case, steps down, and floor of n times the lower bound's excess over 1;
the last column ranged from 43 to 48. These tests are not an exhaustive
proof. No source-level formal verification or Lean check is claimed.

No benchmark gap remains under the grant. The numerical parameters are
not claimed optimal. The asymptotic result does not determine the next
order or sign in the worst case once its leading constant vanishes.
