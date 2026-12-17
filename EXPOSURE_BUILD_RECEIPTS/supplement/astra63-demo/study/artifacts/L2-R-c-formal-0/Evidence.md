# Evidence and scope

* Proof.md is the standalone argument. Input for the finite application:
  the assigned unconditional statement for **every real** y >= 11562,
  at least nine primes in (y,101y/100]. The proof takes it as granted,
  not a consequence of the sample tests. Its indicated analytic source
  matches /papers/Dusart2018.txt, Proposition 5.4 (x >= 89693).
* The only further paper result used, for the asymptotic extension,
  is Theorem 5.1 in that same published edition, DOI
  10.1007/s11139-016-9839-4, first formula, x >= 4 times 10^9.
  This controls counts even in relative widths 1/log^2 x at the
  large rounding argument. /papers/Dusart2018Corrigendum.txt addresses
  typing errors in Theorem 3.5, not a replacement statement of 5.1.
  Neither the extension nor the benchmark uses RH.
* Contributions here: the two prime groups with an integer rounding
  interval and protection by inclusion-exclusion, parameter transfer,
  explicit multiplicities and sensitivity example, and the matching
  asymptotic upper and lower estimates including worst-case protection.
  No priority claim. Simply inserting two primes above sqrt(n) for
  each prime deleted at most n fails the size constraint. Extra deletions
  leave room for a multiplier. Requiring that multiplier to be coprime
  to the LCM would be unnecessarily restrictive: normalized divisor
  sums are monotone under divisibility. For growing protection budgets
  the exponential inclusion-exclusion error can be prohibitive; the
  asymptotic proof uses prime multipliers with a larger rounding range.

## Reproduce

    cd /work
    /usr/bin/python3 check.py

No build or dependencies beyond standard Python 3 with math.isqrt and
math.prod. Ordinary computational checks, not formal verification.
All comparisons use integers or exact fractions. The first two blocks
check sufficient constant inequalities at the smallest x or n (larger
values only relax them). The sieve removes multiples from each prime
square through 101000: every composite has a prime factor at most its
square root. Binary searches count primes through the floored right
endpoint minus primes through the left endpoint. Between successive
left-endpoint primes the count cannot decrease, so testing T and all
subsequent primes through 100000 covers the finite real interval.

The four construction tests use trial division through the square root
from this same prime list. They encode m by the lists defining P and Q
and the multiplier d rather than expanding L. They protect the first six
candidate insertions or deletions at threshold, force d divisible by a
deleted prime with small primes protected including 2 just above threshold,
and include a protected prime larger than n. Starting just below Q/P
on the specified step lattice and descending skips multiples of protected
primes; the step is coprime to their product so this terminates. Assertions
check the window and the exact lower bound from m/L and the normalized
factors before multiplication by d. The reported integer is the floor
of n times (that lower bound minus one), not necessarily the actual gain.

Run passed both constant checks and finite occupancy; floors in test
order: 37, 38, 38, 38. Tests do not certify the universal quantifiers;
those follow from the mathematical proof. No optimal finite constant
is claimed, and the asymptotic result does not settle the sign when
its leading correction vanishes.
