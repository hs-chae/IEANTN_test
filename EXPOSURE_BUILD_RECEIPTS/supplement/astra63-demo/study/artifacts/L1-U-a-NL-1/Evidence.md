# Evidence and scope

Proof.md contains the transfer theorem, numerical specialization and a
matching asymptotic upper and lower bound. The contributions here are
the surplus-deletion construction with protected rounding, quantitative
count and constants, and the marginal-cost protection profile. No
literature priority claim is intended.

## Inputs

* The supplied occupancy result, for every real y >= 9968, at least
  seven primes in (y,1.01y], is used exactly as given. No other
  prime estimate is needed in the finite theorem.
* For the separate sharp asymptotic result only the prime number theorem
  is needed. See /papers/Dusart2018.txt, Corollary 5.2 (5.3) of the
  published paper, DOI 10.1007/s11139-016-9839-4, paired with
  /papers/Dusart2018.pdf in /papers/catalogue.json. The optional input
  cross-check uses its Proposition 5.4 for real x >= 89693, upper
  multiplier 1+1/log³ x. Both results are unconditional.
  /papers/Dusart2018Corrigendum.txt corrects Theorem 3.5, not
  these statements. No hypothesis about zeros is imposed.

## Checks

From /work run `python3 check.py > checks.txt` (tested Python 3.10.12,
standard library only, assertions enabled). Integer and Fraction arithmetic;
no floating point or probabilistic primality. Ordinary execution evidence,
not formal verification.

* The sieve strikes multiples from each prime square, hence exactly
  composites by the least-prime-factor criterion. Through y=89693
  all relevant upper ends lie within the sieve. Between consecutive
  prime lower cutoffs the count cannot decrease, so checking the initial
  point and primes suffices even for real y. Minimum 7, first at 9968.
  Beyond this, log y > 11 by the exponential series (tail from 1/4!
  bounded by a geometric series of ratio 1/5). Seven successive
  applications of Proposition 5.4 fit inside factor 1.01 by the checked
  rational inequality.
* certificate uses d=1/2, b-r/2=2. Replacing G by its value at
  N=9968² and combining the losses first gives the printed lower
  bound on C after rounding down; the count divided by n has its
  lower bound smallest at N. In addition to the proof constants,
  even K=4 at unchanged width and threshold gives c=6 and more
  than n/1000 witnesses for h=4 using (8,5,28,16).
* Sixteen sample constructions exercise boundaries, deletion or
  promotion conflicts, small primes including 2 and a large protected
  prime. Trial division uses a complete list through the required
  square roots. Output encodes m=kM by n, protection slice offset
  and k with deterministic prime choices in sample. The floor of
  the certified lower bound on n times relative gain ranges from
  14 to 16, using the exact F ratio before multiplication by k.

## Pitfalls and limits

Two promotions per deletion alone overshoot size. Requiring a prime
to finish the approximation would demand unjustified small gaps;
instead extra deletions allow rounding by arbitrary integers avoiding S.
They need not be coprime to M: ordinary multiplicativity would not
justify that step, but divisibility monotonicity does. For growing S,
fixed surplus need not cover the inclusion-exclusion error; the
asymptotic construction pays explicitly for it. The zero part of the
profile leaves lower-order gains unresolved. No benchmark gap remains.
