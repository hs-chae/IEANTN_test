# Evidence and scope

* Proof.md gives the proof. The benchmark uses the assigned unconditional
  statement: seven primes in (y,1.01y] for every real y >= 9968.
  The underlying sieve and Dusart Prop. 5.4 join are not needed separately
  or claimed reverified. The growing-block result also proves the benchmark
  independently of this input.
* External estimate: /papers/Dusart2018.txt (PDF counterpart
  /papers/Dusart2018.pdf, DOI 10.1007/s11139-016-9839-4), Corollary 5.3,
  (5.5), both bounds with domains transcribed in the proof. Used for explicit
  counts and to deduce the asymptotic for pi. The correction in
  /papers/Dusart2018Corrigendum.txt concerns Theorem 3.5. No conjectural
  prime estimates or conditional statements used.
* Context only: /network/IEANTN/Nodes/Lcm/v1/Conclusions.lean documents
  a related non-high-abundance result and the two prime scales. No formal
  statement imported. Contributions here include the protected multiplier
  transfer with multiplicity, explicit growing blocks, and the matching
  marginal-price bound and protection profile. No priority claim.
* Pitfalls: directing a product swap alone does not control loss in size.
  Reserve a large quotient for rounding. Rounding freely could change a
  protected exponent; count by inclusion-exclusion instead. The multiplier
  may overlap other primes, so monotonicity under divisibility replaces
  any assertion of multiplicativity there.
* Reproduce: cd /work && /usr/bin/python3 test.py (no optimization).
  Ordinary Python 3 integer and Fraction arithmetic. Three assertion tests
  passed: threshold with exclusions on both scales and above n; threshold
  plus one protecting 2,3,5,7; and n=40000 squared with six blocks and all
  24 primes below 90 protected. Trial division through integer square root
  determines primality. The lists take eligible primes in ascending and
  descending order respectively. lo and hi are the inclusive integer limits
  on t. The recursion counts multiples of m avoiding remaining primes by
  subtracting those also divisible by the next distinct prime. Printed
  N counts multipliers; t specifies the witness via the proof; floor gain*n
  means floor of n times the excess over one of the rational product lower
  bound using actual m/L. Assertions check both size and strict improvement
  as well as multiplicity. No need to build L. These are illustrative
  tests only, not source verification, formal proof or a finite premise.
* No open step for the benchmark. The profile is additive at its stated
  scale; it does not determine the next order when its coefficient vanishes.
