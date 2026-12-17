# Scope and reproduction

* Proof.md uses the assigned unconditional theorem for **real** y >= 9968
  (seven distinct primes in (y,1.01y]) as given. The provenance supplied
  is finite sieving and Dusart 2018, Prop. 5.4; no separate inference from
  that paper is required. Consulted /papers/catalogue.json and excerpts
  of /papers/Dusart2018.txt and /papers/Dusart2018Corrigendum.txt for
  background only.
* Only the asymptotic extension invokes the unconditional prime number
  theorem (Selberg 1949, cited in Proof.md), only its main term, with no
  shrinking interval estimate. No conditional estimates used.
* Contributions here: the protected integer multiplier exchange, parameter
  and count bounds, explicit applications, and matching first-order
  upper/lower estimates including worst protection. No priority claim.
  A direct exchange without the multiplier risks losing too much size;
  extra removals instead create rounding room. Ordinary rounding can
  change protected valuations: inclusion-exclusion addresses this even
  for growing budgets, where the multiplier interval must beat the
  exponential error. Multipliers can reintroduce removed primes, so the
  normalized divisor sum comparison is a lower bound, not an equality.

Run from /work: **/usr/bin/python3 test.py** (no optimization flags,
standard library, no build). Successful run:

1. Trial division through integer square roots, then two monotone
   indices counting primes > a and <= 101a/100 by prefix differences,
   gave minimum 7 first at 9968 for integer a through 100000 inclusive.
   The primes counted at floor(y) remain valid at y by integrality.
   This checks just the finite range independently.
2. Exact rational substitution gave floors of 100 times C and of
   pre-ceiling count divided by N of (1577,101), with strict endpoints
   checked, and (1289,3) for a changed input: pair successive occupancy
   intervals and retain only 12 primes per pair, use i=6,j=4,H=6,
   otherwise unchanged. Thus even six protections allow c=12 and
   at least 3n witnesses by monotonicity of the normalized count.
3. At 99361024, 100000001 and 1000000000, protected respectively
   in separate tests the first four primes above sqrt(n), last four
   through n, or {2,3,5,2147483647}. The script selects nearest available
   exchange primes, checks bands and tests the ten largest allowed
   multipliers below V/U (removed product over added product) per case.
   It represents m implicitly by t=m/L and checks tR where R is exactly
   F(L/D)/F(L) from the exchange lemma. All 90 passed; floors of
   n(tR-1) for the tenth were (25,25,25), (25,26,26), (28,28,28).

Ordinary computational checks, not formal verification. Benchmark
resolved; no optimal finite constant or lower-order sign at vanishing
asymptotic coefficient claimed.
