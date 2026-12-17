# Evidence and scope

## Inputs and source record

* The problem grants the real-variable occupancy theorem for
  $y\ge11562$, with right endpoint $101y/100$ included and nine distinct
  primes. This is the sole external mathematical input. I used it as
  supplied, not a deduction here from a sieve or from Dusart (2018),
  Proposition 5.4. Those are the stated provenance, not additional
  assumptions or results independently checked here.
* For orientation I consulted /network/GUIDE.md, the Lcm entries of
  /network/conclusions.json, /network/IEANTN/Nodes/Lcm/v2/Conclusions.lean
  (the statement lcmUpto_not_highlyAbundant_of_primeGap and commentary),
  and the first 100 lines of /network/Solutions/Lcm.v2/LcmDev.lean
  (especially Criterion and the normalized sigma definition). The
  comparison with three primes at each scale and the factor
  $1+1/(p(p+1))$ are precedents for the exchange. No theorem or proof
  status from that material is needed. The catalogue header in
  /papers/catalogue.json was inspected, no paper theorem imported.
* Contributions here: block selection with a deletion allowance,
  asymmetric exchange sizes, a short interval of multipliers sieved
  only against the protected set, explicit transfer bounds for excess
  and multiplicity, simultaneous divisor counts and the extension to
  arbitrary background exponents outside the bands. No priority claim.

## Checks

From /work run

    /usr/bin/python3 check.py > rerun.txt && diff -u results.txt rerun.txt

No build, network or third-party package required. The script uses unbounded
integers and fractions with positive denominators; // is floor division.
It rejects disabled assertions. The verify function expects integer
counts and threshold, rational r and delta (Fraction), and integer or
rational target bounds; it checks the transfer inequalities, not prime
occupancy. The extra assertions for the two rows check the proof's
rounded enclosures and shortcuts. The floors of 1000C are 33915 and 520.
A changed-input regression uses eight primes, ratio 1.011 and threshold
12000 (implied by the given input); with t=1, a=13, b=23, delta=1/2
it certifies h=8, j=6, c=20, u=10.

At n=11562 squared, for each main row the program takes the first nine
primes in ascending order per band by trial division through the integer
square root (every composite has a divisor in this range). The floor
endpoints implement the half-open convention exactly. Cases 0 and 1
protect the entire initial t bands of respectively the large and small
lists. Case 2 protects the first eight primes and 2147483647, beyond n.
The program searches downward from ceil(R)-1, checking the interval and
coprimality. In results.txt each z specifies the witness M z/R via those
deterministic lists. The scaled excess reported before flooring is
n times the difference from one of the exact lower bound
$(z/R)f(A)/f(M)$, computed from the exchanged factors, not an estimate
from floating point or a claim to have factored z. Its floors were
39, 37, 41 and 22, 10, 30. These tests illustrate the construction;
the proof handles all n and all protected sets without extrapolation.

## Objections and limits

A forced extra power of two would not handle protected 2. Also, merely
rounding R down can spoil any protected valuation and can give equality
at an integral endpoint. The larger exchange creates room for inclusion-
exclusion with a strict upper endpoint. A multiplier can restore a
deleted prime, so counting different exchange sets as different answers
would require a collision argument. Only distinct multipliers for one
fixed exchange are counted. For the 108-prime row a uniform worst-band
gain/loss bound is too crude; summing by retained blocks avoids that loss.

This is a mathematical proof with reproducible ordinary computation,
not a formal verification of Python, its runtime or the theorem.
No benchmark case remains open under the granted input. Optimality of
the protection and excess bounds is not addressed.
