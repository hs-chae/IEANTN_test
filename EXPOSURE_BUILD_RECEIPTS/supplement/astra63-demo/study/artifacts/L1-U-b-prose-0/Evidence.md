# Evidence and scope

- Fixed case: the only prime distribution input is the granted statement
  “at least seven primes in (y,1.01y] for every real y >= 9968.”
  Both starting points meet that real threshold. The stated provenance
  (sieve and Dusart Prop. 5.4) is not needed separately or re-certified.
- Growing case: /papers/Dusart2018.txt, lines 948–999, edition
  /papers/Dusart2018.pdf, DOI 10.1007/s11139-016-9839-4,
  Theorem 4.2, second block, first column (3,20.83,2).
  Used only on real arguments >=9968 to get relative error below .029
  for theta. This is a published unconditional estimate. The accompanying
  /papers/Dusart2018Corrigendum.txt discusses typing errors in the formula
  for reproducing Table 1, not a changed theta bound. No hypothesis
  on zeros is imposed. This extension is independent of the fixed-case
  occupancy proof.
- The least-common-multiples section of /network/GUIDE.md supplies
  background: triples, rounding a quotient, and monotonicity of normalized
  divisor sums. No theorem from that exposition is required; all local
  algebra is proved here. The unequal band counts, protection by
  inclusion-exclusion with a multiplicity budget, and explicit growing
  parameters are the contributions of this solution; no priority claim.
- Pitfalls: arbitrary small primes do not uniformly give a gain near
  1/n each: with exponent e the added term is p^(-e-1), not p^(-e).
  The chosen lower band enforces e=1 and controls p squared. A forced
  extra power of two could violate protection; none is required here.
  Avoiding protected primes only in the two bands would still leave
  the rounding multiplier uncontrolled. Counting a whole open interval
  handles that issue and excludes equality even at integral endpoints.

## Reproduction

From /work run (assertions enabled):

    /usr/bin/python3 verify.py

No dependencies beyond the standard library. Execution passed. The first
part checks rational margins including the powers for interval fitting and
the endpoint estimates for monotone bounds. The second tests three compact
witnesses. For the given b it takes the first 10b and 6b unprotected primes
strictly above sqrt(n) and .92n respectively. Trial division through integer
square root suffices since a composite has a factor in that range; tested
endpoints check the finite lists lie in the bands. Integer floors give the
least and greatest admissible integers before protection. Alternating over
all subsets counts admissible u exactly by differences of floors for each
subset product. The loop takes the greatest such u. Thus the lists
(deterministically regenerated) and printed u encode m = L P u / Q
without expanding L. The output gain_floor rounds down n times the
certified relative gain lower bound using the exact local ratios, ignoring
possible additional benefit from u.

Results (n, b, gain_floor):

    99361024   8  22
    99361025   8  22
    400000031 15  41

The first protects 3,5,7,11 and gave count
2739384127872405445524182538261518314002575231769447.
The second protects the first eight primes. The third blocks the first
four primes in each band as well as 2,3 and 1000000007 (>n).
Each count squared exceeded n^b. These are ordinary exact computational
tests, not formal source verification. No computation is required for the
general proof. No benchmark case remains open; optimal constants or
maximal protection are not established.
