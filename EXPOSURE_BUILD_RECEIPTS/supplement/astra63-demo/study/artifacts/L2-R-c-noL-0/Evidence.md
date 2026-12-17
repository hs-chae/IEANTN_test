# Evidence and scope

* The finite theorem uses the question's exact granted real-window occupancy
  statement (9, 101/100, 11562), not a reconstruction of the sieve or an
  inference from a one-prime statement. No RH input anywhere.
* Context and credit: /network/IEANTN/Nodes/Lcm/v1/Conclusions.lean and
  /network/IEANTN/Nodes/Lcm/v2/Conclusions.lean, in particular the notes
  around lcmUpto_not_highlyAbundant and its of_primeGap variant, attribute
  the two-scale prime exchange to T. Tao. These are statement files, not
  proofs used here. I used that broad idea, not their numerical description:
  three primes near n have product far too large relative to three near
  sqrt(n) to deduce the sigma comparison directly.
* Asymptotic section only: /papers/Dusart2018.txt, Theorem 4.2, k=1,
  eta=1.2323, threshold 2 (DOI 10.1007/s11139-016-9839-4).
  /papers/Dusart2018Corrigendum.txt addresses Theorem 3.5, not a
  replacement statement for this row. Proposition 5.4 was inspected for
  context only.
* Contributions here: quantitative block bounds with deletion allowance,
  a variable multiplier restricted by inclusion-exclusion (plain rounding
  can introduce protected factors), interval multiplicities, and a matching
  asymptotic bound by charging log size at a fixed rate and exchanging
  against primes near n. No claim of literature priority.

## Reproduce

    cd /work
    /usr/bin/python3 check.py

No packages or build. Run with assertions enabled. Exact integer and
Fraction arithmetic checks the two rational rows of Proof.md and the
count comparisons at 10^8 (ratios only grow). Output G lower bounds in
millionths: 4414844, 524587. Then it tests the actual construction at
11562 squared and one below 11563 squared, with 6 and 81 protected
primes including candidates on both sides. Trial division through the
integer square root suffices since a composite has a factor in that range.
The two ordered searches skip protected primes and check separation.
Descending from ceil(X)-1 finds the largest admissible multiplier; the
assertions check the location and the exact lower bound (t/X) F(A)/F(L)
without materializing L. Coefficient floors for this bound were 66 and
64 respectively at both n. These are examples, not universal certificates.
This is ordinary reproducible computation, not source verification or
Lean formalization. The universal argument and constants stand independently.
The asymptotic result does not decide the next order when the leading
term vanishes; finite constants were not optimized.
