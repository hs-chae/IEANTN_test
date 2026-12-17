# Evidence and scope

**Inputs.** Proof.md uses the question's granted real-interval occupancy
statement verbatim in substance; no conditional estimates. The only
additional external theorem (for the growing version only) is Pierre
Dusart, Ramanujan J. 45 (2018), DOI 10.1007/s11139-016-9839-4,
Corollary 5.3 (5.5), p.242, transcribed from /papers/Dusart2018.txt
(catalogue edition /papers/Dusart2018.pdf). The correction in
/papers/Dusart2018Corrigendum.txt concerns Theorem 3.5, not this
statement. No results from other documents are used.

**Contributions.** Two prime windows, a surplus of denominator size
for rounding, and counting unprotected multipliers give the parameter
transfer, including an explicit multiplicity. Trading two primes near
the square root against one near n directly has a size obstruction:
their product exceeds n. Here extra removals pay for fine rounding;
simply flooring the multiplier could spoil protected valuations,
so we count coprime choices. Overlaps with the chosen trading primes
are harmless by monotonicity under divisibility, not by assuming
multiplicativity for noncoprime factors. The growing extension uses
two independent prime counts, not a heuristic density.

**Reproduce** in /work with the supplied environment:

    export LEAN_PATH=/work:$LEAN_PATH
    lean -j2 Checks.lean
    /usr/bin/python3 test.py

Lean 4.34.0-rc2 checked the reusable finite-product bound transfer
(including gain and loss inductions) and the strict scalable criterion
margin; both printed [propext, Classical.choice, Quot.sound].
Use f(p)=1/(p(p+1)), g(q)=1/(q+1), u=1-e/n and Lean A,B equal
to the paper's A/n,B/n. This gives the weak product bound, sufficient
with margin. The general strict step, arithmetic interpretation,
sieve, counts and full theorem are paper proofs, not claimed formalized.

**Independent regression tests.** No program output is required as
a premise. Python uses integer arithmetic and exact fractions; primality
is by all possible divisors through the square root. It checks the
finite occupancy minimum through 89693 at the start and all possible
drops (right endpoint arrivals only increase counts), finding 9 at
11562. The list reaches beyond every right endpoint used. It also
checks the power inequality for nine iterations of Dusart Prop. 5.4
(same edition, x≥89693, upper ratio 1+1/log³ x; log x>11).

For the three sets in test.py, take the first 36 eligible primes above
the root and last 21 through n. The exact ceiling inclusion-exclusion
count and largest usable multiplier are computed directly, followed by
the local product lower bound using actual k/R. This compressed test
does not construct the huge L. Counts in run order were
889231807002406, 402901367932436, 1905892995683683; the floors of n
times the certified relative excess were all 13. No source verification
is claimed. No unresolved mathematical step in the benchmark remains.
