# Sharp prime-cover bounds for the IEANTN finite interval

For every real 3273 ≤ x < 89693 the witness must be prime and satisfy x < p < x+x/125.
Among all finite witness pools, **454 primes are necessary and sufficient**. If certifying a
prime costs one negative trial for each prime divisor candidate up to its square root, the
**minimum sum of these costs is 15,213**. The original machine returns a cardinality-optimal
pool. Its own 454 words need exactly 15,244 candidate/divisor pairs for the sparse verifier.
The alternative explicitly checked pool saves 31. Its last prime is 89,753. It is a separate
arithmetic certificate; the program's last returned prime is 90,281.

To obtain the lower bound, take the alternative primes in increasing order and append
90,410. For each prime a and next boundary b, use the real test point x=125b/126. It lies in
the required domain, so every covering pool must supply a prime q with 125b/126 < q < b.
The checker verifies that each integer strictly above 125b/126 and strictly below a has a
proper divisor. Thus a ≤ q < b. The 454 bands [a,b) are pairwise disjoint. Every admissible
pool supplies at least 454 distinct witnesses, each no smaller than the corresponding a.
The 3,362 integers excluded across all bands have explicit bounded divisor checks. Summing the
monotone trial costs gives 15,213 as a universal lower bound and the exhibited pool attains
it. The end cuts are 415375/126 and 11301250/126. The weight of p counts the primes at most √p.

WeightedCover.lean checks the new pool's primality, strict real cover, 454 distinct words
and 15,213 distinct pairs. WeightedMinimum.lean proves global optimality by the disjoint
rational windows. MinimumCover.lean applies the unrestricted cardinality bound to the
original first-return readbacks. WeightedHistorical.lean uses the separate alternative
certificate to reproduce the historical divisor-sum inequality for n ≥ 10,712,529, with
Dusart 2018 Proposition 5.4 as its analytic hypothesis.

The same 454 disjoint windows prove a stronger result. Every nondecreasing natural-valued
per-prime cost is minimized by the same backward pool. For example the minimum sum of
witness values is 11,341,360; the sum of the original returned primes is 11,407,312.
MonotoneCosts.lean proves this comparison. MachineComparison.lean proves on one authenticated
first-return trace that the original pool has minimum global cardinality and its verifier
cost exceeds the other pool's globally minimal cost by exactly 31. All 15,244 required
pairs for the original pool occur on this very trace.

The independent Python forward weighted shortest-path search and backward selection found
the same optimum. All mathematical endpoint claims above are Lean proofs, independent of
the Python run. The original working snapshot is deed0ba4d34b74e781be743115322325306ad73c.
Auditor: independent Codex trace_review. The published project ledger remains 33/1170 with
all nine mandatory ISA gates open. The new pool has an arithmetic certificate. The machine readback theorem applies to
the original pool.
