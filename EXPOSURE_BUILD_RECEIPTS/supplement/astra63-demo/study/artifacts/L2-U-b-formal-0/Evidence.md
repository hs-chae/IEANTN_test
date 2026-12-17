# Evidence and reproduction

## Scope and inputs

* Proof.md is standalone given the stated prime inputs. The fixed result takes the full real-argument occupancy statement in the question as granted; it does not need any additional prime estimates. The second result uses a separate unconditional estimate for growing counts.
* Consulted /papers/catalogue.json and /papers/Dusart2018.txt (Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45, 227–251 (2018), DOI 10.1007/s11139-016-9839-4). Theorem 4.2 (text around lines 948–1000), specifically the 3.965 row for all real arguments at least 2, is used at four endpoints only in the growing result. Proposition 5.4 (around lines 1394–1403) gives a prime in (y,y(1+1/log³ y)] for y at least 89693; this is relevant to the occupancy cross-check below. Also checked the opening correction in /papers/Dusart2018Corrigendum.txt (typing errors in the auxiliary bound for psi); it does not replace the two statements used here. Published theorem trust, not a reconstruction of analytic proofs or tables. No conditional estimates, no reliance on any network of informal implications.
* Main contributions here: a two-window count-to-gain and multiplicity formula with protection overhead, the explicit seven-prime specialization (including even protection), and the growing family with protection and gain parameter both of order sqrt(n)/log n. No priority claim.

## Checks

From /work run:

    /usr/bin/python3 check.py

Standard Python 3.10, no optimization flags, no packages or build step. The script uses integer operations and Fraction (decimal strings interpreted exactly), isqrt = floor square root. No test result is needed for the universal proof. This is a reproducible arithmetic and construction test, not formal verification of Python or a Lean development.

* constants() tests numerical margins, including the fixed power comparisons and multiplicity bound after division by n² at its worst endpoint.
* occupancy() sieves 0 through 100000. It removes multiples starting at d² for 2 through 316, exactly covering composites by their least prime factor. The two right bisections count primes at most the respective endpoints by index; the maximum right endpoint is below 100000. Testing integers 11562 through 89692 suffices below 89693: rounding y down keeps the same excluded primes on the left and can only shrink the right endpoint. Above and including 89693, log y > 11 and nine successive applications of Prop. 5.4 give nine strictly increasing primes within the allowed ratio, by the power comparison checked at the end. This is a redundant check of the granted input.
* witness(n,S) returns lists of primes and an integer a; interpret them as m = L times a times the product of the first list divided by the product of the second. Input S is a set of at most seven primes, not validated. The ranges scan exactly the proof windows (floor of a square root divided by 1000 with integer division equals floor after division). Trial division is exhaustive through the square root. The search starts at the largest integer strictly below Q/P, and decrements until all residues are nonzero. The proof guarantees termination above the required lower endpoint. verify checks the exponent-one conditions, avoidance and size and evaluates the exact rational lower bound from F(D)/F(L), without forming L. Output columns: n, number protected, decrement count, floor of the certified lower bound for n times the relative sigma improvement.
* Observed: constant checks passed; minimum sieved occupancy 9, first at 11562. All 20 witness checks passed (threshold, next integer, twice threshold minus one, and a billion; each with empty protection, seven smallest primes, seven initial selections in either window, and a mixed set including a prime above n). These samples do not certify optimality.

## Objections and limits

A near-equal swap alone would need much finer size control than percent-scale occupancy supplies. Reserving four net powers of n before rounding overcomes this. Multiplicativity alone would not justify inserting a possibly overlapping multiplier; divisor inclusion for the normalized sum repairs this. Avoiding protected primes in the two windows alone would also be insufficient: the multiplier must avoid them too, hence the interval count with endpoint error. No unresolved benchmark cases. Neither the constants nor the maximum possible protection size are asserted sharp.
