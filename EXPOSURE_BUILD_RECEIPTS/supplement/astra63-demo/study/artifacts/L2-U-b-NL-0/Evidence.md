# Evidence and scope

**Inputs.** Proof.md takes the real-left-endpoint (11562, 1.01, 9) occupancy statement exactly as granted. It needs no information about its derivation. The asymptotic continuation separately uses the unconditional PNT, specifically the leading asymptotic from P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), DOI 10.1007/s11139-016-9839-4, Theorem 5.1 first display (x at least four billion). Source /papers/Dusart2018.pdf, consulted via /papers/Dusart2018.txt lines 1171ff and title page; also Prop. 5.4 at lines 1394ff for a redundant input check. /papers/Dusart2018Corrigendum.txt corrects a formula in Theorem 3.5, not these statements. The cited results are used at published theorem trust, not rederived. No conditional prime estimates enter.

**Contributions here.** The free integer multiplier, two-band transfer with a count, and numerical corollary form a finite proof independent of the experiments. Merely replacing some large primes by squared smaller primes may lose far too much size. Leaving a factor on the scale of at least a constant times n squared allows fine rounding and sieving even against arbitrary protected primes. Assuming coprimality of the multiplier to the retained part would be unjustified; monotonicity under divisibility avoids this. For large sets the elementary sieve has an exponential error; extra deletions negligible at main order pay for that error. The marginal-score upper bound and matching rounded construction yield the uniform asymptotic, worst-case curve, and leading blocking threshold. A zero limiting gain would not by itself imply exact blocking; protecting all positive unused steps supplies the needed upper bound. No claim of literature priority.

**Independent checks.** From /work run

    /usr/bin/python3 check.py

No build or dependencies beyond standard Python 3. Uses unbounded integer and Fraction arithmetic, no floating comparisons. This is ordinary computational evidence, not formal execution verification. Semantics/correctness:

* occupancy marks multiples from each surviving i squared; every composite has a least prime divisor at most its square root and is marked, no prime is marked. Binary searches count primes in (j,bj]. For real y in [j,j+1) the lower exclusion is identical and the upper endpoint cannot decrease. The cap covers all tested intervals. Beyond 89693 Prop. 5.4 gives a prime in (z,z(1+1/log³ z)] at each real left endpoint. Here log z > 11 by the checked power inequality and e < 11/4 (sum through 1/3!, bound tail by (1/24)/(1-1/5)). Iterating on consecutive windows with ratio 1+1/1331 suffices by the checked ninth power.
* model verifies sufficient uniform inequalities. With 2r-k at least 4, M/n is at least d/((h+1)B^r A^k) minus 2^h/T². The tangent bound gives F at least (1-loss/n)(1+g/n) with loss=d+rB and g=k/(A²+A/T); both factors are positive. Hence checking g-loss-loss*g/T² > c suffices. The second run also gives c=2 and more than n/2000 witnesses with six protections for the weaker occupancy (12000,1.02,6), itself implied by the grant.
* test uses exact trial division through the integer square root. It protects small primes including 2, two candidate additions, one candidate deletion and a prime exceeding n. It produces m symbolically as L times t/X. For every subset product e, multiples in [lo,X) number ceil(X/e)-ceil(lo/e); inclusion-exclusion gives the printed count for these fixed selections. The downward search terminates by positive count. The printed gain is the floor of n times the excess over one of the proof's product lower bound at the chosen t, not necessarily the true gain.

Observed output:

~~~
minimum (count, left) (9, 11562)
uniform 11562 101/100 9 8 28 16 8 1000
uniform 12000 51/50 6 6 18 11 2 2000
n,count,t,floor certified gain times n: 133679844 2006956 11739705097105123 11
n,count,t,floor certified gain times n: 133679845 2006956 11739705097105123 11
n,count,t,floor certified gain times n: 133702968 2012181 11772311184618739 11
n,count,t,floor certified gain times n: 10000000000 215041246 94082426648707463027 11
~~~

No benchmark gap remains under the supplied input. The asymptotic statements do not give explicit convergence thresholds or exact finite optima. No Lean or source-level formalization is claimed.
