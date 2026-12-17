# Evidence and scope

* Proof.md is the standalone proof. Its first result uses just the supplied nine-prime occupancy theorem (all real left endpoints at least 11562, open left, closed right), accepted as given, not inferred from sample tests. No external estimate is needed there.
* The last extension separately uses Dusart, DOI 10.1007/s11139-016-9839-4, Cor. 5.2 (5.3), checked in /papers/Dusart2018.txt, printed p. 241 (catalogue /papers/catalogue.json). The lower estimate starts at 599 and the upper holds above 1. Both uses are at least 11562. The supplied /papers/Dusart2018Corrigendum.txt addresses Thm 3.5. Only unconditional estimates are used.
* Background: /network/GUIDE.md, /network/conclusions.json Lcm.v2 and /network/Solutions/Lcm.v2/LcmDev.lean (T. Tao, header, Criterion and declaration list including Criterion.m, Criterion.r and the σnorm comparison) informed the exchange method. That criterion uses triples, a factor 4 and a floor. No correctness dependency on those sources or any conditional nodes. The proof here derives everything about the exchange directly.
* Contributions here: asymmetric exchange with a free size window, protected multiplier sieve and explicit parameter/count formula; ninefold interval aggregation; growing protection/gain and exponential-in-sqrt(n) multiplicity. With equal numbers of promoted and removed primes, the coarse bounds on those primes alone cannot give positive C. The extra factor 4 can conflict with protection of 2, and rounding down once may introduce protected factors. Taking more promotions than removals but fewer than twice as many leaves both a net gain and a large choice of multipliers. No coprimality with unprotected primes is required: claiming multiplicativity with the multiplier would be unjustified, whereas divisibility monotonicity suffices.

## Reproduction

In /work with supplied Lean 4.34.0-rc2 and Mathlib on the default path:

    export LEAN_PATH="/work:${LEAN_PATH}"
    lean -j2 Gain.lean
    /usr/bin/python3 test.py

Gain.lean checks the reusable analytic comparison exchangeGain. Use the selected real prime sets, D=R²+R/x+1/n, B=R, w=1-d/n, G=d/w, Y=σ(m)/σ(L); the strict input follows by size and normalized divisor sum monotonicity. No positivity of C needed for this lemma. Reported axioms: [propext, Classical.choice, Quot.sound]. Check.lean just queries supporting declarations. This is partial formalization: the arithmetic construction, counting, applications and prime estimates are on paper.

test.py checks endpoint rational inequalities, then constructs implicit m via P,Q,u (without materializing L), taking the first 81 primes upwards above sqrt(n) and downwards from n, filtering and truncating. Trial division through integer square root is exact since any composite has a factor there. Python integers, // on positive arguments, gcd and Fraction implement exact arithmetic. The largest integer strictly below B/A for positive integral products A=P,B=Q is (B-1)//A. Descend from there until coprime to the protected product. The test checks the size window and computes w=Au/B times the exact normalized exchange ratio before u, a lower bound for σ(m)/σ(L). It also counts coprime choices in the top 10000 after checking the bottom endpoint. No optimization flag (assertions required).

Observed in order, for small-prime protection {2,3,5,7,11,13} then mixed protection (3,5, first and last of the lower 81, largest upper prime, 2147483647):

    n          skipped   floor scaled lower gain   valid of 10000
    133679844     2                29                   1920
                  0                29                   5332
    133679845     2                29                   1920
                  0                29                   5332
    1000000007    2                32                   1918
                  0                32                   5334

These are supplemental tests, not source-first verification or assumptions of the proof. No benchmark cases remain open; constants have not been optimized.
