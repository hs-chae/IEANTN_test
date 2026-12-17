# Evidence and reproduction

## Inputs and scope

* The benchmark proof uses only the question's grant: every real y >= 11562 has at least nine distinct primes in (y,101y/100]. The indicated sieve and Dusart Proposition 5.4 provenance is not a separate dependency; I did not reverify the grant.
* For the growing and asymptotic results only: /papers/catalogue.json, /papers/Dusart2018.txt (title page and Corollary 5.2, equation (5.3), p. 241; DOI 10.1007/s11139-016-9839-4). I use the published unconditional two-sided pi estimate restricted to arguments >=599, stated explicitly in Proof.md. /papers/Dusart2018Corrigendum.txt corrects typography in Theorem 3.5, not that statement. No conjectural estimates used. No other paper contributes a lemma.

## Contributions and checks

The transfer result budgets separate bands for added and removed factors. Insisting on an almost exact product match from primes alone leaves an uncontrolled rounding error; deleting extra large primes makes the free multiplier large enough even after exclusion of protected divisors. Assuming this multiplier coprime to the modified LCM would be unjustified: monotonicity of normalized sigma replaces that assumption. The weighted prefix refinement gives growing protection. Pricing every exponent step supplies a matching first-order upper bound, identifying the leading worst-case protection profile. These are derivations here, not claims of bibliographic priority.

From /work run (no build or packages needed):

    /usr/bin/python3 check.py

Use ordinary Python with assertions enabled. The program is reproducible supporting evidence, not formal verification. All quantities in its arithmetic checks are integers or exact fractions. constants checks both uniform rows at the stated conservative endpoints: the power comparison only improves as n grows, the rounding penalty decreases and the multiplicity surplus grows. Margins above c before rounding exceed 27161/88200 and 9407/22050 respectively.

witness takes n, a set of primes S (primality is a precondition) and one of those rows. Trial division through the integer square root suffices because every composite has a factor in that range. Scanning in opposite directions gives the extreme available primes in each band; existence follows from the transfer hypotheses. The greatest integer strictly below Q/P is (Q-1)//P. Scanning down by ones to gcd one succeeds within the interval by the counting proof. The returned P,Q,r encode m=LPr/Q. W uses the exact factor ratios before multiplying by r and ignores only nonnegative further normalized gains. Thus the final assertion certifies the desired strict comparison without factoring r or expanding L.

The six runs used n = 133679844, 133679845, 267359687, protecting 2, 3, 2147483647 and alternating between the two exchange bands to fill the quota. All assertions passed. Floors of n(W-1) in that order were 43,43,46 for six protected primes and 17,17,19 for sixty. These are tests, not exhaustive searches. The extensions are proved analytically, not tested by this script. No formal proof or source verification is claimed. The benchmark is resolved; the asymptotic error does not settle the sign of the worst improvement when its leading term vanishes.
