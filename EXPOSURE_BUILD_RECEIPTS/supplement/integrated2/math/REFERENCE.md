# A reproducible comparison for packet A

This reference calculation uses no outcomes. It was obtained by the coordinator and is unscored. It provides a common comparison, with no claim of optimality or world priority.

Let T be either prescribed log threshold, k the assigned power and A=T/2 in U and W, A=T/3 in R. For u≥A bound the absolute relative θ error at exp u by f(u).

* U uses 9.22023 u^(3/2) exp(−a√u), a=0.8476836. Start with FKS 2204.02588v3, Corollary 1.4. The sum over higher powers divided by exp u costs at most 1.5 u² exp(−u/2). Indeed at most u/log 2 exponents occur, with at most exp(u/2) terms of size at most u each. For u≥730, a√u≤u/20, √u≤exp(u/10) and 1.5 exp(−.35u)<.00001.
* W uses (7u+.0016u²) exp(−u/12). In the supplied truncation formula take height exp(u/12), admissible since u≥78. In the entire absolute zero sum simply use Re ρ≤11/12. The bound from twice D(14,height) is below (u/12+u²/288)/π < .0015 u² for u≥78. The previous higher-power bound costs less than .0001 u² exp(−u/12). No 7/8 bound is used.
* R uses .04u² exp(−u/2). Apply Johnston 2109.02249v2, Theorem 3.2 (3.4) for x≥599 and a sufficiently large finite height for each x, permissible under RH. The paper specifies full weight after (2.1).

Partial summation gives
    π(x) − ∫₂ˣ dz/log z = 2/log 2 + (θ(x)−x)/t + ∫₂ˣ (θ(z)−z) dz/(z log² z).
On the early portion use |θ(z)−z|≤z(1+log z), whence the initial constant and early integral are at most 5 exp A. On the rest the majorant exp(u)f(u)/u² has logarithmic derivative ≥b, with b=.97, 8/9 and 1/3 in U,W,R. Integrating its exponential upper envelope gives
    P ≤ t^k f(t)(1+1/(bt)) + 5 t^(k+1) exp(A−t).
The derivative tests are respectively 1−1/(2A)−a/(2√A), 1−1/A−1/12 and 1−2/A−1/2 as conservative lower bounds.

For S(x)=sum of log p divided by p up to x, partial summation gives
    S(x) − log x = 1 − log 2 + (θ(x)−x)/x + ∫₂ˣ (θ(z)−z) dz/z².
The integral converges absolutely by the envelope and identifies B. Hence M≤t^k f(t)(1+g(t)). For W and R, take g(t)=1/(z−2/t), z=1/12 and 1/2 respectively, by exponential comparison of the remaining integral of f. For U, substitution of the square root gives an integral proportional to the integral of v⁴ exp(−av) above √t. Its logarithmic derivative is at most 4/√t−a<0. Thus g(t)=2√t/(a−4/√t) suffices. Each product decreases above T. In U even t^(k+2) exp(−a√t) decreases. In W and R check (k+2)/T<z. Also T>k+1 for the early integral.

Run python3 -IB repro/analytic.py. In reference.json the fields are P1,M1,P2,M2. The script brackets square roots with integer square roots, upper-bounds negative exponentials by reciprocals of positive Taylor sums at one 4096th of the argument followed by twelve upward-rounded squares, and uses exact rationals elsewhere. No real exponential library or output from a researcher is needed.

## A comparison taken directly from the network and paper

Fiori, Kadiri and Swidinsky, 2206.12557v2, (1) and Corollary 22, (43), page 13, use the same integral starting at 2. Their bound for x≥2 is 9.2211 x √t exp(−0.84768363√t) on the absolute counting error. It corresponds to upstream IEANTN/Nodes/FKS2/v1/Conclusions.lean:73, FKS2.v1.corollary_22, at the upstream revision in the manifest. Solutions/FKS2.v1/Corollary22.lean:343 supplies a conditional combination of eight inputs including the numerical middle range. The printed inequality is used as a literature reference. Compiling that combination alone would not independently certify the entire grid.

For P the reference supremum of this envelope occurs at √t=max(√T,(2k+3)/0.84768363), by differentiation. In repro/baseline.py the first column uses that formula. For the second, where T≥96, take also the maximum of the estimates ε(a)b^k on successive logarithmic intervals [a,b] meeting the ray, using the explicitly listed subset of Table 4 on page 18. Here ε(a) bounds Eπ above exp(a) by Corollary 8, (15). From 5000 use (43) again. Take the better of these two whole-ray bounds. All upper values are rounded outward as in the independent calculation. This comparison trusts the paper's finite computations as given. No extension of a fixed table value to a decaying profile is assumed. A matching or better number is a comparison against these references only. Table 7 has finite end points and by itself does not settle the infinite rays. Johnston, 2109.02249v2, (3.6) uses li and requires accounting for its value at 2 before invoking the offset normalization. The θ route above avoids that ambiguity. None of these displayed π bounds alone states the required weighted prime-sum or short-interval profiles.
