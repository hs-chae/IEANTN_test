# A protected divisor-sum improvement

Use the supplied unconditional occupancy theorem: for every real y ≥ 11562,
(y,1.01y] contains at least nine distinct primes. Let $L=\mathrm{lcm}(1,\ldots,n)$, and let $\sigma$ sum positive divisors.
For every integer $n\ge11562^2$ and set $S$ of at most six odd primes,
there are at least **33,950** distinct integers satisfying
\[
 0<m<L,\qquad v_s(m)=v_s(L)\ (s\in S),\qquad
 \sigma(m)>(1+c/n)\sigma(L)
\]
with **c = 0.35**. With up to **22** odd primes we obtain over six million
such integers with **c = 0.08**.

## Transfer rule

Suppose generally the occupancy parameters are T, R, K (at least K
primes in (y,Ry] for y ≥ T), with T > 2, R > 1. Take n ≥ T² integral,
x = √n. Use $a$ lower bands and $b$ upper bands, where a,b are positive
integers with R^(a+b) < T. Select K primes in each of
\[
 (R^{i-1}x,R^ix],\quad 1\le i\le a;
 \qquad (n/R^j,n/R^{j-1}],\quad 1\le j\le b .
\]
All left endpoints are at least T and the pools are disjoint, lying
in (x,n]. Delete the protected set S of at most h odd primes.
Write U,V for the remaining lower and upper pools.

Choose any family of F distinct pairs of t-element subsets P of U and Q of V,
where t ≥ 2. Take integers B = 2^d with d ≥ 1, H ≥ 1. Put
\[
 E=BH R^{(a+b)t}/T^{t-2}.
\]
Choose common bounds A,D ≥ 0 such that for every pair
\[
 A\le (1-1/B)/2+\sum_{p\in P}\frac1{R^{i(p)}(R^{i(p)}+1/T)},
 \qquad D\ge\sum_{q\in Q} R^{j(q)},
\]
with indices denoting bands. If
\[
 A-(1+A/T^2)(D+E)\ge c>0,
\]
there are at least FG distinct integers m with the displayed properties above for this c,
where G may be either of
\[
 H-\sum_{k=1}^h\lceil H/\ell_k\rceil-W,
 \qquad H/(h+1)-2^h-W,
 \qquad W=K(a+b)\lceil H/T\rceil
\]
and ℓ_k is the kth odd prime. In fact L = lcm(1,…,n) may be replaced throughout
by **any** positive integer N having exponent one on U and V
and satisfying 2^{v_2(N)} ≤ n. The lcm has these properties because
its exponent at each prime is the largest exponent whose power is ≤ n.

### Proof

Write u,v for the products over P,Q and z=v/(Bu).
Since $u\le(R^ax)^t$ and $v>(n/R^b)^t$,
\[
 H/z \le BH R^{(a+b)t}/x^t\le E/n < 1
\]
(the criterion implies D+E < T²).
Of the H consecutive positive integers in [z-H,z), keep those f
divisible by no prime of S or either remaining pool.
At most W are lost to the pools, since among H consecutive integers there are at most $\lceil H/p\rceil$ multiples of p.
Counting multiples for S similarly gives the first G.
Alternatively inclusion-exclusion for S gives count before pool removal
at least
\[
 H\prod_{s\in S}(1-1/s)-2^h\ge H/(h+1)-2^h,
\]
since each count differs from H divided by the corresponding subset
product by less than one, and the kth smallest prime present is ≥ k+1.

Set m = (N/v)Buf. Then 0 < m/N = f/z < 1 and
m/N ≥ 1-E/n. Protected valuations are unchanged. In the remaining
pools the valuations two and zero identify P and Q respectively, and
then m identifies f.

Write g(w)=σ(w)/w, with σ the sum of positive divisors. By unique factorization this is the product over
prime powers exactly dividing w of the sums 1+1/p+...+1/p^e;
in particular g increases weakly under divisibility. Thus f costs nothing
in g. Removing Q multiplies g by at least 1-D/n, since the factors
are 1-1/(q+1) and the product of one minus losses in [0,1] is at least
one minus their sum (by induction). Squaring each p contributes
1+1/[p(p+1)], with p(p+1) ≤ n R^i(R^i+1/T).
Raising the exponent e of two by d contributes
\[
 1+\frac{1-1/B}{2^{e+1}-1}>1+\frac{1-1/B}{2n}.
\]
The positive increments therefore give a product strictly above 1+A/n.
Consequently
\[
 \frac{σ(m)}{σ(N)}>(1+A/n)(1-(D+E)/n)\ge 1+c/n.
\]
This proves the rule.

## Numerical applications

Use T=11562, R=1.01, K=9, so even R⁶ < T. First take h=6, a=b=2, t=4, B=128,
H=4096. At least three survive in each first band; if one has
only three, all six deletions occurred there. In that case use those
three and any one of the nine in its next band, and four in the opposite
first band. Otherwise use four in each first band. Thus F ≥ 1,
and at most one selected prime in total needs index two.
In fact F ≥ 70: in the exceptional case F = $9\binom94$;
otherwise, ordering the two first-band survivor counts, they dominate
(4,8), (5,7) or (6,6), giving at least 70, 175 or 225 choices.
Use G ≥ 485 by the second formula.

For clarity put w_i = 1/[R^i(R^i+1/T)]. Direct rational comparisons
give w₁ > .9802, w₂ > .9608, w₃ > .9416. Here E = 128·4096·R¹⁶/T² < .0047.
If the extra index is on the lower side, take A = .496+3(.9802)+.9608,
D = 4.04. Otherwise take A = .496+4(.9802), D = 4.0501.
In each case A-(1+A/T²)(D+E) > .35. Thus there are at least
33950 distinct witnesses.

For the extension take h=22, a=b=3, t=5, B=64, H=2^28.
Select five survivors on each side in increasing order of band index.
If a third band is needed, at least fourteen primes were deleted
on that side, so at most eight were deleted on the other.
Thus the maximal indices are bounded by one of (3,2), (2,3),
since even after eight deletions two bands suffice.
Also 27-22=5 guarantees existence. In the first case use
A=.492+5(.9416), D=5R², and in the second
A=.492+5(.9608), D=5R³. Here E = 64·2²⁸·R³⁰/T³ < .0151,
so in both cases the criterion holds with c=.08.
The second G exceeds six million.

All these assertions concern positive m strictly below the given number
N with σ(m) > (1+c/n)σ(N) and v_s(m)=v_s(N) for every s in S;
nothing requires protected primes to divide N.
