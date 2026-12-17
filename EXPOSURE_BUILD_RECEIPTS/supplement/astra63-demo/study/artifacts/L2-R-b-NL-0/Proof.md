# Increasing a divisor sum with prescribed valuations

Write $L=\operatorname{lcm}(1,\ldots,n)$, $v_p$ for the prime exponent, and
$f(x)=\sigma(x)/x$ for positive integers. Call $m$ admissible if
$0<m<L$ and $v_s(m)=v_s(L)$ for all primes $s$ in a given set $S$.
**No Riemann hypothesis is needed.**

## A transfer theorem

Assume every $(y,ry]$, $y\ge T>1$, contains at least $K$ primes, with $r>1$.
Suppose $|S|\le h$, and choose positive integers $i,j,A,B$ with
$$
 A+h\le iK,\quad B+h\le jK,\quad
 a\ge r^i,\quad b\ge r^j,\quad \sqrt n\ge T,\quad ab<\sqrt n.
$$
Define
$$
 R_0=\frac{n^{B-A/2}}{a^A b^B},\qquad G=\frac{A}{a(a+1/T)},\qquad D=Bb.
$$
For $0<d<n$, $D<n$, and $G>D+d$ there are at least
$$
 \frac{d R_0}{n(h+1)}-2^h
$$
distinct admissible integers satisfying
$$
 \frac{\sigma(m)}{\sigma(L)}>
 1+\frac{G-D-d-G(D+d)/n}{n}.
$$

Indeed take $A$ distinct unprotected primes $q$ in $(\sqrt n,a\sqrt n]$
and $B$ distinct unprotected primes $p$ in $(n/b,n]$. These follow by
stacking the intervals upwards from $\sqrt n$ and downwards from $n$,
respectively, all lower endpoints at least $T$. The two ranges are disjoint,
and all these primes have exponent one in $L$ by the prime-power definition
of the lcm. Write $Q=\prod q$, $P=\prod p$, $R=P/Q\ge R_0$.
Use
$$
 m=(L/P)Q u,\qquad R(1-d/n)\le u<R,
$$
where $u$ is an integer divisible by no member of $S$. These are distinct
and admissible. In any half-open interval of length $H$ the number of such
integers is at least $H\prod_{s\in S}(1-1/s)-2^h$:
expand the product of indicators of nondivisibility, counting multiples
of each subset product with error at most one. The $k$th smallest prime
in the set is at least $k+1$, so the density product is at least $1/(h+1)$.

From $f(x)=\prod_{\ell\mid x,\ \ell\ \mathrm{prime}}\sum_{k=0}^{v_\ell(x)}\ell^{-k}$
(by listing divisors), $f$ is nondecreasing under divisibility. In
particular **no other factorization constraint on $u$ is necessary**.
Thus
$$
 \frac{\sigma(m)}{\sigma(L)}\ge
 (1-d/n)\prod_q\left(1+\frac1{q(q+1)}\right)
 \prod_p\left(1-\frac1{p+1}\right)
 >(1-d/n)(1+G/n)(1-D/n).
$$
Here we used the linear lower bounds for products of increments or of
discounts in $[0,1]$ (by induction). Expansion gives the claim.

## Explicit conclusion

Use the granted unconditional occupancy with
$(T,K,r)=(11562,9,1.01)$. For **all $n\ge T^2$ and any six or fewer
primes, even allowing 2**, there are more than $n^2$ admissible $m$ with
$$
 \sigma(m)>(1+20/n)\sigma(L).
$$
Indeed set $(i,j,A,B)=(14,8,120,65)$, $a=1.15$, $b=1.084$,
$d=1/5$, $h=6$. Direct powering gives
$r^{14}<a$, $r^8<b$, $a^{120}b^{65}<4\cdot10^9$.
Then $90.72<G<91$ (use $1/T<0.0001$), $D=70.46$,
and $G(D+d)/n<0.001$ since $n>10^8$. The count exceeds
$n^4/(140\cdot10^9)-64>n^2$.

## Further result: a sharp asymptotic for the maximum

All logs are natural. Put $t=\log n$ and allow any $|S|\le n/t^4$.
For sufficiently large $n$ the admissible set is nonempty. Uniformly in
these protections the maximum $M$ of $\log(\sigma(m)/\sigma(L))$ satisfies
$$
 M=\sum_{\sqrt n<q\le\sqrt{2n},\ q\notin S}
 \left[\log\left(1+\frac1{q(q+1)}\right)
 -\lambda\log q\right]_+
 +O\left(\frac1{\sqrt n\, t^3}\right),\qquad
 \lambda=\frac{\log(1+1/n)}t ,
$$
where $q$ runs over primes and $[x]_+=\max(x,0)$.
In particular for $|S|=o(\sqrt n/t)$,
$$
 M\sim\frac{3-2\sqrt2}{\sqrt n\log n}.
$$

**Upper bound.** Charge $\lambda$ per unit log size. Each exponent step
from $k-1$ to $k$ at a prime $p$ adds to $\log f(x)-\lambda\log x$ the amount
$$
 w(p,k)=\log\left(1+\frac{1-1/p}{p^k-1}\right)-\lambda\log p.
$$
All steps present in $L$ are nonnegative. For $k=1$ this is monotonicity
in $p$; for $k\ge2$, $p^k\le n$ implies $\log p\le t/2$, while
$\log(1+1/(2n))\ge\frac12\log(1+1/n)$.
Missing first steps have negative weight. Missing second steps beyond
$\sqrt{2n}$ have negative weight too, since
$(1+1/(2n+\sqrt{2n}))^2<1+1/n$.
All missing steps with $k\ge3$ contribute in total at most
$O(n^{-2/3})$ in positive weight: the logarithmic gain is at most
$2/p^k$, and for each $p\le n^{1/3}$ the tail starting beyond $n$
sums to at most $4/n$; for larger primes sum $4/p^3$ even over integers.
Since $m<L$, the increase of $\log\sigma$ is bounded above by that of
$\log f-\lambda\log x$. Protected steps do not change. This proves
the upper estimate.

**A short elementary sieve bound.** If $|S|\le n$, any half-open
interval of length $H\ge\exp(40t^2)$ contains an integer avoiding all of
$S$, for large $n$. Indeed truncate the indicator expansion above after
subsets of size $J$, the smallest odd integer at least $16t$.
This is a lower bound: an integer divisible by $v>0$ of the primes
receives weight $(-1)^J\binom{v-1}J\le0$ by Pascal's rule, and an
avoiding integer gets weight one. The interval count error from replacing
multiples by length divided by modulus is at most
$(J+1)n^J\le\exp(20t^2)$. The difference of the truncated density from
the full one is bounded by
$$
 \sum_{k>J}\frac{t^k}{k!}\le\sum_{k>J}(e/16)^k
 <1/(2(n+1)),
$$
since $\sum_{s\in S}1/s\le t$ for large $n$ (the sum is at most $1/2+\log((n+1)/2)$ by integral comparison).
Here $k!\ge(k/e)^k$ by integrating $\log x$. The full density is
at least $1/(n+1)$, giving the assertion.

**Lower bound.** The only further prime estimate used is
$$
 \pi(x)=\frac{x}{\log x}+\frac{x}{\log^2 x}
 +\frac{2x}{\log^3 x}+O(x/\log^4 x)
$$
as $x\to\infty$ (P. Dusart, *Explicit estimates of some functions over
primes*, Ramanujan J. 45 (2018), 227–251, Thm. 5.1, first formula,
$x\ge4\cdot10^9$; only its asymptotic precision is used).
Consequently $(n(1-t^{-2}),n]$ contains $(1+o(1))n/t^3$ primes:
the derivative of the displayed main terms is $1/\log x-6/\log^4 x$.
Use for $Q$ the product of all primes in the asserted sum with positive
weight (empty product allowed). Then $\log Q=O(\sqrt n)$ by the
same estimate. Multiply unprotected primes from the last interval,
without repetition, to form $P$, stopping as soon as
$\log P\ge\log Q+50t^2$. This requires only $O(\sqrt n/t)$ primes
and is possible even after the exclusions. The overshoot is at most $t$.
These primes and those in $Q$ are disjoint and have exponent one in $L$.

Use the same construction with $R=P/Q$ and $d=1$; the length $R/n$
suffices by the sieve bound. Taking logs of the product bound yields
$$
 \log\frac{\sigma(m)}{\sigma(L)}
 \ge \log(1-1/n)+\sum_{q\mid Q}w(q,2)
 -\sum_{p\mid P}w(p,1)-\lambda\log R
$$
with prime indices. For the removed primes $w(p,1)=O(1/(nt^2))$:
$1/p-1/n=O(1/(nt^2))$ and $\log(n/p)=O(t^{-2})$.
Thus their total cost is $O(1/(\sqrt n\,t^3))$, and
$\lambda\log R=O(t/n)$. This proves the formula.

Finally with $x=q/\sqrt n$ on $[1,\sqrt2]$ we have uniformly
$n[w(q,2)]_+=x^{-2}-1/2+O(1/t)$ by expansion.
Each fixed subinterval $(u,v]$ of this scale contains
$(2(v-u)+o(1))\sqrt n/t$ primes by the cited estimate. For
$|S|=o(\sqrt n/t)$ exclusions do not change these asymptotics, so
upper and lower Riemann sums give limiting coefficient
$2\int_1^{\sqrt2}(x^{-2}-1/2)\,dx=3-2\sqrt2$.
