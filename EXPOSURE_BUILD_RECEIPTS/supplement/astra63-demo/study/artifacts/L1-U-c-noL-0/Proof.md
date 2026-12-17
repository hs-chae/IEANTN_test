# Stability of the divisor sum below an initial LCM

Write $L=\operatorname{lcm}(1,\ldots,n)$ for integral $n$, $\sigma$ for the sum of positive divisors, and $v_p$ for prime exponent. A witness respects $S$ if all its valuations there agree with those of $L$.

**Result.** For $n\ge9968^2$ and *any* set of at most 24 primes (even 2 is allowed), more than $n^2/10^6$ distinct integers $m$ respecting the set satisfy
$$
 (1-3/(4n))L\le m<L,\qquad \sigma(m)>(1+10/n)\sigma(L).
$$
The only prime input for this result is the granted unconditional occupancy theorem: $(y,1.01y]$ contains at least seven primes for every real $y\ge9968$.

## Transfer theorem

Suppose $(y,dy]$ contains at least $K$ primes whenever $y\ge T$, with $d>1$, $T>1$. Choose positive integers $i,j$, put $U=d^i$, $V=d^j$, and require $T>UV$. For $n\ge T^2$ and $|S|\le r$ (integer $r\ge0$), take nonnegative integers
$$
 a\le iK-r,\qquad b\le jK-r.
$$
Choose real $h>0$, and write
$$
 A=\frac a{U^2+U/T},\quad B=bV,\quad
 C=A-B-h-\frac{A(B+h)}{T^2}.
$$
If $B+h<T^2$, there are at least
$$
 \frac{h n^{b-a/2-1}}{(r+1)U^a V^b}-2^r
$$
distinct positive integers respecting $S$ with
$$
 (1-h/n)L\le m<L,\qquad \sigma(m)\ge(1+C/n)\sigma(L).
$$

**Proof.** Chain $i$ half-open intervals from $\sqrt n$ upwards and $j$ backwards from $n$, using ratio $d$. Their unions $(\sqrt n,U\sqrt n]$ and $(n/V,n]$ are disjoint and all left endpoints are at least $T$. Select $a$ primes $p$ from the first and $b$ primes $q$ from the second, avoiding $S$ and without repetition. Denote the respective products by $P,Q$. All selected primes occur exactly once in $L$, since $v_\ell(L)$ is the greatest integer $k$ with $\ell^k\le n$.

Set $R=Q/P$. Use every integer $z$ in
$$
 [(1-h/n)R,R)
$$
avoiding all prime factors in $S$, and take $m=(L/Q)Pz$. This gives distinct positive integers of the asserted size and valuations. In any half-open interval of length $H$, the count avoiding $S$ is at least
$$
 H\prod_{s\in S}(1-1/s)-2^r\ \ge\ H/(r+1)-2^r.
$$
Indeed expand the product of the indicators $1-\mathbf1_{s\mid z}$; the count of multiples of each subset product $D$ differs from $H/D$ by at most one, and the $k$th smallest excluded prime is at least $k+1$. Apply this with $H=hR/n$ and $R\ge n^{b-a/2}/(U^aV^b)$.

Write $F(t)=\sigma(t)/t=\sum_{e\mid t}1/e$. It increases weakly under divisibility and factors over distinct primes by expanding the divisor sum. Thus any incidental factors of $z$ can only help:
$$
 \frac{\sigma(m)}{\sigma(L)}
 \ge(1-h/n)\frac{F(LP/Q)}{F(L)}
 =(1-h/n)\prod_p\left(1+\frac1{p(p+1)}\right)
 \prod_q\left(1-\frac1{q+1}\right).
$$
The first product is at least $1+A/n$ by expansion, the second at least $1-B/n$ by the elementary inequality $\prod(1-x_i)\ge1-\sum x_i$ on $[0,1]$ (induction). Hence the ratio is at least $(1+A/n)(1-(B+h)/n)\ge1+C/n$. This proves the theorem.

For the result above take
$$
 (T,d,K)=(9968,101/100,7),\qquad
 (r,i,j,a,b,h)=(24,12,9,60,33,3/4).
$$
Here $84-24=60$, $63-24=39$. Direct rational arithmetic gives
$U<1.127$, $V<1.094$, $U^{60}V^{33}=(101/100)^{1017}<25000$
(the last inequality also follows by repeated squaring).
Thus $47<A<60$, $B<36.11$, $C>10$.
The count exceeds $0.75 n^2/625000-2^{24}>n^2/10^6$, since $n\ge9968^2$.

## A sharp growing-budget law

The following further result measures the best possible gain. All logarithms are natural. Put $x=\sqrt n$, $M=x/\log n$, and let
$$
 G_n(S)=\max_{0<m<L,\ m\text{ respects }S}\log\frac{\sigma(m)}{\sigma(L)}
$$
over integers. For fixed $\rho\ge0$, uniformly for $|S|\le\rho M$, this maximum exists for large $n$ and
$$
 G_n(S)=\frac1n\sum_{x<p\le\sqrt2 x,\ p\notin S}
 \left(\frac n{p^2}-\frac12\right)+o(M/n). \tag{1}
$$
Here and below $p$ denotes a prime. Consequently
$$
 \lim_{n\to\infty}\frac nM\min_{|S|\le\rho M} G_n(S)
 =\frac2u+u-2\sqrt2,\qquad u=\min(1+\rho/2,\sqrt2).
$$
The same limiting formula holds for fractional excess $\sigma(m)/\sigma(L)-1$ instead of its logarithmic counterpart by exponentiation. In particular, below budget coefficient $2(\sqrt2-1)$ a positive gain of order $1/(\sqrt n\log n)$ is guaranteed; at or above it the leading guarantee vanishes.

**Proof.** We use $\pi(t)=t/\log t+O(t/\log^2 t)$ as $t\to\infty$, from P. Dusart, “Explicit estimates of some functions over primes”, Ramanujan J. 45 (2018), 227–251, Corollary 5.2 (5.3), unconditional two-sided bounds for $t\ge599$.

For the lower bound let $P$ consist of all $a$ primes in the sum, so $a=O(M)$, and take
$$
 b=\left\lceil a/2+M/\sqrt{\log n}\right\rceil.
$$
Use $b$ unprotected primes in $((1-1/\sqrt{\log n})n,n]$ for $Q$. The cited estimate gives $(1+o(1))n/(\log n)^{3/2}$ choices of prime before exclusions, much more than $b+|S|$. The two pools are disjoint for large $n$. Since $\log P\le(a/2)\log n+O(M)$ and $\log Q\ge b\log n-O(M)$,
$$
 \log R\ge M\sqrt{\log n}-O(M),\qquad R=Q/P.
$$
Hence the preceding rounding argument with $h=1$, $r=\lfloor\rho M\rfloor$ gives at least $R/(n(r+1))-2^r>0$ choices even if $P=1$. Taking logarithms of the product bound there gives
$$
 G_n(S)\ge -O(1/n)+\sum_{p\mid P}\left(1/p^2+O(x^{-3})\right)
 - (1+o(1))b/n,
$$
using $\log(1+t)=t+O(t^2)$ near zero. This suffices since $b=a/2+o(M)$.

For the converse, charge a price $\lambda=(1-1/n)/((n+1)\log n)$ per unit logarithmic size. Because $m<L$,
$$
 \log(\sigma(m)/\sigma(L))
 \le [\log F(m)-\lambda\log m]-[\log F(L)-\lambda\log L].
$$
At each prime, raising exponent $k-1$ to $k\ge1$ contributes to this priced function
$$
 D(p,k)=\log\left(1+\frac{1-1/p}{p^k-1}\right)-\lambda\log p.
$$
If $p^k\le n$, the logarithm is at least $(1-1/p)/(n+1)$ by $\log(1+t)\ge t/(1+t)$, so $D(p,k)\ge0$: $(1-1/t)/\log t$ decreases on $t>1$ by $\log t\le t-1$. Thus deleting steps cannot help. It remains to sum only positive parts of unprotected steps with $p^k>n$. The logarithm in each step is at most $p^{-k}$, by the reciprocal divisor sum increment divided by the previous sum (at least one).

* For $p\le n^{1/3}$, summing the geometric tail costs at most $2/n$ per prime. For $n^{1/3}<p\le x$, all extra steps start at $k=3$ and their total is $O(\sum_{j>n^{1/3}}j^{-3})=O(n^{-2/3})$ by integral comparison. Both contributions are $o(M/n)$.
* For $p>x$, all $k\ge3$ together similarly cost $O(1/n)$. For $p>n$ the second steps together cost $O(1/n)$ by summing $j^{-2}$; first steps cannot be positive for $p\ge n+3$ since $1/(n+3)\le\lambda\log n$ for $n\ge3$. The remaining first steps cost $O(1/n)$.
* For $x<p\le n$, only second steps remain. For $p>2x$ they are negative for large $n$, since $p^{-2}<1/(4n)$ and $\lambda\log p\ge(1-o(1))/(2n)$. For $x<p\le2x$,
$$
 D(p,2)=1/p^2-1/(2n)+O(1/(n\log n))
$$
uniformly. Taking positive parts changes errors by no more than their absolute sizes. There are $O(M)$ such primes, yielding precisely the upper bound of (1).

Finally the minimum of the main sum deletes the first $\lfloor\rho M\rfloor$ primes of its interval, or all if fewer, because weights decrease. For fixed $1\le s<t\le\sqrt2$ the number in $(sx,tx]$ divided by $M$ tends to $2(t-s)$ by the cited estimate. Thus deleting through $ux$ differs from the optimal deletion by $o(M)$ terms, each of bounded weight. By partitioning $[u,\sqrt2]$ and bounding the continuous weight on each piece by its extrema, the normalized remaining sum tends to
$$
 2\int_u^{\sqrt2}(t^{-2}-1/2)\,dt=2/u+u-2\sqrt2.
$$
The uniform error passes through the minimum (only finitely many primes occur among integers up to $L$). This proves the law.
