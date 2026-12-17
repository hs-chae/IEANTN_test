# Protected improvements of the initial-segment LCM

Write $L=\mathrm{lcm}(1,\ldots,n)$ and $F(u)=\sigma(u)/u$. We use the
following occupancy hypothesis with $T>1$, $R>1$, $K$ a positive integer:
every $(y,Ry]$, $y\ge T$, contains at least $K$ primes. **For the explicit
application the unconditional input granted here is precisely this statement
with $(T,R,K)=(11562,101/100,9)$.** No asymptotic estimate is needed
for that application.

## A transfer rule

Let $x=\sqrt n\ge T$, and take positive integers $i,j$ and a nonnegative
integer $d$ with $R^{i+j+2d}<x$. Let $S$ consist of $h\le dK$ primes
(including 2 if desired). Define
$$
 A=K\sum_{k=d+1}^{d+i} R^{-2k}/(1+1/T),\quad
 B=K\sum_{k=d+1}^{d+j} R^k,\quad
 Z=n^{K(j-i/2)}R^{-K(\sum_{k=d+1}^{d+i} k+\sum_{k=d+1}^{d+j} k)}.
$$
For any $0<\eta<1$ there are at least
$$
 \max(0,\lceil \eta Z/(h+1)-2^h\rceil)
$$
distinct integers $(1-\eta)L\le m<L$ preserving all valuations in $S$ and satisfying
$$
 \frac{\sigma(m)}{\sigma(L)}
 \ge (1-\eta)(1+A/n)\exp(-B/n).
$$

Indeed use the blocks
$(xR^{k-1},xR^k]$ for $1\le k\le d+i$, and
$(nR^{-k},nR^{1-k}]$ for $1\le k\le d+j$.
They are all disjoint within $(x,n]$ by the strict separation hypothesis,
so occupancy applies. From each family select respectively $Ki,Kj$
unprotected primes in order of increasing block index, taking the earliest
available. The $l$-th chosen has index at most $d+\lceil l/K\rceil$
since at most $dK$ are forbidden. Denote their respective products by $P,Q$,
so $X=Q/P\ge Z$.

For each integer $t\in[(1-\eta)X,X)$ avoiding divisibility by primes of $S$,
use $m=(L/Q)Pt$. These are distinct and satisfy the size and protection
conditions. Inclusion-exclusion counts the allowed $t$ with error at most
$2^h$ from $\eta X\prod_{s\in S}(1-1/s)$, since the number of multiples
of any positive integer in a half-open interval differs from length divided
by that integer by at most one. The product is at least $1/(h+1)$ by
bounding the $l$-th smallest prime below by $l+1$.

All selected primes have valuation exactly one in $L$, since its
valuation at any prime $p$ is the largest $a$ with $p^a\le n$.
Unique factorization gives $F(u)=\prod_{p^a\parallel u}(1+p^{-1}+\cdots+p^{-a})$,
so multiplying by $t$ cannot decrease it. Removing $Q$ costs a factor
$\prod_{q\mid Q}(1+1/q)\le\exp(B/n)$ (prime indices throughout).
Doubling the exponents at $p\mid P$ gives factors $1+1/(p(p+1))$,
whose product is at least $1+A/n$ by retaining the linear terms
and using $p(p+1)\le nR^{2k}(1+1/T)$ in block $k$. This proves the rule.

## Explicit result

For the granted parameters, every integer $n\ge11562^2$ and **any nine
or fewer primes**, one can take $c=40$ in
$\sigma(m)>(1+c/n)\sigma(L)$, with at least $n^3$ witnesses even
within relative distance $1/n^2$ below $L$.

Use $(i,j,d)=(26,14,1)$. Here are rational checks, also given as
short reproducible arithmetic instructions (all divisions exact):
$$
 177.29<A,\quad B<137.24,\quad R^{4464}<10^{20}.
$$
For example start $u=1$, $a=b=0$; for $k=1,\ldots,4464$ multiply
$u$ by $101/100$, add $9\cdot11562/(11563u^2)$ to $a$ if
$2\le k\le27$ and $9u$ to $b$ if $2\le k\le15$.
Compare $100a,100b,u$ with $17729,13724,10^{20}$ respectively.
Thus separation holds ($R^{42}<10^4$), and
$Z=n^9/R^{4464}>n^6$ since $n>10^8$.
With $\eta=n^{-2}$ the count exceeds $n^4/10-512>n^3$.
Using $e^{-v}\ge1-v$ and the displayed bounds, the ratio exceeds
$$
 (1-n^{-2})(1+177.29/n)(1-137.24/n)
 \ge 1+40.05/n-25000/n^2>1+40/n.
$$

## Further consequence: the sharp asymptotic protection profile

Let $H=\sqrt n/\log n$, with natural logarithms. For a finite set $S$
of primes let $D(n,S)$ be the maximum of $\sigma(m)/\sigma(L)-1$ over
$0<m<L$ preserving these valuations. For each fixed $C\ge0$, uniformly
for $|S|\le CH$ the maximum exists for all sufficiently large $n$ and
$$
 D(n,S)=\frac1n\sum_{x<p\le\sqrt2 x,\ p\notin S}
 w(p/x)+o(H/n),\qquad w(t)=t^{-2}-1/2.                 \tag{1}
$$
Consequently for each fixed $\alpha\ge0$,
$$
 \lim_{n\to\infty}\frac nH\min_{|S|\le\alpha H} D(n,S)
 =2\int_{\min(\sqrt2,1+\alpha/2)}^{\sqrt2} w(t)\,dt. \tag{2}
$$
This also holds with protection limited to odd primes. In particular the
unprotected constant is $3-2\sqrt2$, and the leading gain vanishes in
the worst case at $\alpha=2(\sqrt2-1)$.

Here we use only the unconditional prime number theorem
$\pi(y)\sim y/\log y$ for prime counts, for example immediately from
P. Dusart, *Explicit estimates of some functions over primes*,
Ramanujan J. **45** (2018), 227–251, Corollary 5.2, (5.3)
(lower bound for $y\ge599$, upper for $y>1$).
It gives $2(v-u)H+o(H)$ primes in $(ux,vx]$ for fixed $0<u<v$.

**Upper bound.** Charge $\lambda=1/(n\log n)$ per unit of log size.
Since $m<L$, the log of the sigma ratio is bounded above by the
change in $\log F-\lambda\log(\cdot)$ from $L$ to $m$.
The marginal for raising a prime exponent from $k-1$ to $k$ is
$$
 b(p,k)=\log\left(1+\frac{p^{-k}}{1+\cdots+p^{-(k-1)}}\right)
 -\lambda\log p,
$$
where the denominator is the sum from power zero through power $k-1$.
Bound by counting only favorable individual changes.

For removals ($p^k\le n$), the log term is at least
$p^{-k}/(1+p^{-1}+\cdots+p^{-k})\ge(1-1/p)p^{-k}$
by $\log(1+z)\ge z/(1+z)$ for $z\ge0$. Thus for $k\ge2$
it covers the charge $\le1/(kn)$; for $k=1$ the term is at least
$1/(p+1)\ge1/(n+1)$, so all removals together gain at most $1/n$.

For additions ($p^k>n$), the log term is at most $p^{-k}$, so
$k=1$ gives no gain. Positive marginals for $k\ge3$ require
$p^k<n\log n/\log 2=:Y$; hence there are at most
$Y^{1/3}\log Y/\log 2=o(H)$ of them, each below $1/n$.
For $k=2$ the charge exceeds $1/(2n)$, leaving at most
$w(p/x)/n$ and requiring $x<p<\sqrt2 x$ for profit.
Protected exponents cannot contribute. This proves the upper estimate
for the log ratio.

**Matching construction.** Use all primes in the sum (1) for $P$;
write $a$ for their number, so $a=O(H)$. Fix $0<\delta<1/2$ and take
$$
 b=\left\lceil\frac{\log P+(C+2)H}{\log((1-\delta)n)}\right\rceil
 =a/2+O_{C,\delta}(H/\log n+1).
$$
Indeed $\log P=(a/2)\log n+O(a)$. Use any $b$ unprotected primes
in $((1-\delta)n,n]$ for $Q$: there are asymptotically
$\delta n/\log n$ primes before exclusions, more than enough.
For large $n$ the families are disjoint and all have exponent one.
Now $X=Q/P\ge\exp((C+2)H)$, so even with $\eta=1/n^2$ we have
$\eta X/(CH+1)>2^{CH}$ for large $n$, since $\log n=o(H)$.
The same inclusion-exclusion argument therefore supplies $t$ and an
admissible $m$, even for $P=1$.

Each prime of $P$ gains
$\log(1+1/(p(p+1)))=1/p^2+O(n^{-3/2})$ in $\log F$ by the
log bounds above. Each prime of $Q$ loses at most $1/((1-\delta)n)$.
The size loss in logs is at most $-\log(1-n^{-2})=O(n^{-2})$.
Thus relative to the main sum including $1/n$ in (1), the log ratio
falls short by at most
$$
 \frac{a\delta}{2(1-\delta)n}+o_{C,\delta}(H/n).
$$
Taking $\delta$ arbitrarily small proves the uniform log estimate;
exponentiating gives (1) since $H/n\to0$.

Finally $w$ decreases and is nonnegative on $[1,\sqrt2]$, so the smallest
main sum deletes the first $\lfloor\alpha H\rfloor$ primes of the
interval, or all if fewer. By the prime count above this differs by
$o(H)$ terms from cutting at $x\min(\sqrt2,1+\alpha/2)$.
On the remaining fixed scaled interval, bounding $w$ above and below
on each piece of a fixed partition and applying the same prime count
gives the integral in (2) on refining the partition. This proves (2).
