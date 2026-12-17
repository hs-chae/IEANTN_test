# Trading prime powers under protected valuations

Write $L=\operatorname{lcm}(1,\ldots,n)$ and $F(m)=\sigma(m)/m$.
**Unconditionally**, for $n\ge11562^2$ and any set $S$ of at most six primes
(even 2 is allowed), there are at least $n^5/2049$ distinct positive integers
$m<L$ with
$$v_s(m)=v_s(L)\quad(s\in S),\qquad
\sigma(m)>(1+40/n)\sigma(L).$$
We first give a parameter test, then determine the asymptotic optimum,
including a finer result under RH.

## Occupancy transfer

Suppose $A>1$, $T\ge2$ and every $(y,Ay]$ for real $y\ge T$ contains at
least $K$ primes. Put $x=\sqrt n\ge T$, $|S|\le r$. Choose positive integers
$h,b$ with $a=hK-r>0$, $d=\lceil(b+r)/K\rceil$, and $A^{h+d}<x$.
Define
$$R=x^{2b-a}A^{-ha-db},\quad
G=\frac{K\sum_{i=1}^h A^{-2i}}{1+1/x+1/x^2}-r,\qquad
D=\sum_{j=1}^b A^{\lceil(j+r)/K\rceil}.$$
For any real $1<H<R$, we get at least
$\lfloor H\rfloor/2^r-2^r$ protected positive integers below $L$
satisfying the strict gain above with 40 replaced by
$$c=G-D-\frac{nH}{R-H}.$$
In particular use the test whenever this is positive.

Indeed, $v_p(L)$ is the largest $k$ with $p^k\le n$, by taking the
maximum over the integers up to $n$. By expanding over divisors,
$F$ is the product of the local sums $1+1/p+\cdots+p^{-k}$, so cannot
decrease on taking multiples. The log gain in this factor from exponent
$j-1$ to $j$ is
$$g_j(p)=\log(1+1/(p+\cdots+p^j)),\qquad
1/(1+p+\cdots+p^j)\le g_j(p)\le p^{-j},$$
by integration of $1/t$.

Take $K$ primes per block $(xA^{i-1},xA^i]$ for $1\le i\le h$;
discard exactly $r$ including all protected among them, and call the
product of the remaining $a$ primes $P$. Similarly take $K$ per block
$(nA^{-i},nA^{1-i}]$ for $1\le i\le d$, skip protected primes and
use the largest $b$ remaining for $Q$. The separation condition ensures
all block starts are at least $T$, the two pools are disjoint, and all
primes used have exponent one. Then
$$X=Q/P\ge R,\quad
n\log(F(LP/Q)/F(L))\ge G-D.$$
Indeed the second-power increments give at least the indicated geometric
sum with its denominator correction before discards (each costs at most
one in scaled units); the $j$th selected prime in descending order for
$Q$ is greater than $nA^{-\lceil(j+r)/K\rceil}$.

For every integer $u\in[X-H,X)$ avoiding divisibility by $S$ use
$m=(L/Q)Pu$. These are distinct, preserve the valuations and have
$1>m/L\ge1-H/R$. Thus the log ratio of divisor sums is at least
$(G-D)/n-H/(R-H)$ by integration. Exponentiating gives the strict
claim for positive $c$ (also for other $c$, since the log loss bound
is strict for $H>0$). Among any $\lfloor H\rfloor$ consecutive integers
in this interval, inclusion-exclusion counts at least
$\lfloor H\rfloor\prod_{s\in S}(1-1/s)-2^r$ admissible choices:
each multiple count differs from length divided by modulus by at most one.
This proves the test.

Use the granted occupancy input $A=101/100$, $T=11562$, $K=9$.
Take $r=6,h=22,b=105$, so $a=192,d=13$. Here are rational
checks (by clearing denominators, with the sums grouped as shown):
$$A^{35}<2,\qquad A^{5589}<11562^6,\qquad
\frac{9(1-A^{-44})}{(A^2-1)(1+1/T+1/T^2)}-6>152.74,$$
$$3A+9\sum_{i=2}^{12} A^i+3A^{13}<112.64.$$
Thus $R> x^{12}=n^6$, $G-D>40.10$. Use $H=n^5/32$:
$nH/(R-H)<1/31$ and $(H-1)/64-64>n^5/2049$
for this range. This proves the announced bound.

## The optimal profile

Let $N=\log n$. Uniformly for $|S|\le x$, let $M$ denote the maximum
of $\sigma(m)/\sigma(L)$ under the same strict size and valuation conditions
(existence for large $n$ follows below). Put
$$W=\sum_{p\notin S}\sum_{j\ge1:\ p^j>n}
\left(g_j(p)-\frac{\log p}{nN}\right)_+,$$
where $p$ runs over primes and the subscript means positive part.
Then for an absolute $c_0>0$,
$$M=1+W+
\begin{cases}
O(x^{-1}\exp(-c_0\sqrt N)) &\text{unconditionally},\\
O(N/n)&\text{under RH}.
\end{cases}$$

For the upper bound charge each increment the price $\log p/(nN)$.
Total price change is negative. Removing an increment with $p^j\le n$
cannot help after pricing if $p\le x$, since $g_j(p)\ge1/(2n)$.
For $x<p\le n$ only $j=1$ can be removed and the priced benefit
is at most $1/n-1/(n+1)$ per prime. Thus $\log M\le W+1/n$.
No $p>n$ contributes. For each $p\le n$ the positive increments
form an initial segment beyond the current exponent, since $g_j$ decreases.
Their total unpriced gain per prime is at most
$$\sum_{j:p^j>n}p^{-j}\le 2/n.$$
Primes up to $n^{1/3}$ therefore contribute $O(n^{-2/3})$; for larger
primes terms $j\ge3$ total $O(n^{-2/3})$ by summing $2/p^3$
over integers above $n^{1/3}$. Positive square terms require
$x<p<\sqrt2 x$. In particular $W=O(1/x)$.

For the converse take $P$ to be the product of all increments counted
positively in $W$ (one factor $p$ per increment). Each such $p^j<nN/\log 2$,
so $p\le2x$ for large $n$ by the square restriction and the bound for
$j\ge3$. Thus $\log P=O(xN)$ by grouping per prime.
Choose distinct unprotected primes in $((1-\delta)n,n]$, where
$$\delta=\exp(-c_1\sqrt N)\quad\text{or, under RH,}\quad \delta=100 N^2/x.$$
There are more than any fixed multiple of $x$ available for large $n$.
Indeed use $\pi(t)=\operatorname{li}(t)+O(t\exp(-C\sqrt{\log t}))$
(P. Dusart, *Explicit estimates of some functions over primes*,
Ramanujan J. 45 (2018), 227–251, (5.1)), with $0<c_1<C/2$,
or under RH use Schoenfeld's Corollary 1, $|\pi(t)-\operatorname{li}(t)|<
\sqrt t\log t/(8\pi)$ for $t\ge2657$ (as stated in D. R. Johnston,
arXiv:2109.02249v2, (1.1); endpoint conventions differ by at most one).
The main difference is at least $n\delta/N$; in the RH case the two errors together are $O(xN)$ with leading upper constant at most $2/(8\pi)$, leaving $\gg xN$ primes.

We record a rounding bound. Every interval $[z,z+H)$, $H=\exp(100N^2)$,
contains an integer avoiding $S$ for large $n$. Indeed
$\sum 1/s\le N$ and $\prod(1-1/s)\ge1/(n+1)$ by comparing with
$2,\ldots,n+1$. Truncate inclusion-exclusion after the first odd degree
$k\ge20N$. This gives a lower bound: for an integer hit by $t>0$
primes the truncated weight is $-\binom{t-1}{k}\le0$ by Pascal's identity.
Replacing counts by $H$ divided by modulus costs at most
$(k+1)n^k$ in total. The omitted density tail is at most
$\sum_{i>k} N^i/i!\le\sum_{i>k}(e/20)^i<n^{-2}$
(using $e^i\ge i^i/i!$). The lower bound is positive.

Multiply the available large primes into $Q$ until
$X=Q/P\ge nH$ for the first time. This uses $O(x)$ primes and
$\log X=O(N^2)$. Use $u\in[X-H,X)$ as before. All size and
protection conditions hold. Each removed prime costs in excess of price
at most $O(\delta/n)$ by $g_1(q)\le1/q$ and $q>(1-\delta)n$.
The added multiplier cannot reduce $F$, and the size loss in logs
is $O(1/n)$. Consequently
$$\log M\ge W-\frac{\log X}{nN}-O(x\delta/n+1/n).$$
To get the stated RH error, sharpen the count of removed primes to
$O(x/N)$: the cited prime counts give $\pi(2x)=O(x/N)$, hence
$\log P=O(x)$ and the crossing needs only $O(x/N)$ factors.
This proves both log estimates; exponentiation costs $O(1/n)$ more.

### Consequences

Set $f_j(t)=(t^{-j}-\log t/(nN))_+$ and
$I_j=\int_{n^{1/j}}^{j^{1/j}n^{1/j}} f_j(t)\,dt/\log t$.
For $|S|\le6$ we obtain
$$M=1+I_2+O(x^{-1}e^{-c_2\sqrt N})\quad\text{unconditionally},$$
$$M=1+I_2+I_3+O(n^{-3/4}N)\quad\text{under RH}.$$
Indeed dropping protection in $W$ costs $O(1/n)$ here. For $j=2,3$
replace $g_j(p)$ by $p^{-j}$ with summed error $O(1/n)$ by the local
bounds (sum $2p^{-j-1}$). The support above $n^{1/j}$ ends by the
indicated upper endpoint. Replacing prime sums by the integrals costs
at most $2/n$ times the supremum of the prime-counting error on each
interval, by partial summation since $f_j$ decreases from at most $1/n$
to zero. For the RH assertion the remaining $j\ge4$ cost
$O(n^{-3/4})$ by splitting at $n^{1/4}$ exactly as for cubes above.
The unconditional assertion just absorbs all cube and higher terms.

With $t=n^{1/j}v$ the scaled integrand converges uniformly, giving
$$I_j\sim\frac{\int_1^{j^{1/j}}(jv^{-j}-1)\,dv}{n^{1-1/j}N}.$$
Thus the leading gain is $(3-2\sqrt2)/(xN)$ unconditionally;
RH resolves a positive cube contribution beyond the full square integral.

More generally, for fixed $\alpha\ge0$, the **minimum** of $M$ over
$|S|\le\lfloor\alpha x/N\rfloor$ is
$$1+\frac{1}{xN}\left(\int_{\min(1+\alpha/2,\sqrt2)}^{\sqrt2}
(2v^{-2}-1)\,dv+o(1)\right)$$
unconditionally. Indeed the square weights decrease, so the worst deletion
for that sum is the first allowed number of primes above $x$, and the
other terms are uniformly negligible at this scale. For fixed
$1\le v\le\sqrt2$ the prime count from $x$ to $vx$ is
$(2(v-1)+o(1))x/N$ by (5.1); thus cutting at the displayed lower endpoint
instead changes at most $o(x/N)$ relevant terms (also at saturation).
Partial summation and scaling as above give the formula.
