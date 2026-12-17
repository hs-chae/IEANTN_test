# Protected LCM stability

Write $L=\mathrm{lcm}(1,\dots,n)$ and $F(m)=\sigma(m)/m$. Protection by a prime set $S$ means equality to the valuations of $L$ there, including zero. Unless explicitly marked, results are unconditional. Protection may include 2.

## Transfer from occupancy

Suppose every $(y,ry]$, $y\ge T>1$, contains at least $K$ primes, with $r>1$ and $K$ a positive integer. Take $n\ge T^2$, $x=\sqrt n$, and positive integers $i,j$ with $r^{i+j}\le x$. For a nonnegative integer $h$ suppose $|S|\le h$ and choose positive integers $a\le iK-h$, $b\le jK-h$. Put
$$
G=K\sum_{k=1}^i\frac1{r^{2k}+2r^k/T}-(iK-a),
\qquad H=K\sum_{k=1}^j r^k-(jK-b),
\qquad D=n^{b-a/2}r^{-K(i(i+1)+j(j+1))/2}.
$$
For $0<u<n$, there are at least
$$
2^{-h}uD/n-2^h
$$
distinct protected positive integers $m<L$ with
$$
\sigma(m)>\sigma(L)\left(1+\frac{G-H-u/(1-u/n)}{n}\right).
$$

Indeed, sample $K$ distinct primes from each of the blocks
$(xr^{k-1},xr^k]$, $1\le k\le i$, and similarly
$(n/r^k,n/r^{k-1}]$, $1\le k\le j$. All are distinct with exponent one in $L$. Choose any $a$ unprotected primes from the first family and $b$ from the second, with products $A,B$ respectively. Then $R=B/A\ge D$ by multiplying block endpoint bounds (even charging the omitted factors of $r^k$).

By unique factorization $F$ is the product of the local sums $1+p^{-1}+\dots+p^{-e}$, hence increases under divisibility. Set $M=LA/B$. Each raised prime $p$ contributes
$\log(1+1/(p^2+p))\ge 1/(p^2+p+1)$
to $\log(F(M)/F(L))$, hence at least $1/[n(r^{2k}+2r^k/T)]$ in block $k$ (since $p+1\le 2xr^k$). Each removed prime costs $\log(1+1/p)\le r^k/n$. Thus the net is at least $(G-H)/n$, charging each omitted first-family bound at most $1/n$ and subtracting at least $1/n$ per omission from the second-family bound.

Take any integer $t\in[(1-u/n)R,R)$ avoiding all primes of $S$. Then $m=Mt$ is protected and below $L$. Since $F(Mt)\ge F(M)$, its log divisor-sum ratio is at least $(G-H)/n+\log(1-u/n)$. Use $\log(1-z)>-z/(1-z)$ for $0<z<1$ and $e^w\ge1+w$. In any half-open interval of length $W$ the number of integers avoiding $S$ differs from $W\prod_{s\in S}(1-1/s)$ by at most $2^{|S|}$: apply inclusion-exclusion, counting multiples of each subset product within one. This proves the count since different fillers give different integers.

## Benchmark

Use the given unconditional occupancy theorem with $T=11562$, $K=9$, $r=101/100$. Take
$$
(h,i,j,a,b,u)=(6,24,13,210,111,1).
$$
Here $r^{37}<2$ and $D=n^6/r^{3519}$. For transparent rational bounds,
$$
G\ge 9\left(\frac{1-r^{-48}}{r^2-1}-96/T\right)-6>163.9,
\qquad H=9r\frac{r^{13}-1}{r-1}-6<119.6,
$$
using $r^{24}<2$ and $1/(z+d)\ge1/z-d$ for $z\ge1,d\ge0$.
Thus $c=43$ works, with at least $10^{23}$ witnesses since
$T^{10}/(64r^{3519})-64>10^{23}$.

## Further result: estimating the optimum and the worst protection

Let $P=x/\log x$, $x=\sqrt n$, and consider $n\to\infty$, uniformly for $|S|\le CP$ with any fixed $C$. Define
$$
E(S)=\max_{0<m<L\ \mathrm{protected}} n\log(\sigma(m)/\sigma(L))
$$
over integers (existence for large $n$ follows below). We give an unconditional fractional estimate within $4+o(1)$, and a limiting law. A simplification with bounded error uses RH only where indicated.

For each unprotected prime $p$, make an item for every exponent step $k\ge1$, of weight and value
$$
w_p=\log p/\log n,\qquad
v_{pk}=n\log(F(p^k)/F(p^{k-1})).
$$
Call items with $p^k\le n$ old, others new. Sort by decreasing density $v_{pk}/w_p$, filling up to the total old weight, taking a fraction of the last item if necessary. Let $U$ be the resulting value minus the total old value. Then
$$
U-4-o(1)\le E(S)\le U.
$$

Indeed $n(1-1/p)p^{-k}\le v_{pk}\le np^{-k}$ by bounding the log increment between the increment of $F$ divided by its final and initial levels. Values strictly decrease with $k$ at each prime. Old density is at least $d=n/(n+1)$: for $p\le x$ use $w_p\le1/2$, otherwise $v_{p1}\ge n/(p+1)$. Hence we only need items of density at least $d$, finitely many since they have $p^k\le(n+1)\log n/\log 2$; moreover $p>n$ is excluded as $w_p>1$. The last used density $\lambda$ is at least $d$. Greedy filling is optimal even allowing fractions: subtract $\lambda$ times weight from each value and the solution takes all positive surpluses and no negative ones, at full capacity. Every candidate integer uses less weight, and the value difference tracks $n\log(F(m)/F(L))$, proving the upper bound.

There are $O(P)$ new items of density at least $d$. For $p\le n^{1/3}$ there are $O(n^{1/3}\log n)$ by the power bound. For larger primes $p^k\le 3(n+1)$ by the weight bound, so $k\le3$ for large $n$, and $k\ge2$, hence the claim by the prime number theorem $\pi(z)\sim z/\log z$ (e.g. Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), Thm. 5.1). Their weight is thus $O(P)$ too, equal in the case of the selected new portions to the old weight displaced.

Consequently at least three fully selected old primes lie in $((1-\epsilon)n,n]$ for every fixed $0<\epsilon<1/2$ and sufficiently large $n$: by the same prime number theorem there are $\gg_\epsilon n/\log n$ before exclusions and each has weight over $1/2$. Taking the largest three, they are $n(1-o(1))$, with values and densities $1+o(1)$. Hence $\lambda=1+o(1)$.

Discard any fractional part (loss at most $\lambda$), then discard these three primes. The rest specifies an integer $M$ upon restoring protected powers, since selected steps form initial segments. Now $R=L/M\ge(n/2)^3$. Take a prime $t\notin S$ in $[R-R^{3/5},R)$. This exists by Alweiss and Luo, Bounded gaps between primes in short intervals, arXiv:1707.05437v1, Cor. 1.2 with $\delta=3/5$: even just counting distinct first primes of the pairs gives $\gg R^{3/5}/(\log R)^k$ primes for some fixed $k$, more than $CP+1$ (one endpoint can be lost). Then $Mt$ works for the lower estimate since $F$ does not decrease and $n\log(t/R)\ge -O(nR^{-2/5})=-o(1)$.

**Simplified estimate.** Put $V=\sum_{\rm new}(v_{pk}-w_p)_+$, with positive part notation. We have
$$
E(S)=V+o(P)\quad\text{unconditionally},\qquad E(S)=V+O(1)\quad\text{under RH}.
$$
Indeed by subtracting the capacity charge,
$$
U=\sum_{\rm new}(v_{pk}-\lambda w_p)_+
 +\sum_{\rm old}(\lambda w_p-v_{pk})_+.
$$
The first term differs from $V$ by $O(P|\lambda-1|)$, and the second is $O(P(\lambda-d))$ by the displaced weight bound (strictly sub-threshold items are fully displaced). Under RH the three retained primes above can be taken in $(n-4x\log n,n]$. In fact Carneiro, Milinovich and Soundararajan, Fourier optimization and prime gaps, arXiv:1708.04122v2, Thm. 3 (1.13), $\alpha=1$, implies more than $\sqrt z$ primes in $(z,z+3\sqrt z\log z]$ for all sufficiently large $z$, by monotonicity since the infimum is below 3. Take $z=n-4x\log n$; exclusions and displacements cost only $O(P)=o(x)$ primes here. Thus $\lambda\le1+O((\log n)/x)$ from their densities, as required.

**Limiting law.** For fixed $\alpha\ge0$,
$$
\lim_{n\to\infty}\frac{\min_{|S|\le\alpha P} E(S)}{P}
= \int_{\min(1+\alpha,\sqrt2)}^{\sqrt2} (t^{-2}-1/2)\,dt .
$$
It holds also if protection is restricted to odd primes. Indeed the small-prime new items ($p\le n^{1/3}$) of density at least one contribute $o(P)$ since each has value at most one. For larger primes the $k=3$ items of such density have $p\le(3(n+1))^{1/3}$, also negligible. Only $k=2$, $x<p\le2x$ remains relevant. Here uniformly $v_{p2}=n/p^2+O(1/x)$ by the two increment bounds, and $w_p=1/2+O(1/\log n)$. Thus up to $o(P)$ the optimum is the sum over unprotected primes in this range of $((p/x)^{-2}-1/2)_+$. Its minimum deletes the first $\lfloor\alpha P\rfloor$ primes available there, or all if fewer. For $1\le a<b\le2$ the count in $(ax,bx]$ divided by $P$ tends to $b-a$ by the prime number theorem. Hence after deletion the normalized count in $(x,bx]$ tends to $(b-1-\alpha)_+$. Bounding the continuous summand by its extrema on each subdivision interval and letting the mesh tend to zero gives the integral.

In particular, allowing protection of 2, the minimum number of primes needed to prevent **every** strict improvement is $(\sqrt2-1+o(1))P$. The lower bound follows from positivity of the integral below that threshold. For the upper bound protect every prime having any new item of density $>d$. The preceding item counts (using cutoff $d$) leave only $o(P)$ such primes apart from $k=2$, where $p>x$ and $n/p^2\ge v_{p2}>d/2$, giving at most $(\sqrt2-1+o(1))P$ by the prime number theorem. Remaining new value per weight never exceeds old value per weight at the exchange boundary: each new density is at most $d$ and each old one at least $d$. Hence no decrease of total weight can increase $F$, let alone $\sigma$.
