# Surplus below an LCM with fixed prime exponents

Write $L=\operatorname{lcm}(1,\ldots,n)$ for integer $n$, and $F(m)=\sigma(m)/m$.
All results here are unconditional. In particular, at **every** $n\ge9968^2$ and for
**any four or fewer primes** (even 2 is allowed), there are at least $10^8$
different integers
$$
 (1-1/(10n))L\le m<L,\qquad
 \sigma(m)>(1+36/n)\sigma(L)
$$
matching all the specified valuations. Primes exceeding $n$ are not excluded
from the specifications.

## An occupancy transfer theorem

Suppose $r>1$, $T\ge2$, integer $K\ge1$, and every
$(y,ry]$, real $y\ge T$, contains at least $K$ primes. Let $S$ be any
set of at most $s$ primes ($s$ a nonnegative integer). Take positive integers
$a,b$ and put
$$
 d_i=\lceil(i+s)/K\rceil,\quad U_i=r^{d_i},\quad
 H=\sum_{i=1}^a d_i+\sum_{j=1}^b d_j,\quad D=2b-a-2.
$$
Suppose $D\ge0$, $U_a U_b<T$, and choose $0<\delta\le1$. Define
$$
 C=(1-2/T)\sum_{i=1}^a U_i^{-2}-\sum_{j=1}^b U_j-2\delta.
$$
Then at each $x=\sqrt n\ge T$, at least
$$
 \frac{\delta x^D}{(s+1)r^H}-2^s
$$
distinct positive integers $m$ in $[(1-\delta/n)L,L)$ satisfy
$v_p(m)=v_p(L)$ for $p\in S$ and $\sigma(m)/\sigma(L)>1+C/n$.

**Proof.** Choose the first $a$ primes $p_i>x$ outside $S$ in increasing
order and the largest $b$ primes $q_j\le n$ outside $S$ in decreasing order.
Indeed, $p_i\le xU_i$ and $q_j>n/U_j$: concatenate respectively
$d_i$ or $d_j$ disjoint occupancy intervals starting at $x$ or ending
at $n$. The lowest starting point in the second construction is
$n/U_b>x\ge T$. Thus $x<p_i<q_j\le n$ for every pair, and all these
primes occur to exponent one in $L$.

Put $P=\prod p_i$, $Q=\prod q_j$, $A=Q/P>x^{2b-a}/r^H$.
Take
$$
 m=(L/Q)P t,\qquad (1-\delta/n)A\le t<A
$$
for each integer $t$ not divisible by any prime of $S$. This gives the
claimed range and valuations, with no repetition. In any such half-open
interval of length $h$, inclusion-exclusion counts at least
$h\prod_{p\in S}(1-1/p)-2^{|S|}$ allowed integers: the count of multiples
of each squarefree product differs from length divided by product by at
most one. Since the $i$th smallest protected prime is at least $i+1$, the
product is at least $1/(s+1)$. Substitution gives the multiplicity bound.

By unique factorization $F$ is the product of
$1+1/p+\cdots+1/p^e$ over prime powers exactly dividing its argument;
hence multiplication by $t$ can only increase it weakly, even with overlaps.
Consequently
$$
 \log\frac{\sigma(m)}{\sigma(L)}
 \ge \log(1-\delta/n)
 +\sum_i\log(1+1/(p_i^2+p_i))-\sum_j\log(1+1/q_j).
$$
The first term is at least $-2\delta/n$ by integration. Each gain is at
least $1/(p_i^2+p_i+1)\ge(1-2/T)/(nU_i^2)$, using
$\log(1+z)\ge z/(1+z)$ for $z\ge0$ and
$(1+1/p_i+1/p_i^2)^{-1}\ge1-2/T$. Each loss is strictly less than
$U_j/n$. Exponentiating proves the assertion. $\square$

**Specializations.** Use the granted unconditional seven-prime occupancy
statement for $T=9968$, $r=101/100$, and set $\delta=1/10$.
The following rows give lower bounds $c$ for $C$ and $M$ for the
multiplicity throughout the range.

| $s$ | $a$ | $b$ | $H$ | $c$ | $M$ |
|---:|---:|---:|---:|---:|---:|
|4|180|94|3238|36|$10^8$|
|30|150|80|3165|21|$10^{15}$|
|60|130|72|3409|7|$10^{30}$|
|80|130|72|3986|$1/10$|$10^{27}$|

Here $d_a+d_b\le60$ and $r^{60}<2$. For explicit rational
verification, starting with $h=u=v=0$ iterate $i=1,\ldots,a$:
add $d_i$ to $h$ and $(100/101)^{2d_i}$ to $u$; if $i\le b$
also add $d_i$ to $h$ and $(101/100)^{d_i}$ to $v$. Then $h=H$,
$1000(u-v)$ exceeds respectively $36280,22160,7760,360$, and $u\le180$.
Finally the integer comparisons are
$9968^D 100^H>10(s+1)(M+2^s)101^H$ in all four rows.

## Sharp asymptotic protection law

One can also find the leading **optimal** surplus, even when the number
of protected valuations grows. Put $\ell=\log n$, and let $B(n,S)$ be the
maximum of $\sigma(m)/\sigma(L)-1$ over positive $m<L$ matching $S$.
For any fixed $B_0>0$, uniformly for $|S|\le B_0 x/\ell$ and sufficiently
large $n$, the maximum exists and
$$
 B(n,S)=\frac1n\sum_{\substack{x<p\le\sqrt2 x\\p\notin S}}
 \left(\frac{n}{p^2}-\frac12\right)
 +O_{B_0}\left(\frac1{x\ell^2}\right). \tag{1}
$$
All sums indexed by $p$ are over primes. In particular for fixed
$\alpha\ge0$ and $z=\min(1+\alpha/2,\sqrt2)$,
$$
 \lim_{n\to\infty}x\ell\min_{|S|\le\lfloor\alpha x/\ell\rfloor}B(n,S)
 =2/z+z-2\sqrt2. \tag{2}
$$
The minimum can equally be restricted to sets of odd primes. Thus the
fixed-budget constant on this scale is $3-2\sqrt2$; the leading gain
can be wiped out at budget coefficient $2(\sqrt2-1)$.

**Prime estimates.** The only outside theorem needed for this section is
P. Dusart, “Explicit estimates of some functions over primes,”
*Ramanujan J.* **45** (2018), 227–251, Theorem 4.2
(doi:10.1007/s11139-016-9839-4), the row
$|\sum_{p\le y}\log p-y|<3.965y/\log^2 y$ for $y\ge2$.
By subtraction and division by the extreme log weights, for fixed
$0<u<v$ the count in $(ux,vx]$ is
$(2(v-u)+o(1))x/\ell$, and the count in $((1-1/\ell)n,n]$
is $(1+o(1))n/\ell^2$. In the latter subtraction the total error
is $O(n/\ell^2)$ before dividing by weights.

**Upper bound.** Price each unit of log size at
$\lambda=\log(1+1/n)/\ell$. For $m<L$,
$$
 \log(\sigma(m)/\sigma(L))
 \le \log(F(m)/F(L))-\lambda\log(m/L).
$$
The right side separates over primes. The increment of $\log F$ on adding
the $k$th copy of $p$ is
$$
 g(p,k)=\log\left(1+\frac{1-1/p}{p^k-1}\right).
$$
No removal from $L$ can contribute positively after pricing. For $k=1$
this follows from $g(p,1)=\log(1+1/p)\ge\lambda\log p$ if $p\le n$.
For $k\ge2$ and $p^k\le n$ we have
$g(p,k)\ge(1-1/p)/(p^k-1/p)\ge1/(2n)\ge\lambda\log p$.
No addition for $p>n$ helps either, by the first-copy formula and
decrease in $k$.

For $p\le n^{1/3}$ all additions beyond $L$ together per prime
give at most $4/n$ even before pricing: sum $g(p,k)\le2/p^k$
starting at the first $p^k>n$. For $p>n^{1/3}$ the terms with
$k\ge3$ similarly total $O(\sum_{j>n^{1/3}}j^{-3})=O(n^{-2/3})$
over integer $j$. Thus, up to $O(n^{-2/3})$, only second copies
for $x<p\le n$ outside $S$ can help. For $p>2x$,
$g(p,2)<1/p^2<\lambda\log p$ for large $n$.
In $(x,2x]$ we have uniformly
$$
 g(p,2)-\lambda\log p=1/p^2-1/(2n)+O(1/(n\ell))
$$
by the elementary log bounds used above and $\log p=\ell/2+O(1)$.
Sum the positive parts (taking positive parts changes errors by at most
their absolute values) over $O(x/\ell)$ primes to get the desired upper
bound for the log ratio.

**Attainment to leading order.** Take $P$ the product of all $a$
primes in the sum in (1), possibly empty. With $s=|S|$, multiply
distinct primes outside $S$ from $((1-1/\ell)n,n]$ into $Q$, initially
one, stopping as soon as
$$
 Q/P\ge n(s+1)2^{s+1}.
$$
There are enough such primes: the required log mass is
$a\ell/2+O(a+\ell+s)=O_{B_0}(x)$, versus available mass
asymptotic to $n/\ell$ after exclusions. Overshoot in log is at most
$\ell$, so the number $b$ used satisfies
$b=a/2+O_{B_0}(1+x/\ell^2)$ by dividing by log weights
$\ell+O(1/\ell)$. As before take $m=(L/Q)Pt$ with
$(1-1/n)Q/P\le t<Q/P$ avoiding every protected prime. The
inclusion-exclusion lower bound is at least $2^s$, guaranteeing existence.
Each removal costs at most $(1+O(1/\ell))/n$ in $\log F$, each
second copy gains $1/p^2+O(x^{-3})$, and the log size loss is at most
$2/n$. This gives the reverse bound within the error of (1).
Since the main term is $O(1/(x\ell))$, passing from log to ratio minus
one changes the maximum by $O(1/(x\ell)^2)$, proving (1).

Finally the sum is minimized by protecting in increasing order starting
just above $x$, up to the budget or exhaustion, since the weights
decrease. By the interval counts this differs within the summation
interval from deleting through $zx$ by $o(x/\ell)$ primes. The
minimum exists since only finitely many primes can affect candidates
or $L$. After scaling, the remaining sum converges to
$2\int_z^{\sqrt2}(t^{-2}-1/2)\,dt$: bound the continuous integrand
by its extrema on fixed partition intervals, apply the counts, then
refine. Evaluation proves (2). $\square$
