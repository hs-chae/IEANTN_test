# Stability of a divisor-sum improvement under fixed valuations

Write $L=\operatorname{lcm}(1,\ldots,n)$ and $\sigma(d)=\sum_{e\mid d}e$
(positive divisors). Call a positive integer admissible if it is strictly
below $L$ and has the same valuations as $L$ on a given set $S$ of
primes. Even 2 may belong to $S$.

**Result.** Under the supplied occupancy theorem, for every integer
$n\ge9968^2$ and $|S|\le10$, more than $n^3/100000$ admissible integers
satisfy
$$\sigma(m)>(1+5/n)\sigma(L).$$
We also determine the asymptotically optimal gain, uniformly for sets of
size $O(\sqrt n/\log n)$.

### A parameter rule

Suppose every $(y,hy]$, $y\ge T\ge2$, contains at least $K$ primes,
where $h>1$. Choose positive integers $u,v$ and real bounds
$B\ge h^u$, $D\ge h^v$. Suppose
$$\sqrt n\ge T,\qquad BD<\sqrt n,\qquad
|S|\le k,\qquad 0\le a\le uK-k,\quad 1\le r\le vK-k$$
with integral counts. For $0<\delta<1$ put
$$H=\frac{n^{r-a/2}}{D^r B^a},\qquad
G=(1-\delta)(1-D/n)^r
\left(1+\frac{1}{B^2 n+B\sqrt n}\right)^a.$$
There are at least $\delta H/2^k-2^k$ admissible $m$ with
$\sigma(m)/\sigma(L)>G$. Thus any $c\le n(G-1)$ works when the count
bound is positive.

Indeed, consecutive multiplicative intervals starting at $\sqrt n$ and
at $n/h^v$ give respectively $a$ available primes $q$ in
$(\sqrt n,B\sqrt n]$ and $r$ available primes $p$ in $(n/D,n]$,
all outside $S$; the second starting point exceeds $\sqrt n$.
The bands are disjoint. Every selected prime occurs exactly once in
$L$, since the exponent is the largest nonnegative integer whose prime
power is at most $n$. Let $Q,P$ be the products of the $q,p$
respectively and $X=P/Q\ge H$. Use
$$m=(L/P)Q t,\qquad (1-\delta)X\le t<X,$$
where $t$ is an integer avoiding all prime divisors in $S$.
These choices are admissible and distinct. For each product $d$ of a
subset of $S$ the count of multiples in this half-open interval differs
from $\delta X/d$ by at most one (subtract ceilings). Inclusion-exclusion
gives at least $\delta X\prod_{s\in S}(1-1/s)-2^k$ choices, as required.

Put $F(d)=\sigma(d)/d=\sum_{e\mid d}1/e$. This increases weakly under
divisibility and factors into geometric sums by unique factorization.
Thus multiplication by $t$ cannot hurt $F$, even if factors overlap.
Deleting $p$ multiplies it by $p/(p+1)>1-D/n$, and doubling the
exponent of $q$ multiplies it by $1+1/(q^2+q)$. Since $m/L=t/X$,
this proves the rule. The proof also works directly with available
band counts instead of occupancy.

### Numerical application

Use the granted unconditional statement with $T=9968$, $K=7$,
$h=101/100$. Take $u=v=6$, $B=D=1.063$,
$k=10$, $a=32$, $r=20$, $\delta=1/n$.
Direct powering gives $h^6<B$, $B^{52}<32$, so $H>n^4/32$.
The count exceeds $n^3/32768-1024>n^3/100000$.
Since $B^2+B/\sqrt n<1.132$, the per-prime addition exceeds $.88/n$.
By the binomial lower bound $(1+x)^j\ge1+jx$ for $x\ge-1$
(by induction), combining the two loss terms first gives
$$G\ge(1-22.26/n)(1+28.16/n)>1+5/n,$$
the last inequality following from $.90n>22.26\cdot28.16$.

### Sharp large-scale law

Let $M=\sqrt n/\log n$, using natural logarithms. For each fixed
$A\ge0$, uniformly for $|S|\le AM$, the admissible set is nonempty
for sufficiently large $n$, and the maximum $R(n,S)$ of
$\sigma(m)/\sigma(L)$ over it satisfies
$$n(R(n,S)-1)=
\sum_{\substack{\sqrt n<q\le\sqrt{2n}\\ q\notin S}}
\left(\frac n{q^2}-\frac12\right)+o(M), \tag{1}$$
where $q$ runs over primes. In particular, if $b=\min(1+A/2,\sqrt2)$,
$$\lim_{n\to\infty}\frac nM
\left(\min_{|S|\le AM} R(n,S)-1\right)
=2\int_b^{\sqrt2}(x^{-2}-1/2)\,dx
=2/b+b-2\sqrt2.$$
Only primes at most $L$ matter to the minimum. In particular the
fixed-budget constant on this scale is $3-2\sqrt2$.

**Upper bound.** Put $\lambda=1/((n+1)\log n)$.
Since $m<L$, the log ratio is bounded above by the change from $L$
to $m$ in $\log F(d)-\lambda\log d$. The marginal change on raising
a prime exponent from $j-1$ to $j$ is
$$\log\left(1+\frac1{p+\cdots+p^j}\right)-\lambda\log p.$$
These changes decrease in $j$. None of those already taken at $L$
is negative: for $p^j\le n$ the log term is at least
$1/(1+p+\cdots+p^j)$ by integration. For $j=1$ this is at least
$1/(n+1)$, and for $j\ge2$ it exceeds $1/(2n)$ while
$\log p\le(\log n)/2$. Thus removals give no positive contribution.

For $p>n$ even the first log term is at most $1/(n+1)$ so there
is no gain. For $p\le n^{1/3}$ the remaining log terms sum to at most
$2/n$ per prime, by summing $p^{-j}$ over $p^j>n$.
For $n^{1/3}<p\le\sqrt n$ they sum to at most $2/p^3$ per prime.
Together these contribute $O(n^{-2/3})=o(M/n)$ by integral comparison.
For $\sqrt n<p\le n$, terms from $j=3$ on similarly total $O(1/n)$.
The second marginal is at most $1/p^2-1/(2(n+1))$, nonpositive
for $p^2\ge2(n+1)$. For $p^2\le2n$ this bound is
$1/p^2-1/(2n)+O(n^{-2})$; the intervening strip contributes
$O(n^{-2})$ per prime at most. Protected primes contribute nothing.
This proves the upper bound in (1) for $n\log R$.

**Matching construction.** Use only the unconditional prime number
theorem $\pi(x)\sim x/\log x$ (for instance P. Dusart, *Explicit
estimates of some functions over primes*, Ramanujan J. 45 (2018),
227–251, Corollary 5.2, (5.3), both bounds applicable for $x\ge599$).
Take all $a$ unprotected primes in the sum in (1) as the $q$;
$a\le2M$ eventually by that theorem. Set
$$r=\lceil a/2+C M/\log n\rceil,\qquad C=10(A+1).$$
Take the $r$ largest unprotected primes up to $n$ as the $p$.
Uniformly these are $n(1+o(1))$, since for every fixed
$0<\epsilon<1$ the last $\epsilon n$ of the range contains
$\sim\epsilon n/\log n$ primes, far more than $AM+r$.

With the same products as before,
$$\log X\ge(r-a/2)\log n-r\log 2-(a/2)\log 2
\ge(C-3\log 2)M$$
eventually since $r\le2M$ and $p>n/2$.
Thus $X/n>4^{|S|}$ eventually, and the counting argument with
$\delta=1/n$ supplies $t$ even when $a=0$.
Taking logs in the construction gives
$$n\log R\ge n\log(1-1/n)
-\sum_p n\log(1+1/p)+\sum_q n\log(1+1/(q^2+q)).$$
The first term is bounded, each subtracted term is $1+o(1)$,
and each added term is $n/q^2+o(1)$ uniformly, by
$z/(1+z)\le\log(1+z)\le z$ for $z>-1$.
Since $r=a/2+o(M)$, this matches the upper bound.
Exponentiation gives (1) since $\log R=O(M/n)=o(1)$.

Finally the sum is minimized by protecting the first
$\lfloor AM\rfloor$ primes of the band, or all if fewer, because the
weights decrease. In any fixed scaled subinterval $(s,t]$ of
$[1,\sqrt2]$ the number of primes with $s<q/\sqrt n\le t$ is
$(2(t-s)+o(1))M$ by the prime number theorem. Thus deleting up to
$b\sqrt n$ instead changes the optimal deletion count by $o(M)$,
with nested deletions and bounded weights. Upper and lower Riemann
sums on the remaining interval give the stated integral.
