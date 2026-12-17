# Stable improvements of the initial LCM

Let $L=\operatorname{lcm}(1,\ldots,n)$ and call $0<m<L$ admissible for a finite set $S$ of primes if $v_s(m)=v_s(L)$ throughout $S$. Integers are understood for $n,m$. Write $x=\sqrt n$.

## Transfer rule

Suppose at least $K$ primes occur in $(y,ry]$ for every real $y\ge T$, where $r>1$. Take positive integers $a,b$ with
$$
x\ge\max(T,10000),\qquad r^a\le1.16,\qquad r^{-b}\ge .93.
$$
For any integer $d\ge6$ with
$$
|S|\le3d,\qquad aK\ge12d+|S|,\qquad bK\ge7d+|S|,
$$
there are at least $n^{d/2}$ distinct admissible $m$ with
$$
\sigma(m)>(1+d/n)\sigma(L),\qquad m>(1-1/(20n))L.
$$
Even 2 may be protected.

Indeed, the disjoint consecutive bands starting at $xr^j$ for $0\le j<a$, and those starting at $nr^{-j}$ for $1\le j\le b$, supply respectively at least $12d$ and $7d$ unprotected primes in
$$
(x,1.16x],\qquad (.93n,n].
$$
These two counts alone suffice. Choose exactly those numbers of primes, denoting the first by $p$, the second by $q$, with products $P,Q$ respectively. They are disjoint and have exponent one in $L$.

For any real interval $(A,B]$ of length $H$, the number of integers avoiding divisibility by all $s\in S$ is at least
$$
H2^{-|S|}-2^{|S|}.
$$
Indeed expand the product of the indicators $1-\mathbf1_{s\mid u}$; for each subset the count of multiples of its product differs from length divided by that product by less than one, and the main density is $\prod(1-1/s)$.

Write $D=Q/P>(n/16)^d$ since $.93^7/1.16^{12}>1/16$. For each avoiding integer $u$ in
$$
((1-1/(20n))D,D]
$$
use $m=(L/Q)Pu$. Equality $u=D$ is impossible by coprimality. These distinct integers meet the size and protection conditions. Their number is at least
$$
\frac{(n/128)^d}{20n}-8^d\ge n^{d/2},
$$
since $(\sqrt n/128)^d\ge40n$ (check $d=6,n=10^8$ and use monotonicity after dividing by $n$), and $8^d\le n^{d/2}$.

By unique factorization $h(m)=\sigma(m)/m$ is a product of $1+1/p+\cdots+1/p^e$ at local exponents $e$, hence increases under divisibility. Raising one to two gains a factor $1+1/(p(p+1))$, and deleting a $q$ retains $1-1/(q+1)$. Thus with $z=d/n$,
$$
\frac{\sigma(m)}{\sigma(L)}
\ge(1-.05z)(1+8.9z)(1-7.6z)>1+z.
$$
Indeed $12/(1.16(1.16+.0001))>8.9$, $7/.93<7.6$, and products of retention factors lose at most the sum of losses by induction. Here $12d\le1.16x$ implies $0<z<.001$, so expansion gives at least $1+1.25z-69z^2$.

With the granted occupancy $(T,K,r)=(11562,9,1.01)$ take $(a,b,d)=(14,7,6)$ (both power tests follow by integer multiplication). Thus **$c=6$**, with at least $n^3$ witnesses, works even for 18 protected primes.

## Growing protection

In fact throughout $x\ge11562$ one can take
$$
R=x/\log x,\qquad d=\lfloor R/125\rfloor\ge9
$$
in the same conclusion for $|S|\le3d$. Logs are natural; $R$ increases and $9<\log11562<10$ (e.g. $2.7<e<2.72$ by its series, summing through degree five and bounding the tail geometrically).

Use P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Corollary 5.3 (5.5), specifically the unconditional bounds
$$
\frac{t}{\log t-1}\le\pi(t)\le\frac{t}{\log t-1.112}
\qquad(t\ge5393).
$$
For $v=\log t-1\ge8$ and $0<h\le.16$, these give
$$
\pi((1+h)t)-\pi(t)
\ge\frac{t}{v}\left(h-\frac{(1+h)h}{8}-\frac{.112}{8-.112}\right).
$$
Indeed $\log(1+h)\le h$ and $1/(1+w)\ge1-w$ for $w\ge0$. At $t=x,h=.16$ the bracket exceeds $.12$, giving $15d$ primes. At $t=.93n,h=7/93$ it exceeds $.04$, giving more than $.04(.93n)/\log n>10d$. The two counts suffice as above.

## Sharp asymptotic stability law

Let $F(n,S)$ denote the maximum of $\sigma(m)/\sigma(L)$ over admissible $m$, and $F_*(n,k)$ its minimum over $|S|\le k$. Only primes up to $L$ matter. The admissible class is nonempty for all sets considered below once $n$ is large: the second band above has more than $k$ primes if $k=O(R)$, so one can delete one. The law holds also if sets are restricted to odd primes.

For any nonnegative integer budget $k=k(n)$ with $k/R\to\alpha\in[0,\infty)$,
$$
\lim_{n\to\infty}\frac nR (F_*(n,k)-1)
=\int_{\min(1+\alpha,\sqrt2)}^{\sqrt2}(t^{-2}-1/2)\,dt .
$$
In particular the unprotected and fixed-budget constant is $3/2-\sqrt2$ on this scale.

We record the counting convention used below. By the same cited bounds, $\pi(cx)/R\to c$ for fixed $c>0$. Hence the sum of a continuous weight $f(p/x)$ on any fixed interval $(a,b]\subset[1,2]$, divided by $R$, tends to its integral, by squeezing between upper and lower step sums. For nonnegative decreasing weights, deleting the first $k$ primes of the interval (or all if fewer) gives the integral starting at $\min(b,a+\alpha)$: deletion up to that point differs by $o(R)$ terms from the prescribed truncated deletion.

**Upper bound.** Price log-size at
$\lambda=\log(1+1/n)/\log n$.
In $\log h-\lambda\log m$, the change on introducing the $j$th copy of a prime $p$ is
$$
\log(1+(1-1/p)/(p^j-1))-\lambda\log p.
$$
This follows by dividing geometric sums. All copies in $L$ have nonnegative change: for $j=1$ the increment before price is $\log(1+1/p)$, and for $j\ge2$ it is at least $\log(1+1/(2n))\ge\tfrac12\log(1+1/n)$ while $p\le x$. First copies beyond $n$ have negative change. Thus $\log(\sigma(m)/\sigma(L))$, bounded above by the difference of the priced expressions since $m<L$, is at most the sum of positive changes on unprotected extra copies.

All extra copies with $j\ge3$ together contribute at most $O(n^{-2/3})=o(R/n)$. Indeed each log increment before price is at most $p^{-j}$ (divide the new term by the old sum and use $\log(1+w)\le w$). For $p\le n^{1/3}$ the tail starts past $n$ in prime powers and sums to at most $2/n$ per prime. For larger bases sum $2/l^3$ over integers $l>n^{1/3}$ and compare with the integral.

Extra second copies require $p>x$, and give negative change for $p>2x$ by $p^{-2}<1/(4n)$ and $\log(1+1/n)\ge1/(2n)$. Uniformly for $x<p\le2x$, their positive parts times $n$ are
$$
\max((p/x)^{-2}-1/2,0)+o(1),
$$
by the exact increment and $\log p/\log n=1/2+O(1/\log n)$. Protecting the first $k$ primes in this interval, truncated as necessary, proves the upper bound for the scaled logarithm by the counting convention.

**Lower bound.** For any of the stated budgets choose as $p$ all unprotected primes in $(x,\sqrt2 x]$, numbering $A$, and put
$$
B=\lceil A/2+R/\sqrt{\log n}\rceil .
$$
Choose $B$ unprotected $q$ in $((1-1/\sqrt{\log n})n,n]$. Indeed the cited bounds give $\pi(t)=t/\log t+O(t/\log^2t)$, so the count is asymptotic to $n/(\log n)^{3/2}$ by subtraction (the lower endpoint's log differs from $\log n$ by $O(1/\sqrt{\log n})$). This dominates $B+k=O(R)$.

With products as before (empty product one),
$$
\log D\ge (B-A/2)\log n-O(R)\ge R\sqrt{\log n}-O(R).
$$
Consequently the same avoiding interval contains integers by the proved count, since $D/(20n)>4^k$ eventually. If $P=1$, discard the right endpoint; the count tends to infinity. Using the same $m$, uniformly in the protected set,
$$
n\log\frac{\sigma(m)}{\sigma(L)}
\ge\sum_p (p/x)^{-2}-B+o(R)
=\sum_p((p/x)^{-2}-1/2)+o(R).
$$
Indeed each scaled log gain is $(p/x)^{-2}+o(1)$, each scaled deletion cost $1+o(1)$, and rounding costs $O(1)$. Deleting the first $k$ weights minimizes the remaining sum. This proves the desired lower bound.

Finally exponentiating preserves the limit since $R/n\to0$.

## Threshold for blocking all improvements

When 2 may also be protected, the minimum number of protections needed to rule out every admissible $m$ with $\sigma(m)\ge\sigma(L)$ is
$$
(\sqrt2-1+o(1))R .
$$
Indeed the law gives the lower bound by taking any fixed $\alpha<\sqrt2-1$. For the upper bound, fix $0<\epsilon<1/2$ and protect every prime in $(x,(\sqrt2+\epsilon)x]$ and every prime at most $(4n)^{1/3}$. All other extra copies have nonpositive priced change for large $n$: for second copies this follows from $p^{-2}\le 1/((\sqrt2+\epsilon)^2n)$ against price at least $\tfrac12\log(1+1/n)$; for third and higher copies use $p^{-3}<1/(4n)$ against price at least $\tfrac13\log(1+1/n)$. Thus the priced expression cannot increase, and smaller size forces strict loss for $\sigma$. The protection count divided by $R$ tends to $\sqrt2+\epsilon-1$, and $\epsilon$ is arbitrary.
