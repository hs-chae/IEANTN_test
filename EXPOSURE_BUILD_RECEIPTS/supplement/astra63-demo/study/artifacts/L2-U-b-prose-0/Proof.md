# Protected improvements of an initial-segment LCM

Let $L=\mathrm{lcm}(1,\ldots,n)$ and $\sigma$ be the positive divisor sum.
For every integer $n\ge11562^2$ and every set $S$ of at most six primes
(**even 2 is allowed**), at least $n^2/100$ distinct positive integers $m<L$
have all the prescribed valuations $v_s(m)=v_s(L)$ and satisfy
$$\sigma(m)>(1+20/n)\sigma(L).$$
With up to sixty primes one can still obtain $1+2/n$, with at least $n^7/1000$ witnesses.

## Transfer theorem

Write $x=\sqrt n$, $n>1$. Given $A,B\ge1$ with $Ax<n/B$,
suppose there are $u$ primes outside $S$ in $(x,Ax]$ and $v$
outside $S$ in $(n/B,n]$ (counts may be lower bounds).
For $h=|S|$, define
$$
D=\frac{n^{v-u/2}}{A^u B^v},\qquad
F=\frac{u}{A^2+A/x+1/n}-vB.
$$
For any $0<H<D$, at least
$$H/(h+1)-2^h$$
distinct positive $m<L$ preserve the valuations on $S$ and satisfy
$$\log(\sigma(m)/\sigma(L))>F/n-H/(D-H).$$
In particular if every $(y,by]$ for real $y\ge T$ contains at least $K$
primes, use $A\ge b^a,B\ge b^d$ for positive integers $a,d$, $b>1$,
$x\ge T$, $u\le aK-h$, $v\le dK-h$, subject to the separation above.
Indeed adjoining the consecutive geometric intervals from $x$ upwards
and $n$ downwards gives the counts, with every lower endpoint at least $T$.

**Proof.** Form products $P,Q$ of respectively $u,v$ such primes.
Each prime used occurs exactly once in $L$ since it exceeds $x$.
Set $R=Q/P\ge D$ and take
$$m=(L/Q)P r,\qquad R-H\le r<R,$$
with $r$ an integer avoiding all prime divisors in $S$.
These are positive, distinct, below $L$ and preserve the protected valuations.
By inclusion-exclusion the count differs from $H\prod_{s\in S}(1-1/s)$
by at most $2^h$: multiples of each subset product have count within one
of length divided by that product. In increasing order the $i$-th prime in
$S$ is at least $i+1$, giving the asserted count.

The function $f(k)=\sigma(k)/k$ is multiplicative and nondecreasing
under divisibility by the product formula with local factors $\sum_{j=0}^{v_p(k)}p^{-j}$.
Thus multiplying by $r$ costs nothing in $f$, even with overlaps.
Raising $p\mid P$ from exponent one to two gains
$\log(1+1/(p^2+p))\ge1/(p^2+p+1)$ in $\log f$;
deleting $q\mid Q$ costs $\log(1+1/q)<B/n$.
Finally $\log(m/L)\ge\log(1-H/D)>-H/(D-H)$, proving the claim.

## Numerical application

Use the granted occupancy theorem with $(T,b,K)=(11562,101/100,9)$.
The following rows give rational choices (the first column bounds $h$):
$$
\begin{array}{c|rr|rr|rr|r|r}
h_{\max}&a&d&A&B&u&v&j&c\\\hline
6&14&8&1.15&1.083&120&65&3&20\\
60&14&12&1.15&1.13&66&42&8&2
\end{array}
$$
Direct powering gives $b^a<A$, $b^d<B$, and
$A^uB^v<(10^8)^{v-u/2-j}$ in both rows, so $D>n^j$.
Separation and the count inequalities hold immediately. In each row
$$F>u/1.323-vB>c+1/8.$$
Take $H=n^{j-1}/10$, so $nH/(D-H)<1/8$.
The multiplicities follow from
$n^2/70-64\ge n^2/100$ and $n^7/610-2^{60}\ge n^7/1000$
for $n>10^8$. Exponentiating proves both assertions.

## Growing protection and sharp asymptotics

For these extensions only, use the unconditional estimate of P. Dusart,
*Explicit estimates of some functions over primes*, Ramanujan J. 45
(2018), 227–251, Corollary 5.2 (5.3): for $z\ge599$, $w=\log z$,
$$
(1+1/w)z/w\le\pi(z)\le(1+1.2762/w)z/w.
$$
Put $l=\log x$, $M=x/l$.

**Effective growth.** Throughout the same range $x\ge11562$, for
$h\le .02M$ one can take $c=.02M$, with at least $\exp(.03M)$ witnesses.
Here $l>9$, $M>1200$, and $\log n/M=2l^2/x<.017$ by monotonicity
and $9<\log11562<9.6$ (or the exponential series).

Indeed, for $t=1.1,1.2,1.3$ the count in $(x,tx]$ divided by $M$ is at least
$$
t-1-\frac{1.2762-t(2-t)}9-\frac{2t(t-1)}{81},
$$
respectively greater than $.065,.158,.249$. This follows by using
$\log t\le t-1$ and $(1+z)^{-i}\ge1-iz$ for $z\ge0$, $i=1,2$,
in the lower estimate at $tx$, then subtracting the upper at $x$.
Select the first $u=\lfloor.22M\rfloor$ unprotected primes above $x$.
Their first $\lfloor.04M\rfloor$ are at most $1.1x$,
their first $\lfloor.13M\rfloor$ at most $1.2x$, and all at most $1.3x$.
Select $v=\lceil.118M\rceil$ unprotected primes in $(n/1.05,n]$:
before exclusions its count divided by $n/\log n$ is at least
$(1-1/1.05)(1+1/\log n)-1.2762/\log n>.029$,
more than sufficient since $n/\log n=xM/2$.

Use the transfer construction with $H=R/n$. We have
$$
\log R\ge .008M\log n-.3u-.05v>.072M.
$$
Thus $H>e^{.055M}$ and the count exceeds $e^{.035M}-e^{.02M}>e^{.03M}$
since $h+1\le2^h\le e^{.02M}$.
The three successive groups contribute at least $.825,.693,.590$
per prime respectively to $n$ times the gain in $\log f$,
using $1/(t^2+t/x+1/n)$. Applying these decreasing weights to the three
prefix counts (rounding down loses at most $.825$ in total), we get
$$
n\log(\sigma(m)/\sigma(L))\ge
(.04\cdot.825+.09\cdot.693+.09\cdot.590)M-.825
-1.05(.118M+1)-n/(n-1)>.02M.
$$

**Asymptotic protection profile.** Let $G(n,S)$ be the maximum of
$n\log(\sigma(m)/\sigma(L))$ over all positive $m<L$ satisfying the
valuation constraints. For any fixed $C>0$, uniformly for $h\le CM$ as
$n\to\infty$,
$$
G(n,S)=
\sum_{\substack{x<p\le\sqrt2 x\\p\notin S}}
\left(\frac{n}{p^2}-\frac12\right)+O_C(M/l),
$$
where the sum is over primes. In particular for fixed $\alpha\ge0$, putting
$b_*=\min(1+\alpha,\sqrt2)$,
$$
\min_{|S|\le\alpha M}G(n,S)
=M\left(1/b_*+b_*/2-\sqrt2\right)+O_\alpha(M/l).
$$
This holds also with protection restricted to odd primes.

For the upper bound price a unit of log size at
$\lambda=\log(1+1/n)/\log n$. The change in $\log f(k)-\lambda\log k$
from $L$ to $m$ dominates the change in $\log\sigma$, since $m<L$.
Deleting any exponent step $a$ present in $L$ is unprofitable:
the step's log-factor increment
$$
\delta_{p,a}=\log\left(1+p^{-a}/\sum_{i=0}^{a-1}p^{-i}\right)
$$
is at least $\lambda\log p$. For $a=1$ this follows by $p\le n$,
and for $a\ge2$ the increment is at least
$\log(1+1/(2n))\ge\tfrac12\log(1+1/n)$ since $p^a\le n$,
while $p\le x$. Adding a first power above $n$ is likewise unprofitable.
Among added second powers ($p>x$), those with $p>2x$ have
$n\delta_{p,2}\le n/p^2<1/4$ and price $n\lambda\log p>1/4$.
For $x<p\le2x$ their net scaled contribution is at most
$n/p^2-1/2+O(1/n)$, since $n\log(1+1/n)\ge1-1/n$.
Taking positive parts outside $S$ yields at most the displayed sum plus
$O(x/n)$. All added higher powers together, even ignoring price, contribute
at most
$$n\sum_p\sum_{a\ge3,\ p^a>n}p^{-a}=O(n^{1/3})=O(M/l):$$
for $p\le n^{1/3}$ the scaled inner sum is at most two, and above that
cutoff bound by $2n/p^3$ and sum over integers by integral comparison.

For the lower bound take all $u$ primes in the displayed sum for $P$.
Here $u=O(M)$ by the cited bounds. There are enough unprotected primes
in $(n/(1+1/l),n]$ for $Q$: the same subtraction as in the effective
growth proof gives a count before exclusions of at least
$$
\frac n{2l}\left(\frac{1+1/(2l)}{l+1}-\frac{1.2762}{2l}\right),
$$
which divided by $M$ tends to infinity. Choose
$$
v=\left\lceil\frac{u\log(\sqrt2 x)+\log(n(h+1)2^{h+1})}
{\log(n/(1+1/l))}\right\rceil
=u/2+O_C(M/l),
$$
by $\log n=2l$, $h\le CM$. Then $R\ge n(h+1)2^{h+1}$,
so $H=R/n$ permits at least one witness. Each raised prime gives scaled
gain at least $n/p^2-O(1/x)$, each deletion costs at most $1+1/l$,
and rounding costs at most $n/(n-1)$. This proves the profile.

Finally, the largest summands are the earliest primes above $x$,
so the worst protection in the sum removes the first $\lfloor\alpha M\rfloor$
or all if fewer. For $1\le t\le\sqrt2$ the cited bounds give
$\pi(tx)-\pi(x)=(t-1)M+O(M/l)$ uniformly. Thus replacing the removal
by a cutoff at $b_*x$ changes the sum by $O(M/l)$.
For $g(t)=t^{-2}-1/2$, writing $g(t)=\int_t^{\sqrt2}2s^{-3}\,ds$
and summing shows the remaining sum equals
$M\int_{b_*}^{\sqrt2}g(t)\,dt+O(M/l)$
by the same count estimate. Evaluation gives the claimed minimum.
