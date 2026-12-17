# Stability of the LCM comparison

Write $L=\mathrm{lcm}(1,\ldots,n)$ for positive integral $n$, $x=\sqrt n$, and $H=x/\log x$ (natural logs, $x>1$). A witness of strength $c$ for a finite set $S$ of primes is an integer $0<m<L$ with the same valuations as $L$ on $S$ and
$\sigma(m)>(1+c/n)\sigma(L)$.

**Occupancy transfer.** Suppose every $(y,dy]$ for real $y\ge T$ contains at least $K$ primes, with $d>1$. Take positive integers $i,j,r$ such that
$$
x\ge\max(T,9968),\quad d^i\le1.15,\quad d^j\le1.11,\quad
7\le r\le x,\quad s=|S|\le3r,\quad
9r+s\le iK,\quad 5r+s\le jK.
$$
Then there are more than $n^{r/5}$ witnesses of strength $r$. Even 2 may be protected.
In particular the granted $(T,d,K)=(9968,1.01,7)$ works with $(i,j,r)=(14,10,8)$ for up to 24 protected primes (the power checks are by integer multiplication). This gives $c=8$ throughout the benchmark range.

**Exchange lemma.** Let $1<A,B$ with $Ax<n/B$. Take $a$ primes in $(x,Ax]$ and $b$ primes in $(n/B,n]$, all distinct and outside $S$, with respective products $P,Q$. Set
$$
Y=Q/P\ge x^{2b-a}/(A^a B^b),\qquad
G=\frac{a}{A(A+1/x)}.
$$
For $0<t<n$, $Bb<n$, if
$$
(1-t/n)(1+G/n)(1-Bb/n)>1+c/n,
$$
the number of witnesses is at least
$$
\frac{tY}{n(s+1)}-2^s.
$$

Indeed take each integer $u$ in $[(1-t/n)Y,Y)$ divisible by no member of $S$. For any positive integer $D$ the count of multiples of $D$ in this interval differs from $tY/(nD)$ by at most one by subtraction of ceilings. Expanding the product of the indicators of nondivisibility gives the claimed lower bound since the main density $\prod_{p\in S}(1-1/p)$ is at least $1/(s+1)$ by bounding the $k$th prime in order in $S$ below by $k+1$.

Every chosen prime has exponent one in $L$, as its square exceeds $n$. Thus
$m=(L/Q)Pu$ is integral, positive, distinct for different $u$, strictly below $L$, and preserves $S$. By choosing prime powers independently in a divisor,
$h(N)=\sigma(N)/N$ is the product of $1+1/p+\cdots+1/p^{v_p(N)}$ over primes. Removing the $b$ primes costs a factor
$\prod_{q\mid Q}(1-1/(q+1))\ge1-Bb/n$, by multiplying out successively. Increasing the exponents at the $a$ primes from one to two gains
$\prod_{p\mid P}(1+1/(p(p+1)))\ge 1+G/n$.
Multiplication by $u$ cannot decrease $h$. Since $m/L=u/Y$, this proves the lemma.

**Proof of transfer.** We need only $9r+s$ primes in $(x,1.15x]$ and $5r+s$ in $(n/1.11,n]$. These counts follow by joining consecutive ratio-$d$ intervals from $x$ upwards and from $n$ downwards, respectively (the lowest starting point in the second stack is at least $n/1.11>x$). Discard $S$ and apply the lemma with $A=1.15,B=1.11,a=9r,b=5r,t=r/10$. Then $G\ge6.75r$ since $A(A+1/x)<4/3$. The left side of the lemma's test is at least
$$
(1+6.75r/n)(1-5.65r/n)>1+r/n
$$
by $r/n\le1/9968$. Also $A^9B^5<6$ and $6^5<x$, so $Y>(x/6)^r>n^{2r/5}$. The count exceeds
$n^{2r/5-1}/40-8^r>n^{r/5}$ since $n^{r/5-1}\ge n^{2/5}>80$ and $n^{1/5}>8$.

**Growing parameters.** In fact for every $x\ge9968$ we can use
$r=\lfloor H/100\rfloor$ and any $s\le3r$, with the same witness count and strength. We use the unconditional bounds of P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Corollary 5.3 (5.5):
$$
\frac{z}{\log z-1}\le\pi(z)\quad(z\ge5393),\qquad
\pi(z)\le\frac{z}{\log z-1.112}\quad(z>e^{1.112}),
$$
where $\pi$ counts primes up to and including its argument.
Here $9<\log9968<9.5$ (e.g. $2.71<e<2.72$ by the exponential series through degree six and bounding the remaining tail by $8/(7\cdot7!)$). Thus $H>1000$ by monotonicity and $10\le r\le x$.

With $l=\log x\ge9$, since $\log 1.15\le.15$,
$$
\frac{\pi(1.15x)-\pi(x)}{H}\ge
l\left(\frac{1.15}{l-.85}-\frac{1}{l-1.112}\right)>.12.
$$
Indeed after clearing denominators the difference has numerator
$.03l^2+(-.4288+.12\cdot1.962)l-.12\cdot.85\cdot1.112$, positive and increasing from 9.
For $z=n/1.11$, $w=\log z>17$, the same subtraction gives
$$
\frac{\pi(n)-\pi(z)}{z/w}\ge
\frac{w(.11w+.89-1.11\cdot1.112)}{(w-.89)(w-1.112)}>.08.
$$
Since $z/w>xH/2.22$, this more than supplies $8r$ primes. The first interval supplies $12r$, proving the assertion by the count form of the transfer.

**Sharp asymptotic protection threshold.** For any fixed $c\ge1$, the minimum size of a prime set admitting no witness of strength $c$ is
$$
(\sqrt2-1+o(1))H\qquad(n\to\infty).
$$
This holds both with arbitrary prime sets and with only odd primes allowed. For arbitrary sets it even holds for $c=0$.

For the lower bound fix $0<\lambda<\sqrt2-1$, and let $s\le\lambda H$. Choose fixed $1+\lambda<A<\sqrt2$, $B>1$ and $\rho$ with $A^2 B<\rho<2$, taking $B$ sufficiently close to one. The cited bounds imply $\pi(z)\sim z/\log z$, so the two intervals in the lemma contain respectively
$(A-1+o(1))H$ and $(1-1/B+o(1))n/\log n$ primes. Even after exclusions we can take
$a=\lfloor\delta H\rfloor$, $b=\lceil a/\rho\rceil$ with fixed $0<\delta<A-1-\lambda$. Then
$(G-Bb)/H\to D=\delta(1/A^2-B/\rho)>0$.
With $t=1$ the product in the test is $1+(D+o(1))H/n$ since $H/n\to0$. Moreover
$$
\log Y\ge (2b-a)\log x-a\log A-b\log B
\ge (\delta(2/\rho-1)+o(1))x.
$$
Thus $Y/(n(s+1))$ dominates $2^s$ since $H=o(x)$. This proves the lower bound uniformly, even producing exponentially many witnesses in $x$.

For the upper bound protect all primes up to $(4n)^{1/3}$ and those in $(x,\sqrt2 x]$, omitting 2 in the odd-only case. Their number has the stated asymptotic by the same prime estimates. For sufficiently large $n$ put
$\theta=\log(1+1/n)/\log n$.
We claim that except at an omitted 2, no allowed exponent change from $L$ can improve the corresponding local factor of $h(N)/N^\theta$.

Indeed, increasing an exponent from $k-1$ to $k$ multiplies the local $h$ by
$1+1/(p+\cdots+p^k)$, decreasing in $k$. For an unprotected prime under consideration, steps already taken in $L$ are just first steps at $p\le n$ (giving multiplier at least $1+1/n\ge p^\theta$), or also second steps for $(4n)^{1/3}<p\le x$. In this latter case the second multiplier is at least $1+1/(n+x)$, whose square exceeds $1+1/n$, sufficient since $p\le x$. There are no third steps taken there.
For the first unused step:
* If $p>n$, its multiplier is at most $1+1/n\le p^\theta$.
* If $\sqrt2 x<p\le n$, the second multiplier has square at most $1+1/n$, since $2n/(p^2+p)+n/(p^2+p)^2<1$ (use $p^2+p>2n+1$). This suffices since $p>x$.
* If $(4n)^{1/3}<p\le x$, the third multiplier is below $1+1/(4n)$, whose cube is below $1+1/n$ for $n\ge2$. This suffices since $p>n^{1/3}$.

This proves the claim by monotonicity. For an omitted 2, decreasing the exponent also cannot improve the normalized factor: each step through $k=\lfloor\log_2 n\rfloor$ gives at least $1+1/(2n)$, whose square exceeds $1+1/n$, and $2\le x$. Increasing it gains at most
$1+1/(2^{k+1}-1)\le1+1/n$
even for $h$ alone by summing the infinite geometric series. Hence every allowed $0<m<L$ satisfies
$$
\frac{\sigma(m)}{\sigma(L)}\le (m/L)^{1+\theta} C
$$
with $C=1$ for full protection of the displayed sets and $C=1+1/n$ when 2 is omitted. This gives both upper bounds.

**Limiting strength profile.** More precisely, fix $0\le\lambda<\sqrt2-1$. Minimize over $|S|\le\lambda H$ (odd-only or not) the maximum of
$n(\sigma(m)/\sigma(L)-1)/H$ over valuation-preserving $0<m<L$. The limit is
$$
\int_{1+\lambda}^{\sqrt2}(v^{-2}-1/2)\,dv.
$$
The lower bound argument above guarantees nonempty choices for large $n$; primes above $L$ do not affect the minimum.

Indeed on any fixed subinterval of $[1,\sqrt2]$, the count of primes scaled by $x$ (points $p/x$) divided by $H$ tends to the interval length. Consequently continuous weighted sums normalized this way converge to integrals by upper and lower rectangle sums.

For the lower bound use all available primes of $(x,\sqrt2 x]$ for $P$, numbering $a$, and take $b=\lceil(1/2+\epsilon)a\rceil$ for any fixed small $\epsilon>0$, $B=1+\epsilon$. As before $a/H$ stays bounded above and away from zero, so the exponential estimate for $Y$ still gives an admissible $u$ with $t=1$. In the exchange proof replace $G$ by $\sum_{p\mid P} n/(p(p+1))$. Expanding the three factors gives normalized strength at least
$$
H^{-1}\sum_{p\mid P}((p/x)^{-2}-1/2)-O(\epsilon)-o(1)
$$
since the summand approximation costs $O(1/x)$ per prime and $H=o(n)$. The worst deletions for this sum are the first $\lfloor\lambda H\rfloor$ primes in the band, differing in count by $o(H)$ from deleting through $(1+\lambda)x$. Let $\epsilon$ decrease to zero.

For the upper bound protect the small primes as before (omit 2), then spend the remaining budget on the first primes in the band. This again deletes through $(1+\lambda)x$ up to $o(H)$ terms since small protections cost $o(H)$; for $\lambda=0$ protect nothing. Even without protection the primes up to $(4n)^{1/3}$ contribute at most $o(H/n)$ to the log increase of the normalized product: each taken step has multiplier at least $1+1/(2n)$ as $p+\cdots+p^k\le2n$, and all further terms together add at most $2/n$ to local $h$. For each remaining band prime only its second step can help (third and later obey the earlier bound). Its nonnegative-part log gain multiplied by $n$ is
$$
n\max(0,\log(1+1/(p+p^2))-\theta\log p)
=(p/x)^{-2}-1/2+o(1)
$$
uniformly by $\log p/\log n=1/2+O(1/\log n)$. Summation gives the integral upper bound on the log scale, hence also as stated by $H/n\to0$ and $(m/L)^{1+\theta}<1$.
