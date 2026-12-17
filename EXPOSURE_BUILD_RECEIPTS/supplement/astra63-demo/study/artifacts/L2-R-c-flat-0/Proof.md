# Stability of the LCM under protected valuations

Write $x=\sqrt n$, $L=\operatorname{lcm}(1,\ldots,n)$ and let $S$ consist of $s$ distinct primes, possibly including 2. Write $\pi$ for the prime count, and use natural logarithms. All results are unconditional.

**Transfer theorem.** Suppose $n$ is an integer, $x\ge10000$, and $8\le h\le x/100$ is an integer. Suppose also
$$
s\le4h,\qquad
\pi(1.15x)-\pi(x)\ge 10h+s,\qquad
\pi(n)-\pi(n/1.08)\ge 6h+s .
$$
Then more than $n^{h/2}$ distinct integers $m$ satisfy
$$
(1-1/n)L\le m<L,\qquad
v_p(m)=v_p(L)\quad(p\in S),\qquad
\sigma(m)>(1+0.8h/n)\sigma(L).
$$
In particular, an occupancy bound of $K$ primes in each $(y,ry]$ for $y\ge T$, $r>1$, suffices for the two count hypotheses if $x\ge T$ and
$$
K\lfloor\log(1.15)/\log r\rfloor\ge10h+s,\qquad
K\lfloor\log(1.08)/\log r\rfloor\ge6h+s.
$$
Indeed concatenate disjoint intervals forward from $x$ and backward from $n$ (all lower endpoints are at least $x$). For the granted occupancy result $K=9,r=1.01,T=11562$, use 14 and 7 intervals respectively ($101^{14}<1.15\cdot100^{14}$ and $101^7<1.08\cdot100^7$). Thus for $s\le6$ one may take $h=9$, giving **$c=7.2$**.

**Proof.** Choose $10h$ primes $p$ from the first interval and $6h$ primes $q$ from the second, all outside $S$. These intervals are disjoint and all chosen primes occur exactly once in $L$, since they exceed $x$ but not $n$. Write $P,Q$ for their respective products. For $B=LP/Q$ put
$$
X=L/B=Q/P>(n/10)^h,
$$
by $1.08^6\,1.15^{10}<10$. Take $m=Bk$ for any integer $k$ in $[(1-1/n)X,X)$ divisible by no member of $S$. This gives the size and valuation constraints.

There are at least
$$
(X/n)\prod_{\ell\in S}(1-1/\ell)-2^s\ \ge\ (X/n)2^{-s}-2^s
$$
such multipliers: expand the product of the indicators $1-\mathbf1_{\ell\mid k}$; the count of multiples of each subset product differs from interval length divided by that product by at most one, by rounding both endpoints up. This lower bound exceeds
$n^{h-1}/160^h-16^h>n^{h/2}$:
indeed $n^{1/2-1/h}\ge1000$ and $16<\sqrt n$. Distinct multipliers give distinct witnesses.

Let $F(a)=\sigma(a)/a=\sum_{d\mid a}1/d$, by divisor pairing. It is nondecreasing under divisibility and multiplicative on coprime arguments by unique factorization. Hence
$$
\frac{\sigma(m)}{\sigma(L)}
\ge (1-1/n)\frac{F(B)}{F(L)}
=(1-1/n)\prod_p(1+1/(p^2+p))\prod_q(1-1/(q+1)).
$$
Here $p^2+p\le(1.15^2+1.15/10000)n<4n/3$, while $1/(q+1)<1.08/n$. Products of $1+u_i$ for $u_i\ge0$ are at least $1+\sum u_i$, and products of $1-u_i$ for $0\le u_i\le1$ are at least $1-\sum u_i$, both by induction. Thus the ratio is at least
$$
(1+7.5h/n)(1-(6.48h+1)/n)>1+0.8h/n,
$$
since $1/h\le1/8$ and $(6.48h+1)/n<0.001$ by $h\le x/100$, so after expansion the coefficient of $h/n$ is at least $7.5-6.48-1/8-7.5(0.001)>0.8$. This proves the theorem.

## Growing protection and optimal order

In fact for **every** $x\ge10000$ as above take
$$
h=\left\lfloor x/(120\log x)\right\rfloor,\qquad s\le4h.
$$
The transfer conclusion still holds. We use P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Corollary 5.3 (5.5):
$$
\frac{z}{\log z-1}\le\pi(z)\le\frac{z}{\log z-1.112}
$$
for $z\ge5393$ (both bounds used only in this domain). Put $t=\log x>9$. Then $x/t$ is increasing and $\log10000<10$, so $h\ge8$, and clearly $h\le x/100$. The first count divided by $x/t$ is at least
$$
\frac{1.15t}{t-0.85}-\frac{t}{t-1.112}
\ge 0.15+\frac{0.9775-1.112}{t-0.85}
-\frac{1.112\cdot0.262}{(t-0.85)(t-1.112)}>0.12,
$$
using $\log1.15\le0.15$ and $t>9$. This suffices since $14/120<0.12$. With $u=2t$, the second count divided by $n/u$ is at least
$$
\frac{u}{u-1}-\frac{u}{1.08(u-1.192)}>0.05,
$$
since $\log1.08\le0.08$ and $(u-1)/(u-1.192)<1.012$. This suffices since $0.05n/u\ge10h$.

For comparison **no** $0<m<L$, even without protection, has
$$
\log(\sigma(m)/\sigma(L))> 8/(x\log x).
$$
To see this, put $a_p=v_p(L), b_p=v_p(m)$ and $\lambda=1/(n\log n)$. In the log ratio replace $\log(m/L)$ by the larger $-\lambda\log(m/L)$, then sum local contributions
$$
\log(F(p^{b_p})/F(p^{a_p}))-\lambda(b_p-a_p)\log p.
$$
Each downward step removing the $j$th power ($1\le j\le a_p$) loses at least $(1-1/p)p^{-j}$ in log $F$, since the fractional decrease is $p^{-j}/F(p^j)$ and $-\log(1-v)\ge v$. For $p\le x$ this covers $\lambda\log p\le1/(2n)$; for $x<p\le n$ the loss is $\log(1+1/p)\ge1/p-1/(2p^2)$, so the net contribution is at most $1/(2p^2)$. 

For upward steps at $p>n$, each log gain is at most $1/p$ by $\log(1+v)\le v$ and is covered by the penalty $\lambda\log p$. At $p\le n$, ignore this penalty; the entire gain is at most
$\sum_{j>a_p}p^{-j}\le 2p^{-a_p-1}$.
Thus summing all contributions gives at most
$$
2\pi(x)/n+2\sum_{p>x}p^{-2}
\le\frac{2.4+4.8}{x\log x}.
$$
Here $p^{a_p+1}>n$, and we used $\pi(z)\le1.2z/\log z$ for $z\ge x$ by (5.5). Indeed for each finite prime cutoff, writing $p^{-2}=\int_p^\infty 2v^{-3}dv$ gives
$\sum_{p>x}p^{-2}\le\int_x^\infty 2\pi(v)v^{-3}dv\le2.4/(x\log x)$,
on letting the cutoff increase. This proves the asserted bound. Since $\lfloor x/(120\log x)\rfloor\ge x/(240\log x)$ and $\log(1+w)\ge w/2$ for $0\le w\le1$, the protected maximum log ratio is at least $1/(600x\log x)$ and therefore of order $1/(x\log x)$ throughout the growing-protection range.
