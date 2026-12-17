# Stable improvements of the divisor sum at an LCM

Write $L=\operatorname{lcm}(1,\ldots,n)$, $x=\sqrt n$. Call $m$ a witness at level $c$ for a set $S$ of primes if
$$0<m<L,\qquad v_s(m)=v_s(L)\ (s\in S),\qquad
\sigma(m)>(1+c/n)\sigma(L).$$

**Result.** Use the given unconditional input that every $(y,1.01y]$ for real $y\ge T=11562$ contains at least nine primes. For every integer $n\ge T^2$ and $|S|\le6$, **even allowing 2 in S**, there are at least
$$120(x/T)^7$$
distinct witnesses at level $0.11$. If $2\notin S$, one can take level $0.54$ with the same count. Neither this nor the arguments below use RH.

## Exchange bound

Suppose $x>1$, $A,B\ge1$, $AB<x$. Suppose there are $k\ge1$ primes $p$ in $(x,Ax]$ and $k$ primes $q$ in $(n/B,n]$, all outside $S$, distinct within each group. One way to ensure this given occupancy $K$ with ratio $r>1$ above threshold $T$ is to take $A=r^a,B=r^b$ for positive integers $a,b$, $x\ge T$, and require $aK,bK$ to be at least $k$ plus the respective numbers of forbidden primes in the bands. Indeed the consecutive ratio intervals are disjoint and $n/B>x$.

Let $D$ be any positive integer supported on primes $\le x$ outside $S$. For a positive integer $H$ put
$$G=\sum_{\ell^e\parallel D}\frac{1-\ell^{-e}}{\ell}
  +\frac{k}{A(A+1/x)},\qquad
F=kB+HD(AB)^k/x^{k-2},$$
where the sum runs over prime divisors with exact exponents. If
$$G-F-GF/n\ge c>0,$$
there are at least
$$H\prod_{s\in S}(1-1/s)-2^{|S|}$$
witnesses, for finite $S$.

Indeed write $P=\prod p,Q=\prod q$, $R=Q/(DP)$. In $[R-H,R)$ take each integer $t$ prime to the product of $S$. There are at least the asserted number: expand the product of the indicators $1-\mathbf1_{s\mid t}$ and count multiples of each subset product $d$ with error at most one from $H/d$. Since $nH/R\le HD(AB)^k/x^{k-2}<n$ (the criterion forces $F<n$), all are positive. Set
$$m=(L/Q)DPt.$$
This is integral, has the required valuations, and $1-H/R\le m/L=t/R<1$. Different $t$ give different integers.

By unique factorization, $\sigma(u)/u$ is the product over prime powers $z^h\parallel u$ of $1+z^{-1}+\cdots+z^{-h}$ (enumerate divisors), so is nondecreasing under divisibility. Each prime in either band has exponent one in $L$, as LCM exponents are the largest $h$ with $z^h\le n$. Removing $Q$ costs factors $(1+1/q)^{-1}\ge1-B/n$. Adding $P$ gains factors $1+1/[p(p+1)]$. Raising $\ell$ by $e$ from exponent $h$ gains a factor
$$\frac{1-\ell^{-h-e-1}}{1-\ell^{-h-1}}
=1+\frac{1-\ell^{-e}}{\ell^{h+1}-1}
\ge 1+\frac{1-\ell^{-e}}{\ell n}.$$
Multiplication by $t$ cannot hurt the normalized sum. Gains together are at least $1+G/n$, by expansion. The size ratio and the $k$ cost factors together are strictly above $1-F/n$, since multiplying factors $1-u$ for $0\le u<1$ loses at most the sum of the deficits (strict for two positive deficits, by multiplication). Thus $\sigma(m)/\sigma(L)>(1+G/n)(1-F/n)$, proving the bound.

## Specialization

Let $z_i$ list the primes through 71:
$$2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71$$
(index from 1; trial division by $2,3,5,7$ suffices). Let $j$ be the number of these in $S$. Use $k=9$, $r=1.01$. In each band start with one ratio interval and add a second adjacent one if the first meets $S$. This supplies the nine allowed primes by occupancy and $|S|\le6$; $A,B\le r^2$, so the bands are disjoint and above 71. The number of second intervals used is at most $6-j$.

Take $D$ to be the product of the first 14 unprotected primes from the list, except that in the odd-protection version raise 2 to exponent 6 instead of 1. Put $H=\lfloor1024(x/T)^7\rfloor$. Denote the small-prime sum in $G$ by $U$. For fixed $j$, a simultaneous upper bound for $D$ and lower bound for $U$ comes from deleting the first $j$ eligible primes (odd primes only in the odd version), since $f(z)=(z-1)/z^2$ decreases for $z\ge2$ and each selected prime is then as large as possible in its position. At $j=6$ the bounds are
$$
\begin{array}{c|c|c|c}
 &\text{worst product}&D< & U> \\ \hline
\text{general}&\prod_{i=7}^{20}z_i &1.86\cdot10^{22}&.3848\\
\text{odd}&64\prod_{i=8}^{20}z_i&7\cdot10^{22}&.8216
\end{array}
$$
by direct multiplication and summing $f$ on the displayed ranges (add $63/128$ in the odd row). These product bounds hold throughout. Each step down in $j$ improves the lower bound on $U$ by more than $.04$: the difference is $f(z_j)-f(z_{14+j})$ or $f(z_{j+1})-f(z_{14+j})$, respectively. At $j=6$ use $f(17)-f(71)>.04$; otherwise use $f(13)-f(47)>.04$.

For $A=r$ we have $1-1/[A(A+1/x)]<.0198$, and for $A=r^2$ it is below $.0392$ (substitute $x=T$). Also $B-1\le .01+.0101\mathbf1_{B=r^2}$. Use **individual** endpoints in the exchange proof. Choose every available first-interval prime up to nine, then fill vacancies from the second. At most $6-j$ selected primes in total need second intervals, since each vacancy requires a different protected prime. Replace the band term of $G$ by $\sum_p 1/[A_p(A_p+1/x)]$ and $kB$ of $F$ by $\sum_q B_q$, with endpoints $r$ or $r^2$ according to selection; the proof is identical factor by factor, keeping $A,B$ for $R$. Then the band deficit with these sums is below
$$9(.0198+.01)+.02(6-j)<.27+.02(6-j).$$
Since $(AB)^9\le r^{36}<1.5$, the rounding part of $F$ is below $.0011$ generally and $.004$ in the odd version by the respective product bounds and $1024\cdot1.5D/T^7$. Also $G<23,F<10$, so $GF/n<.000002$. Subtraction gives the stated levels even at $j=6$.

Finally $\prod_{s\in S}(1-1/s)\ge\prod_{i=1}^6(1-1/z_i)>.19$, so the witness count is above $.19(1024(x/T)^7-1)-64>120(x/T)^7$. No upper bound on protected primes was needed.

## Growing protection and growing levels

Here is a further unconditional consequence. Write $u=\log x$ (natural logs), and suppose $\log\log u\ge 8$. For **any** primes $S$ with $h=|S|\le\sqrt{\log u}$ there are at least $\exp(u^2/3)$ witnesses at level
$$c=\tfrac12\log\log u-3.$$

Take $k=\lfloor u\rfloor$ and $A=B=(1+u^{-3})^{2k}$. We use P. Dusart, “Explicit estimates of some functions over primes,” Ramanujan J. 45 (2018), 227–251, Proposition 5.4: for real $y\ge89693$ there is a prime in $(y,y(1+\log^{-3}y)]$. Here $u>1000$, $AB\le e^{4/u^2}<x$, so all left endpoints of the $2k$ successive ratio-$(1+u^{-3})$ intervals in either band are at least $x>89693$. Thus $2k\ge k+h$ primes are available per band before exclusions.

Take $D$ the product of unprotected primes through $k$. We record the elementary estimate
$$\sum_{p\le k}1/p>\log\log u-1$$
with sums here over primes. Indeed the product of $(1-1/p)^{-1}$ through $k$ includes the harmonic sum through $k$ by geometric expansion, hence is above $\log(k+1)\ge\log u$ by integration. Its logarithm exceeds the reciprocal prime sum by at most $\sum_{m=2}^k 1/[m(m-1)]<1$ by the log series. Deleting protected terms costs at most $\sum_{i=1}^h1/(i+1)\le\log(h+1)\le\tfrac12\log\log u+\log 2$. Subtracting reciprocal squares costs less than one by the same telescoping bound. Thus
$$U>\tfrac12\log\log u-2-\log 2.$$

For clarity, $A=B\le e^{2/u^2}\le1+4/u^2$ and $1/x<1/u^2$, so $A(A+1/x)\le1+10/u^2$ and the band deficit is at most $14/u$. With $H=\lfloor e^{u^2/2}\rfloor$, the rounding term is at most
$$\exp(u^2/2+u\log u+4/u-(u-3)u)<.01,$$
since $D\le u^u$ and $\log u<u/10$. Also $F,G<2u$, giving $GF/n<.01$. These errors total less than $1-\log 2$, as required. Finally the sieve bound is at least $H2^{-h}-2^h\ge e^{u^2/3}$: use $H\ge e^{u^2/2}/2$, $2^h\le e^u$, and $u^2/6>u+\log 4$.
