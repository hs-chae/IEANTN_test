# Stability of the LCM under prescribed valuations

Write $L=\operatorname{lcm}(1,\ldots,n)$, and let $\sigma$ denote the sum of positive divisors. For **every** integer $n\ge11562^2$ and any set $S$ of at most six primes (even 2 is allowed), there are more than $n^2/100$ distinct integers
$$
 (1-1/(2n))L<m<L,\qquad
 v_s(m)=v_s(L)\quad(s\in S),\qquad
 \sigma(m)>(1+16/n)\sigma(L).
$$
We use the granted input that $(y,1.01y]$ contains at least nine primes for all real $y\ge11562$.

## Transfer theorem

For any positive integer $n$ and finite set $S$ of primes, let $x=\sqrt n>R>1$, and take positive integers $a,b$ and a nonnegative integer $h\ge|S|$. Suppose
$$
 (x,Rx],\quad(n/R,n]
$$
contain at least $a+h,b+h$ primes respectively, and $Rx\le n/R$. For instance, if $(y,ry]$ contains at least $K$ primes whenever $y\ge T$, one may take $R=r^j$ for $r>1$ and positive integral $j$, provided $x,n/R\ge T$ and $jK\ge h+\max(a,b)$, by adjoining disjoint intervals.

For $0<d<n$ put
$$
 C=\frac{a}{R^2+R/x+1/n}-bR-\frac{d}{1-d/n}.
$$
If $C>0$, there are more than
$$
 \frac{d\,n^{b-a/2-1}}{(h+1)R^{a+b}}-2^h
$$
distinct integers $m$ with
$$
 (1-d/n)L<m<L,\quad v_s(m)=v_s(L)\ (s\in S),\quad
 \sigma(m)>(1+C/n)\sigma(L).
$$

**Proof.** Choose $a,b$ distinct primes outside $S$ in the respective intervals and write $P,Q$ for their respective products. All selected primes exceed $x$ and are at most $n$, hence have valuation exactly one in $L$, by taking the maximum valuation among $1,\dots,n$. Form
$$
 m=(L/Q)P u,\qquad (1-d/n)Q/P<u<Q/P
$$
with $u$ integral and divisible by no prime in $S$. This gives the required size and valuations, and different $u$ give different $m$. The length is greater than $d n^{b-a/2-1}/R^{a+b}$. In an open interval of length $H$ the number of multiples of any positive integer $t$ differs from $H/t$ by at most one, by rounding endpoints. Thus inclusion-exclusion counts at least
$H\prod_{s\in S}(1-1/s)-2^{|S|}$ admissible integers. The $i$-th smallest protected prime is at least $i+1$, so the product is at least $1/(h+1)$.

By unique factorization $F(N)=\sigma(N)/N$ is the product over prime powers exactly dividing $N$ of $1+1/p+\dots+1/p^e$ (exponent $e$), so increases weakly under divisibility. Before multiplying by $u$, each $p\mid P$ gives a ratio $1+1/(p(p+1))$ in $F$, and each $q\mid Q$ costs a factor $1+1/q$. Hence
$$
 \log\frac{\sigma(m)}{\sigma(L)}>
 \log(1-d/n)+\sum_{p\mid P}\log(1+1/(p(p+1)))
 -\sum_{q\mid Q}\log(1+1/q)\ge C/n,
$$
where sums run over primes. Indeed $t/(1+t)\le\log(1+t)\le t$ for $t>-1$ by integration, and $p^2+p+1\le R^2n+Rx+1$. This proves the theorem since $\log(1+C/n)\le C/n$.

## Application

Take $R=1.1$, $d=1/2$. Both intervals contain at least 81 primes by nine successive applications of the input starting at their left endpoints, since $1.01^9<1.1$. The separation and threshold conditions follow from $x\ge11562$. Take $h=6,a=75,b=41$. Then
$$
 R^2+R/x+1/n<1.211,\quad d/(1-d/n)<0.501,\quad
 C>75/1.211-45.1-0.501>16.
$$
Since $1.1^{116}<64000$, the count exceeds
$n^2 x/896000-64>n^2/100$.

## Growing protection and gain

In fact put $k=\lfloor x/(300\log x)\rfloor$. For the same range of $n$ we can protect **any $8k$ primes** and obtain more than $n^{k/2}$ witnesses in the same size interval with gain coefficient $k$ instead of 16.

Use P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Corollary 5.2 (5.3), p. 241: for $y\ge599$,
$$
 1+1/\log y\le\pi(y)\log y/y\le 1+1.2762/\log y .
$$
Here $\pi$ counts primes up to its argument. For $y\ge11562$, $z=\log y>9$, so $z/\log(Ry)\ge1-0.1/9$ since $\log R\le0.1$. Therefore
$$
 \frac{z}{y}(\pi(Ry)-\pi(y))
 \ge 1.1(1-0.1/9)(1+0.98/z)-1-1.2762/z>0.06,
$$
by substitution of 9 for $z$ in the combined negative term. Since $y/\log y$ increases here, both intervals contain at least $18k$ primes. Also $k\ge3$ (use $9<\log11562<10$, e.g. from $2.7<e<2.72$ by the exponential series).

Take $h=8k,a=10k,b=6k$ in the theorem. Then
$C>(10/1.211-6.6)k-0.501>k$.
Since $1.1^{16}<5$ and $8k+1\le3^k$ by induction from 3, the count exceeds
$$
 n^{k-1}/(2\cdot15^k)-256^k>n^{k/2}.
$$
Indeed $n^{k/2-1}\ge n^{k/6}>22^k$, $(22/15)^3>3$, and $256^k<n^{k/2}/2$. This proves the extension.
