# Protected improvement of the initial least common multiple

Write $L=\operatorname{lcm}(1,\ldots,n)$, so $e_p=v_p(L)$ is the largest nonnegative integer with $p^{e_p}\le n$. Call a positive integer admissible if it is strictly below $L$ and has valuations $e_p$ at every prime in $S$. Even 2 may be protected. All logarithms are natural.

## Occupancy transfer

Suppose $(y,ry]$ contains at least $K$ primes for every real $y\ge T$, where $r>1$, $T\ge2$. Let $|S|\le s$. Choose positive integers $i,j,a,b$ with
$$a+s\le iK,\qquad b+s\le jK.$$
Set $U=r^i,V=r^j$, $x=\sqrt n\ge T$, and require $Ux<n/V$. Put
$$R=\frac{n^{b-a/2}}{U^aV^b}.$$
For any real $0<H<R$ there are at least
$$\left\lceil H/(s+1)-2^s\right\rceil$$
distinct admissible $m$ with
$$n\log\frac{\sigma(m)}{\sigma(L)}>
\frac{a}{U^2+U/x+1/n}-bV-\frac{nH}{R-H}.$$

Indeed, juxtapose $i$ geometric intervals starting at $x$ and $j$ starting at $n/V$. Choose $a$ unprotected primes $q$ in $(x,Ux]$ and $b$ unprotected primes $p$ in $(n/V,n]$. They all have exponent one. Write $Q,P$ for their respective products and $X=P/Q\ge R$. Take
$$m=(LQ/P)f,\qquad X-H\le f<X,$$
with $f$ integral avoiding divisibility by all protected primes. Inclusion-exclusion counts such integers with error at most $2^s$ from $H\prod_{p\in S}(1-1/p)$ since multiples of each divisor have counting error at most one. The product is at least $1/(s+1)$ by comparing the $k$th smallest prime in the set to $k+1$. This gives the count, strict size and protection.

Put $F(m)=\sigma(m)/m=\prod_p\sum_{h=0}^{v_p(m)}p^{-h}$ by enumerating divisors. Multiplying by $f$ cannot decrease $F$, regardless of shared factors. Each $q$ contributes a log gain of
$\log(1+1/(q^2+q))\ge1/(q^2+q+1)$, and each $p$ costs $\log(1+1/p)<V/n$. Finally $\log(m/L)\ge\log(1-H/R)\ge-H/(R-H)$, proving the bound.

**Benchmark.** Use the granted unconditional occupancy with $(r,K,T)=(1.01,7,9968)$, $n\ge T^2$, and
$$(s,i,j,a,b)=(4,12,7,80,43).$$
Here $U<1.127,V<1.073$, so the bands are separated and $U^2+U/x+1/n<1.272$. Also $U^aV^b=1.01^{1261}<10^6$ (for instance $1.01^{100}<2.71$ and $2.71^{13}<10^6$). With $H=n^2/10^6$ we have $R>nH$, giving a bound greater than
$$80/1.272-43(1.073)-n/(n-1)>15.7.$$
In particular **more than $n^2/10^7$** distinct admissible integers satisfy
$\sigma(m)>(1+15.7/n)\sigma(L)$, by exponentiation and the count. This uses no RH.

## How much improvement is possible?

Let $M=\sqrt n/\log n$. For fixed $A\ge0$ and $|S|\le AM$, write
$$D(n,S)=\max_{m\ \mathrm{admissible}} n\log(\sigma(m)/\sigma(L)).$$
The constructions below ensure existence for all sufficiently large $n$. Define the computable sum
$$B(n,S)=\sum_{p\notin S}\sum_{k>e_p}
\left(n\log\left(1+\frac{p-1}{p(p^k-1)}\right)-\frac{\log p}{\log n}\right)_+,$$
where $u_+=\max(u,0)$. Uniformly in these sets we have
$$-o(1)\le B-D\le O_A(M/\log n)\quad\text{unconditionally},$$
and under RH the upper bound improves to $2+\sqrt2+o(1)$.
Moreover, unconditionally, with $z=\min(1+A/2,\sqrt2)$,
$$\min_{|S|\le AM} D(n,S)=
M\left(2/z+z-2\sqrt2+o(1)\right).$$
The same holds for odd-prime sets only. In particular any bounded number of protections leaves leading coefficient $3-2\sqrt2$.

### Upper bound and size of the sum

We use $\vartheta(t)=\sum_{p\le t}\log p=t+O(t/\log^2 t)$ for $t\ge2$ (P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251, Theorem 4.2, $k=2$, constant 3.965). Thus for fixed $0<u<v$, primes in $(ux,vx]$ number $(2(v-u)+o(1))M$ by bounding their logs at the endpoints.

The signed summand before taking positive part is the increment at exponent $k$ of
$n\log F(m)-\log m/\log n$, by the geometric sum formula. For $m<L$, the change of this functional from $L$ dominates the scaled log sigma gain since the omitted term is $(n+1/\log n)\log(m/L)<0$.
For steps $k\le e_p$ the scaled log $F$ increment is at least $n(1-1/p)p^{-k}$ by dividing the new term by the new sum and using $-\log(1-t)\ge t$. Thus the signed increment is nonnegative for $p\le x$. For $x<p\le n$ only $k=1$ occurs, with scaled gain at least $n/(p+1)$, hence only $p=n$ could give a negative increment, of magnitude at most $1/(n+1)$. Consequently $D\le B+1/(n+1)$.

For $k>e_p$ the scaled gain is at most $n/p^k<1$, excluding $p>n$ from positive steps. Positive steps form an initial segment above $e_p$ since gains decrease, and require $p^k<n\log n/\log 2$. There are only $O((n\log n)^{1/3}\log n)=o(M)$ such steps with $k\ge3$, counting all integer bases. The remaining positive steps have $k=2$, $x<p<\sqrt2 x$, with signed increment
$$w(p/x)+O(1/\log n),\qquad w(t)=t^{-2}-1/2,$$
uniformly by the square-step bounds above. This estimate holds throughout the band, including where the signed increment is nonpositive; taking positive parts preserves the error since $w\ge0$ there. Therefore $B$ equals the sum of $w(p/x)$ over unprotected primes in this band up to uniform $o(M)$ error. Also if $Q$ is the product of the bases of **all** positive unprotected steps, with repetitions, then
$$\log Q\le(\sqrt2-1+o(1))\sqrt n$$
by the theta estimate and the higher-step count.

To minimize the weight sum, protect the first $\lfloor AM\rfloor$ primes of the band, or the whole band if shorter, since $w$ decreases. This differs in $o(M)$ terms from cutting at $zx$ by the fixed-interval counts (or covers everything when $A>2(\sqrt2-1)$ for large $n$). Dividing the remaining sum by $M$ gives limit $2\int_z^{\sqrt2}w(t)\,dt=2/z+z-2\sqrt2$, by bounding $w$ above and below on each interval of a fixed partition and then refining it. This proves the minimum formula once the unconditional approximation is shown.

### Realizing the sum

Take unprotected primes $p$ in $((1-\delta)n,n]$, with $\delta=o(1)$ specified below. They occur to exponent one and are absent from $Q$. Multiply successive distinct such primes into $P$ until $X=P/Q\ge Y$, for a target $Y>1$. Then $X<nY$ and the number $b$ needed is at most
$$1+(\log Q+\log Y)/\log((1-\delta)n).$$
In both applications $\log Y=O_A(M+\log n)$ so this is at most $(\sqrt2-1+o(1))M$.

Use $m=LQf/P$ as before with $f$ avoiding $S$ in $[X(1-\eta),X)$, $0<\eta<1$. Since the positive steps are consecutive, $LQ$ earns exactly $B+\log Q/\log n$ in scaled log $F$. Thus
$$B-D\le\frac{\log(nY)}{\log n}
+b\left(\frac1{1-\delta}-1-\frac{\log(1-\delta)}{\log n}\right)
+\frac{n\eta}{1-\eta}.$$
Indeed the removal cost per prime is at most $1/(1-\delta)$, from which we subtract $\log p/\log n$ by writing $\log Q=\log P-\log X$.

Unconditionally use $\delta=1/\log n$, $\eta=1/n$, $Y=n(s+1)2^{s+1}$ with $s=|S|$. The theta difference is asymptotic to $n/\log n$, hence supplies far more than $b+s$ primes after division by $\log n$. Inclusion-exclusion as before supplies $f$. This gives the claimed unconditional error.

Only now assume RH. By E. Carneiro, M. B. Milinovich and K. Soundararajan, *Fourier optimization and prime gaps*, arXiv:1708.04122v2, Theorem 3 (1.13) with $\alpha=1/100$, for all sufficiently large real $t$ there are more than $\sqrt t/100$ primes in
$$(t,t+0.9\sqrt t\log t].$$
Indeed the infimum there is below $0.84(1+2/100)<0.9$ and the count is monotone in the coefficient. Take $\delta=\log n/\sqrt n$, $Y=n^2\log^6 n$, $\eta=1/(n\log n)$. Applying the result at $t=(1-\delta)n$ supplies more than enough primes, since $b+s=O_A(M)$. At $t=X(1-\eta)$ it supplies an unprotected prime $f$ strictly below $X$: $X<nY$ gives $\log X=O(\log n)$ while $\eta\sqrt X\ge\log^2 n$, and $\sqrt t/100>s$ eventually. In the displayed error bound the first term is $3+o(1)$, the second at most $\sqrt2-1+o(1)$ and the last $o(1)$. This completes the proof.
