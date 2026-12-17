# Trading prime factors of a least common multiple

Write $L=\operatorname{lcm}(1,\ldots,n)$, $x=\sqrt n$, where $n$ is integral, and $\sigma$ for the sum of positive divisors. All results below are unconditional. Protected sets may include 2 and primes beyond $n$.

**Occupancy transfer.** Suppose every $(y,ry]$, $y\ge T$, contains at least $K$ distinct primes, with $r>1$. Let $t\ge10$ be an integer and suppose
$$
x\ge\max(9000,T),\qquad
r^a\le1.10,\quad r^b\le1.07,\quad
aK\ge6t,\quad bK\ge4t
$$
for positive integers $a,b$. For every set $S$ of at most $t$ primes there are more than $n^{t/4}$ distinct positive integers $m$ satisfying
$$
(1-1/(10n))L<m<L,\qquad
v_s(m)=v_s(L)\quad(s\in S),\qquad
\sigma(m)>(1+0.9t/n)\sigma(L).
$$
Indeed it suffices in place of the occupancy conditions to have at least $6t$ primes in $(x,1.10x]$ and $4t$ in $(n/1.07,n]$ with $x\ge9000$. The former hypotheses give these counts by adjacent disjoint intervals starting at $x$ and $n/r^b$, respectively.

**Proof.** Avoiding $S$, choose $5t$ primes $p$ in the first interval and $3t$ primes $q$ in the second; denote their products by $P,Q$ respectively. These intervals are disjoint subsets of $(x,n]$, so each selected prime occurs exactly once in $L$. Put $B=LP/Q$, an integer. There is considerable room to multiply $B$ back up:
$$
R=L/B=Q/P\ge (x/(1.10^5\cdot1.07^3))^t>(x/2)^t.
$$

For $F(u)=\sigma(u)/u=\sum_{d\mid u}1/d$, divisibility implies monotonicity and the prime factorization of divisors gives multiplicativity on coprime inputs. Thus
$$
\frac{F(B)}{F(L)}
=\frac{\prod_p (1+1/(p(p+1)))}{\prod_q(1+1/q)}
>\frac{1+4.125t/n}{1+3.211t/n}.
$$
In fact $x^2/((1.10x)(1.10x+1))>0.825$, so expansion gives the numerator bound. As $6t\le1.10x$, we have $z=t/n<1/40000$. The denominator is bounded above by $1/(1-3.21z)$ by the geometric series (the product expansion is bounded by the series in the sum of its increments), hence by $1+3.211z$.

Choose any integer $h$ in $((1-1/(10n))R,R)$ divisible by no member of $S$. Then $m=Bh$ meets the size and protection requirements. By monotonicity of $F$,
$$
\frac{\sigma(m)}{\sigma(L)}
>(1-z/100)\frac{1+4.125z}{1+3.211z}.
$$
This exceeds $1+0.9z$ since the difference after clearing the denominator is $0.004z-2.93115z^2>0$.

For completeness, the number of such $h$ is at least
$$
\frac{R}{10n}\prod_{s\in S}(1-1/s)-2^{|S|}.
$$
Expand the product of indicators $\prod_{s\in S}(1-\mathbf1_{s\mid h})$ and count multiples of each subset product in the open interval: each count differs by at most one from length divided by that product. The displayed product over primes is at least $2^{-t}$. Hence the main term exceeds $x^{t-2}/(10\cdot4^t)>2x^{t/2}$, as $x^{t/2-2}\ge x^{0.3t}>8^t$ and $2^t>20$. Subtracting the error leaves more than $x^{t/2}$, with distinct $h$ giving distinct $m$. This proves the transfer.

**Specialization.** Use the stipulated occupancy result $r=1.01$, $T=9968$, $K=7$. Taking $a=9,b=6$ (the power bounds follow by integer multiplication) gives $t=10$ for every $n\ge9968^2$. Thus one can take $c=9$, protect ten primes, and obtain more than $n^{5/2}$ witnesses.

**Growing protection and gain.** In fact in this same range one can take
$$
t=\left\lfloor\frac{x}{100\log x}\right\rfloor
$$
in all the conclusions. Here and below $\log$ is natural. The function $x/\log x$ increases for $x>e$, and $9<\log9968<9.5$ (for example $2.7<e<2.72$ by its series), so $t\ge10$.

Use P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. **45** (2018), 227–251, Corollary 5.2, (5.3): for $u\ge599$,
$$
1+1/\log u\le \pi(u)\log u/u\le1+1.2762/\log u,
$$
where $\pi$ counts primes up to and including its argument. For $y\ge9000$, $l=\log y>9$, $1<d\le1.10$, the lower bound at $dy$ gives
$$
\frac{l\pi(dy)}{dy}\ge \frac l{l+0.1}+\frac l{(l+0.1)^2}
\ge 1+0.87/l
$$
since $(9/9.1)^2>0.97$. Subtraction yields
$$
\frac l y(\pi(dy)-\pi(y))\ge d-1-(1.2762-0.87d)/l.
$$
At $y=x,d=1.10$ this exceeds $0.06$, giving the first required count. At $y=n/1.07,d=1.07$ it exceeds $0.03$, giving more than $0.03n/(2.14\log x)>4t$ primes. The two-count version proves the assertion. Neither this strengthening nor the occupancy argument invokes RH.
