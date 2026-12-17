# Stability of the strong Ramanujan difference

Write $e=\exp(1)$, $t=\log x$, $s=t-1$, and
$$P_M(z)=1+z+2z^2+6z^3+24z^4+Mz^5.$$
Thus at $y=e^r$, $yP_M(1/r)/r=S(y)+My/r^6$, where $S$ uses the factorials through $4!$.
We use as given the unconditional bracket in the question: for every real $r\ge4096$,
$$P_{112}(1/r)<r\pi(e^r)/e^r<P_{129}(1/r),$$
where $\pi$ counts primes up to and including its argument. This is the supplied input attributed to integration by parts from Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3); we need no further external estimates.

## Endpoint theorem

Let $A>0$, $m\le-206$, $M,c\ge0$. Suppose for each $y=e^r$, $r\ge A$, that $f(y)\ge0$ and
$$P_m(1/r)-c/r^4\le rf(y)/y\le P_M(1/r)+c/r^4.$$
Set $u=1/(A+1)$, $v=1/A$. Define
$$
\begin{aligned}
D_m(w)={}&(-206-m)w+(-311-5m)w^2+(-272-10m)w^3\\
&+(-126-10m)w^4+(-24-5m)w^5-mw^6,\\
E_M(z)={}&(72+2M)z+(132+2M)z^2+(288+4M)z^3\\
&+(576+12M)z^4+48Mz^5+M^2z^6,\\
G(m,M,c;A)={}&1-D_m(v)-E_M(u)-c(1+v)^5-2cP_M(u)-c^2u^4.
\end{aligned}
$$
Then for every real $x\ge e^{A+1}$,
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right)\ge G(m,M,c;A).$$
Strictness in either relevant input bound gives strictness in the conclusion.

Indeed set $a=sf(x/e)/(x/e)$ and $b=tf(x)/x$. Then
$Y_f=t^5a/s-t^4 b^2$.
For $Q=t^4+2t^3+5t^2+16t$, direct expansion gives
$$t^5P_m(1/s)/s=Q+65-D_m(1/s),\qquad
t^4 P_M(1/t)^2=Q+64+E_M(1/t).$$
For the first identity multiply $s^{-1}+s^{-2}+2s^{-3}+6s^{-4}+24s^{-5}+ms^{-6}$ by $(s+1)^5$ and collect nonnegative powers as $Q+65$. Now take the lower bound for $a$ and square the upper bound for $b$ (using $b\ge0$). The three additional losses are $c(t/s)^5,2cP_M(1/t),c^2/t^4$. Since $t/s=1+1/s$ and all loss polynomials have nonnegative coefficients, replacing $1/s,1/t$ by $v,u$ proves the result. If $P_m(v)-cv^4\ge0$, the bound is exact for these closed envelopes: take the lower value at $e^A$ and the upper value everywhere else on the ray.

## Numerical stability and limits of the guarantee

Allow $|f(y)-\pi(y)|\le (B+c r)y/r^6$ on the granted ray with $B\ge318$, $c\ge0$, and $f$ nonnegative. Put
$H(B,c)=G(112-B,129+B,c;4096)$.
The theorem gives $Y_f>H(B,c)$ throughout $x\ge e^{4097}$, **including equality in the domain cutoff**, since the prime bounds are strict. Smaller budgets can always use a larger one.
Here are rational comparisons (the last column is $\lfloor10^6 H\rfloor$):

| B | c | floor |
|---:|---:|---:|
| 950 | 0 | 301034 |
| 1087 | 0 | 200651 |
| 1088 | 0 | 199919 |
| 1360 | 0 | 619 |
| 1361 | 0 | -114 |
| 318 | 1/4 | 13686 |

To check the entries by integers, write $d=4$, $N(r,k)=d(r^5+r^4+2r^3+6r^2+24r+k)$.
For $s=4096,t=4097$, divide
$$10^6\left(dt^{11}N(s,112-B-cs)-s^6N(t,129+B+ct)^2\right)$$
by $d^2s^6t^6$ rounding down, directly from the endpoint difference.
In particular $0.301034$ works for the benchmark, $1/5$ still works for 1087, and 1360 still ensures a positive uniform margin.

For the target $1/5$ and separately for target zero, the exact closed-envelope threshold in $B$ at $c=0$ is the unique root of $H(B,0)$ equal to that target on $B\ge318$: respectively in $(1087,1088)$ and $(1360,1361)$, by the table and strict decrease (the lower input decreases and the positive upper increases). Exactness here follows from the endpoint construction, since even $1379v^5<1$. Even requiring a centre satisfying the strict prime bracket, one can approximate the two extremal centre values independently from inside at the two points, using the midpoint elsewhere, then perturb outwards. This does not assert sharpness for the actual primes.

For the actual primes each critical budget (supremum ensuring a uniform bound at least the target) is between that root and the root plus **17**. Indeed for a budget $B$ equal to the root plus 17, take $f=\pi$ except at $e^s,e^t$ with $s=4096,t=4097$, subtracting $By/s^6$ at the former point and adding $By/t^6$ at the latter. These values remain nonnegative by the bracket and $B<1379$. Using the opposite sides of the strict bracket now gives $Y_f(e^t)<G(129-B,112+B,0;4096)=H(B-17,0)$, as claimed; larger budgets include the same example.

## Critical scale

The table also permits an error $y/(4r^5)+318y/r^6$, still with margin $0.013686$. More generally for fixed $B\ge318$, $G(112-B,129+B,c;A)$ tends to $1-3c$ as $A$ increases without bound. Thus every $0\le c<1/3$ allows a positive uniform margin sufficiently far out (test the explicit formula for any $A\ge4096$).

This leading threshold cannot be increased, even for the primes. For any $c\ge1/3$ choose arbitrarily large $s$, $t=s+1$ and change $\pi$ just at $e^s,e^t$ by $-cy/s^5,+cy/t^5$, respectively. Nonnegativity holds for large $s$ by the bracket. The same opposite-side comparison gives $Y_f(e^t)<G(129,112,c;s)$ by the expansion identities alone (no coefficient-sign hypothesis needed at the endpoint). This tends to $1-3c$, excluding any uniform positive margin even on a later ray. One function can realize the entire sequence by choosing sufficiently large even integers $s$, since all the pairs are disjoint.
