# Stability of the shifted prime-count inequality

Write $e=\exp(1)$, $t=\log x$, $z=1/t$, $u=1/(t-1)$,
$P_b(z)=1+z+2z^2+6z^3+24z^4+bz^5$, and
$S(x)=xzP_0(z)$. Put
$$Y_f(x)=t^6 x^{-2}((ex/t)f(x/e)-f(x)^2).$$
All results below are unconditional.

## Endpoint rule

Suppose for every real $x\ge e^A$, $A>0$, a reference function $g$ lies strictly
between $xzP_L(z)$ and $xzP_U(z)$. Suppose there also
$-D_-xz^6\le f(x)-g(x)\le D_+xz^6$ with nonnegative budgets and $f\ge0$.
Set $a=L-D_-$ and $b=U+D_+$. If $a\le-87$, $b\ge0$, $2b-a\ge134$, then
for any $T\ge A+1$ and all real $x\ge e^T$,
$$Y_f(x)>H_{a,b}(T),\qquad
 H_{a,b}(t)=z^{-4}\big((1+u)P_a(u)-P_b(z)^2\big).$$

Indeed $\log(x/e)=t-1\ge A$ and $t/(t-1)=1+u$.
The shifted lower and unshifted upper bounds, with nonnegativity for squaring,
give $Y_f(x)>H_{a,b}(t)$. To see monotonicity put
$$R_a(u)=(-517-6a)+(-583-15a)u+(-398-20a)u^2
 +(-150-15a)u^3+(-24-6a)u^4-au^5,$$
$$B_b(z)=(132+2b)+(288+4b)z+(576+12b)z^2+48bz^3+b^2z^4.$$
Then
$$H_{a,b}(t)=1-z\big(2b-a-134+uR_a(u)+zB_b(z)\big).$$
For verification multiply $(1+u)P_a(u)$ by $(1+u)^5$:
its terms of degrees 6 through 11 are $-u^6R_a(u)$, the lower part being
$(1+u)^5(1+2z+5z^2+16z^3+65z^4+(206+a)z^5)$
since $z=u/(1+u)$. Squaring $P_b$ gives the other terms.
All coefficients in the subtracted expression are nonnegative, and $u,z$ decrease.

For $a\ge -A^5$ and $L<U$ the endpoint value is sharp as an infimum
if the reference is allowed to vary subject only to this bracket.
Indeed both effective envelopes are positive throughout. Take $g$ a fraction
$\epsilon\in(0,1)$ of the way from the lower to upper bracket at $e^{T-1}$,
and the reverse at $e^T$, with midpoint elsewhere. Use the full negative
and positive errors respectively at those two points, zero elsewhere,
and let $\epsilon\downarrow0$. No such sharpness for a fixed reference is implied.

## Benchmark

Use the granted prime-count bracket for $g=\pi$, $A=3400$, $L=-166$,
$U=406$ (supplied as an integration-by-parts consequence of Fiori, Kadiri
and Swidinsky, arXiv:2206.12557v2, (3)). For equal budgets $D$ write
$h(D)=H_{-166-D,406+D}(3401)$. Rational comparisons give

| D | strict bounds for $10^6 h(D)$ |
|---:|---:|
|0|751714, 751715|
|550|266182, 266183|
|624|200856, 200857|
|625|199973, 199974|
|851|463, 464|
|852|−419, −418|

For example, to reproduce the comparisons put $N_b(s)=s^5+s^4+2s^3+6s^2+24s+b$;
the numerator over $3401^6\cdot3400^6$ is
$3401^{11}N_a(3400)-3400^6 N_b(3401)^2$.
Thus **$Y_f>0.266182$** even at the requested endpoint, and $1/5$
works through budget 624. Since $h$ decreases strictly, 624 and 851
are the largest integer budgets certified by this bracket alone for
$1/5$ and a uniform positive constant respectively (the counterexamples
at the next budgets also apply to larger ones).

## A larger error scale: two critical coefficients

For fixed nonnegative $c,d$ allow instead
$$|f(x)-\pi(x)|\le x(c/t^5+d/t^6)\qquad (x\ge e^{3400}).$$
There is an eventual uniform positive constant exactly when $c<1/3$.
At $c=1/3$ eventual strict positivity for all admissible nonnegative
functions holds exactly when $d\le35/9$. Even at equality,
$$Y_f(x)>100/t^2\qquad (t\ge10001).$$

Here are details of the additional prime estimate. Fiori, Kadiri and Swidinsky,
*Sharper bounds for the error term in the prime number theorem*,
arXiv:2206.12557v2, (1), (3), Corollary 22, give
$|\pi(x)-\int_2^x ds/\log s|\le 9.2211x\sqrt t\exp(-0.8476\sqrt t)$
for $x\ge2$. For $t\ge10000$ this is less than $0.1x/t^7$:
$10v^{15}e^{-0.84v}$ decreases for $v=\sqrt t\ge100$ and
$e^{84}>2.7^{84}>10^{32}$ by the exponential series and integer arithmetic.
Let $M=x\sum_{j=0}^6 j!/t^{j+1}$. The derivative in $x$ of the integral
minus $M$ is $5040/t^8$, between zero and the derivative
$(1-7/t)/t^7$ of $x/t^7$ for $t\ge6000$.
At $t=6000$ the absolute difference is at most $3e^{6000}$ by
$\log 2>1/2$ and direct substitution. This is below $0.1x/t^7$
for $t\ge10000$ by monotonicity and $e^{4000}>2^{4000}$.
Thus $\pi$ lies strictly between $M-x/t^7$ and $M+2x/t^7$.

For any polynomial $P$ denote its shifted expression by
$Q(P)=(1-z)^{-1}P(z/(1-z))$. Its coefficient of $z^k$ is
$\sum_{j=0}^k\binom{k}{j}P_j$ by the geometric series and differentiation.
In units of $xz$, take the actual lower and upper envelopes
$\pi(x)/(xz)\mp(cz^4+dz^5)$.
The scaled difference formed with shifted lower and unshifted upper
is a lower bound for $Y_f$ for large $t$. Using the preceding estimate
these envelopes have coefficients through degree five
$(1,1,2,6,24\mp c,120\mp d)$ with remainder $O(z^6)$.
Thus shifting the lower, subtracting the squared upper and dividing by $z^4$
gives
$$1-3c+(14-7c-3d)z+O(z^2).$$
This proves the asserted positive cases away from double equality.
For necessity this same expression is attained along $t=2n$ for all
sufficiently large integers $n$: use full negative errors at $e^{2n-1}$,
full positive at $e^{2n}$, and $\pi$ elsewhere. These choices are disjoint
and eventually nonnegative. This proves all failures including the absence
of a uniform positive constant at $c=1/3$.

Finally at double equality append coefficients 719 and 722 at degree six
to the indicated lower and upper polynomials, calling them $P^-,P^+$.
For $t\ge10001$ we have $z^4Y_f>Q(P^-)-(P^+)^2$.
The coefficients through degree five on the right vanish and degree six is
$$\sum_{j=0}^6\left(\binom6j P^-_j-P^+_jP^+_{6-j}\right)=923/9.$$
The shifted series is nonnegative termwise; the squared polynomial has
degree-seven coefficient below 2300 and total coefficient sum below $900^2$
by substitution. Hence $t^2Y_f>923/9-2300z-900^2z^2>100$, as claimed.
