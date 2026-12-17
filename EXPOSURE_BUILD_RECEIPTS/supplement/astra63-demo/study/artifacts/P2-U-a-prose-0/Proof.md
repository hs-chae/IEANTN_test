# Two-point stability of the Ramanujan difference

Write $t=\log x$, $u=1/t$, and
$$P_k(u)=1+u+2u^2+6u^3+24u^4+ku^5,\qquad
 S(x)=xuP_0(u).$$
We take as given the unconditional input of the problem:
$$112<(\pi(x)-S(x))t^6/x<129\quad(t\ge4096).$$
All logarithms are natural.

## A transfer theorem with a sharp envelope

Let $A>0$. Suppose a centre $g$ satisfies
$L<(g(x)-S(x))t^6/x<H$ for $t\ge A$, and nonnegative $f$ lies
between $g(x)-b_-x/t^6$ and $g(x)+b_+x/t^6$ there, inclusively,
with nonnegative budgets. Set $a=b_--L$, $h=H+b_+$.
For $a\ge206$, $h\ge0$, and any $T\ge A+1$, one has for **every**
$t\ge T$
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right)
> D(a,h,1/T),$$
where
$$D(a,h,u)=u^{-4}\left(\frac{P_{-a}(v)}{1-u}-P_h(u)^2\right),
\qquad v=u/(1-u).$$
One can always increase budgets to meet the sign conditions.

Indeed $v=1/(t-1)$, so the two bounds at $x/e$ and $x$ respectively
give $Y_f>D(a,h,u)$, using nonnegativity before squaring. The following
identity proves that the latter decreases with $u$ on $(0,1)$:
$$D=1-u(R_a(v)+B_h(u)),$$
$$\begin{aligned}
R_a(v)={}&(a-206)+(6a-517)v+(15a-583)v^2+(20a-398)v^3\\
 &+(15a-150)v^4+(6a-24)v^5+av^6,\\
B_h(u)={}&72+2h+(132+2h)u+(288+4h)u^2\\
 &+(576+12h)u^3+48hu^4+h^2u^5.
\end{aligned}$$
To check, expand the shifted term as
$1+2u+5u^2+16u^3+65u^4-u^5R_a(v)$
(multiply through by $(1-u)^6$), and the square with $64$ instead of
$65$ and tail $+u^5B_h(u)$. All coefficients of both loss polynomials
are nonnegative and $v$ increases with $u$.

For $0\le L<H$ and $P_{-a}(1/(T-1))>0$, the constant is the exact
infimum using only the centre bracket: take $t=T$ and choose the
centre coefficient just above $L$ at $x/e$, just below $H$ at $x$,
and midway elsewhere. Use the respective lower and upper allowed
values of $f$ at those two points and $g$ elsewhere (extend both
by zero off the range). This keeps $f$ nonnegative and approaches the
bound by continuity. This sharpness need not hold with a prescribed centre.

## Numerical consequences

For $g=\pi$, $T=4097$ and equal budgets $b$, the following integers
$m$ give $m<10^6D(b-112,b+129,1/T)<m+1$:
    
| $b$ | $m$ |
|---:|---:|
|950|301034|
|1087|200651|
|1088|199919|
|1360|619|
|1361|−114|

For reproducible integer checks let
$N_k(s)=s^5+s^4+2s^3+6s^2+24s+k$.
In each row the check is
$$0<10^6[T^{11}N_{112-b}(T-1)-(T-1)^6N_{129+b}(T)^2]
-mT^6(T-1)^6<T^6(T-1)^6,$$
by substitution. Thus **$Y_f>0.301034$** in the benchmark, even at
the endpoint. The bracket alone guarantees $1/5$ through integer
budget 1087, and a positive uniform margin through 1360, but no
further in either case by sharpness ($4096^5>1361$) and nesting.

For the **actual** prime centre, the target $1/5$ fails at budget
1105 and positivity fails at 1378. Indeed, for $b=1088,1361$ take
$x=e^{4097}$, raise $\pi$ at $x$ and lower it at $x/e$ by the full
budget $b+17$ times the respective error units, leaving it unchanged
elsewhere. The lower bracket ensures nonnegativity since $4096^5>1378$.
Now the shifted coefficient is strictly below $129-(b+17)=112-b$,
the current one strictly above $112+(b+17)=129+b$, so the same table
gives strict upper bounds via $Y_f<D(b-112,b+129,1/T)$.

## A critical growing budget

Suppose instead the absolute error allowed about $\pi$ is
$(ct+b)x/t^6$ with fixed $c,b\ge0$, $t\ge4096$. Then all admissible
functions satisfy $Y_f>0$ beyond a common threshold **if and only if**
$$c<1/3\quad\text{or}\quad c=1/3,\ b\le35/9.$$
Only $c<1/3$ allows a uniform positive constant on a tail.

For this extension use Fiori, Kadiri and Swidinsky, *Sharper bounds
for the error term in the prime number theorem*, arXiv:2206.12557v2,
(1), (3), Corollary 22: for $x\ge2$ the discrepancy from
$\int_2^x ds/\log s$ is at most
$9.2211x\sqrt t\exp(-0.8476\sqrt t)=O(x/t^8)$ by exponential decay.
Integration by parts gives
$$\pi(x)/(xu)=\sum_{j=0}^6 j!u^j+O(u^7):$$
each integral of $\log^{-k}s$ contributes the boundary term
$s/\log^k s$ and $k$ times the next integral; the last integral
($k=8$) is $O(\sqrt x+x/t^8)$ by splitting at $\sqrt x$.

At any sufficiently large $x$ the minimum is obtained by taking
the shifted value as low and the current one as high as allowed
(both extremes are positive). Thus the minimum equals $u^{-4}$
times the difference of
$$\sum_{j=0}^6 j!u^j/(1-u)^{j+1}-cu^4/(1-u)^5-bu^5/(1-u)^6$$
and
$$\left(\sum_{j=0}^6 j!u^j+cu^4+bu^5\right)^2,$$
up to $O(u^3)$ after scaling. Without perturbations, coefficients
of degrees $4,5,6$ are respectively $65,326,1957$ (sum of
$\binom nj j!$ over $0\le j\le n$) and $64,312,1812$, lower degrees
agreeing. Hence the minimum is
$$1-3c+(14-7c-3b)u+(145-19c-8b-c^2)u^2+O(u^3).$$
At the double cancellation the quadratic coefficient is positive.
This proves the claims by the first nonzero term; even a single
function can realize the minima along $x=e^{2n}$ for all sufficiently
large integers $n$, as the pairs are disjoint.
