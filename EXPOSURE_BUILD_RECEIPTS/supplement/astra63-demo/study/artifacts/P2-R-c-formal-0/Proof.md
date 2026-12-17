# Stability at two logarithmically adjacent points

All conclusions are unconditional. Write $t=\log x$, $s=t-1$,
$$P_a(v)=v^5+v^4+2v^3+6v^2+24v+a,\qquad
 F_a(y)=yP_a(\log y)/(\log y)^6.$$
The given prime estimate is $F_{112}<\pi<F_{129}$ for $y\ge e^{4096}$;
we take it as supplied. Define
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right).$$

## Transfer and endpoint rule

Suppose $A\ge5$, $L\le -200$, $U\ge129$, and $f\ge0$ satisfies
$F_L<f<F_U$ on $[e^A,\infty)$. Then for every $x\ge e^{A+1}$,
$$Y_f(x)> D(s;L,U)\ge D(A;L,U),\qquad
D(s;L,U)=\frac{(s+1)^5 P_L(s)}{s^6}
 -\frac{P_U(s+1)^2}{(s+1)^6}.$$
Thus for a reference function strictly between $F_a,F_b$ and downward
and upward error allowances $B_-, B_+$ in units $y/(\log y)^6$,
use $L=a-B_-$, $U=b+B_+$ (widen outward if needed).

Indeed $x/e\ge e^A$ and $\log(x/e)=s$. Substitute the lower bound at
$x/e$ and the upper bound at $x$; squaring preserves the latter by
nonnegativity. This gives the strict inequality, without needing the
lower bound to be positive. By expansion
$$s^6(s+1)^6(D-1)= (s+1)^{11}P_L(s)-s^6P_U(s+1)^2-s^6(s+1)^6
=\sum_{i=0}^{11}h_i s^i,$$
where in ascending order the coefficients are
$$\begin{aligned}
&L,\quad 11L+24,\quad55L+270,\quad165L+1388,\\
&330L+4313,\quad462L+9032,\\
&462L-U^2-68U+12307,\quad330L-102U+11266,\\
&165L-56U+7591,\quad55L-32U+3692,\\
&11L-12U+1055,\quad L-2U+134.
\end{aligned}$$
All are negative. Each $s^{i-6}(s+1)^{-6}$ is nonincreasing since
its logarithmic derivative is at most $5/s-6/(s+1)\le0$.
This proves the rule. When $P_L(A)\ge0$, the constant is the infimum
for the interval information alone: take the midpoint elsewhere
and approach the two indicated extremes from within at $e^A,e^{A+1}$.
The midpoint is positive since $P_L$ is increasing on positive arguments.
This does not assert sharpness for a prescribed reference function.

## Numerical robustness

Set $A=4096$ and take both allowances equal to $B$ for the prime estimate.
For $B\ge312$ put $d(B)=D(4096;112-B,129+B)$.
The following are strict rational enclosures (multiply by
$10^6\cdot4096^6\cdot4097^6$ to check directly):
$$\begin{array}{r|rr}
B &\multicolumn{2}{c}{10^6 d(B)\text{ lies between}}\\\hline
950&301034&301035\\
1087&200651&200652\\
1088&199919&199920\\
1360&619&620\\
1361&-114&-113
\end{array}$$
In particular **$Y_f>0.301034$** for the requested budget, and $1/5$
still works through budget 1087, by inclusion of error classes.
The endpoint test gives a positive uniform constant through 1360.
As $d$ is continuous strictly decreasing (the first term decreases and
the subtracted square increases), the exact cutoffs for the interval
test are the unique roots of $d(B)=1/5$ and $d(B)=0$ in the respective
adjacent integer pairs above. At the second root strict pointwise
positivity alone follows, not a positive uniform margin, from these
intervals. Here $P_{112-B}(4096)>0$ throughout the tabulated range.

## A sharp eventual transition for the actual primes

Allow instead errors $y(c/(\log y)^5+d/(\log y)^6)$ with fixed
$c\ge0$, $d$ real, assuming this is nonnegative for $y\ge e^{4096}$.
There is a uniform positive lower bound on some tail for all such
nonnegative perturbations of $\pi$ iff $c<1/3$. Eventual strict
positivity, with a common starting point, holds also for $c=1/3$
exactly when $d\le35/9$; for $c>1/3$ it fails.

To prove this refinement use Fiori, Kadiri and Swidinsky, *Sharper bounds
for the error term in the prime number theorem*, arXiv:2206.12557v2,
(3), p. 2: for $y\ge2$,
$$|\pi(y)-\int_2^y du/\log u|\le
9.2211 y\sqrt{\log y}\exp(-0.8476\sqrt{\log y}).$$
After division by $y$ this is smaller in order than every inverse
logarithmic power. With $w=1/\log y$,
$\pi(y)/y=\sum_{j=0}^6 j!w^{j+1}+O(w^8)$:
the derivative of $y$ times that sum is $w-7!w^8$, and the integral of
$1/(\log u)^8$ from 2 to $y$ is $O(\sqrt y+yw^8)$ by splitting at
$\sqrt y$.

Write $r_\pm(w)=\pi(y)/y\pm(cw^5+dw^6)$; both are positive for small
positive $w$. With $z=1/t$, the exact pointwise minimum for sufficiently
large $x$ is
$$z^{-6}[z r_-(z/(1-z))-r_+(z)^2]
=1-3c+(14-7c-3d)z+(145-19c-8d)z^2+O(z^3).$$
Indeed the two extremes can be assigned independently. For the expansion,
if $a_j^\pm$ are the coefficients $j!$ modified at indices 4 and 5 by
$\pm c,\pm d$ respectively, the coefficient of $z^{n+2}$ in the brackets
for $0\le n\le6$ is
$\sum_{j=0}^n [\binom nj a_j^- -a_j^+a_{n-j}^+]$
by the binomial expansion. At the double cancellation $c=1/3,d=35/9$
the quadratic coefficient is $968/9>0$. The signs and limits prove
the assertions: even a single admissible function can realize these
minima along $x=e^{3k}$ for all sufficiently large integers $k$,
since the pairs are disjoint; use $\pi$ elsewhere. No RH is needed.
