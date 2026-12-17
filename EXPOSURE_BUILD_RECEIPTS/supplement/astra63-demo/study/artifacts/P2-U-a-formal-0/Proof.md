# Two-point stability of the strong Ramanujan inequality

Write $t=\log x$, $e=\exp(1)$, and put
$$p_z(u)=1+u+2u^2+6u^3+24u^4+zu^5,\quad
 B_z(x)=x p_z(1/t)/t=S(x)+zx/t^6.$$
Here $S=B_0$. Use the granted unconditional input
$B_{112}<\pi<B_{129}$ on $[e^{4096},\infty)$, where $\pi$ counts primes
up to and including the argument.

**Endpoint theorem.** Let $A>0$, $L\le-100$, $U\ge129$. Define
$$D(v) = \frac{(1+v)^4}{v^4}
  \left((1+v)p_L(v)-p_U(v/(1+v))^2\right).$$
For $c\ge0$, test just $D(1/A)\ge c$. If it passes, then
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right)\ge c
\qquad(x\ge e^{A+1})$$
for every nonnegative $f$ between $B_L$ and $B_U$ on $[e^A,\infty)$.
Strict pointwise bounds give strict output. If $B_L(e^A)\ge0$ the test
is also necessary for this closed band: take $f=B_U$ throughout
the ray except at $e^A$, where one takes $B_L$ instead (extend by zero below).

Indeed $s=t-1\ge A$, so the shifted point is covered, and setting $v=1/s$
gives $1/t=v/(1+v)$. Substituting the lower bound at $x/e$ and squaring
the nonnegative upper comparison at $x$ gives $Y_f(x)\ge D(v)$ with
equality for the stated extremizer at $t=A+1$. To verify the test, expand
$F=(1+v)^6D(v)$; the coefficients in ascending order are
$$\begin{array}{r|l}
0&1\\
1&140+L-2U\\
2&1070+11L-12U\\
3&3712+55L-32U\\
4&7606+165L-56U\\
5&11272+330L-102U\\
6&12308+462L-68U-U^2\\
7&9032+462L\\
8&4313+330L\\
9&1388+165L\\
10&270+55L\\
11&24+11L\\
12&L
\end{array}$$
Every nonconstant coefficient is negative. Hence $F-c(1+v)^6$
is decreasing on $[0,1/A]$ and is nonnegative there if it is at the right endpoint.

**Numerical conclusions.** For a center between $B_a,B_b$ and errors
between $-r x/t^6$ and $q x/t^6$, take $L=a-r,U=b+q$ subject to
the theorem's conditions. At $A=4096$, the following exact rational
comparisons use $L=112-d,U=129+d$, where $d$ is a symmetric budget.
The third column interchanges 112 and 129 in those formulas.
Each entry $n$ means $n<10^6 D(1/A)<n+1$.
 
| $d$ | lower | interchanged |
|---:|---:|---:|
|950|301034|313490|
|1087|200651|213108|
|1088|199919|212375|
|1105|187462|199919|
|1360|619|13075|
|1361|−114|12342|
|1378|−12570|−114|

For direct verification, start at the degree-12 coefficient and successively
replace $h$ by $h/4096+$ the next coefficient down to degree zero, then
multiply by $10^6(4096/4097)^6$ and compare to the two integers.

Thus for $\pi$ the requested bound holds even with **0.301034** at 950,
and $1/5$ holds through 1087; positivity holds through 1360 with a uniform
margin. These latter two integer cutoffs are sharp for reasoning from the
bracket alone: at the next integer use a substitute center just above
$B_{112}$ at $e^A$ and just below $B_{129}$ at $e^{A+1}$, halfway elsewhere
on the ray. Use errors of opposite signs (minus at the smaller argument,
plus at the larger), zero elsewhere. Strict failure persists by continuity
in the two values. All these lower choices are positive since $4096^5>1400$.
For the actual prime count the interchanged column is an upper bound on
the endpoint output for those same signed errors about $\pi$, by the
opposite bracket inequalities. Hence 1105 already fails for $1/5$, and
1378 fails for positivity; larger allowances include these counterexamples.
No assertion of exact prime-count cutoffs is needed.

**Further consequence: the critical error scale.** For fixed $b,d\ge0$,
allow absolute errors about $\pi$ of size
$$E(x)=x(b/t^5+d/t^6)\qquad (t\ge4096).$$
Then $Y_f(x)>0$ eventually, uniformly in the sense of a common starting
point for all admissible nonnegative $f$, exactly when
$$b<1/3\quad\text{or}\quad b=1/3,\ d\le35/9.$$
An eventual constant positive lower bound exists exactly when $b<1/3$.

For this claim use A. Fiori, H. Kadiri and J. Swidinsky,
*Sharper bounds for the error term in the prime number theorem*,
arXiv:2206.12557v2, (3), p. 2 (Corollary 22):
for $x\ge2$,
$$\left|\pi(x)-\int_2^x\frac{dy}{\log y}\right|
\le9.2211x\sqrt t\exp(-0.8476\sqrt t).$$
This is $O(x/t^8)$ by exponential decay. The derivative of
$x\sum_{j=0}^6 j!/t^{j+1}$ is $1/t-7!/t^8$. Integrating, the remaining
integral of $(\log y)^{-8}$ is $O(x/t^8)$ by splitting at $\sqrt{x}$
(the first piece is $O(\sqrt x)$), so this sum times $x$ approximates
$\pi$ within $O(x/t^8)$.

Put $u=1/t$ and $Q_\pm(u)=\sum_{j=0}^6 j!u^j\pm(bu^4+du^5)$.
The pointwise minimum at each sufficiently large $x$ is given by
$\pi-E$ at $x/e$ and $\pi+E$ at $x$, feasible since $E=o(\pi)$.
By the expansion just proved this gives
$$\begin{aligned}
\min_f Y_f(x)
 &=u^{-4}\left(\frac{Q_-(u/(1-u))}{1-u}-Q_+(u)^2+O(u^7)\right)\\
 &=1-3b+(14-7b-3d)u+(145-19b-8d)u^2+O(u^3).
\end{aligned}$$
Indeed if $q_j^\pm$ are the coefficients of $Q_\pm$, the degree-$k$
difference inside parentheses for $0\le k\le6$ is
$\sum_{j=0}^k(\binom{k}{j}q_j^- - q_j^+q_{k-j}^+)$ by the binomial series.
At the double boundary the quadratic coefficient is $968/9>0$,
so the first nonzero term proves both criteria. Even a single function
can realize these minima along an unbounded sequence: use the paired
choices for $x=e^{2n}$ for all sufficiently large integers $n$, and
$\pi$ elsewhere.
