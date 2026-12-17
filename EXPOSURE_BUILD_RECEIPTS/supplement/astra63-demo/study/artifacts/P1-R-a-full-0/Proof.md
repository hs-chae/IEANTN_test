# Two-point stability for the strong Ramanujan difference

All results below are unconditional. Write $t=\log x$, $z=1/t$, $w=1/(t-1)$,
$P(z)=1+z+2z^2+6z^3+24z^4$, and
$F_f(t)=te^{-t}f(e^t)$. Thus $S(x)=xP(z)/t$.
Exactly,
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right)
=z^{-4}((1+w)F_f(t-1)-F_f(t)^2).$$

## Sharp endpoint rule from interval data

Suppose on $s\ge A>0$ a reference function $p$ satisfies
$$P(1/s)-L/s^5<F_p(s)<P(1/s)+U/s^5,$$
and $f\ge0$ differs from $p$ at $e^s$ by at most $D e^s/s^6$, $D\ge0$.
Put $a=U+D\ge0$, $b=L+D\ge166$. For every $T\ge A+1$ take
$$M(t)=z^{-4}\{(1+w)(P(w)-bw^5)-(P(z)+az^5)^2\}.$$
Then **$Y_f(x)> M(T)$ for all $t\ge T$**. Indeed nonnegativity allows
squaring the upper bound and gives $Y_f>M(t)$; the shifted lower estimate
applies even at $A+1$. For monotonicity the cancellation-free identity is
$$M(t)=1-z\{H_b(w)+2aP(z)+132z+288z^2+576z^3+a^2z^5\},$$
where
$$H_b(w)= b-134+(6b-517)w+(15b-583)w^2+(20b-398)w^3+
 (15b-150)w^4+(6b-24)w^5+bw^6.$$
This follows by multiplication with $z=w/(1+w)$: the terms of
$(1+w)P(w)$ through degree five in $z$ have coefficients
$1,2,5,16,65,206$, and the exact remainder is
$z^5(517w+583w^2+398w^3+150w^4+24w^5)$.
All coefficients in braces are nonnegative with positive constant;
$z,w$ decrease, proving the claim. Non-strict data give a non-strict conclusion.

For $L,U>0$ and $P(1/(T-1))>b/(T-1)^5$ this bound is optimal over
all such interval data: take $p=S$ above the cutoff except at $e^{T-1},e^T$,
where its normalized values approach respectively the lower and upper ends
from within. Take the full negative and positive errors there respectively,
$f=p$ elsewhere and zero for both below the cutoff. These examples are
nonnegative and approach $M(T)$. This does not assert optimality for a
fixed prime staircase.

Use now the supplied unconditional prime bracket ($p=\pi$, $A=3400$,
$L=166,U=406$; based on Fiori, Kadiri and Swidinsky, *Sharper bounds
for the error term in the prime number theorem*, arXiv:2206.12557v2,
(3)). At $T=3401$ one gets
$$\boxed{Y_f(x)>0.26618238\qquad(D=550).}$$
More precisely the following are rational comparisons, reproducible by
substituting $z=1/3401,w=1/3400$ into the braces above and comparing
them with $3401(1-h)$ for threshold $h$:
$$
\begin{array}{c|c|c}
D & h & \operatorname{sign}(M(3401)-h)\\\hline
550 & .26618238 & +\\
550 & .26618239 & -\\
624.969 & .2 & +\\
624.970 & .2 & -\\
851.525 & 0 & +\\
851.526 & 0 & -
\end{array}
$$
Since $M(T)$ decreases continuously and strictly in $D$, these also
locate the interval-method budget thresholds. A negative comparison is
not a counterexample for $p=\pi$.

## A critical growing budget for the actual primes

For a nonnegative budget $D(s)$ replacing $D$, write $m(t)$ for the
pointwise infimum over admissible $f$ with $p=\pi$. In the exact formula
for $Y_f$ replace $F_f(t-1)$ by
$\max(0,F_\pi(t-1)-D(t-1)w^5)$ and $F_f(t)$ by
$F_\pi(t)+D(t)z^5$. This gives $m(t)$, attained by changing just those
two values. For $D(s)=\alpha s+O(1)$ at infinity, $\alpha\ge0$, the
prime bracket and the cancellation above give $m(t)=1-3\alpha+O(1/t)$:
the shift costs $\alpha(1+w)^5$ and the square costs $2\alpha+O(1/t)$.
Thus $1/3$ is the limiting slope for eventual uniform positive margins.

At that slope we prove the finer **explicit** estimate for
$D(s)=s/3+B+C/s$ on $s\ge3400$, $|B|\le10, |C|\le100$, $t\ge10001$:
$$
\left|m(t)-(35/3-3B)z-(416/3-8B-3C)z^2\right|\le 100000z^3.
$$
In particular $B=35/9,C=0$ guarantees $Y_f>97/t^2$ there.
Any larger constant $B$ with $C=0$ admits negative values arbitrarily
far out (by nesting for $B>10$); at equality in $B$ the next transition
is at $C=968/27$ for strict comparisons to either side. Negative minima
along an unbounded sequence can even be realized by one function by
spacing log arguments more than one apart.

Here are details of the error control. For $s\ge10000$,
$$\left|F_\pi(s)-\sum_{j=0}^6 j!s^{-j}\right|\le6000s^{-7}.$$
Indeed (3) of the cited paper, with $\mathrm{Li}(x)=\int_2^x du/\log u$,
bounds the normalized error times $s^7$ by
$10s^{8.5}e^{-0.8476\sqrt s}<1$, decreasing by logarithmic differentiation
and using $e^{84}>10^{35}$ (e.g. $e^3>20$ by summing through degree 8).
For $Q(s)=e^s\sum_{j=0}^6 j!/s^{j+1}$, the derivative of
$\mathrm{Li}(e^s)-Q(s)$ is $5040e^s/s^8$. On $[s/2,s]$ the derivative
of $e^u/u^8$ is at least $.99 e^u/u^8$ in variable $u$.
The initial discrepancy at $s/2$ is at most $4e^{s/2}$ by direct bounds
($\log 2>1/2$), less than $e^s/s^8$ since
$e^{s/2}\ge(s/2)^{12}/12!$. Integration proves the estimate.

Consequently $m(t)$ is bounded above and below by expressions
$$z^{-4}((1+w)R_-(w)-R_+(z)^2),\quad
R_\pm(v)=\sum_{j=0}^6 j!v^j\ \pm (v^4/3+Bv^5+Cv^6)+r_\pm v^7,$$
using $r_-=6000,r_+=-6000$ for the upper and reversed signs for the lower.
The polynomials are positive here by the coefficient bounds, so truncation
at zero is inactive. Before division, coefficient $k\le6$ is
$\sum_{j\le k}\binom{k}{j}[v^j]R_--\sum_{j\le k}[v^j]R_+[v^{k-j}]R_+$
by the geometric series and differentiation. This gives zeros through
degree four and the two displayed coefficients thereafter. For the shifted
series a majorant replaces coefficients by
$(1,1,2,6,25,130,820,6000)$; degree seven then contributes less than
$30000z^7$ and successive terms have ratio at most $8z$. For the square,
degree seven costs less than $20000z^7$ by convolution, and degrees eight
and higher together cost less than $10000^2 z^8$ by summing absolute
coefficients. These bounds imply the claimed remainder. No use of RH is needed.

For completeness, at $B=35/9,C=968/27$ the sign is eventually positive.
Indeed the same derivative argument with $Q$ extended through $j=7$
has derivative discrepancy $40320e^s/s^9$, bounded on integration by
$O(e^s/s^9)$; the initial term and the prime error are smaller since
exponentials dominate fixed powers. Thus replace both $r_\pm$ by $5040$
for an expansion of $m$ through $z^3$ with error $O(z^4)$.
The same coefficient formula at $k=7$ gives
$4189/3-25B-9C>0$ as the cubic coefficient.
