# A sharp two-point transfer for the strong Ramanujan difference

Write $t=\log x$, $q=1/t$, $r=1/(t-1)$ and
$P(z)=1+z+2z^2+6z^3+24z^4$. For a function $f$ put
$F(s)=s f(e^s)/e^s$. The difference in question is
$$Y_f(x)=\frac{(1+r)F(t-1)-F(t)^2}{q^4}
=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right).$$

**Transfer theorem.** Suppose $A>0$, $L\ge87$, $U\ge24$ and
$$0\le F(s),\qquad P(1/s)-L/s^5\le F(s)\le P(1/s)+U/s^5
\qquad(s\ge A).$$
Set
$$
\begin{aligned}
D_L(r)&=(6L-517)r+(15L-583)r^2+(20L-398)r^3\\
 &\quad +(15L-150)r^4+(6L-24)r^5+Lr^6,\\
C_{L,U}(q,r)&=L+2U-134+D_L(r)+132q+288q^2+576q^3\\
 &\quad+2U(P(q)-1)+U^2 q^5,\\
H_{L,U}(t)&=1-q C_{L,U}(q,r).
\end{aligned}
$$
For every $t\ge A+1$,
$$Y_f(e^t)\ge H_{L,U}(t)\ge H_{L,U}(A+1).$$
The first inequality is strict if the lower estimate at $t-1$ is strict.
In particular the conclusion allows separate enlargements of the two error
budgets, and raising the starting point simply requires reevaluating the formula.

Indeed replace $F(t-1)$ by its lower bound and $F(t)$ by its upper bound,
using nonnegativity to square. This gives exactly $H$: to verify, expand
$$
(1+r)(P(r)-Lr^5)=1+2q+5q^2+16q^3+65q^4
+q^5(206-L-D_L(r)),
$$
which follows by multiplying by $(1+r)^5$ and using $q(1+r)=r$.
Also $P(q)^2=1+2q+5q^2+16q^3+64q^4+72q^5+132q^6+288q^7+576q^8$.
Every coefficient of $C$ is nonnegative, and both arguments decrease with
$t$, proving the second inequality.

If $P(1/A)>L/A^5$, the uniform bound is optimal for these envelope data:
take $F=P(1/s)$ except at $A,A+1$, using the lower then the upper
endpoint there. With strict envelopes, approach those values from inside.
In either case define $f(e^s)=e^s F(s)/s$ on the ray and zero elsewhere.

**Application.** Use just the granted unconditional prime-counting estimate
$$P(1/s)-166/s^5<s\pi(e^s)/e^s<P(1/s)+406/s^5\qquad(s\ge3400)$$
(the supplied consequence of Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2,
(3)). No other prime estimate or RH is used.
If $f\ge0$ and $|f(x)-\pi(x)|\le b x/t^6$ for $t\ge3400$, $b\ge0$,
take $L=166+b$, $U=406+b$. At $b=550$, substitution gives, for every
$t\ge3401$ including equality,
$$
Y_f(x)>
\frac{159086239570099032583030161628759013425621}
{597658778023155461158642322704000000000000}>0.26618.
$$
The optimality statement concerns envelope information, not the actual
primes: even a center subject only to the displayed prime bounds can approach
the two opposite extremes independently, with the perturbation directed
outwards at both points (provided the lower perturbed value is positive).

For clarity, substituting into
$$
3401^4 \left[\frac{3401}{3400}
  \left(P(1/3400)-\frac{166+b}{3400^5}\right)
  -\left(P(1/3401)+\frac{406+b}{3401^5}\right)^2\right]
$$
gives a value above $1/5$ at $b=624$ and below it at $625$;
positive at $851$ and negative at $852$ (by clearing denominators).
Thus 624 and 851 are the respective largest integer budgets certifiable
from the pointwise center bounds alone, since admissible sets grow with
the budget and $3400^5>166+852$.

**Critical scale.** More generally allow error $x(b/t^6+d/t^5)$,
$b,d\ge0$. With the same $L,U$, the new lower bound at $t$ is
$$
H_{L,U}(t)-d\big((1+r)^5+2(P(q)+Uq^5)\big)-d^2q^4.
$$
Indeed subtract $dr^4$ at the shifted lower endpoint and add $dq^4$ at
the upper endpoint before squaring. Again the minimum of this bound on any
ray $t\ge T\ge3401$ is at $T$. For example $b=550$, $d=1/50$
still gives more than $0.206$ at $3401$ by substitution.

There exists a common strictly positive constant on some such ray **if and
only if** $d<1/3$. Sufficiency follows from the limit $1-3d$ of this
explicit bound. For necessity take $f=\pi$ except at $e^{2n-1},e^{2n}$
for all sufficiently large integers $n$, subtracting the full allowed
error at the former and adding it at the latter. This preserves nonnegativity
since the normalized prime count tends to one and normalized error to zero.
At $t=2n$ the two normalized values differ from the two substituted endpoints
by at most $572r^5$ and $572q^5$, respectively. Since both upper-point
values tend to one, factoring the difference of squares shows that the
discrepancy in $Y$ is $O((r^5+q^5)/q^4)=o(1)$. Thus the limit along this
sequence is exactly $1-3d$, even for the actual prime center.
