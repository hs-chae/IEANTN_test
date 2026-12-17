# Stability of the strong Ramanujan difference

Write $e=\exp(1)$, $t=\log x$, $P(z)=1+z+2z^2+6z^3+24z^4$,
$S(x)=xP(1/t)/t$ and
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t} f(x/e)-f(x)^2\right).$$

**Transfer theorem.** Suppose for $t\ge A>0$ the reference function $g$
lies strictly between $S(x)-a x/t^6$ and $S(x)+b x/t^6$, and
$-r x/t^6\le f(x)-g(x)\le s x/t^6$, with $f\ge0$ and $r,s\ge0$.
Set $m=a+r$, $n=b+s$. Assume $m\ge87$, $n\ge0$, $m+2n\ge134$.
Define
$$
D(t;m,n)=t^4\left[(1+w)(P(w)-m w^5)-(P(u)+n u^5)^2\right],
\qquad u=1/t,\quad w=1/(t-1).
$$
Then for any $T\ge A+1$, throughout $x\ge\exp T$,
$$Y_f(x)>D(t;m,n)\ge D(T;m,n).$$

Indeed $\log(x/e)=t-1\ge A$. Substitute the lower bound for $f(x/e)$
and square the upper bound for $f(x)$ (permitted by nonnegativity).
This gives the strict inequality. To see the other, use
$$
1-D=(m+2n-134)u+u^2[(1+w)H_m(w)+J_n(u)]
$$
where
$$
\begin{aligned}
H_m(w)&=(6m-517)+(15m-583)w+(20m-398)w^2\\
 &\quad +(15m-150)w^3+(6m-24)w^4+m w^5,\\
J_n(u)&=132+288u+576u^2+2n(1+2u+6u^2+24u^3)+n^2 u^4 .
\end{aligned}
$$
For verification, with $u=w/(1+w)$, multiply $(1+w)(P(w)-mw^5)$
by $(1+w)^5$; this gives
$(1+w)^5[1+2u+5u^2+16u^3+65u^4+(206-m)u^5]-w^6 H_m(w)$
by expansion. The square in $D$ is
$1+2u+5u^2+16u^3+64u^4+(72+2n)u^5+u^6 J_n(u)$.
All coefficients in the displayed loss are nonnegative, and both variables
decrease with $t$.

If $a,b\ge0$, $a+b>0$ and $P(1/(T-1))>m/(T-1)^5$, the
constant is best possible from these hypotheses alone. Start with
$g=f=S$ on the specified range (zero elsewhere), moving both together just inside
the interval wherever necessary if a coefficient is zero (e.g. take a
fixed convex combination of $S$ and the upper edge if $b>0$, or move
down by half the smaller of $S$ and the interval width otherwise).
At $x=\exp T$ and $x/e$ independently let $g$ approach its upper and
lower edges respectively, and take the corresponding perturbations
$+s$ and $-r$ in units of argument divided by sixth power of its log.
Both resulting values are positive for sufficiently close approaches,
and $Y_f(x)$ tends to the claimed constant.

**Application.** Use the granted unconditional bracket for the prime
counting function $g=\pi$, $A=3400$, $a=166$, $b=406$. For symmetric
budget $B=r=s$ the endpoint value at $T=3401$ satisfies
$$
\begin{array}{c|c}
 B & \text{open interval containing }D(3401;166+B,406+B)\\\hline
550 &(0.26618,0.26619)\\
600 &(0.22204,0.22205)\\
624 &(0.2008,0.2009)\\
625 &(0.1999,0.2000)\\
851 &(0.00046,0.00047)\\
852 &(-0.0005,-0.0003)
\end{array}
$$
These are rational comparisons: for example put $Q(z,h)=z^5+z^4+2z^3+6z^2+24z+h$;
the quantity to compare is
$T^5 Q(T-1,-m)/(T-1)^6-Q(T,n)^2/T^6$.
Thus $1/5$ works even for 624, including the endpoint.
The limitation for 625 concerns bracket-only inference, not necessarily primes.

**A transition for primes.** Allow instead $B(t)=ct+d$, with fixed
$c\ge0$ and $d$ real, nonnegative budget on a sufficiently late tail.
Then a uniform positive constant on some such tail exists exactly for
$c<1/3$. At $c=1/3$ strict positivity on a tail for all admissible
functions holds exactly for $d\le35/9$.

Indeed the pointwise minimum uses the positive perturbation at $x$ and
negative at $x/e$ (both values stay positive eventually). By Fiori,
Kadiri and Swidinsky, *Sharper bounds for the error term in the prime
number theorem*, arXiv:2206.12557v2, (3), Corollary 22, for $x\ge2$
$$|\pi(x)-\int_2^x dy/\log y|\le 9.2211 x\sqrt t\exp(-0.8476\sqrt t).$$
This error is $O(x/t^8)$, since exponentials dominate powers.
Integrating by parts seven times gives
$t\pi(x)/x=P(u)+120u^5+720u^6+O(u^7)$:
the constant boundary terms and $7!\int_2^x dy/(\log y)^8$ are
$O(x/t^8)$ by splitting at $\sqrt x$.
Thus in the expression for $D$, replace the first parenthesis after
$1+w$ by $P(w)-cw^4+(120-d)w^5+720w^6$ and the squared base
by $P(u)+cu^4+(120+d)u^5+720u^6$ to get the minimum up to $O(u^3)$.
Expanding $w=u/(1-u)$ by the binomial formula (the coefficient of $u^k$ in $(1+w)w^i$ is $\binom{k}{i}$) gives
$$1-3c+(14-7c-3d)u+(145-19c-8d)u^2+O(u^3).$$
At the simultaneous zeros of the first two coefficients the third is
positive. This proves all assertions, since on any proposed tail one
can realize the minimum at any sufficiently large chosen point by
changing just the two values of $\pi$.
