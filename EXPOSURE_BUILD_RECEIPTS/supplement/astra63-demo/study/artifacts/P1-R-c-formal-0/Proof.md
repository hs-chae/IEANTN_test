# Stability with a sixth-order error

Use natural logarithms. For positive arguments write
\[
 P_d(z)=1+z+2z^2+6z^3+24z^4+d z^5,\quad
 H_d(x)=x z P_d(z),\qquad z=1/\log x
\]
when $x>1$. Thus $H_0=S$. The only prime-number input up to the final refinement is the granted unconditional bracket
$H_{-166}<\pi<H_{406}$ on $[e^{3400},\infty)$ (supplied consequence of A. Fiori, H. Kadiri and J. Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3), by integration by parts). We use this bracket directly, not a claim that (3) itself states it. RH is unnecessary throughout.

**Endpoint theorem.** Let $A>0$, $a\ge206$, $d\ge0$. Suppose $f$ is nonnegative and
$H_{-a}\le f\le H_d$ from $e^A$ onwards. Put
\[
 R_a(w)=(1+w)\big[a-206+(5a-311)w+(10a-272)w^2+
 (10a-126)w^3+(5a-24)w^4+a w^5\big],
\]
\[
 T_d(z)=72+2d+(132+2d)z+(288+4d)z^2+
 (576+12d)z^3+48d z^4+d^2 z^5.
\]
For $t=\log x\ge A+1$ one has
\[
 Y_f(x):=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right)
 \ge L(t;a,d):=1-\frac{R_a(1/(t-1))+T_d(1/t)}{t}
 \ge L(A+1;a,d).
\]
The first inequality is strict if the lower bracket is strict. The last bound is optimal for the closed envelope class if $P_{-a}(1/A)\ge0$.

Indeed, with $w=1/(t-1)$ we have $z=w/(1+w)$. The two envelope values, lower at $x/e$ and upper at $x$, give by nonnegativity
\[
 Y_f(x)\ge z^{-4}\big[(1+w)P_{-a}(w)-P_d(z)^2\big].
\]
To see the cancellation, put $Q(z)=1+2z+5z^2+16z^3+64z^4$. Squaring gives $P_d(z)^2=Q(z)+z^5T_d(z)$. Expanding
$(1+w)^5P_{-a}(w)-(1+w)^4(Q(z)+z^4)$
gives $-w^5R_a(w)/(1+w)$, proving the formula. The coefficients of both loss polynomials are nonnegative, so the loss decreases with $t$. For optimality take $f=H_d$ above the cutoff except at $e^A$, where it equals $H_{-a}$, and zero below. This gives equality at $e^{A+1}$.

**Benchmark.** For error at most $B x/(\log x)^6$ about $\pi$, take $A=3400$, $a=166+B$, $d=406+B$ for $B\ge40$ (smaller errors also qualify at 40). In particular
\[
 B=550:\quad Y_f>133/500,\qquad
 B=624:\quad Y_f>1/5.
\]
Here are details to verify the arithmetic. In both cases $a\le790,d\le1030$, $w=1/3400$, $z=1/3401$. In expanded $R$ and $T$ the sum of the linear coefficients is at most $6(790)-517+132+2060=6415$, and every coefficient of degrees 2 through 6 is at most $1100000$. Hence the total beyond the constants is at most
$6415/3400+2200000/(3400\cdot3399)< 21/10$.
The constants sum to $844+3B$, and $2494+21/10<3401(1-133/500)$, $2716+21/10<3401(1-1/5)$. This includes the endpoint because $x/e\ge e^{3400}$.

At $B=625$ the envelope guarantee falls below $1/5$: the constants give 2719 and the linear terms alone add at least $(6\cdot791-517+132+2\cdot1031)/3401>9/5$. The optimality condition holds since $791<3400^5$. This is a limitation of these envelopes, not a counterexample for $\pi$.

**Critical growth of errors.** Replace the budget by $b x/(\log x)^5$, $b\ge0$. A uniform strictly positive constant for all sufficiently large arguments and all such perturbations exists exactly for $b<1/3$. Indeed, pointwise the same calculation gives $Y_f(x)\ge L(t;166+b(t-1),406+bt)$ (the identity does not require the coefficient sign conditions). As $t\to\infty$ this tends to $1-3b$: only the terms constant in $w,z$ survive after division by $t$, since the coefficients grow at most linearly except for $d^2z^5=O(t^{-3})$. Thus for $b<1/3$ even $(1-3b)/2$ works eventually.

For necessity, at $x_n=e^{3402+2n}$, $n=1,2,\ldots$, add the full allowed error to $\pi$, at $x_n/e$ subtract it with truncation at zero, and elsewhere leave $\pi$ unchanged. These prescriptions do not overlap and truncation is inactive eventually by the bracket ($\pi(y)\sim y/\log y$). The exact calculation then gives $Y_f(x_n)=L(t_n;a_n,d_n)$ for $t_n=\log x_n$, with $a_n=b(t_n-1)+O(1)$ and $d_n=bt_n+O(1)$ by the same bracket. The limit is again $1-3b$, excluding a positive uniform margin even at equality.

**Refinement at criticality (eventual sign).** For budgets $(t/3+c)x/t^6$ with fixed $c\ge0$, every permitted function satisfies $Y_f(x)>0$ eventually, with common cutoff, if and only if $c\le35/9$. This assertion concerns sign, not a constant margin.

Here we additionally use Fiori–Kadiri–Swidinsky, cited above, (3) (see also Corollary 22): for $x\ge2$,
$|\pi(x)-\int_2^x du/\log u|\le9.2211 x\sqrt t\exp(-0.8476\sqrt t)$.
Write $\pi(x)=H_{h(t)}(x)$. Then
$h(t)=120+720/t+O(t^{-2})$.
Indeed the displayed error is $O(x/t^8)$ since exponential decay beats powers. Integrating the integral by parts seven times via
$(u/\log^k u)'=1/\log^k u-k/\log^{k+1}u$
gives the terms $j!x/t^{j+1}$ for $0\le j\le6$, fixed constants and $7!\int_2^x du/\log^8 u=O(\sqrt x+x/t^8)$ by splitting at $\sqrt x$.

The pointwise minimum for large $t$ is therefore $L(t;a,d)$ with
$a=(t-1)/3+c-h(t-1)$ and $d=t/3+c+h(t)$, since subtracting the full budget leaves a positive value. To track terms through order $1/t$ in $R+T$, the constant, linear and quadratic groups respectively give
\[
\begin{aligned}
 a+2d-134 &= t+3c-14-1/3+720/t+O(t^{-2}),\\
 (6a-517)w+(132+2d)z &=8/3+(8c-865)/t+O(t^{-2}),\\
 (15a-583)w^2+(288+4d)z^2 &=19/(3t)+O(t^{-2}).
\end{aligned}
\]
Higher groups are $O(t^{-2})$ by inspection. Thus the minimum is
$(35/3-3c)/t+(145-8c-19/3)/t^2+O(t^{-3})$.
At equality the second coefficient is $968/9>0$. For $c>35/9$ the same disjoint-pair construction with the revised budget realizes negative values arbitrarily far out.
