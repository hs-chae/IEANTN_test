# Endpoint stability of the strong Ramanujan difference

Use natural logs. Write
\[
 P(u)=1+u+2u^2+6u^3+24u^4,\quad
 F(t)=t e^{-t} f(e^t),\quad L(t)=P(1/t)-b/t^5,\quad U(t)=P(1/t)+c/t^5 .
\]
For \(A>0, b\ge206, c\ge0\), suppose \(0\le F\) and
\(L\le F\le U\) on \([A,\infty)\). Define
\[
 R(q)=65q+49q^2+38q^3+30q^4+24q^5,\qquad
 H_c(u)=72+132u+288u^2+576u^3+2cP(u)+c^2u^5,
\]
\[
 D_{b,c}(u)=H_c(u)+bq^6-R(q),\qquad q=(1-u)^{-1}.
\]
**Endpoint theorem.** With \(a=1/(A+1)\), for every real \(x=e^t, t\ge A+1\),
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right)
 \ge 1-a D_{b,c}(a).
\]
The constant is optimal for these closed constraints if \(L(A)\ge0\). For strict constraints on F the conclusion is strict.

Indeed put \(u=1/t\), so \(uq=1/(t-1)\). Nonnegativity allows squaring the upper estimate. Thus
\[
 Y_f(x)=u^{-4}(qF(t-1)-F(t)^2)
 \ge u^{-4}(qL(t-1)-U(t)^2)=1-uD_{b,c}(u).
\]
To check the identity, \(U(t)^2\) has terms through degree four
\(1+2u+5u^2+16u^3+64u^4\) plus \(u^5H_c(u)\).
The corresponding expansion for \(qP(uq)\) has 65 instead of 64 and remainder \(u^5R(q)\), by repeatedly using \(q^i=1+u(q+\cdots+q^i)\).
Now \(bq^6-R(q)=(b-206)q^6+\sum_{i=1}^5 [q^i]R\cdot q^i(q^{6-i}-1)\)
(where the bracket denotes a coefficient). All summands are nonnegative and nondecreasing as u increases from zero to a. So is H, proving the assertion. Taking F equal to U except for \(F(A)=L(A)\) on this half-line realizes equality; extend f arbitrarily nonnegatively elsewhere.

**Prime perturbations.** Use as given the unconditional input
\[
 P(1/t)-166/t^5 < t e^{-t}\pi(e^t)<P(1/t)+406/t^5\qquad(t\ge3400)
\]
(the assigned bracket from Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3), by integration by parts). No further prime estimate is needed. An absolute perturbation at most \(B x/(\log x)^6\) gives strict constraints with \(b=166+B,c=406+B\). At \(A=3400\), substitution gives the following rational checks:
\[
\begin{array}{c|c}
 B&D_{b,c}(1/3401)\\\hline
550 &(2495,2496)\\
624 &(2717,2719)\\
625 &(2720.8,2722)
\end{array}
\]
For example these comparisons can be made by multiplying by \(5\cdot3401^5\cdot3400^6\) with \(q=3401/3400\).
Hence at budget 550 we have **\(Y_f>905/3401>0.266\)**, and even budget 624 gives more than 1/5, including the left endpoint. Smaller budgets are covered by inclusion. The unique critical budget for 1/5 in the closed envelope model is between 624 and 625: D increases strictly and continuously with B there and beyond, and L at 3400 is positive there. This need not be the true threshold for perturbations of the actual prime function.

**Consecutive differences.** Under the closed constraints of the endpoint theorem suppose additionally \(L(s)\ge 3/4\) and \((1+1/s)^5\le3/2\) for \(s\ge A\). For fixed \(s\ge A\) and integer \(n\ge1\), the minimum of
\(\sum_{j=1}^n Y_f(e^{s+j})\)
is attained by taking L at s and U at all the following nodes. Indeed the initial value enters linearly with positive coefficient and the final value only through a negative square. For an interior log-node r the terms involving its value z are
\[
 -r^4 z^2+(r+1)^5 z/r .
\]
These are nonincreasing for \(z\ge 3/4\) by the hypotheses. All choices are feasible simultaneously.

At budget 550 the additional hypotheses follow immediately from \(716/3400^5<1/4\) and \((3401/3400)^5<3/2\). At the minimizing configuration the first term exceeds 0.266 by the closed bound. Each later term equals
\(1-u(H_{956}(u)-956q^6-R(q))\)
by the same identity with b replaced by −956. Since \(H_{956}(1/3401)<1985\) by substitution and \(R(q)\ge206\), each such term exceeds \(1-823/3401>0.758\). Thus the mean for every admissible perturbation exceeds \(0.758-0.492/n\), without any continuity requirement.
