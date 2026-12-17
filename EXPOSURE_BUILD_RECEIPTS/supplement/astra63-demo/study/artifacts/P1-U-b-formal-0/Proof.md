# Stability of the strong Ramanujan difference

Put \(t=\log x,\ u=1/t,\ B(u)=1+u+2u^2+6u^3+24u^4,\ S(x)=xuB(u)\).
Use the granted unconditional input
\[
 S(x)-166xu^6<\pi(x)<S(x)+406xu^6\qquad(t\ge3400)
\]
for the count of primes up to and including real \(x\).

**Endpoint principle.** Let \(T>1,\ a\ge87,\ b\ge0,\ a+2b\ge134\).
Suppose \(f\ge0\) and
\(S(x)-axu^6\le f(x)\le S(x)+bxu^6\) whenever \(t\ge T-1\).
Then throughout \(t\ge T\),
\[
 Y_f(x):=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right)
 \ge F_{a,b}(1/T),
\quad
 F_{a,b}(u)=u^{-4}\left[
 \frac{B(v)-av^5}{1-u}-(B(u)+bu^5)^2\right],\quad v=\frac{u}{1-u}.
\]
The bound is strict for strict brackets. It is optimal for the closed brackets
if \(B(1/(T-1))\ge a/(T-1)^5\).

Indeed the low value at \(x/e\) and high value at \(x\) give \(Y_f\ge F_{a,b}(u)\) by substitution, since \(1/\log(x/e)=v\) and squaring preserves order here.
For \(0<u<1\), the coefficient of \(u^n\) in \(B(v)/(1-u)\) is
\(c_n=\sum_{k=0}^4 k!\binom nk\), by the geometric series and its derivatives (zero if \(k>n\) for the binomial). For \(n=0,\ldots,6\) these are
\(1,2,5,16,65,206,517\);
the coefficients of \(B^2\) are
\(1,2,5,16,64,72,132,288,576\).
The shifted loss has coefficients \(a\binom n5\).
For \(n\ge6\),
\[
 c_n/\binom n5\le517/6<87
\]
since each ratio of binomials in the sum decreases (successive multiplier \((n-4)/(n+1-k)\)).
Thus \(F\) has constant term 1, linear term \((134-a-2b)u\), and strictly negative coefficients thereafter; the extra square terms being subtracted have nonnegative coefficients. Absolute convergence gives strict decrease, proving the bound. To attain it take \(S\) on the controlled range except for the indicated extremes at \(e^{T-1},e^T\), and zero elsewhere. Interpolating toward \(S\) also proves sharpness as an infimum for open brackets when \(b>0\).

**Application.** For any constant budget \(R\ge0\), if
\(|f(x)-\pi(x)|\le R xu^6\) for \(t\ge3400\), take
\(a=166+R, b=406+R, T=3401\) by addition. In particular
\[
 R=550\quad\Longrightarrow\quad Y_f(x)>0.2661823>1/5
 \qquad(x\ge e^{3401}).
\]
Here are exact arithmetic checks. In the displayed order
\[
\begin{array}{c|rrrrr}
 R&550&624&625&851&852\\
 \lfloor 10^7 F_{a,b}(1/T)\rfloor&2661823&2008562&1999734&4638&-4190
\end{array}
\]
obtained by integer division of
\(10^7[T^{11}(P(T-1)-a)-(T-1)^6(P(T)+b)^2]\)
by \(T^6(T-1)^6\), where
\(P(s)=s^5+s^4+2s^3+6s^2+24s\).
Thus 624 still works for the target; 851 still guarantees positivity.
The endpoint formula is continuous and strictly decreasing in \(R\), so the two crossings lie respectively in \((624,625)\) and \((851,852)\).
These thresholds are for the bracket information alone, not claimed necessary for the actual primes: near both crossings the extremal values are positive and can be approached by choosing a surrogate for \(\pi\) near the corresponding open edges and perturbing outward by the budget.

**A critical growing budget for the actual primes.**
Allow \(R(t)=\max(0,\rho t+d)\) in the same hypothesis with \(\rho>0\) and real \(d\).
A uniform positive constant on some tail exists exactly when \(\rho<1/3\).
At equality even though no such constant exists, all admissible functions have positive difference on a common tail exactly for \(d\le35/9\).

To see this, use the unconditional estimate of Fiori, Kadiri and Swidinsky,
*Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (1), (3) (Corollary 22), for real \(x\ge2\).
We need only \(\pi(x)-\int_2^x ds/\log s=O(x\sqrt t\,e^{-0.84\sqrt t})=O(xu^8)\), since exponentials dominate powers. Consequently
\[
 \pi(x)/(xu)=B(u)+120u^5+720u^6+O(u^7).
\]
Indeed differentiating \(x\sum_{j=0}^6 j!u^{j+1}\) gives \(u-7!u^8\), and the integral of \((\log s)^{-8}\) is \(O(xu^8)\) by splitting at \(\sqrt x\).

The pointwise minimum for large \(t\) is again at the two opposite extremes, now relative to \(\pi\); they are positive by the expansion and feasible independently. Write \(L=120-d, H=120+d\).
In the formula for \(F\) replace the shifted numerator by
\(B(v)-\rho v^4+Lv^5+720v^6+O(v^7)\), and the expression being squared by
\(B(u)+\rho u^4+Hu^5+720u^6+O(u^7)\).
At degree six before division, the shifted corrections contribute
\(-15\rho+6L+720\) (binomial coefficients at 4,5,6), and the square corrections contribute \(4\rho+2H+1440\). Thus the minimum is
\[
 1-3\rho+(134-7\rho+L-2H)u+
 (385-19\rho+6L-2H-720)u^2+O(u^3).
\]
At \(\rho=1/3\) the linear coefficient is \(35/3-3d\); when it vanishes the quadratic coefficient is \(145-19/3-8(35/9)>0\).
These signs and limits prove the assertions. Even a single function can realize the minima along an unbounded sequence: use sufficiently large even integer logs for the high values and the preceding odd logs for the low ones, leaving \(\pi\) unchanged elsewhere.
