# A stability envelope for the strong Ramanujan difference

Write t=log x, e=exp(1), and
$$R(s,a)=s^5+s^4+2s^3+6s^2+24s+a,\qquad P(x,a)=xR(t,a)/t^6.$$
Thus P(x,0) is the sum S in the question. Use the granted unconditional input
$$P(x,112)<\pi(x)<P(x,129)\quad(t\ge4096).$$
No RH is needed.

## Constant budgets

More generally suppose p lies strictly between P(x,L) and P(x,H) for
t at least A>0. Let f be nonnegative there and
$|f(x)-p(x)|\le Bx/t^6$ there, B nonnegative. Put d=L-B, a=H+B. Define
$$F(t;d,a)=t^5R(t-1,d)/(t-1)^6-R(t,a)^2/t^6.$$
For every t at least T with $T\ge A+1$,
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right)>F(t;d,a).$$
Indeed at x/e the log is t-1, so the lower bound for f there is P(x/e,d);
at x the upper bound is P(x,a), and squaring preserves the strict comparison.
Substitution gives the claim.

**Endpoint theorem.** If $d\le-206$ and $a\ge0$, the right side is at least
$F(T;d,a)$. In fact, direct polynomial multiplication gives
$$F(t;d,a)=1+\sum_{j=1}^6\left(\frac{U_j}{(t-1)^j}-\frac{V_j}{t^j}\right),$$
where
$$U=(206+d,311+5d,272+10d,126+10d,24+5d,d),$$
$$V=(72+2a,132+2a,288+4a,576+12a,48a,a^2).$$
These follow by expanding $((t-1)+1)^5 R(t-1,d)$ in t-1 and $R(t,a)^2$ in t; the polynomial parts after division differ by 1. The U entries are nonpositive and V entries nonnegative, proving monotonicity.

With T=4097, L=112, H=129 the theorem applies for B at least 318 (smaller budgets may be enlarged). Here are strict lower and upper limits for the endpoint expression, in units of $10^{-9}$:
    
    B        lower       upper
    950    301034597   301034598
    1087   200651947   200651948
    1088   199919227   199919228
    1360      619367      619368
    1361     -113353     -113352

For direct integer verification, multiply either column by $(4097\cdot4096)^6$ and compare with
$10^9(4097^{11}R(4096,112-B)-4096^6 R(4097,129+B)^2)$.
Thus 0.301 suffices in the benchmark, and even 1087 works for 1/5.

The endpoint is the exact infimum if only this bracket is imposed on a real reference p, for the displayed budgets. At the two arguments x/e and x with t=T take p arbitrarily near the lower and upper endpoints respectively from inside, and perturb by the full allowed amounts down and up respectively. Both resulting values are positive since $4096^5>1361$. Elsewhere on the ray take the midpoint with f=p; below it extend by zero. Continuity of the expression in the two values proves sharpness in this model, not necessarily for primes.

## A critical growing budget for the actual prime count

Allow instead $B(s)=cs+b$, c nonnegative and b real, with B eventually nonnegative. Impose the error condition with this budget for all sufficiently large log arguments s. Then **eventual strict positivity** holds for every such f exactly when
$$c<1/3\quad\text{or}\quad c=1/3,\ b\le35/9.$$
Only for c below 1/3 is a positive constant margin guaranteed eventually.

For this part use Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3), with Li integrated from 2:
$$|\pi(x)-\mathrm{Li}(x)|\le9.2211x\sqrt t\exp(-0.8476\sqrt t)\quad(x\ge2).$$
This is $O(x/t^8)$ by exponential domination. Integrating by parts seven times gives
$$\pi(x)=P(x,120+720/t+O(t^{-2})).$$
Indeed each integration of $1/\log^j u$ gives the boundary term $u/\log^j u$ and j times the integral with exponent j+1; fixed constants and the remaining integral with exponent 8 are $O(x/t^8)$ by splitting at $\sqrt x$.

Write $p_s=s^6\pi(e^s)e^{-s}-R(s,0)$. Fix any starting point for the error condition beyond which B is nonnegative. For t sufficiently large that both arguments are in this range and the opposed perturbations stay positive, the exact worst value is
$F(t;p_{t-1}-B(t-1),p_t+B(t))$, since both opposed perturbations are attainable and positive (the leading term in R dominates). To expand it, first freeze $p_s$ at 120. In the partial fractions use d=120-b and a=120+b; the new expression is the old one minus
$$c(t/(t-1))^5+2cR(t,a)/t^5+c^2/t^4.$$
Restoring $p_s$ adds $(720-1440)/t^2+O(t^{-3})$, by substitution in the linear and squared terms. Since $(t/(t-1))^5=1+5/t+15/t^2+O(t^{-3})$ and $R(t,a)/t^5=1+1/t+2/t^2+O(t^{-3})$, the worst value is
$$1-3c+\frac{14-3b-7c}{t}
+\frac{206+d+311+5d-132-2a-19c-720}{t^2}+O(t^{-3}).$$
At the double cancellation the second-order coefficient is $968/9>0$. The signs now give the assertions: to witness failures, or preclude a constant margin at criticality, realize the two opposed perturbations simultaneously at all pairs with t a sufficiently large even integer. The pairs are disjoint; set f equal to the prime count elsewhere.
