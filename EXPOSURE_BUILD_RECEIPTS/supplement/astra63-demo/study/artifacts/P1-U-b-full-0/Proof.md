# Stability of the Ramanujan difference

Use the granted unconditional input: with
\(P(t,c)=1+1/t+2/t^2+6/t^3+24/t^4+c/t^5\),
\[
 P(t,-166)<t\pi(e^t)/e^t<P(t,406)\qquad(t\ge3400).
\]
This is the supplied integrated form of Fiori, Kadiri and Swidinsky,
*Sharper bounds for the error term in the prime number theorem*,
arXiv:2206.12557v2, (3) (that estimate holds from 2). We take the
displayed bracket itself as input.

**Endpoint rule.** Fix real \(T\ge3401\), \(r,s\ge0\). Suppose
\(-r\le (f(y)-\pi(y))(\log y)^6/y\le s\) for \(y\ge e^{T-1}\)
and \(f\ge0\). Put
\[
 F(t)=t^4\left(\frac{t}{t-1}P(t-1,-166-r)-P(t,406+s)^2\right).
\]
If \(F(T)\ge0\), then for every real \(x=e^t\ge e^T\),
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right)>F(T).
\]
Indeed with \(g(t)=tf(e^t)/e^t\), this expression is
\(t^4[(t/(t-1))g(t-1)-g(t)^2]\), strictly above \(F(t)\)
by the input and nonnegativity. To see that for any \(q\ge0\)
the test \(F(t)\ge q\) persists as t increases, set
\(w=1/(t-1), h=1+w\). Then \(U=h^5 P(t,406+s)=
1+6w+16w^2+28w^3+51w^4+(440+s)w^5\), and
\(L=P(t-1,-166-r)\). By multiplication,
\[
 w^4 h^6(q-F(t))=U^2+qw^4 h^6-h^{11}L
 =w^4(q-1+\sum_{i=1}^{12}c_i w^i).
\]
The coefficients in order are
\[
\begin{array}{l}
838+r+2s+6q,\quad5628+11r+12s+15q,\\
18410+55r+32s+20q,\quad42520+165r+56s+15q,\\
84920+330r+102s+6q,\quad256828+462r+880s+s^2+q,\\
67660+462r,\quad50467+330r,\quad26002+165r,\\
8860+55r,\quad1802+11r,\quad166+r .
\end{array}
\]
All are positive and w decreases. This proves persistence and hence the rule.
The endpoint bound cannot be increased using only these independent
pointwise brackets on a real-valued center in place of π: take the center
arbitrarily near its lower edge at \(e^{T-1}\) and upper edge at \(e^T\),
at the midpoint elsewhere in the bracket domain and zero below it, and take errors at the respective extremes,
zero elsewhere. The lower perturbed edge is positive there since
\(F(T)\ge0\) and the upper edge at \(e^T\) is positive.

**Tests.** At \(T=3401, r=s=550\) we have
\(0.26618238<F(T)<0.26618239\).
For symmetric budgets the endpoint test for \(q=1/5\)
passes at 624.96992 and fails at 624.96993; for \(q=0\)
it passes at 851.52545 and fails at 851.52546.
Each transition is unique by continuity and strict decrease in the budget.
These rational comparisons can be checked by substituting in
\(q-1+\sum c_i/3400^i\) (nonpositive means pass).
They are not asserted to locate the actual prime thresholds.

**An obstruction for actual primes.** For each pair
\((q,R)=(1/5,1010),(0,1237)\), some nonnegative function of
symmetric budget R gives \(Y_f(x)<q\) at one of
\(x=e^{3400+i},1\le i\le7\). This uses consistency across points,
rather than maximizing the prime bracket independently in every test.

Write \(t_i=3400+i\), and
\(t_i\pi(e^{t_i})/e^{t_i}=P(t_i,-166+d_i)\), so \(0<d_i<572\).
For each i from 1 to 7 test a separate function, equal to π except
for scaled errors \(-R,+R\) at the preceding and current points.
It is nonnegative since \(3400^5>166+R\).
With \(t=t_i, h=t/(t-1), B=P(t,R-166)>1\), set
\[
 M=t^5[hP(t-1,-166-R)-B^2]-tq .
\]
Then \(t(Y_f(e^t)-q)=M+h^6d_{i-1}-2Bd_i-d_i^2/t^5\).
If all tests were at least q, we would have
\(2d_i<M+h^6d_{i-1}\). Starting at \(D_0=572\)
take \(D_i=\lceil(M+h^6D_{i-1})/2\rceil\).
Direct rational substitution gives respectively
\[
 (281,136,64,28,10,2,-2),\qquad(281,135,63,27,10,2,-2).
\]
Induction gives \(d_i<D_i\), impossible at 7. Thus even without
knowing the prime errors more closely, there are finite upper limits
to the possible robustness.
