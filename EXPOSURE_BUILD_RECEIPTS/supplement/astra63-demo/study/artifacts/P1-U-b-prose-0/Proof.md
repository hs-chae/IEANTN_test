# Stability under independent errors at two arguments

Write $t=\log x$, $H(t)=t^5+t^4+2t^3+6t^2+24t$,
$S(x)=xH(t)/t^6$. Use as given the unconditional input theorem
$$
 -166< t^6\pi(x)/x-H(t)<406\qquad(t\ge3400).
$$
This is the supplied bracket (attributed to integration by parts from
A. Fiori, H. Kadiri and J. Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3)); only the bracket itself is assumed.

**Endpoint test.** Take $A\ge3400$, $b\ge0$. Suppose $f\ge0$ and
$|f(x)-\pi(x)|\le b x/t^6$ whenever $t\ge A$. Define
$$
 E_b(a)=(a+1)^5\frac{H(a)-166-b}{a^6}
        -\frac{(H(a+1)+406+b)^2}{(a+1)^6}.
$$
For any $c\ge0$, the single test $E_b(A)\ge c$ implies, throughout $t\ge A+1$,
$$
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right)>c.
$$
In particular at $A=3400$ one can take $(b,c)$ equal to
$(550,266/1000)$, $(624,1/5)$ or $(851,4/10000)$.

Indeed put $a=t-1$, so $\log(x/e)=a\ge A$. Then
$t^6 f(x)/x$ is nonnegative and strictly below $H(t)+406+b$,
while $a^6 f(x/e)/(x/e)>H(a)-166-b$. Substitution gives
$Y_f(x)>E_b(a)$. For $w=1/a$ set
$$ Q_b(w)=\sum_{i=1}^{12}(p_i+b q_i)w^i+b^2 w^6, $$
where in increasing order the vectors are
$$
\begin{aligned}
p={}&(838,5628,18410,42520,84920,256828,67660,50467,26002,8860,1802,166),\\
q={}&(3,23,87,221,432,1342,462,330,165,55,11,1).
\end{aligned}
$$
Then $(1+w)^6 E_b(a)=1-Q_b(w)$. To verify, expand
$$
 (a+1)^{11}(H(a)-166-b)-a^6(H(a+1)+406+b)^2;
$$
the result is $a^{12}(1-Q_b(1/a))$.
The test says $Q_b(1/A)+c(1+1/A)^6\le1$, preserved on replacing $A$ by $a\ge A$ by coefficient positivity. This proves the claim including equality of the arguments with their cutoffs.
For arithmetic detail, at $A=3400$ the following are floors of $10^6 E_b(A)$, obtained by multiplying the last displayed polynomial by $10^6$ and dividing by $A^6(A+1)^6$:
$$
\begin{array}{c|rrrrr}
b&550&624&625&851&852\\\hline
\lfloor 10^6 E_b(A)\rfloor&266182&200856&199973&463&-419
\end{array}
$$

**Scope of sharpness.** For $0\le b\le H(A)-166$, $E_b(A)$ is the exact infimum at the endpoint if the reference function is allowed to be any nonnegative function satisfying just the given open bracket on $t\ge A$. Indeed at $e^A$ and $e^{A+1}$ take its normalized deviations from $H$ to be $-166+\epsilon$ and $406-\epsilon$ respectively, and add normalized errors $-b,+b$ to make $f$. Use $S$ for both functions elsewhere on the tail and zero below it. For small positive $\epsilon$ this is admissible and approaches the bound. Thus the neighboring failures in the table are limitations of bracket information, not counterexamples for $\pi$.

**Variable errors and the critical order.** For any bounded nonnegative function $k$ on $[3400,\infty)$, now impose $|f(x)-\pi(x)|\le k(t)x/t^5$ on that tail, still with $f\ge0$. Then
$$
 \min_f\liminf_{x\to\infty}Y_f(x)
 =1-\limsup_{t\to\infty}(k(t-1)+2k(t)).
$$
In particular for a constant budget at this order there is an eventual uniform strictly positive margin exactly when $k<1/3$.

To prove this, let $r(t)=t^6\pi(e^t)/e^t-H(t)$ and
$d(t)=t^5(f(e^t)-\pi(e^t))/e^t$. By the input $r$ is bounded, and $|d|\le k$. Exact substitution gives
$$
 Y_f(e^t)=Y_\pi(e^t)+(t/a)^5 d(a)
 -2\frac{H(t)+r(t)}{t^5}d(t)-\frac{d(t)^2}{t^4}.
$$
Here $Y_\pi=1+O(1/t)$: in $E_0(a)$ replace $-166,406$ by $r(a),r(t)$ respectively, changing it by $O(1/t)$ since $H(t)=O(t^5)$, and use the polynomial identity. Thus $Y_f=1+d(a)-2d(t)+O(1/t)$ uniformly for the prescribed envelope. This gives the lower bound. Choose $t_n$ tending to infinity with gaps greater than two along which the sum in the limsup tends to that limsup (successively approximate it within $1/n$ sufficiently far out). Set $d(t_n-1)=-k(t_n-1)$ and $d(t_n)=k(t_n)$, zero elsewhere, defining $f$ by these errors and using $\pi$ below the cutoff. Start sufficiently far out that $(H(t)+r(t))/t>\sup k$ at all selected points, ensuring nonnegativity. The pairs are disjoint and the expansion attains the claimed liminf.

**Finite cutoff at the larger order.** More generally allow
$(b+\alpha t)x/t^6$ for $t\ge A$ with $b,\alpha\ge0$. The same endpoint test works with
$$
 F(a)=E_{b+\alpha(a+1)}(a)+\alpha (a+1)^5/a^6
$$
in place of $E_b(a)$. Indeed this is the lower comparison after using $b+\alpha a$ at the smaller argument, $b+\alpha(a+1)$ at the larger one. With $w=1/a$ the extra loss
$(1+w)^6(E_b(a)-F(a))$ equals
$$
 \alpha(1+w)^{11}
 +2\alpha(1+w)w^5\big(H(1+1/w)+406+b\big)
 +\alpha^2(1+w)^2w^4.
$$
This too is a polynomial with nonnegative coefficients because $\deg H=5$, so adding it to $Q_b$ preserves the proof. For example $b=0,\alpha=1/4,A=3400$ gives
$\lfloor 10^6 F(A)\rfloor=1199$ by direct substitution: even the error $x/(4t^5)$ allows $Y_f>1/1000$ from the original endpoint onward.
