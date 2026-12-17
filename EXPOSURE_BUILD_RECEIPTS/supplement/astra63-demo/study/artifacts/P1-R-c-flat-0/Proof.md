# Stability of the strong Ramanujan inequality

Write \(t=\log x\), \(P_{a,h}(z)=1+z+2z^2+6z^3+(24+a)z^4+hz^5\),
\(S(x)=xP_{0,0}(1/t)/t\), and
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right).
\]
Use the granted unconditional input
\[
 S(x)-166x/t^6<\pi(x)<S(x)+406x/t^6\qquad(t\ge3400),
\]
where \(\pi\) counts primes up to and including its argument. Neither the bound below nor the further consequence needs RH.

## A single endpoint test

Let \(A\ge3400\), \(b,c\ge0\). Suppose \(f\ge0\) on the positive reals and
\[
 |f(x)-\pi(x)|\le (b+ct)x/t^6\qquad(t\ge A).
\]
Put \(L=P_{-c,-166-b}\), \(H=P_{c,406+b}\), and
\[
 F(u)=\frac{(1+u)^5 L(u)-(1+u)^4 H(u/(1+u))^2}{u^4}.
\]
For **any** \(r\ge0\), if \(F(1/A)\ge r\), then
\[
 Y_f(x)>r\qquad(x\ge e^{A+1}).
\]
In particular one can take \(r=F(1/A)\) whenever this is nonnegative.

Indeed \(xL(1/t)/t<f(x)<xH(1/t)/t\) for \(t\ge A\).
Take \(u=1/(t-1)\) for \(t\ge A+1\). Apply the lower estimate at \(x/e\)
and the upper at \(x\), squaring only the latter (both sides there are nonnegative). This gives
\(Y_f(x)>F(u)\) since \(tu=1+u\).
With \(d=1+u\), expand
\[
 N=d^6 F(u)=\frac{d^{11}L(u)-(d^5H(u/d))^2}{u^4}
 =1-3c-\sum_{i=1}^{12} q_i u^i .
\]
For checking, \(d^5H(u/d)=1+6u+16u^2+28u^3+(51+c)u^4+(440+b+c)u^5\).
The coefficients by multiplication in order are
\[
\begin{array}{r|l}
 i&q_i\\\hline
1&838+3b+25c\\
2&5628+23b+99c\\
3&18410+87b+253c\\
4&42520+221b+488c+c^2\\
5&84920+432b+1444c+2bc+2c^2\\
6&256828+1342b+1342c+(b+c)^2\\
7&67660+462b+330c\\
8&50467+330b+165c\\
9&26002+165b+55c\\
10&8860+55b+11c\\
11&1802+11b+c\\
12&166+b
\end{array}
\]
Thus \(N-rd^6\) is decreasing for positive \(u\), and is nonnegative at \(1/A\), proving the test.

At \(A=3400,c=0\), the following strict rational enclosures have unit \(10^{-6}\); each row gives \(m<10^6 F(1/A)<m+1\):
\[
\begin{array}{c|rrrrr}
b&550&624&625&851&852\\\hline
m&266182&200856&199973&463&-419
\end{array}
\]
To verify, compare \(10^6(A^{12}-\sum_i q_i A^{12-i})\)
with \(m A^6(A+1)^6\) and the same expression with \(m+1\).
Hence the requested bound holds even at budget 624, and budget 851 still gives a uniform positive margin.

These endpoint tests are sharp **for the bracket information** when \(L(1/A)>0\) (in particular in the table). Indeed replace the center \(\pi\) by any nonnegative real function strictly in the granted bracket on the given tail. At \(e^A\) and \(e^{A+1}\) it can approach the lower and upper edges respectively, independently, taking \(S\) elsewhere on the tail. Apply the full permitted negative and positive perturbations at those respective points and zero elsewhere. Nonnegativity holds, and the endpoint value approaches \(F(1/A)\). Since the test value decreases strictly with \(b\) by the coefficient table, the adjacent integers delimit the two respective thresholds in this model, not necessarily for actual primes.

## Further consequence: a critical expansion for actual primes

Suppose now the allowed error for all sufficiently large \(x\) is \(B(t)x/t^6\), with \(B\ge0\) eventually. For example, at
\[
 B(t)=t/3+35/9+968/(27t)+h/t^2+o(t^{-2})
\]
there is eventual strict positivity for every admissible function if \(h<8788/27\), but even infinitely many negative values are possible if \(h>8788/27\). The positive case here does not give a uniform positive constant on a tail.

Here is the general rule and proof. Use Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3): for \(x\ge2\),
\[
 |\pi(x)-\int_2^x dy/\log y|\le9.2211 x\sqrt{t}\exp(-0.8476\sqrt t).
\]
Consequently \(p(1/t)=t\pi(e^t)e^{-t}\) has asymptotic series \(\sum_{j\ge0} j! t^{-j}\) to every fixed order. Indeed integrating through term \(n\) by parts leaves a constant and \((n+1)!\int_2^x dy/(\log y)^{n+2}\), which is \(O(x/t^{n+2})\) by splitting at \(\sqrt x\); the exponential error beats every inverse power after normalization.

Write \(D(z)=z B(1/z)\), with expansion \(\sum_{j=0}^k a_j z^j+o(z^k)\) as \(z\downarrow0\). With \(u,d\) as before and \(v=u/d\), the exact pointwise minimum for large arguments is
\[
 M(u)=u^{-4}\{d^5[p(u)-u^4D(u)]-d^4[p(v)+v^4D(v)]^2\}.
\]
Indeed both normalized edges tend to 1, so the two opposite choices are attainable. The same choices are simultaneously possible along any sequence of sufficiently large log arguments spaced by at least 2, using the center elsewhere.

Define \(G(u)=u^{-4}(d^5p(u)-d^4p(v)^2)\). Negative powers cancel; its constant is 1 by the earlier computation (terms beyond degree four do not affect it). Then
\[
 M=G-d^5D(u)-2p(v)D(v)-v^4D(v)^2.
\]
At degree \(j\) the new coefficient \(a_j\) enters only as \(-3a_j\), since \(v=u+O(u^2)\). Recursively set the critical coefficient to one third the degree-\(j\) coefficient of this last expression with earlier critical values inserted and \(a_j=0\). This is finite arithmetic using \(p\) only through degree \(j+4\), justified by the asymptotic expansions above. For clarity, through degree three the coefficients of \(M\), each after imposing the preceding zeros, are
\[
 1-3a_0,\qquad 35/3-3a_1,\qquad 968/9-3a_2,\qquad 8788/9-3a_3.
\]
They follow by substitution of \(1+z+2z^2+6z^3+24z^4+120z^5+720z^6+5040z^7\) for \(p(z)\) and binomial expansion. At the first deviation, a smaller coefficient guarantees eventual positivity and a larger one allows negative values arbitrarily far out, by the sign of the leading term and simultaneous attainment. A positive constant margin on some tail is possible uniformly precisely when \(a_0<1/3\). If all specified terms are critical, the data alone do not decide eventual positivity: taking either side of the next critical coefficient gives both possibilities.
