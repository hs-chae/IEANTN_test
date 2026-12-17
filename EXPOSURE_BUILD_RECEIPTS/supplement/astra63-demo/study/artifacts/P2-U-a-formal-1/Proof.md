# A two-scale stability bound for Ramanujan's difference

Write \(t=\log x\), \(S(x)=x\sum_{j=0}^4 j!/t^{j+1}\), and
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t} f(x/e)-f(x)^2\right).
\]
The only number-theoretic input is the supplied unconditional theorem: for
every real \(x\ge e^{4096}\),
\[
 112 < (\pi(x)-S(x))t^6/x <129 .
\]
We take this bracket as given, including its endpoint. No separate
estimate for primes is invoked.

**Transfer theorem.** Let \(A\ge4096\), \(B\ge0\), \(0\le c\le1\).
Let \(g\) satisfy the displayed bracket in place of \(\pi\) for
\(x\ge e^A\). Suppose \(f\ge0\) and on that same ray
\[
 |f(x)-g(x)|\le x(B+ct)/t^6 .
\]
Set \(a=112-B,\ b=129+B,\ L=24-c,\ U=24+c\).
For \(s>1\) put \(z=1/(s-1),\ u=1/s\), and define
\[
 P_{v,w}(r)=1+r+2r^2+6r^3+vr^4+wr^5,\qquad
 R(B,c;s)=s^4\left[(1+z)P_{L,a}(z)-P_{U,b}(u)^2\right].
\]
Then for every real \(x\ge e^{A+1}\),
\[
 Y_f(x)>R(B,c;t)\ge R(B,c;A+1).
\]
In particular the explicit last expression can be compared with any
desired margin. It is the best uniform lower bound based solely on these
hypotheses if \(P_{L,a}(1/A)\ge0\).

**Proof.** Both arguments are covered since \(\log(x/e)=t-1\ge A\).
Taking \(s=t\), the bracket and error give
\[
 f(x/e)>(x/e)zP_{L,a}(z),\qquad
 0\le f(x)<xuP_{U,b}(u).
\]
Squaring only the latter and substituting proves the first strict
inequality, even if the shifted lower estimate is negative.

For the second inequality the useful cancellation is in *two* inverse
variables. Exactly,
\[
 R=1-3c+\sum_{i=1}^6 d_i z^i-\sum_{i=1}^6 h_i u^i,
\]
where, in ascending order,
\[
\begin{aligned}
 d={}&(206+a-5c,311+5a-10c,272+10a-10c,\\
 &\qquad 126+10a-5c,24+5a-c,a),\\
 h={}&(24+2U+2b,36+4U+2b,12U+4b,U^2+12b,2Ub,b^2).
\end{aligned}
\]
Indeed the shifted expression is \((1+z)^5P_{L,a}(z)/z^4\).
The square term through its constant in descending powers of \(s\) is
\(s^4+2s^3+5s^2+16s+16+2U\). On substituting \(s=1+1/z\),
its negative powers of \(z\) have coefficients \(1,6,17,36\)
starting at degree \(-4\), identical to the shifted ones; the constants
are \(88+2c\) for the square and \(89-c\) for the shift. Multiplication
gives the listed remaining coefficients.

Regard the expression as a function of \(z\), so \(u=z/(1+z)\).
We have \(h_i\ge0,\ h_1\ge330,\ d_1\le318,\ d_i\le1400\)
for \(2\le i\le6\). For \(0<z\le1/4096\) the derivative is at most
\[
 318+1400(2+3+4+5+6)/4096-330(4096/4097)^2<0 .
\]
Thus \(R\) increases with \(s\). For sharpness put \(X=e^{A+1}\).
Choose the residual \((g-S)t^6/x\) to be \(112+\epsilon\) at \(X/e\),
\(129-\epsilon\) at \(X\), and 120 elsewhere on the ray,
with \(0<\epsilon<1\). Take \(f=g\) there except for subtracting
the full error at \(X/e\) and adding it at \(X\); extend both by zero below.
The stated polynomial condition ensures nonnegativity. As
\(\epsilon\downarrow0\), \(Y_f(X)\to R(B,c;A+1)\), as claimed.
This sharpness statement does not assert extremality for primes.

**Numerical test and failure bounds.** At \(A=4096,\ c=0\) the table
gives \(\lfloor10^6 R(B,0;4097)\rfloor\):
\[
\begin{array}{c|rrrrr}
 B&950&1087&1088&1360&1361\\\hline
 &301034&200651&199919&619&-114
\end{array}
\]
For an integer check, set \(m=4096,n=4097\) and
\(H(q,w)=q^5+q^4+2q^3+6q^2+24q+w\).
Each entry is the floor of
\[
 \frac{10^6(n^{11}H(m,112-B)-m^6H(n,129+B)^2)}{m^6 n^6}.
\]
Consequently for \(g=\pi\) the requested bound holds even with
**0.301** in place of 1/5, and 1/5 holds up to budget 1087 by inclusion.
Strict positivity with uniform margin holds through 1360. The polynomial
condition for bracket-only sharpness holds throughout the table since
\(1-1361/4096^5>0\).

For actual primes take \(X=e^{4097}\), set \(f=\pi\) except at
\(X/e,X\), subtracting and adding the full errors respectively with
budget \(B+17\). For the tabulated \(B\) the shifted value is positive
by the bracket and \(1-1378/4096^5>0\).
Using the *opposite* bracket endpoints gives
\(Y_f(X)<R(B,0;4097)\), since \(129-(B+17)=112-B\)
and \(112+(B+17)=129+B\). Thus 1/5 fails at 1105 and positivity
fails at 1378, hence also at larger respective budgets. The intervening
actual prime thresholds are not determined here.

**Critical scale.** For fixed \(B\ge0\) and \(0\le c\le1\) the infimum
of \(Y_f(x)\) over all admissible perturbations of primes on the original
ray and all \(x\ge e^{A+1}\) tends to \(1-3c\) as \(A\to\infty\).
Indeed the lower bound tends to this by the finite expansion. For
the reverse bound use the same two-point perturbation at \(e^A,e^{A+1}\)
with actual errors \(y(B+c\log y)/(\log y)^6\) at those points \(y\).
The subtracted value stays nonnegative for all sufficiently large
\(A\) since the lower normalized polynomial tends to 1. The opposite
endpoints give the upper estimate \(R(B-17,c;A+1)\), using the defining
formula even for negative first parameter; its limit is identical.
Hence for nonnegative \(c\) an eventual uniform positive margin exists
exactly when \(c<1/3\) (larger budgets include smaller ones).
In particular for error \(Kx/t^p\), fixed \(K>0\), the property holds
for \(p>5\), fails for \(p<5\), and holds for \(p=5\) exactly if
\(K<1/3\). For \(p>5\) eventually \(Kt^{5-p}\le1/4\), so apply
the theorem on the later ray; for \(p<5\) eventually \(Kt^{5-p}\ge1\),
so the adverse two-point examples with \(c=1,B=0\) are allowed.
