# Stability of the strong Ramanujan difference

Write \(t=\log x\),
\(P(z,c)=z^5+z^4+2z^3+6z^2+24z+c\), and
\(S(x)=xP(t,0)/t^6\).
The only prime input is the **granted unconditional bracket**
\[
 112 < \frac{t^6}{x}(\pi(x)-S(x)) <129
 \qquad(t\ge4096).
\]
Its stated provenance is Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2,
(3), followed by integration by parts; we use the bracket itself as given,
not a separate deduction from (3). No RH is needed.

## An endpoint test

Let \(T\ge4097\), \(B\ge132\), \(s\ge0\), and \(m\ge0\).
For any nonnegative centre \(g\) satisfying the displayed bracket in
place of \(\pi\) on \(t\ge T-1\), consider nonnegative functions satisfying
\[
 |f(x)-g(x)|\le (B+s t)x/t^6\qquad(t\ge T-1).
\]
Define
\[
 H(t,a,b)=\frac{t^5P(t-1,a)}{(t-1)^6}-\frac{P(t,b)^2}{t^6},
 \qquad L(t)=H(t,112-B-s(t-1),129+B+s t).
\]
Then
\[
 L(T)\ge m\quad\Longrightarrow\quad
 Y_f(x):=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right)>m
 \quad(t\ge T).
\]
This test is necessary too if the guarantee is to hold for **all**
such centres. For the fixed centre \(\pi\), failure is certain if
\(L(T)\) evaluated with **B replaced by B minus 17** is at most \(m\)
(the formula for evaluation needs no restriction on that replacement).

Indeed, with \(v=t-1=\log(x/e)\), the bracket and allowance give
\[
 f(x/e)>(x/e)P(v,112-B-sv)/v^6,\qquad
 f(x)<xP(t,129+B+st)/t^6.
\] Nonnegativity
permits squaring the upper estimate. Thus \(Y_f(x)>L(t)\).

Put \(u=1/v\), \(p=B-132\), \(r=pu+s\), \(w=(p+s)u+s\). Define
\[
\begin{aligned}
 C(u)={}&402u+2282u^2+5740u^3+10310u^4+21950u^5+82801u^6\\
 &+208u^7+2287u^8+1912u^9+830u^{10}+196u^{11}+20u^{12},\\
 Q(u)={}&2+12u+32u^2+56u^3+102u^4+590u^5,\\
 R(u)={}&C(u)+r(1+u)^{11}+wQ(u)+w^2u^4+m(1+u)^6.
\end{aligned}
\]
Then
\[
 (1+u)^6(L(t)-m)=1-R(u).
\]
To verify, multiply \(H\) by \((1+u)^6\), obtaining
\((1+u)^{11}u^5P(v,a)-[u^5P(v+1,b)]^2\).
At \((a,b)=(-20,261)\) expansion gives \(1-C(u)\);
twice the expression inside the square brackets there is \(Q(u)\).
The changes in \(a,b\) are \(-r/u,w/u\), respectively, giving the identity.
All coefficients of \(R\) are nonnegative, hence its largest value
occurs at \(u=1/(T-1)\). This proves sufficiency.

For necessity take \(X=e^T\). At \(X/e\) and \(X\) choose the centre
coefficients (the middle quantity of the bracket) arbitrarily close
to 112 and 129 respectively, from inside. Subtract the full allowance
at the first point, clipping at zero, and add it at the second;
elsewhere take centre coefficient 120 in range and zero centre outside,
and set \(f=g\) off those two points. Without clipping the resulting
value tends to \(L(T)\), so if \(L(T)<m\) sufficiently close choices
give a value below \(m\); clipping, if needed, gives a strictly negative
value. With the actual centre \(\pi\), the same two perturbations
without clipping give a value strictly below
\(H(T,129-B-s(T-1),112+B+sT)\) by the reversed bracket estimates,
which proves the fixed-centre failure test, again allowing clipping.

## Numerical results

Take \(T=4097,s=0\). Here are rational enclosures for \(10^6 L(T)\);
each row gives strict lower and upper integers.
\[
\begin{array}{r|rr}
 B&\text{lower}&\text{upper}\\\hline
950&301034&301035\\
1087&200651&200652\\
1088&199919&199920\\
1360&619&620\\
1361&-114&-113
\end{array}
\]
For an integer-only verification, start with 1 and successively multiply
by \(z\) and add the next entry of \((1,2,6,24,c)\) to form \(P(z,c)\).
Compare
\[
10^6[4097^{11}P(4096,112-B)-4096^6P(4097,129+B)^2]
\]
with each tabulated integer times \((4096\cdot4097)^6\).

Thus **\(Y_f(x)>0.301034\)** throughout the requested closed range.
The largest integer constant budgets certified for \(1/5\) and for
strict positivity by the universal test are respectively 1087 and 1360,
both in fact giving a positive uniform margin above the target. For
the actual primes 1105 and 1378 respectively already fail, by the
17-unit shift. Smaller budgets inherit any guarantee by inclusion,
and larger ones inherit any counterexample.

## A sharp change of error scale

Allow even \(B x/t^6+s x/t^5\) with fixed \(B\ge0\). For the actual
primes the infimum of \(Y_f(e^t)\) over admissible functions tends to
\(1-3s\) as \(t\to\infty\). Indeed, the lower and reversed evaluations
above apply pointwise, with no clipping needed eventually since
\(P(t-1,112-B-s(t-1))\) has leading term \(t^5\). Both evaluations
tend to this same number by the polynomial identity at zero, valid
algebraically even for negative \(p\). Consequently for \(0\le s<1/3\)
every positive margin below \(1-3s\) holds on a common tail (one can
find a threshold by increasing integer \(T\) in the test with
\(B\) raised to at least 132). At and above \(1/3\) no positive uniform
margin holds on any tail; for \(s>1/3\) even negativity can be forced
at arbitrarily large points, simultaneously for one function by using
the two perturbations on disjoint pairs, for example at \(t=2n-1,2n\)
for all sufficiently large integers \(n\).
