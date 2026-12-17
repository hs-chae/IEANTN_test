# Endpoint stability of the Ramanujan difference

Use natural logs. Put
\[
 B_c(r)=1+r+2r^2+6r^3+24r^4+c r^5,\qquad
 M_c(y)=y B_c(1/s)/s,\quad s=\log y>0 .
\]
The sole prime input is the granted unconditional bracket
\(M_{112}(y)<\pi(y)<M_{129}(y)\) for every real \(y\ge e^{4096}\)
(from Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term
in the prime number theorem*, arXiv:2206.12557v2, (3), by integration
by parts; the bracket itself is taken as given).

**Transfer theorem.** Let \(A>0,\ l\le-206,\ u\ge0\).
Suppose \(f\ge0\) satisfies
\(M_l(y)\le f(y)\le M_u(y)\) for all \(y\ge e^A\).
For \(t=\log x\ge A+1\), put \(r=1/t,\ z=1/(1-r)\).
Then
\[
 Y_f(x):=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right)
 \ge D(l,u;r)\ge D(l,u;1/(A+1)),
 \quad D(l,u;r)=\frac{z B_l(rz)-B_u(r)^2}{r^4}.
\]
The first inequality is strict if the lower comparison is strict at
\(x/e\). In particular, for a reference function between \(M_a,M_b\)
and downward and upward error allowances \(p,q\) in units of
\(y/s^6\), use \(l=a-p,\ u=b+q\) whenever these meet the sign conditions.

Indeed, \(x/e\ge e^A\), with log \(t-1\), whose reciprocal is \(rz\).
Substitute the lower estimate in the linear term and the upper one
in the square (using nonnegativity); cancellation gives the first bound.
For the second, the exact loss is
\[
 1-D=r\{T_u(r)+(-206-l)z^6+r P(z)\},
\]
where
\[
\begin{aligned}
 T_u(r)&=72+2u+(132+2u)r+(288+4u)r^2+
 (576+12u)r^3+48ur^4+u^2r^5,\\
 P(z)&=65z^2+114z^3+152z^4+182z^5+206z^6.
\end{aligned}
\]
To check, the square has coefficients \(1,2,5,16,64\) through
degree four and remainder \(r^5T_u\); the shifted expression
\(zB_l(rz)\) has corresponding terms \(1,2,5,16,65\)
and remainder
\(r^5(65z+49z^2+38z^3+30z^4+24z^5+l z^6)\)
by repeated use of \(z=1+rz\). Subtract using
\(z^6-z^i=r\sum_{j=i+1}^6 z^j\).
Thus the loss increases with \(r\in(0,1)\), since both variables
increase and all coefficients are nonnegative. This proves the theorem.
For closed comparisons the endpoint value is attained if
\(M_l(e^A)\ge0\): take \(M_u\) throughout the range except at
\(e^A\), where one takes \(M_l\), and zero below the range.

**Budgets and converse.** Put \(A=4096\) and define
\(H(d)=D(112-d,129+d;1/4097)\).
For the stated absolute error with 950 replaced by \(d\ge318\)
the uniform conclusion is \(Y_f>H(d)\). Here are exact checks:
the second row gives \(\lfloor10^7 H(d)\rfloor\).
\[
\begin{array}{c|rrrrr}
 d&950&1087&1088&1360&1361\\ \hline
 &3010345&2006519&1999192&6193&-1134
\end{array}
\]
For reproduction, with \(n=4097,m=n-1\) and
\(C_c(k)=k^5+k^4+2k^3+6k^2+24k+c\), divide
\(10^7(n^{11} C_{112-d}(m)-m^6 C_{129+d}(n)^2)\)
by \(m^6 n^6\), rounding down. Hence the benchmark gives
**more than 0.3010345**, the target holds even through 1087,
and a positive uniform margin holds through 1360 (smaller budgets
are included by nesting).

Conversely, for \(d=1105,1378\), take \(f=\pi\) except at
\(y=e^{4096}\) and \(x=ey\), subtracting the full error at
\(y\) and adding it at \(x\). This is admissible since
\(4096^5>1378\) ensures positivity at the subtraction.
The opposite sides of the prime bracket give
\[
 Y_f(x)<D(129-d,112+d;1/4097)=H(d-17).
\]
Thus the target fails from 1105 on, and even positivity fails
from 1378 on. The 17-unit gaps between sufficient and obstructing
curves reflect the bracket width, not an assertion of sharp thresholds
for the actual primes.
