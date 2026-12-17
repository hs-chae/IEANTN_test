# Endpoint stability and a critical perturbation

Use natural logs. Write \(P_a(z)=1+z+2z^2+6z^3+24z^4+a z^5\),
so \(S(y)=yP_0(1/s)/s\) for \(s=\log y>0\).

**Transfer theorem.** Suppose that on \(s\ge A>0\) a reference function g satisfies
\[
 S(y)-L y/s^6 < g(y) < S(y)+U y/s^6.
\]
Let f be nonnegative there and
\(-B_- y/s^6\le f(y)-g(y)\le B_+ y/s^6\).
Put \(d=L+B_-,\ u=U+B_+\), and assume \(d\ge206, u\ge0\).
Define
\[
 D_d(v)=(d-206)v+(5d-311)v^2+(10d-272)v^3
 +(10d-126)v^4+(5d-24)v^5+d v^6,
\]
\[
 H_u(z)=(72+2u)z+(132+2u)z^2+(288+4u)z^3+
 (576+12u)z^4+48u z^5+u^2 z^6.
\]
For every \(t=\log x\ge A+1\), setting \(z=1/t,\ v=1/(t-1)\), one has
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right)
 >1-D_d(v)-H_u(z)\ge 1-D_d(1/A)-H_u(1/(A+1)).
\]

Indeed with \(F(y)=s f(y)/y\), the left side is
\(z^{-4}((1+v)F(x/e)-F(x)^2)\).
Both arguments qualify, so replace the first F by \(P_{-d}(v)\)
and the second by \(P_u(z)\) for a strict lower bound (nonnegativity permits squaring).
With \(C(z)=1+2z+5z^2+16z^3+64z^4\), multiplication gives
\[
 (1+v)P_{-d}(v)-C(z)=z^4(1-D_d(v)),\qquad
 P_u(z)^2-C(z)=z^4 H_u(z).
\]
For the first identity substitute \(z=v/(1+v)\) and clear \((1+v)^4\).
All coefficients of D and H are nonnegative, proving both claims. The algebraic identities themselves hold for arbitrary real d and u.

**Prime application.** Use the supplied unconditional bracket for \(g=\pi\),
\((A,L,U)=(3400,166,406)\), granted as a consequence of Fiori, Kadiri and Swidinsky,
*Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3).
For \(B_-=B_+=B\), let M be the last bound in the theorem. Here are strict rational enclosures:
 
 B | lower | upper
---:|---:|---:
550 | .26618 | .26619
624 | .20085 | .20086
625 | .19997 | .19998
851 | .00046 | .00047
852 | -.00042 | -.00041

For instance these comparisons can be checked entirely with integers: for either polynomial with coefficients \(a_i\) of powers 1 through 6, start at 0 and for i from 1 through 6 replace the accumulator by n times itself plus \(a_i\), with n respectively 3400 and 3401. Divide the final integers by the respective \(n^6\) and subtract both fractions from 1. Thus **\(Y_f>.26618\)** in the benchmark, including the endpoint, and even budget 624 gives more than 1/5.

These cutoffs are sharp for information consisting just of the bracket: for each listed B take g equal to S except at \(e^{3400}\) and \(e^{3401}\), approaching the lower and upper edges there respectively from within. Take f equal to g except for the full negative and positive errors respectively there. These values stay positive since \(1018<3400^5\). At the endpoint the normalized difference approaches M by the identities. Thus the largest integer budgets guaranteeing 1/5 and a uniform positive bound for this class are respectively 624 and 851 (classes are nested). This is not a claim of optimality for actual primes.

**Further consequence: eventual sharp boundary for primes.** Allow
\[
 |f(y)-\pi(y)|\le (bs+c)y/s^6
\]
for all sufficiently large s, where b and c are fixed and the budget is eventually nonnegative. Eventual strict positivity of \(Y_f\) for every such nonnegative f holds exactly when
\[
 b<1/3\quad\text{or}\quad b=1/3,\ c\le 35/9.
\]
Only in the first case is a positive constant margin guaranteed eventually.

To prove this use (3) of the same paper directly: for \(y\ge2\) the absolute error from \(\int_2^y dr/\log r\) is at most
\(9.2211 y\sqrt{s}\exp(-0.8476\sqrt{s})\), hence smaller in order than \(y/s^8\).
Consequently
\[
 s\pi(y)/y=P_0(1/s)+120/s^5+720/s^6+O(s^{-7}).
\]
Indeed differentiate \(y\sum_{j=0}^6 j!/s^{j+1}\) to get \(1/s-7!/s^8\);
the integrated remainder is \(O(y/s^8)\) by splitting at \(\sqrt y\), and the constant at 2 is absorbed.

For large t the least possible pairwise value uses the lower perturbed prime count at \(x/e\) and upper at x, both positive by the expansion. Its exact value W is \(1-D_d(v)-H_u(z)\) by defining d and u to give these normalized values exactly via \(P_{-d},P_u\). Thus
\[
 d=b/v+c-120-720v+O(v^2),\quad
 u=b/z+c+120+720z+O(z^2).
\]
Substitution gives
\[
 D_d=b+(c-326+5b)v+(5c-1631+10b)v^2+O(v^3),
\]
\[
 H_u=2b+(312+2c+2b)z+(1812+2c+4b)z^2+O(z^3).
\]
Since \(v=z+z^2+O(z^3)\),
\[
 W=1-3b+(14-3c-7b)z+(145-8c-19b)z^2+O(z^3).
\]
At the double cancellation \((b,c)=(1/3,35/9)\) the quadratic coefficient is \(968/9>0\).
This proves sufficiency and the constant margin when \(b<1/3\).
For necessity choose one function attaining W at every \(x=e^{3n}\) for sufficiently large integers n by using the indicated errors on those disjoint pairs and setting f equal to \(\pi\) elsewhere. It gives negative values eventually along this sequence in the excluded cases, and values tending to zero for \(b=1/3\). No part uses RH.
