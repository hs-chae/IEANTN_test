# Stability of the Ramanujan difference

Write \(t=\log x\), \(P(u)=1+u+2u^2+6u^3+24u^4\),
\(S(x)=xP(1/t)/t\), and \(E_j(x)=x/t^j\) for \(x>1\).
The only number-theoretic input is the stipulated unconditional bracket for the prime counting function:
\[
 S-166E_6<\pi<S+406E_6\qquad(t\ge3400).
\]
This is used as given, not inferred here from its stated provenance
(Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2, (3)). No RH is needed.

## Transfer theorem

Let \(A>0\) and suppose a nonnegative reference function \(g\) satisfies
\(S-aE_6\le g\le S+bE_6\) from \(t=A\) onwards.
Allow nonnegative real functions \(l,r\) on \([A,\infty)\)
as budgets in
\[
 -l(t)E_6(x)\le f(x)-g(x)\le r(t)E_6(x),\qquad f\ge0.
\]
Set
\[
 Q(u,B)=72+2B+(132+2B)u+(288+4B)u^2+
 (576+12B)u^3+48Bu^4+B^2u^5,
\]
\[
 L(z,D)=D-206+(6D-517)z+(15D-583)z^2+
 (20D-398)z^3+(15D-150)z^4+(6D-24)z^5+Dz^6 .
\]
For \(t\ge A+1\) put \(u=1/t,z=1/(t-1), D=a+l(t-1), B=b+r(t)\).
Then
\[
 Y_f(x):=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right)
 \ge 1-u\{Q(u,B)+L(z,D)\}.                         \tag{1}
\]
For **constant** budgets with \(D\ge206,B\ge0\), the right side at
\(t=A+1\) is a uniform lower bound. In particular with symmetric constant
budget \(h\) one can use \(D=\max(206,a+h), B=\max(0,b+h)\)
by weakening the envelopes.

Indeed \(\log(x/e)=t-1\ge A\). Normalize \(f(x)\) to \(tf(x)/x\)
and \(f(x/e)\) to \(tf(x/e)/(x/e)\); the former lies between zero and
\(P(u)+Bu^5\), and the latter is at least
\((1+z)(P(z)-Dz^5)\). The difference of the latter normalization and the square
of the former is \(u^4Y_f(x)\). To check (1), put
\(R=1+2u+5u^2+16u^3+65u^4\). Multiplication gives
\[
 (P(u)+Bu^5)^2=R-u^4+u^5Q(u,B),\quad
 (1+z)(P(z)-Dz^5)=R-u^5L(z,D)
\]
(the second follows by substituting \(u=z/(1+z)\) and multiplying by
\((1+z)^5\)). The uniform claim follows because every coefficient in the two
loss polynomials is nonnegative under the stated conditions, while both arguments
decrease. Strict reference brackets give strict (1) via the shifted term.

## Benchmark and sensitivity

Take \(g=\pi, a=166,b=406,A=3400\). Define the rational quadratic
\[
 C(h)=1-\frac{Q(1/3401,406+h)+L(1/3400,166+h)}{3401}.
\]
Thus for every \(h\ge40\), \(Y_f(x)>C(h)\) throughout \(x\ge e^{3401}\).
Here are exact comparison tests:
\[
\begin{array}{c|rrrrr}
 h&550&624&625&851&852\\\hline
 \lfloor10^6 C(h)\rfloor&266182&200856&199973&463&-419
\end{array}
\]
For a direct integer check with \(n=3401,m=n-1\), set
\(p(k)=k^5+k^4+2k^3+6k^2+24k\).
Divide
\(10^6[n^{11}(p(m)-166-h)-m^6(p(n)+406+h)^2]\)
by \(m^6 n^6\), rounding down, by the two identities above.

In particular **\(Y_f>0.266182>1/5\)** at budget 550.
The quadratic decreases strictly for \(h\ge40\) by its formula, so the
budget cutoffs for margins \(1/5\) and zero in this bound are respectively
in \((624,625)\) and \((851,852)\). Smaller budgets are covered by inclusion.

These cutoffs are optimal for the information consisting only of the two
pointwise brackets and nonnegativity. Indeed for \(40\le h\le852\)
take \(g=S\) on the specified range except for the lower and upper
reference endpoints at \(e^{3400},e^{3401}\), respectively, and take \(f=g\)
except for the full downward and upward perturbations respectively.
Extend by zero below the range. These values are nonnegative since
\(3400^5>166+852\), and (1) is equality at the test point.
For strict brackets move both reference endpoints in by \(\epsilon E_6\)
and let \(\epsilon\downarrow0\); continuity of the two-value expression
gives the same infimum. Larger budgets include these examples.
This is not a counterexample for the actual prime counting function.

## A critical error scale for the actual primes

Replace the error by \(cE_5\), \(c\ge0\). For every \(t\ge3401\) and
\(0\le c\le1\) one has
\[
 Y_f(x)>1-3c-863/t.
\]
Indeed use (1) with \(B=406+ct,D=166+c(t-1)\), both between zero
and \(2t\). Then \(Q-72-2B<5\): its five terms are bounded in sum by
\(4+140u+312u^2+676u^3\).
Also \(L-D+206\le D((1+z)^6-1)<14\),
since \(t((1+z)^6-1)=(1+z)(6+15z+20z^2+15z^3+6z^4+z^5)<7\)
at \(0<z\le1/3400\). Now \(72+2B+D-206\le844+3ct\),
as required. Thus for \(c<1/3\) one may take margin \((1-3c)/2\)
from \(t\ge\max(3401,1726/(1-3c))\).

In fact for every fixed \(c\ge0\) the least possible value at log argument
\(t\) tends to \(1-3c\). For large \(t\) the minimizing pair is
\(\pi(x/e)-cE_5(x/e),\pi(x)+cE_5(x)\), feasible by the lower bracket
and independence of the two points. Write
\(\pi(e^s)=S(e^s)+d(s)E_6(e^s)\) with \(|d(s)|\le406\).
The identities giving (1) now give equality with
\(D=c(t-1)-d(t-1),B=ct+d(t)\). Since \(uB,uD\to c\) and \(u,z\to0\),
\(uQ\to2c,\ uL\to c\) term by term. The minimizing choices can even be
realized by a single function along all sufficiently large even integer
\(t\), since the pairs are disjoint (use \(\pi\) elsewhere).
Hence at or above \(1/3\) no eventual uniform positive margin is possible.
