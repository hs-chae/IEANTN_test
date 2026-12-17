# Stability of the strong Ramanujan difference

Use natural logarithms. Write
\[
 P(z,b)=z^5+z^4+2z^3+6z^2+24z+b,\quad
 r_g(y)=(\log y)^6 g(y)/y-P(\log y,0).
\]
Our only prime input is the granted unconditional bracket
\(112<r_\pi(y)<129\) for \(y\ge e^{4096}\)
(given in the problem as a consequence of Fiori, Kadiri and Swidinsky,
*Sharper bounds for the error term in the prime number theorem*,
arXiv:2206.12557v2, (3)). We use the bracket directly.

## Two-point certificate

Let \(s=\log x-1>0,\ t=s+1\).
For \(f(x)\ge0,\ r_f(x/e)\ge L,\ r_f(x)\le U\),
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right)
 \ \ge\ H(s,L,U):=\frac{t^{11}P(s,L)-s^6P(t,U)^2}{s^6t^6}.
\]
Indeed substitution gives equality for the actual two residuals, and
\(P(t,U)\ge t^6 f(x)/x\ge0\). Strict lower input gives strict output.

**Constant envelopes.** For \(L\le-100,\ U\ge129,\ 0\le c\le1\),
if \(H(A,L,U)\ge c\) at any \(A>0\), then
\(H(s,L,U)\ge c\) throughout \(s\ge A\).
In fact let \(D=s^6t^6(H-c)\). Its coefficients in descending order,
starting in degree 12, are by expansion
\[
\begin{array}{l}
1-c,\quad 140+L-2U-6c,\quad 1070+11L-12U-15c,\\
3712+55L-32U-20c,\quad7606+165L-56U-15c,\\
11272+330L-102U-6c,\quad12308+462L-U^2-68U-c,\\
9032+462L,\quad4313+330L,\quad1388+165L,\\
270+55L,\quad24+11L,\quad L.
\end{array}
\]
All but the leading entry are negative, so \(D/s^{12}\) is increasing.

For a nonnegative function within \(B y/(\log y)^6\) of the prime count
on \(y\ge e^{4096}\), take \(L=112-B, U=129+B\); both bounds are
strict for \(x\ge e^{4097}\), including equality in the domain cutoff.
For \(A=4096\), the following are the floors of
\(10^8 H(A,112-B,129+B)\), computed directly by integer division of
\(10^8((A+1)^{11}P(A,112-B)-A^6P(A+1,129+B)^2)\)
by \((A(A+1))^6\):

| B | floor |
|---:|---:|
|950|30103459|
|1087|20065194|
|1088|19991922|
|1360|61936|
|1361|−11336|

Thus **\(Y_f>0.30103459\)** at budget 950. The target 1/5 holds
even at 1087; a uniform positive bound still holds at 1360.
Smaller budgets inherit each guarantee.

For the bracket alone the first failing rows for 1/5 and positivity
(1088 and 1361 respectively) really can fail: in place of the prime
count use a centre with residual arbitrarily close to 112 at
\(e^A\), to 129 at \(e^{A+1}\), and 120 elsewhere above the cutoff.
Subtract the full allowance at the first point, add it at the second,
and leave the centre unchanged elsewhere (take both functions zero below
the cutoff). These values are nonnegative since \(P(A,112-B)>0\);
continuity of the polynomial in the two residuals gives failure.
Even for the actual prime count failure is certain **for some admissible
function** at budgets 1105 and 1378 respectively: make the same two
perturbations of the prime count with budget \(B+17\) for each failing
row \(B\). The earlier residual is then below \(112-B\), the later
above \(129+B\), so the table value before flooring is an upper
bound after rescaling back. Nonnegativity follows as before from
\(P(A,112-B-17)>0\).

## Growing errors and an optimal slope

Let \(0\le a\le1/3\). If
\[
 117-a\log y\le r_f(y)\le124+a\log y
\]
on \(y\ge e^A, A>0\), and \(f\ge0\), then on \(x\ge e^{A+1}\)
we have **\(Y_f>1-3a\)**.
Indeed take \(L=117-as, U=124+at, c=1-3a\).
Now \(9D\) is concave in \(a\) (quadratic coefficient
\(-9s^6t^2\)). At 0 and 1/3 respectively its coefficients in descending
order from degree 11 are
\[
\begin{array}{rrrrrr}
27&7686&55431&179568&335052&382977\\
567774&386307&186237&60345&11799&1053
\end{array}
\]
and
\[
\begin{array}{rrrrrr}
6&7524&54852&178238&332464&380651\\
566784&385812&186072&60312&11796&1053.
\end{array}
\]
These follow by substitution in the preceding expansion. Thus both
endpoint polynomials are positive, proving the claim.

In particular on any tail with \(A\ge4096, aA\ge5\) one may allow
\[
 |f(y)-\pi(y)|\le(a\log y-5)y/(\log y)^6.
\]
This gives the target with \(a=4/15\), or for constant budget
\(0\le B\le A/3-5\) the bound \(1-3(B+5)/A\).
The slope tradeoff is sharp for the actual primes: for any fixed
\(a>0\) and any fixed intercept \(b\), at arbitrarily large pairs
\(s=2n, t=2n+1\) (positive integers \(n\)) subtract and add the full
budgets \(a\log y+b\) in residual units at \(e^s,e^t\), respectively,
leaving the prime count unchanged elsewhere. Start sufficiently far out
that the budgets are positive and the lower values nonnegative
(the leading polynomial term is degree five). This is admissible
on any assigned tail where the budget is nonnegative. Along these pairs
the actual residuals are \(-as+O(1),at+O(1)\) by the granted bracket.
In the expansion with \(c=0\) the first two entries therefore contribute
\((1-3a)s^{12}+O(s^{11})\) to the numerator and all others together
are \(O(s^{11})\). Hence \(Y_f\to1-3a\).
No larger uniform lower bound is possible; in particular no change
of fixed intercept can rescue the target for slope above 4/15.
