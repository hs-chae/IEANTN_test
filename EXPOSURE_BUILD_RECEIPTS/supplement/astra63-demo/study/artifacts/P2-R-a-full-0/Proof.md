# Stability of the strong Ramanujan difference

The benchmark is unconditional. Put \(t=\log x\),
\(S(x)=x\sum_{j=0}^4 j!/t^{j+1}\), and
\[
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right).
\]
For nonnegative functions satisfying
\(|f(x)-\pi(x)|\le d x/t^6\) for every real \(t\ge4096\),
we obtain, for every real \(t\ge4097\),

* Unconditionally \(Y_f>0.30103\), and under RH \(Y_f>0.30728\) if \(d=950\);
* under RH the **largest integer** budget giving \(Y_f\ge1/5\) is 1096, and the largest giving a uniform strictly positive lower bound is 1369.

There is also a sharp transition for growing budgets, proved below.

## Transfer and endpoint test

For any \(A>0\), suppose on \(t\ge A\) that
\[
 S(x)+Lx/t^6\le f(x)\le S(x)+Ux/t^6,\qquad f(x)\ge0.
\]
In particular take \(L=a-d,U=b+d\) for a reference bracket with coefficients \(a,b\) and absolute error budget \(d\ge0\).
Define
\[
 P_c(z)=1+z+2z^2+6z^3+24z^4+cz^5,
 \quad v=1/(t-1),\quad w=1+v,
\]
\[
 Q_U=w^5 P_U(v/w)=1+6v+16v^2+28v^3+51v^4+(34+U)v^5,
 \qquad
 H_{L,U}(v)=\frac{w^{11}P_L(v)-Q_U^2}{v^4 w^6}.
\]
Then on \(t\ge A+1\), \(Y_f\ge H_{L,U}(v)\). Indeed
\(t f(x)/x\le P_U(v/w)\), while \(te f(x/e)/x\ge wP_L(v)\); square the first using nonnegativity, subtract and multiply by \(t^4\).
Strict brackets give strict comparison.

If \(L\le-700, U\ge0\) and \(0\le m\le1\), the single test
\[
 H_{L,U}(1/A)\ge m
\]
guarantees \(Y_f\ge m\) throughout. To see this, put
\(N=(w^{11}P_L-Q_U^2)/v^4\).
At \(L=U=0\) its coefficients in ascending order are
\[
 1,140,1070,3712,7606,11272,12308,9032,4313,1388,270,24,0.
\]
The correction is \(Lv w^{11}-2Uv Q_0-U^2v^6\). Hence all nonconstant coefficients of \(N-mw^6\) are negative, proving the test since \(0<v\le1/A\). In particular when the endpoint value lies in \([0,1]\) it is itself a uniform lower bound. This is exact for the closed bracket alone whenever \(P_L(1/A)\ge0\): take the upper function everywhere in range except the lower value at \(e^A\), extending by zero below range.

Already the supplied unconditional bracket \((112,129)\), \(A=4096\), gives
\(H_{-838,1079}(1/A)>0.30103\), proving the benchmark without any further prime estimate.

## Refinement for the sharp tests

On \(t\ge4096\) under RH, or unconditionally on \(t\ge6400\),
\[
 S(x)+120x/t^6+700x/t^7 <\pi(x)<
 S(x)+120x/t^6+740x/t^7. \tag{1}
\]
We use Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3), Corollary 22:
\[
 |\pi(x)-\mathrm{Li}(x)|\le9.2211 x\sqrt t\,e^{-0.8476\sqrt t}
 \quad(x\ge2),\qquad \mathrm{Li}(x)=\int_2^x\frac{dy}{\log y}.
\]
For \(t\ge6400\) this is less than \(10x/t^7\): \(s^{15}e^{-0.8476s}\) decreases for \(s\ge80\) by differentiation,
and \(80^{15}<29^{20}<e^{20\cdot3.39}\) (sum the exponential series through order ten).

For the RH version use Schoenfeld, *Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II* (1976), Corollary 1 (also quoted in Johnston, arXiv:2109.02249v2, (1.1)):
\[
 |\pi(x)-\mathrm{li}(x)|<\sqrt{x}\,t/(8\pi)\quad(x\ge2657).
\]
Here the principal-value logarithmic integral differs from \(\mathrm{Li}\) by less than 4 in absolute value: substitute \(u=\log y\) up to \(y=2\), bounding the integral on \((-\infty,-\log2)\) by \(1/(2\log2)\), and pairing the rest to integrate \((e^u-e^{-u})/u\le4\) on \((0,\log2)\). The substitution preserves the principal value since the cutoff widths have ratio tending to one. Thus the error relative to \(\mathrm{Li}\) is again below \(10x/t^7\) for \(t\ge4096\), since \(t^8 e^{-t/2}\) decreases there from less than one.

Put \(B_h=S+120x/t^6+h x/t^7\); its derivative is
\(1/t+(h(1-7/t)-720)/t^7\).
On \(t\ge2048\), the derivatives for \(h=720,724\) bracket \(1/t\) from below and above. At \(t=2048\) the absolute differences from \(\mathrm{Li}\) are below \(4e^{2048}\) by direct bounds on the terms and integrand. This additive allowance is below \(x/t^7\) for \(t\ge4096\) by monotonicity and \(4\cdot4096^7<e^{2048}\). Integrating proves (1).

The supplied bracket can also be recovered directly here. For \(s=\sqrt t\ge64\), \(9.2211s^{13}e^{-0.8476s}\) decreases and starts below 8, since
\[
 8\left(\sum_{k=0}^{10}\frac{3.39^k}{k!}\right)^{16}>9.2211\cdot2^{78}.
\]
So the unconditional error relative to \(\mathrm{Li}\) is below \(8x/t^6\); the derivative comparison just proved puts \(\mathrm{Li}\) between \(B_{719}\) and \(B_{725}\), giving 112 and 129.

In particular under RH we may take \(a=120,b=601/5\) since \(740/4096<1/5\). The table encloses \(H_{a-d,b+d}(1/4096)\) and \(H_{b-d,a+d}(1/4096)\), respectively, by listing their floors after multiplication by \(10^6\):
 
| d | lower comparison | reverse comparison |
|---:|---:|---:|
|950|307286|307433|
|1096|200309|200456|
|1097|199577|199723|
|1369|277|423|
|1370|-456|-309|

All endpoint arithmetic here and above can be done by integer division: for \(n=A\), put \(R_c(n)=n^5+n^4+2n^3+6n^2+24n+c\); evaluate
\[
 H_{L,U}(1/n)=(n+1)^5 R_L(n)/n^6-R_U(n+1)^2/(n+1)^6.
\]
The first column of comparisons gives the claimed guarantees by the test. For the reverse comparison take \(f=\pi\) except subtract the full allowed error at \(e^{4096}\) and add it at \(e^{4097}\). The result remains nonnegative since \(4096^5>1378\); the reverse bracket now gives a strict upper bound for this example at the endpoint. This proves both maximality claims by nesting of budgets. With just the granted bracket the same computations guarantee \(1/5\) through 1087 and uniform positivity through 1360, and rule these out at 1105 and 1378 respectively (the four corresponding floors are 200651, 619, 199919, and -114).

## Critical growing errors

Let \(A=4096\) under RH or \(6400\) unconditionally. Allow instead the budget \(d(t)=t/3+c\) for \(t\ge A\), with \(c\ge0\). At \(c=35/9\) and hence also below it, every admissible function satisfies
\[
 Y_f(x)>47/t^2\qquad(t\ge A+1).
\]
Above this intercept even eventual positivity fails in general.

Indeed put
\[
 p(z)=P_{120-c}(z)-z^4/3+700z^6,\qquad
 q(z)=P_{120+c}(z)+z^4/3+740z^6 .
\]
Using (1) at each argument, exactly the transfer calculation gives
\[
 Y_f(x)>\frac{D(v)}{v^4w^8},\qquad
 D=w^{13}p(v)-(w^6q(v/w))^2 .
\]
At the critical intercept the coefficients of \(D\) through degree five vanish, the sixth is \(428/9\), and degrees 7 through 19 are positive. For reproducibility, with \(p_i,q_i\) the ascending coefficients, compute
\(r_j=\sum_{i=0}^6 q_i {6-i\choose j-i}\) for \(0\le j\le6\) and zero otherwise, then
\[
 D_k=\sum_{i=0}^6 p_i {13\choose k-i}-\sum_{j=0}^6 r_j r_{k-j}
\]
(out-of-range binomials zero). Floors for degrees 7 through 19 are
6444, 54630, 217115, 517986, 773819, 629055, 1369442, 991183, 535633, 209570, 56133, 9216, 700.
The result follows since \(w^6\le(4097/4096)^6<428/(9\cdot47)\) and \(v/w=1/t\).

For sharpness take the same two-point perturbation at each pair with logarithms \(2n-1,2n\) for all sufficiently large integers \(n\), using each point's own budget. The pairs are disjoint and \(t^5>d(t)\) eventually, so this defines one admissible nonnegative function. At the upper points the reverse comparison swaps 700 and 740 in \(p,q\) to give an upper bound. In both polynomials \(D\) (original and swapped) the coefficients below degree five vanish for all \(c\), and degree five is \(35/3-3c\) by the same convolution. Thus \(tY_f\to35/3-3c\) along these points, proving failure above the threshold and excluding a uniform positive constant even at equality.
