# A two-point stability law for the Ramanujan difference

The only number-theoretic input is the granted unconditional bracket: writing
\[
 P_a(s)=1/s+1/s^2+2/s^3+6/s^4+24/s^5+a/s^6,
\]
we have \(P_{112}(s)<\pi(e^s)/e^s<P_{129}(s)\) for every real \(s\ge4096\).
This is used as supplied (attributed to Fiori, Kadiri and Swidinsky,
*Sharper bounds for the error term in the prime number theorem*,
arXiv:2206.12557v2, (3), with integration by parts); no appeal to RH is needed.

### Transfer theorem

Put \(g(s)=e^{-s}f(e^s)\), and write
\[
 Y_f(e^t)=\frac{t^6}{e^{2t}}\left(\frac{e e^t}{t} f(e^{t-1})-f(e^t)^2\right)
 =t^5g(t-1)-t^6g(t)^2.
\]
For \(t>1\), set \(w=1/(t-1), z=1/t\), and define
\[
\begin{aligned}
 D_t(c,b)={}&cw(1+w)^5-206w-311w^2-272w^3-126w^4-24w^5\\
 &+(2b+72)z+(2b+132)z^2+(4b+288)z^3\\
 &+(12b+576)z^4+48bz^5+b^2z^6.
\end{aligned}
\]
If \(g(t-1)\ge P_{-c}(t-1)\) and \(0\le g(t)\le P_b(t)\), then
\[
 Y_f(e^t)\ge 1-D_t(c,b).
\]
Indeed substitute the two bounds; the resulting expression equals the right side.
To see the cancellation, the two terms before subtraction have common part
\(t^4+2t^3+5t^2+16t\); the square term continues with 64 and the positive-power
z terms displayed in D. The shifted term continues with 65 and the negative
of the w portion of D, by expanding
\((1+w)^5(w^{-4}+w^{-3}+2w^{-2}+6w^{-1}+24-cw)\)
using \(t=1+w^{-1}\). Reversing both comparisons (keeping both square bases
nonnegative) gives the reverse conclusion. Strict input comparisons give strict outputs.

For fixed \(c\ge206,b\ge0\), D decreases with t: the w coefficients are
\(c-206,5c-311,10c-272,10c-126,5c-24,c\), all nonnegative, and the z
coefficients are positive. Thus for \(t\ge T>1\) one may use the single
lower bound \(1-D_T(c,b)\). For a band
\(P_L(s)<g(s)<P_U(s)\) on \(s\ge T-1\), take
\(c=\max(206,-L), b=\max(0,U)\).
If \(-L\ge206,U\ge0\) and \(P_L(T-1)\ge0\), this bound is the exact infimum
for nonnegative functions subject only to that band (assuming it is feasible):
at the two distinct arguments take values arbitrarily close to the respective
extremes, keeping any feasible values elsewhere.

### Constant budgets and obstruction

For nonnegative f with
\(|f(e^s)-\pi(e^s)|\le B(s)e^s/s^6\) for \(s\ge4096\),
take \(c=B(t-1)-112,b=B(t)+129\) pointwise. For constant budget B and
\(t\ge4097\) the following rational tests give uniform guarantees:
\[
\begin{array}{c|c}
 B & 1-D_{4097}(B-112,B+129)\text{ lies in}\\\hline
950 & (.30103,.30104)\\
1087 & (.20065,.20066)\\
1088 & (.19991,.19992)\\
1360 & (.00061,.00063)\\
1361 & (-.00012,-.00010)
\end{array}
\]
These inequalities follow by substituting \(w=1/4096,z=1/4097\)
and clearing the denominator \(10^5(4096\cdot4097)^6\).
Thus in particular **the benchmark holds with 0.30103**, endpoint included.
The table gives sharp integer cutoffs for guarantees of 1/5 and positivity
using only the resulting band on g: feasibility at the displayed budgets
follows already from the bracket, and \(4096^5>B\) ensures lower-end positivity.

For actual primes, at any chosen t set f equal to π except for subtracting
the full allowance at \(e^{t-1}\) and adding it at \(e^t\), provided
\(B(t-1)\le(t-1)^5\), which ensures nonnegativity. The reverse comparison gives
\[
 Y_f(e^t)<1-D_t(B(t-1)-129,B(t)+112).
\]
For constant budgets this is exactly the lower formula with B decreased by 17.
Thus 1105 already fails for 1/5 and 1378 fails even for positivity at 4097,
and the same witnesses work for all larger budgets.

### A different scale: critical fifth-order errors

Let \(B(s)=\alpha s+\beta\ge0\) throughout the assigned range. Both comparison
expressions tend to \(1-3\alpha\), since \(cw\to\alpha,bz\to\alpha\)
and all other contributions apart from the constant and these linear terms vanish.
The obstruction is available for all sufficiently large t. Consequently the infimum
over admissible functions at each t tends to \(1-3\alpha\).
In particular a positive uniform margin on some tail is possible exactly for
\(\alpha<1/3\).

At the critical slope, **B(s)=s/3−6 still gives \(Y_f(e^t)>3/t\)
throughout \(t\ge4097\)**. Indeed here \(cw=1/3-118w\),
\(bz=1/3+123z=:r\). The w part of D is at most
\[
 1/3+ (5/3+26w/3-118-206)w < 1/3-322w
\]
by binomial expansion and \(w\le1/4096\). The z part is
\[
 2/3+z[318+2r+(132+4r)z+(288+12r)z^2+
 (576+48r)z^3+r^2z^3].
\]
The bracket is less than 319 by \(r<3/8,z<1/4096\).
Use \(w>z\) to conclude. Conversely for B(s)=s/3+13 the obstruction
has \(cw=1/3-116w,bz=1/3+125z\), so
\[
 t(D_t-1)\longrightarrow 5/3-116-206+250+72+2/3=7/3
\]
in that comparison, as \(tw\to1\). Thus even pointwise positivity can fail
arbitrarily far out. All these results are unconditional.
