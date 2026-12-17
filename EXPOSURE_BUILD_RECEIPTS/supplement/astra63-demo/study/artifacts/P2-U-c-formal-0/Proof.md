# Stability of the strong Ramanujan difference

Write \(t=\log x,\ r=t-1\), and put
\[
 H_u(t)=t^5+t^4+2t^3+6t^2+24t+u,\qquad
 Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right).
\]
Use the granted unconditional prime-counting bracket
\[
 xH_{112}(t)/t^6<\pi(x)<xH_{129}(t)/t^6\quad(t\ge4096),
\]
where \(\pi(x)\) counts primes at most \(x\). This is the supplied input
derived from A. Fiori, H. Kadiri and J. Swidinsky, *Sharper bounds for the
error term in the prime number theorem*, arXiv:2206.12557v2, (3);
no other prime estimates are needed.

**Transfer theorem.** Let \(T>1,\ L\ge206,\ U,c\ge0\). Suppose
\(f:(0,\infty)\to[0,\infty)\) satisfies
\[
 H_{-L}(t)-ct\le t^6 f(x)/x\le H_U(t)+ct
 \qquad(t\ge T-1).
\]
Then for every \(x\ge e^T\),
\[
 Y_f(x)\ge D(t)\ge D(T),\qquad
 D(t)=\frac{t^5(H_{-L}(r)-cr)}{r^6}
       -\frac{(H_U(t)+ct)^2}{t^6}.
\]
The first inequality is strict for strict envelopes. For the prime problem
with error at most \((B+ct)x/t^6\) on the granted range, \(B,c\ge0\),
take \(T\ge4097,\ L=\max(206,B-112),\ U=B+129\).

**Proof.** At \(x/e\) the logarithm is \(r\ge T-1>0\); insert the
lower bound there and square the upper bound at \(x\), valid by
nonnegativity. This gives the first inequality including its strict
version. To prove the second define
\[
\begin{aligned}
 P_L(z)&=(L-206)z+(5L-311)z^2+(10L-272)z^3\\
 &\quad +(10L-126)z^4+(5L-24)z^5+Lz^6,\\
 Q_U(z)&=(72+2U)z+(132+2U)z^2+(288+4U)z^3\\
 &\quad +(576+12U)z^4+48Uz^5+U^2z^6.
\end{aligned}
\]
For \(M=t^4+2t^3+5t^2+16t\), multiplication using \(t=r+1\)
gives \(t^5 H_{-L}(r)/r^6=M+65-P_L(1/r)\), and squaring gives
\(H_U(t)^2/t^6=M+64+Q_U(1/t)\). Thus
\[
 D(t)=1-P_L(1/r)-Q_U(1/t)
 -c\left[(1+1/r)^5+2H_U(t)/t^5\right]-c^2/t^4 .
\]
All subtracted terms are polynomials with nonnegative coefficients in
decreasing positive reciprocals, so \(D\) increases and tends to \(1-3c\).
The parameter choice follows by adding the error to the bracket. This
proves the theorem.

**Endpoint tests.** For \(T=4097,c=0\), the following are strict
rational enclosures for \(10^6D(T)\):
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
For example these integer comparisons are obtained by putting
\(a=4096,b=a+1\) and comparing the displayed integers times
\(a^6 b^6\) with \(10^6[b^{11}H_{112-B}(a)-a^6H_{129+B}(b)^2]\).
In particular **\(Y_f(x)>301034/10^6\)** for the requested budget,
and even 1087 suffices for \(1/5\).

For \(318\le B\le1361\) the endpoint bound with \(c=0,T=4097\)
is optimal given just the bracket, not necessarily for primes.
Indeed replace \(\pi\) by an arbitrary function strictly inside
the bracket, using the coefficient \(112+\epsilon\) at \(e^{4096}\),
\(129-\epsilon\) at \(e^{4097}\), and 120 elsewhere on the range,
where \(0<\epsilon<1\). Take the negative and positive extreme
errors respectively at those two points and zero elsewhere, extending
both functions by zero below the range. Nonnegativity follows from
\(4096^5>1361\). Letting \(\epsilon\downarrow0\) yields \(D(T)\)
in the limit. Thus 1088 cannot certify \(1/5\) from this information,
and 1361 cannot even certify positivity.

**Critical larger error scale.** For each fixed \(B,c\ge0\), the same
prime problem admits a uniform positive lower bound on some tail,
simultaneously for all admissible functions, **if and only if \(c<1/3\)**.
Indeed for \(c<1/3\) one can take
\[
 T=\max\left(4097,\frac{8194(1-3c-D(4097))}{1-3c}\right)
\]
and lower bound \((1-3c)/2\). Every nonconstant monomial of the loss
at \(T\) shrinks from 4097 by a factor at most \(4096/(T-1)\)
for powers of \(1/r\), but for \(1/t\) use instead \(4097/T\).
The latter ratio dominates both, giving the claim.

Conversely define \(f\) to equal \(\pi\) except at \(x_n=e^{2n}\)
and \(x_n/e\) for integers \(n\ge2049\). Add \(cx/t^5\) at the
former and subtract it at the latter, clipping at zero. This respects
the budget; eventually clipping is unnecessary since
\(H_{112}(t)>ct\) for large \(t\). At these pairs \(Y_f(x_n)\)
is exactly the expression for \(D(2n)\) with \(-L\) and \(U\)
replaced respectively by the true coefficients
\(s^6\pi(e^s)/e^s-H_0(s)\) at \(s=2n-1,2n\).
They stay in \((112,129)\), so the algebraic identity above (which
needs no sign hypotheses) still gives limit \(1-3c\). This rules
out any positive uniform margin at or beyond the critical value.
