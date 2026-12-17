# Exact endpoint losses and a critical error scale

Write \(t=\log x,\ q=t-1,\ u=1/t,\ v=1/q\), and set
\[
 P(z)=z^5+z^4+2z^3+6z^2+24z,\quad
 S(x)=xP(t)/t^6,\quad r_f(t)=t^6 f(e^t)/e^t-P(t).
\]
The arithmetic hypothesis used for the finite range is the supplied
unconditional theorem: for the count of primes up to and including the
argument, \(-166<r_\pi(t)<406\) for all real \(t\ge3400\).

### Endpoint theorem

Suppose \(T>1,\ b\le-206,\ a\ge0,\ c\ge0\). For any nonnegative function
on the positive reals satisfying
\[
 b-cs\le r_f(s)\le a+cs\qquad(s\ge T-1)
\]
one has, for every \(x\ge e^T\),
\[
 Y_f(x):=\frac{t^6}{x^2}\left(\frac{ex}{t} f(x/e)-f(x)^2\right)
 \ \ge H(t;b,c,a)\ge H(T;b,c,a),
\quad
 H(t;b,c,a)=\frac{t^5(P(q)+b-cq)}{q^6}
            -\frac{(P(t)+a+ct)^2}{t^6}.
\]
Only the lower hypothesis at \(q\) and the upper at \(t\) are needed.
If \(P(T-1)+b-c(T-1)\ge0\), the constant is optimal for these
closed envelopes: take the upper expression for \(f\) everywhere in
range except at \(e^{T-1}\), where we take the lower, and zero below
range. These two inputs are distinct.

Indeed direct substitution gives the first inequality by monotonicity
of squaring on nonnegative values. To check the second, define
\[
 D_b(v)=(206+b)v+(311+5b)v^2+(272+10b)v^3+
 (126+10b)v^4+(24+5b)v^5+bv^6,
\]
\[
 E_a(u)=(72+2a)u+(132+2a)u^2+(288+4a)u^3+
 (576+12a)u^4+48au^5+a^2u^6.
\]
The exact identity is
\[
 H=1+D_b(v)-E_a(u)-c(1+v)^5
 -2c(1+u+2u^2+6u^3+24u^4+au^5)-c^2u^4.
\]
For \(c=0\), multiplying \((q+1)^5(P(q)+b)/q^6\) gives
the negative powers \(D_b\) and polynomial part
\(t^4+2t^3+5t^2+16t+65\); the square divided by \(t^6\)
has the same polynomial part with 64 replacing 65 and tail \(E_a\).
Expanding in \(c\) gives the remaining terms. Thus every nonconstant
coefficient in \(u,v\) is nonpositive under the hypotheses, and both
variables decrease. This also avoids any truncation with a negative
multiplier.

### Applications and sharpness of the method

More generally if \(m\le r_g(s)\le M\) and
\(|f(y)-g(y)|\le(d+c\log y)y/\log^6 y\) throughout the range
(\(s=\log y\)), use \(b=m-d,\ a=M+d\) when admissible;
one may always decrease \(b\) or increase \(a\).
For the prime bracket take \(T=3401,\ c=0,\ d=550\), so \(b=-716,\ a=956\).
We get **\(Y_f>1/5\)**, including the endpoint.

For precision, here are floors of \(10^8 H(3401;-166-d,c,406+d)\):
\[
\begin{array}{r|r|r}
d&c&\text{floor}\\\hline
550&0&26618238\\
624&0&20085623\\
625&0&19997345\\
851&0&46386\\
852&0&-41892\\
40&1/5&11599115
\end{array}
\]
These are just integer divisions: for \(c=i/j\), divide
\[
10^8[jt^{11}(j(P(q)-166-d)-iq)-q^6(j(P(t)+406+d)+it)^2]
\quad\text{by}\quad j^2q^6t^6
\]
rounding down. In particular 624 works for the target and 851
for strict positivity with uniform margin. The next integers fail
respectively for the bracket information alone (not necessarily for
primes): take a surrogate count with residual just above \(-166\)
at 3400 and just below 406 elsewhere, and perturb down and up
respectively by the full budget in residual units. All values remain
positive in range and continuity in these two residuals preserves the
strict failures. The last row permits even a growing budget.

### Further consequence: exact eventual transition for primes

For fixed real \(d\) and \(c>0\) impose the same affine budget
relative to actual primes on a sufficiently large tail where it is
nonnegative. Then eventual strict positivity for every such nonnegative
\(f\) holds precisely for
\[
 c<1/3\quad\text{or}\quad c=1/3,\ d<35/9.
\]
Only the first alternative admits a uniform positive constant on a tail.

Indeed Fiori, Kadiri and Swidinsky, *Sharper bounds for the error
term in the prime number theorem*, arXiv:2206.12557v2, (1),(3), give
for \(x\ge2\)
\[
 |\pi(x)-\int_2^x dy/\log y|\le9.2211 x\sqrt t\, e^{-0.8476\sqrt t}.
\]
This is \(O(x/t^8)\) by exponential domination. Differentiating
\(x\sum_{j=0}^6 j!/t^{j+1}\) gives \(1/t-7!/t^8\), and
the integral of \(1/\log^8 y\) from 2 is \(O(x/t^8)\) by splitting at
\(\sqrt x\). Hence \(r_\pi(t)=120+720u+O(u^2)\).

The pointwise worst value for large \(t\) is exactly \(H\) with
\(b=r_\pi(q)-d,\ a=r_\pi(t)+d\), by taking opposite extremes,
both positive since \(P\) dominates. The identity (independent of sign
restrictions) with \(v=u+u^2+O(u^3)\) gives
\[
 1-3c+(14-3d-7c)u+(-575-8d-19c)u^2+O(u^3).
\]
Indeed \(D_b\) contributes \(326-d\) and
\(326-d+311+5(120-d)+720\) at the first two orders,
and \(E_a\) contributes \(312+2d\) and \(132+2(120+d)+1440\).
At double cancellation the quadratic coefficient is negative.
The signs prove the claims: the worst values can even be realized
simultaneously at all sufficiently large even integer \(t\), by taking
the upper extreme there and the lower at preceding odd integers,
using \(\pi\) elsewhere. No step uses RH.
