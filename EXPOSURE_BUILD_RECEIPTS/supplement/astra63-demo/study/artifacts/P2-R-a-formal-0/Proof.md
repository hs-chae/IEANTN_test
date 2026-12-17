# Endpoint stability for the strong Ramanujan difference

Write $t=\log x$, $z=1/t$, $v=1-z$, $P(z)=1+z+2z^2+6z^3+24z^4$,
$S(x)=xzP(z)$, and set
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right).$$

**Transfer theorem.** Let $A>0$, $Z=1/(A+1)$ and let a centre $g$ satisfy
$$a(z)\le C_g(x):=\frac{g(x)-S(x)}{xz^6}\le c(z)
\qquad(x\ge e^A).$$
Allow any nonnegative $f$ with $-D\le C_f-C_g\le B$ there, for
$D,B\ge0$. Suppose $a,c$ are polynomials with nonnegative coefficients.
Define
$$
 R(v)=65v^5+49v^4+38v^3+30v^2+24v,\quad
 H(z,h)=72+132z+288z^2+576z^3+2hP(z)+h^2 z^5,
$$
$$
 M(z;a,c,D,B)=1+\frac{z}{v^6}\left(R(v)+a(z/v)-D\right)-z H(z,c(z)+B).
$$
With $L(z)=a(z/(1-z))$, suppose
$$ D\ge206+L(Z)+ZL'(Z). $$
Then for every real $x\ge e^{A+1}$,
$$Y_f(x)\ge M(z;a,c,D,B)\ge M(Z;a,c,D,B).$$
Strict centre bounds give strictness in the first comparison.

Indeed $x/e\ge e^A$, with reciprocal logarithm $z/v$.
Writing $l=C_f(x/e), h=C_f(x)$ gives
$$Y_f(x)=z^{-4}\left(P(z/v)/v+l z^5/v^6-(P(z)+h z^5)^2\right).$$
One may decrease $l$ to $a(z/v)-D$ and increase $h$ to $c(z)+B$,
since $P(z)+h z^5=f(x)/(xz)\ge0$. The result is $M$, by
$$v^6(P(z/v)/v-P(z)^2)=v^6(z^4-z^5H(z,0))+z^5R(v),$$
verified by expanding with $v=1-z$.
Now $R(1)=206$, $R$ increases on $[0,1]$, and $L,L'$ are nondecreasing
on $[0,Z]$ (by the chain rule). Thus $z(R(v)+L(z)-D)$ starts at zero and has derivative at most
$206+L(Z)+ZL'(Z)-D\le0$. Multiplication by the positive increasing $v^{-6}$
preserves this decrease. The subtracted $zH$ is increasing, proving the theorem.

If $A^5\ge D$, this guarantee is exact for the class of all centres in
the closed bracket: use the lower centre at $e^A$, upper at $e^{A+1}$,
and take $C_f-C_g=-D,B$ respectively there, zero elsewhere.
Indeed $P(z)\ge1$ and $Dz^5\le1$ throughout the bracket domain.
Elsewhere the centre may follow the lower curve on that domain; set both
functions zero below it. For strict brackets having positive width everywhere,
approach these choices by interior values. Moreover for any *fixed* such
centre the same two perturbations give
$$Y_f(e^{A+1})\le M(Z;c,a,D,B)$$
by reversing the centre comparisons. These tests need no assumption about
the correlation of the two centre errors.

**Unconditional application.** Use the supplied prime-counting bracket
($g=\pi$, counting primes up to and including the argument, $A=4096$,
$a=112,c=129$, strict). This bracket is taken as a premise, not rederived.
For $D=B=b$, the derivative condition holds from $b=318$ on.
Here are rational comparisons (each by substitution at $z=1/4097$,
$v=4096/4097$ and clearing positive denominators):
$$
\begin{array}{c|c|c}
 b&M(Z;112,129,b,b)&M(Z;129,112,b,b)\\\hline
950 &>0.30103459 &<0.313491\\
1087 &>0.20065& \\
1088 &<0.2&\\
1360 &>0.00061&\\
1361 &<0&
\end{array}
$$
Thus the requested bound holds even at the endpoint and even with
budget 1087 for the target $1/5$ (smaller budgets by inclusion).
The two failures in the middle column concern what the bracket alone
implies, not necessarily what holds for primes.

**Resolving the actual prime budgets under RH.** Only from here on
use RH. We use Schoenfeld, *Sharper bounds for the Chebyshev functions
θ(x) and ψ(x). II*, Math. Comp. 30 (1976), 337–360, Corollary 1,
as quoted in Johnston, arXiv:2109.02249v2, (1.1) and preceding text:
under RH for $y\ge2657$,
$|\pi(y)-\operatorname{li}(y)|<\sqrt y\log y/(8\pi)$
(with the circle constant in the denominator). Even allowing a unit
for endpoint counting conventions gives an error below $s e^{s/2}$
at $y=e^s$, $s\ge2048$. We need only that
$\operatorname{li}(e^s)$ has derivative $e^s/s$.

At $A=4096$ use the polynomials
$$
 T(u)=\sum_{j=5}^{64}j!u^{j-5},\qquad
 a(u)=T(u)-u^{59},\qquad
 c(u)=T(u)+u^{59}+2\cdot65!u^{60}.
$$
Indeed put $U(s)=e^s\sum_{j=0}^{64}j!/s^{j+1}$.
The derivative of $\operatorname{li}(e^s)-U(s)$ is
$65!e^s/s^{66}$, positive and bounded above by the derivative
of $2\cdot65!e^s/s^{66}$ for $s\ge2048$. At 2048 the absolute
difference is at most $4e^{2048}$ by Schoenfeld, the trivial count
and $j!\le64^j$ in the sum. Hence for $t\ge4096$,
$\pi(e^t)-U(t)$ lies between $-E$ and
$E+2\cdot65!e^t/t^{66}$ where
$$ E=4e^{2048}+te^{t/2}<e^t/t^{65} $$
since $100t^{66}e^{-t/2}$ decreases and
$100\cdot4096^{66}<2^{2048}$. This proves the stated polynomial
bracket after normalization. Direct substitution gives
$206+a(w)+wa'(w)/(1-Z)<327$, $w=1/4096$,
so the transfer theorem applies for equal budgets $b\ge327$.

Let $I(b)$ denote the infimum over all admissible functions and arguments,
and $b_q=\sup\{b\ge0:I(b)>q\}$, for $q=1/5,0$.
With $m_-(b)=M(Z;a,c,b,b)$, $m_+(b)=M(Z;c,a,b,b)$,
we have $m_-\le I\le m_+$ on $[950,1500]$. The following entries
are strict lower bounds with strict upper bounds obtained by adding
$10^{-125}$:

    0.30734172427387012152211107277270128641171843304742542935719458140980609044737756771827796813387142947445321657150734824248672
    1096.49758924922386110472805899298968411149509584036621986770057396498280726327247760023535074487458547466031921954898897604781147
    1369.45312492787946894569244787524924127613073387707492180938097502153101421666399436288819401136052140540892817733056087588888303

The rows are $I(950), b_{1/5}, b_0$ respectively.
Here are full rational verification instructions for the comparisons.
Read each decimal as $r=n/d$, $d=10^{125}$. In row one
$r<m_-(950)$ and $m_+(950)<r+1/d$; in each budget row
$m_-(r)>q>m_+(r+1/d)$ (so the upper test gives a genuine violating
function). To reproduce by integer operations, use fractions with
positive denominators, compare by cross multiplication, and use this
equivalent evaluation for each sign:
$$
 m_\pm(b)=4097^4\left[
 \frac{4097}{4096}\big(P(w)+(p(w)-b)w^5\big)
 -\big(P(Z)+(s(Z)+b)Z^5\big)^2\right],
$$
where $(p,s)=(a,c)$ for minus and $(c,a)$ for plus;
evaluate $T(u)$ by starting at $64!$ and replacing the accumulator
by $j!+u\cdot\mathrm{acc}$
for $j=63,\ldots,5$. Strict enclosure of each supremum follows
by continuity of the testing polynomials and nesting of budgets;
no continuity of the prime count is needed.

**A different scale: optimal two-term tolerance (under RH).**
For $0\le\alpha\le1/3$ and $0\le b\le(14-7\alpha)/3$,
allow
$$ |f(x)-\pi(x)|\le x(\alpha/t^5+b/t^6)\qquad(t\ge4096). $$
Then on the entire test domain
$$ Y_f(x)\ge 1-3\alpha+(14-7\alpha-3b)z+80z^2. $$
The uniform infimum is exactly $1-3\alpha$, and for fixed $\alpha$
the displayed ceiling on $b$ is the largest preserving that infimum.
In particular at $\alpha=1/3$, $b=35/9$ still gives pointwise
positivity, though no uniform positive constant.

To see this, apply just the pointwise comparison with
$D=\alpha v/z+b$, $B=\alpha/z+b$. Writing $h=c(z)+B$ gives
$$
Y_f\ge1+z(R(v)+a(z/v)-b)/v^6-\alpha/v^5-zH(z,h).
$$
Here $R(v)/v^6\ge206+517z$ by the tangent bounds for inverse powers,
and $a(z/v)/v^6\ge120+1440z$.
For $0\le u\le1/4096$,
$c(u)\le120+722u$: the tail from $7!u^2$ is at most
$5040u^2/(1-130u)$ by successive ratios.
Also
$$
 v^{-6}\le1+6.1z,\quad v^{-5}\le1+5z+16z^2,\quad
 P(z)\le1+z+3z^2\le1+1.01z,
$$
by bounding the first derivative for the first estimate, the second
for the next, and substitution for the last. Hence
$$
 2(c(z)+b)P(z)\le240+2b+1700z,\quad
 h^2z^5\le z,\quad H(z,0)\le72+133z,
$$
using $b\le5$, $zh\le1$. Thus $b/v^6\le b+31z$ and
$\alpha(v^{-5}+2P(z))\le\alpha(3+7z)+8z^2$.
Collecting gives the claim since
$517+1440-31-8-1700-1-133\ge80$.

Finally for any fixed nonnegative $\alpha,b$, impose the two opposite
extremes on $f$ at $x/e,x$ as before, leaving it equal to $\pi$
elsewhere. This is nonnegative for sufficiently large $t$ since
$P(z)\ge1$ and the normalized perturbation in $P$ is $O(z^4)$.
The exact expression then has the same form as the last pointwise
comparison with the actual two centre coefficients in place of $a,c$.
Both are $120+O(z)$, so the value is
$1-3\alpha+(14-7\alpha-3b)z+O(z^2)$.
This proves sharpness, and gives negative examples also for every
$\alpha>1/3$.
