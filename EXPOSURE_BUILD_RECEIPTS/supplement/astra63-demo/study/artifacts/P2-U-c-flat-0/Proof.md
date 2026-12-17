# An endpoint rule for the strong Ramanujan difference

Write $t=\log x$, $P(u)=1+u+2u^2+6u^3+24u^4$ and
$F_k(x)=(x/t)(P(1/t)+k/t^5)$. We use the granted unconditional input
$F_{112}<\pi<F_{129}$ on $[e^{4096},\infty)$, with $\pi$ counting primes
up to and including its argument. Define
$$Y_f(x)=(t^6/x^2)((ex/t)f(x/e)-f(x)^2).$$

**Endpoint theorem.** Let $T>1$, $D\ge206$, $U\ge0$. For nonnegative $f$
with $F_{-D}<f<F_U$ on $[e^{T-1},\infty)$, for all $x\ge e^T$,
$$Y_f(x)> H(t;D,U)\ge H(T;D,U),$$
where, writing $p_k(s)=P(1/s)/s+k/s^6$,
$$H(t;D,U)=t^5p_{-D}(t-1)-t^6p_U(t)^2.$$
In particular, given any reference $F_a<g<F_b$ there and
$-m x/t^6\le f-g\le n x/t^6$ there, take
$D=\max(206,m-a)$, $U=\max(0,b+n)$. These choices just enlarge
the interval if necessary.

Indeed the strict inequality follows by substitution, since $t-1\ge T-1>0$
and squaring is increasing on nonnegative numbers. For the other put
$z=1/t$, $r=1-z$, and define
$$C(r)=65r^5+49r^4+38r^3+30r^2+24r,$$
$$Q_U(z)=72+2U+(132+2U)z+(288+4U)z^2+(576+12U)z^3
+48Uz^4+U^2z^5.$$
Direct multiplication gives
$$r^6(1+2z+5z^2+16z^3+65z^4)+z^5 C(r)=r^5P(z/r),$$
$$(P(z)+Uz^5)^2=1+2z+5z^2+16z^3+64z^4+z^5Q_U(z).$$
Consequently
$$H=1-z\left(\frac{D-C(r)}{r^6}+Q_U(z)\right).$$
As $z$ increases in $(0,1)$ the factors $D-C(r)$, $r^{-6}$ and
$Q_U(z)$ are nonnegative and nondecreasing, since $C(1)=206$.
This proves the rule. If $F_{-D}(e^{T-1})\ge0$, the bound is best
possible from the two strict envelopes alone: use their midpoint
except at $e^{T-1}$ and $e^T$, approaching the lower and upper values
respectively from within. Indeed $F_{-D}$ is then nonnegative throughout,
by multiplying by $t^6/x$.

**Application and converse tests.** Use $T=4097$, $g=\pi$, $m=n=B$.
Here are rational comparisons (all decimals exact):
$$
\begin{array}{c|c|c}
 B & (D,U)&\text{comparison for }H(4097;D,U)\\\hline
950&(838,1079)&>0.30103\\
1087&(975,1216)&>0.20065\\
1360&(1248,1489)&>0.00061\\
950&(821,1062)&<0.31350\\
1105&(976,1217)&<0.19993\\
1378&(1249,1490)&<0
\end{array}
$$
For example to check each comparison with $h$, set
$N_k(s)=s^5+s^4+2s^3+6s^2+24s+k$ and compare
$4097^{11} N_{-D}(4096)$ with
$4096^6(N_U(4097)^2+4097^6 h)$ in the indicated direction.

The first three rows are lower guarantees, including the requested
case with margin above $1/5$. The last three are upper tests for the
infimum over admissible functions and arguments: use $f=\pi$ except
at $e^{4096}, e^{4097}$, where we subtract and add, respectively,
the full allowed error. This preserves nonnegativity since
$4096^5+112>B$. The opposite sides of the prime bracket give
$Y_f(e^{4097})<H(4097;B-129,112+B)$.
Thus, for example, budget 1105 can no longer guarantee $1/5$,
and 1378 can give a negative value.

**A larger error scale and its critical case.** Now allow absolute error
$(c+d/t)x/t^5$ for $t\ge4096$, with fixed $c,d\ge0$. For $T\ge4097$
the endpoint rule still works: take $D=\max(206,d-112)$,
$U=129+d$ and subtract from $H(T;D,U)$ the quantity
$$c\left((1-z)^{-5}+2(P(z)+Uz^5)+cz^4\right),\qquad z=1/T.$$
Indeed, at each $t$ this is exactly the additional loss from decreasing
the shifted lower estimate and increasing the unshifted upper estimate
by the respective fifth-order errors (use $z=1/t$). This loss increases
with $z$. The resulting bound tends to $1-3c$ as $T\to\infty$.

In fact a uniform positive constant on some tail exists **iff**
$c<1/3$. Even for mere strict positivity on some common tail there is
an exact criterion: $c<1/3$, or $c=1/3$ and $d\le35/9$.

To prove this refinement we use Fiori, Kadiri and Swidinsky,
*Sharper bounds for the error term in the prime number theorem*,
arXiv:2206.12557v2, (3) (see also Corollary 22), the unconditional
$$|\pi(x)-\int_2^x du/\log u|\le 9.2211x\sqrt t\exp(-0.8476\sqrt t)
\quad(x\ge2).$$
Hence $\pi(x)t/x=\sum_{j=0}^6 j!z^j+O(z^7)$ for $z=1/t$:
the exponential beats every power, and seven integrations by parts
leave a constant plus $7!\int_2^x du/\log^8 u=O(x/t^8)$
by splitting at $\sqrt x$.

For each sufficiently large $x$ the exact minimum over functions
uses the two opposite full errors as before (the lower value is
positive by this expansion). For $\pi$ itself, in $z^4Y_\pi$ the
first term has coefficients $\sum_{j=0}^k j!\binom{k}{j}$ through
degree six by expanding $z^j/(1-z)^{j+1}$, and the squared term has
coefficients $\sum_{j=0}^k j!(k-j)!$. They agree through degree three
and differ by $1,14,145$ in degrees four through six.
The exact loss from $Y_\pi$ is
$$c(1-z)^{-5}+dz(1-z)^{-6}
 +2(c+dz)\pi(x)t/x+z^4(c+dz)^2.$$
Thus the minimum is
$$1-3c+(14-7c-3d)z+(145-19c-8d)z^2+O(z^3).$$
At simultaneous cancellation of constant and linear terms the
quadratic coefficient is positive. The signs and limit prove both
criteria; failing tests can even be realized along a sequence by
choosing logs spaced two apart so no assignments overlap.
