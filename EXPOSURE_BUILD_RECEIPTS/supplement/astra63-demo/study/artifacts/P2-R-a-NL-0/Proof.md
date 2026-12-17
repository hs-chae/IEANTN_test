# Stability of the strong Ramanujan inequality

Put $e=\exp(1)$, $t=\log x$, and
$$H_q(t)=1/t+1/t^2+2/t^3+6/t^4+24/t^5+q/t^6.$$
Thus $S(x)=xH_0(t)$. Write
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t} f(x/e)-f(x)^2\right).$$
We use no RH. Our input for the benchmark is the granted unconditional bracket
$xH_{112}(t)<\pi(x)<xH_{129}(t)$ for $t\ge4096$, where $\pi$ counts primes up to and including its argument.

## Endpoint transfer

Suppose $T>1$, $p\ge206$, $b\ge0$. For a nonnegative function satisfying
$$yH_{-p}(\log y)\le f(y)\le yH_b(\log y)\qquad(\log y\ge T-1),$$
one has for all $t\ge T$
$$Y_f(x)\ge 1-D(p,1/(T-1))-E(b,1/T),$$
where, in ascending powers starting with the **first** power, the coefficient lists of $D(p,z), E(b,z)$ are
$$
(p-206,5p-311,10p-272,10p-126,5p-24,p),
\qquad
(72+2b,132+2b,288+4b,576+12b,48b,b^2).
$$
The bound is strict if the lower comparison is strict. In particular, for center brackets $H_l,H_h$ (after dividing by the argument) and downward and upward errors $r_-,r_+$ in units of $y/(\log y)^6$, use
$p=\max(206,r_--l)$ and $b=\max(0,h+r_+)$.

Indeed put $s=t-1$, $u=1/t$, $v=1/s$, $P=t^4+2t^3+5t^2+16t+64$. Substitution at the two arguments and squaring only nonnegative quantities give
$$Y_f(x)\ge t^5 H_{-p}(s)-t^6 H_b(t)^2.$$
By the binomial theorem on $(s+1)^5$ and ordinary multiplication respectively,
$$t^5 H_{-p}(s)=P+1-D(p,v),\qquad t^6 H_b(t)^2=P+E(b,u).$$
These identities hold for arbitrary real parameters; the expansion approach is classical (compare Dudek and Platt, *On Solving a Curious Inequality of Ramanujan*, arXiv:1407.1901v1, §2.1 and Lemma 2.1). Here we keep the two different reciprocals exactly, so no truncation with a negative coefficient is needed. All listed coefficients are nonnegative under the theorem's hypotheses, proving the claim by comparison with the endpoint. If $H_{-p}(T-1)\ge0$, the bound is optimal for the inclusive bands: take the upper curve everywhere on the range except at $\exp(T-1)$ where one takes the lower, and zero below the range. This asserts optimality for the bands, not for perturbations of a fixed center.

## Tests and budget sensitivity

Use $T=4097$, so even at equality the smaller argument is covered. For symmetric budget $r\ge318$, put $p=r-112$, $b=r+129$. The following strict lower bounds for the endpoint expression follow by substitution (equivalently multiply through by $100\cdot4096^6\cdot4097^6$):
 
| $r$ | lower bound |
|---:|---:|
|950|30/100|
|1080|20/100|
|1350|0|

The bounds persist for smaller nonnegative budgets by inclusion. In particular the requested $1/5$ holds with room to spare. Conversely at budget 1110 the target fails for some perturbation: take $f(y)=\pi(y)+1110y/(\log y)^6$ on the range $\log y\ge4096$ except subtract instead at $y=\exp(4096)$; set $f=0$ below. The bracket ensures nonnegativity since $4096^5>1110$. At $t=4097$ the opposite sides of the bracket now give
$$Y_f(x)<1-D(981,1/4096)-E(1222,1/4097)<1/5,$$
the last step already by the linear terms.

## Further consequence: a sharp transition for growing budgets

For fixed real $c,d$ with $ct+d$ eventually nonnegative, allow error $(ct+d)x/t^6$ about $\pi(x)$ on a fixed sufficiently large tail. Eventual strict positivity of $Y_f$, uniformly in the sense of a common starting point, holds exactly when
$$c<1/3\quad\text{or}\quad c=1/3,\ d\le35/9.$$
A common positive constant lower bound on some tail exists exactly for $c<1/3$.

For this refinement only we use Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (1), (3): for $x\ge2$ the distance from $\pi(x)$ to $\int_2^x dz/\log z$ is at most $9.2211 x\sqrt t\exp(-0.8476\sqrt t)$. This is $O(x/t^8)$ by exponential domination. Integration by parts, using
$\int_2^x dz/\log^k z=[z/\log^k z]_2^x+k\int_2^x dz/\log^{k+1} z$
for $k=1,\ldots,7$, gives
$$\pi(x)/x=H_{120}(t)+720u^7+O(u^8),$$
since the last integral split at $\sqrt x$ is $O(\sqrt x+x/t^8)$.

Both error extremes are eventually positive since the leading term is $1/t$. The pointwise minimum uses the downward extreme at $x/e$ and upward at $x$. In the exact identities above take
$$p=cs+d-120-720v+O(v^2),\qquad b=ct+d+120+720u+O(u^2).$$
To spell out the expansion, write $a=120-d$, $h=120+d$, $k=24+c$. The shifted term minus $P$ is
$$1-c+(206+a-5c)v+(311+5a-10c+720)v^2+O(v^3),$$
and the square term minus $P$ is
$$2c+(2h+2k+24)u+(1440+2h+4k+36)u^2+O(u^3).$$
Thus using $v=u+u^2+O(u^3)$ the minimum is
$$1-3c+(14-7c-3d)u+
(206+a-5c+311+5a-10c+720-1440-2h-4k-36)u^2+O(u^3).$$
The quadratic coefficient simplifies to $145-19c-8d$, strictly positive at the joint cancellation $c=1/3,d=35/9$. The first nonzero coefficient therefore gives precisely the stated classification. For necessity even a single function realizes the minima along $x=\exp(2n)$ for all sufficiently large integers $n$: choose the upper extreme at those points, lower at $\exp(2n-1)$, and $\pi$ elsewhere. No regularity is needed.
