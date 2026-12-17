# Stability of the strong Ramanujan difference

Let $\pi(y)$ count the primes at most $y$. At budget $B\ge0$ call $f:(0,\infty)\to[0,\infty)$ admissible if
$$|f(y)-\pi(y)|\le B y/(\log y)^6\quad(y\ge e^{3400}).$$
No other conditions are imposed. Write $t=\log x$, $z=1/t$ and
$$Y_f(x)=t^6 x^{-2}\{ex f(x/e)/t-f(x)^2\}.$$
Here and throughout, $ex$ denotes the product. We first give an unconditional comparison theorem.

## A sharp transfer rule

Let $A\ge3400$, $5\le N\le800$ integral (only $N$ need be integral), and put
$$P_c(u)=1+u+2u^2+6u^3+24u^4+cu^5+\sum_{j=6}^N d_j u^j,
\qquad 0\le d_j\le j!.$$
Suppose the normalized function $(\log y) f(y)/y$ lies between
$P_a(1/\log y)$ and $P_b(1/\log y)$, inclusively, for all $y\ge e^A$, with
$$-2000\le a\le0,\quad b\ge0,\qquad 2b-a\ge140.$$
For example a bracket for a reference function with coefficients $L,U$ gives
$a=L-B_-, b=U+B_+$ for downward and upward perturbations of at most
$B_-,B_+$ times $y/\log^6 y$, respectively.

Define
$$H(a,b;z)=z^{-4}\left(\frac{P_a(z/(1-z))}{1-z}-P_b(z)^2\right).$$
Then for every real $x\ge e^{A+1}$,
$$Y_f(x)\ge H(a,b;z)\ge H(a,b;1/(A+1)).$$
The first inequality is strict with strict input brackets. The last constant is best possible for the inclusive polynomial bands alone: take the lower value at $e^A$ and upper everywhere else on the domain. Strict nondegenerate bands allow approximation from inside. Indeed all lower polynomials are positive there by $2000/3400^5<1$, and direct substitution gives the first comparison, including the factor $1/(1-z)$ because $\log(x/e)=t-1$.

To prove the second comparison expand about zero. In the first term inside parentheses the coefficient of degree $n$ contributed by indices $0$ through $4$ is
$C_n=\sum_{j=0}^4 j!\binom nj$ (out-of-range terms zero), by the geometric series and differentiation. For $0\le n\le6$ these are
$1,2,5,16,65,206,517$. The square has coefficients through degree five
$1,2,5,16,64,72+2b$. Thus $H$ starts with
$1+(134+a-2b)z$. In bounding its derivative from above, the remaining square terms and the remaining contribution from $a$ may be dropped since their signed coefficients are nonpositive. All expansions and derivatives converge for $|z|<1$.
For $n\ge6$, $C_{n+1}\le3C_n$ by binomial ratios, so for $0<z\le1/3401$ the remaining derivative from $C_n$ is at most
$$517z\sum_{k\ge0}(k+2)(3z)^k<1.$$
Each $j\ge6$ in the first polynomial contributes derivative
$d_j z^{j-5}(j-4+5z)/(1-z)^{j+2}$.
Using $800z/(1-z)<1/4$ their sum is bounded by
$$\frac{720z}{(1-z)^8}\sum_{k\ge0}(k+3)4^{-k}<2.$$
Consequently $H'<134+a-2b+3<0$, proving the rule.

## Benchmark

Use the stipulated unconditional prime bracket
$$P_{-166}(1/s)< s\pi(e^s)e^{-s}< P_{406}(1/s)\quad(s\ge A=3400,\ N=5)$$ (given as a consequence of Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2, (3)). With $N=5$, $a=-166-B$, $b=406+B$, a symmetric budget $B$ gives exactly the hypotheses above for $0\le B\le1834$, with strict brackets. In particular the uniform lower bound for $B=550$ exceeds $0.265$, including at $x=e^{3401}$. Even $B=624$ gives more than $1/5$.

More precisely let $L(B,t)=H(-166-B,406+B;1/t)$ and $L(B)=L(B,3401)$ here with $N=5$. The following entries are strict lower bounds for $10^6L(B)$ with error less than one:
$$
\begin{array}{c|rrrrrr}
B&550&624&625&851&852&-22\\\hline
&266182&200856&199973&463&-419&771135
\end{array}
$$
Thus $0.266182$ works at 550, and 624 and 851 are respectively the largest integer budgets certifiable for $1/5$ and for positivity from just the pointwise bracket, treating the reference as arbitrary inside it. Indeed the nearly extremal choices can be realized by moving the reference near the appropriate edges at the two distinct arguments and perturbing outwards. This does **not** claim failure at 625 or 852 for the primes.

For clarity all rational tables here can be checked by this integer recipe. For integral $s=t-1,t$ start $v=0$ and, for $j=0,\ldots,N$, replace $v$ by $sv+j!$ (use $sv$ instead at $j=5$); we use $d_j=j!$ when present. Write $W_s(c)=v+c s^{N-5}$. Compare
$$t^4\left(\frac{tW_{t-1}(a)}{(t-1)^{N+1}}-
\frac{W_t(b)^2}{t^{2N}}\right)$$
with the indicated bounds by clearing denominators. This is $H$ by expansion of the recurrence.

## True extremizers and critical budgets

Let $M(B)$ denote the infimum of $Y_f(x)$ over all admissible nonnegative functions and all $x\ge e^{3401}$ for the symmetric budget $B$ around the actual prime count. For $550\le B\le1500$ this is a **minimum**, attained at the left endpoint or at a prime with log below 30000.

Indeed, for fixed $x$ write $U=t\pi(x)/x$, $V=te\pi(x/e)/x$. Perturb down at $x/e$ and up at $x$, leaving the count unchanged elsewhere. The lower perturbed value is positive by the given bracket, so the exact minimum is
$$G_B(t)=t^4(V-U^2)-\frac Bt\{(1-1/t)^{-6}+2U\}-B^2/t^6.$$
By using the opposite sides of the prime bracket to bound this expression from above at the endpoint, we get
$G_B(3401)<L(B-572)\le L(-22)<0.772$ (the shift 572 is the bracket width, and $L$ decreases here by inspection).
For $t\ge30000$, the transfer rule gives
$G_B(t)>L(1500,30000)>0.821851$ (same recurrence, scaled entry 821851).
Between jumps of the counts the first term of $G_B$ has derivative
$$t^4\{(5/t-1)V+(2-6/t)U^2\}>0,$$
since $U>0.99$, $V<1.01$ directly by the bracket. The other terms increase since $U$ decreases there. There are only finitely many jumps on this compact log interval, counts take their right-hand values, and a jump of $\pi(x/e)$ alone increases $G_B$. This proves the claim.

In particular $M$ is continuous and strictly decreasing on this budget interval, being the minimum of a fixed finite set of continuous strictly decreasing quadratics. For every $0\le m\le1/5$ there is a unique budget $B_m$ here with $M(B_m)=m$: use the preceding bounds at 550 and $G_{1500}(3401)<L(928)<L(852)<0$. By nesting of the admissible sets, the target $Y_f\ge m$ holds exactly for $0\le B\le B_m$, and a uniform bound strictly above $m$ exactly for $0\le B<B_m$. Unconditionally
$$624<B_{1/5}<1197,\qquad 851<B_0<1424$$
by the table and the shift by 572.

## Precision under RH

Assume RH only from now on. Put $N=800$, $d_j=j!$, $\delta=10^{-713}$ and
$$R(B)=H(120-B,120+B;1/3401).$$
Then
$$|M(B)-R(B)|<10^{-715}\quad(550\le B\le1500),\qquad
|B_m-r_m|<\delta,$$
where $r_m$ is the unique root of $R(r)=m$ in this budget interval. Moreover every minimizing log argument lies in
$[3401,3401+10^{-711})$.

To prove these assertions use Schoenfeld, *Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II*, Math. Comp. 30 (1976), Corollary 1 (also stated in Johnston, arXiv:2109.02249v2, (1.1)): under RH for $y\ge2657$,
$$|\pi(y)-\operatorname{li}(y)|<\sqrt y\log y/(8\pi).$$
For $s\ge1600$ this gives error less than $s e^{s/2}$ at $y=e^s$, even allowing a half-unit endpoint correction. Define
$D(s)=e^s\sum_{j=0}^{800} j!/s^{j+1}$.
Then $(\operatorname{li}(e^s)-D(s))'=801!e^s/s^{802}$ by cancellation. At $1600$ the absolute difference is less than $3e^{1600}$ by Schoenfeld, $\pi(y)\le y$ and a geometric bound of ratio $1/2$ for the sum. The derivative of $e^s/s^{802}$ exceeds one third of itself for $s\ge1600$. Integrating thus gives, for $s\ge3400$,
$$s^6 e^{-s}|\pi(e^s)-D(s)|
< s^7 e^{-s/2}+3s^6 e^{1600-s}+3\cdot801!/s^{796}<\delta.$$
Indeed all terms decrease, and at 3400 they are respectively below $\delta/2,10^{-750},10^{-800}$ by integer comparison with $e>2718/1000$ (sum through $1/6!$). This argument needs no choice of additive constant for the logarithmic integral beyond using the same convention as the quoted bound.

Consequently the prime bracket now has coefficients $120\pm\delta$. Set $R_t(B)=H(120-B,120+B;1/t)$. Using both orientations as before,
$$R(B+\delta)\le R_t(B+\delta)<G_B(t)<R_t(B-\delta),\qquad
R(B+\delta)<M(B)<R(B-\delta),$$
where the second pair uses attainment and testing at $3401$. Throughout $549\le B\le1501$ we have
$$0<-R'(B)=\frac{(1-1/3401)^{-6}+2P_{120+B}(1/3401)}{3401}<0.001$$
by bounding the polynomial by $1.01$ (the factorial tail has ratio below $1/4$). This proves the margin estimate. Also the transfer derivative bound gives
$-\partial_z H>1500$ at coefficients $120-(B+\delta),120+(B+\delta)$ for $B\ge550$ in our interval. If $t\ge3401+10^{-711}$ then
$$R_t(B+\delta)-R(B+\delta)\ge1500(1/3401-1/t)
\ge1500\cdot10^{-711}/3402^2>0.002\delta.$$
This excludes such minimizers.

Finally the scaled lower entries for $R$, again with error below one, are
$$
\begin{array}{c|rrrrr}
B&550&910&911&1137&1138\\\hline
&518596&200793&199911&401&-482
\end{array}
$$
so the root exists and is unique. The two-sided estimate for $M(B_m)$ and strict decrease give the claimed root accuracy. In particular, under RH the largest integer budgets for the two targets are **910** for $1/5$ and **1137** for uniform positivity. More precisely
$$\lfloor10^{18} B_{1/5}\rfloor=910899374714082918964,\qquad
\lfloor10^{18} B_0\rfloor=1137454906327775222559.$$
For either displayed integer $k$, the same rational recurrence gives
$R(k/10^{18}+\delta)>m>R((k+1)/10^{18}-\delta)$, verifying the rounding.
