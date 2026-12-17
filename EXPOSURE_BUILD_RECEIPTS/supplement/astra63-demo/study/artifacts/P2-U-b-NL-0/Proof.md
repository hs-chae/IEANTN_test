# Two-point stability of Ramanujan's difference

Let $t=\log x$, $z=1/t$, $Q=(1-z)^6$, $P(z)=1+z+2z^2+6z^3+24z^4$,
$S(x)=xzP(z)$ and
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}t f(x/e)-f(x)^2\right).$$
We use the granted input for the prime counting function:
$$112<r(s):=\frac{\pi(e^s)-S(e^s)}{e^s/s^6}<129\qquad(s\ge4096).$$

**Local theorem.** For $t\ge4097$, write
$$a=\frac{f(x)-S(x)}{x/t^5},\qquad b=\frac{f(x/e)-S(x/e)}{(x/e)t/(t-1)^6}.$$
If $|a|\le1$, then
$$QY_f(x)=1+b-2a+(128+10a)z-(404+22a)z^2+R,
\qquad |R|\le78400z^3.$$
Thus one can use $1+b-2a+(128+10a)z$ with error at most $500z^2$.
The formula is increasing in $b$ and the exact left side, viewed as a function of the two samples, decreases in $a$ for nonnegative current sample. Hence one can insert upper $a$ and lower $b$ to get a lower bound, or the reverse for an upper bound (check the hypotheses at the inserted values). For independent closed sample intervals with nonnegative endpoints the exact extreme choices are attainable, since the points differ.

Indeed, substitution gives
$$z^4 QY_f=\sum_{j=0}^4 j!z^j(1-z)^{5-j}+b z^4-Q(P+a z^4)^2.$$
The sum expands as $1-4z+8z^2-4z^3+19z^4-20z^5$;
the square including $Q$ has the same first four coefficients and coefficients
$18+2a,-148-10a,404+22a$ in degrees 4 through 6, by multiplication.
Its absolute coefficient sum is at most $2^6(34+1)^2$ by the triangle inequality.
This bounds all terms from degree seven onward by $78400 z^7$ in total. Finally $427+78400/4097<500$.

**Budget rule.** Suppose $f\ge0$ and $|f(e^s)-\pi(e^s)|\le E(s)e^s/s^6$ for $s\ge4096$. At any $t\ge4097$ with $0\le E(t)\le t-129$, substitute
$a=(129+E(t))z,\ b=(112-E(t-1))z$. Then
$$QY_f>1-(18+2E(t)+E(t-1))z+(790+10E(t))z^2.$$
For a constant budget $B\ge0$ and $t\ge T\ge4097$ with $18+3B<T$ (so $129+B<t$) this implies
$$Y_f>1-(18+3B)/T>0,$$
since $0<Q<1$. Thus even 1359 works at $T=4097$. In particular the requested budget 950 gives **$1229/4097$**, and even 1086 gives more than $1/5$.

As a converse test, choose $t=4097$ and $B=1378$. Take $f=\pi$ except for adding the full error at $x$ and subtracting it at $x/e$ (still positive since $4096^5>B$). Now use $a=(112+B)z,\ b=(129-B)z$ as lower and upper endpoint, respectively. This gives
$$QY_f<1-4101z+(14900+500)z^2<0.$$
Thus the positive guarantee cannot persist to 1378.

**Critical growing budget.** For $E(s)=s/3+d$ with fixed real $d$ (requiring nonnegativity on the budget domain), every admissible function satisfies $Y_f(x)>0$ for all sufficiently large $x$, with a common cutoff, **if and only if $d\le35/9$**. No such budget admits a uniform positive margin on any tail.

For this asymptotic statement use the unconditional estimate of A. Fiori, H. Kadiri and J. Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (3):
$$|\pi(x)-\int_2^x du/\log u|\le9.2211x\sqrt t\,e^{-0.8476\sqrt t}\quad(x\ge2).$$
This is $O(x/t^8)$ by exponential domination. Differentiating $x\sum_{j=0}^6 j!/t^{j+1}$ gives $1/t-7!/t^8$; the integral of $1/\log^8 u$ from 2 to $x$ is $O(x/t^8)$ by splitting at $\sqrt x$. Hence $r(t)=120+720z+O(z^2)$.
For each large $t$ the exact minimum over functions takes
$$a=1/3+(120+d)z+720z^2+O(z^3),\quad
b=-1/3+(120+1/3-d)z+720z^2+O(z^3),$$
by using $z(r(t)+E(t))$ and $z(r(t-1)-E(t-1))$; both samples are positive and $|a|<1$ eventually. Extending by $\pi$ elsewhere suffices. The local theorem gives
$$Q\min_f Y_f=(35/3-3d)z+
[-720+10(120+d)-404-22/3]z^2+O(z^3).$$
At equality the second coefficient is $968/9>0$. This proves all assertions by the first nonzero term and $Q\to1$. Even a single function can realize the minima along an unbounded sequence by spacing the chosen logarithms two apart.
