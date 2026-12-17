# Stability of the strong Ramanujan difference

Write $t=\log x$, $u=1/t$, $v=1/(t-1)$,
$P(z)=1+z+2z^2+6z^3+24z^4$, $S(x)=xuP(u)$, and
$$Y_f(x)=\frac{t^6}{x^2}\left(\frac{e x}{t}f(x/e)-f(x)^2\right).$$
All bounds here are unconditional; no use is made of RH.

## An endpoint rule

Suppose $T>1$, $a\ge87$, $b\ge24$, and $f$ is nonnegative with
$$ S(x)-a x/t^6 < f(x)< S(x)+b x/t^6 \qquad(t\ge T-1).$$
Define
\[
\begin{aligned}
D_a(v)&=(a-206)+(6a-517)v+(15a-583)v^2+(20a-398)v^3\\
 &\quad +(15a-150)v^4+(6a-24)v^5+a v^6,\\
E_b(u)&=72+2b+(132+2b)u+(288+4b)u^2+(576+12b)u^3
 +48b u^4+b^2u^5,\\
M(t;a,b)&=1-u(D_a(v)+E_b(u)).
\end{aligned}
\]
Then
$$Y_f(x)> M(t;a,b)\ge M(T;a,b)\quad(t\ge T).$$
Indeed $x/e$ is in range, and maximizing the square uses just nonnegativity and the upper bound. Thus
$$Y_f(x)>u^{-4}\big[(1+v)(P(v)-a v^5)-(P(u)+b u^5)^2\big].$$
With $Q(u)=1+2u+5u^2+16u^3+65u^4$, the two terms in brackets are respectively
$Q(u)-u^5D_a(v)$ and $Q(u)-u^4+u^5 E_b(u)$,
by expansion (for the first substitute $u=v/(1+v)$ and clear $(1+v)^5$).
This gives the stated expression. The sum $D_a+E_b$ has positive constant
$a+2b-134$ and nonnegative remaining coefficients, so the loss $1-M$ decreases with $t$.
The rule also holds with weak inequalities throughout.

If $P(1/(T-1))\ge a/(T-1)^5$, the endpoint value is the exact infimum for this envelope: take zero below the envelope domain and $S$ on it except at $e^{T-1},e^T$, where one approaches the respective lower and upper edges from within. This does not assert sharpness for a fixed center such as $\pi$.

## Prime counting

Use the granted unconditional input: for every real $x\ge e^{3400}$,
$S(x)-166x/t^6<\pi(x)<S(x)+406x/t^6$, where $\pi$ counts primes at most $x$.
Thus $|f(x)-\pi(x)|\le r x/t^6$ there with $r\ge0$ and $f\ge0$ gives the rule with
$T=3401$, $a=166+r$, $b=406+r$. Here are strict lower and upper bounds for $10^6 M(3401;166+r,406+r)$:
$$
\begin{array}{c|rr}
 r &\text{lower}&\text{upper}\\
550&266182&266183\\
624&200856&200857\\
625&199973&199974\\
851&463&464\\
852&-419&-418
\end{array}
$$
For example, to verify each row by integer operations, put $m=3400$, $n=m+1$,
$d_i=[v^i]D_a$, $p_i=[u^i]E_b$. For left entry $L$ of the pair the comparison is
$$0<(10^6-L)m^6n^6-10^6\left(n^5\sum_{i=0}^6 d_i m^{6-i}+m^6\sum_{i=0}^5 p_i n^{5-i}\right)<m^6n^6.$$
In particular **$Y_f>0.266182$** at budget 550, including $x=e^{3401}$. Budget 624 still gives $1/5$ and 851 gives uniform positivity. The function $M$ decreases with budget by its unsimplified expression. The two neighboring failures in the table are limitations of the envelope rule alone (the sharpness condition holds since $1018<3400^5$).

## A critical scale and two corrections

Consider instead the allowance
$$|f(x)-\pi(x)|\le (ct+h+k/t)x/t^6$$
on a fixed tail where the right side is nonnegative, for fixed real $c,h,k$.
Then a uniform positive constant lower bound on some tail, common to all admissible nonnegative functions, exists exactly when $c<1/3$.
Even without a constant margin, strict positivity on some common tail holds exactly when
$$(c,h,k)\le_{\rm lex}(1/3,35/9,968/27)$$
(first differing coordinate decides). Above that triple a single admissible function can fail at arbitrarily large arguments.

For this extension use Fiori, Kadiri and Swidinsky, *Sharper bounds for the error term in the prime number theorem*, arXiv:2206.12557v2, (1), (3), pp. 1–2:
for $x\ge2$, the difference between $\pi(x)$ and $\int_2^x ds/\log s$ has magnitude at most
$9.2211 x\sqrt t\exp(-0.8476\sqrt t)$. This is $O(x/t^9)$ since an exponential dominates powers. The derivative of
$x\sum_{j=0}^7 j!/t^{j+1}$ is $1/t-8!/t^9$;
integrating the remainder gives $O(x/t^9)$ by splitting at $\sqrt x$ (first part $O(\sqrt x)$, second at most $2^9 x/t^9$ before the factorial).
Thus for the two edges $f_\pm=\pi\pm(ct+h+k/t)x/t^6$,
$$\frac{t}{x}f_\pm(x)=\sum_{j=0}^7 p_j^\pm u^j+O(u^8),$$
where $p_j^\pm=j!$ modified by adding $\pm(c,h,k)$ at indices $4,5,6$ respectively. Both edges are eventually positive.

At each sufficiently large $x$ the minimum uses $f_-(x/e)$ and $f_+(x)$ independently. After extracting $u^{-4}$ as before, the coefficient at index $i\le7$ inside the difference is
$$\sum_{j=0}^i\left[\binom ij p_j^- -p_j^+p_{i-j}^+\right],$$
since the shift replaces $u^j$ by $u^j/(1-u)^{j+1}$ (expand by differentiating the geometric series). The remainder inside is $O(u^8)$ since $v=O(u)$. The first four coefficients vanish, so the minimum equals
\[
 1-3c+(14-7c-3h)u+(145-19c-8h-3k)u^2
 +(1412-47c-25h-9k)u^3+O(u^4).
\]
Successive zeroes of the first three terms give the displayed triple, at which the cubic coefficient is $8788/9>0$. This proves the criteria by the first nonzero term: the pointwise minima are simultaneously realizable along $x=e^{2n}$ for all sufficiently large integers $n$, as the pairs of arguments are disjoint and one can set $f=\pi$ elsewhere.
