# Uniform stability at a logarithmic endpoint

Let \(\pi(y)\) count primes at most \(y\), and use natural logarithms. Put
\[
 P_b(t)=t^5+t^4+2t^3+6t^2+24t+b,\qquad
 B_b(y)=yP_b(\log y)/(\log y)^6 .
\]
Thus the supplied unconditional input, used as granted (attributed to integration by parts from Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2, (3)), is
\(B_{-166}(y)<\pi(y)<B_{406}(y)\) for every real \(y\ge e^{3400}\). No other prime estimates are needed.

**Parameter test.** Take \(T\ge3400,\ d,r,h\ge0\). For any nonnegative real-valued function on the positive reals suppose
\[
 |f(y)-\pi(y)|\le [d+r(\log y-1)]\,y/(\log y)^6\qquad(y\ge e^T).
\]
Define
\[
 L(s,D)=\frac{(s+1)^5P_{-166-D}(s)}{s^6}
 -\frac{P_{406+D}(s+1)^2}{(s+1)^6}.
\]
If \(L(T,d+rT)\ge h\), then at **every** real \(x\ge e^{T+1}\),
\[
 Y_f(x)=\frac{(\log x)^6}{x^2}\left(\frac{ex}{\log x}f(x/e)-f(x)^2\right)>h.
\]

Indeed, let \(s=\log x-1\ge T\), so \(\log(x/e)=s\). Both budgets in coefficient units are at most \(D=d+rs\). Consequently
\(f(x/e)>B_{-166-D}(x/e)\) and
\(0\le f(x)<B_{406+D}(x)\). Substituting and squaring only the latter bound gives \(Y_f(x)>L(s,D)\).

Here is the exact polynomial certificate for propagation to all larger arguments. With \(w=1/s\),
\[
 (1+w)^6[L(s,D)-h]=1-h-\sum_{i=1}^{12}
 (a_i+b_iD+\mathbf1_{i=6}D^2+\tbinom6i h)w^i .
\]
The binomial is zero for \(i>6\); the rows are
\[
\begin{array}{c|rrrrrr}
 i&1&2&3&4&5&6\\
 a_i&838&5628&18410&42520&84920&256828\\
 b_i&3&23&87&221&432&1342\\
 i&7&8&9&10&11&12\\
 a_i&67660&50467&26002&8860&1802&166\\
 b_i&462&330&165&55&11&1
\end{array}
\]
For verification, multiply the identity by \(s^{12}\): the left side becomes
\((s+1)^{11}P_{-166-D}(s)-s^6P_{406+D}(s+1)^2-hs^6(s+1)^6\);
collecting descending powers gives the table.
With \(D=d+r/w\) the sum is a polynomial in \(w\) with nonnegative coefficients (the square occurs only at degree six). Thus it is at most its value at \(1/T\), proving the test.

**Numerical conclusions.** At \(T=3400,r=0\), the following strict enclosures are rational:
\[
\begin{array}{c|rr}
d&\multicolumn{2}{c}{10^6 L(3400,d)}\\
550&266182&266183\\
624&200856&200857\\
625&199973&199974\\
851&463&464\\
852&-419&-418
\end{array}
\]
For example, to reproduce each row set \(m=3400,n=m+1\), evaluate \(P_b(u)=((((u+1)u+2)u+6)u+24)u+b\), and take the floor of
\(10^6(n^{11}P_{-166-d}(m)-m^6P_{406+d}(n))/(mn)^6\) and the next integer (remainders nonzero).
In particular **0.266182** works for the specified budget, and **1/5** works even with budget 624. The latter conclusion also holds for the growing budget \((624/3400)(\log y-1)\).

**Sharpness for bracket data.** For constant budgets, one can replace \(\pi\) throughout the test by any function strictly in the given bracket. For this class the endpoint criterion is necessary too. Indeed, at \(y=e^T\) choose the reference value \(B_{-166+\epsilon}(y)\) and at \(x=e^{T+1}\) choose \(B_{406-\epsilon}(x)\), using the midpoint elsewhere on the closed tail starting at \(e^{3400}\) and zero below it, with \(0<\epsilon<1\). Perturb downward by the allowed amount at \(y\) (clipping at zero), upward at \(x\), and nowhere else. The reference is positive above the cutoff since \(3400^5>166\). If \(P_{-166-d}(T)<0\), small enough \(\epsilon\) gives a negative statistic. Otherwise it tends to \(L(T,d)\) as \(\epsilon\downarrow0\). Thus whenever the criterion fails, so can the conclusion. Since \(L(T,d)\) decreases strictly with \(d\ge0\), 624 and 851 are respectively the largest integer budgets guaranteeing the target and a uniform positive margin from these bracket data alone at \(T=3400\). This is not an assertion of failure for the actual primes.

**Asymptotic threshold for the actual primes.** Fix \(d,r,h\ge0\). A uniform margin strictly above \(h\) (a common lower bound \(h+\delta\) for some \(\delta>0\)) for the stated growing budget on some sufficiently late tail is possible exactly when \(3r<1-h\). Sufficiency follows from the certificate, since \(L(s,d+rs)\to1-3r\). For necessity, take \(x_k=e^{2k}\) for all sufficiently large positive integers \(k\). Starting from \(\pi\), perturb by the full allowed amount upward at \(x_k\) and downward at \(x_k/e\), leaving all other points unchanged. These points are distinct, and the lower bracket ensures nonnegativity eventually since a fifth power dominates the linear budget. Write \(\pi(y)=B_{c(y)}(y)\) on the tail, so \(c(y)\) is bounded. With \(s=2k-1\), the two polynomial subscripts used in computing the statistic are now \(-rs+O(1)\) and \(rs+O(1)\), respectively. They differ by bounded amounts from those in \(L(s,d+rs)\). The first change contributes \(O((s+1)^5/s^6)\), and the second \(O(s^5/(s+1)^6)\) by difference of squares. Hence the statistic along these points tends to \(1-3r\), ruling out any larger uniform margin.
