# A short mathematical library
These are existing results and proof details. Check the hypotheses and give your own complete evidence for any new step. A conditional statement cannot be used without its assumptions.

## Least common multiples
For positive n put L = lcm(1,…,n). Highly abundant means σ(m)<σ(L) for all natural m<L, where σ sums divisors. An existing result says L fails this test for n≥89693² using Dusart (2018), Prop. 5.4. More generally let c≥5, c≤log X, and suppose for all real x≥X a prime lies in (x,x+x/log³x]. Then it fails for n≥X². The interval premise forces X>0 (test x=0 otherwise). To obtain triples, apply the interval estimate consecutively starting at √n and below n. The estimates use 1/log³√n≤1/125 and √n>148.

Here is the algebraic criterion in the proof. Take strictly increasing triples of primes p_i, q_i with √n<p₁ and p₃<q₁ and q₃<n. Let P,Q be their products, A=∏(1+1/(p_i(p_i+1))), B=∏(1+1/q_i). Suppose
B ≤ A(1+3/(8n))(1−4P/Q).
Then 4P<Q and L is not highly abundant. In detail, L'=L/Q is integral. All six primes have exponent one in L by their size. Write Q=(4P)u+r with u=floor(Q/(4P)). Oddness gives 0<r<4P. Set M=4PuL'. Then 0<M<L and 1<L/M<1/(1−4P/Q). For h(a)=σ(a)/a, h(L)=Bh(L') while h(M)≥h(L') A(1+3/(8n)). Indeed h is the product of geometric sums over primes and all local factors are nondecreasing with exponent. Each p_i gains at least one exponent from 1. The exponent of two in L' is floor(log₂ n) and increases by at least two, so the two extra terms divided by the old geometric sum give an increment ≥3/(8n). Multiplying proves the criterion.

## Prime counts
π(x) counts primes ≤x. Put t=log x, S(x)=x sum_{k=0}^4 k!/t^(k+1). Suppose a>1, b≥e a,
π(x)>S(x)+mx/(log x)^6 for x>a,
π(x)<S(x)+Mx/(log x)^6 for x>e a.
Define
U=72+2M+(2M+132)/t+(4M+288)/t²+(12M+576)/t³+48M/t⁴+M²/t⁵,
V=206+h+364/t+381/t²+238/t³+97/t⁴+30/t⁵+8/t⁶
where h=m for m≥0, h=(1+1/log a)^6 m for m<0.
If U−V<t for all x>b then π(x)²<(ex/t)π(x/e) throughout x>b. This is the repaired form of Dudek and Platt's Lemma 2.1. The intermediate estimates for x>e a, with D=1/t²+2/t³+5/t⁴+16/t⁵, are
π(x)²<x²(D+64/t⁶+U/t⁷) and (ex/t)π(x/e)>x²(D+65/t⁶+V/t⁷).
Square the positive upper expression. For the other side expand the factorial terms at t−1 with lower truncations. The negative sixth coefficient must use the upper bound t/(t−1)≤1+1/log a before multiplying. The sign error in the printed proof matters.
Historical applications use (m,M)=(−3010.333,3250.488) above exp(9400). These estimates require their own proofs. The criterion alone does not grant any estimates.
