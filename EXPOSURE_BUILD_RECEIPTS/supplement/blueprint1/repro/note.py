"""The independent comparison uses the inequality with its published normalization."""
def benchmark(r):
 p=r.para;e=r.eq
 a=p(r'Fix ~z=e^t~ and ~h=z/t^4~. To compare the submitted constants, put ~D(t)=t^5(\pi(z+h)-\pi(z))/z~. A guarantee for the whole ray is a lower bound for ~\inf_{t\ge T}D(t)~. Evaluating an upper bound just at ~T~ limits what any such guarantee can say.')
 a+=p('We use two estimates for the prime counts at both ends. In the unconditional case '+r.link('https://arxiv.org/pdf/2206.12557v2','Fiori, Kadiri and Swidinsky, Corollary 22, equation (43)')+' state the following bound for every '+r.mathml(r'x\ge 2')+'.')
 a+=e(r'|\pi(x)-\mathrm{Li}(x)|\le 9.2211x\sqrt{\log x}\exp(-0.84768363\sqrt{\log x}).')
 a+=p('Under RH, Schoenfeld’s Corollary 1 as quoted in '+r.link('https://arxiv.org/pdf/1407.1901v1','Dudek and Platt, Theorem 3.1')+' gives for '+r.mathml(r'x\ge2657')+' the following stronger input on the relevant range.')
 a+=e(r'|\pi(x)-\mathrm{li}(x)|<\frac{\sqrt{x}\log x}{8\pi}.')
 a+=p(r'The additive constant in the logarithmic integral cancels. Write ~a=t^{-4}~. Substitute ~x=z(1+u)~ in the increment of the integral. The resulting main term is')
 a+=e(r'M(t)=\frac{1}{a}\int_0^a\frac{du}{1+\log(1+u)/t}.')
 a+=p(r'For ~0\le u\le a~ and ~t\ge40~, bound ~\log(1+u)~ between ~u-u^2/2~ and ~u-u^2/2+u^3/3~. With ~s=\log(1+u)/t~ use ~1-s\le1/(1+s)\le1-s+s^2~ and ~s^2\le u^2/t^2~. Integration yields')
 a+=e(r'1-\frac{a}{2t}+\frac{a^2}{6t}-\frac{a^3}{12t}\le M(t)\le 1-\frac{a}{2t}+\frac{a^2}{6t}+\frac{a^2}{3t^2}.')
 a+=p(r'Add the absolute errors at ~z~ and ~z+h~, multiplying by ~t^5/z~. For the first estimate ~\sqrt{t}\exp(-0.84768363\sqrt t)~ decreases beyond ~200~. For the second use ~\sqrt{1+a}\le1+a/2~ and ~\log(1+a)\le a~. Thus ~|D(t)-M(t)|~ is at most the applicable line below.')
 a+=e(r'E_U(t)=9.2211(2+a)t^{11/2}\exp(-0.84768363\sqrt t)\quad(t\ge200).')
 a+=e(r'E_R(t)=\frac{t^6e^{-t/2}}{8\pi}\left[1+(1+a/2)(1+a/t)\right]\quad(t\ge40).')
 a+=p(r'The lower polynomial increases since its derivative is ~5/(2t^6)-3/(2t^{10})+13/(12t^{14})>0~. The errors decrease because ~0.84768363\sqrt t>11~ and ~t>12~ respectively, and their remaining factors decrease. Evaluate the lower polynomial minus the error at ~T~ for the entire ray. The upper polynomial plus the error at ~T~ bounds the infimum from above.')
 a+=p(r'The script uses a lower and upper square root by integer squaring. For exponentials it rounds ~(1+v/2^{96})^{-2^{96}}~ upward after each of 96 squarings to bound ~e^{-v}~. It bounds ~\pi~ below by the alternating arctangent series in Machin’s identity. The last decimal place is rounded outward. These are coordinator calculations with external theorem inputs. They do not enter any researcher’s score.')
 return a
