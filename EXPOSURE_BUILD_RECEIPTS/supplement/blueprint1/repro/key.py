"""Exact names used in the numerical comparison."""
def key(r):
 p=r.para;e=r.eq
 a=p(r'The three fixed-start projections use evaluable uniform bounds. For the integral expressions let ~h=T^{-4}~ and put')
 a+=e(r'M(T)=\int_0^1\frac{T\,dv}{T+\log(1+hv)}.')
 a+=p(r'Different authors used different letters for this same integral. Losses in the form ~E_i(T)~ below are positive. For the RH labels write ~u=\log T~, ~v=T/2-u~, ~c=\log(2\pi)~, ~\ell=v+c~, ~a=v+\log(10/\pi)~, ~d=4u-c~. Each listed expression is the coefficient of ~T^4 e^{-T/2}~ in the loss.')
 a+=r.table(['Label','Coefficient'],[[r.mathml('E_'+k),r.mathml(x)]for k,x in [
 ('H',r'T^2[1+\sqrt{1+h}(1+h/T)]/(8\pi)'),
 ('S',r'T[T+\sqrt{1+h}(T+\log(1+h))]/(8\pi)'),
 ('L',r'0.07959 T(T-u)'),('P',r'0.07958 T(T-u)'),
 ('G',r'T(T-u)(1+h)/(4\pi)'),
 ('C',r'2.00001[0.1571T+(a^2-a/3)/(2\pi)]+0.001'),
 ('K',r'1.415[v^2/(2\pi)+\ell/\pi]+0.71(1.32\ell+12u)/\pi+2.01T/(2\pi)+0.6'),
 ('B',r'T/\pi+2.01\ell/\pi+2(v^2-d^2)/\pi^2+3.1d/\pi+2'),
 ('D',r'0.2T+2(v+\log 10)/\pi+2[(v+\log 10-c)^2-d^2]/\pi^2+4.8u+5')]])
 a+=p(r'For W the loss ~E_W(T)~ is instead ~0.00060(2T^4+1)e^{-T/12}~. For a fixed start compare losses directly. A common decimal display can hide a difference many hundreds of places later.')
 a+=p(r'To compare with rational guarantees, write ~1/(1+\log(1-z)/T)=\sum_{j\ge0}c_jz^j~. Here ~c_0=1~ and ~Tc_j=\sum_{k=1}^j c_{j-k}/k~. The integral equals the sum of ~c_j(-h)^j/(j+1)~. At ~z=1/2~ the positive series sums to less than two, so its tail after the first ~n~ terms at the required argument is below ~2(2h)^n~. The code takes 125, 95 and 68 terms respectively. It bounds elementary functions on exact rationals by correctly rounded decimal evaluation with outward neighbors and bounds the circle constant using alternating series. Overlapping unresolved boxes raise an error. The underlying mathematics remains subject to the source assumptions of each submission.')
 a+=weaklabels(r)
 return r.more('Read the exact integral constants and their comparison rule',a)

def weaklabels(r):
 p=r.para;m=r.mathml
 a=p(r'Here are the weak-strip losses at the two large starts. Write ~A=2T^4~, ~q_c=e^{-cT}~, ~q=q_{1/12}~. Subtract each indicated quantity from ~M(T)~. These are specializations of the manuscripts’ decreasing errors before rounding. Their decimal guarantees can be weaker. We use the submitted splits at the smaller start.')
 rows=[
 ('W',r'(A+1)0.00060q'),
 ('W1',r'(A+1)0.000633q'),
 ('W2',r'2.00001T^4(0.0003202Tq/(T-89)+0.02T^2q_{0.2})'),
 ('W3',r'(A+2)0.000296Tq/(T-97)'),
 ('W4',r'(A+1)(0.000321Tq/(T-92)+0.008T^2q_{0.2})'),
 ('W5',r'2.001T^4(7.1Tq_{0.25}+0.02T^2q_{0.2}+11.1q_{0.15}+0.123q_{0.12}+0.0087q_{0.10}+0.00149q_{0.09}+0.00062q)'),
 ('W6',r'2.000001T^4(0.000322T/(T-94)+0.00001)q'),
 ('W7',r'2.001T^4(0.000114T/(T-84))q'),
 ('W8',r'(A+2)(0.000347Tq/(T-91)+0.02T^2q_{0.25})'),
 ('W9',r'(A+1)0.0003201Tq/(T-91)'),
 ('W10',r'(A+2)[(0.000321T/(T-91)+10^{-8})q+0.53(T/12+24)^2q_{0.18}]'),
 ('W11',r'(A+2)0.00060q'),
 ('W12',r'(A+1)0.00035Tq/(T-100)')]
 return a+r.table(['Label','Loss'],[[m('E_{'+k+'}'),m(v)]for k,v in rows])
