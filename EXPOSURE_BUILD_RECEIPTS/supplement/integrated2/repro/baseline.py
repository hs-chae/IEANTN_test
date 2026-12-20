"""Published profiles. Corollary 22 and Corollary 8 with Table 4. No dependence on outcomes."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analytic import *
def plain(T,k):
 z=F('0.84768363')
 low=max(F(isqrt(T*Q*Q),Q),F(2*k+3)/z)
 return F('9.2211')*(low+F(1,Q))**(2*k+3)*expneg(z*low)
def calc4(t,k):
 tab=[(96,'2.0538e-12'),(150,'1.8608e-12'),(410,'1.6581e-12'),(1450,'1.5786e-12'),(1800,'1.5726e-12'),(2000,'1.5701e-12'),(2100,'1.3254e-12'),(2200,'7.1013e-13'),(2300,'3.8078e-13'),(2400,'2.0436e-13'),(2500,'1.0977e-13'),(2600,'5.9004e-14'),(2700,'3.1743e-14'),(2800,'1.7095e-14'),(2900,'9.2127e-15'),(3000,'4.9698e-15'),(3100,'2.6833e-15'),(3200,'1.4502e-15'),(3300,'7.8459e-16'),(3400,'4.2495e-16'),(3500,'2.3044e-16'),(3600,'1.2511e-16'),(3700,'6.8015e-17'),(3800,'3.7027e-17'),(3900,'2.0187e-17'),(4000,'1.1024e-17'),(4100,'6.0301e-18'),(4200,'3.3046e-18'),(4300,'1.8146e-18'),(4400,'9.9846e-19'),(4500,'5.5065e-19'),(4600,'3.0441e-19'),(4700,'1.6903e-19'),(4800,'9.4404e-20'),(4900,'5.3026e-20'),(5000,'2.9949e-20')]
 if t<tab[0][0]:return plain(t,k)
 return max([F(r)*b**k for (a,r),(b,_)in zip(tab,tab[1:])if b>t]+[plain(5000,k)])
def show(x):
 return str(-(-x.numerator*10**10//x.denominator))+'e-10'
def references():
 return {str(t):dict(plain=show(plain(t,k)),combined=show(min(calc4(t,k),plain(t,k))))for t,k in [(1460,6),(3400,6),(156,7),(410,7),(37,9),(81,9)]}
if __name__=='__main__':print(json.dumps(references(),indent=1))
