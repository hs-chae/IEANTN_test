from pathlib import Path
import hashlib,json,math,resource,time,sys,platform
from flint import arb,ctx
if len(sys.argv) != 2:raise ValueError('exactly one fresh output directory required')
D=Path(sys.argv[1])
if D.exists():raise ValueError('Fresh independent counter evidence required')
D.mkdir();start=time.monotonic();ctx.prec=512

def need(value,message):
 if not value:raise ValueError(message)

# Independent odd-only segmented sieve. The base primes use trial division;
# the root comparison used one full bytearray sieve. No root prime data is read.
N=10000000;base=[]
for n in range(2,math.isqrt(N)+1):
 if all(n%p for p in base if p*p<=n):base.append(n)
primes=[2]
for lo in range(3,N+1,131072):
 hi=min(lo+131072,N+1);length=(hi-lo+1)//2;flags=bytearray(b'\x01')*length
 for p in base:
  if p==2:continue
  first=max(p*p,((lo+p-1)//p)*p)
  if first%2==0:first+=p
  if first>=hi:continue
  offset=(first-lo)//2;count=(length-1-offset)//p+1
  flags[offset::p]=b'\x00'*count
 primes.extend(lo+2*i for i,v in enumerate(flags) if v and lo+2*i<hi)
need(len(primes)==664579,'Independent exact prime count mismatch')
need(primes[-1]==9999991,'Last prime mismatch')
# Hash the independently regenerated complete canonical indicator as well as
# a different odd-segment representation. This hash can be compared to the root.
indicator=bytearray(N+1)
for p in primes:indicator[p]=1
indicator_sha=hashlib.sha256(indicator).hexdigest()
theta=sum((arb(p).log() for p in primes),arb(0))
a=10000000;b=10000001;x=a;C=arb(2);c=arb(0);L=arb(a).log();s=arb(a).sqrt()
# Use Ei(log a), not the root's direct principal-value li entry point.
li=L.ei();A=arb(len(primes))-li+(a-theta)/L
ra=(a-theta)/s;rb=(b-theta)/arb(b).sqrt();lhs=(li-len(primes))/(s/L)
rhs=ra+(2*C/L)*(1+5/L)+A*L/s;violation=lhs-rhs
checks={'N_and_b_factorization':b==11*909091,'theta_positive':theta>0,'theta_deficit_at_a_positive':ra>0,'theta_deficit_at_b_below2':rb<2,'domain_12_lt_a_lt_b':12<a<b,'domain_b_gt_1e7':b>10**7,'x_is_in_closed_target':max(a,10**7)<=x<=b,'c_le0_leC':c<=0 and C>=0,'A_negative':A<0,'strict_upper_violated':violation>arb('0.0858'),'theta_wide_lower':theta>arb('9995179.3178'),'theta_wide_upper':theta<arb('9995179.3179'),'lhs_wide_lower':lhs>arb('1.7299'),'rhs_wide_upper':rhs<arb('1.6442')}
for key,value in checks.items():need(value,'Directed independent check failed: '+key)
receipt={'status':'INDEPENDENT_DIRECTED_COUNTER_TO_ACTUAL_GENERAL_LEMMA3_NOT_LEAN_NOT_PV','checker':'frontier_pnt','parameters':{'a':a,'b':b,'x':x,'c':0,'C':2,'Arb_bits':512,'segment_odd_slots':65536},'independent_method':'Odd-only segmented Eratosthenes with trial-division-generated base primes; no root prime list/data read. Ei(log a) is used rather than direct li entry point. Same Arb backend, not backend-independent.','prime_count':len(primes),'prime_flags_sha256':indicator_sha,'theta_interval':str(theta),'li_principal_value_via_Ei_interval':str(li),'A_interval':str(A),'normalized_theta_at_a':str(ra),'normalized_theta_at_b':str(rb),'printed_LHS':str(lhs),'printed_upper_RHS':str(rhs),'strict_violation':str(violation),'checks':checks,'all_real_premise_proof':'There is no integer strictly between a and b, and b=11*909091 is composite, so theta(t)=theta(a) on the CLOSED[a,b]. With theta(a)>0, rprime(t)=(t+theta(a))/(2*t^(3/2))>0. Checked endpoints therefore imply0<=r(t)<2 throughout[a,b].','exact_primary_locator':'Buthe Math.Comp87(2018) Lemma3 printed2007/PDF17; Adefinition and both signed +A bounds, target[x=max(a,1e7),b] inclusive; proofEq6.17 PDF18.','primary_pdf_sha256':'1f9550ddc62fd86507d532836513b653b50f438acc554e0f27197ad269c4c189','proof_boundary':'Native exact prime enumeration+directed Arb+written monotonicity/source proof; NOTLean,NOTsource-firstPV,NOTnewverifiednetworkfact.','does_not_refute_final_Theorem2_pi_bound':True,'root_result_previously_seen_for_comparison':True,'root_prime_list_or_flags_imported':False,'independence_is_blinded':False,'seconds':time.monotonic()-start,'peak_self_RSS_KiB':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'Python':sys.version,'platform':platform.platform()}
(D/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt['status'],receipt['seconds'],indicator_sha,str(violation))
