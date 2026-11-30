/* Copyright (c) 2026 IEANTN contributors. Apache-2.0.
   Replacement finite theta program; formal completion recorded separately.
   Arithmetic/log and prime-power helpers reused unchanged from RHFrontier. */
#include <stdint.h>
#include <stdio.h>
uint64_t anchor_atanh_lower(uint64_t z) {
  uint64_t term = z;
  uint64_t total = 0ULL;
  uint64_t j = 0ULL;
  while (j < 14ULL) {
    total = (total + (term / ((2ULL * j) + 1ULL)));
    term = ((term * z) / 1000000000ULL);
    term = ((term * z) / 1000000000ULL);
    j = (j + 1ULL);
  }
  return (2ULL * total);
}
uint64_t anchor_log_lower(uint64_t n) {
  uint64_t power = 1ULL;
  uint64_t exponent = 0ULL;
  while ((2ULL * power) <= n) {
    power = (2ULL * power);
    exponent = (exponent + 1ULL);
  }
  uint64_t z = ((1000000000ULL * (n - power)) / (n + power));
  return ((exponent * anchor_atanh_lower(333333333ULL)) + anchor_atanh_lower(z));
}
uint64_t psi_prime_power_base(uint64_t n) {
  if (n < 2ULL) { return 0ULL; }
  uint64_t p = 2ULL;
  while (p <= (n / p)) {
    if ((n % p) == 0ULL) {
      while ((n % p) == 0ULL) { n = (n / p); }
      if (n == 1ULL) { return p; }
      return 0ULL;
    }
    p = (p + 1ULL);
  }
  return n;
}

#include <stdlib.h>

/* Diagnostic replacement algorithm only. Not a formal numerical premise. */
int main(void) {
  const uint64_t cutoff=10000000ULL, start=12000ULL, S=1000000000ULL;
  unsigned char *comp=calloc((size_t)cutoff+1,1);
  if (!comp) { puts("ALLOCATION_FAILED"); return 2; }
  comp[0]=comp[1]=1;
  for(uint64_t d=2;d<=cutoff/d;++d) if(!comp[d])
    for(uint64_t k=d*d;k<=cutoff;k+=d) comp[k]=1;
  uint64_t lower=0,upper=0,terms=0,blocks=0,minlen=1024,maxlen=0;
  for(uint64_t q=2;q<=start;++q)if(!comp[q]){
    uint64_t w=anchor_log_lower(q);lower+=w;upper+=w+896;terms++;
  }
  FILE *f=fopen("blocks.csv","w");
  if (!f) {free(comp);puts("OUTPUT_OPEN_FAILED");return 2;}
  fprintf(f,"a,b,lower_a,upper_a,count,moment,lower_b,upper_b\n");
  for(uint64_t a=start;a<cutoff;){
    uint64_t len=cutoff-a<1024?cutoff-a:1024;
    for(;;){
      uint64_t z=a+len;
      uint64_t def=z*S>lower?z*S-lower:0, units=(def+9999)/10000;
      int right_ok=units<=1000000000ULL && units*units<=195000ULL*195000ULL*z;
      uint64_t K=0,P=0;
      for(uint64_t q=a+1;q<=z;++q)if(!comp[q]){K++;P+=q;}
      uint64_t A=anchor_log_lower(a),B=anchor_log_lower(z);
      if(B<A || P<K*a){fclose(f);free(comp);puts("BAD_UNSIGNED_PRECONDITION");return 1;}
      uint64_t delta=P-K*a;
      uint64_t nextlo=lower+K*A+delta*(B-A)/len;
      uint64_t nexthi=upper+K*(A+1536)+(delta*S+a-1)/a;
      uint64_t gap=a*S>=nexthi?a*S-nexthi:0, lu=gap/1000000;
      int left_ok=a*S>=nexthi && lu<=1000000000ULL && lu*lu>=2500ULL*z;
      if(right_ok && left_ok){
        fprintf(f,"%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu\n",
          (unsigned long long)a,(unsigned long long)z,(unsigned long long)lower,
          (unsigned long long)upper,(unsigned long long)K,(unsigned long long)P,
          (unsigned long long)nextlo,(unsigned long long)nexthi);
        if(len<minlen)minlen=len;if(len>maxlen)maxlen=len;
        a=z;lower=nextlo;upper=nexthi;terms+=K;blocks++;break;
      }
      if(len==1){
        fprintf(stderr,"DIAGNOSTIC_STALL a=%llu right=%d left=%d lower=%llu upper=%llu\n",
          (unsigned long long)a,right_ok,left_ok,(unsigned long long)lower,(unsigned long long)upper);
        fclose(f);free(comp);return 1;
      }
      len=(len+1)/2;
    }
  }
  fclose(f);free(comp);
  printf("DIAGNOSTIC_ONLY cutoff=%llu blocks=%llu minlen=%llu maxlen=%llu terms=%llu lower=%llu upper=%llu\n",
    (unsigned long long)cutoff,(unsigned long long)blocks,(unsigned long long)minlen,
    (unsigned long long)maxlen,(unsigned long long)terms,(unsigned long long)lower,(unsigned long long)upper);
  return 0;
}
