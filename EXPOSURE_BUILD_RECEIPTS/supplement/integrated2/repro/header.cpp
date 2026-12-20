// Supplemental verification against a separately built, all-integer segmented Eratosthenes sieve.
#include "primes.h"
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cstdlib>
int main() {
  for(uint64_t n:{3145728ULL,6000000ULL,12000000ULL,16777215ULL,1074790400ULL}){
    const uint64_t r=isqrt_u64(n); if(r>n||r*r>n||(r+1)*(r+1)<=n)return 4;
    uint32_t *out=nullptr;
    uint64_t count=0,seen=0;
    if(!primes_upto(n,&out,&count))return 1;
    std::vector<uint64_t> base;
    for(uint64_t t=2;t*t<=n;++t){
      bool prime=true;
      for(auto p:base){if(p*p>t)break;if(t%p==0){prime=false;break;}}
      if(prime)base.push_back(t);
    }
    for(uint64_t a=3;a<=n;){
      uint64_t b=std::min(n+1,a+1048576);
      std::vector<char> mark(b-a);
      for(auto p:base){
        for(auto k=std::max(p*p,((a+p-1)/p)*p);k<b;k+=p)mark[k-a]=1;
      }
      for(auto k=a;k<b;++k)if(!mark[k-a]){
        if(seen>=count||out[seen]!=k)return 2;
        ++seen;
      }
      a=b;
    }
    if(seen!=count)return 3;
    std::printf("%llu %llu %u\n",(unsigned long long)n,(unsigned long long)seen,out[count-1]);
    std::free(out);
  }
}
