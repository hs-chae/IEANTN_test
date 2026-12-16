// Build a prime-counting grid on the half-open ranges [A,B), via an elementary sieve.
// Each byte represents 30 naturals, with eight bits for the reduced residues.
// Outside of the zero page, a set bit is equivalent to primality after striking.
// At page zero, strike 1, add 2,3,5 to the count of the first bin.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <cstring>
#include <vector>
#include <string>
#include <stdexcept>
#include <numeric>
#include <omp.h>
using U=std::uint64_t;
using W=std::uint32_t;
using Byte=unsigned char;
constexpr W S=1U<<23;
constexpr U unit=30ULL*S;
constexpr W pages=120000, limit=5600000;
static_assert(U(limit)*limit>unit*pages && S>limit && sizeof(U)==8);
constexpr int r[]={1,7,11,13,17,19,23,29};
constexpr W period=7*11*13*17;
std::array<Byte,period> init;
std::array<Byte,30> mask;
std::vector<W> primes;
void prep(){
 std::vector<bool> comp(limit+1);
 for(W p=2;p<=limit;p++)if(!comp[p]){
  if(p>17)primes.push_back(p);
  for(U j=U(p)*p;j<=limit;j+=p)comp[j]=true;
 }
 for(int j=0;j<8;j++)mask[r[j]]=255-(1<<j);
 for(W b=0;b<period;b++){
  init[b]=255;
  for(int j=0;j<8;j++)for(auto h:{7,11,13,17})
   if((30*b+r[j])%h==0)init[b]&=mask[r[j]];
 }
}
W width(W i){
 W w=64;
 while(w<65536 && U(w)*4<i*1ULL)w*=2;
 return w;
}
struct Strike{W p,j;Byte m;};
struct Thread{
 std::vector<U> a=std::vector<U>(S/8);
 std::vector<Strike> small,med;
 std::vector<W> data;
 U page(W t,FILE* out){
  U b=t*unit;
  auto z=reinterpret_cast<Byte*>(a.data());
  small.clear();med.clear();
  for(W i=0;i<S;){
   W off=(U(S)*t+i)%period;
   W n=std::min(S-i,period-off);std::memcpy(z+i,init.data()+off,n);i+=n;
  }
  if(!t)z[0]=Byte((z[0]&254)|30); // restore 7,11,13,17
  auto run=[&](std::vector<Strike>& set,W size){
   for(W e=size;e<=S;e+=size)for(auto& s:set){
    W j=s.j;
    for(;j<e;j+=s.p)z[j]&=s.m;
    s.j=j;
   }
  };
  bool done=false;
  for(W p:primes){
   if(U(p)*p>=b+unit)break;
   if(p>70000&&!done){
    run(small,1<<15);run(med,1<<19);done=true;
   }
   U q=std::max<U>(p,(b+p-1)/p);
   U base=q-q%30;
   for(int h:r){
    U k=base+h+(base+h<q?30:0);
    U v=k*p;
    W j=(v-b)/30;
    Byte m=mask[v%30];
    if(p>70000){
     for(;j<S;j+=p)z[j]&=m;
    }else (p<=3000?small:med).push_back({p,j,m});
   }
  }
  if(!done){run(small,1<<15);run(med,1<<19);}
  W w=width(t);
  data.resize(S/w);
  for(W i=0;i<S;i+=w){
   W cnt=0;
   for(W j=i/8;j<(i+w)/8;j++)cnt+=__builtin_popcountll(a[j]);
   data[i/w]=cnt;
  }
  if(t==0)data[0]+=3;
  if(std::fwrite(data.data(),sizeof(W),data.size(),out)!=data.size())std::abort();
  return std::accumulate(data.begin(),data.end(),U(0));
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]);
 if(lo<0||lo>=hi||hi>int(pages))return 2;
 prep();
 #pragma omp parallel
 {
  Thread job;
  #pragma omp for schedule(dynamic)
  for(int j=lo;j<hi;j+=128){
   int end=std::min(hi,j+128);
   std::string s=std::string(argv[3])+"/"+std::to_string(j)+".bin";
   FILE* out=std::fopen((s+".tmp").c_str(),"wb");
   if(!out)std::abort();
   U cnt=0;
   for(int i=j;i<end;i++)cnt+=job.page(i,out);
   if(std::fclose(out)||std::rename((s+".tmp").c_str(),s.c_str()))std::abort();
   std::printf("%d %d %llu\n",j,end,(unsigned long long)cnt);std::fflush(stdout);
  }
 }
}

