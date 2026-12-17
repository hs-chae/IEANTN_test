// Challenge the unit ray only. Consume regenerated little-endian count files.
// All real comparisons use outward, unsigned 58-fractional-bit arithmetic.
#include <algorithm>
#include <array>
#include <stdexcept>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <iostream>
using u=uint64_t;
using big=__uint128_t;
constexpr u S=u(1)<<58, N=u(1)<<15;
constexpr u lo=331318235738,A=u(1)<<38,B=u(1)<<41,C=10*B;
void need(bool ok){if(!ok)throw std::runtime_error("unit check failed");}
u ceilq(big a,u b){return (a+b-1)/b;}
u high(u a,u b){return (big(a)*b+S-1)>>58;}
u low(u a,u b){return big(a)*b>>58;}
struct iv{u l,h;};
iv logratio(u a,u b,int count){
 // log(a/b), z=(a-b)/(a+b). count=22 if z<=1/3; 2 if z<=1/65536.
 u l=big(a-b)*S/(a+b),h=ceilq(big(a-b)*S,a+b);
 u L=0,H=0,x=l,y=h;
 for(int j=0;j<count;j++){
  u d=2*j+1; L+=x/d; H+=(y+d-1)/d;
  if(j+1<count){x=low(x,low(l,l));y=high(y,high(h,h));}
 }
 return {2*L,2*H+1};
}
std::array<iv,N+1> logs;
std::vector<u> prefix(1,0),primes;
iv logx(u x){
 u k=63-__builtin_clzll(x), j=x>>(k-15);
 auto a=logs[N],b=logs[j-N],c=logratio(x,j<<(k-15),2);
 return {k*a.l+b.l+c.l,k*a.h+b.h+c.h};
}
u indexOf(u x){return x<A?x/512:x<B?A/512+(x-A)/4096:A/512+(B-A)/4096+(x-B)/32768;}
u width(u x){return x<A?512:x<B?4096:32768;}
u floorQ(u x){return big(x)*1000000000000000000ULL/2718281828459045236ULL;}
bool sufficient(u a,u b,u p,u q){
 auto t=logx(a);
 // e*q/a > t*(p/a)^2 + (b/a)^2 / t^5 suffices for Y>1.
 u lhs=big(q)*2718281828459045235ULL/a;
 lhs=big(lhs)*S/1000000000000000000ULL;
 u z=ceilq(big(p)*S,a);
 u s=ceilq(big(b)*S,a);
 u cost=high(s,s);
 for(int i=0;i<5;i++)cost=ceilq(big(cost)*S,t.l);
 return lhs>high(t.h,high(z,z))+cost;
}
std::vector<u> partial(u a,u b){
 need(a>5000000 && b>=a && b-a<=100000);
 std::vector<u> v(b-a+1,1);
 for(u p:primes){
  if(p*p>b)break;
  for(u j=p-a%p;j<=b-a;j+=p)v[j]=0;
 }
 v[0]=prefix[indexOf(a)];
 for(u i=1;i<v.size();i++)v[i]+=v[i-1];
 return v;
}
void load(const char* name,u a,u b,u expected){
 auto f=std::fopen(name,"rb");need(f);
 u m=indexOf(b)-indexOf(a),before=prefix.back();
 std::vector<uint16_t> buf(1<<18);
 while(m){
  u k=std::min(u(buf.size()),m);need(std::fread(buf.data(),2,k,f)==k);
  for(u i=0;i<k;i++){need(buf[i]<=width(a)/2);prefix.push_back(prefix.back()+buf[i]);}
  m-=k;
 }
 need(std::fgetc(f)==EOF && !std::ferror(f) && !std::fclose(f));
 need(prefix.back()-before==expected);
}
int main(){
 for(u i=0;i<=N;i++)logs[i]=logratio(N+i,N,22);
 std::vector<bool>s(5000001,true);
 for(u i=2;i<s.size();i++)if(s[i]){
  primes.push_back(i);
  for(u j=i*i;j<s.size();j+=i)s[j]=false;
 }
 prefix.reserve(indexOf(C)+1);
 load("a",0,A,10866266172ULL);load("b",A,B,69450305264ULL);
 load("c",B,6*B,371942792193ULL);load("d",6*B,C,288517969802ULL);
 need(prefix.size()==indexOf(C)+1);
 u cells=0,refine=0,units=0,bad=0;
 for(u start:{lo-lo%4096,B}){
  u step=width(start),end=start<B?B:C;
  #pragma omp parallel for reduction(+:cells,refine,units,bad) schedule(dynamic,16384)
  for(u a=start;a<end;a+=step){
   u b=a+step,q=floorQ(a);cells++;
   if(sufficient(a,b,prefix[indexOf(b)],prefix[indexOf(q)]))continue;
   refine++;u z=q-q%width(q);
   auto p=partial(a,b),v=partial(z,floorQ(b));
   for(u j=std::max(a,lo);j<b;j++){
    units++;if(!sufficient(j,j+1,p[j-a],v[floorQ(j)-z]))bad++;
   }
  }
 }
 std::cout<<lo<<" "<<C<<" "<<cells<<" "<<refine<<" "<<units<<" "<<bad<<std::endl;
 need(!bad && cells==indexOf(C)-indexOf(lo));
}
