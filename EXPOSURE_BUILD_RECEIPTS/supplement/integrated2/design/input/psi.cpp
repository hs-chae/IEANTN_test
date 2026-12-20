#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
using I=__int128;
const int M=1<<26;
const I Q=I(1)<<48;
I series(I a,I b){
 I u=(a*Q)/b,v=u,s=0;
 for(int i=1;i<=39;i+=2){s+=v/i;v=v*u/Q;v=v*u/Q;}
 return s*2;
}
int main(){
 vector<int>base(M);
 for(int p=2;p<M;p++)if(base[p]==0){
   for(long long j=p;j<M;j+=p)base[j]=-1;
   for(long long j=p;j<M;j*=p)base[j]=p;
 }
 I L=series(1,3),s=0,d=0,e=0;
 for(int n=2;n<M;++n){
  if(int p=base[n];p>0){
   int k=31-__builtin_clz((unsigned)p),a=1<<k;
   s+=k*L+series(p-a,p+a); d+=27*512;
  }
  if(n<(1<<20))continue;
  e=max({e,s+d-I(n)*Q,I(n+1)*Q-s});
  if((n&(n+1))==0){
   cout<<30-__builtin_clz((unsigned)(n+1))<<' '<<(long long)((e+Q-1)/Q)<<'\n';
   e=0;
  }
 }
}
