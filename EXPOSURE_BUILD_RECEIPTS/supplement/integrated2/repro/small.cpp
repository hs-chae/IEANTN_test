// Different representation for the three critical bands. One integer cell at a time.
// Argument free, deterministic single-thread cross-check. Input ceiling exceeds y by > 1.
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using I=int64_t;
using W=__int128_t;
const I Q=I(1)<<45;
const int N=34000000;
void check(bool p){if(!p)std::abort();}
// Enclose log p by binary range reduction and 26 odd terms. Floors throughout.
I series(I a,I b){
 I t=a*Q/b,v=t,s=0;
 for(int i=1;i<52;i+=2){
  s+=v/i;v=W(v)*t/Q;v=W(v)*t/Q;
 }
 return 2*s;
}
I loglow(I p){
 int q=1,r=0;
 while(2*q<=p)q*=2,++r;
 static I L=series(1,3);
 // Scale through 128-bit arithmetic by cancelling the large denominator separately.
 I t=W(p-q)*Q/(p+q),s=0,v=t;
 for(int i=1;i<52;i+=2){s+=v/i;v=W(v)*t/Q;v=W(v)*t/Q;}
 return r*L+2*s;
}
int main(){
 // Zero means a non-power. Every prime labels itself, every higher power gets its base.
 std::vector<unsigned> b(N,1);b[0]=b[1]=0;
 for(I p=2;p<N;++p)if(b[p]==1){
  for(I r=p*p;r<N;r+=p)b[r]=0;
  b[p]=p;
 }
 for(I p=2;p*p<N;++p)if(b[p])
  for(I r=p*p;r<N;r*=p)b[r]=p;
 std::vector<I> cache(N);
 for(int n=2;n<N;++n)if(b[n]==unsigned(n))cache[n]=loglow(n);
 for(I j: {20,22,24})for(I l: {4,11})for(int mode:{0,1}){
  I d=j*j*j,m=d+l,z=I(2)<<j;
  I v=0,X=0,v2=0,X2=0,S=0,k=0;
  auto cost=[&](I i)->I{return mode?cache[b[i]]:b[i]==unsigned(i);};
  for(I n=I(1)<<j;n<z;++n){
   if(!k)k=n;
   else S-=cost(n);
   check(k>=n && n*m/d+2<N);
   for(;k<n*m/d;)S+=cost(++k);
   // Leftmost piece is worst. The first increase overwhelms a cell's denominator cost.
   I E=(n+1)*m;
   for(I r=k+1;r*d<E;++r)if(cost(r)){E=r*d;break;}
   check(E>n*m&&S>0&&S<(mode?W(n)*Q/2:n));
   if(!X||W(S)*X<W(v)*E){v2=v;X2=X;v=S;X=E;}
   else if(!X2||W(S)*X2<W(v2)*E){v2=S;X2=E;}
  }
  check(X2!=0);
  std::cout<<j<<' '<<l<<' '<<mode<<' '<<v<<' '<<X<<' '<<v2<<' '<<X2<<'\n';
 }
 return 0;
}
