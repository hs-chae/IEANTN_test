#include<bits/stdc++.h>
using namespace std;
using L=long long;
const L A=1LL<<38,B=1LL<<41,C=10*B;
vector<L> h(1);
int width(L x){return x<A?512:x<B?4096:32768;}
L idx(L x){return x<A?x/512:x<B?A/512+(x-A)/4096:A/512+(B-A)/4096+(x-B)/32768;}
L divE(L x){return (__int128)x*1000000000000000000LL/2718281828459045236LL;}
vector<int>P;
vector<L> seg(L a,L b){
 vector<L> v(b-a+1,1);
 for(L p:P) {
  if(p*p>b)break;
  for(L i=(a/p+1)*p;i<=b;i+=p)v[i-a]=0;
 }
 v[0]=h[idx(a)];
 for(int i=1;i<v.size();i++)v[i]+=v[i-1];
 return v;
}
bool pass(L a,L b,L p,L q,int k){
 int r=63-__builtin_clzll(a);
 double z=(a-(1LL<<r))/double(a+(1LL<<r)),s=0;
 for(int i=33;i>=1;i-=2)s=s*z*z+1./i;
 double t=r*.6931471805599453+2*z*s;
 return 2.718281828459045*a*q>(1+1e-12)*(double(p)*p*t+k*double(b)*b/(t*t*t*t*t));
}
int main(){
 h.reserve(idx(C)+1);
 L x=0;
 for(char l='a';l<='d';l++){
  L y=l=='a'?A:l=='b'?B:l=='c'?6*B:C;
  vector<unsigned short> v(idx(y)-idx(x));
  FILE*f=fopen(string(1,l).c_str(),"rb");
  assert(f&&fread(v.data(),2,v.size(),f)==v.size());
  for(auto z:v)h.push_back(h.back()+z);
  x=y;
 }
 vector<bool>mark(5000001);
 for(int i=2;i<=5000000;i++)if(!mark[i]){
  P.push_back(i);
  for(int j=i+i;j<=5000000;j+=i)mark[j]=true;
 }
 int k=1;L steps=0;
 while(x>38000000000LL){
  L a=x-width(x-1),c=divE(a);
  if(!pass(a,x,h[idx(x)],h[idx(c)],k)){
   steps++; c-=c%width(c);
   auto u=seg(a,x),v=seg(c,divE(x));
   for(L i=x-1;i>=a;i--){
    L p=u[i-a],q=v[divE(i)-c];
    while(!pass(i,i+1,p,q,k)){
     cout<<steps<<" "<<k<<" "<<i<<" "<<p<<" "<<q<<" "<<divE(i)<<" "<<v[divE(i+1)-c]<<endl;
     if(--k<0)return 0;
    }
   }
  }
  x=a;
 }
}
