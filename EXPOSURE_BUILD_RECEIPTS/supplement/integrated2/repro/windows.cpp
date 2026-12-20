// Independent referee calculation. Real endpoints with exact rational event positions.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
const U Q=1ULL<<40, B=1<<16;
vector<U> lg, primes;
U atanh2(U a,U b){
 U v=a*Q/b,u=v,s=0;
 for(int i=1;i<=35;i+=2){s+=v/i;v=(W(v)*u/Q)*u/Q;}
 return 2*s;
}
void setup(){
 for(U a=B;a<=2*B;++a)lg.push_back(atanh2(a-B,a+B));
 vector<bool>c(1<<21);
 for(U p=2;p<c.size();++p)if(!c[p]){
  primes.push_back(p);
  if(p*p<c.size())for(U x=p*p;x<c.size();x+=p)c[x]=true;
 }
}
U logfloor(U p){
 int k=63-__builtin_clzll(p);
 U a=(p*B)>>k,b=a<<k;
 return k*lg[B]+lg[a-B]+U(W((p*B)-b)*Q/b)-128;
}
struct Min{
 U v=0,x=1,m=0,r=0;
 bool better(const Min &b)const{
  if(!b.m)return m>0;
  if(!m)return false;
  auto a1=W(v)*b.x,b1=W(b.v)*x;
  return a1<b1 || (a1==b1 && x<b.x);
 }
 void add(const Min &z){if(z.better(*this))*this=z;}
 void emit()const{cout<<" "<<v<<" "<<x<<" "<<m<<" "<<r;}
};
struct Ans{
 Min c,d,e;
 U nc=0,nd=0;
 void two(const Min &z){
  if(z.better(d)){e=d;d=z;}else e.add(z);
 }
 void merge(const Ans &z){c.add(z.c);two(z.d);two(z.e);nc+=z.nc;nd+=z.nd;}
};
struct Event{U p,base;bool operator<(const Event& b)const{return p<b.p;}};
vector<Ans> calc(int j,U A,U Z){
 bool dense=j<=28;
 U d=U(j)*j*j,last=(Z*(d+11)-1)/d;
 // A and Z are even. List odd primes A+1,..,last.
 vector<uint8_t> c((last-A+1)/2);
 for(U p:primes){
  if(p==2)continue;
  if(p*p>last)break;
  U x=max((A/p+1)*p,p*p);
  if(!(x&1))x+=p;
  for(;x<=last;x+=2*p)c[(x-A)/2]=1;
 }
 vector<U> p;
 for(U i=0;i<c.size();i++)if(!c[i])p.push_back(A+2*i+1);
 vector<Event> pp;
 if(dense){
  for(U q:primes){
   if(q*q>last)break;
   for(U u=q*q;u<=last;u*=q)if(u>A)pp.push_back({u,q});
  }
  sort(pp.begin(),pp.end());
 }
 vector<Ans> ans(2);
 for(int i=0;i<2;++i){
  Ans& t=ans[i];
  U m=d+(i?11:4),l=0,h=0;
  // left limits at y prime and x=Z
  auto count=[&](U X){
   if(X<=A*m)return;
   while(l<h&&p[l]*m<X)++l;
   t.c.add({h-l,X,m,0});++t.nc;
  };
  for(;h<p.size()&&p[h]*d<Z*m;++h)count(p[h]*d);
  count(Z*m);
  if(!dense)continue;
  vector<pair<U,U>> z;z.reserve(h+pp.size());
  for(U r=0,s=0;r<h || (s<pp.size()&&pp[s].p*d<Z*m);){
   if(r<h && (s==pp.size()||p[r]<pp[s].p)){z.push_back({p[r],logfloor(p[r])});++r;}
   else{z.push_back({pp[s].p,logfloor(pp[s].base)});++s;}
  }
  U sum=0;l=0;
  auto weight=[&](U X,U b){
   if(X<=A*m)return;
   while(l<b && z[l].first*m<X){sum-=z[l].second;++l;}
   t.two({sum,X,m,b-l});++t.nd;
  };
  for(U r=0;r<z.size();++r){
   weight(z[r].first*d,r);
   sum+=z[r].second;
  }
  weight(Z*m,z.size());
 }
 return ans;
}
int main(int argc,char**argv){
 int f=argc==3?atoi(argv[1]):20,g=argc==3?atoi(argv[2]):38;
 if(f<20||g>38||g<=f)return 2;
 setup();
 for(int j=f;j<g;++j){
  U X=U(1)<<j,step=min(X,j<=28?U(1)<<22:U(1)<<24);
  Ans a[2];
  #pragma omp parallel for schedule(dynamic)
  for(U A=X;A<2*X;A+=step){
   auto v=calc(j,A,A+step);
   #pragma omp critical
   for(int i=0;i<2;++i)a[i].merge(v[i]);
  }
  for(int i=0;i<2;++i){
   cout<<j<<" "<<(i?11:4)<<" "<<a[i].nc<<" "<<a[i].nd;
   a[i].c.emit();a[i].d.emit();a[i].e.emit();cout<<endl;
  }
 }
}
