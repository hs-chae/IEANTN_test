// Reconstruct all possible future minima. Every decision uses integer bounds.
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
using I=int64_t; using J=__int128;
constexpr I stop=331318235738LL, width=8192, tiles=128;
constexpr I total=(stop+width*tiles-1)/(width*tiles);
constexpr I endpos=total*tiles*width, D=1LL<<52, E=12242053029736146LL, L=3121657384082679LL;
constexpr I H=1LL<<23,B=1000000000LL;
void need(bool ok){if(!ok){cerr<<"failed bound\n";exit(3);}}
vector<int> primes;
vector<I> counts(total*tiles+1);
struct Sieve{
 vector<uint8_t> v;
 void fill(I a,I n){
  need(a>=0 && a%2==0 && n%2==0 && a+n<=endpos);
  v.assign(n/2,1);
  if(!a)v[0]=0;
  for(I p:primes){
   if(p*p>=a+n)break;
   I j=max(p*p,((a+p-1)/p)*p);
   if(j%2==0)j+=p;
   for(I s=(j-a)/2;s<n/2;s+=p)v[s]=0;
  }
 }
};
void prepare(){
 need(endpos<332000000000LL && endpos<580000LL*580000);
 vector<bool> composite(580001);
 for(I p=3;p<=580000;p+=2)if(!composite[p]){
  primes.push_back(p);
  for(I j=p*p;j<=580000;j+=2*p)composite[j]=true;
 }
 #pragma omp parallel
 {
  Sieve s;
  #pragma omp for schedule(dynamic,4)
  for(I t=0;t<total;t++){
   s.fill(t*tiles*width,tiles*width);
   for(I j=0;j<tiles;j++){
    I w=t*tiles+j,c=(w==0);
    for(I i=j*width/2;i<(j+1)*width/2;i++)c+=s.v[i];
    counts[w+1]=c;
   }
  }
 }
 for(size_t i=1;i<counts.size();i++)counts[i]+=counts[i-1];
 need(counts.back()<14000000000LL);
 for(I i=1;i<total*tiles;i++)need(110*counts[i]>=(i+1)*width);
}
struct Cache{
 Sieve s;
 vector<int> ranks;
 I l=-1,u=-1;
 I below(I x){
  need(0<=x && x<endpos);
  if(x<l||x>=u){
   l=x/width*width;u=l+width;s.fill(l,width);
   ranks.resize(width+1);ranks[0]=0;
   for(I i=0;i<width;i++)ranks[i+1]=ranks[i]+(i%2?s.v[i/2]:l+i==2);
   need(counts[l/width]+ranks.back()==counts[u/width]);
  }
  return counts[l/width]+ranks[x-l];
 }
 bool isprime(I x){return below(x+1)>below(x);}
} A,C;
I lg(I n){
 int k=63-__builtin_clzll(n);
 I a=I(1)<<k,z=J(n-a)*D/(n+a),v=z,s=0;
 for(int j=1;j<=35;j+=2){
  s+=2*(v/j);v=J(v)*z/D;v=J(v)*z/D;
 }
 return k*L+s;
}
I divceil(J x,I d){need(x>=0 && x<J(1LL<<61)*d);return (x+d-1)/d;}
I scaled(I a,I b,I p,I q,bool upper){
 need(150<=a && a<=b && b<=stop && b<=a*2 && p<14000000000LL && q<=6000000000LL && p<=b && q<=b);
 I t=lg(a),h=lg(b)+256;
 // Bracket exp(1) x pi(x/e) - pi(x)^2 log x. Upper bounds are only used at a=b.
 need(!upper||a==b);
 J w=J(upper?E+1:E)*(upper?b:a)*q-J(p)*p*(upper?t:h);
 bool plus=(w>=0),roundup=(plus==upper);
 J z=plus?w:-w,m=roundup?a:b;
 I y=(z+(roundup?m*m-1:0))/(m*m);
 need(y>=0 && y<=120*D);
 I s=roundup?divceil(h,D/H):t/(D/H),g=H;
 need(s<=27*H);
 for(int j=0;j<5;j++)g=roundup?divceil(J(g)*s,H):J(g)*s/H;
 J v=J(y)*g;
 // Split the final rescaling to avoid multiplying an unshifted 107-bit product by B.
 I r=roundup?divceil(v,D/64):v/(D/64);
 I out=roundup?divceil(J(r)*B,H*64):J(r)*B/(H*64);
 return plus?out:-out;
}
I cap=B,visits=0,leaves=0,printed=0;
I loarg(I x){return J(x)*D/(E+1);}
I hiarg(I x){return J(x)*D/E;}
void descend(I a,I b,bool coarse){
 if(a>=b)return;
 visits++;
 I q=coarse?counts[(loarg(a)+1)/width]:C.below(loarg(a)+1);
 I p=coarse?counts[(b+width-1)/width]:A.below(b);
 if(b<=a*2 && scaled(a,b,p,q,false)>cap)return;
 if(a+1==b){
  leaves++;
  if(!A.isprime(a))return;
  I upper=scaled(a,a,p,C.below(hiarg(a)+1),true);
  cap=min(cap,upper);
  I next=a+1;
  while(next<stop && !A.isprime(next))next++;
  I j=loarg(a),k=hiarg(next);
  cout<<a<<" "<<p<<" "<<C.below(j+1)<<" "<<next;
  for(I t=j+1;t<=k;t++)if(C.isprime(t))cout<<" "<<t;
  cout<<"\n";
  printed++;return;
 }
 I m=(a+b)/2;
 descend(m,b,false);descend(a,m,false);
}
int main(){
 prepare();
 for(I a=150;a<width;a++)need(110*A.below(a+1)>=a+1);
 for(I k=(stop-1)/width;k>=0;k--)descend(max<I>(150,k*width),min(stop,(k+1)*width),true);
 need(A.below(stop)==13001277871 && C.below(121885167414LL)==4978637262LL);
 cerr<<visits<<" "<<leaves<<" "<<printed<<" "<<cap<<"\n";
 need(bool(cout));
}
