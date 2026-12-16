// Independent check of finite whole-real-interval Ramanujan bounds. Exact, lower-rounded.
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <string>
#include <stdexcept>
#include <vector>
#include <iostream>
#include <map>
using U=uint64_t;
using W=uint32_t;
using T=__uint128_t;
const U D=1ULL<<56, E=195872848475778346ULL, L2=49946518145322873ULL;
const U unit=30ULL<<23, N=331318235737ULL;
void ck(bool b){if(!b)throw std::runtime_error("bound, grid or arithmetic invariant");}
U narrow(T x){ck(x<=UINT64_MAX);return U(x);}
U up(T x,U y){return narrow(x/y+(x%y!=0));}
U loglo(U a){
 int k=63-__builtin_clzll(a);
 U d=1ULL<<k;
 U z=(T(a-d)*D)/(a+d),y=(T(z)*z)/D;
 U s=0,u=z;
 for(int j=1;j<=35;j+=2){s+=2*u/j;u=T(u)*y/D;}
 return k*L2+s;
}
// Result in units of 10^-12. Negative lower estimates can just be returned as zero.
U floorY(U a,U b,U p,U q){
 ck(a>=N&&b>a&&b<=unit*184320&&p<b/16&&q<a/32);
 const U L=loglo(a);
 const U M=1<<20;
 const T u=(T(q)*a/M)*E,v=((T(p)*p+M-1)/M)*(L+300);
 if(u<=v)return 0;
 T y=(u-v)/((T(b)*b+M-1)/M);
 U l=L>>20;
 T g=l; // 36 fractional bits
 for(int j=1;j<5;j++)g=g*l>>36;
 ck(g<(T(1)<<62));
 // Avoid overflowing in the final conversion. Cap at 16.
 ck(y<(T(1)<<59));
 T w=std::min<T>(y*g,T(16)<<92);
 return U(((w>>32)*1000000000000ULL)>>60);
}
struct Page{U lower,base;W step;std::vector<W> counts;};
std::vector<Page> grid;
U load(int h,const std::string& path){
 U c=0;
 FILE* f=nullptr;
 grid.reserve(h);
 for(int t=0;t<h;t++){
  if(t%128==0){
   std::string name=path+"/"+std::to_string(t)+".bin";
   f=std::fopen(name.c_str(),"rb");ck(f!=nullptr);
  }
  W w=64;while(w<65536&&4*w<W(t))w*=2;
  W num=(1<<23)/w;
  Page g{U(t)*unit,c,w*30,std::vector<W>(num+1)};
  ck(std::fread(g.counts.data()+1,sizeof(W),num,f)==num);
  if(t%128==127||t+1==h)ck(std::fgetc(f)==EOF&&!std::ferror(f)&&!std::fclose(f));
  for(W i=1;i<=num;i++){
   ck(g.counts[i]<=8*w+3);g.counts[i]+=g.counts[i-1];
  }
  c+=g.counts.back();grid.push_back(std::move(g));
 }
 return c;
}
// Number of primes strictly below a bin edge.
U quick(U x){
 const auto& g=grid.at(x/unit);
 return g.base+g.counts.at((x-g.lower)/g.step);
}
std::vector<W> primes;
void mkprimes(){
 std::vector<bool> v(6900001);
 for(W i=2;i<v.size();i++)if(!v[i]){
  primes.push_back(i);
  for(U j=U(i)*i;j<v.size();j+=i)v[j]=true;
 }
}
struct Exact{
 U start=0,last=0,seed=0;
 std::vector<W> rank;
 U below(U x){
  if(x<start||x>=last){
   const auto& g=grid.at(x/unit);
   const U step=std::max<U>(g.step,30ULL<<16);
   ck(step%g.step==0&&unit%step==0);
   start=x/step*step;last=start+step;seed=quick(start);ck(start>1);
   std::vector<bool> s(step);rank.resize(step+1);
   for(W p:primes){
    if(U(p)*p>=last)break;
    for(U j=std::max<U>(U(p)*p,((start+p-1)/p)*p);j<last;j+=p)s[j-start]=true;
   }
   for(U i=0;i<step;i++)rank[i+1]=rank[i]+!s[i];
   for(U y=start;y<last;y+=g.step)ck(seed+rank[y-start]==quick(y));
   if(last<grid.size()*unit)ck(seed+rank.back()==quick(last));
  }
  return seed+rank[x-start];
 }
};

constexpr U H=1000000000000ULL,end=unit*184320;
U cap=414*H/100,visits=0,emitted=0;
Exact A,B;
U zupper(U a,U p,U q){
 const U l=loglo(a),m=1<<20;
 const T u=((T(q)*a+m-1)/m)*(E+1),v=T(p)*p/m*l;
 if(u<=v)return 0;
 T y=(u-v)/(T(a)*a/m)+1;
 U t=up(l+300,1<<20);
 T g=t;
 for(int j=1;j<5;j++)g=(g*t>>36)+1;
 ck(g<(T(1)<<62)&&y<(T(1)<<59));
 T w=std::min<T>(y*g,T(16)<<92);
 U f=up(((w>>32)+1)*H,1ULL<<60);
 if(f<=H)return 0;
 if(f>=2*H)return 32*H;
 return up(T(f-H)*(l+300),D);
}
bool skip(U a,U b,U p,U q){
 U f=floorY(a,b,p,q);
 return f>H&&T(f-H)*loglo(a)>T(cap)*D;
}
void descend(U a,U b){
 visits++;
 U q=B.below(narrow(T(a)*D/(E+1))+1);
 U p=A.below(b);
 if(skip(a,b,p,q))return;
 if(b>a+1){U m=(a+b)/2;descend(m,b);descend(a,m);return;}
 if(a!=N&&A.below(a)==p)return;
 if(a!=N){
  U v=zupper(a,p,B.below(narrow(T(a)*D/E)+1));
  ck(v>0);cap=std::min(v,cap);
 }
 U stop=a+1;
 while(stop+1<end&&A.below(stop+1)==p)stop++;
 ck(stop+1<end);
 std::cout<<a<<" "<<p<<" "<<q<<" "<<stop;
 for(U j=narrow(T(a)*D/(E+1))+1;j<=narrow(T(stop)*D/E);j++)
  if(B.below(j+1)>B.below(j))std::cout<<" "<<j;
 std::cout<<"\n";emitted++;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 std::cerr<<load(184320,argv[1])<<"\n";mkprimes();
 for(int t=184319;t>=0;t--){
  const auto& g=grid.at(t);
  if(g.lower+unit<=N)break;
  for(W j=g.counts.size()-1;j>0;j--){
   U a=g.lower+U(j-1)*g.step,b=a+g.step;
   if(b<=N)break;
   a=std::max(a,N);
   ck(110*(g.base+g.counts[j-1])>=b);
   U q=quick(narrow((T(a)*D)/(E+1))+1),p=g.base+g.counts[j];
   if(!skip(a,b,p,q))descend(a,b);
  }
 }
 std::cerr<<visits<<" "<<emitted<<" "<<cap<<"\n";
 ck(bool(std::cout));
}
