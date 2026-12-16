#include "directed.h"
#include <boost/multiprecision/cpp_int.hpp>
using Big=boost::multiprecision::cpp_int;
struct Node{int p;Z v,x,y,h;};
int n,k;
Big L=1,D=1;
Z S=0,X=0,Y=0;
vector<Node> low,high;
vector<int> small;
vector<Z> powers(65536,1);
vector<bool> used(65536,false);
Z sig(Z v,int p){return guard((W(p)*v-1)/(p-1));}
void prepare(){
 for(int p=2;p<65536;p++)if(prime(p)){
  Z u=1;
  while(u*p<=n)u*=p;
  L*=u;D*=sig(u,p);
  vector<Node> choices;
  for(Z v=1;;v=guard(W(v)*p)){
   Z x=v==u?0:lg(v)-lg(u)-2;
   Z y=v==u?0:lg(sig(v,p))-lg(sig(u,p))+2;
   Z h=guard(W(k)*y-W(k+1)*x);
   // Later ratios decrease and have log <= k/v - log p.
   if(v>u && h< -10*Q && W(v)*lg(p)>W(Q)*k)break;
   choices.push_back({p,v,x,y,h});
  }
  auto opt=*max_element(choices.begin(),choices.end(),[](auto a,auto b){return a.h<b.h;});
  S=guard(W(S)+opt.h);powers[p]=opt.v;
  if(p<=n){small.push_back(p);X=guard(W(X)+opt.x);Y=guard(W(Y)+opt.y);}
  else need(opt.v==1);
  for(Node d:choices)if(d.v!=opt.v){
   d.x=guard(W(d.x)-opt.x);d.y=guard(W(d.y)-opt.y);
   d.h=guard(W(d.h)-opt.h);need(d.h<=0);
   if(d.h> -10*Q)(p<=n?low:high).push_back(d);
  }
 }
 need(k>0 && k<=6000 && S>0 && S<10*Q);
 need(W(65536)*(lg(65536)-10*Q)>W(Q)*k);
 for(auto row:{&high,&low})
  sort(row->begin(),row->end(),[](Node a,Node b){return tie(a.h,a.p,a.v)>tie(b.h,b.p,b.v);});
}
struct Edge{Z x,y;int previous,move;};
vector<Edge> tree;
struct Key{Z x;int leaf;};
vector<Key> sorted;
void outer(int first,Z x,Z y,Z h,int prev,int act){
 need(tree.size()<100000000 && x>=0);
 int ix=tree.size();tree.push_back({x,y,prev,act});
 sorted.push_back({x,ix});
 for(int i=first;i<int(high.size());++i){
  const auto& d=high[i];if(h+d.h<=0)break;
  if(used[d.p])continue;
  used[d.p]=true;
  outer(i+1,guard(W(x)+d.x),guard(W(y)+d.y),h+d.h,ix,i);
  used[d.p]=false;
 }
}
Z hits=0,visited=0;
void confirm(int ix){
 Big m=1,s=1;
 for(int p:small){Z v=powers[p];m*=v;s*=sig(v,p);}
 while(ix!=0){
  auto d=high[tree[ix].move];
  m*=d.v;s*=sig(d.v,d.p);ix=tree[ix].previous;
 }
 if(m<L && s>D){
  Big a=(s-D)*n,b=D,g=boost::multiprecision::gcd(a,b),r=boost::multiprecision::gcd(m,L);
  cout<<a/g<<"/"<<b/g<<" "<<m/r<<"/"<<L/r<<"\n";
  ++hits;
 }
}
void inside(int first,Z x,Z y,Z h){
 ++visited;
 if(x<0){
  // For an improvement Xtotal<0, Ytotal>0, so -(k+1)Xtotal<h+1.
  Z min_x=-x-h/(k+1);
  auto it=lower_bound(sorted.begin(),sorted.end(),min_x,[](Key a,Z b){return a.x<b;});
  for(;it!=sorted.end() && it->x< -x;++it){
   if(W(y)+tree[it->leaf].y>0)confirm(it->leaf);
  }
 }
 for(int i=first;i<int(low.size());++i){
  const auto& d=low[i];if(h+d.h<=0)break;
  if(used[d.p])continue;
  Z prev=powers[d.p];powers[d.p]=d.v;used[d.p]=true;
  inside(i+1,guard(W(x)+d.x),guard(W(y)+d.y),h+d.h);
  used[d.p]=false;powers[d.p]=prev;
 }
}
int main(int argc,char**argv){
 need(argc==2);
 n=atoi(argv[1]);need(n==631 || n==641 || n==729);
 k=n==729?32*n/5:25*n/4;
 prepare();
 outer(0,0,0,S,-1,-1);
 sort(sorted.begin(),sorted.end(),[](auto a,auto b){return a.x<b.x;});
 inside(0,X,Y,S);
 need(bool(cout));
 cerr<<n<<" "<<k<<" "<<S<<" "<<visited<<" "<<tree.size()<<" "<<hits<<"\n";
}
