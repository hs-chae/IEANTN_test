#include <fstream>
#include <charconv>
#include <cstring>
#include "../million/directed.h"
#include <boost/multiprecision/cpp_int.hpp>
using Big=boost::multiprecision::cpp_int;
struct Node{int p;Z v,x,y,h;int id=0;};
int n,k;
Big L=1,D=1;
Z S=0,X=0,Y=0;
vector<Node> low,high;
vector<int> small;
vector<Z> powers(65536,1);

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
// Single insertions and deletions, in increasing order of x and of loss.
struct Menu{
 vector<Node> d;
 vector<Z> loss={0},weight={0};
 Z slope=1000000;
 void finish(){
  sort(d.begin(),d.end(),[](const Node& a,const Node& b){return a.x<b.x;});
  for(int i=0;i<(int)d.size();i++){
   auto a=d[i];
   loss.push_back(guard(W(loss.back())-a.h));
   weight.push_back(guard(W(weight.back())+a.x));
   if(i){
    auto b=d[i-1];need(a.x>b.x && a.h<=b.h);
    slope=min<Z>(slope,W(b.h-a.h)*1024/(a.x-b.x));
   }
  }
 }
 Z sum(const vector<Z>&v,int i,int r)const{return v[i+r]-v[i];}
 Z cost(int i,int r)const{return sum(loss,i,r);}
 Z mass(int i,int r)const{return sum(weight,i,r);}
 int size()const{return int(d.size());}
} plusM,minusM;
vector<Node> rest,book;
constexpr Z err=800;
using Tag=uint16_t;
struct Winner{Z upper;unsigned index;};
struct Job{array<int,3> moves{};int length=0;};
vector<Job> jobs;
void seed(Job job,Z budget){
 jobs.push_back(job);
 if(job.length==3)return;
 for(int i=job.length?job.moves[job.length-1]+1:0;i<(int)rest.size();i++){
  if(budget+rest[i].h<=0)break;
  bool ok=true;
  for(int j=0;j<job.length;j++)if(rest[job.moves[j]].p==rest[i].p)ok=false;
  if(!ok)continue;
  Job next=job;next.moves[next.length++]=i;seed(next,budget+rest[i].h);
 }
}
Big value(const Tag* first){
 Big m=1,s=1;
 for(int p:small){Z v=powers[p];m*=v;s*=sig(v,p);}
 int length=*first++;
 for(int i=0;i<length;i++){
  const Node &d=book[*first++];Z v=powers[d.p];
  m=m/v*d.v;s=s/sig(v,d.p)*sig(d.v,d.p);
 }
 if(m<L && s>D)return s;
 return 0;
}
struct Work{
 vector<Node> chosen;
 vector<Winner> scores;
 vector<Tag> tags;
 array<uint8_t,65536> used{};
 Z visited=0,exact=0;
 void emit(Z x,Z y){
  if(x>=0||y<=0)return;
  need(tags.size()<2000000000);
  unsigned index=tags.size();
  tags.push_back(chosen.size());
  for(const auto& d:chosen)tags.push_back(d.id);
  if(x>=-err || y<=err){
   exact++;
   if(value(tags.data()+index)==0){tags.resize(index);return;}
  }
  scores.push_back({y,index});
 }
// At every complete improvement X >= -budget/(k+1) and X < 0.
void join(int i,int r,int j,int t,Z x,Z y,Z budget){
 ++visited;
 if(r+t==0){emit(x,y);return;}
 Z c=minusM.cost(i,r)+plusM.cost(j,t);
 if(c>=budget)return;
 Z m=x+minusM.mass(i,r)+plusM.mass(j,t);
 if(m>=0)return;
 Z gap=-m-(budget-c)/(k+1);
 if(gap>0){
  Z slope=min(r?minusM.slope:1000000,t?plusM.slope:1000000);
  if(W(gap)*slope>W(budget-c)*1024)return;
  if(x+minusM.mass(minusM.size()-r,r)+plusM.mass(plusM.size()-t,t)<m+gap)return;
 }
 auto& v=r?minusM:plusM;
 int a=r?i:j,n=r?r:t;
 if(r+t==1){
  Z minx=-x-budget/(k+1);
  a=lower_bound(v.d.begin()+a,v.d.end(),minx,[](const Node&d,Z z){return d.x<z;})-v.d.begin();
 }
 Z other=r?plusM.cost(j,t):0,base=x+(r?plusM.mass(j,t):0);
 for(;a+n<=v.size();a++){
  if(v.cost(a,n)+other>=budget || base+v.mass(a,n)>=0)return;
  auto d=v.d[a];
  if(used[d.p])continue;
  chosen.push_back(d);used[d.p]=true;
  if(r)join(a+1,r-1,j,t,x+d.x,y+d.y,budget+d.h);
  else join(i,r,a+1,t-1,x+d.x,y+d.y,budget+d.h);
  used[d.p]=false;chosen.pop_back();
 }
}
void search(int a,Z x,Z y,Z budget,bool recurse=true){
 for(int r=0;r<=minusM.size()&&minusM.cost(0,r)<budget;r++)
  for(int t=0;t<=plusM.size()&&plusM.cost(0,t)+minusM.cost(0,r)<budget;t++){
   need(chosen.size()+r+t<=50);
   join(0,r,0,t,x,y,budget);
  }
 if(!recurse)return;
 for(int i=a;i<(int)rest.size();i++){
  auto d=rest[i];if(d.h+budget<=0)break;
  if(used[d.p])continue;
  chosen.push_back(d);used[d.p]=true;
  search(i+1,guard(W(x)+d.x),guard(W(y)+d.y),budget+d.h);
  used[d.p]=false;chosen.pop_back();
 }
}
void start(Job job){
 Z x=X,y=Y,b=S;
 int a=0;
 for(int i=0;i<job.length;i++){
  a=job.moves[i]+1;
  Node d=rest[a-1];need(!used[d.p]);used[d.p]=1;chosen.push_back(d);
  x=guard(W(x)+d.x);y=guard(W(y)+d.y);b+=d.h;
 }
 search(a,x,y,b,job.length==3);
 for(auto d:chosen)used[d.p]=0;
 chosen.clear();
}
};
#include <omp.h>
int main(int argc,char**argv){
 need(argc==3||argc==4);
 auto number=[](char* p){
  int a;auto end=p+strlen(p);auto r=from_chars(p,end,a);
  need(r.ptr==end && r.ec==errc{} && a>0);return a;
 };
 n=number(argv[1]);
 need(n==739||n==743||n==751||n==757||n==761||n==769);
 k=32*n/5;
 prepare();
 for(const auto& list:{low,high})for(auto d:list){
  need(book.size()<65536);d.id=book.size();book.push_back(d);
  if(d.p>=150 && powers[d.p]==1 && d.v==d.p)plusM.d.push_back(d);
  else if(d.p>=150 && powers[d.p]==d.p && d.v==1)minusM.d.push_back(d);
  else rest.push_back(d);
 }
 sort(rest.begin(),rest.end(),[](auto a,auto b){return a.h>b.h;});
 plusM.finish();minusM.finish();
 cerr<<n<<" "<<rest.size()<<" "<<minusM.size()<<" "<<plusM.size()<<"\n";
 need(small.size()<150);
 seed(Job{},S);
 vector<Work> workers(omp_get_max_threads());
 #pragma omp parallel for schedule(dynamic,1)
 for(int i=0;i<(int)jobs.size();i++)workers[omp_get_thread_num()].start(jobs[i]);
 vector<Z> scores;
 Z checked=0,visits=0;
 for(const auto& w:workers){
  checked+=w.exact;visits+=w.visited;
  for(auto e:w.scores)scores.push_back(e.upper);
 }
 sort(scores.begin(),scores.end(),greater<Z>());
 need(scores.size()>0 && scores.size()<100000000);
 int hits=scores.size();
 cout<<n<<" "<<hits<<" "<<checked<<" "<<visits<<"\n";
 vector<int> ranks={1593330,1593331,2000000,2582366,2582367,3000000,4000000,4294203,4294204,5000000,6000000,7000000,7040359,7040360,8000000,9000000,10000000,10954131};
 if(argc==4){int r=number(argv[3]);need(r<=hits);ranks.push_back(r);}
 ranks.push_back(hits);
 sort(ranks.begin(),ranks.end());
 ranks.erase(unique(ranks.begin(),ranks.end()),ranks.end());
 // Compare adjacent plateaus by rank, for all ranks from 1,593,331.
 string fn=argv[2];
 if(n>743){
  ifstream prev(fn,ios::binary);
  int a=0,old=0;
  prev.read((char*)&a,sizeof a);prev.read((char*)&old,sizeof old);
  need(bool(prev) && old>=1593331 && old<hits);
  need((a==743&&n==751)||(a==751&&n==757)||(a==757&&n==761)||(a==761&&n==769));
  for(int i=0;i<old;i++){
   Z u=0;prev.read((char*)&u,sizeof u);need(bool(prev));
   if(i>=1593330){
    Z v=scores[i]-err;
    need(0<u && u<Q && v>0 && W(n)*v*100*(Q-u)>W(a)*u*103*Q);
   }
  }
  need(prev.peek()==EOF);
 }
 if(n>=743 && n<769){
  ofstream dest(fn,ios::binary|ios::trunc);
  dest.write((char*)&n,sizeof n);dest.write((char*)&hits,sizeof hits);
  dest.write((char*)scores.data(),hits*sizeof(Z));
  dest.close();need(bool(dest));
 }
 for(auto r:ranks)if(r<=hits){
  Z pivot=scores[r-1];
  int above=0;
  vector<Big> exact;
  for(auto& w:workers)for(auto e:w.scores){
   if(e.upper>pivot+err)above++;
   else if(e.upper>=pivot-err){
    auto s=value(w.tags.data()+e.index);
    need(s>D);exact.push_back(s);
   }
  }
  need(above<r && r<=above+int(exact.size()));
  sort(exact.begin(),exact.end(),greater<Big>());
  Big a=n*(exact[r-above-1]-D),g=boost::multiprecision::gcd(a,D);
  cout<<r<<" "<<a/g<<"/"<<D/g<<" "<<above<<" "<<exact.size()<<"\n";
 }
 need(bool(cout));
}
