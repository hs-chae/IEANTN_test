#include "directed.h"
struct Item{Z x,y;};
Item add(Item a,Item b){return{guard(W(a.x)+b.x),guard(W(a.y)+b.y)};}
struct Change{double cost;Item delta;int p;};
int depthLimit;
struct Part{
 vector<Change> changes;
 vector<Item> data;
 vector<bool> taken;
 size_t limit;
 void grow(size_t j,Item s,double room,int depth){
  if(data.size()>=limit)return;
  data.push_back(s);if(!depth)return;
  for(size_t i=j;i<changes.size();i++){
   auto &e=changes[i];
   if(e.cost>room || data.size()>=limit)break;
   if(taken[e.p])continue;
   taken[e.p]=true;
   grow(i+1,add(s,e.delta),room-e.cost,depth-1);
   taken[e.p]=false;
  }
 }
 void build(int b,Item initial,double budget,size_t cap){
  taken.assign(2*b+2,false);limit=cap;
  sort(changes.begin(),changes.end(),[](auto a,auto d){
   return tie(a.cost,a.p,a.delta.x)<tie(d.cost,d.p,d.delta.x);
  });
  grow(0,initial,budget,depthLimit);
  sort(data.begin(),data.end(),[](Item a, Item d){return a.y<d.y;});
 }
};
struct Tree{
 vector<Z> x;
 vector<int> c;
 Tree(const vector<Item>& v){
  for(auto z:v)x.push_back(z.x);
  sort(x.begin(),x.end());c.assign(x.size()+1,0);
 }
 int idx(Z f)const{return lower_bound(x.begin(),x.end(),f)-x.begin();}
 void insert(Z f){
  for(int j=idx(f)+1;j<int(c.size());j+=j&-j)c[j]++;
 }
 int below(Z f)const{
  int r=0;
  for(int j=idx(f);j;j-=j&-j)r+=c[j];
  return r;
 }
};
Z pairs(const vector<Item>& u,const vector<Item>& v,int a,int mil){
 Tree t(v);size_t i=v.size();Z sum=0;
 for(auto z:u){
  while(i>0 && W(a)*1000*(W(z.y)+v[i-1].y)>W(mil)*Q){
   i--;t.insert(v[i].x);
  }
  sum+=t.below(-z.x);
 }
 return sum;
}
int main(int argc,char** argv){
 need(argc==10);depthLimit=atoi(argv[9]);need(depthLimit>=1&&depthLimit<=1000);
 int a=atoi(argv[1]),b=atoi(argv[2]),mil=atoi(argv[3]),swap=atoi(argv[4]);
 double factor=atof(argv[5]),fraction=atof(argv[6]),fudge=atof(argv[7]);
 int cap=atoi(argv[8]);
 need(431<=a && a<=b && b<=50000 && mil>=0 && mil<=500 && cap>0 && cap<=10000000 && swap>=0 && swap<200);
 double K=factor*a*log(double(a));
 Part parts[2];Item start{0,0};double score=0;
 int serial=0;
 for(int p=2;p<=2*b;p++)if(prime(p)){
  Z u=1;
  while(u*p<=a)u*=p;
  if(u*p<=b)continue; // power must be constant
  Z old=(p*u-1)/(p-1);
  int extra=p<=7?4:(p<=35?2:1);
  Z mx=u;
  if(p<=3*sqrt(b) || p>a)while(extra--)mx*=p;
  vector<pair<double,Item>> menu;
  for(Z v=1;v<=mx;v*=p){
   auto val=(p*v-1)/(p-1);
   Item d{0,0};
   if(v!=u)d={lg(v)-lg(u)+2,lg(val)-lg(old)-2};
   double f=(K*(d.y-d.x)-d.x)/Q;
   menu.push_back({f,d});
  }
  sort(menu.begin(),menu.end(),[](auto r,auto s){return r.first>s.first;});
  Item opt=menu[0].second;
  start=add(start,opt);score+=menu[0].first;
  int side=((serial++*37+swap)%101 < 50);
  for(size_t j=1;j<menu.size();j++){
   Item d=add(menu[j].second,{-opt.x,-opt.y});
   parts[side].changes.push_back({menu[0].first-menu[j].first,d,p});
  }
 }
 parts[0].build(b,start,score*fraction+fudge,cap);
 parts[1].build(b,{0,0},score*fraction+fudge,cap);
 auto &u=parts[0].data;auto &v=parts[1].data;
 Z num=pairs(u,v,a,mil);
 cout<<a<<" "<<b<<" "<<mil<<" "<<num<<" "<<u.size()<<" "<<v.size()<<"\n";
}
