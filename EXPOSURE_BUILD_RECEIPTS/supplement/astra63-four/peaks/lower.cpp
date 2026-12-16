#include "../million/directed.h"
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
// Lower endpoints in units of 1/10000. Stop early once a sufficient subset is reached.
void countpairs(vector<Item>& u,const vector<Item>& v,int a){
 int m=v.size(),head=m-1;
 vector<int> after(m),before(m),order(m);
 for(int j=0;j<m;j++){after[j]=j-1;before[j]=j+1;order[j]=j;}
 sort(order.begin(),order.end(),[&](int i,int j){return v[i].x<v[j].x;});
 sort(u.begin(),u.end(),[](Item i,Item j){return i.x<j.x;});
 int hits=0;
 array<int,3001> hist{};
 for(auto s:u){
  while(!order.empty()&& W(v[order.back()].x)+s.x>=0){
   int j=order.back();order.pop_back();
   if(before[j]==m)head=after[j];else after[before[j]]=after[j];
   if(after[j]>=0)before[after[j]]=before[j];
  }
  for(int j=head;j>=0;j=after[j]){
   W w=W(v[j].y)+s.y;if(w<=0)break;
   ++hist[int(min<W>(3000,(10000*a*w-1)/Q))];++hits;
   if(hits==32000000||hist[3000]>=24000000)break;
  }
  if(hits==32000000||hist[3000]>=24000000)break;
 }
 cout<<u.size()<<" "<<v.size()<<" "<<hits;
 int total=0;
 for(int j=3000;j>=1;j--){
  total+=hist[j];
  if(hist[j])cout<<" "<<j<<" "<<total;
 }
 cout<<"\n";
 need(bool(cout));
}
int main(int argc,char** argv){
 need(argc==10);depthLimit=atoi(argv[9]);need(depthLimit>=1&&depthLimit<=1000);
 int a=atoi(argv[1]),b=atoi(argv[2]),mil=atoi(argv[3]),swap=atoi(argv[4]);
 double factor=atof(argv[5]),fraction=atof(argv[6]),fudge=atof(argv[7]);
 int cap=atoi(argv[8]);
 need(431<=a && a<=b && b<=50000 && mil>=0 && mil<=500 && cap>0 && cap<=50000000 && swap>=0 && swap<200);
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
 countpairs(u,v,a);
}
