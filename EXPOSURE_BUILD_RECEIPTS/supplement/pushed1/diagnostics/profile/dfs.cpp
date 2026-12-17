#include <cstdio>
using I=long long;
I cost[500000],dm[500000],ds[500000],vis;
int a[500000],N;
void dfs(int i,int level,I b,I m,I s){
 ++vis;
 if(m<=0 && s>=0){
  for(int k=0;k<level;k++)printf("%d ",a[k]);
  puts("");
 }
 for(;i<N && cost[i]<=b;++i){
  a[level]=i;
  dfs(i+1,level+1,b-cost[i],m+dm[i],s+ds[i]);
 }
}
int main(){
 I b,m,s;
 while(scanf("%d%lld%lld%lld",&N,&b,&m,&s)==4){
  for(int i=0;i<N;i++)scanf("%lld%lld%lld",cost+i,dm+i,ds+i);
  dfs(0,0,b,m,s);
  fprintf(stderr,"%lld\n",vis);
  puts("X");
 }
}
