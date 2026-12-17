#include <vector>
#include <cstdio>
#include <algorithm>
#include <cstdint>
int main(){
 constexpr int U=(1<<28), M=U+(1<<21);
 std::vector<bool> rem(M+1);
 std::vector<int> p;
 for(int i=2;i<=M;i++)if(!rem[i]){
   p.push_back(i);
   if(i<=M/i)for(int j=i*i;j<=M;j+=i)rem[j]=true;
 }
 puts("j,r,ppm,worst_left,prime_right");
 for(int j=7;j<28;j++)for(int r: {1,2,4,8,16,32,64,128,256,512,1024,4096}){
  int L=1<<j,H=L*2;
  int i=std::upper_bound(p.begin(),p.end(),L)-p.begin()-1;
  int64_t a=0,b=1;
  for(;p.at(i)<H;i++){
   int x=std::max(L,p[i]), y=p.at(i+r);
   if(a*x<b*y){a=y;b=x;}
  }
  printf("%d,%d,%lld,%lld,%lld\n",j,r,(long long)(((a-b)*1000000+b-1)/b),(long long)b,(long long)a);
 }
}
