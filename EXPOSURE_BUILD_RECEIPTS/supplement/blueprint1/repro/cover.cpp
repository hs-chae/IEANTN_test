// Independent odd Eratosthenes count. No accelerator or external prime table.
#include <vector>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>
using namespace std;
using I=int64_t;
using U=uint64_t;
void need(bool b){if(!b)throw runtime_error("range or coverage");}
constexpr int H=1<<22, B=1<<17, D=3*5*7*11*13;
int main(){
 vector<int> p;
 vector<bool> ok(4000000,true);
 for(int j=2;j<int(ok.size());j++)if(ok[j]){
   if(j>13)p.push_back(j);
   for(int k=j+j;k<int(ok.size());k+=j)ok[k]=false;
 }
 vector<U> wheel(D+H/64);
 for(int i=0;i<D;i++)for(int j=0;j<64;j++){
    int v=2*(i*64+j)+1;
    if(v%3&&v%5&&v%7&&v%11&&v%13)wheel[i]|=U(1)<<j;
 }
 for(int i=D;i<int(wheel.size());i++)wheel[i]=wheel[i-D];
 for(int e=29;e<=43;e++){
    I x=I(1)<<e, w=x/(1<<23), n=e==43?(1<<19):(1<<23);
    int parts=e==43?1:16,a[16],c[16];
    for(int i=0;i<parts;i++)need(scanf("%d%d",a+i,c+i)==2 && a[i]>1 && a[i]<256 && c[i]>0);
    // Padding for complete segments, including the last window.
    I segs=(w*(n+256)+2*H-1)/(2*H), end=x+2*H*segs;
    need(end<I(4000000)*4000000);
    vector<int> h((end-x)/w);
    int np=0;
    while(np<int(p.size())&&I(p[np])*p[np]<end)np++;
    need(np<int(p.size()));
#pragma omp parallel
    {
      vector<int> next(np);
      vector<U> mask(H/64);
      I last=-1;
#pragma omp for schedule(static)
      for(I k=0;k<segs;k++){
        I base=x+2*H*k;
        if(last!=base)for(int i=0;i<np;i++){
          I q=p[i], b=(base/q+1)|1LL;
          next[i]=int((q*b-base)/2);
        }
        last=base+2*H;
        int pos=(base/128)%D;
        copy_n(wheel.begin()+pos,H/64,mask.begin());
        // For each odd p, clear offsets corresponding to successive odd multiples of p.
        for(int l=0;l<H;l+=B){
          for(int i=0;i<np&&p[i]<1024;i++){
            int j=next[i],q=p[i];
            for(;j<l+B;j+=q)mask[j>>6]&=~(U(1)<<(j&63));
            next[i]=j-((l+B==H)?H:0);
          }
        }
        for(int i=0;i<np;i++)if(p[i]>=1024){
           int j=next[i],q=p[i];
           for(;j<H;j+=q)mask[j>>6]&=~(U(1)<<(j&63));
           next[i]=j-H;
        }
        // Words span 128 integers. For width 64 use the two halves.
        I first=(base-x)/w;
        if(w==64){
           for(int i=0;i<H/64;i++){
             h[first+2*i]=__builtin_popcount(unsigned(mask[i]));
             h[first+2*i+1]=__builtin_popcount(unsigned(mask[i]>>32));
           }
        }else for(int i=0;i<H/64;i+=w/128){
           int sum=0;
           for(int j=i;j<i+w/128;j++)sum+=__builtin_popcountll(mask[j]);
           h[first+i/(w/128)]=sum;
        }
      }
    }
    I count=0, least=I(1)<<45, first=-1;
    for(int l=0;l<parts;l++){
      I begin=l*(1<<19), sum=0;
      for(int i=1;i<a[l];i++)sum+=h[begin+i];
      for(I j=begin;j<begin+(1<<19);j++){
        count+=h[j];
        if(sum-c[l]<least){least=sum-c[l];first=x+j*w;}
        sum+=h[j+a[l]]-h[j+1];
      }
    }
    printf("%d %lld %lld %lld\n",e,(long long)count,(long long)least,(long long)first);fflush(stdout);
    need(least>0);
 }
 int extra;need(scanf("%d",&extra)==EOF);
}
