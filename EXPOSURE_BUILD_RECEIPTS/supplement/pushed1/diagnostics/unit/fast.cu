#include <bits/stdc++.h>
using namespace std;
using L=long long;
using U=unsigned;
const int N=1<<18;
#define ck(a) assert((a)==cudaSuccess)
__global__ void countp(int *P,int n,unsigned short *out,int w,int start){
 __shared__ U b[N/32];
 int t=threadIdx.x;
 L s=(L)(start+blockIdx.x)*N;
 for(int i=t;i<N/32;i+=1024)b[i]=0;
 __syncthreads();
 // odd 2(s+i)+1. divisible iff s+i == p/2 (mod p)
 for(int j=t/32;j<n&&j<128;j+=32){int p=P[j];L v=(L)p*p/2;L h=s<=v?v-s:(p/2+p-int(s%p))%p;for(h+=(t%32)*p;h<N;h+=32*p)atomicOr(b+(h>>5),1u<<(h&31));}
 for(int j=t+128;j<n;j+=1024){
  int p=P[j];
  L v=(L)p*p/2;
  if(v>=s+N)break; L h=s<=v?v-s:(p/2+p-int(s%p))%p;
  for(;h<N;h+=p)atomicOr(b+(h>>5),1u<<(h&31));
 }
 __syncthreads();
 for(int i=t;i<2*N/w;i+=1024){
  int y=w/2;
  for(int j=i*(w/64);j<(i+1)*(w/64);j++)y-=__popc(b[j]);
  out[(L)blockIdx.x*(2*N/w)+i]=y;
 }
}
int main(int argc,char**argv){
 L A=atoll(argv[1]),B=atoll(argv[2]);int w=atoi(argv[3]);
 assert(A%(2*N)==0&&B%(2*N)==0&&w%64==0&&2*N%w==0);
 vector<int> P;vector<bool> c(5000001);
 assert(B<=25000000000000LL);
 for(int i=3;(L)i*i<B;i+=2)if(!c[i]){
  P.push_back(i);
  for(L j=(L)i*i;j<=5000000;j+=2*i)c[j]=1;
 }
 int *p;unsigned short *d;
 ck(cudaMalloc(&p,P.size()*4));ck(cudaMemcpy(p,P.data(),P.size()*4,cudaMemcpyHostToDevice));
 size_t m=(B-A)/w;
 ck(cudaMalloc(&d,m*2));
 countp<<<(B-A)/(2*N),1024>>>(p,P.size(),d,w,A/(2*N));
 ck(cudaDeviceSynchronize());
 vector<unsigned short> out(m);
 ck(cudaMemcpy(out.data(),d,m*2,cudaMemcpyDeviceToHost));
 printf("%lld\n",accumulate(out.begin(),out.end(),0LL));
 FILE*f=fopen(argv[4],"wb");assert(f&&fwrite(out.data(),2,m,f)==m&&!fclose(f));
}
