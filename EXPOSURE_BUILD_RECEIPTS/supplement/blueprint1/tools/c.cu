#include <cstdio>
#include <cuda_runtime.h>
__global__ void f(int* p){p[0]=37*41;}
int main(){int n=0;auto e=cudaGetDeviceCount(&n);printf("devices %d %s\n",n,cudaGetErrorString(e));if(n!=1)return 1;int *p;int y=0;cudaMalloc(&p,4);f<<<1,1>>>(p);e=cudaMemcpy(&y,p,4,cudaMemcpyDeviceToHost);printf("test %d %s\n",y,cudaGetErrorString(e));return y!=1517;}
