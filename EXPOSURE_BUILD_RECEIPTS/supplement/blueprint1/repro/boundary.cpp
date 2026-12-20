// Count primes using distinct floor quotients. No floating comparisons.
#include <iostream>
#include <vector>
#include <stdexcept>
#include <cstdint>
using I = std::int64_t;
I count(I n){
 if(n<2 || n>1000000000000LL)throw std::invalid_argument("range");
 I m=1;
 while((m+1)*(m+1)<=n)m++;
 std::vector<I> a(m+1),b(m+1);
 for(I j=1;j<=m;++j){a[j]=j-1;b[j]=n/j-1;}
 for(I p=2;p<=m;p++)if(a[p]!=a[p-1]){
  I small=a[p-1];
  for(I j=1;j<=m && n/j>=p*p;++j){
   I v=n/(j*p);
   b[j]-=(v<=m?a[v]:b[j*p])-small;
  }
  for(I j=m;j>=p*p;--j)a[j]-=a[j/p]-small;
 }
 return b[1];
}
int main(){
 I x;
 while(std::cin>>x)std::cout<<x<<" "<<count(x)<<"\n";
}
