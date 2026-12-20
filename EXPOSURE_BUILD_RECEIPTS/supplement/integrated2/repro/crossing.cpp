// Quotient sieve. Counts from the distinct floor(N/i) values only.
#include <iostream>
#include <vector>
#include <stdexcept>
using I=long long;
I count(I n){
 I m=1;
 while((m+1)*(m+1)<=n)++m;
 std::vector<I> v,small(m+1),big(m+1),f;
 for(I i=1;i<=n;){
  I x=n/i;
  (x<=m?small[x]:big[n/x])=v.size();
  v.push_back(x);f.push_back(x-1);
  i=n/x+1;
 }
 auto get=[&](I x){
  I j=(x<=m?small[x]:big[n/x]);
  if(v[j]!=x)throw std::logic_error("not a quotient");
  return f[j];
 };
 for(I p=2;p<=m;++p){
  I h=get(p-1);
  if(get(p)>h)
   for(I i=0;v[i]>=p*p;++i)f[i]-=get(v[i]/p)-h;
 }
 return f.front();
}
int main(){
 for(I n:{38358837682LL,14111427770LL})std::cout<<n<<" "<<count(n)<<"\n";
}
