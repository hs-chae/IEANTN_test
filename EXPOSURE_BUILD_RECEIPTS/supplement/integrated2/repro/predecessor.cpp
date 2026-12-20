// Last failing left limits in preceding bands, and exact integer minima in first bands.
#define main original_main
#include "small.cpp"
#undef main
int main(){
 std::vector<unsigned>b(N,1);b[0]=b[1]=0;
 for(I p=2;p<N;++p)if(b[p]){
  for(I r=p*p;r<N;r+=p)b[r]=0;
  b[p]=p;
 }
 for(I p=2;p*p<N;++p)if(b[p])
  for(I r=p*p;r<N;r*=p)b[r]=p;
 std::vector<I> logb(N);
 for(I n=2;n<N;++n)if(b[n]==n)logb[n]=loglow(n);
 for(I s:{20,22,24})for(I l:{4,11}){
  I q=I(1)<<s,m=s*s*s+l,k=q,v=0,low=N,where=0;
  for(I n=q;n<2*q;++n){
   if(n!=q)v-=(b[n]==n);
   while(k<n*m/(m-l)){++k;v+=(b[k]==k);}
   if(v<low){low=v;where=n;}
  }
  for(I w:{0,1}){
   I a,h;check(bool(std::cin>>a>>h));check(h==a+1);
   I j=s-1,d=j*j*j,r=d+l;
   I e=q*r,p=(e+d-1)/d,f=q,c=0,u=0;
   auto hit=[&](I n){return w?b[n]!=0:b[n]==n;};
   auto move=[&](I i,I z){
    if(hit(i)){u+=z;c+=z*(w?logb[b[i]]:1);}
   };
   for(I i=f;i<p;++i)move(i,1);
   while(true){
    check(e>r*(q/2)&&c>0&&u>0);
    W t=W(d)*r*(w?1:j)*1000000000000LL;
    W denom=W(l)*e*(w?Q:1);
    if(t*(c+(w?4096*u:0))<denom*a)break;
    check(t*c>denom*h);
    do {--p;move(p,-1);}while(!hit(p));
    e=p*d;
    while((f-1)*r>=e){--f;move(f,1);}
   }
   std::cout<<s<<' '<<l<<' '<<w<<' '<<e<<' '<<r<<' '<<low<<' '<<where<<'\n';
  }
 }
}
