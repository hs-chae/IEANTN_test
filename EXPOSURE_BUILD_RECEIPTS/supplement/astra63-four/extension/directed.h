// Common one-sided integer enclosures for logs. See proof of Q scaling.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <cmath>
#include <cstdlib>
#include <vector>
#include <tuple>
using namespace std;
using Z=long long;
using W=__int128;
constexpr Z M=1LL<<55;
constexpr Z Q=1LL<<42;
void need(bool b){if(!b){cerr<<"arithmetic or range\n";exit(3);}}
Z guard(W x){need(-W(1LL<<62)<x && x<W(1LL<<62));return Z(x);}
Z series(Z a,Z b){
 Z z=Z(W(a-b)*M/(a+b)),t=z,s=0;
 for(int j=1;j<=41;j+=2){
  s+=t/j;
  t=Z(W(t)*z/M);t=Z(W(t)*z/M);
 }
 return 2*s;
}
Z lg(Z a){ // [value, value+2] in units of 1/Q
 need(a>=1 && a<=1LL<<45);
 static Z h=series(2,1);
 int k=0;
 while((1LL<<(k+1))<=a)k++;
 return Z((W(k)*h+series(a,1LL<<k))/(M/Q));
}
bool prime(int p){
 if(p<2)return false;
 for(int d=2;d*d<=p;d++)if(p%d==0)return false;
 return true;
}
