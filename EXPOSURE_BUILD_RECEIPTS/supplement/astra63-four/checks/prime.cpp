// Combinatorial prime count on the distinct integer quotients of an integer.
#include <cstdint>
#include <vector>
#include <iostream>
#include <charconv>
#include <string_view>
#include <stdexcept>
using U = std::uint64_t;
U pi(U n) {
    if (n<2) return 0;
    if (n>1000000000000000ULL) throw std::range_error("size");
    U y=1;
    while ((y+1)*(y+1)<=n) ++y;
    std::vector<U> lo(y+1), hi(y+1);
    for (U i=1;i<=y;++i) {lo[i]=i-1;hi[i]=n/i-1;}
    for (U p=2;p<=y;++p) {
        if(lo[p]==lo[p-1])continue;
        U base=lo[p-1], square=p*p, top=std::min(y,n/square);
        for (U i=1;i<=top;++i) {
            U ip=i*p;
            U v=(ip<=y ? hi[ip] : lo[n/ip]);
            if(v<base || hi[i]<v-base) throw std::logic_error("count");
            hi[i]-=v-base;
        }
        for (U i=y;i>=square;--i) {
            U v=lo[i/p];
            if(v<base || lo[i]<v-base) throw std::logic_error("count");
            lo[i]-=v-base;
        }
    }
    return hi[1];
}
int main(int argc,char** argv){
 for(int i=1;i<argc;++i){
    U x=0;std::string_view s=argv[i];
    auto end=s.data()+s.size();
    auto r=std::from_chars(s.data(),end,x);
    if(r.ec!=std::errc() || r.ptr!=end) return 1;
    std::cout<<x<<" "<<pi(x)<<"\n";
 }
}
