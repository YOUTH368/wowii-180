// SPDX-License-Identifier: MIT
// g++ -O3 -mpopcnt -std=c++17 graph6-exact.cpp -o graph6-exact
// geng -cq 10 | ./graph6-exact 10 
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using U = unsigned;
using Count = std::uint64_t;
static int n;
static U all, adj[17];
static std::vector<U> bysize;
static int pc(U s) { return __builtin_popcount(s); }
static int low(U s) { return __builtin_ctz(s); }
static U neigh(U s) {
    U out=0;
    for (;s;s&=s-1) out|=adj[low(s)];
    return out;
}
static U flood(U mask) {
    U fringe=mask&-mask, used=fringe;
    while (fringe) {
        U next=neigh(fringe)&mask&~used;
        used|=next; fringe=next;
    }
    return used;
}
static bool bip(U mask) {
    while(mask) {
        U layer=mask&-mask; mask^=layer;
        while(layer) {
            U next=neigh(layer);
            if (next&layer) return false;
            layer=next&mask; mask^=layer;
        }
    }
    return true;
}
static bool decode(const std::string &s) {
    int edges=n*(n-1)/2;
    if (int(s.size())!=1+(edges+5)/6 || s[0]-63!=n) return false;
    for (std::size_t i=1;i<s.size();++i) if(s[i]<63 || s[i]>126) return false;
    std::fill(adj,adj+n,0);
    int k=0;
    for (int j=1;j<n;++j) for(int i=0;i<j;++i,++k) {
        if ((s[1+k/6]-63)&(32>>(k%6))) {
            adj[i]|=1U<<j; adj[j]|=1U<<i;
        }
    }
    return true;
}
static int alpha(U s) {
    if (!s) return 0;
    int pivot=-1,high=0;
    for (U q=s;q;q&=q-1) {
        int v=low(q),d=pc(adj[v]&s);
        if(d>high){high=d;pivot=v;}
    }
    if (pivot<0) return pc(s);
    U rest=s^(1U<<pivot);
    return std::max(alpha(rest),1+alpha(rest&~adj[pivot]));
}
static int max_even(int &shortecc) {
    int M=0; shortecc=n;
    for (int i=0;i<n;++i) {
        U layer=1U<<i, pending=all^layer;
        int even=1,d=0;
        while (pending) {
            layer=neigh(layer)&pending;
            if(!layer) return -1;
            pending^=layer;
            if (!(++d&1)) even+=pc(layer);
        }
        if(even>M){M=even;shortecc=d;}
        else if(even==M) shortecc=std::min(shortecc,d);
    }
    return M;
}
int main(int argc,char **argv) {
    if(argc!=2 && argc!=3) return 2;
    n=std::atoi(argv[1]);
    if(n<2||n>16 || (argc==3 && std::string(argv[2])!="--all-exact")) return 2;
    const bool all_exact=(argc==3);
    all=(1U<<n)-1;
    for(U s=1;s<=all;++s) bysize.push_back(s);
    std::stable_sort(bysize.begin(),bysize.end(),[](U a,U b){return pc(a)<pc(b);});
    std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
    Count total=0, radius_case=0, known_case=0, exact=0, equality=0;
    std::string line;
    while(std::getline(std::cin,line)) {
        if(line==">>graph6<<") continue;
        if(!decode(line)) {std::cerr<<"bad graph6 after "<<total<<" graphs\n";return 3;}
        ++total;
        int ecc;
        int M=max_even(ecc);
        if(M<0){std::cerr<<"disconnected input after "<<total<<" graphs\n";return 3;}
        // Documented theorem: some maximizing root has eccentricity <=3.
        if(!all_exact && ecc<=3) { ++radius_case;continue; }
        int a=alpha(all);
        // DeLaViña–Waller 2008, Thms 3 and 4.
        if(!all_exact && (M<=a || M+a<=n)) {++known_case;continue;}
        ++exact;
        int g=0,b=0;
        for(U s:bysize) if((s|neigh(s))==all&&flood(s)==s) {g=pc(s);break;}
        for(auto j=bysize.rbegin();j!=bysize.rend();++j) if(bip(*j)){b=pc(*j);break;}
        int L=(n==2)?2:n-g;
        if(L+b<1+a+M) {
            std::cout<<"COUNTEREXAMPLE "<<line<<": L="<<L<<" b="<<b<<" alpha="<<a<<" M="<<M<<std::endl;
            return 1;
        }
        if(L+b==1+a+M) ++equality;
    }
    std::cout<<"n="<<n<<" graphs="<<total<<" short-root-proof="<<radius_case
             <<" known-Waller-proof="<<known_case<<" exact="<<exact
             <<" exact-equalities="<<equality<<std::endl;
    if(!std::cin.eof() || !total) return 3;
}
