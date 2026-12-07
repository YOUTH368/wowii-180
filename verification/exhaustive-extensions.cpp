// SPDX-License-Identifier: MIT
// Build: g++ -O3 -std=c++17 exhaustive-extensions.cpp -o exhaustive-extensions
// Run: zcat atlas.dat.gz | ./exhaustive-extensions
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
struct Stats {long long tested=0,shortroot=0,exact=0,equality=0,strongfails=0,fixedfails=0;} stats[10];
U adj[9];
int pop(U x){return __builtin_popcount(x);}
int low(U x){return __builtin_ctz(x);}
U nb(U s) {U out=0;for(;s;s&=s-1) out|=adj[low(s)]; return out;}
U flood(U S){
    if(!S)return 0;
    U todo=S&-S, seen=todo;
    while(todo){int k=low(todo);todo&=todo-1;U nx=adj[k]&S&~seen;seen|=nx;todo|=nx;}
    return seen;
}
bool bipartite(U S) {
    while(S) {
        U layer=S&-S;
        S^=layer;
        while(layer) {
            U to=0;
            for(U x=layer;x;x&=x-1) {
                U a=adj[low(x)];
                if(a&layer)return false;
                to|=a;
            }
            layer=to&S; S^=layer;
        }
    }
    return true;
}
int M, mecc;
void parity(int n) {
    U all=(1U<<n)-1;
    M=0;mecc=n;
    for(int j=0;j<n;++j){
        U layer=1U<<j,S=all^layer;
        int even=1,h=0;
        while(S) {
            layer=nb(layer)&S;
            S^=layer;
            if((++h&1)==0)even+=pop(layer);
        }
        if(even>M){M=even;mecc=h;}
        else if(even==M)mecc=min(mecc,h);
    }
}
vector<U> subsets[10];
void show(int n,const char* name,int a,int b,int g,int Amax,int Amin,U iw) {
    cout<<name<<" n="<<n<<" alpha="<<a<<" b="<<b<<" gamma="<<g
        <<" M="<<M<<" min-ecc="<<mecc<<" Amax="<<Amax<<" Amin="<<Amin<<" Iw="<<iw<<" edges:";
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i]&(1U<<j))cout<<" "<<i<<"-"<<j;
    cout<<endl;
}
void test(int n) {
    Stats &x=stats[n]; ++x.tested;
    parity(n);
    // Order 9 only: short maximizing-root cases have a checked proof.
    if(n==9 && mecc<=3){++x.shortroot;return;}
    ++x.exact;
    U all=(1U<<n)-1;
    unsigned char alpha[512]={};
    for(U s=1;s<=all;s++) {
        int i=low(s); U rest=s&(s-1);
        alpha[s]=max(int(alpha[rest]),1+int(alpha[rest&~adj[i]]));
    }
    int a=alpha[all],g=0,b=0;
    for(U s:subsets[n])if((s|nb(s))==all && flood(s)==s){g=pop(s);break;}
    for(auto it=subsets[n].rbegin();it!=subsets[n].rend();++it)if(bipartite(*it)){b=pop(*it);break;}
    if(n-g+b<a+M+1){show(n,"COUNTEREXAMPLE",a,b,g,-1,-1,0);exit(2);}
    if(n-g+b==a+M+1)++x.equality;
    int Amax=0,Amin=n; U iw=0;
    for(U s=1;s<=all;s++)if(pop(s)==a && alpha[s]==a){
        const int val=alpha[all^s];Amax=max(Amax,val);
        if(val<Amin){Amin=val;iw=s;}
    }
    if(g>n-M+Amax-1 && ++x.strongfails==1)show(n,"STRONG FAIL",a,b,g,Amax,Amin,iw);
    if(g>n-M+Amin-1 && ++x.fixedfails==1)show(n,"FIXED I FAIL",a,b,g,Amax,Amin,iw);
}
void extend(int p,int n) {
    const U all=(1U<<p)-1;
    for(U s=1;s<=all;s++){
        adj[p]=s;
        for(U v=s;v;v&=v-1)adj[low(v)]|=1U<<p;
        test(p+1);
        if(p+1<n)extend(p+1,n);
        for(U v=s;v;v&=v-1)adj[low(v)]&=~(1U<<p);
    }
}
int main(int argc,char** argv) {
    const int stop=argc>1?atoi(argv[1]):9;
    if(stop<7||stop>9)return 3;
    for(int n=7;n<=stop;n++){
        for(U s=1;s<(1U<<n);s++)subsets[n].push_back(s);
        stable_sort(subsets[n].begin(),subsets[n].end(),[](U a,U b){return pop(a)<pop(b);});
    }
    int n=0;
    auto finish=[&](){
        if(n==7 && flood(127)==127){test(7);if(stop>7)extend(7,stop);}
    };
    string line;
    while(getline(cin,line)){
        if(line.rfind("GRAPH ",0)==0){finish();fill(adj,adj+9,0);n=0;}
        else if(line.rfind("NODES ",0)==0)n=stoi(line.substr(6));
        else if(!line.empty() && n==7){
            istringstream is(line);int a,b;
            if(is>>a>>b){adj[a]|=1U<<b;adj[b]|=1U<<a;}
        }
    }
    finish();
    for(int n=7;n<=stop;n++){
        auto x=stats[n];cout<<"n="<<n<<" extension-representations="<<x.tested<<" short-root-proof="<<x.shortroot
           <<" exact="<<x.exact<<" exact-equalities="<<x.equality<<" strong-fails="<<x.strongfails
           <<" fixed-I-fails="<<x.fixedfails<<endl;
    }
}
