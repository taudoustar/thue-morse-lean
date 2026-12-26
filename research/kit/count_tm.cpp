// Exact DFA for fixed lengths of binary Thue-Morse progressions.
// Portable C++17. Example: c++ -std=c++17 -O3 count_tm.cpp -o count_tm
// ./count_tm 14 counts odd steps with A(d)=13 by binary length.
// Hashes are only indices. A state is checked for equality on EVERY merge.
// To avoid retaining all large bit sets, replay its binary representative.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Row=vector<int>;
constexpr U MAGIC=0x9e3779b185ebca87ULL;
static int length_,K;
static size_t replay=0,from_cache=0,active_hits=0,scanned=0;
static void need(bool x){if(!x)throw logic_error("inconsistent calculation");}
static int tm_value(int n){
    int c=0;
    while(n){c^=1;n&=n-1;}
    return c;
}
struct Arc{int u,v,z;};
static vector<array<Arc,2>> table;
static vector<Row> offset;

static void init(int n){
    need(n>=7&&n<=21);
    length_=n;
    K=1<<(n-7);
    map<Row,int> idx;
    auto save=[&](Row a){
        auto j=idx.emplace(a,(int)offset.size());
        if(j.second)offset.push_back(move(a));
        return j.first->second;
    };
    save(Row(n,0));
    for(int j=0;j<int(offset.size());j++){
        array<Arc,2> next;
        for(int b:{0,1}){
            Row u(n),v(n);int z=0;
            for(int i=1;i<n;i++){
                int s=offset[j][i]+i*b;
                u[i]=s/2;v[i]=(s+1)/2;
                z|=(s&1)<<(i-1);
            }
            next[b]={save(u),save(v),z};
        }
        table.push_back(next);
    }
}
static inline U shuffle_bits(U w,int a){
    if(a&1)w=((w&0x5555555555555555ull)<<1)|((w>>1)&0x5555555555555555ull);
    if(a&2)w=((w&0x3333333333333333ull)<<2)|((w>>2)&0x3333333333333333ull);
    if(a&4)w=((w&0x0f0f0f0f0f0f0f0full)<<4)|((w>>4)&0x0f0f0f0f0f0f0f0full);
    if(a&8)w=((w&0x00ff00ff00ff00ffull)<<8)|((w>>8)&0x00ff00ff00ff00ffull);
    if(a&16)w=((w&0x0000ffff0000ffffull)<<16)|((w>>16)&0x0000ffff0000ffffull);
    if(a&32)w=(w<<32)|(w>>32);
    return w;
}
struct State{
    vector<vector<U>> v;
    U hash=0;
    size_t cost=0;
    void inspect(){
        U h=0;cost=0;
        for(size_t j=0;j<v.size();j++)if(!v[j].empty()){
            U a=0,b=0;
            for(int k=0;k<K;k++){
                auto val=v[j][k];a=a*MAGIC+val;
                b=b*0x6a09e667f3bcc909ULL+(val^(val>>30));
            }
            h=h*0x100000001b3ULL+((a+(b>>21)+(b<<43))^(MAGIC*(j+1)));
            cost+=K;
        }
        hash=h;
    }
};
static State root(){
    int B=1;while(B<length_) B*=2;
    State s;
    for(auto &c:offset){
        vector<U> mask(K,~U(0));
        for(int x=0;x<2*B;x++){
            int m=0;
            for(int i=1;i<length_;i++)m|=(tm_value(x)^tm_value(x+c[i]))<<(i-1);
            mask[m/64]&=~(U(1)<<(m%64));
        }
        s.v.push_back(move(mask));
    }
    s.inspect();
    return s;
}
static State step(const State& s,int b){
    State t;
    t.v.resize(table.size());
    for(size_t j=0;j<table.size();j++){
        auto [u,v,z]=table[j][b];
        const auto& x=s.v[u];const auto& y=s.v[v];
        if(x.empty()||y.empty())continue;
        vector<U> a(K);
        scanned+=K;
        U nonzero=0;
        for(int k=0;k<K;k++){
            U w=x[k]&y[k];
            if(w){nonzero|=w;a[k^(z>>6)]=shuffle_bits(w,z&63);}
        }
        if(nonzero)t.v[j]=move(a);
    }
    t.inspect();
    return t;
}
// For n=L-1, all L letters equal is impossible iff word 0 is missing.
// At least L-1 equal then means only the last color changes.
static bool accept(const State&s){
    const auto& a=s.v[0];
    int z=1<<(length_-2);
    return !a.empty()&&(a[0]&1)&&!(a[z/64]&(U(1)<<(z%64)));
}
static unordered_map<U,vector<int>> bucket;
static vector<array<int,2>> edges;
static vector<bool> tail;
static vector<string> paths;
static unordered_map<int,const State*> active;
static unordered_map<int,State> cache;
static const State* startptr;
static size_t saved=0;
static const size_t cache_limit=256u<<20;
static bool same(int i,const State&s){
    auto a=active.find(i);
    if(a!=active.end()){active_hits++;return a->second->v==s.v;}
    auto b=cache.find(i);
    if(b!=cache.end()){from_cache++;return b->second.v==s.v;}
    replay++;
    string p=paths[i];
    const State* u=startptr;
    State tmp;
    for(char bit:p){tmp=step(*u,bit-'0');u=&tmp;}
    need(u->hash==s.hash);
    bool eq=(u->v==s.v);
    if(saved<cache_limit&&u->cost<=100000){
        saved+=8*u->cost+u->v.size()*32+160;
        cache.emplace(i,*u);
    }
    return eq;
}
static int visit(const State&s,string path){
    auto &ids=bucket[s.hash];
    for(int i:ids)if(same(i,s))return i;
    int j=(int)edges.size();
    need(path.size()<=128);
    ids.push_back(j);
    edges.push_back({-1,-1});
    tail.push_back(accept(s));paths.push_back(path);
    active.emplace(j,&s);
    // Keep the whole state for smaller rows; bigger matches can be replayed.
    if(saved<cache_limit&&s.cost<=512){
        saved+=8*s.cost+s.v.size()*32+160;
        cache.emplace(j,s);
    }
    for(int b=0;b<2;b++){
        int k=visit(step(s,b),path+char('0'+b));
        edges[j][b]=k;
    }
    active.erase(j);
    return j;
}
static void count_rows(int n){
    int v=(int)edges.size();
    int s=edges[0][1];
    need(edges[0][0]==0&&s!=0);
    vector<char> ok(v);
    vector<int> reachable{s};ok[s]=true;
    for(size_t i=0;i<reachable.size();i++)for(int y:edges[reachable[i]])if(!ok[y]){
        ok[y]=true;reachable.push_back(y);
    }
    cout<<"reachable "<<reachable.size()<<endl;
    vector<vector<int64_t>> vals(60,vector<int64_t>(v));
    for(int j:reachable)vals[0][j]=tail[edges[j][1]];
    for(int k=1;k<(int)vals.size();k++)
        for(int j:reachable)vals[k][j]=vals[k-1][edges[j][0]]+vals[k-1][edges[j][1]];
    cout<<"N_"<<n<<"(m) for m=2..61:";
    for(auto& a:vals)cout<<" "<<a[s];
    cout<<endl;
    for(int r=1;r<=5;r++)for(int h=1;h<=18;h++){
        if(h*r>45)continue;
        int lo=0;
        for(int j:reachable){
            auto bad=[&](int b){
                int64_t u=0,coeff=1;
                for(int i=0;i<=r;i++){
                    u+=coeff*vals[b+i*h][j];
                    if(i<r)coeff=-coeff*(r-i)/(i+1);
                }
                return u!=0;
            };
            // For each coordinate, pass its LAST mismatch, not just the first.
            for(int b=59-h*r;b>=lo;b--)if(bad(b)){lo=b+1;break;}
            if(lo+h*r>=60)break;
        }
        if(lo+h*r>=60)continue;
        // Verify exactly at the reported index, for all reachable states.
        for(int j:reachable){
            int64_t u=0,coeff=1;
            for(int i=0;i<=r;i++){
                u+=coeff*vals[lo+i*h][j];
                if(i<r)coeff=-coeff*(r-i)/(i+1);
            }
            need(u==0);
        }
        cout<<"finite difference order "<<r<<", step "<<h<<", from m="<<lo+2<<endl;
        return;
    }
    cout<<"no short identity found"<<endl;
}
int main(int argc,char**argv){
    if(argc!=2){cerr<<"pass a word length L (counts for n=L-1)"<<endl;return 1;}
    int n=stoi(argv[1]);
    init(n);
    auto tic=chrono::steady_clock::now();
    State s=root();
    startptr=&s;
    int i=visit(s,"");
    need(i==0);
    auto sec=chrono::duration<double>(chrono::steady_clock::now()-tic).count();
    cout<<"L="<<n<<" offsets "<<offset.size()<<" states "<<edges.size()<<" seconds "<<sec<<endl;
    cout<<"replay "<<replay<<" cache "<<from_cache<<" active "<<active_hits<<" scanned "<<scanned<<" saved MB "<<(saved>>20)<<endl;
    count_rows(n-1);
}
