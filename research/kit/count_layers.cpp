// Exact DFA for fixed lengths of binary Thue-Morse progressions.
// Portable C++17. Example: c++ -std=c++17 -O3 count_layers.cpp -o count_layers
// ./count_layers 14 counts odd steps with A(d)=13 by binary length.
// Hashes are only indices. A state is checked for equality on EVERY merge.
// To avoid retaining all large bit sets, replay its binary representative.

#include <algorithm>
#ifdef __AVX2__
#include <immintrin.h>
#endif
#include <array>
#include <functional>
#include <set>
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
static vector<Row> chains;
static bool prune=true;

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
    // For each possible slope theta=z/2^k (0<z<2^k), collect all offsets
    // floor(theta*i+u), u mod 1. Between adjacent Farey fractions of order
    // n-1 the offsets and their order never change. The grid here hits
    // every open interval and also every dyadic endpoint in (0,1).
    int D=1;while(D<=2*n*n)D*=2;
    set<Row> distinct;
    for(int z=1;z<D;z++){
        Row chain;
        for(int j=0;j<n;j++){
            int u=(D-(j*z)%D)%D;
            Row c(n);
            for(int i=0;i<n;i++)c[i]=(i*z+u)/D;
            chain.push_back(idx.at(c));
        }
        sort(chain.begin(),chain.end());
        chain.erase(unique(chain.begin(),chain.end()),chain.end());
        distinct.insert(chain);
    }
    chains.assign(distinct.begin(),distinct.end());
    sort(chains.begin(),chains.end(),[](const Row&a,const Row&b){
        return a.size()!=b.size()?a.size()<b.size():a<b;
    });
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
#ifdef __AVX2__
// Vector form of the elementary permutation i -> (i XOR z).
static bool wide_step(const U* x,const U* y,U* a,unsigned z){
    alignas(32) unsigned char lo[32],hi[32],sw[32];
    for(int i=0;i<32;i++){
        unsigned w=unsigned(shuffle_bits(U(i&15),z&7));
        lo[i]=static_cast<unsigned char>(w);
        hi[i]=static_cast<unsigned char>((z&4)?(w>>4):(w<<4));
        sw[i]=static_cast<unsigned char>((i&15)^((z>>3)&15));
    }
    const auto pl=_mm256_load_si256((const __m256i*)lo);
    const auto ph=_mm256_load_si256((const __m256i*)hi);
    const auto ps=_mm256_load_si256((const __m256i*)sw);
    const auto mk=_mm256_set1_epi8(15);
    auto any=_mm256_setzero_si256();
    for(int k=0;k<K;k+=4){
        const auto w=_mm256_and_si256(_mm256_loadu_si256((const __m256i*)(x+k)),
                                      _mm256_loadu_si256((const __m256i*)(y+k)));
        if(_mm256_testz_si256(w,w))continue;
        any=_mm256_or_si256(any,w);
        auto l=_mm256_shuffle_epi8(pl,_mm256_and_si256(w,mk));
        auto h=_mm256_shuffle_epi8(ph,_mm256_and_si256(_mm256_srli_epi16(w,4),mk));
        auto r=_mm256_shuffle_epi8(_mm256_or_si256(l,h),ps);
        if(z&128)r=_mm256_permute2x128_si256(r,r,1);
        _mm256_storeu_si256((__m256i*)(a+(k ^ ((z>>8)<<2))),r);
    }
    return !_mm256_testz_si256(any,any);
}
#endif
struct State{
    vector<vector<U>> v;
    U hash=0;
    size_t cost=0;
    void inspect(){
        // Offsets outside every surviving chain cannot be used by any
        // proper odd continuation. Keep offset 0 for the current answer.
        if(prune){
            vector<char> covered(v.size());
            covered[0]=true;
            for(const auto &line:chains){
                bool ok=true;
                for(int j:line)if(v[j].empty()){ok=false;break;}
                if(ok)for(int j:line)covered[j]=true;
            }
            for(size_t j=1;j<v.size();j++)if(!covered[j])v[j]=vector<U>();
        }
        U h=0;cost=0;
        for(size_t j=0;j<v.size();j++)if(!v[j].empty()){
            U a=0,b=0;
            // The two sums just pick a bucket. Equality is always exact.
            for(int k=0;k<K;k++){
                auto val=v[j][k];
                if(val){a=a*MAGIC+val;b=b*0x6a09e667f3bcc909ULL+((val>>29)^U(k));}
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
#ifdef __AVX2__
        if(K>=4){
            if(wide_step(x.data(),y.data(),a.data(),unsigned(z)))t.v[j]=move(a);
            continue;
        }
#endif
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
static unordered_map<int,vector<U>> cache;
static vector<U> pack(const State& s){
    vector<U> w;
    for(size_t j=0;j<s.v.size();j++)if(!s.v[j].empty()){
        for(int k=0;k<K;k++)if(s.v[j][k]){
            w.push_back(j*K+k);
            w.push_back(s.v[j][k]);
        }
    }
    return w;
}
static const State* startptr;
static size_t saved=0;
static const size_t cache_limit=512u<<20;
static bool same(int i,const State&s){
    auto a=active.find(i);
    if(a!=active.end()){active_hits++;return a->second->v==s.v;}
    auto b=cache.find(i);
    if(b!=cache.end()){from_cache++;return b->second==pack(s);}
    replay++;
    string p=paths[i];
    const State* u=startptr;
    State tmp;
    for(char bit:p){tmp=step(*u,bit-'0');u=&tmp;}
    need(u->hash==s.hash);
    bool eq=(u->v==s.v);
    if(saved<cache_limit&&u->cost<=200000){
        auto w=pack(*u);
        if(w.size()<20000){saved+=8*w.capacity()+100;
        cache.emplace(i,move(w));}
    }
    return eq;
}
static int visit(const State&s,string path){
    if(prune&&!path.empty()){
        // To get an odd extension with A<L every low residue of the start
        // must be blocked. One full offset kills the entire proposed slope.
        bool keep=false;
        for(const auto& line:chains){
            bool ok=true;
            for(int j:line)if(s.v[j].empty()){ok=false;break;}
            if(ok){keep=true;break;}
        }
        if(!keep)return accept(s)?2:1;
    }
    auto &ids=bucket[s.hash];
    for(int i:ids)if(same(i,s))return i;
    int j=(int)edges.size();
    need(path.size()<=128);
    ids.push_back(j);
    edges.push_back({-1,-1});
    tail.push_back(accept(s));paths.push_back(path);
    active.emplace(j,&s);
    if(!j&&prune){
        for(int i=1;i<=2;i++){
            edges.push_back({1,1});tail.push_back(i==2);paths.push_back("terminal");
        }
    }
    if(saved<cache_limit&&s.cost<=size_t(100*K)){
        auto w=pack(s);
        if(w.size()<=256){
            saved+=8*w.capacity()+100;
            cache.emplace(j,move(w));
        }
    }
    for(int b=0;b<2;b++){
        int k=visit(step(s,b),path+char('0'+b));
        edges[j][b]=k;
    }
    active.erase(j);
    return j;
}
// Count accepted paths using live strongly connected components.
// F(z) = sum_{m>=2} N_{L-1}(m) z^(m-2).
static U plus_checked(U a,U b){need(~U(0)-a>=b);return a+b;}
static void count_rows(int n){
    int v=(int)edges.size();
    int s=edges[0][1];
    need(edges[0][0]==0&&s!=0);
    vector<char> ok(v),co(v);
    vector<Row> pred(v);
    Row reach{s},live;ok[s]=true;
    for(size_t i=0;i<reach.size();i++){
        int u=reach[i];
        if(tail[edges[u][1]]){co[u]=true;live.push_back(u);}
        for(int y:edges[u]){
            pred[y].push_back(u);
            if(!ok[y]){ok[y]=true;reach.push_back(y);}
        }
    }
    for(size_t i=0;i<live.size();i++)for(int y:pred[live[i]])if(!co[y]){
        co[y]=true;live.push_back(y);
    }
    need(co[s]);
    Row stack,ord(v,-1),low(v),comp(v,-1);
    int clock_=0;
    vector<Row> parts;
    function<void(int)> dfs=[&](int u){
        low[u]=ord[u]=clock_++;
        stack.push_back(u);
        for(int x:edges[u])if(co[x]){
            if(ord[x]<0){dfs(x);low[u]=min(low[u],low[x]);}
            else if(comp[x]==-1)low[u]=min(low[u],ord[x]);
        }
        if(low[u]==ord[u]){
            int k=(int)parts.size();
            parts.emplace_back();
            do{
                int w=stack.back();stack.pop_back();
                comp[w]=k;parts.back().push_back(w);
            }while(parts.back().back()!=u);
        }
    };
    dfs(s);
    need(size_t(clock_)==live.size());
    vector<int> rank,acyclic;
    vector<map<int,int>> denom;
    map<int,int> hist;
    for(int j=0;j<(int)parts.size();j++){
        const auto& p=parts[j];
        int cycles=0,r=0,a=0;
        map<int,int> q;
        for(int x:p){
            int own=0;
            for(int y:edges[x])if(co[y]){
                int k=comp[y];need(k>=0&&k<=j);
                if(k==j){own++;continue;}
                r=max(r,rank[k]);a=max(a,acyclic[k]);
                for(auto [b,t]:denom[k])q[b]=max(q[b],t);
            }
            need(own<=1);
            cycles+=own;
        }
        need(cycles==(int)p.size()||(cycles==0&&p.size()==1));
        if(cycles){hist[cycles]++;q[cycles]++;r++;}
        else a++;
        rank.push_back(r);acyclic.push_back(a);denom.push_back(move(q));
    }
    int first=comp[s],height=acyclic[first],d=0;
    auto mainq=denom[first];
    cout<<"n "<<n<<" reachable "<<reach.size()<<" live "<<live.size()<<" rank "<<rank[first]<<" acyclic "<<height<<endl;
    cout<<"cycle_counts";
    for(auto [b,k]:hist)cout<<" "<<b<<"^"<<k;
    cout<<endl<<"denominator";
    for(auto [b,k]:mainq){cout<<" "<<b<<"^"<<k;d+=b*k;}
    // On a fixed component path, the non-loop moves are at most
    // #acyclic + sum of the cycle lengths. After clearing each
    // denominator the numerator degree is therefore <= d+height.
    cout<<endl<<"degree_bound "<<d+height<<endl;
    vector<U> g(v),h(v);
    for(int i:live)g[i]=tail[edges[i][1]]?1:0;
    cout<<"coefficients";
    for(int j=0;j<=max(59,d+height+5);j++){
        cout<<" "<<g[s];
        for(int i:live)h[i]=plus_checked(g[edges[i][0]],g[edges[i][1]]);
        g.swap(h);
    }
    cout<<endl;
}
int main(int argc,char**argv){
    if(argc<2||argc>3){cerr<<"pass L (counts for n=L-1), optional --full"<<endl;return 1;}
    int n=stoi(argv[1]);
    if(argc==3){need(string(argv[2])=="--full");prune=false;}
    auto tic=chrono::steady_clock::now();
    init(n);
#ifdef __AVX2__
    // Check the vector transformation against all single-coordinate cases.
    if(K>=4){
        vector<U> x(K),y(K),w(K);
        for(int i=0;i<K;i++){x[i]=MAGIC*(1+i);y[i]=~(MAGIC*(i+13));}
        for(int z=0;z<256;z++)for(int q:{0,K-4}){
            fill(w.begin(),w.end(),0);
            wide_step(x.data(),y.data(),w.data(),unsigned(z+64*q));
            for(int i=0;i<K;i++)need(w[i^(z>>6)^q]==shuffle_bits(x[i]&y[i],z&63));
        }
    }
#endif
    State s=root();
    startptr=&s;
    int i=visit(s,"");
    need(i==0);
    auto sec=chrono::duration<double>(chrono::steady_clock::now()-tic).count();
    cout<<"L="<<n<<" offsets "<<offset.size()<<" chains "<<chains.size()<<" states "<<edges.size()<<" seconds "<<sec<<endl;
    cout<<"replay "<<replay<<" cache "<<from_cache<<" active "<<active_hits<<" scanned "<<scanned<<" saved_MB "<<(saved>>20)<<endl;
    cache.clear();bucket.clear();
    count_rows(n-1);
}
