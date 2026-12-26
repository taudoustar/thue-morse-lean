// Exhaustive meet-in-the-middle for long monochromatic progressions.
// C++17, no dependencies. Example for all odd d <= 544210425:
//   c++ -O3 -std=c++17 -pthread tm_min_wide.cpp -o tm_min_wide
//   ./tm_min_wide 544210425 1024 4096 4096 4 > min-2026.csv
// Optional sixth argument: first d to include (default 1).
// Columns: difference, min(A(d),cap), start of a run of that length.
// Every odd d in range with A(d)>=K+L-1 occurs. No hash-only matches.
// Compile with -DSCALAR to disable the optional eight-row bit packing.
// A different split and/or -DANCHOR_LEN=29 gives an independent rerun.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using U=uint64_t;
using Word=uint32_t;
using Byte=unsigned char;
#ifndef ANCHOR_LEN
#define ANCHOR_LEN 32
#endif
constexpr int L=ANCHOR_LEN;
static_assert(12<=L && L<=32);
using Row=array<int,L>;
using Sequence=array<const Byte*,L>;
static constexpr Word ALL=Word(~Word(0))>>(32-L);
static void need(bool b){if(!b)throw logic_error("minima check failed");}
static int above(int a){int x=1;while(x<=a)x*=2;return x;}
static int lg(int n){int k=0;while(n>1){k++;n/=2;}return k;}
static bool pow2(int n){return n>0 && (n&(n-1))==0;}
static unsigned parity(U x){
    x^=x>>32;x^=x>>16;x^=x>>8;x^=x>>4;
    return (0x6996u>>(x&15))&1;
}
static Word normalized(Word x){return x^((Word(0)-(x&1))&ALL);}
static inline U get8(const Byte* a){
    U u;
    memcpy(&u,a,8);
    return u;
}
// For eight consecutive inputs, pack the colors of eight samples in
// the eight bits of each byte. All entries are either zero or one.
static inline U group8(const Byte*const* f,int j){
    U a=get8(f[0]+j) | get8(f[1]+j)<<1;
    U b=get8(f[2]+j) | get8(f[3]+j)<<1;
    U c=get8(f[4]+j) | get8(f[5]+j)<<1;
    U d=get8(f[6]+j) | get8(f[7]+j)<<1;
    return a | (b<<2) | (c<<4) | (d<<6);
}
template<class F> static inline void words(const Sequence& f,int n,F add){
    int j=0;
#if !defined(SCALAR) && ANCHOR_LEN==32
    const uint16_t test=1;
    if(*reinterpret_cast<const Byte*>(&test)==1){
        for(;j+8<=n;j+=8){
            U v0=group8(f.data(),j),v1=group8(f.data()+8,j);
            U v2=group8(f.data()+16,j),v3=group8(f.data()+24,j);
            for(int k=0;k<8;k++){
                Word r=Word(v0&255) | (Word(v1&255)<<8) | (Word(v2&255)<<16) | (Word(v3&255)<<24);
                add(j+k,normalized(r));
                v0>>=8;v1>>=8;v2>>=8;v3>>=8;
            }
        }
    }
#endif
    for(;j<n;j++){
        Word w=0;
        for(int i=0;i<L;i++)w|=Word(f[i][j])<<i;
        add(j,normalized(w));
    }
}
static U limitD,firstD;
static int K,B,P,Dmin,Dmax,cap,target,shiftK;
static vector<Byte> t[2];
static vector<Row> rows;
static vector<int> sizes;
static int numHigh,bucketCount;
static atomic<int> nextRow{0},finished{0};
static chrono::steady_clock::time_point startTime;
static unique_ptr<atomic<Word>[]> full;
struct Best {int count=0;U start=0;};
static bool better(Best a,Best b){
    return a.count>b.count || (a.count==b.count&&a.start<b.start);
}
struct Stats {
    U highs=0,lows=0,raw=0,longHits=0;
    map<U,Best> best;
    void record(U d,int n,U x){
        n=min(cap,n);
        if(n<target)return;
        Best b={n,x};
        if(better(b,best[d])){
            for(int j=0;j<n;j++)need(parity(x+U(d)*j)==parity(x));
            best[d]=b;
            if(n>=cap)full[(d-firstD)/64].fetch_or(Word(1)<<((d/2)%32),memory_order_relaxed);
        }
    }
    void merge(const Stats& s){
        highs+=s.highs;lows+=s.lows;raw+=s.raw;longHits+=s.longHits;
        for(auto &e:s.best)if(better(e.second,best[e.first]))best[e.first]=e.second;
    }
};
static void init(){
    P=K*B;need(limitD/P<=1000);Dmax=int(limitD/P);Dmin=int(firstD/P);target=K+L-1;shiftK=lg(K);
    need(Dmax<=1000 && target<=cap);
    full.reset(new atomic<Word>[(limitD-firstD)/64+1]);
    for(U i=0;i<=(limitD-firstD)/64;i++)full[i].store(0,memory_order_relaxed);
    numHigh=0;
    for(int a=0;a<=Dmax;a++){
        // High offsets i*a+c_i are at most (L-1)*(a+1).
        int m=above((L-1)*(a+1));
        need(2*m<=65536);
        sizes.push_back(m);if(a>=Dmin)numHigh+=2*m;
    }
    bucketCount=above(numHigh);
    int n=max({B,K,4*sizes.back()});
    for(int j=0;j<n;j++){
        t[0].push_back(Byte(parity(j)));
        t[1].push_back(Byte(1^parity(j)));
    }
    Row root={};
    set<Row> vis{root};
    rows.push_back(root);
    for(size_t j=0;j<rows.size();j++){
        Row c=rows[j];
        for(int b:{0,1})for(int e:{0,1}){
            Row u;
            for(int i=0;i<L;i++)u[i]=(c[i]+i*b+e)/2;
            if(vis.insert(u).second)rows.push_back(u);
        }
    }
}
// At an anchor with residue x modulo V=M*P the high quotient H is
// unknown. For each whole or partial V block, the required relative
// color of H+j must be constant until the run first fails.
struct Piece {int needColor,len;};
static int traverse(U x,U d,U V,int direction,int n,
                    Piece* pieces,int room){
    const unsigned color=parity(x);
    auto a=pieces;
    int cur=0;
    *a={0,0};
    U y=x;
    for(int j=0;j<n;j++){
        if(direction<0){
            if(y<U(d)){y+=V;cur++;}
            y-=d;
        }else{
            if(y>=U(cur+1)*V)cur++;
        }
        U r=direction>0?y-U(cur)*V:y;
        int v=int(color^parity(r));
        if(cur>int(a-pieces)){
            need(cur==int(a-pieces)+1 && cur<room);
            *++a={v,0};
        }
        if(a->needColor!=v)break;
        a->len++;
        if(direction>0)y+=d;
    }
    return int(a-pieces)+1;
}
static int usable(int H,int step,const Piece* p,int n){
    int r=0;int b=int(parity(H));
    for(int j=0;j<n;j++){
        int h=H+j*step;
        if(h<0 || (int(parity(h))^b)!=p[j].needColor)break;
        r+=p[j].len;
    }
    return r;
}
static int total(const Piece* p,int n){int r=0;for(int i=0;i<n;i++)r+=p[i].len;return r;}

struct Entry{Word key;unsigned az;int next;};
struct Worker{
    Stats stats;
    vector<Entry> pool;
    vector<int> heads;
    vector<Piece> right,left;
    Worker():pool(numHigh),heads(bucketCount),right(cap/(L-1)+4),left(right.size()){}
    static unsigned idx(Word x){
        x^=x>>16;x*=0x7feb352du;x^=x>>15;
        return x&unsigned(bucketCount-1);
    }
    void extend(U d,unsigned z,int v){
        if(full[(d-firstD)/64].load(memory_order_relaxed)&(Word(1)<<((d/2)%32)))return;
        int M=sizes[d/P];
        U V=U(P)*M;
        U x=U(z%M)*P+v*K;
        // A run of at most cap terms has some representative beginning
        // below 2*W, W a power of two strictly larger than (cap-1)*d.
        // Its first multiple of K is then below 3*W.
        int nr=traverse(x,d,V,1,cap,right.data(),int(right.size()));
        int rr=total(right.data(),nr);
        need(rr>=L);
        int nl=traverse(x,d,V,-1,K-1,left.data(),int(left.size()));
        if(rr+total(left.data(),nl)<target)return;
        stats.longHits++;
        U bound=U(cap-1)*d,W=1;
        while(W<=bound)W*=2;
        const int Hmax=int((3*W+V-1)/V);
        for(int H=0;H<Hmax;H++){
            int l=usable(H,-1,left.data(),nl);
            if(l+rr<target)continue;
            int r=usable(H,1,right.data(),nr);
            if(l+r>=target){
                stats.record(d,l+r,U(H)*V+x-U(l)*d);
                if(l+r>=cap)return;
            }
        }
    }
    void process(const Row& c){
        // Project the feasible polygon onto the odd residue r.
        int lo=1,hi=P-1;
        for(int i=1;i<L;i++)for(int j=0;j<i;j++){
            int q=i-j,e=c[i]-c[j];
            if(e>0)lo=max(lo,(e-1)*P/q+1);
            hi=min(hi,((e+1)*P-1)/q);
        }
        lo|=1;
        if(lo>hi)return;
        fill(heads.begin(),heads.end(),-1);
        int used=0;
        Sequence f;
        for(int a=Dmin;a<=Dmax;a++){
            for(int i=0;i<L;i++)f[i]=t[0].data()+i*a+c[i];
            unsigned prefix=unsigned(a)<<16;
            words(f,2*sizes[a],[&](int z,Word key){
                auto k=idx(key);
                pool[used]={key,prefix|unsigned(z),heads[k]};
                heads[k]=used++;
            });
        }
        need(used==numHigh);
        stats.highs+=used;
        for(int r=lo;r<=hi;r+=2){
            int v0=0,v1=B-1;
            Row p;
            for(int i=0;i<L;i++){
                int a=((i*r)>>shiftK)-c[i]*B;
                p[i]=a;
                v0=max(v0,-a);v1=min(v1,B-1-a);
            }
            if(v0>v1)continue;
            for(int i=0;i<L;i++){
                int b=t[0][(i*r)&(K-1)];
                f[i]=t[b].data()+(v0+p[i]);
            }
            stats.lows+=v1-v0+1;
            words(f,v1-v0+1,[&](int j,Word key){
                for(int p=heads[idx(key)];p>=0;p=pool[p].next){
                    if(pool[p].key!=key)continue;
                    unsigned az=pool[p].az;
                    U d=U(az>>16)*P+r;
                    if(d<firstD || d>limitD)continue;
                    ++stats.raw;
                    extend(d,az&65535,v0+j);
                }
            });
        }
    }
    void run(){
        for(;;){
            int i=nextRow.fetch_add(1);
            if(i>=int(rows.size()))break;
            process(rows[i]);
            int now=finished.fetch_add(1)+1;
            if(now%200==0 || now==int(rows.size())){
                auto dur=chrono::duration<double>(chrono::steady_clock::now()-startTime).count();
                cerr<<"processed "<<now<<" / "<<rows.size()<<" in "<<dur<<" s"<<endl;
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc!=6 && argc!=7){cerr<<"Arguments: limitD K B cap threads [firstD]. K and B are powers of 2."<<endl;return 1;}
    limitD=stoull(argv[1]);K=stoi(argv[2]);B=stoi(argv[3]);cap=stoi(argv[4]);
    int threads=stoi(argv[5]);
    firstD=argc==7?stoull(argv[6]):1;
    need(firstD>=1 && firstD<=limitD && (firstD&1));
    need(limitD>0 && limitD<=10000000000ULL && pow2(K)&&pow2(B));
    need(U(K)*B>=2 && U(K)*B<=(1u<<25) && cap<=1000000 && cap>0);
    need(1<=threads && threads<=16);
    startTime=chrono::steady_clock::now();
    init();
    cerr<<"first "<<firstD<<" limit "<<limitD<<" K "<<K<<" B "<<B<<" L "<<L<<" target "<<target
        <<" cap "<<cap<<" offsets "<<rows.size()<<" high_per_row "<<numHigh<<endl;
    vector<Worker> team(threads);
    vector<thread> running;
    for(int i=0;i<threads;i++)running.emplace_back([&,i](){team[i].run();});
    for(auto &w:running)w.join();
    Stats all;
    for(auto &w:team)all.merge(w.stats);
    need(all.lows==U(P/2)*B);
    cerr<<"highs "<<all.highs<<" lows "<<all.lows<<" matched "<<all.raw
        <<" extended "<<all.longHits<<" found "<<all.best.size()<<endl;
    cout<<"d,capped_length,start"<<endl;
    for(auto [d,b]:all.best)cout<<d<<","<<b.count<<","<<b.start<<"\n";
    return 0;
}
