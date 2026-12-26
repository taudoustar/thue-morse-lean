// Certificates for the cubic upper bound. Standalone C++17.
// c++ -std=c++17 -O3 tm_cubic.cpp -o tm_cubic
// ./tm_cubic 128 256 1000 2026      or    ./tm_cubic --range 50 500
//
// A successful row proves A(d)=n by the block and endpoint argument.
// Failure only means that this sufficient test was inconclusive.
// Hashes are used one way: equal signatures must have equal keys.
// A hash collision is harmless. We check off-diagonal ties directly.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;

static void require(bool ok) {
    if(!ok) throw logic_error("failed certificate check");
}
static int t(U x){
    x ^= x >> 32; x ^= x >> 16; x ^= x >> 8; x ^= x >> 4;
    return (0x6996u >> (x&15)) & 1;
}
static int vp(U y){
    require(y!=0);
    int bit=0;
    while(!(y&1)){bit^=1;y>>=1;}
    return bit;
}
static U nextpow(U y){
    U r=1;
    while(r<=y)r<<=1;
    return r;
}

struct Item {
    U key;
    uint32_t residue;
    bool operator<(const Item& b) const {return key<b.key;}
};
// Exact fallback for accidental equal hashes away from the diagonal.
// The first floor(n/2) entries of either the initial piece or the next
// piece lie in a single block. Test each off-diagonal match by lifting
// the high position, then check the whole proposed length n+1 directly.
static bool check_off_diagonal(const vector<Item>& tab,U Q,U m,U L,U T,int s,U n){
    auto goes=[&](U j,U h,U i0){
        U low0=i0?Q+j-i0*m:j;
        if(low0>=Q)return false;
        U back=i0?i0*m+s:0;
        if(h<back || h-back>=4*Q)return false;
        U x=(h-back)*Q+(s>0?low0:Q-1-low0);
        U d=m*(Q+s);
        for(U i=1;i<=n;i++)if(t(x+i*d)!=t(x))return false;
        return true;
    };
    require(n*m+2<2*Q && (n+1-L)*m+1<Q);
    for(size_t q=0;q<tab.size();){
        size_t e=q+1;
        while(e<tab.size() && tab[e].key==tab[q].key)++e;
        for(size_t ii=q;ii<e;ii++){
            U j=tab[ii].residue;
            if(j+(L-1)*m>=Q)continue;
            for(size_t jj=q;jj<e;jj++){
                U u=tab[jj].residue;
                if(j%T==u%T)continue;
                for(U h=u%Q;h<5*Q;h+=Q){
                    if(goes(j,h,0))return false;
                    if(j<m)for(U i=1;i<=n+1-L;i++)if(goes(j,h,i))return false;
                }
            }
        }
        q=e;
    }
    return true;
}
static bool used_fallback;
// First try to show that if length-L words agree up to a common flip,
// their starts are congruent modulo T. Since (L-1)m<Q,
// every input word has a representative starting below 2Q,
// of the same residue modulo Q and possibly flipped in color.
static bool aligned(U Q,U m,U L,U T,int s,U n){
    used_fallback=false;
    require((L-1)*m<Q && Q%T==0 && T>4*m);
    vector<Item> tab;
    tab.reserve(2*Q);
    constexpr U base=0x9e3779b185ebca87ULL;
    U scale=1;
    for(U j=0;j<L;j++)scale*=base;
    auto sign=[](U x)->U{return t(x)?U(-1):U(1);};
    for(U r=0;r<m;r++){
        U h=0;
        for(U j=0;j<L;j++)h=h*base+sign(r+j*m);
        for(U x=r;x<2*Q;x+=m){
            tab.push_back({min(h,0-h),uint32_t(x)});
            h=h*base+sign(x+L*m)-sign(x)*scale;
        }
    }
    require(tab.size()==2*Q);
    sort(tab.begin(),tab.end());
    for(size_t i=1;i<tab.size();i++){
        if(tab[i].key==tab[i-1].key && tab[i].residue%T!=tab[i-1].residue%T){
            used_fallback=true;
            return check_off_diagonal(tab,Q,m,L,T,s,n);
        }
    }
    return true;
}

// Best number of terms outside one end of the central Q-block.
// The adjacent high difference can be 0 or 1, fixed along this end.
static U edge(U m,int s,U Q,U a){
    U best=0;
    for(int color=0;color<2;color++){
        U len=0;
        for(;len<4;len++){
            U b=a+len*m-(s<0);
            if(b ? vp(b)!=color : vp(Q)!=0)break;
        }
        require(len<4);
        best=max(best,len);
    }
    return best;
}
static U upper(U m,int s,U Q){
    U best=0;
    for(U r=0;r<m;r++){
        U c=1+(Q-1-r)/m;
        U lend=m-r, rend=r+c*m-Q+1;
        best=max(best,c+edge(m,s,Q,lend)+edge(m,s,Q,rend));
    }
    return best;
}

struct Certificate { U n,Q,m,d,x,T,L; int s; };
static bool make_one(U n,U Q,U m,Certificate &out){
    U p=n-5;
    if(m<11 || !(m&1) || Q/m!=p || Q%m<=8)return false;
    U T=nextpow(4*m);
    if(Q<T)return false;
    int s=(((p+3+(p&1))*m)%4==1)?1:-1;
    require(((p+3+(p&1))*m+s)%4==2);
    U r=1;
    while((2*m-r-(s<0))%8!=4)++r;
    require(r<=8 && r<Q%m);
    U b=r+m-Q%m+1-(s<0);
    U H=vp(b)?2:6;
    U d=m*(Q+s);
    U x=H*(Q*Q/2)+(s<0)*(Q-1)+r*(Q+s)-3*d;
    require(x>=d);
    for(U i=1;i<n;i++)require(t(x+i*d)==t(x));
    require(t(x-d)!=t(x) && t(x+n*d)!=t(x));
    require(upper(m,s,Q)==n);
    U L=n/2;
    if(!aligned(Q,m,L,T,s,n))return false;
    out={n,Q,m,d,x,T,L,s};
    return true;
}
static bool search(U n,bool canonicalOnly){
    if(n<16 || n>4096) throw invalid_argument("use 16 <= n <= 4096");
    U p=n-5,top=nextpow(2*n*n-1);
    U begin=canonicalOnly?top:nextpow(11*p-1);
    for(U Q=begin;Q<=top;Q*=2){
        U first=Q/(p+1)+1;
        first|=1;
        for(U m=first;m<=(Q-9)/p;m+=2){
            Certificate w{};
            if(make_one(n,Q,m,w)){
                cout<<n<<",PASS,"<<Q<<","<<m<<","<<w.s<<","<<w.d<<","<<w.x
                    <<","<<w.T<<","<<w.L<<","<<(used_fallback?"extended":"aligned")<<'\n'<<flush;
                return true;
            }
        }
    }
    cout<<n<<",inconclusive,,,,,,,,\n"<<flush;
    return false;
}
int main(int argc,char** argv){
    try{
        if(argc<2)throw invalid_argument("pass lengths or --range lo hi, optionally after --canonical");
        cout<<"n,status,Q,m,sign,d,start,T,test_length,method\n";
        int i=1,miss=0;
        bool canonical=string(argv[1])=="--canonical";
        if(canonical)++i;
        if(i>=argc)throw invalid_argument("no targets supplied");
        if(string(argv[i])=="--range"){
            if(i+3!=argc)throw invalid_argument("--range needs two arguments");
            int a=stoi(argv[i+1]),b=stoi(argv[i+2]);
            if(b<a)throw invalid_argument("invalid interval");
            for(int n=a;n<=b;n++)miss+=!search(n,canonical);
        }else{
            for(;i<argc;i++)miss+=!search(stoi(argv[i]),canonical);
        }
        cerr<<miss<<" inconclusive targets\n";
        return miss?2:0;
    }catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
}
