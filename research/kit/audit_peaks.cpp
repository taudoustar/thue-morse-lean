// Independent verification of the two finite-state gaps. C++17.
// c++ -O3 -std=c++17 audit_peaks.cpp -o audit_peaks
// No probabilistic matches: sets are sorted vectors and all keys are compared.
// Initial sets use actual words at two high quotients for every high step.
// The small-d tests use a direct scan with bit-parallel rejection.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;

constexpr int L=15;
constexpr int F=30;
constexpr int G=60;
using Carry=array<int,L>;
using Word=uint16_t;
using Family=vector<Word>;
using Row=vector<int>;
using Triple=tuple<int,int,int>;
static void check(bool ok) { if (!ok) throw logic_error("failed audit"); }
static unsigned t(unsigned n) {
    unsigned c=0;
    while(n) { c^=1; n&=n-1; }
    return c;
}
static int odd(int n){while(n%2==0) n/=2; return n;}
static int nextpow(int n){int x=1;while(x<=n)x*=2;return x;}

template<typename T>
struct Index{
    map<T,int> dic;
    vector<T> data;
    int add(T v){
        int z=(int)data.size();
        auto q=dic.emplace(v,z);
        if(q.second) data.push_back(move(v));
        return q.first->second;
    }
};

struct Rule { int x,y; Word mask; };
static Index<Carry> carries;
static vector<array<Rule,2>> rules;
static Index<Family> families;
static Index<Row> rows;
static vector<array<int,2>> edges;

static void build_carries(){
    carries.add(Carry{});
    for(int j=0;j<(int)carries.data.size();j++){
        Carry c=carries.data[j];
        array<Rule,2> rules_j;
        for(int b=0;b<2;b++){
            Carry x{},y{};
            unsigned w=0;
            for(int i=1;i<L;i++){
                int z=c[i]+b*i;
                x[i]=z/2; y[i]=(z+1)/2;
                w=2*w+z%2;
            }
            rules_j[b]={carries.add(x),carries.add(y),Word(w)};
        }
        rules.push_back(rules_j);
    }
    check(rules.size()==346);
}

static int initial(int d){
    const int U=nextpow((L-1)*(d+1));
    vector<int> tm(3*U);
    for(int i=0;i<3*U;i++)tm[i]=int(t(i));
    Row s;
    for(const auto &c:carries.data){
        Family f;
        for(int x=0;x<2*U;x++){
            unsigned w=0;
            for(int i=1;i<L;i++) w=2*w+(tm[x]^tm[x+i*d+c[i]]);
            f.push_back(Word(w));
        }
        sort(f.begin(),f.end());
        f.erase(unique(f.begin(),f.end()),f.end());
        s.push_back(families.add(move(f)));
    }
    return rows.add(move(s));
}
static int child(Row s,int b){
    Row r;
    for(const auto& pair:rules){
        auto q=pair[b];
        Family f;
        const auto& x=families.data[s[q.x]];
        const auto& y=families.data[s[q.y]];
        set_intersection(x.begin(),x.end(),y.begin(),y.end(),back_inserter(f));
        for(auto& w:f) w^=q.mask;
        sort(f.begin(),f.end());
        r.push_back(families.add(move(f)));
    }
    return rows.add(move(r));
}

static bool good(int state){
    const auto& f=families.data[rows.data[edges[state][1]][0]];
    return !f.empty()&&f.front()==0;
}
static set<int> small;
static set<pair<int,int>> stable;

static void audit_graph(){
    build_carries();
    vector<pair<int,int>> front;
    for(int d=F;d<G;d++) front.emplace_back(initial(d),d);
    for(int j=0;j<(int)rows.data.size();j++){
        int x=child(rows.data[j],0);
        int y=child(rows.data[j],1);
        edges.push_back({x,y});
    }
    int n=(int)edges.size();
    vector<bool> live(n);
    for(int i=0;i<n;i++) live[i]=good(i);
    for(int rep=0;rep<n;rep++)
        for(int i=0;i<n;i++) if(live[edges[i][0]]||live[edges[i][1]])live[i]=true;
    cout<<"states "<<n<<", live "<<count(live.begin(),live.end(),true)<<endl;
    check(n==712&&count(live.begin(),live.end(),true)==211);
    for(int k=1;k<=9;k++){
        int P=1<<k;
        vector<pair<int,int>> next;
        set<Triple> triples;
        int countgood=0;
        for(auto [s,d]:front)if(live[s]){
            if(good(s)){
                countgood++;
                if(k>=6&&k<9)small.insert(2*d+1);
            }
            if(k==9){
                int M=(2*d+P/2)/P;
                int z=d-M*(P/2);
                check(-15<=z&&z<=15);
                triples.emplace(s,M,z);
                if(good(s))stable.emplace(M,2*z+1);
            }
            for(int b:{0,1})if(live[edges[s][b]]) next.emplace_back(edges[s][b],2*d+b);
        }
        cout<<"k "<<k<<", survivors "<<countgood<<endl;
        if(k==9){
            check(triples.size()==120);
            set<Triple> forward;
            for(auto [s,M,z]:triples)
                for(int b:{0,1})if(live[edges[s][b]]) forward.emplace(edges[s][b],M,2*z+b);
            check(forward==triples);
        }
        front=move(next);
    }
    set<pair<int,int>> target;
    for(int M=F;M<=G;M+=2){
        if(M>F)target.emplace(M,-odd(M));
        if(M<G)target.emplace(M,odd(M));
    }
    check(stable==target&&small.size()==52);
}

using U=uint64_t;
// Return whether there is any run at all, using two complete quotient types.
static int first(int d,int len){
    int B=nextpow(d*(len-1));
    check(B>=1);
    int words=(2*B+63)/64;
    vector<U> tm(2*words+2);
    for(int i=0;i<64;i++) tm[0]|=U(t(i))<<i;
    for(int i=1;i<(int)tm.size();i++)tm[i]=t(i)?~tm[0]:tm[0];
    for(int w=0;w<words;w++){
        U live=B>=32?~U(0):((U(1)<<(2*B))-1);
        for(int i=1;i<len&&live;i++){
            int p=w+(d*i)/64,b=(d*i)%64;
            U other=tm[p]>>b;
            if(b)other|=tm[p+1]<<(64-b);
            live&=~(other^tm[w]);
        }
        if(live){
            int b=0;
            while(!(live&1)){b++;live>>=1;}
            return 64*w+b;
        }
    }
    return -1;
}
static int exponent(int n){
    if(n<4||(n&(n-1)))return -1;
    int k=0;
    while(n>1)n/=2,k++;
    return k;
}
static bool form(int d,int m){
    return d%m==0&&(exponent(d/m-1)>0||exponent(d/m+1)>0);
}
static void bound(int d,int m,bool equality){
    int w=m*m;
    int top=d/w+5;
    check(first(d,top+1)<0);
    bool hits=(d%w==0&&first(d,top)>=0);
    check(hits==equality);
}
static void audit_one(int d){
    if(form(d,1))return;
    if(d<=105){check(first(d,d+1)<0);return;}
    int k1=exponent(d/3-1),k2=exponent(d/3+1);
    bool hit=d%3==0&&((k1>=2&&k1%2==1)||(k2>=2&&k2%2==0));
    // For m=3, the proved endpoint table applies once Q>=720.
    if(!form(d,3)||d<=3*721)bound(d,3,hit);
    if(d<=417||form(d,3))return;
    int k=exponent(d/5+1);
    hit=d%5==0&&k>=2&&k%4==0;
    if(!form(d,5)||d<=5*2001)bound(d,5,hit);
}
int main(){
    audit_graph();
    check(first(105,42)==12183&&first(105,43)<0);
    check(first(417,28)==7308&&first(417,29)<0);
    for(int d=3;d<1920;d+=2)audit_one(d);
    for(int d:small)audit_one(d);
    int c=0;
    for(auto [M,b]:stable){
        int m=odd(M),Q=512*(M/m),R=nextpow(m);
        if(m<7){check(Q>=80*m*m);continue;}
        check(m*m*(Q-1)>25*(Q+(8*R-4)*m));
        for(;Q/m<=4*R;Q*=2){
            int d=Q*m+b;
            check(first(d,256)<0&&d>25*250);c++;
        }
    }
    cout<<"PASS: graph, gaps, sharp thresholds and "<<c<<" residual checks."<<endl;
}
