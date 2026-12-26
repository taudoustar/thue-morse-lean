// Second, independent exhaustion of A(d)>=2026 for all d<=544210425, d odd.
// Compile: c++ -std=c++17 -O3 -pthread audit_2026.cpp -o audit_2026
// Usage: ./audit_2026 4 > at-least-2026.csv
// This program needs no input from the first search. It uses a different
// residue, a different word length, direct scalar parity, a grid of rational
// slopes, three-block representatives, and direct left/right extension.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using Integer=uint64_t;
constexpr int Q=1<<22,K=1024,N=2026,Max=544210425,J=37;
constexpr int A=Max/Q,H=1<<20;
constexpr Integer mask=(Integer(1)<<J)-1;
using Carry=array<int,J>;
static void check(bool b){if(!b)throw logic_error("audit failed");}
static int bit(Integer n){
    n=n-((n>>1)&0x5555555555555555ULL);
    n=(n&0x3333333333333333ULL)+((n>>2)&0x3333333333333333ULL);
    return int(((((n+(n>>4))&0x0f0f0f0f0f0f0f0fULL)*0x0101010101010101ULL)>>56)&1);
}
static Integer normalize(Integer x){return min(x,x^mask);}
static vector<unsigned char> colors;
static int block(int s){
    int p=1;while(p<=s/2)p*=2;
    return p;
}
static vector<Carry> families(){
    // Equal integer parts and the same order of intercept cuts between
    // consecutive Farey fractions. Include all dyadic endpoint slopes.
    constexpr int D=4096;
    static_assert(D>2*J*J);
    set<Carry> table;
    for(int i=1;i<D;i++){
        for(int j=0;j<J;j++){
            int b=(D-((i*j)%D))%D;
            Carry c;
            for(int k=0;k<J;k++)c[k]=(b+k*i)/D;
            table.insert(c);
        }
    }
    return vector<Carry>(table.begin(),table.end());
}
static atomic<int> which(0),done(0);
static unique_ptr<atomic<bool>[]> passed;
struct Item {Integer word;int a,z,next;};
static int slot(Integer v){
    v^=v>>21;
    return int((v*0xb49b8e324747d31fULL)>>(64-20));
}
// A valid run contains a term x=Q*Z+y congruent to K-1 modulo K in
// its first K positions. At least N-K+1 terms must follow, including x.
static Integer extend(int d,int y,int z,int M){
    Integer V=Integer(Q)*M,base=Integer(z%M)*Q+y;
    Integer prev=base+Integer(J-1)*d;
    Integer region=prev/V;
    int symbol=bit(prev%V);
    // The already matched prefix has length J. A change of color within
    // the same V-block would disprove every possible lifted quotient.
    for(int i=J;i<N-K+1;i++){
        prev+=d;
        int t=bit(prev%V);
        if(prev/V==region && symbol!=t)return 0;
        region=prev/V;symbol=t;
    }
    // An N-term run has a representative starting below 3T, where T is
    // the largest dyadic <= (N-1)d. The anchor is then below 5T.
    Integer T=1;
    while(2*T<=Integer(N-1)*d)T*=2;
    for(Integer x=base;x<5*T;x+=V){
        int color=bit(x);
        int right=1;
        while(right<N && bit(x+Integer(right)*d)==color)right++;
        if(right<N-K+1)continue;
        Integer a=x;
        int left=0;
        while(left+right<N && a>=Integer(d) && bit(a-d)==color){a-=d;left++;}
        if(left+right>=N)return a+1;
    }
    return 0;
}
struct Search{
    vector<int> head;
    vector<Item> list;
    map<int,Integer> found;
    Integer highs=0,lows=0,matches=0;
    Search():head(H,-1){list.reserve(1200000);}
    void one(const Carry& c){
        int m[A+1];
        fill(head.begin(),head.end(),-1);
        list.clear();
        for(int a=0;a<=A;a++){
            m[a]=block((J-1)*a+c[J-1]);
            for(int z=0;z<3*m[a];z++){
                Integer w=0;
                int loc=z;
                for(int j=0;j<J;j++,loc+=a)w=w*2+colors[loc+c[j]];
                w=normalize(w);
                int h=slot(w);
                list.push_back({w,a,z,head[h]});
                head[h]=int(list.size())-1;
            }
        }
        highs+=list.size();
        for(int y=K-1;y<Q;y+=K){
            int u=1,v=Q-1;
            for(int j=1;j<J;j++){
                if(c[j]>0)u=max(u,(c[j]*Q-y+j-1)/j);
                v=min(v,((c[j]+1)*Q-y-1)/j);
                if(u>v)break;
            }
            for(int r=u|1;r<=v;r+=2){
                lows++;
                Integer w=0;
                int p=y;
                for(int j=0;j<J;j++,p+=r)w=w*2+colors[p&(Q-1)];
                w=normalize(w);
                for(int h=head[slot(w)];h>=0;h=list[h].next){
                    const Item &item=list[h];
                    if(item.word!=w)continue;
                    int d=item.a*Q+r;
                    if(d>Max)continue;
                    matches++;
                    if(passed[d/2].load(memory_order_relaxed))continue;
                    Integer z=extend(d,y,item.z,m[item.a]);
                    if(z){
                        for(int i=0;i<N;i++)check(bit(z-1+Integer(i)*d)==bit(z-1));
                        passed[d/2].store(true,memory_order_relaxed);
                        found.emplace(d,z-1);
                    }
                }
            }
        }
    }
};
int main(int argc,char**argv){
    int n=argc==1?2:stoi(argv[1]);
    check(n>=1 && n<=16);
    auto start=chrono::steady_clock::now();
    colors.resize(Q);
    for(int i=1;i<Q;i++)colors[i]=colors[i>>1]^(i&1);
    for(int i=0;i<Q;i++)check(colors[i]==bit(i));
    auto all=families();
    passed.reset(new atomic<bool>[Max/2+1]);
    for(int i=0;i<=Max/2;i++)passed[i].store(false,memory_order_relaxed);
    cerr<<"families "<<all.size()<<" workers "<<n<<endl;
    vector<Search> searches(n);
    vector<thread> threads;
    for(int k=0;k<n;k++)threads.emplace_back([&,k](){
        while(true){
            int i=which.fetch_add(1);
            if(i>=int(all.size()))break;
            searches[k].one(all[i]);
            int j=done.fetch_add(1)+1;
            if(j%500==0||j==int(all.size()))
                cerr<<j<<" / "<<all.size()<<" in "
                    <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" s"<<endl;
        }
    });
    for(auto& w:threads)w.join();
    map<int,Integer> out;
    Integer high=0,low=0,hits=0;
    for(auto& s:searches){
        high+=s.highs;low+=s.lows;hits+=s.matches;
        out.insert(s.found.begin(),s.found.end());
    }
    check(low==Integer(Q/2)*(Q/K));
    cerr<<"highs "<<high<<" lows "<<low<<" matched "<<hits<<" found "<<out.size()<<endl;
    cout<<"d,start\n";
    for(auto [d,x]:out)cout<<d<<","<<x<<"\n";
}
