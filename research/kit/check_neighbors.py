"""Check the neighbor-law examples against integer arithmetic only.

The large examples test the typical formula, not the actual minimization.
"""
from tm_predict import prediction,read,last
from tm_direct import need
from fractions import Fraction
from collections import Counter

def one(n):
    d,Q,m,_,s,_=prediction(n)
    e,R,t,_,r,_=prediction(n+1)
    k=Q.bit_length()-R.bit_length()
    need(k>=0 and Q==R<<k)
    if k==0:
        need(m==t and s==-r and abs(d-e)==2*m)
    else:
        need(e<d and m!=t<<k)
        if n>=100 and 4*(1<<k)<n:
            need((d>(e<<(2*k)))==(m>(t<<k)),n,k)
    return d,e,k

def table(lo,hi,verified=None):
    hist=Counter()
    for n in range(lo|1,hi,2):
        d,e,k=one(n)
        if verified is not None:
            d0,e0=verified[n][0],verified[n+1][0]
            hist['both']+=(d,e)==(d0,e0)
            d,e=d0,e0
        hist['all']+=1
        hist['fall']+=d>e
        hist['over8']+=d>8*e
        hist['over16']+=d>16*e
        hist['over32']+=d>32*e
        hist['over64']+=d>64*e
        hist['formula-sameQ']+=k==0
        hist['formula-r1']+=k==1
        hist['formula-r2']+=k==2
        hist['formula-r3']+=k==3
        hist['formula-r4+']+=k>=4
    print(lo,hi,"minima" if verified is not None else "formula",dict(hist),flush=True)
    return hist

def proof():
    # Piecewise affine integration over a period in the variable
    # y=(scaled distance from the odd central gridpoint).
    oneF=Fraction(1)
    def positive(a):return max(0,a)
    def f(v):return positive(min(v/2,1-v/6)-v/6)
    def g(w):return positive(min(w/6,1-w/2))
    for j in range(768,1537):
        v=Fraction(j,512)
        need(f(v)+v/3==1)
    for j in range(512,1025):
        v=Fraction(j,512)
        need(g(v)+v/6==min(v/3,1-v/3))
    # For k>=1, v=2^k w and 0<=y<=min(v/2,2^k-v/2).
    for k in range(1,6):
        for j in range(0,1537):
            v=Fraction(j,512)
            need(min(v/2,1-v/6)<=2**k-v/2)
            need(v/2<=oneF+v/6)
    print("PASS piecewise integration checks")

if __name__=="__main__":
    proof()
    rows=read()
    h=last(rows)
    table(9,h,rows)
    table(513,h,rows)
    table(9,h)
    for z in [2**27,190000001,210000001,250000001]:
        table(z,z+100000)
