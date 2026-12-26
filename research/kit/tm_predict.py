"""Compare the generic formula with the proven minima. Standard library.

Examples: python tm_predict.py 2026 915 1000000000000
          python tm_predict.py --summarize
The fallback for a value not in the CSV is a prediction, not a certificate.
"""
from pathlib import Path
from argparse import ArgumentParser
from fractions import Fraction
from csv import DictReader
from tm_direct import need,t
ROOT=Path(__file__).resolve().parent

def prediction(n):
    """Return (candidate odd d, dyadic Q, odd multiplier, quotient, sign, remainder)."""
    if not isinstance(n,int) or n<9:raise ValueError("n must be an integer >=9")
    u=n-4
    ell=1 if n%2 else 3
    Q=1
    while Q//(u-ell)==Q//u:Q*=2
    m=Q//u+1
    p,h=divmod(Q,m)
    s0=1 if ((p+3+p%2)*m+1)%4==2 else -1
    s=s0 if p==n-5 else -s0
    expected=p+5 if s==s0 else p+6+p%2
    need(expected==n and m%2==1 and Q//(u-ell)==m and u-ell<=p<u)
    need(Q*ell<2*u*(u-ell))
    return m*(Q+s),Q,m,p,s,h

def read():
    rows={}
    with (ROOT/"minima.csv").open(encoding="utf-8-sig") as f:
        for r in DictReader(f):
            n,d,x=(int(r[k]) for k in ('n','minimum_odd_d','one_start'))
            need(n not in rows and Fraction(d,n**3)==Fraction(r['exact_ratio_d_over_n_cubed']))
            rows[n]=(d,x)
    return rows

def last(rows):
    k=4
    while k in rows:k+=1
    return k-1

def group(rows,lo,hi,parity=None):
    a=[n for n in range(lo,hi+1) if parity is None or n%2==parity]
    v=[(rows[n][0],prediction(n)[0],prediction(n)[-1]) for n in a]
    equal=sum(d==q for d,q,_ in v)
    below=sum(d<q for d,q,_ in v)
    above=sum(d>q for d,q,_ in v)
    return len(a),equal,below,above,sum(h>32 for d,q,h in v),sum(h>32 and d==q for d,q,h in v)

def check(rows):
    hi=last(rows)
    need(hi>=914 and rows[2026][0]==prediction(2026)[0]==544210425)
    need(group(rows,512,782)[:2]==(271,247))
    print("complete 4.."+str(hi),"verified lengths",len(rows))
    print("lo hi parity total equal D-less D-more large-rem large-rem-equal")
    for lo,end in [(9,31),(32,63),(64,127),(128,255),(256,511),(512,914),(512,1023),(1024,hi),(512,hi),(9,hi)]:
        if end>hi or end<lo:continue
        for parity in [None,1,0]:
            print(lo,end,("any" if parity is None else "odd" if parity else "even"),*group(rows,lo,end,parity))
    # Test the interval search against a different loop over the multiplier
    # and the two possible signs. The generic model may fail on real d.
    for n in range(9,8193):
        d,Q,m,p,s,h=prediction(n)
        q=1
        while q<=Q:
            for k in range((q//(n-4)+1)|1,q//(n-(5 if n%2 else 7))+1,2):
                r=q//k
                for e in (-1,1):
                    goal=r+5 if ((r+3+(r%2))*k+e)%4==2 else r+6+(r%2)
                    if goal==n:need((q,k,r,e)==(Q,m,p,s))
            q*=2
    print("PASS formula scan, n=9..8192")
    print("largest ratios in complete range")
    for b in [0,1]:
        print("odd" if b else "even",sorted([(Fraction(rows[n][0],n**3),n,rows[n][0]) for n in range(4,hi+1) if n%2==b],reverse=True)[:5])

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("length",nargs="*",type=int)
    p.add_argument("--summarize",action="store_true")
    arg=p.parse_args()
    rows=read()
    if arg.summarize or not arg.length:check(rows)
    for n in arg.length:
        if n<1:raise ValueError("length must be positive")
        print("n =",n)
        if n in (1,3):
            print("no such positive odd difference")
            continue
        if n in rows:
            d,x=rows[n]
            need(all(t(x+i*d)==t(x) for i in range(n)))
            print("verified D =",d,"start =",x,"color =",t(x))
        else:
            print("no verified minimum in this table")
        if n>=9:
            est,Q,m,q,s,h=prediction(n)
            print("prediction =",est,"(Q,m,p,s,h) =",(Q,m,q,s,h))
            if n in rows:print("matches" if d==est else "exception")
if __name__=="__main__":main()
