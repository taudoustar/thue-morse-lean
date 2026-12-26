"""Reduce the exact counting series, and query a binary length.

Run 'python counts.py' to rebuild counts.json from layer_*.txt, or
'python counts.py 15 1000000' to query a precomputed series.
The C++ certificates prove the series for all binary lengths >=2.
All lists of polynomial coefficients are in increasing degree.
"""
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from math import lcm, factorial
import json
from tm_direct import need


root=Path(__file__).resolve().parent

def trim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a


def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):r[i+j]+=x*y
    return trim(r)


def one(b):
    return [1]+[0]*(b-1)+[-1]


def quotient(a,b):
    # b has leading coefficient +1 or -1 and constant coefficient 1.
    need(abs(b[-1])==1 and b[0]==1)
    a=list(a)
    q=[0]*max(len(a)-len(b)+1,1)
    while len(a)>=len(b) and any(a):
        k=len(a)-len(b)
        q[k]=a[-1]//b[-1]
        for j,c in enumerate(b):a[k+j]-=q[k]*c
        trim(a)
    return None if any(a) else trim(q)


@lru_cache(maxsize=None)
def cyclo(k):
    p=one(k)
    for d in range(1,k):
        if k%d==0:
            p=quotient(p,cyclo(d))
            need(p is not None)
    return p


def term(A,B,k):
    need(k>=0 and B[0]==1)
    # Multiply by B(-z), then keep the required parity of coefficients.
    while k>0:
        c=[v if i%2==0 else -v for i,v in enumerate(B)]
        T=mul(B,c)
        need(not any(T[1::2]))
        A=mul(A,c)[k%2::2] or [0]
        B=T[::2]
        k//=2
    return A[0]


def series(file):
    line=file.read_text(encoding='utf-8-sig').splitlines()
    meta=line[2].split()
    n,active,live,rank,acyclic=map(int,meta[1::2])
    cmd=' '.join(line[0].split()[:7])
    need(cmd.startswith('L='+str(n+1)+' '))
    forms=[tuple(map(int,w.split('^'))) for w in line[4].split()[1:]]
    bound=int(line[5].split()[-1])
    numbers=list(map(int,line[6].split()[1:]))
    denom=[1]
    factors={}
    for b,j in forms:
        for _ in range(j):denom=mul(denom,one(b))
        for h in range(1,b+1):
            if b%h==0:factors[h]=factors.get(h,0)+j
    need(bound==len(denom)-1+acyclic and len(numbers)>=bound+5)
    P=mul(denom,numbers)
    need(not any(P[bound+1:len(numbers)]))
    numer=trim(P[:bound+1])
    original=(numer,denom)
    reduced={}
    for k,e in sorted(factors.items()):
        c=cyclo(k)
        while e:
            new=quotient(numer,c)
            if new is None:break
            numer=new
            denom=quotient(denom,c)
            need(denom is not None)
            e-=1
        if e:reduced[k]=e
    need(mul(numer,original[1])==mul(denom,original[0]))
    p=[1]
    for k,e in reduced.items():
        for _ in range(e):p=mul(p,cyclo(k))
    need(p==denom and reduced[1]==max(reduced.values())==rank)
    period=lcm(*reduced.keys())
    q=denom
    for _ in range(rank):q=quotient(q,[1,-1])
    lead=Fraction(sum(numer),factorial(rank)*sum(q))
    need(lead>0)
    # Verify a sample of initial values and the exact eventual recurrence.
    for k,v in enumerate(numbers):
        need(v==term(numer,denom,k),n,k)
    # All roots have order dividing period and multiplicity <=rank.
    # Coefficient index is m-2. The rank-th forward difference at m
    # equals a coefficient of A(z)(1-z^period)^rank/B(z).
    m0=max(2,3+len(numer)-len(denom))
    return {'n':n,'rank':rank,'period':period,'from_m':m0,
            'leading_constant':str(lead),'cyclotomic_factors':reduced,
            'numerator':numer,'denominator':denom,
            'reachable':active,'live':live,'acyclic':acyclic,'raw_denominator':forms}


def collect():
    out={}
    for p in sorted(root.glob('layer_*.txt'),key=lambda v:int(v.stem.split('_')[-1])):
        row=series(p)
        n=row['n']
        out[n]=row
        print(n,row['rank'],row['period'],row['from_m'],row['leading_constant'],
              row['cyclotomic_factors'])
        # When present, compare against the unpruned or alternative run.
        alt=root/('rank_'+str(n+1)+'.txt')
        if alt.exists():
            other=series(alt)
            for f in ('rank','period','from_m','numerator','denominator'):
                need(other[f]==row[f],n,f)
        alt=root/('cnt_'+str(n+1)+'.txt')
        if alt.exists():
            a=alt.read_text(encoding='utf-8-sig').splitlines()
            values=list(map(int,a[3].split(':')[1].split()))
            need(all(v==term(row['numerator'],row['denominator'],k)
                     for k,v in enumerate(values)),n)
    need(list(out)==list(range(6,max(out)+1)))
    return out


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('n',nargs='?',type=int)
    parser.add_argument('m',nargs='?',type=int)
    args=parser.parse_args()
    f=root/'counts.json'
    if args.n is None:
        data=collect()
        f.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
        print('PASS reduced series through n =',max(data))
        return
    data=json.loads(f.read_text(encoding='utf-8'))
    if str(args.n) not in data or args.m is None or args.m<2:
        parser.error('use a target n from counts.json and bit length m >= 2')
    row=data[str(args.n)]
    a,b=row['numerator'],row['denominator']
    print('bit length',args.m,'exact count',term(a,b,args.m-2))
    print('all bit lengths up to',args.m,'exact count',term(a,mul(b,[1,-1]),args.m-2))


if __name__=='__main__':main()
