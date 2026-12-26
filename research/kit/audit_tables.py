"""Check the two TeX tables, illustrative numbers, and finite algebra tests.

Python 3.10+; no dependencies. The finite tests of the paper proofs are
regression tests, not a replacement for their arguments.
"""
from pathlib import Path
from fractions import Fraction
from math import factorial, lcm
import csv
import json
import re
from counts import term
from tm_direct import need, t, starts

root=Path(__file__).resolve().parent
def read(name):
    return (root/name).read_text(encoding="utf-8-sig")

def canon(S,T):
    # Minimize over translations without enumerating all T shifts.
    return min(tuple(sorted((y-x)%T for y in S)) for x in S)

def intervals(a,b,T):
    I={i*b%T for i in range(a)}
    def calc(j):
        J={(x+j*b)%T for x in I}
        return canon(I^J,T)
    return {j:calc(j) for j in range(1,T//2+1)}

def projections():
    # Uniform note p.16. Projected nonempty symmetric differences cannot
    # agree up to translation for distinct odd slopes and an even low shift.
    tested=0
    T=512
    for a in range(1,16,2):
        for b in range(1,16,2):
            if a==b:continue
            A=set(intervals(a,b,T).values())
            B={v for k,v in intervals(b,a,T).items() if k%2==0}
            need(not A&B,a,b)
            tested+=1
    print("PASS symmetric-difference checks for",tested,"pairs at modulus",T)

def by_recurrence(A,B,n):
    # Independent ordinary linear recurrence, not parity extraction.
    t=[]
    for i in range(n):
        u=A[i] if i<len(A) else 0
        t.append(u-sum(b*t[i-j] for j,b in enumerate(B[1:i+1],1)))
    return t

def quasipoly(A,B,h,r,m0,M):
    v=by_recurrence(A,B,m0+h*(r+1)+2)
    # Evaluate at M by ordinary Newton interpolation at step h.
    start=m0+(M-m0)%h
    row=v[start-2:start-2+h*r:h]
    k=(M-start)//h
    ans,t=0,1
    for i in range(r):
        ans+=t*row[0]
        t=t*(k-i)//(i+1)
        row=[a-b for a,b in zip(row[1:],row)]
    return ans

def check_rows():
    P=read("count-note.tex").split(r"\newpage")
    data=json.loads(read("counts.json"))
    targets=[int(x) for x in data]
    need(targets==list(range(6,max(targets)+1)))
    for n in targets:
        v=data[str(n)]
        rank=v["rank"]
        fac={int(k):e for k,e in v["cyclotomic_factors"].items()}
        phi="".join(r"\Phi"+("_"+str(k) if k<10 else "_{"+str(k)+"}")+
                    ("^"+str(e) if e>1 else "") for k,e in fac.items())
        c=v["leading_constant"]
        line=f"{n}&{rank}&"+(f"$"+c+"$" if "/" in c else c)+ \
             f"&{v['period']}&{v['from_m']}&$"+phi+"$"+r"\\"
        need(any(row.strip().startswith(line) for row in P[1].splitlines()),line)
        lines=read(f"layer_{n+1}.txt").splitlines()
        offsets=int(lines[0].split()[2])
        deg=int(lines[5].split()[1])
        row2="&".join(map(str,(n,offsets,v['reachable'],v['live'],rank,deg)))+r"\\"
        need(any(row.strip()==row2 for row in P[5].splitlines()),row2)
        A,B=v["numerator"],v["denominator"]
        need(lcm(*fac)==v["period"] and fac[1]==max(fac.values())==rank)
        vals=list(map(int,lines[6].split()[1:]))
        need(vals==by_recurrence(A,B,len(vals)),n)
        h=v["period"]
        m0=v['from_m']
        M=10**6
        exact=term(A,B,M-2)
        need(exact==quasipoly(A,B,h,rank,m0,M),n)
        # Compute the cumulative leading coefficient by averaging
        # the top finite differences, allowing parity-dependent terms.
        x=by_recurrence(A,B,m0+h*rank+4)
        for j in range(rank-1):
            x=[a-b for a,b in zip(x[h:],x)]
        lead=Fraction(sum(x[m0-2:m0-2+h]),factorial(rank)*h**rank)
        need(str(lead)==c,n)
        print("PASS n",n,"rank",rank,"leading constant",lead,"N_n(1000000)",exact)
        if n==16:
            need(str(exact) in P[1].replace(r"\,",""))
    targets=[n for n in targets if n>=11]
    arr=[]
    for n in targets:
        count=sum(bool(starts(d,n)) and not starts(d,n+1) for d in range(2049,4096,2))
        v=data[str(n)]
        need(count==term(v['numerator'],v['denominator'],10),n)
        arr.append(str(count))
    need(r",\ ".join(arr) in P[5],arr)
    print("PASS 12-bit example and both counting tables")

def examples():
    lines=read("cubic-note.tex").split(r"\newpage")[23]
    saved={}
    for f in ("tm-verified.csv","tm-bigger.csv"):
        for v in csv.DictReader(read(f).splitlines()):
            if v["status"]=="PASS":
                saved[int(v["n"])]=tuple(int(v[k]) for k in ("Q","m","d","start"))
    for n in (64,100,256,1000,2026):
        Q,m,d,x=(1048576,519,544210425,3296904349203) if n==2026 else saved[n]
        need("&".join(map(str,(n,Q,m,d,x)))+r"\\" in lines)
        need(abs(d-m*Q)==m and all(t(x+i*d)==t(x) for i in range(n)))
        need(t(x-d)!=t(x) and t(x+n*d)!=t(x))
    print("PASS numerical examples in cubic note")

if __name__=="__main__":
    examples()
    projections()
    check_rows()
