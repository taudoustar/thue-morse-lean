"""Combine complete searches and independently check recorded witnesses.

No third-party package needed. Finite strings prove existence, not
minimality. To regenerate the exclusions, run the supplied C++ searches.
"""
from pathlib import Path
from argparse import ArgumentParser
from itertools import combinations
import csv
from tm_direct import t, need, exact, starts

ROOT=Path(__file__).resolve().parent
# CSV file, maximum difference, anchor modulus, low choices B, cutoff.
RUNS=[
    ("sweep-1.csv",520319,1,16384,4096),
    ("sweep-16.csv",1433425,16,4096,4096),
    ("sweep-32.csv",3129153,32,4096,4096),
    ("sweep-64.csv",33489407,64,4096,4096),
    ("sweep-128.csv",75366975,128,4096,4096),
    ("sweep-256.csv",670563073,256,8192,4096),
    ("sweep-512.csv",4294967295,512,16384,4096),
    ("min-2026.csv",544210425,1024,4096,4096)]
EXTRA=("sweep-extra.csv",4829743359,512,16384,4096)

def witness(d,n,x):
    need(x>=0 and d>0 and d%2==1)
    v=t(x)
    need(all(t(x+i*d)==v for i in range(1,n)),d,n,x)

def read_run(args):
    name,limit,K,B,cap=args
    out={}
    with (ROOT/name).open(encoding="utf-8-sig") as f:
        rows=csv.reader(f)
        need(next(rows)==["d","capped_length","start"])
        prev=0
        for row in rows:
            d,n,x=map(int,row)
            need(prev<d<=limit and K+31<=n<=cap,d,n)
            witness(d,n,x)
            if n<cap:
                need(t(x+n*d)!=t(x) and (x<d or t(x-d)!=t(x)),d,n)
            out[d]=(n,x)
            prev=d
    need(out)
    print("PASS",name,"steps <=",limit,"length >=",K+31,"hits",len(out),flush=True)
    return out

def short():
    ans={}
    for d in range(1,4816,2):
        if starts(d,32):continue
        n,x=exact(d)
        ans.setdefault(n,(d,x))
    need(set(ans)==set(range(4,32))|{2})
    return ans

def compare(a,b):
    cfg,R=a
    cfg2,S=b
    threshold=31+max(cfg[2],cfg2[2])
    bound=min(cfg[1],cfg2[1])
    cap=min(cfg[4],cfg2[4])
    def common(T):
        return {d:min(n,cap) for d,(n,x) in T.items() if d<=bound and n>=threshold}
    need(common(R)==common(S),cfg[0],cfg2[0])

def independent(primary):
    checkfile=ROOT/"at-least-2026.csv"
    extra={}
    with checkfile.open(encoding="utf-8-sig") as f:
        v=csv.reader(f)
        need(next(v)==["d","start"])
        for row in v:
            d,x=map(int,row)
            need(d not in extra)
            witness(d,2026,x)
            extra[d]=x
    ge={d for d,(n,x) in primary.items() if n>=2026}
    gt={d for d,(n,x) in primary.items() if n>2026}
    need(set(extra)==ge,len(ge),len(extra))
    need(len(ge)==1559 and len(gt)==1558 and ge-gt=={544210425})
    # Every smaller difference in the independent list has a certified
    # 2027-term run. The upper bound at the endpoint is independently
    # checked by verify_2026.py and the endpoint lemma.
    for d in gt:witness(d,2027,primary[d][1])
    print("PASS independent exhaustion. At least 2026:",len(ge),
          "strictly longer:",len(gt),"only equality:",min(ge-gt))

def write_rows(table,name):
    with (ROOT/name).open('w',newline='',encoding='utf-8') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['n','minimum_odd_d','one_start','exact_ratio_d_over_n_cubed'])
        from fractions import Fraction
        for n,(d,x) in sorted(table.items()):
            w.writerow([n,d,x,str(Fraction(d,n**3))])

def main():
    cmd=ArgumentParser(description=__doc__)
    cmd.add_argument("--quick-2026",action="store_true",help="only cross-check the two 2026 searches")
    cmd.add_argument("--write",action="store_true",help="rebuild minima.csv")
    args=cmd.parse_args()
    v=read_run(RUNS[-1])
    independent(v)
    if args.quick_2026:return
    runs=[(cfg,read_run(cfg)) for cfg in RUNS[:-1]]+[(RUNS[-1],v)]
    for a,b in combinations(runs,2):compare(a,b)
    print("PASS all",len(list(combinations(runs,2))),"overlapping ranges")
    low=runs[0][1]
    for d in range(1,8192,2):
        if d not in low:need(not starts(d,32),d)
        else:
            n,x=low[d]
            need(starts(d,n)!=0,d)
            if n<4096:need(not starts(d,n+1),d)
    print("PASS direct comparison for every odd d <= 8191")
    # The extra band is a disjoint continuation. For each n it uses
    # the same threshold and cap; no prefix of differences is skipped.
    prior=RUNS[-2]
    need(prior[1]==4294967295 and EXTRA[2:]==prior[2:])
    extension=read_run(EXTRA)
    need(min(extension)>prior[1])
    runs.append((EXTRA,extension))
    ans=short()
    for cfg,rows in runs:
        for d,(n,x) in rows.items():
            if n<cfg[4] and (n not in ans or d<ans[n][0]):ans[n]=(d,x)
    need(ans[2026][0]==544210425)
    n=4
    while n in ans:n+=1
    print("Complete interval 4..",n-1,"total exact minima",len(ans))
    print("Largest cubic ratios",sorted(((round(d/n**3,9),n,d) for n,(d,x) in ans.items()),reverse=True)[:8])
    if args.write:write_rows(ans,"minima.csv")
    else:
        with (ROOT/"minima.csv").open(encoding="utf-8-sig") as f:
            rows=csv.DictReader(f)
            table={}
            for rec in rows:
                from fractions import Fraction
                n,d,x=[int(rec[k]) for k in ('n','minimum_odd_d','one_start')]
                need(n not in table and Fraction(rec['exact_ratio_d_over_n_cubed'])==Fraction(d,n**3))
                witness(d,n,x)
                table[n]=d
        need(table=={n:d for n,(d,x) in ans.items()})
        print("PASS minima.csv")
if __name__=="__main__":
    main()
