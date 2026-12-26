"""Recheck finite statements printed in the companion notes. Standard library.

Run with --programs if the stand-alone C++ executables have been compiled.
Use --scalar in addition for a separate scalar build named tm_scalar.
These fast regressions are not a substitute for the large exhaustive searches.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
from io import StringIO
from csv import reader, DictReader
import os, subprocess, re
from tm_direct import need,t
from tm_predict import read,prediction,group,last
from check_minima import RUNS,EXTRA,witness
ROOT=Path(__file__).resolve().parent

def content(name):
    return (ROOT/name).read_text(encoding="utf-8-sig")

def cases():
    table=read()
    need(len(table)==3069 and last(table)==1264 and max(table)==4095)
    need([table[i][0] for i in [914,915,916,2026]]==
         [73737,4829738753,73719,544210425])
    need(1265 not in table and prediction(65)[0]==17391 and table[65][0]==16657)
    need(table[2026]==(544210425,3296904349203) and t(table[2026][1])==0)
    tex=content("minima-note.tex").split(r"\newpage")
    small=re.findall(r"(?m)^\$(?:n|D\(n\))\$\s*((?:&\d+)+)",tex[1])
    need(len(small)==2)
    ns,ds=[[int(v) for v in s.split('&')[1:]] for s in small]
    need(ns==[2]+list(range(4,13)) and ds==[table[n][0] for n in ns])
    for name,lim,K,B,cap in RUNS+[EXTRA]:
        lines=content(name).strip().splitlines()
        if name!=EXTRA[0]:
            ref=f'{lim}&{K}&{B}&{K+31}&{len(lines)-1}&'+r'\texttt{'+name[:-4]+'}'
            need(ref in tex[7],ref)
        else:need(len(lines)==827)
    seen=[]
    for a,b,c,x in re.findall(r'(?m)^(\d+)&(\d+)&(\d+)&(\d+\.\d+)',tex[8]):
        n,d,start=map(int,(a,b,c));seen.append(n)
        need(table[n][0]==d,n,d,start)
        need(abs(Fraction(d,n**3)-Fraction(x))<=Fraction(1,200000),n,d,x)
        witness(d,n,start)
    need(len(seen)==12,seen)
    cmp=re.findall(r'(\d+)--(\d+)&(\d+)&(\d+)&(\d+)&(\d+)&(\d+\.\d+)',tex[9])
    need(len(cmp)==8)
    for a,b,c,d,e,f,k in cmp:
        lo,hi,num,yes,below,above=map(int,(a,b,c,d,e,f))
        need(group(table,lo,hi)[:4]==(num,yes,below,above))
        need(abs(Fraction(100*yes,num)-Fraction(k))<=Fraction(1,20))
    need(group(table,512,1264)[:2]==(753,699))
    print("PASS minima counts, small values, samples, ratios, frequencies")
    return table

def patterns(table):
    def word(xs):return ''.join('U' if a<b else 'D' for a,b in zip(xs,xs[1:]))
    def counts(w):
        z=Counter(w[i:i+2] for i in range(len(w)-1))
        return tuple(z[k] for k in ('UU','UD','DU','DD'))
    w=word([table[n][0] for n in range(4,1265)])
    need(counts(w)==(184,433,432,210))
    need(sum(w.startswith('UUUU',i) for i in range(len(w)))==5)
    need([i+4 for i in range(len(w)) if w.startswith('DDDD',i)]==[395])
    txt=content("neighbors-note.tex").split(r'\newpage')[-1]
    rows=re.findall(r"(?m)^(\d{9})&(\d+)&(\d+)&(\d+)&(\d+)",txt)
    need(len(rows)==4)
    for row in rows:
        a,*v=map(int,row)
        obs=word([prediction(n)[0] for n in range(a-1,a+50001)])
        need(counts(obs)==tuple(v),a,v,counts(obs))
    print("PASS local order statistics, both data and predictions")

def spikes():
    # At the starting parameter zero a side cannot extend when k is odd.
    def cap(x):
        if not x:return 0
        def bit(a):return (a & -a).bit_length()%2
        i=1
        while bit(x)==bit(x+9*i):i+=1
        return i
    tt=content('spike-note.tex')
    for s in (1,-1):
        u=(1-s)//2
        vals=[(r<2)+cap(9-r-u)+cap(r+9*(r<2)-1-u) for r in range(9)]
        need('s_0='+('+' if s==1 else '-')+'1 &'+
             '&'.join(map(str,vals)) in tt,s,vals)
        need(max(vals)==(4 if s==1 else 6))
    for j in range(2,48):
        Q=1<<(6*j+1);n=Q//9+5
        need(Q%9==2 and prediction(n)[0]==9*(Q+1))
        P=1<<(2*j+9)
        need(prediction(P)[1:3]==(P*P//2,P//2+3))
    print("PASS nine residues for both signs, dyadic prediction examples")

def extra(programs):
    rows=list(DictReader(StringIO(content('secondary.csv'))))
    need([(int(r['n']),int(r['d'])) for r in rows]==
         [(915,4829738753),(1265,13954452735),(1485,11882460399)])
    for r in rows:
        n,d,x=map(int,(r['n'],r['d'],r['start']))
        need(r['status']=='PASS' and d==int(r['m'])*(int(r['Q'])+int(r['sign'])))
        witness(d,n,x)
    if programs:
        result=call("tm_cubic",915,1265,1485)
        need(list(DictReader(StringIO(result)))==rows)
    print("PASS additional witnesses"+(" and full short-word tests" if programs else ""))

def call(name,*args):
    exe=ROOT/(name+('.exe' if os.name=='nt' else ''))
    return subprocess.run([str(exe)]+list(map(str,args)),cwd=ROOT,check=True,
                          text=True,capture_output=True).stdout

def small_run(scalar):
    ref={int(d):int(n) for d,n,x in list(reader(StringIO(content('sweep-1.csv'))))[1:]
         if int(d)<=8191 and int(n)>=47}
    need(ref)
    tests=[('tm_min',1),('tm_min_wide',1),('tm_min_wide',1587)]
    if scalar:tests.append(('tm_scalar',1))
    for exe,lo in tests:
        out=call(exe,8191,16,256,4096,1,*([lo] if lo>1 else []))
        data=list(reader(StringIO(out)))
        need(data[0]==['d','capped_length','start'])
        cur={}
        for rec in data[1:]:
            d,n,x=map(int,rec)
            need(d not in cur);cur[d]=n
            witness(d,n,x)
        need(cur=={d:n for d,n in ref.items() if d>=lo},exe,lo)
        print("PASS",exe,"lower endpoint",lo,len(cur),"lengths")

if __name__=="__main__":
    args=ArgumentParser(description=__doc__)
    args.add_argument("--programs",action="store_true")
    args.add_argument("--scalar",action="store_true")
    a=args.parse_args()
    tab=cases()
    spikes()
    patterns(tab)
    extra(a.programs or a.scalar)
    if a.programs or a.scalar:small_run(a.scalar)
