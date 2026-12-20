"""Regenerate TmData.lean using Python 3.10+ and standard library only.
This program is outside the trusted base. The Lean proof checks the tables.
"""
import argparse
from pathlib import Path
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path,
                    default=Path(__file__).resolve().parents[1]/'modules'/'TmData.lean')
target = parser.parse_args().output
L=6
N=1<<(L-1)
def t(n):
    return n.bit_count()%2

def packed(arr,bits):
    assert all(0<=v<2**bits for v in arr)
    return sum(v<<(bits*i) for i,v in enumerate(arr))

C=[(0,)*L]
T=[]
for c in C:
    for b in range(2):
        A=[c[i]+b*i for i in range(L)]
        parents=[]
        for e in range(2):
            u=tuple((r+e)//2 for r in A)
            if u not in C:
                C.append(u)
            parents.append(C.index(u))
        v=packed([z%2 for z in A[1:]],1)
        T.append((*parents,v))
assert len(C)==24

def initial(c):
    x=0
    for i in range(16):
        w=packed([t(i+u)^t(i) for u in c[1:]],1)
        x|=1<<w
    return x

S=[tuple(initial(c) for c in C)]
G=[]
for row in S:
    for b in range(2):
        ns=[]
        for c in range(len(C)):
            l,r,v=T[c*2+b]
            mask=row[l]|row[r]
            ns.append(packed([(mask>>(w^v))&1 for w in range(N)],1))
        if tuple(ns) not in S:
            S.append(tuple(ns))
        G.append(S.index(tuple(ns)))
assert len(S)==69
caps=[0]*len(S)
for i in range(100):
    prev=caps[:]
    for s in range(len(S)):
        for b in range(2):
            j=G[2*s+b]
            caps[j]=max(caps[j],min(32,2*caps[s]+b))
    if prev==caps:
        break
else:
    raise ArithmeticError
assert all(a<32 or S[G[2*s+1]][0]&1 for s,a in enumerate(caps))
print(len(C),len(S),'caps>=32:',caps.count(32))

with target.open('w',encoding='utf-8',newline='\n') as f:
    def out(x=''):
        f.write(x+'\n')
    out('import Std\n')
    out('/-! A candidate finite certificate. No facts are assumed about these data. -/\n')
    out('namespace TM.Finite\n')
    def const(name,vals,bits):
        out('def '+name+' : Nat := 0x'+format(packed(vals,bits),'x')+'\n')
    const('rawOffset',[packed(c[1:],3) for c in C],15)
    const('rawParent',[packed(z,5) for z in T],15)
    const('rawNext',G,7)
    const('rawCap',caps,6)
    const('rawStart',list(S[0]),32)
    const('rawStates',[packed(s,32) for s in S],32*len(C))
    out('end TM.Finite')
