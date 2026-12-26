"""A finite certificate for the d/9 and d/25 gaps. Python 3.10+.
Each state is a tuple of sets, one for each reachable carry vector.
A set is an exact bit mask over the 2**(L-1) possible color words.
See the proof note, or audit_peaks.cpp for a second implementation.
"""
from functools import lru_cache
from time import perf_counter

def compute(L=15,F=30,G=60):
    start=perf_counter()
    offsets=[(0,)*(L-1)]
    idx={offsets[0]:0}
    tables=[[],[]]
    for c in offsets:
        for bit in range(2):
            row=[v+bit*i for i,v in enumerate(c,1)]
            parents=[]
            for parity in range(2):
                a=tuple((x+parity)//2 for x in row)
                if a not in idx:
                    idx[a]=len(offsets)
                    offsets.append(a)
                parents.append(idx[a])
            value=sum((v&1)<<i for i,v in enumerate(row))
            tables[bit].append((*parents,value))
    width=1<<(L-1)
    high=[((1<<width)-1)//((1<<(1<<i))+1)<<(1<<i) for i in range(L-1)]
    @lru_cache(maxsize=80000)
    def permute(bits,v):
        # Move bit j to bit (j XOR v), one swap of halves per 1-bit.
        if not bits:return 0
        while v:
            shift = v & -v
            half = high[shift.bit_length()-1]
            bits = ((bits & half)>>shift) | ((bits & ~half)<<shift)
            v -= shift
        return bits
    def t(x):return x.bit_count()&1
    def step(s,b,all_required):
        if all_required:
            return tuple(permute(s[i]&s[j],v) if s[i] and s[j] else 0 for i,j,v in tables[b])
        return tuple(permute(s[i]|s[j],v) for i,j,v in tables[b])
    def initial(c):
        # At d=0 all offsets lie in [0,L-1]. Two high quotients suffice.
        result=0
        for x in range(2<<(L-1).bit_length()):
            result|=1<<sum((t(x+v)^t(x))<<i for i,v in enumerate(c))
        return result
    # Existence of the unrestricted high part of a start: unions.
    states=[tuple(map(initial,offsets))]
    for d in range(1,G):
        states.append(step(states[d//2],d%2,False))
    ix={}
    dyn=[]
    def key(s):
        if s not in ix:
            ix[s]=len(ix)
            dyn.append(s)
        return ix[s]
    p=[key(s) for s in states[F:G]]
    edges=[]
    # Both low digits of a start must be usable: intersections.
    for s in dyn:
        edges.append(tuple(key(step(s,b,True)) for b in range(2)))
    final=[bool(dyn[z][0]&1) for a,z in edges]
    print('L,F,G', L,F,G, 'offsets', len(offsets), 'states',len(ix),'time', round(perf_counter()-start,2),flush=True)
    live=set(i for i,b in enumerate(final) if b)
    while True:
        a=live|{i for i,(x,y) in enumerate(edges) if x in live or y in live}
        if live==a: break
        live=a
    print('live states',len(live))
    return p,edges,final,live,len(offsets)

def need(ok,*ctx):
    if not ok:
        raise ArithmeticError(ctx)


def odd_part(n):
    return n//(n & -n)


def paths():
    """Return the exact survivors before the stable part and the stable forms."""
    start,edges,ok,live,count=compute()
    need((count,len(edges),len(live))==(346,712,211))
    row={(s,d) for s,d in zip(start,range(30,60)) if s in live}
    prev=None
    small={}
    expected={(m,sgn*odd_part(m)) for m in range(30,61,2)
              for sgn in (-1,1) if 30*512 <= m*512+sgn*odd_part(m) < 60*512}
    for k in range(1,11):
        P=1<<k
        tri=set()
        for s,d in row:
            m=(2*d+P//2)//P
            tri.add((s,m,d-m*(P//2)))
        need(len(tri)==len(row))
        out={(m,2*t+1) for s,m,t in tri if ok[s]}
        vals=sorted(2*d+1 for s,d in row if ok[s])
        need(vals==sorted(m*P+b for m,b in out))
        print("k",k,"live",len(row),"accepted",len(vals),
              "largest abs(t)",max(abs(t) for s,m,t in tri))
        if k<9:
            small[k]=vals
        else:
            need(len(tri)==120 and out==expected and len(out)==30)
            need(max(abs(t) for s,m,t in tri)==15)
        if k==10:
            need(prev==tri)
            fixed={(y,m,2*t+b) for s,m,t in tri
                   for b,y in enumerate(edges[s]) if y in live}
            need(fixed==tri)
        prev=tri
        row={(y,2*d+b) for s,d in row for b,y in enumerate(edges[s]) if y in live}
    return small,sorted(expected)


if __name__=="__main__":
    print(paths())
