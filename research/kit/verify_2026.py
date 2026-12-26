"""Independent checks for n=2026, using NumPy and no hash.

Rank pairs of adjacent words by exact equality. At each stage two ranks
coincide exactly when the corresponding consecutive strings of differences
coincide. Adjacent differences remove the global color flip.
"""
import numpy as np

def need(x):
    if not x:
        raise ArithmeticError("certificate mismatch")

def rank(u,v):
    # Exact integer pairs. Each input is nonnegative and fits in 32 bits.
    packed=(u.astype(np.uint64)<<32) | v
    _,reps=np.unique(packed,return_inverse=True)
    return reps.ravel().astype(np.uint32)

def check(a,Q,T):
    z=a[:2*Q]
    order=np.argsort(z,kind='stable')
    eq=z[order[1:]]==z[order[:-1]]
    delta=order[1:]-order[:-1]
    disagreements=np.count_nonzero(eq & (delta%T!=0))
    print("bad adjacent pairs",disagreements,flush=True)
    return not disagreements

def verify(m,Q,T,x,d):
    n,L=2026,1013
    need(m*(Q-1)==d and 4*m<T<=8*m and Q%T==0)
    need(all((x+i*d).bit_count()%2==x.bit_count()%2 for i in range(n)))
    p,h=divmod(Q,m)
    need(p in (2020,2021) and h>32 and 2*L<=n+1 and L<=p and (L-1)*m<Q)
    if p==2021:
        need(((p+4)*m-1)%4==2)  # chosen sign gives exactly p+5
    else:
        need(((p+3)*m-1)%4==0)  # other sign gives p+6 for even p
    print("Q",Q,"m",m,"T",T,"d",d,"x",x,flush=True)
    word=np.empty(4*Q,dtype=np.uint8)
    word[0]=0
    h=1
    while h<len(word):
        word[h:2*h]=1-word[:h]
        h*=2
    ranks=(word[m:]^word[:-m]).astype(np.uint32)
    del word
    w=1
    while 2*w<=L-1:
        ranks=rank(ranks[:-m*w],ranks[m*w:])
        w*=2
        print("word length",w+1,"classes",1+int(ranks.max()),flush=True)
        if w>=64 and check(ranks,Q,T):
            break
    else:
        dist=(L-1-w)*m
        if dist:
            ranks=rank(ranks[:-dist],ranks[dist:])
        need(check(ranks,Q,T))
    print("PASS:",2*Q,"starts tested by exact equivalence classes")


if __name__=="__main__":
    verify(519,1<<20,1<<12,3296904349203,544210425)
    verify(2075,1<<22,1<<14,52750456985679,8703178725)
