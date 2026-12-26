"""Exact colored-word calculation for widely separated binary ones.

The gap bits are read low to high. A '0' means an even gap, '1' an odd
gap. This is an exact enumeration over all starts, not a random sample.
If the length is L, every gap g must satisfy 2**g >= 4*U, U the smallest
power of two strictly greater than L.
"""
from functools import lru_cache
from itertools import product
from tm_direct import t,need


def base(L):
    return 1<<L.bit_length()


def word(start, incoming, L, B):
    # B=0: top block. Otherwise B is the radix of this block.
    out=L
    w=0
    color=t(start)
    for i in range(1,L):
        a=start+i+(i>=incoming)
        if B and a>=B:
            if out==L:
                out=i
            a-=B
        w|=(color^t(a))<<(i-1)
    return w,out


@lru_cache(maxsize=48)
def transitions(L,p):
    U=base(L)
    B=4*U
    if (B.bit_length()-1)%2!=p:
        B*=2
    opts=[]
    for incoming in range(L+1):
        if incoming==0:
            opts.append(())
            continue
        row={}
        for x in range(2*U):
            w,y=word(x,incoming,L,B)
            need(y==L)
            row.setdefault((w,y),x)
        for a in range(1,L+1):
            w,y=word(B-a,incoming,L,B)
            if y<L: row.setdefault((w,y),-a)
        opts.append(tuple((w,y,x) for (w,y),x in row.items()))
    return opts


def merge(parts,L,p):
    opts=transitions(L,p)
    out=[set() for _ in range(L+1)]
    for carry,words in enumerate(parts):
        if not words:continue
        for w,z,_ in opts[carry]:
            out[z].update(w^q for q in words)
    return out


def find(bits,L):
    """Return the list of block digits (a negative digit is relative to B)."""
    stack=[[set() for _ in range(L+1)]]
    stack[0][L].add(0)
    for b in bits[:-1]:
        stack.append(merge(stack[-1],L,int(b)))
    top=[{w:x for w,z,x in row if z==L} for row in transitions(L,0)]
    last=transitions(L,int(bits[-1]))
    for c,S in enumerate(stack[-1]):
        if not S:continue
        for w,y,x in last[c]:
            for v,x0 in top[y].items():
                if (w^v) not in S:continue
                target=w^v
                after=c
                resp=[x0,x]
                for j in range(len(bits)-2,-1,-1):
                    table=transitions(L,int(bits[j]))
                    row=next((carry,u,digit) for carry,T in enumerate(stack[j])
                             if T for u,z,digit in table[carry]
                             if z==after and (target^u) in T)
                    after,u,digit=row
                    target^=u
                    resp.append(digit)
                need(target==0 and after==L)
                return resp[::-1]
    return None


def realize(gaps,digits,L):
    d,x=0,0
    multiplier=1
    for j,y in enumerate(digits):
        d+=multiplier
        if j<len(gaps):
            B=1<<gaps[j]
            need(B>=4*base(L))
            if y<0:y+=B
            need(0<=y<B)
            x+=multiplier*y
            multiplier*=B
        else:
            need(y>=0)
            x+=multiplier*y
    need(d.bit_count()==len(gaps)+1)
    need(all(t(x+i*d)==t(x) for i in range(L)),gaps,digits)
    return d,x


def check():
    table={2:[10,10,10,8],4:[20,20,20,21,20,21,21,21,20,21,20,21,20,21,20,18]}
    for k,values in table.items():
        for b,n in zip(product('01',repeat=k),values):
            bits=''.join(b)
            digits=find(bits,n)
            need(digits and find(bits,n+1) is None,bits,n)
            gaps=[8-int(z) for z in bits]
            d,x=realize(gaps,digits,n)
            realize([g+2*(10+i) for i,g in enumerate(gaps)],digits,n)
            need(t(x+n*d)!=t(x))
            print(bits,n,d,x,flush=True)
    print('PASS sparse gaps: every listed family is independent of the large gap sizes')


if __name__=='__main__':
    check()
