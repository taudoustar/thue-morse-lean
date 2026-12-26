"""Rational finite checks of the local ordering law in tm-neighbors.pdf.

This computes with exact integer cells, before passing to any densities
in n. It also checks the directly observed patterns on several ranges.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from tm_direct import need
from tm_predict import prediction,read,last

def local(j,D):
    # q=j/D. Scale all x by 4D, using the midpoints of length 1/(2D).
    # In a stretch of three consecutive odd centers, at most one base
    # numerator is 0 modulo eight. Average its odd part over the two
    # residues modulo four. Neither sign depends on the chosen lift
    # for a numerator divisible by eight, except through that odd part.
    S=4*D
    count=[Counter(),Counter()]
    for x in range(16*S+1,32*S,2):
        for n,special in product((1,3),repeat=2):
            links=''
            for k in range(3):
                z=x-8*j*k
                m=(z+2*D)//S
                R=L=False
                if abs(m*S-z)<2*j:
                    g=(m&-m) if m%8 else 8
                    o=(m//g)%4 if m%8 else special
                    # At the first odd scale, all earlier denominators
                    # are included by considering multiples of 2g.
                    prev_lo,prev_hi=z+2*j,z+14*j
                    R=prev_hi//(g*S)==prev_lo//(g*S)
                    lo,hi=z-6*j,z+6*j
                    # Relative to m, the coarser points occur at odd multiples
                    # of g. For an 8-multiple their distance is >=8.
                    same=(hi+(g-m)*S)//(2*g*S)==(lo+(g-m)*S)//(2*g*S)
                    L=same and o==(n+2*k)%4
                links+=('D' if R else 'U')+('U' if L else 'D')
            for b in (0,1):
                for length in range(1,6):
                    count[b][links[b:b+length]]+=1
    q=F(j,D)
    C=min(q,1-q)
    J=3*C-1
    t=32*D*4
    def rate(b,s):return F(count[b][s],t)
    def overall(s):return (rate(0,s)+rate(1,s))/2
    need(rate(0,'D')==C/2 and rate(1,'U')==C/2,q)
    # First link starts at an even n for b=0, so its middle is odd.
    for s in ['UU','UD','DU','DD']:
        odd=1-3*C/4 if s=='UD' else C/4
        even={'UU':(1-C)/4,'DD':(1-C)/4,'UD':J/4,'DU':(3-C)/4}[s]
        need(rate(0,s)==odd and rate(1,s)==even,q,s,rate(0,s),rate(1,s),odd,even)
        need(overall(s)==(F(1,8) if s[0]==s[1] else F(3,8)))
    f4=min(3*q-1,1-2*q)/16 if 2*q<=1 else min(2-3*q,4*q-2)/32
    need(overall('DDD')==overall('UUU')==(1-C)/16,q,overall('DDD'),overall('UUU'))
    need(overall('DDDD')==overall('UUUUU')==0)
    need(overall('UUUU')==f4,q,f4,overall('UUUU'))
    return overall('UUUU')

def observed(lo,hi,rows=None):
    if rows is None:
        vals=[prediction(n)[0] for n in range(lo-1,hi+1)]
    else:
        vals=[rows[n][0] for n in range(lo-1,hi+1)]
    need(all(a!=b for a,b in zip(vals,vals[1:])))
    # Count triples centered at lo,...,hi-1.
    word=''.join('U' if a<b else 'D' for a,b in zip(vals,vals[1:]))
    c=Counter(word[i:i+2] for i in range(len(word)-1))
    above=[sum(word.startswith(s,i) for i in range(len(word)-len(s)+1)) for s in
           ('UUU','DDD','UUUU','DDDD','UUUUU')]
    print('minima' if rows else 'formula',lo,hi-1,hi-lo,*(c[s] for s in ('UU','UD','DU','DD')),*above,flush=True)

if __name__=="__main__":
    D=105
    for j in range(D//3,2*D//3+1):
        local(j,D)
    print("PASS exact affine-cell checks from 35/105 through 70/105")
    print("source first last size UU UD DU DD UUU DDD UUUU DDDD UUUUU")
    data=read()
    observed(5,last(data),data)
    observed(513,last(data),data)
    for a in [190000000,210000000,250000000,330000000]:
        observed(a,a+50000)
