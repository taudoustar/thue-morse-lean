"""Rational cell checks for peaks above 1, 4, 16 and their neighboring thresholds.

All interval endpoints are multiples of 1/(2D). Midpoints suffice on each
open cell. Equalities at single points have zero length in the density proof.
"""
from fractions import Fraction as F
from tm_direct import need
from math import log2

def formula(w):
    """S0, R0, L0, S1, R1, L1."""
    x=max(F(0),5*w-1)
    a=max(F(0),min(w,1-2*w))
    b=min(x,a)
    c=max(F(0),min(x,w,2-4*w))
    d=max(F(0),min(w,F(1,2)-w))
    g=max(F(0),min(x,F(1,2)-w))
    return a,b,c,d,g,g

def direct(j,D):
    out=[0]*6
    z=4*D
    for x in range(1,2*z,2):
        # Units 1/(4D), center x, w=4j, half width 2j.
        def hit(a,b,den=z):
            return (x+b*j)//den > (x+a*j)//den
        if not hit(2,14) or not hit(-6,6) or hit(-2,2):continue
        left=hit(2,14,2*z)
        right=hit(-6,6,2*z)
        if left and right:continue
        if right:k=2
        elif hit(2,6):k=0
        else:k=1
        out[k]+=1
        if not hit(-2,2,z//2):out[k+3]+=1
    return tuple(F(t,2*D) for t in out)

def calc(q):
    s0,r0,l0,s1,r1,l1=(sum(t) for t in zip(formula(q),formula(q/2),formula(q/4)))
    # For w=q/8,q/16,... only S contributes, in both cases its length is w.
    s0+=q/4;s1+=q/4
    b=max(F(0),F(5,2)*q-1)
    p=min(q,(1-q)/2)
    f=(1-q+min(q,1-2*q)+2*b)/4
    u=F(3,8)-q/2+b/2
    need((s0+r0+l0)/4==p,q)
    need((s1+r0+l1)/4==f,q)
    need((s1+r1+l1)/4==u,q)
    need(F(1,16)+r1/4==u/2,q)
    return p,f,u,u/2

def main():
    D=240
    for j in range(1,D+1):
        need(formula(F(j,D))==direct(j,D),j,formula(F(j,D)),direct(j,D))
    print("PASS six interval lengths on w=1/240 through 1")
    for j in range(D//4,D//2+1):
        a=calc(F(j,D))
        if j in (60,80,96,120):print(F(j,D),*a)
    print('logarithmic densities',.5*log2(1.5),.25*log2(48/25),
          3/8-.5*log2(1.25),3/16-.25*log2(1.25))

if __name__=="__main__":main()
