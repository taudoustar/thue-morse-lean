"""Check the two-sided peaks note with exact integers and fractions.

In the large ranges the input is the formula, not the true minimum.
The finite comparisons do not establish a density.
"""
from fractions import Fraction
from math import isqrt
from tm_direct import need
from tm_predict import prediction,read
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def floor2(k):
    need(k>=1)
    return 1<<(k.bit_length()-1)

def ceil2(k):
    return 2*floor2(k-1) if k>1 else 1

def dyadic_points(N,X):
    """Two half-open intervals for positions P/k, reduced to odd denominator."""
    R=floor2(isqrt(X*N))
    pts=[]
    for P in (R,2*R):
        # N <= P/k < 2N, P^2 <= X(P/k) < 4P^2
        lo=max(P//(2*N),X//(4*P))+1
        hi=min(P//N,X//P)
        for k in range(hi,lo-1,-1):
            e=k&-k
            Q,m=P//e,k//e
            need(P%e==0 and m%2==1 and m*Q<=X)
            pts.append((Q,m))
    return pts

def odd_labels(N,X):
    """A different enumeration, by odd multiplier."""
    pts=[]
    for m in range(1,isqrt(X//N)+1,2):
        Q=ceil2(N*m)
        if Q*m<=X:pts.append((Q,m))
    return sorted(pts,key=lambda x:Fraction(*x))

def finite(rows):
    for n in [513,823,915,969,1027,1135,1155,1219]:
        a,b,c=[rows[k][0] for k in (n-1,n,n+1)]
        print(n,a,b,c,'ratio',f'{b/max(a,c):.5f}',
              'matches',all(rows[j][0]==prediction(j)[0] for j in (n-1,n,n+1)))
    N,X=512,512**2
    s={n for n in range(N,2*N) if rows[n][0]<=X}
    refs=[]
    for Q,m in dyadic_points(N,X):
        small=sorted(n for n in s if rows[n][0] in [m*(Q-1),m*(Q+1)])
        need(len(small)==2)
        refs.extend(small)
        print("pair",Q,m,Q//m,Q%m,*small)
    need(sorted(s)==refs and len(s)==16)
    need(sum(n+1 in s for n in s)==4)
    need(sum(n+2 in s and n+1 not in s for n in s)==4)
    for lo,hi in ((5,1264),(513,1264)):
        counts=[sum(rows[n][0]>r*max(rows[n-1][0],rows[n+1][0]) for n in range(lo,hi))
                for r in (32,64,256,1024)]
        print("true",lo,hi-1,*counts)
        need(counts==([57,27,13,10] if lo==5 else [39,17,10,8]))
    print('PASS exact instances and finite threshold counts',flush=True)

def grid():
    for N in (999,1000,1001,4096,12007):
        for X in (N*2,N*N,N*N+1,3*N*N-1,N**3//8):
            pts=dyadic_points(N,X)
            need(pts==odd_labels(N,X),N,X)
            R=floor2(isqrt(N*X))
            M=max(Fraction(R,N),Fraction(X,2*R))
            need(abs(len(pts)-M/2)<=1)
    print("PASS both enumerations and exact grid totals",flush=True)

def analytic_peak(n,K):
    """Recognize a large jump in the lowest dyadic denominator.

    Returns the joint large-jump condition for the two neighboring
    even indices. R is the largest denominator to test for a common hit.
    """
    need(K>=4 and K&(K-1)==0 and n%2==1)
    a=n-5
    R=floor2(a*(a+1)//K)
    m=R//a+1
    if m*(a-1)>R:return False
    if not m%2:return True
    return K*m*(a+1)-K*R<a+1

def test_center(p,Q,m):
    h=Q-p*m
    need(p%2 and 0<h<m)
    T=1
    while T*(2*m-h)<=p+2:T*=2
    v=prediction(p+6)
    need(v[1]==T*Q and v[2]==T*m-1,p,Q,m,h,T,v)

def sample(lo,size):
    thresholds=[32,64,256,1024]
    tall=[0]*len(thresholds)
    by_grid={k:0 for k in (4,8,16,32)}
    a=prediction(lo-1)
    b=prediction(lo)
    for n in range(lo,lo+size):
        c=prediction(n+1)
        L=max(a[0],c[0])
        Q=max(a[1],c[1])
        for k in by_grid:
            cond=b[1]>k*Q
            if cond:by_grid[k]+=1
            if n%2:
                pred=analytic_peak(n,k)
                need(cond==pred,n,k,a,b,c,pred)
                if cond:need(a[1:4]==c[1:4] and a[3]==n-6)
            else:need(not cond)
        for j,r in enumerate(thresholds):
            yes=b[0]>r*L
            kt=4 if r==32 else isqrt(r)
            need(yes==(b[1]>kt*Q),n,r,a,b,c)
            tall[j]+=yes
        if n%2 and a[1:4]==c[1:4] and c[2]>1 and n-6>8*c[2]:
            test_center(n-6,c[1],c[2])
        a,b=b,c
    need(list(by_grid.values())==tall)
    print("model",lo,lo+size-1,*tall,flush=True)
    return tall

if __name__=='__main__':
    print("n, D(n-1), D(n), D(n+1), ratio, three matches")
    finite(read())
    grid()
    print("model ranges and counts >32 >64 >256 >1024")
    for start in (192000,190000000,250000000,330000000):
        sample(start,100000)
    print("PASS dyadic tests, height formula and threshold sides")
