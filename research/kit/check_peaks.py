"""Endpoint formulae, all maximizing starts and finite checks for the peak note.

Python 3.10+. Run python check_peaks.py to verify all finite cases.
No cut-off on the start variable is assumed.
"""
from fractions import Fraction
from tm_direct import t,need,starts,exact,density
from peak_sieve import paths,odd_part


def v(n):
    need(n>0)
    return ((n&-n).bit_length()-1)%2


def change(h):
    need(h>=0)
    return t(h)^t(h+1)


def edge(m,s,k,a,flag):
    for j in range(4):
        z=a+j*m-(s<0)
        if (z==0 and k%2) or (z and v(z)!=flag):
            return j
    raise ArithmeticError('impossible four-term extension')


def templates(m,s,k):
    """Return A and all maximizing (residue,left,right,Lflag,Rflag)."""
    Q=1<<k
    need(m>0 and m%2 and Q>8*m and abs(s)==1)
    best=0
    out=[]
    for r in range(m):
        c=(Q-1-r)//m+1
        for u in (0,1):
            l=edge(m,s,k,m-r,u)
            for w in (0,1):
                h=edge(m,s,k,r+c*m-Q+1,w)
                n=c+l+h
                if n>best:
                    out.clear()
                    best=n
                if n==best:
                    out.append((r,l,h,u,w))
    return best,out


def positions(m,s,k,limit):
    """Enumerate predicted starts below limit; include H=0 separately."""
    Q=1<<k
    a,forms=templates(m,s,k)
    prefix=Q*Q//2
    xs=set()
    for H in range(limit//prefix+4):
        if change(H)!=1:
            continue
        for r,l,h,left,right in forms:
            if H and change(H-1)!=left:
                continue
            if change(H+1)!=right:
                continue
            x=H*prefix+(s<0)*(Q-1)+(r-m*l)*(Q+s)
            if 0<=x<limit:
                xs.add(x)
    return a,sorted(xs),Fraction(len(forms),3*Q**2)


def all_special():
    # Consecutive high color changes at h=0,1,2 are 10,01,11.
    need([(change(h),change(h+1)) for h in range(3)]==[(1,0),(0,1),(1,1)])
    for k in range(2,7):
        Q=1<<k
        W=Q*Q
        for s in (-1,1):
            d=Q+s
            n=Q+(2 if s==1 else 4 if k%2==0 else 0)
            need(n*d<2*W)
            found=[]
            for x in range(3*W):
                if all(t(x+i*d)==t(x) for i in range(1,n)):
                    need(t(x+n*d)!=t(x))
                    found.append(x)
            if s==1 or k%2==0:
                need(found==[3*W-Q-s],d,found)
            else:
                target=[h*W+Q-1 for h in range(3)]+[W+W//2+Q-1]
                need(found==sorted(target),d,found)
    print('PASS special families, all quotient classes, k=2..6')


def check_templates():
    # Algebraic table used in the proof. k mod 2 and Q mod m determine it.
    table={1:[(1,5),(1,1)],3:[(10,15),(15,14)],
           5:[(13,25),(17,19),(15,17),(21,18)]}
    for m,rows in table.items():
        for k in range(16,32):
            Q=1<<k
            vals=tuple(m*templates(m,s,k)[0]-Q-s for s in (1,-1))
            need(vals==rows[k%len(rows)],m,k,vals)
    # Additional cross-check at small Q using exact bit masks of all starts.
    cnt=0
    for k in range(7,12):
        Q=1<<k
        for m in range(1,18,2):
            if Q<80*m*m:
                continue
            for s in (-1,1):
                d=m*(Q+s)
                n,forms=templates(m,s,k)
                M=1<<((n-1)*d).bit_length()
                a,xs,den=positions(m,s,k,2*M)
                need(a==n and not starts(d,n+1))
                need(sum(1<<x for x in xs)==starts(d,n),m,s,k)
                need(den==density(d,n))
                cnt+=1
    expected={1:[(1,1),(1,4)],3:[(2,2),(1,2)],5:[(3,1),(2,2),(2,3),(1,2)]}
    for m,rows in expected.items():
        for k in range(16,32):
            vals=tuple(len(templates(m,s,k)[1]) for s in (1,-1))
            need(vals==rows[k%len(rows)],m,k,vals)
    print('PASS all templates and density in',cnt,'additional examples')


def forms_of(d,m):
    if d%m: return []
    out=[]
    for s in (-1,1):
        Q=d//m-s
        if Q>=4 and Q.bit_count()==1:
            out.append((Q.bit_length()-1,s))
    return out


def finite(small,stable):
    need(exact(1)==(2,1) and density(1,2)==Fraction(1,3))
    need(exact(105)==(42,12183) and exact(417)==(28,7308))
    eq3=[];eq5=[]
    def check(d):
        if forms_of(d,1):
            return
        f3=forms_of(d,3)
        f5=forms_of(d,5)
        if d>417 and f3:
            return  # equality checked below by direct finite tests or algebra
        a,i=exact(d)
        if d<=105:
            need(a<=d and (d==105 or a<=16),(d,a))
        else:
            test3=any(s==(-1)**(k+1) for k,s in f3)
            need(9*(a-5)<=d and (9*(a-5)==d)==test3,(d,a,f3))
        if d>417:
            test5=any(k%4==0 and s==-1 for k,s in f5)
            need(25*(a-5)<=d and (25*(a-5)==d)==test5,(d,a,f5))
            if test5:eq5.append(d)
    for d in range(1,1920,2):
        if d>=3:check(d)
    for k in (6,7,8):
        P=1<<k
        need(25*(P+13-5)<30*P)
        for d in small[k]:
            check(d)
    for k in range(2,17):
        for s in (-1,1):
            Q=1<<k
            d=3*(Q+s)
            if d<=105 or Q>=80*9 or forms_of(d,1):continue
            a,i=exact(d)
            need(9*(a-5)<=d and (9*(a-5)==d)==(s==(-1)**(k+1)),k,s,d,a)
            if 9*(a-5)==d:eq3.append(d)
    print('PASS finite range. First equality examples for 3,5:',eq3,eq5)
    # k>=9 in the sieve. Confirm all exceptions to the short-slope bound.
    count=0
    for M,b in stable:
        m=odd_part(M)
        Qmin=(M//m)*512
        need(abs(b)==m)
        s=b//m
        if m<=5:
            need(Qmin>=80*m*m)
            continue
        R=1<<m.bit_length()
        need(m*(Qmin-1)*m>25*(Qmin+(1+8*R-5)*m))
        Q=Qmin
        while Q//m<=4*R:
            d=m*(Q+s)
            # A(d)<256 implies the strict claimed inequality.
            need(25*(255-5)<d and not starts(d,256),m,Q,d)
            count+=1
            Q*=2
    print('PASS stable range. Direct tests on',count,'small quotients')
    # If d has the equality form it must actually survive the sieve.
    for m in (3,5):
        for k in range(2,18):
            for s in (-1,1):
                d=m*((1<<k)+s)
                if not 1920<=d<15360:continue
                if (m==3 and s==(-1)**(k+1)) or (m==5 and s==-1 and k%4==0):
                    need(any(d in small[j] for j in (6,7,8)),m,d)
    # Recompute the first five exact minima, scanning all smaller odd steps.
    targets={26:189,48:387,56:1275,90:765,176:1539}
    best={}
    for d in range(1,max(targets.values())+1,2):
        n,_=exact(d)
        if n in targets and n not in best:best[n]=d
    need(best==targets,best)
    print('PASS exact minima',best)
    print('PASS finite part of both sharp inequalities')


if __name__=='__main__':
    all_special()
    check_templates()
    finite(*paths())
