"""Check recorded rows and complete the targets missed by the cubic test.

Use python check_cubic.py after compiling and running tm_cubic.cpp.
Pass --rerun path/to/tm_cubic to also rerun every C++ upper certificate.
"""
from pathlib import Path
import csv
import subprocess
from argparse import ArgumentParser
from tm_direct import exact, need, t, odd_target, starts

root = Path(__file__).resolve().parent


def rows(filename, exe, args):
    data = (root/filename).read_text(encoding="utf-8-sig").splitlines()
    if exe:
        fresh = subprocess.run([str(exe.resolve()), *args], capture_output=True,
                               encoding="utf-8", timeout=1800)
        need(fresh.returncode in (0, 2), fresh.stderr)
        need(data == fresh.stdout.splitlines(), filename)
    return list(csv.DictReader(data))


def check_row(z):
    n,Q,m,s,d,x,T,L = (int(z[c]) for c in
                       'n Q m sign d start T test_length'.split())
    p, h = divmod(Q,m)
    need(n == p+5 and h > 8 and Q.bit_count() == 1 and Q >= 8*m)
    need(d == (Q+s)*m and s in (-1,1) and m%2 == 1 and m>=11)
    need(((p+3+p%2)*m+s)%4 == 2 and T.bit_count()==1 and 4*m<T<=8*m)
    need(L == n//2 and 2*L<=n+1 and L<=p and (L-1)*m<Q)
    need(x>=d and all(t(x+i*d)==t(x) for i in range(n)))
    need(t(x-d)!=t(x) and t(x+n*d)!=t(x))
    need(d<=(4*n*n)*(4*n*n+1)//(n-5))
    return n, d, x


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--rerun',type=Path)
    args=ap.parse_args()
    small=rows('tm-verified.csv', args.rerun, ['--range','16','600'])
    large=rows('tm-bigger.csv', args.rerun, '700 801 888 999 1000 1024 1200 1500 2026'.split())
    need([int(r['n']) for r in small]==list(range(16,601)))
    need(len(large)==9 and large[-1]['n']=='2026')
    got={}
    for z in small+large:
        if z['status']=='PASS':
            n,d,x=check_row(z)
            got[n]=(d,x)
    need(sum(z['method']=='aligned' for z in small)==526)
    need(sum(z['method']=='extended' for z in small)==51)
    missed=set(range(16,601))-got.keys()
    need(missed=={16,17,20,21,68,69,260,261},missed)
    print("Two-block checks for the remaining small differences")
    for n,d in [(16,89),(17,277),(20,15),(21,207),(68,63),(260,255)]:
        length,first=exact(d)
        need(length==n and not starts(d,n+1))
        got[n]=(d,first)
        print(n,d,first)
    for n in (69,261):
        got[n]=odd_target(n)
        print("Twin digits",n,*got[n])
    for n in range(9,2048,2):
        odd_target(n)
    need(all(n in got for n in range(16,601)))
    for n,(d,x) in sorted(got.items()):
        need(d <= 16*n**3,n,d)
    need(got[2026]==(8703178725,52750456985679))
    print("PASS: n=16..600 and nine larger examples including 2026")
    if not args.rerun:
        print("Use --rerun to recheck the C++ proof of the upper bounds.")


if __name__=='__main__':
    main()
