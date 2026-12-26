"""Optional independent reruns with and without state pruning at small L."""
import argparse, subprocess
from pathlib import Path
from tm_direct import need
from counts import series
from tempfile import TemporaryDirectory

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("exe",type=Path)
    p.add_argument("--through",type=int,default=14)
    opt=p.parse_args()
    root=Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp:
        for L in range(7,opt.through+1):
            ref=root/f"layer_{L}.txt"
            data=series(ref)
            for args in ([],["--full"]):
                fresh=Path(tmp)/ref.name
                v=subprocess.check_output([str(opt.exe.resolve()),str(L),*args],encoding='utf-8')
                fresh.write_text(v,encoding='utf-8')
                other=series(fresh)
                if not args:
                    need(v.splitlines()[2:]==ref.read_text(encoding="utf-8-sig").splitlines()[2:],L)
                for k in ('rank','numerator','denominator','period','from_m'):
                    need(data[k]==other[k],L,k)
            print("PASS L",L,"same reduced fraction with and without pruning",flush=True)
if __name__=="__main__":main()
