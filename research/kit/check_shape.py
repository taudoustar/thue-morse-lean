"""Exact polynomial check for the exceptional d with A(d)=18.

The sparse family has five ones with all four gaps odd and >=7.
Run sparse_gaps.py separately for the verification of its longest length.
"""
from counts import mul, one, quotient, cyclo, term, trim
from tm_direct import need
from pathlib import Path
from math import comb
from fractions import Fraction
import json
root=Path(__file__).resolve().parent
def verify():
    row=json.loads((root/'counts.json').read_text())['18']
    U,V=row['numerator'],row['denominator']
    R=[1]
    for j in range(3,7):R=mul(R,cyclo(j))
    Q=R
    for _ in range(3):Q=mul(Q,one(2))
    need(V==mul(Q,one(2)))
    D=U[:]
    for j,k in enumerate(R):D[j+27]-=k
    W=quotient(trim(D),one(2))
    need(W is not None and sum(W)==3420 and sum(R)==30)
    need(Fraction(sum(W),6*8*sum(R))==Fraction(19,8))
    need(Fraction(sum(U),24*16*sum(R))==Fraction(1,384))
    for m in list(range(2,201))+[999999,1000000]:
        all_d=term(U,mul(V,one(1)),m-2)
        exception=term(W,mul(Q,one(1)),m-2)
        counted=comb(4+(m-29)//2,4) if m>=29 else 0
        need(all_d==exception+counted,m)
    need(all_d==2606281286988912541148 and exception==2375027249490665147)
    print("PASS n=18. W(1) =",sum(W),"R(1) =",sum(R),"exceptional coefficient 19/8")
    print("At most 1000000 bits. Total",all_d,"ordinary",counted,"exceptional",exception)
if __name__=="__main__":verify()
