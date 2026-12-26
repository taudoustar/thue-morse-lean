"""Exact finite checks for binary Thue-Morse progressions. Python 3.10+.

No starting offset bound is assumed. For a run of length L and step d take
a power of two M greater than its span. A window meets at most two M-blocks.
The transition across the boundary is realized at quotient 0 or 1.
Bit i in starts(d,L) records an actual starting position i below 2M.
"""
from functools import lru_cache
from fractions import Fraction


def need(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def t(x):
    return x.bit_count() & 1


@lru_cache(None)
def sequence(k):
    if k == 0:
        return 0
    w = sequence(k - 1)
    half = 1 << (k - 1)
    return w | ((((1 << half) - 1) ^ w) << half)


def starts(d, length):
    need(d > 0 and length >= 2)
    k = ((length - 1) * d).bit_length()
    M = 1 << k
    w = sequence(k + 2)
    same = ~(w ^ (w >> d)) & ((1 << (3*M)) - 1)
    # Require length-1 consecutive equalities, doubling the run size.
    used = 1
    for bit in bin(length - 1)[3:]:
        same &= same >> (used*d)
        used *= 2
        if bit == '1':
            same &= same >> d
            used += 1
        if same == 0:
            return 0
    return same & ((1 << (2*M)) - 1)


def exact(d):
    lo, hi = 2, 4
    while starts(d, hi):
        lo, hi = hi, hi*2
    while lo + 1 < hi:
        mid = (lo + hi)//2
        if starts(d, mid):
            lo = mid
        else:
            hi = mid
    w = starts(d, lo)
    need(w, d, lo)
    first = (w & -w).bit_length() - 1
    need(all(t(first) == t(first + i*d) for i in range(lo)), d, first)
    return lo, first


def density(d, length):
    M = 1 << ((length-1)*d).bit_length()
    w = starts(d, length)
    a = (w & ((1 << M)-1)).bit_count()
    b = (w >> M).bit_count()
    return Fraction(2*a+b, 3*M)


def odd_target(n):
    """Proof for all odd n>=9 by two equal base-B digits, cubic note p.22."""
    q = n-4
    need(n >= 9 and n % 2 == 1, n)
    ell = (8*q).bit_length()
    while pow(2, ell, q) != 1:
        ell += 1
    B = 1 << ell
    Q = B*B
    d = (Q-1)//q
    c = (4-d) % 8
    x = 2*Q - d + c*(B+1)
    need(0 < c < (B-1)//q and 4*d < Q and q*d == Q-1)
    need(all(t(x+i*d) == 1 for i in range(n)), n)
    need(t(x-d) == 0 and t(x+n*d) == 0)
    return d,x
