"""Compute the discount tables and check the moment bounds in units of 10^-9."""
from functools import lru_cache
from itertools import accumulate
from typing import NamedTuple

from window_checks.window_coarse import S, profiles
from window_checks.window_fine import M, fine, up
from window_checks.window_weights import weights


class Discount(NamedTuple):
    old: tuple
    w: tuple
    c: int
    D: int
    upper: tuple
    lower: tuple
    mass: tuple


def unscaled(w, height, Lhi, D):
    """Bounds.build's two running sums on each side, before rescaling."""
    lo = len(w)
    ar = sum(w)
    br = sum(v*(height[i]//M)//S for i, v in enumerate(w))
    al = bl = 0
    for i, v in enumerate(w):
        ar -= v
        br -= v*(height[i]//M)//S
        gap = (al//M)*(height[lo]//M)//S - up(bl, M)
        cross = (al//M)*(br//M)//S - up(up(bl, M)*up(ar, M), S)
        yield max(0, (gap+Lhi*cross//S)*S//D)
        al += v
        bl += up(v*up(height[i+1], M), S)


def verify_points(data, Lhi, ratio, height):
    """Use exact common denominators, independent of the rounded sums.

    With R = M*S, the denominators of height, A and B in StripDiscount
    are R, R and 2*R^2. The two moments for cell k use [0,k) and
    [k+1,lo), excluding k. The final test clears the positive denominator
    2*R^3*S of gap + L_hi*cross.
    """
    R = M*S
    lo = len(data.w)
    a = tuple(accumulate(data.w, initial=0))
    b = tuple(accumulate((v*(height[k]+height[k+1])
                          for k, v in enumerate(data.w)), initial=0))
    assert data.c >= 0 and data.D > 0
    for k in range(lo):
        al, bl = a[k], b[k]
        ar, br = a[lo]-a[k+1], b[lo]-b[k+1]
        gap = 2*al*height[lo]-bl
        cross = al*br-bl*ar
        numerator = gap*R*S + Lhi*cross
        assert ratio[k]*data.D*2*R**3 <= data.c*max(0, numerator), k
    assert not any(ratio[lo:])


def verify_rectangles(data, Lsum, Usum, Ulo, star):
    """Check all four types of rounded summand against the exact mesh."""
    lo, hi = len(data.w), len(data.mass)
    assert 0 < lo <= hi < M
    assert len(data.upper) == lo and len(data.lower) == hi
    # Each zeta value equals (T - (sum[end]-sum[start])) / T.
    T = 2*M*S
    assert Usum[hi] < T
    for k in range(lo):
        zu = T-Usum[lo]+Usum[k]
        zl = T-Lsum[lo]+Lsum[k+1]
        assert zu > 0 and zl > 0
        assert data.upper[k]*zu >= T*S
        assert 0 <= data.w[k]*zl**2 <= T**2*S
    for k in range(hi):
        zu = T-Usum[hi]+Usum[k]
        zl = T-Lsum[hi]+Lsum[k+1]
        assert zu > 0 and zl > 0
        assert data.lower[k]*zl <= T*S
        assert data.mass[k]*zu**2 >= T**2*S
    assert sum(data.upper) <= M*star <= sum(data.lower)
    assert (data.D-S)*M*S >= Ulo*sum(data.mass)


@lru_cache(maxsize=4)
def discount(i):
    """Return the integer discount inputs for profile i and verify them."""
    star = profiles()[i][1]
    b = weights(i)
    f = fine(i)
    lo, hi = b.chi
    old = tuple(l*u//S for l, u in zip(f.L[1:], f.U[1:]))
    old += (old[-1],)
    assert b.W[lo:] == old[lo:]
    if not star:
        assert (lo, hi) == (0, 0) and not any(b.ratio)
        return Discount(old, (), S, S, (), (), ())
    su = tuple(accumulate((u+v for u, v in zip(f.U, f.U[1:])), initial=0))
    sl = b.PR
    height = tuple(accumulate(old[:lo], initial=0))

    def u(end, start):
        return S-up(su[end]-su[start], 2*M)

    def l(end, start):
        return S-(sl[end]-sl[start])//(2*M)

    upper = tuple(up(S*S, u(lo, k)) for k in range(lo))
    lower = tuple(S*S//l(hi, k+1) for k in range(hi))
    mass = tuple(up(S*S, u(hi, k)**2//S) for k in range(hi))
    D = S + up(f.U[lo]*up(sum(mass), M), S)
    w = tuple(S*S//up(l(lo, k+1)**2, S) for k in range(lo))
    kernel = tuple(unscaled(w, height, f.L[hi], D))
    c = (S-10000)*S//(S+max(kernel))
    for k in range(lo):
        assert b.ratio[k] == kernel[k]*c//S
        assert b.W[k] == (S-b.ratio[k])*old[k]//S
        assert c*old[k] <= b.W[k]*S
    data = Discount(old, w, c, D, upper, lower, mass)
    verify_rectangles(data, sl, su, f.U[lo], star)
    verify_points(data, f.L[hi], b.ratio, height)
    return data
