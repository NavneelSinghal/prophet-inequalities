"""Compute the integer bin data for a raised-stream witness."""
from fixed_cert import HALF, ONE, Q, S, parse


def tuple_lean(fields):
    return "⟨" + ",".join(map(str, fields)) + "⟩"


def params(leaf, b):
    """Scalar endpoints from fixed_cert.Leaf.best, without any search."""
    l, a, z = leaf.l, leaf.a, leaf.z
    k, w = b.k, Q(b.w)

    def point(r, t):
        return ((Q(r)*t).ex()-S)/Q(r)

    U = Q(point(l.lo, a.lo).lo, point(l.hi, a.hi).hi)
    den = S-l*z
    floor = (Q(parse("0.72"))*(-l).ex()).high(U/den)
    H = (parse("0.723")-parse("0.277")*floor)/(S-parse("0.723")*(S-(-l).ex()))
    base = ONE/den
    G = Q(base.lo, max(base.hi, (S+l*H).hi))
    T = l.ex()-S
    L = (S+(HALF+H)*T/(S-a)).high(S+T/2+(a/2+H)*((ONE/a+T)*T))
    T = k.ex()-S
    sig = T*(ONE/(S-a)).low(ONE/a+T)
    excess = (l-k).clip()
    eta = a*(S-excess*excess/12)
    omega = eta*excess
    lower = (a/(S+(S-a)*T)).lo
    varlo = min(t*(S-t)//S for t in (lower, a.hi))
    avg = (Q(k.lo).ex()-S)/Q(k.lo) if k.lo > 0 else ONE
    weight = (Q(Q(-l.hi).ex().lo)*varlo*(avg.lo*k.ex())/2).lo
    slope = w*(2*S+omega)-w*w*sig
    off = (w*a*(S+2*S*omega/3)-w*w*(L-sig*H)+H*excess*(w*eta).low(w*w/a))/G
    return (S-Q(-k.hi).ex().lo, weight, slope.lo, off.lo,
            (HALF+k/12).hi, (S-(k-l).ex()).hi)


def row(leaf, n, values):
    prof, neg, late, cost = values
    if n.r < HALF:
        prof += Q(leaf.l.hi)/120
    return (n.x, n.y, prof.hi, neg.lo, late.hi,
            max(0, cost.lo) if n.y <= leaf.z.lo else 0)
