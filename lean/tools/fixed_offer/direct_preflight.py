"""Check the three rectangle covers and compute bounds for the direct comparison."""
from argparse import Namespace
from collections import Counter
from pathlib import Path
import json
from hashlib import sha256
import direct_cert as d
from fixed_cert import HALF, ONE, Node, Q, S

WORK = Path(".lake/window-work")

SAVED = WORK / "direct-sweep.checkpoint"

PREFIX = 153


def plan_and_header():
    # DirectCertCover.smallRates, largeRates, lowCutoffs, highCutoffs, allCutoffs.
    assert d.ROOTS == [(4*10**38, 455*10**37, 10**39, 565*10**37),
                       (4*10**38, 455*10**37, 64*10**38, 9*10**39),
                       (455*10**37, 65*10**38, 10**39, 9*10**39)]
    args = Namespace(box=[], paper_tree=True, split=0, n=64, bins=12, times=None, ranks=None)
    splits = d.paper_splits()
    plan = list(d.paper_plan(args, splits))
    leaves = iter(plan)
    def cover(l, a):
        if (l, a) not in splits:
            assert next(leaves)[:2] == (l, a)
            return 1
        axis, m, left, right = d.divide(l, a)
        if axis == "rate":
            assert l.lo < m < l.hi and (left, right) == ((Q(l.lo, m), a), (Q(m, l.hi), a))
        else:
            assert axis == "cutoff" and a.lo < m < a.hi
            assert (left, right) == ((l, Q(a.lo, m)), (l, Q(m, a.hi)))
        return cover(*left) + cover(*right)
    roots = [cover(Q(l, L), Q(a, A)) for l, L, a, A in d.ROOTS]
    assert roots == [52, 66, 255] and next(leaves, None) is None
    print("root leaves", roots, "splits", len(splits), "grid counts (marks,bins,times,ranks)",
          dict(sorted(Counter(t[2:] for t in plan).items())), flush=True)
    return plan, d.checkpoint_header(args)


def cap(l, a):
    # The direct witness always has z = [0,0]. Thus Cap.den and baseG are 1.
    u = Q(d.initial(l.lo, a.lo).lo, d.initial(l.hi, a.hi).hi)
    floor = (Q(72*10**38)*(-l).ex()).high(u)
    denom = ONE - Q(723*10**37)*(ONE-(-l).ex())
    assert denom.lo > 0
    h = (Q(723*10**37)-Q(277*10**37)*floor)/denom
    return h, Q(S, max(S, (ONE+l*h).hi))


def entry(top, bot, h, row):
    n = Node(*row)
    # CertDuration.below, bracket and CertMoments.momentsOK. Because all
    # times, shifts and cutoffs are in [0,S], their signed differences
    # and products with the rate meet every expOK domain constraint.
    assert 0 <= n.r <= n.h <= S
    assert 0 <= n.ru <= n.ru2 <= S and 0 <= n.hu <= n.hu2 <= S
    assert top.u(n.r).hi <= n.x and top.v(n.h).hi <= n.x
    assert bot.u(n.ru).hi <= n.y and bot.v(n.hu).hi <= n.y
    assert n.ru2 == S or n.y <= bot.u(n.ru2).lo
    assert n.hu2 == S or n.y <= bot.v(n.hu2).lo
    prof, neg, late = n.coeff(top, bot)
    assert neg.lo >= 0 and late.lo >= 0
    return n.x, prof.hi, late.hi, d.pair(top, bot, h, n).hi-neg.lo


def tangent(l, a, h, g, lo, hi, w):
    """DirectCertTangent plus Fit.weightOK. The saved w is used verbatim."""
    assert 0 <= lo < hi <= l.hi and w >= 0
    k = Q(lo, hi)
    p = S-Q(-hi).ex().lo
    assert p > 0 and -S <= lo-l.hi and hi-l.lo <= S
    ek = k.ex()
    den = ONE+(ONE-a)*(ek-ONE)
    assert den.lo > 0
    lower = (a/den).lo
    var = min(x*(S-x)//S for x in (lower, a.hi))
    avg = ((Q(lo).ex()-ONE)/Q(lo)).lo if lo else S
    q = Q(-l.hi).ex().lo
    weight = (Q(q)*Q(var)*(Q(avg)*ek)/2).lo
    assert min(q, var, avg, weight) >= 0
    t = l.ex()-ONE
    first = (ONE/a+t)*t
    second = l.ex()*(l*(ONE/a-ONE)+t)
    if 2*a.lo >= S:
        n = first
    elif 2*a.hi < S:
        n = second
    else:
        n = Q(min(first.lo, second.lo), max(first.hi, second.hi))
    z = (ek-ONE)*(ONE/(ONE-a)).low(ONE/a+(ek-ONE))
    part = t/(ONE-a)
    adjust = (ONE+part/2+(part-z)*h).high(ONE+t/2+(a/2)*n+(n-z)*h)
    v = Q(w)
    slope = (v*Q(2*S)-v*v*z).lo
    offset = ((v*a-v*v*adjust)/g).lo
    theta = Q(HALF)+k/12
    err = ONE-(k-l).ex()
    assert slope >= 0 and theta.lo >= 0 and err.hi >= 0
    return p, weight, slope, offset, theta, err.hi


def leaf(path,index):
    with path.open('rb') as f:
        for i,line in enumerate(f):
            digest,data=line.rstrip(b'\n').split(b' ',1)
            assert sha256(data).hexdigest().encode()==digest
            if i==index+1:
                key,result=json.loads(data)
                assert not isinstance(result,str)
                return key,result
    raise IndexError(index)
