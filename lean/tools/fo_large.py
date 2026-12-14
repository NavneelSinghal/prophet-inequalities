"""Compute suffix bounds for the free-order rectangle checker from boxes.txt."""
from math import isqrt
from pathlib import Path

BOXES = Path(__file__).resolve().parents[1] / "inputs/free-order/boxes.txt"
S = 10**26
U = S // 10**6
A = 74544034 * (S // 10**8)
ERR = S**4 // 10**15
STEP = S // 1000


def ceil(n, d):
    return -((-n) // d)


def series(x, n):
    acc, p = 0, x
    for j in range(1, n + 1):
        acc += p // j
        p = p * x // S
        if not p:
            break
    return acc


TABLE = [series(i * STEP, 1200) for i in range(941)]


def loss(x):
    k, r = divmod(x, STEP)
    return TABLE[k] + series(r*S // (S-k*STEP), 15)


def exp_bounds(x, z):
    l = h = lo = hi = S
    for j in range(1, 25):
        l = l*x // (128*z*j)
        h = ceil(h*x, 128*z*j)
        if j % 2:
            lo -= h
            hi -= l
        else:
            if j < 24:
                lo += l
            hi += h
    for _ in range(7):
        lo, hi = lo*lo//S, ceil(hi*hi, S)
    return lo, hi


def polygon(d, v, samples, pieces):
    j, rem = divmod(S, d)
    k, sq = divmod(min(d*d+v*S, j*d*d+rem*rem), d*d)
    l = isqrt(sq)
    h = l + int(l*l < sq)
    d0, d1 = S-k*d-h, S-k*d-l
    lines = [(S, 0)]
    faces = [(0, 0, 0)] * pieces
    for z in samples:
        lo, hi = exp_bounds(d1, z)[0], exp_bounds(d0, z)[1]
        g0 = lo * (z-d)**(k-1)
        g1 = hi * (z-d)**(k-1)
        den = z**(k+1)
        gm = g0 * (z-d) * (z-h)
        bm = g0 * (d0*(z-d)*(z-h)+k*d*z*(z-h)+l*z*(z-d))
        bp = g1 * (d1*(z-d)*(z-l)+k*d*z*(z-l)+h*z*(z-d))
        lines.append((S-(gm*z+bm)//(den*z), ceil(bp, den*S)))
        faces.append((z, lo, hi))
    lines.append((0, S))
    x, y = [0], [0]
    for i, ((m,b),(t,u)) in enumerate(zip(lines, lines[1:])):
        z = (u-b)*S
        pt = z//(m-t) if i else ceil(z, m-t)
        if i == 0:
            for a in range(1, pieces):
                x.append(pt*a//pieces)
                y.append(x[-1])
        x.append(pt)
        y.append(ceil(max(m*pt+b*S, t*pt+u*S), S))
    return x, y, (j, k, h), faces


def certificate(line):
    r = list(map(int, line.split()))
    d0, d1, v0, v1, B, c = (i*U for i in r[:6])
    pieces, count = r[6:8]
    samples = [v*U for v in r[8:8+count]]
    x, C, params, faces = polygon(d1, v1, samples, pieces)
    x.extend(v*U for v in r[8+count:25+count])
    C.extend([S]*17)
    faces.extend([(0, 0, 0)]*17)
    y = [v*U for v in r[25+count:]] + [0]
    m = len(y)-1
    assert len(x) == len(C) == len(y) == len(faces)+1
    P, b, hb = [0], [0], [0]
    for i in range(m):
        P.append(P[-1]+(x[i+1]-x[i])*(S-y[i]))
        b.append(max(0, min(A, S-ceil(P[-1]*S, c*x[i+1]))))
        hb.append(loss(b[-1]))

    def R(j, u, H):
        return P[j]*max(0,H-hb[j])-x[j]*c*max(0,u-b[j])

    def block(i, j, u, H):
        return (x[j]-x[i])*H*S*S+B*(R(j,u,H)-R(i,u,H))

    cap = (S+B)*x[m]*(loss(A*S//x[m])+40010)-B*c*A
    D = [0]*(m+1)
    nxt = None
    for i in reversed(range(m)):
        row = [None]*(m+1)
        best = (S-C[i])*cap
        for j in range(i+1, m+1):
            u = A*(C[j]-C[i])//(x[j]-x[i])
            H = loss(u)
            F = block(i,j,u,H)
            row[j] = u,H,F
            corr = 0
            if j > i+1:
                for a,l,t,old in ((i,i+1,j,nxt[j]), (j-1,i,j-1,row[j-1])):
                    w,K,T = old
                    part = block(a,a+1,w,K)-block(a,a+1,u,H)+2*ERR
                    fixed = block(l,t,u,H)-T+2*ERR
                    corr = max(corr, part+ceil((x[a+1]-x[a])*fixed, x[t]-x[l]))
            best = max(best, F+ERR+corr+D[j])
        D[i], nxt = best, row
    return (d0,d1,v0,v1,B,c), params, faces, list(zip(x,C,P,b,hb,D,y))


def rows():
    return BOXES.read_bytes().decode().splitlines()


def lit(t):
    return '⟨'+','.join(map(str, t))+'⟩'


def packed(node):
    x,C,P,_,_,D,y = node
    out = 0
    for a,lo,hi in [(x,0,98),(C,98,185),(P,185,370),(D,370,735),(y,735,822)]:
        assert 0 <= a < 1 << (hi-lo)
        out |= a << lo
    return hex(out)


def render_dp(index, data, chunk=3200):
    (_,_,_,_,B,c), _, _, nodes = data
    m = len(nodes)-1
    name = f"nodes{index}"
    s = f"def {name} : List Node := [\n  " + ",\n  ".join(
        f"unpack {c} {packed(node)}" for node in nodes) + "]\n"
    x = name
    parts = []
    pos = 0
    while (m-pos)*(m-pos+1)//2 > chunk:
        n = max(1, chunk//(m-pos))
        part = f"chunk{index}_{pos}"
        s += f"\nprivate theorem {part} : checkSpan {B} {c} {n} {x} = true := by decide +kernel\n"
        parts.append((x,part,n))
        pos += n
        x = f"({x}.drop {n})"
    s += f"\nprivate theorem last{index} : checkDP {B} {c} {x} = true := by decide +kernel\n"
    s += f"\ntheorem dp{index} : checkDP {B} {c} {name} = true := by\n"
    for xs,part,n in parts:
        s += f"  refine check_join {n} {xs} {part} ?_\n"
    return s + f"  exact last{index}\n"


def group_text(records, chunk=3200):
    prelude = """module

public import ProphetSecretary.Proofs.FO.LargePack

/-! Suffix bounds proposed by tools/fo_large.py, checked by kernel reduction. -/
@[expose] public section
noncomputable section
namespace Sharp.FO.Large
set_option maxRecDepth 8192
set_option maxHeartbeats 0

"""
    return prelude+"\n".join(render_dp(i,d,chunk) for i,d in records)+"\nend Sharp.FO.Large\n"
