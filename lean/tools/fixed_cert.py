"""Generate integer witnesses for Sharp.Fixed.Cert.Leaf.check.

Run python3 -B tools/fixed_cert.py --help. Decimal parameters are parsed
exactly. Search uses floating point only to seed the time brackets. All
tests and all acceptance scores use the signed integer Q operations in
the Lean checker. The output is a witness for Lean to check.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from decimal import Decimal
from functools import lru_cache
from math import exp, expm1, factorial
from pathlib import Path
from time import perf_counter
from typing import NamedTuple

S = 10**40
PAD = 10**32  # grid spacing 10^-8 at scale 10^40
HALF = S // 2
MARGIN = S // 10**6
DEN = S**37 * factorial(37)


def parse(s):
    num, den = Decimal(s).as_integer_ratio()
    if num * S % den:
        raise ValueError(f"{s} does not fit the 40 decimal places of Q")
    return num * S // den


def ceil(n, d):
    return -((-n) // d)


@lru_cache(maxsize=16384)
def exponent(a):
    assert -S <= a <= S
    e = 0
    power = 1
    for n in range(1, 38):
        e = (e + power) * S * n
        power *= a
    return e * S // DEN - 1, ceil(e * S, DEN) + 1


@dataclass(frozen=True, slots=True)
class Q:
    """Endpoint integers are scaled. Division by an integer uses Q.byNat."""
    lo: int
    hi: int = None

    def __post_init__(self):
        if self.hi is None:
            object.__setattr__(self, "hi", self.lo)
        assert self.lo <= self.hi

    def __add__(self, b):
        if isinstance(b, int):
            return Q(self.lo + b, self.hi + b)
        return Q(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = Q(other) if isinstance(other, int) else other
        v = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Q(min(v)//S, ceil(max(v), S))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if isinstance(b, int):
            assert b > 0
            return Q(self.lo//b, ceil(self.hi, b))
        assert b.lo > 0
        return Q(min(self.lo*S//b.lo, self.lo*S//b.hi),
                 max(ceil(self.hi*S, b.lo), ceil(self.hi*S, b.hi)))

    def __pow__(self, n):
        out = Q(S)
        for _ in range(n):
            out = out * self
        return out

    def clip(self):
        return Q(max(0, self.lo), max(0, self.hi))

    def ex(self):
        return Q(exponent(self.lo)[0], exponent(self.hi)[1])

    def low(self, b):
        return Q(min(self.lo, b.lo), min(self.hi, b.hi))

    def high(self, b):
        return Q(max(self.lo, b.lo), max(self.hi, b.hi))

    def lean(self):
        return f"⟨{self.lo},{self.hi}⟩"


ONE = Q(S)


def last(lo, hi, test):
    """Search the input grid with certified comparisons at each step."""
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if test(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


@dataclass(frozen=True)
class Prices:
    l: int
    a: int

    def u(self, s):
        if s == 0:
            return Q(0)
        t = max(0, s-self.a)
        e = (Q(-self.l)*t).ex()
        return ((Q(s)-self.moment(s, 0) + self.moment(t, 0) - t*e) /
                Q(self.l)) / Q(s)

    def v(self, s):
        return Q(0) if s == self.a else self.moment(s-self.a, 0)

    @lru_cache(maxsize=32768)
    def duration(self, x, spent=False):
        # The floating point estimate only suggests an initial bracket.
        f = self.v if spent else self.u
        l, a = self.l/S, self.a/S

        def test(t):
            s = t*PAD/S
            if spent:
                return -expm1(-l*(s-a))/l <= x/S
            if s == 0:
                return True
            w = max(0., s-a)
            return s + expm1(-l*s)/l - expm1(-l*w)/l - w*exp(-l*w) <= s*l*(x/S)

        lo = last(0, S//PAD, test)*PAD
        if spent:
            lo = max(lo, self.a)
        hi = min(S, lo+PAD)
        while f(lo).hi > x:
            lo = max(0, lo-PAD)
        while hi < S and f(hi).lo < x:
            hi = min(S, hi+PAD)
        assert 0 <= lo <= hi <= S
        return lo, hi

    @lru_cache(maxsize=32768)
    def moment(self, s, j):
        e = (Q(-self.l)*s).ex()
        if j == 0:
            return (S-e)/Q(self.l)
        return (Q(j*S)*self.moment(s, j-1) - Q(s)**j*e)/Q(self.l)

    @lru_cache(maxsize=16384)
    def integ(self, s, j):
        return (Q(s)**(j+1)/(j+1)-self.moment(s, j))/Q(self.l)

    def up(self, s, j):
        t = max(s-self.a, 0)
        T = (Q(s)**(j+2)/(j+2) - self.integ(s, j))/Q(self.l)

        def E(i):
            return (self.integ(t, i)-self.moment(t, i+1))/Q(self.l)

        return T + E(j) + (self.a*E(0) if j == 1 else 0)

    def F(self, s, x):
        return Q(x)*Q(s)**3/6 - s*self.up(s, 0) + self.up(s, 1)

    def prefU(self, s, x):
        return Q(x)*Q(s)**2/2 - self.up(s, 0)

    @lru_cache(maxsize=16384)
    def pref(self, s, x, j):
        e = (Q(self.l)*self.a).ex()
        u = (e-S)/Q(self.l)
        return (x+u)*Q(s)**(j+1)/(j+1) - e*self.integ(s, j)

    def prefV(self, s, x, b):
        if s <= b:
            return (S-b)*self.pref(s, x, 0)
        return (self.pref(s, x, 0) - b*self.pref(b, x, 0)
                - self.pref(s, x, 1) + self.pref(b, x, 1))

    def K(self, r, h, c, x, b):
        w, v = max(0, r-c), max(0, h-c)

        def psi(t):
            return t*self.pref(t, x, 0)-self.pref(t, x, 1)

        def psi2(t):
            return (Q(t)**2*self.pref(t, x, 0)+self.pref(t, x, 2))/2-t*self.pref(t, x, 1)

        if h <= b:
            return (S-b)*psi(v)
        tail = Q(0)
        if b < w:
            d = [self.pref(w, x, j)-self.pref(b, x, j) for j in range(3)]
            tail = (w+b)*d[1] - (Q(w)*b)*d[0] - d[2]
        return (max(r-b, 0)*psi(w) + psi2(v)
                - psi2(max(0, max(r, b)-c)) + (S-h)*psi(v) - tail)


def cost(q, a, r, h):
    length = Q(r)**2/2 + Q(S-a)*h
    if h < a:
        sq = Q(r)**3/6 + (S-a)*Q(h)**2/2
    else:
        length -= Q(h-a)**2/2
        d = max(r-a, 0)
        sq = ((Q(r)**3-Q(d)**3+Q(h)**3-Q(max(r, a))**3)/6
              + (d*Q(r)**2+(S-h)*Q(h)**2)/2)
    return Q(72*S//100)*q - length + (S-q)*sq


class Node(NamedTuple):
    x: int
    y: int
    r: int
    h: int
    r0: int
    h0: int
    ru: int
    ru2: int
    hu: int
    hu2: int

    def lean(self):
        return "⟨" + ",".join(map(str, self)) + "⟩"

    def coeff(self, top, bot):
        x, y, r, h, _, _, ru, ru2, hu, hu2 = self
        gap = (ru2-ru)*(y-bot.u(ru)).clip() + (hu2-hu)*(y-bot.v(hu)).clip()
        prof = bot.prefU(ru, y) + bot.prefV(hu, y, top.a) + gap
        neg = (top.F(r, x) + top.K(r, h, 0, x, bot.a)).clip()
        late = (bot.F(max(r-HALF, 0), y) + bot.K(r, h, HALF, y, top.a)).clip()
        return prof, neg, late


class Bin(NamedTuple):
    k: Q
    w: int

    def lean(self):
        return f"⟨{self.k.lean()},{self.w}⟩"


class Reject(Exception):
    """The search found no witness in the requested budget."""


class Leaf:
    def __init__(self, l, a, n):
        assert 0 < l.lo <= l.hi <= 455*S//1000 and HALF <= a.lo <= a.hi <= 64*S//100
        self.l, self.a = l, a
        self.bot, self.top = Prices(l.hi, a.hi), Prices(l.lo, a.lo)
        self.q = Q(-l.hi).ex().lo
        qhi = Q(-l.lo).ex().hi

        def lower(x):
            r = self.bot.duration(x)[1]
            h = max(r, self.bot.duration(x, True)[1])
            return cost(self.q, a.lo, r, h).lo, r, h

        def upper(x):
            r = self.top.duration(x)[0]
            h = max(r, self.top.duration(x, True)[0])
            return cost(qhi, a.hi, r, h).hi, r, h

        zl = PAD*last(0, S//PAD, lambda m: lower(m*PAD)[0] > 0)
        zh = S-PAD*last(0, S//PAD, lambda m: upper(S-m*PAD)[0] < 0)
        low, rl, hl = lower(zl)
        high, ru, hu = upper(zh)
        if not (low > 0 and high < 0 and zl <= zh):
            raise Reject("no strict root bracket")
        self.z = Q(zl, zh)
        self.root = (rl, hl, ru, hu)
        self.nodes = []
        self.table = []
        for i in range(n):
            x, y = S*i//n, S*(i+1)//n
            m = min(x, zl)
            r0 = self.top.duration(m)[0]
            h0 = max(r0, self.top.duration(m, True)[0])
            r, h = min(S, r0+x-m), min(S, h0+x-m)
            ru, ru2 = self.bot.duration(y)
            hu, hu2 = self.bot.duration(y, True)
            assert self.top.v(h0).hi <= m
            node = Node(x, y, r, h, r0, h0, ru, ru2, hu, hu2)
            self.nodes.append(node)
            prof, neg, late = node.coeff(self.top, self.bot)
            prof += Q(l.hi)/120 if r < HALF else 0
            c = max(0, cost(self.q, a.lo, ru2, max(ru2, hu2)).lo) if y <= zl else 0
            self.table.append((x, y, prof, neg, late, c))

        def point(r, b):
            return ((Q(r)*b).ex()-S)/Q(r)

        U = Q(point(l.lo, a.lo).lo, point(l.hi, a.hi).hi)
        den = S-l*self.z
        floor = (Q(parse("0.72"))*(-l).ex()).high(U/den)
        self.H = (parse("0.723")-parse("0.277")*floor)/(S-parse("0.723")*(S-(-l).ex()))
        base = ONE/den
        self.G = Q(base.lo, max(base.hi, (S+l*self.H).hi))
        T = l.ex()-S
        self.L = (S+(HALF+self.H)*T/(S-a)).high(
            S+T/2 + (a/2+self.H)*((ONE/a+T)*T))

    def search(self, limit=9):
        self.bins = []
        self.margins = []

        def visit(k, depth):
            result = self.best(k)
            if result[0] >= MARGIN:
                self.bins.append(Bin(k, result[1]))
                self.margins.append(result[0])
                return
            if depth >= limit:
                raise Reject(f"rate bin {k.lo/S:g}..{k.hi/S:g} best {result[0]/S:g}")
            mid = (k.lo+k.hi)//2
            visit(Q(k.lo, mid), depth+1)
            visit(Q(mid, k.hi), depth+1)

        visit(Q(0, self.l.hi), 0)

    def best(self, k):
        a = self.a
        p = S-Q(-k.hi).ex().lo
        theta, err = HALF+k/12, S-(k-self.l).ex()
        T = k.ex()-S
        sig = T*(ONE/(S-a)).low(ONE/a+T)
        excess = (self.l-k).clip()
        eta = a*(S-excess*excess/12)
        omega = eta*excess
        lower = (a/(S+(S-a)*T)).lo
        varlo = min(t*(S-t)//S for t in (lower, a.hi))
        avg = (Q(k.lo).ex()-S)/Q(k.lo) if k.lo > 0 else ONE
        weight = (Q(self.q)*varlo*(avg.lo*k.ex())/2).lo
        assert p > 0 and weight >= 0 and self.G.lo > 0
        # Accumulated credit before each update is independent of w.
        rows = []
        B = 0
        for x, y, prof, neg, late, c in reversed(self.table):
            rows.append((x, B-(theta*prof-neg+err*late).hi))
            B += (y-x)*min(5*S, c*S//p)//S
        rows.sort(key=lambda t: t[1])

        def score(v):
            w = Q(v)
            slope = w*(2*S+omega)-w*w*sig
            if slope.lo < 0:
                return -S
            off = ((w*a*(S+2*S*omega/3)-w*w*(self.L-sig*self.H)
                    + self.H*excess*(w*eta).low(w*w/a))/self.G)
            # x and weight are nonnegative, so only lower endpoints enter.
            return min(weight*(slope.lo*x//S+off.lo)//S + credit for x, credit in rows)

        left, right = S//10, 7*S//10
        result = (-S, 0)
        for _ in range(9):
            u, v = (2*left+right)//3, (left+2*right)//3
            f = score(u)
            if f >= MARGIN:
                return f, u
            g = score(v)
            if g >= MARGIN:
                return g, v
            result = max(result, (f, u), (g, v))
            if f < g:
                left = u
            else:
                right = v
        return result

    def expression(self):
        box = "⟨"+",".join(q.lean() for q in (self.l, self.a, self.z))+"⟩"
        root = "⟨"+",".join(map(str, self.root))+"⟩"
        nodes = ",\n  ".join(n.lean() for n in self.nodes)
        bins = ",\n  ".join(b.lean() for b in self.bins)
        return f"⟨{box},{root},[\n  {nodes}],[\n  {bins}]⟩"

    def lean(self, kernel):
        proof = {
            "none": "",
            "node": "theorem acceptedNode : nodeOK sample.d (sample.nodes.headD firstNode) = true := by decide +kernel\n#print axioms acceptedNode\n",
            "leaf": "theorem accepted : sample.check = true := by decide +kernel\n#print axioms accepted\n",
        }[kernel]
        return f"""import ProphetSecretary.Proofs.Fixed.Cert
open Sharp.Fixed.Cert
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def firstNode : Node := {self.nodes[0].lean()}
def sample : Leaf := {self.expression()}
#eval sample.check
{proof}"""


class Tree:
    """Split a parameter box and emit one proof per accepted leaf.

    The budget counts parameter rectangles, including rejected parents.
    No search is started past that bound.
    """
    def __init__(self, args):
        self.args = args
        self.attempts = 0
        self.leaves = []
        self.joins = []
        l, L, a, A = args.box
        self.full = (l, L, a, A) == tuple(map(parse, ("0.04", "0.455", "0.5", "0.64")))
        self.top = self.visit(Q(l, L), Q(a, A), 0)

    def visit(self, l, a, depth):
        if self.attempts >= self.args.budget:
            raise Reject(f"stopped at the {self.args.budget} rectangle budget")
        self.attempts += 1
        if depth >= self.args.split:
            count = self.args.n << min(7, max(0, (depth-1)//2))
            try:
                w = Leaf(l, a, count)
                w.search(min(self.args.depth, 3+depth))
            except Reject as err:
                if depth >= self.args.limit:
                    raise Reject(f"{l}, {a} at depth {depth}: {err}") from err
            else:
                ident = f"L{len(self.leaves)}"
                w.table = []  # the output uses only nodes, bins and the root
                self.leaves.append((ident, w))
                return ident

        def midpoint(v):
            step = PAD if v.lo % PAD == v.hi % PAD == 0 else 1
            m = ((v.lo+v.hi)//(2*step))*step
            if not v.lo < m < v.hi:
                raise Reject("no interior midpoint on the parameter grid")
            return m

        if 2*(l.hi-l.lo) >= 3*(a.hi-a.lo):
            axis = "rate"
            m = midpoint(l)
            left = self.visit(Q(l.lo, m), a, depth+1)
            right = self.visit(Q(m, l.hi), a, depth+1)
        else:
            axis = "cutoff"
            m = midpoint(a)
            left = self.visit(l, Q(a.lo, m), depth+1)
            right = self.visit(l, Q(m, a.hi), depth+1)
        ident = f"J{len(self.joins)}"
        self.joins.append((ident, l, a, axis, m, left, right))
        return ident

    @staticmethod
    def header(imports=()):
        return ("module\n\npublic import ProphetSecretary.Proofs.Fixed.CertAssembly\n"
                + "".join(f"public import {name}\n" for name in imports)
                + "\n@[expose] public section\nopen Sharp.Fixed.Cert\n"
                "namespace RaisedWitness\n"
                "set_option maxHeartbeats 0\n"
                "set_option maxRecDepth 32768\n")

    @staticmethod
    def leaf(ident, w):
        return (f"def data{ident} : Leaf := {w.expression()}\n"
                f"theorem pass{ident} : data{ident}.check = true := by decide +kernel\n"
                f"def t{ident} : Tree := .leaf data{ident}\n"
                f"theorem ok{ident} : t{ident}.check {w.l.lean()} {w.a.lean()} = true :=\n"
                f"  exact_leaf pass{ident}\n")

    def assembly(self):
        for ident, l, a, axis, m, left, right in self.joins:
            yield (f"def t{ident} : Tree := .{axis} {m} t{left} t{right}\n"
                   f"theorem ok{ident} : t{ident}.check {l.lean()} {a.lean()} = true :=\n"
                   f"  join_{axis} (L:={l.lean()}) (A:={a.lean()}) (m:={m})"
                   f" ok{left} ok{right}\n")
        if self.full:
            yield (f"theorem numerical : NumericalLeaves := ⟨t{self.top},ok{self.top}⟩\n"
                   "theorem central : Sharp.Fixed.Central.Comparison :=\n"
                   "  central_comparison numerical\n#print axioms central\n")
        else:
            yield f"#print axioms ok{self.top}\n"
        yield "end RaisedWitness\n"

    def write(self, path, modules):
        if modules:
            path.mkdir(exist_ok=True)
            names = []
            for ident, w in self.leaves:
                names.append(f"Raised{ident}")
                with (path / f"{names[-1]}.lean").open("x") as out:
                    out.write(self.header())
                    out.write(self.leaf(ident, w))
                    out.write("end RaisedWitness\n")
            with (path / "RaisedJoin.lean").open("x") as out:
                prefix = ".".join(path.absolute().relative_to(Path.cwd()).parts)
                out.write(self.header(f"{prefix}.{name}" for name in names))
                out.writelines(self.assembly())
        else:
            with path.open("x") as out:
                out.write(self.header())
                for ident, w in self.leaves:
                    out.write(self.leaf(ident, w))
                out.writelines(self.assembly())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("box", type=parse, nargs=4, metavar="endpoint",
                        help="lower rate, upper rate, lower cutoff, upper cutoff")
    parser.add_argument("-n", type=int, default=128, help="number of mark cells")
    parser.add_argument("--depth", type=int, default=9, help="maximum rate bin subdivisions")
    parser.add_argument("--out", type=Path, help="write Lean sample to a new file")
    parser.add_argument("--kernel", choices=["none", "node", "leaf"], default="none")
    parser.add_argument("--tree", action="store_true", help="split rejected rectangles and emit kernel proofs for all leaves")
    parser.add_argument("--modules", action="store_true", help="with --tree use --out as a directory for individual Lean modules")
    parser.add_argument("--limit", type=int, default=22, help="maximum parameter subdivision depth")
    parser.add_argument("--split", type=int, default=0, help="minimum parameter subdivision depth")
    parser.add_argument("--budget", type=int, default=8, help="maximum number of attempted parameter rectangles")
    args = parser.parse_args()
    l, L, a, A = args.box
    assert args.n > 0 and args.depth >= 0
    if not 0 <= args.split <= args.limit or args.budget < 1:
        parser.error("require 0 <= split <= limit and budget >= 1")
    if args.modules and not (args.out and args.tree):
        parser.error("--modules requires --tree and --out")
    start = perf_counter()
    try:
        if args.tree:
            tree = Tree(args)
            cells = sum(len(w.nodes) for _, w in tree.leaves)
            bins = sum(len(w.bins) for _, w in tree.leaves)
            scores = sum(len(w.nodes)*len(w.bins) for _, w in tree.leaves)
            print(f"rectangles={tree.attempts} leaves={len(tree.leaves)} cells={cells}"
                  f" bins={bins} scores={scores} seconds={perf_counter()-start:.3f}")
            if args.out:
                tree.write(args.out, args.modules)
            return
        witness = Leaf(Q(l, L), Q(a, A), args.n)
        witness.search(args.depth)
    except Reject as e:
        print("No witness:", e)
        raise SystemExit(1) from e
    print(f"cells={args.n} bins={len(witness.bins)} min={min(witness.margins)/S:.9g}"
          f" seconds={perf_counter()-start:.3f}")
    if args.out:
        with args.out.open("x") as output:
            output.write(witness.lean(args.kernel))


if __name__ == "__main__":
    main()
