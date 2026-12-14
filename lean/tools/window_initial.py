"""Small certificates for the two initial window polygons in win-num.tex.

python3 tools/window_initial.py                 # two lines, 101 integers per line
python3 tools/window_initial.py --target sharp  # same units and format as initial.cpp
python3 tools/window_initial.py --emit          # output the witnesses as JSON
python3 tools/window_initial.py --check         # verify a JSON witness from stdin

Floating-point optimization proposes witnesses. The numerical checks use
integer and rational arithmetic. The Lean proof verifies the witnesses.

For each y, write v=z*delta, q=r-z for one edge in win:order. We prove
v <= P(r)-P(q), P=0 below y, so the total is at most P(1). For r<=y
there is no positive contribution. For r>=y put p=1-y/k and set

  P(r) = H + p*(r-k) + A*(r-k)^2/2       on [y,k]
       = H + r-k - y*log(r/k)            on [k,1].

The conditions below give P(y)>=0, 0<=P'<=1, P convex on [y,1].
Replace b by its lower bound. Let e[j] be lower bounds on E at equal
subinterval midpoints. By convexity of E and Jensen, for x>=0 with all
denominators positive, J(x)=integral x/(1-xE) >= y*avg x/(1-x*e[j]).
A tangent at u to the latter gives J(x)>=a*x-d. Only midpoint denominators
at u need to be positive. The true E need not admit u.

For q>=y use M<=avg E, c=b*y-M>=0. Jensen gives
r >= exp(b*v)*(M*z+y/(1-delta)) >= M*z+(1+b*v)*y/(1-delta),
so delta <= (r-y-M*z)/(r+c*z). See check_shape below.

For q<y suppose v>P(r). The edge inequality weakens on replacing v by
P(r), preserving positive denominators. With x=z*exp(b*P(r))/r we get
P(r)+J(x)<x*Q(r), Q(r)=r*exp(-b*P(r)), x<=exp(b*P(r)).
Q is increasing and concave on [y,1] since 0<=b*r*P'<=1 and P''>=0.
We rule this out on a short partition of [y,1] using supporting lines.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
import json
import math
import sys
import time

S = 10**8
D = 10**16
N = 25
TARGETS = {"base": 72000000, "sharp": 72263539}


def floor(x, scale=D):
    return x.numerator * scale // x.denominator


def down(x):
    return F(floor(x), D)


def up(x):
    return -down(-x)


def exp_lo(x):
    """0<=x<=1. Horner with floor at each step. exp(x)-result < 4/D.

    The accumulated rounding error is <= sum 1/j! / D < 3/D.
    The remainder of the degree 20 Taylor polynomial is <= 3/21! < 1/D.
    """
    assert 0 <= x <= 1
    v = D
    for j in range(20, 0, -1):
        v = D + v*x.numerator // (x.denominator*j)
    return F(v, D)


def log_bounds(t):
    """log(t)=2*atanh(w). After 30 terms the tail is <= 4/2^61."""
    w = (t-1)/(t+1)
    assert 0 <= w <= F(1, 2)
    a, b = w.numerator, w.denominator
    v = 0
    for j in range(59, 0, -2):
        v = (2*D*a*b + v*a*a*j)//(j*b*b)
    # Error from flooring <= (1+1/4+...)/D, tail < 1/D.
    return F(v, D), F(v+3, D)


def primitive(U, t):
    """Exact integral from zero to t on the 100-cell linear polygon."""
    i = floor(t, 100)
    v = F(sum(U[:i]) * 2 + U[i] - U[0], 200*S)
    if i == 100:
        return v
    x = t - F(i, 100)
    return v + x*(U[i]+50*x*(U[i+1]-U[i]))/S


class Node:
    def __init__(self, g, U, C, gap, i):
        y = self.y = F(i, 100)
        self.b = down(max(g, (1-primitive(U, y))/(1-y)))
        assert 0 < self.b <= 1
        cy = primitive(C, y)
        t = [y*F(2*j+1, 2*N) for j in range(N)]
        self.e = [down(max(g*(y-x), cy-primitive(C, x)-gap)) for x in t]
        self.M = min(self.b*y, sum(self.e)/N)
        self.c = self.b*y - self.M
        assert 0 < self.M < 1 and self.c >= 0

    def check_shape(self, params):
        y, b, M, c = self.y, self.b, self.M, self.c
        k, H, A = (F(t, D) for t in params)
        self.k, self.H, self.A = k, H, A
        assert y < k <= 1 and 0 <= A <= y/k**2
        p = self.p = 1-y/k
        assert self.val(y)[0] >= 0
        # r<=k: delta bound convex in z. Compare with p+A*(r-k-z/2).
        # At z=0 this follows from concavity of 1-y/r, A<=y/k^2.
        # At z=r-y the cross-multiplied difference is quadratic in r.
        def difference(r):
            return ((p+A*((r+y)/2-k))*(r+c*(r-y)) - (1-M)*(r-y))
        assert min(difference(y), difference(k)) >= 0
        if A:
            m = ((1-M)+A*c*y/2-(p+A*(y/2-k))*(1+c))/(A*(1+c))
            if y < m < k:
                assert difference(m) >= 0
        # r>=k: P'(t)>=P'(r)-max(A,y/(r*k))*(r-t) for y<=t<=r.
        # Integrate and compare, using z<=r-y. Both differences below
        # are concave in r after distributing the maximum.
        if k < 1:
            for r in (k, F(1)):
                assert 2*y*(b*r-c) >= r*(r+c*(r-y))*max(A, y/(r*k))

    def val(self, r):
        """Bounds on P, exact derivative."""
        k, y = self.k, self.y
        if r <= k:
            v = self.H+self.p*(r-k)+self.A*(r-k)**2/2
            return v, v, self.p+self.A*(r-k)
        lo, hi = log_bounds(r/k)
        return self.H+r-k-y*hi, self.H+r-k-y*lo, 1-y/r

    def point(self, r):
        v, w, slope = self.val(r)
        E = exp_lo(self.b*v)
        return v, slope, E, r/(exp_lo(self.b*w)+F(4,D)), r/E

    def line(self, u):
        """Round tangent slope down and intercept -d down."""
        assert u >= 0
        a = d = 0
        for e in self.e:
            den = D*D - floor(e)*u
            assert den > 0
            den2 = den*den
            a += D**5 // den2
            d -= (-floor(e)*u*u*D**2) // den2
        return self.y*a/(N*D), self.y*d/(N*D)

    def verify_piece(self, l, h, data):
        # data stores integer contact(s), or no contact if Q(h)<=y.
        qh = self.point(h)[4]
        if not data:
            return qh <= self.y
        ql = self.point(l)[3]
        a, d = self.line(data[0])
        if len(data) == 1:
            # a<=Q(r): worst x is exp(bP(r)). Check
            # P+a exp(bP)-r-d >= 0 by a tangent in r.
            if a > ql:
                return False
            x = None
        else:
            assert len(data) == 2
            aa, dd = self.line(data[1])
            if not ((a <= ql or d == 0) and aa >= qh and aa > a and dd >= d):
                return False
            # Bracketing lines: minimum at intersection x. If d=0
            # and Q(r)<a, the first line suffices for all x>=0.
            x = (dd-d)/(aa-a)
        for t in ((l+h)/2, l, h):
            v, s, E, _, _ = self.point(t)
            def lower(r):
                # Using E<=exp(bP(t)) is safe in both tangent bounds.
                dt = r-t
                if x is None:
                    return v+s*dt+a*E*(1+self.b*s*dt)-r-d
                return v+s*dt+a*x-d-x*(t+(1-self.b*s*t)*dt)/E
            if min(lower(l), lower(h)) >= 0:
                return True
        return False

    def verify(self, witness):
        params, pieces = witness
        self.check_shape(params)
        l = self.y
        for endpoint, data in pieces:
            h = F(endpoint, D)
            assert l < h <= 1 and self.verify_piece(l, h, data)
            l = h
        assert l == 1
        return self.val(F(1))[1]

def propose(node):
    """Floating point search only. The verifier checks the output afresh."""
    y, b, e = float(node.y), float(node.b), list(map(float, node.e))

    def tangent(u):
        a = d = 0.
        for t in e:
            w = 1/(1-u*t)**2
            a += w
            d += t*w
        return y*a/N, y*u*u*d/N

    def terminal(r):
        # At an interior optimizer r=J'(x)*exp(b*d(x)), v=d(x).
        # If z=r binds instead, solve v+J(exp(b*v))=r.
        l, h = 0., 1/e[0]
        for _ in range(32):
            x = (l+h)/2
            a, d = tangent(x)
            if a > r or b*d > 8 or a*math.exp(b*d) > r:
                h = x
            else:
                l = x
        x = l
        a, d = tangent(x)
        if x <= math.exp(b*d):
            return d, x*math.exp(-b*d)/(1+b*x*a)
        l, h = 0., r
        for _ in range(32):
            v = (l+h)/2
            x = math.exp(b*v)
            if x*e[0] >= 1 or v+y*sum(x/(1-x*t) for t in e)/N > r:
                h = v
            else:
                l = v
        x = math.exp(b*l)
        return l, 1/(1+b*x*tangent(x)[0])

    if terminal(1.)[1] >= 1-y:
        k = 1.
    else:
        l, h = y, 1.
        for _ in range(19):
            r = (l+h)/2
            if terminal(r)[1] > 1-y/r:
                l = r
            else:
                h = r
        k = (l+h)/2
    eps = .001*y*(1-y)
    H = terminal(k)[0]+eps
    A = min(y/k**2*(1-1e-8), max(0.,2*((k-y)*(1-y/k)-H)/(k-y)**2))
    params = [round(D*t) for t in (k,H+eps/4,A)]
    node.check_shape(params)

    def root(q, high):
        if q <= y:
            return 0
        l, h = 0., 1/e[0]
        for _ in range(31):
            x = (l+h)/2
            if tangent(x)[0] < q:
                l = x
            else:
                h = x
        return max(0, round(D*(h+1e-8 if high else l-1e-8)))

    @lru_cache(None)
    def contacts(j):
        q = float(node.point(F(j,D))[3])
        return root(q, False), root(q, True)

    def choose(i, j):
        l, h = F(i,D), F(j,D)
        if float(node.point(h)[4]) <= y and node.verify_piece(l,h,[]):
            return []
        X = math.exp(b*float(node.val((l+h)/2)[0]))
        if X*e[0] < 1:
            edge = [round(D*X)]
            if node.verify_piece(l,h,edge):
                return edge
        pair = [contacts(i)[0],contacts(j)[1]]
        if node.verify_piece(l,h,pair):
            return pair
        return None

    pieces = []
    def visit(i,j,depth):
        data = choose(i,j)
        if data is not None:
            pieces.append([j,data])
        else:
            assert depth < 17, (i,j)
            m = (i+j)//2
            visit(i,m,depth+1)
            visit(m,j,depth+1)
    visit(floor(node.y),D,0)
    return [params,pieces]


def polygon(name, rounds=4, witness=None):
    """Verify or produce a sequence of simultaneous upper profile updates."""
    g = F(TARGETS[name], S)
    U = [-floor(-g/(1-g*(1-F(j,100))),S) for j in range(101)]
    result = []
    count = lines = 0
    start = time.monotonic()
    for step in range(rounds):
        C = [min(v,240000000) for v in U]
        gap = primitive(U,F(1))-1
        assert gap > 0
        V = U[:]
        rows = []
        for i in range(1,100):
            node = Node(g,U,C,gap,i)
            try:
                row = propose(node) if witness is None else witness[step][i-1]
                upper = node.verify(row)
                assert upper <= 1
            except Exception:
                print(name,'round',step+1,'node',i,file=sys.stderr)
                raise
            V[i] = min(U[i],V[i-1],-floor(-g/(1-g*upper),S))
            rows.append(row)
            count += len(row[1])
            lines += sum(len(data) for _, data in row[1])
        result.append(rows)
        U = V
        print(f'{name} round {step+1} area {float(primitive(U,F(1))):.10f}, '
              f'{count} pieces, {lines} tangents, {time.monotonic()-start:.2f}s',
              file=sys.stderr)
    return U, result


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--target', choices=list(TARGETS))
    parser.add_argument('--rounds', type=int, default=4)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--emit', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    def reject(s):
        raise ValueError(f'Expected integer, received {s}')
    data = json.load(sys.stdin, parse_float=reject, parse_constant=reject) if args.check else {}
    output = {}
    for name in TARGETS if args.target is None else [args.target]:
        U, cert = polygon(name, args.rounds, data[name] if args.check else None)
        if args.emit:
            output[name] = cert
        else:
            print(*U)
    if args.emit:
        print(json.dumps(output,separators=(',',':')))


if __name__ == '__main__':
    main()
