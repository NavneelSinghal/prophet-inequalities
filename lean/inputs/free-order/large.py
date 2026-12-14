"""Check the absolute bound for q >= 1/100 and d <= 0.802.

See Sections 4 and 5 and Appendix A.3-A.5. Run with Python 3.9+
and optionally pass the desired number of worker processes. All
assertions are part of the verification. Coordinates and values
use the common scale S unless otherwise indicated.
"""

from math import isqrt
from pathlib import Path
import argparse

S = 10**26
U = S // 10**6
A = 74544034 * (S // 10**8)
ONE = S**4                 # units per one for integrated scores
ERROR = ONE // 10**15      # absolute allowance for one integrated score
STEP = S // 1000


def ceil(n, d):
    assert d > 0
    return -((-n) // d)


def log_floor(x, terms):
    # Sum lower bounds on the first 'terms' powers of x/S divided by j.
    s = 0
    p = x
    for j in range(1, terms + 1):
        s += p // j
        p = p*x // S
    return s


# For 0 <= x <= .94 S, loss(x) lies below S*(-log(1-x/S)) by < 40000.
# At 0.94 the omitted tail after 1200 terms is < 1/S, and at 1/60
# the tail after 15 terms is < 1/S. Power-rounding loss before division
# by j is < j in scaled units. Each divided term loses < 2 units.
TABLE = [log_floor(i * STEP, 1200) for i in range(941)]


def loss(x):
    assert 0 <= x <= 940 * STEP
    i, r = divmod(x, STEP)
    v = r*S // (S - i*STEP)
    return TABLE[i] + log_floor(v, 15)


def exp_minus(num, den):
    # Bracket exp(-num/den) at scale S without a transcendental library.
    # Use exp(-num/(128 den)) with consecutive Taylor sums, then square.
    assert 0 <= num <= 40*den
    low = high = lower = upper = S
    for j in range(1, 25):
        low = low*num // (128*den*j)
        high = ceil(high*num, 128*den*j)
        if j % 2:
            lower -= high
            upper -= low
        else:
            if j < 24:
                lower += low
            upper += high
    assert 0 < lower <= upper
    for _ in range(7):
        lower = lower*lower // S
        upper = ceil(upper*upper, S)
    return lower, upper


def polygon(d, vmax, samples, pieces):
    # Rational upper polygon. Slope/intercept pairs are rounded up.
    n, rem = divmod(S, d)
    q = min(d*d + vmax*S, n*d*d + rem*rem)
    k, sq = divmod(q, d*d)
    # l, h enclose omega, and dust0, dust1 enclose ell in (25).
    l = isqrt(sq)
    h = l + int(l*l < sq)
    assert 1 <= k <= n and 0 <= l <= h <= d and k*d+h <= S
    dust0, dust1 = S-k*d-h, S-k*d-l
    lines = [(S, 0)]
    for z in samples:
        assert d < z
        # Multiply by (z-d)^(k-1)/z^(k-1) exactly. Bound the product
        # Theta(z) and intercept nu using separate bounds on all factors.
        lower = exp_minus(dust1, z)[0] * (z-d)**(k-1)
        upper = exp_minus(dust0, z)[1] * (z-d)**(k-1)
        den = z**(k+1)
        gmin = lower * (z-d) * (z-h)
        bmin = lower * (dust0*(z-d)*(z-h) + k*d*z*(z-h) + l*z*(z-d))
        bmax = upper * (dust1*(z-d)*(z-l) + k*d*z*(z-l) + h*z*(z-d))
        m = S - (gmin*z + bmin) // (den*z)
        b = ceil(bmax, den*S)
        lines.append((m, b))
    lines.append((0, S))
    x, C = [0], [0]
    for j, ((m,b), (t,u)) in enumerate(zip(lines, lines[1:])):
        assert m > t and b < u
        where = (u-b)*S
        # Ceiling at the first intersection so the line x is higher.
        # Floor at the last intersection so the line 1 is higher.
        # In the last case the increasing line is BELOW 1 to the left
        # of the intersection.
        a = ceil(where, m-t) if j == 0 else where // (m-t)
        value = ceil(max(m*a+b*S, t*a+u*S), S)
        assert value*S >= max(m*a+b*S, t*a+u*S)
        if j == 0:
            assert value == a
            for i in range(1, pieces):
                x.append(a*i // pieces)
                C.append(x[-1])
        x.append(a)
        C.append(value)
    assert C[-1] == S
    return x, C


def parse(line):
    values = list(map(int, line.split()))
    d0,d1,v0,v1,B,c = [v*U for v in values[:6]]
    pieces, count = values[6:8]
    assert 1 <= pieces <= 1000 and 1 <= count <= 1000
    knots = [z*U for z in values[8:8+count]]
    extra = [z*U for z in values[8+count:25+count]]
    y = [z*U for z in values[25+count:]]
    assert len(knots) == count and len(extra) == 17
    assert min(knots) >= S//40 and all(l < r for l,r in zip(knots, knots[1:]))
    assert len(y) == pieces + count + 17
    assert S >= y[0] and y[-1] >= 0
    assert all(l >= r for l,r in zip(y, y[1:]))
    assert S//100 <= d0 < d1 <= 802*S//1000 and 0 <= v0 < v1 <= S//4
    assert 2*d1 <= B <= 12*S and S//2 <= c <= S
    return d0,d1,v0,v1,B,c,pieces,knots,extra,y


def check_cover(rows):
    # Unite all rectangles in each open horizontal-coordinate strip.
    # This check is independent of record order. Closed endpoints are
    # covered together with each strip.
    ends = sorted({d for row in rows for d in row[:2]})
    assert ends[0] == S//100 and ends[-1] == 802*S//1000
    for lo,hi in zip(ends,ends[1:]):
        reach = max(0, S*S//100 - hi*hi)
        intervals = sorted((row[2]*S, row[3]*S) for row in rows
                           if row[0] <= lo and hi <= row[1])
        for l,r in intervals:
            if l <= reach:
                reach = max(reach, r)
        assert reach >= min(S*S//4, hi*S-lo*lo, (S-lo)**2)
    return len(ends) - 1


def check_row(row, details=False):
    d0,d1,v0,v1,B,c,pieces,samples,extra,y = row
    x,C = polygon(d1, v1, samples, pieces)
    x.extend(extra)
    C.extend([S]*len(extra))
    m = len(y)
    # The slopes must lie in [0,1] and be nonincreasing, including on the tail.
    assert len(x) == len(C) == m+1 and S <= x[m] <= 2048*S
    mass = [r-l for l,r in zip(C,C[1:])]
    width = [r-l for l,r in zip(x,x[1:])]
    assert all(w > 0 and 0 <= a <= w for w,a in zip(width,mass))
    assert all(mass[i]*width[i+1] >= mass[i+1]*width[i] for i in range(m-1))

    # P[j] is x_j - Y(x_j) at scale S^2. Each pair (b,hb) is obtained
    # directly from the exact rational activation threshold.
    P, b, hb = [0], [0], [0]
    K1 = moment = 0
    for j, (w, yi) in enumerate(zip(width,y), 1):
        P.append(P[-1] + w*(S-yi))
        b.append(max(0, min(A, S-ceil(P[j]*S, c*x[j]))))
        hb.append(loss(b[j]))
        u = ceil(B*yi, S+B)
        K1 += w*(S+B)*(u*S-(S-u)*loss(u))
        moment += w*yi**2*(3*(S-d0)*S+2*v0*yi)
    # K1 and the integral in tau are rounded upward at scale S^4.
    # Round tau downward, then subtract a lower bound on tau*v0.
    integral = ceil(moment, 3*(S-d0+2*v0))
    tau = 2*((S*S-c*A)*S**2 - integral)
    assert tau >= 0
    constant = K1 - ONE - B*d0*(S*S-c*A) - tau*v0//S

    def R(j, u, H):
        return P[j]*max(0, H-hb[j]) - x[j]*c*max(0, u-b[j])

    def block(i, j, u, H):
        return (x[j]-x[i])*H*S*S + B*(R(j,u,H)-R(i,u,H))

    # All exact heights are used through floor(S*a*t). For each
    # contiguous block store its endpoint contributions. The ordinary
    # reward and every cell score have error <= ERROR in units of ONE.
    # Work backward from the rightmost vertex (suffix recursion).
    X = x[-1]
    cap = (S+B)*X*(loss(A*S//X)+40010) - B*c*A  # upper bound on Lambda_tail at scale S^3
    suffix = [0]*(m+1)
    next_line = [None]*(m+1)
    for i in range(m-1,-1,-1):
        line = [None]*(m+1)
        best = (S-C[i])*cap
        for j in range(i+1,m+1):
            u = A*(C[j]-C[i])//(x[j]-x[i])
            H = loss(u)
            F = block(i,j,u,H)
            line[j] = u,H,F
            correction = 0
            if j > i+1:
                # Remove, in turn, the left and right cell of [x_i,x_j].
                # Here k numbers the removed cell starting at zero.
                for k,l,r,stored in ((i,i+1,j,next_line[j]),
                                    (j-1,i,j-1,line[j-1])):
                    u0,h0,old = stored
                    part = block(k,k+1,u0,h0) - block(k,k+1,u,H)
                    fixed = block(l,r,u,H) - old
                    charge = part + 2*ERROR + ceil(width[k]*(fixed+2*ERROR), x[r]-x[l])
                    correction = max(correction, charge)
            best = max(best, F+ERROR+correction+suffix[j])
        suffix[i], next_line = best, line
    result = constant + suffix[0]
    if details:
        print('Grid cells', m, 'endpoint pairs', m*(m+1)//2)
        print('Using units of 10^-12 for the following bounds')
        print('Lower bound on tau', tau*10**12//ONE)
        print('Upper bound on K_1', ceil(K1*10**12, ONE))
        print('Upper bound on D_m', ceil(suffix[0]*10**12, ONE))
        print('Upper bound on (31)', ceil(result*10**12, ONE))
    assert result < -4*ONE//10**6, (d0,d1,v0,v1,result)
    return result


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    assert 94**1201*S < 1201*6*100**1200
    assert S < 16*59*60**15
    assert 4*(S-A) >= S and 12*100 < 94*13
    E = 40010
    assert 2048 * (E+24*(2*E+2)) * ONE < ERROR*S
    infile = Path(__file__).with_name('boxes.txt')
    rows = [parse(line) for line in infile.read_text(encoding='ascii').splitlines()]
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("workers", type=int, default=1, nargs="?",
                      help="number of worker processes for a full check")
    mode.add_argument("--row", type=int, help="inspect one 1-based line only")
    args = parser.parse_args()
    if args.row is not None:
        if not 1 <= args.row <= len(rows):
            parser.error("line number is outside the file")
        row = rows[args.row - 1]
        print("Single-row check only. Coverage is omitted.")
        print('Line', args.row, '(d0,d1,v0,v1,B,c) in 10^-6 units',
              tuple(z//U for z in row[:6]))
        check_row(row, details=True)
        print('PASS  selected rectangle')
        return
    workers = args.workers
    if workers < 1:
        parser.error("worker count must be positive")
    strips = check_cover(rows)
    if workers > 1:
        from multiprocessing import Pool
        with Pool(workers) as pool:
            bounds = pool.map(check_row, rows, chunksize=4)
    else:
        bounds = list(map(check_row, rows))
    worst = max(bounds)
    sizes = [len(row[-1]) for row in rows]
    pairs = sum(m*(m+1)//2 for m in sizes)
    index = bounds.index(worst)
    print('PASS  partition check, strips', strips, 'rectangles', len(rows))
    print('Largest grid', max(sizes), 'cells, endpoint pairs', pairs)
    print('Worst rectangle, line', index+1, 'in 10^-6 units',
          tuple(z//U for z in rows[index][:4]))
    print('Worst upper bound (rounded up to 10^-12 units)', ceil(worst*10**12, ONE))


if __name__ == '__main__':
    main()
