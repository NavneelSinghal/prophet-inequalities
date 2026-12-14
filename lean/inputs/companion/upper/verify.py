"""Verified Bellman bound for a bounded smooth mark law plus a unit windfall."""
import sys, math, json
from fractions import Fraction
from pathlib import Path
from bisect import bisect_left
if not __debug__:
    raise RuntimeError('Use Python without optimization flags.')

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core.checks import check
from core.interval48 import Interval, SCALE, ZERO, ONE, interval


# Proposition 4.1: exact input data and numerical integration settings.
QUANTILE_COEFFICIENT_SCALE = 10 ** 17
INITIAL_BRANCH_TIME = Fraction(1, 4)
COARSE_TIME_DENOMINATOR = 64
NEWTON_CENTER_ITERATIONS = 5  # Accuracy comes from the residual, not this count.
KNOT_GUARD_TICKS = 5  # Conservative guard when a reward overlaps a knot enclosure.
BOX_SPEED_LIMIT = 5  # Also the width multiplier of the first-exit box.
TAYLOR_DEGREE = 16
REMAINDER_LIMIT_TICKS = 10 ** 13  # Subdivide when the enclosed remainder exceeds this.
MIN_STEP = Fraction(1, 10 ** 19)  # Derivative-range fallback below this width.
PROPHET_TAYLOR_TERMS = 46  # Degree 45 including the constant term.
PROPHET_REMAINDER_FACTOR = 2  # Geometric upper bound on positive omitted exp terms.
ONLINE_UPPER = Fraction("1.44070484605476048294736829101710419568")
PROPHET_LOWER = Fraction("1.99368157245846325439643534349252996380")
STRICT_RATIO_UPPER = Fraction("0.722635382679586062634315114799230706")

def poly_multiply(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            r[j + k] += x * y
    return r

def poly_add_scaled(a, b, z=1):
    r = a + [Fraction(0)] * max(0, len(b) - len(a))
    for j, coefficient in enumerate(b):
        r[j] += z * coefficient
    return r

def decode_chebyshev(chebyshev_coefficients):
    chebyshev_previous = [Fraction(1)]
    chebyshev_current = [-Fraction(1), Fraction(2)]
    f = [Fraction(chebyshev_coefficients[0], QUANTILE_COEFFICIENT_SCALE)]
    for j, c in enumerate(chebyshev_coefficients[1:], 1):
        f = poly_add_scaled(f, chebyshev_current, Fraction(c, QUANTILE_COEFFICIENT_SCALE))
        chebyshev_previous, chebyshev_current = (chebyshev_current, poly_add_scaled(poly_multiply([-2, 4], chebyshev_current), chebyshev_previous, -1))
    return f

def integral(a):
    return [Fraction(0)] + [x / (j + 1) for j, x in enumerate(a)]

def derivative(a):
    return [j * x for j, x in enumerate(a) if j]

def horner(a, x):
    y = a[-1]
    for coefficient in reversed(a[:-1]):
        y = coefficient + x * y
    return y

def bernstein_min(a):
    n = len(a) - 1
    return min((sum((a[i] * Fraction(math.comb(j, i), math.comb(n, i)) for i in range(j + 1))) for j in range(n + 1)))

def interval_max(x, y):
    return Interval(max(x.lo, y.lo), max(x.hi, y.hi))
law = json.loads((Path(__file__).parent / 'quantile.json').read_text())
rate_exact = Fraction(law['rate'], QUANTILE_COEFFICIENT_SCALE)
lambda_star = interval(rate_exact)
d_exact = Fraction(law['anchor'], QUANTILE_COEFFICIENT_SCALE)
d = interval(d_exact)
spec = [(Fraction(end, law['size']), decode_chebyshev(a)) for end, a in law['rows']]
edges = [Fraction(0)] + [x for x, _ in spec]
poly = [a for _, a in spec]
quantile_pieces = []
for j, a in enumerate(poly):
    f = a[:]
    if j + 1 < len(poly):
        f[1] += poly[j + 1][0] - sum(f)
    check(bernstein_min(derivative(f)) > 0, 'Proposition 4.1: each quantile piece derivative is positive')
    quantile_pieces.append(f)
interval_quantile_pieces = [[interval(x) for x in a] for a in quantile_pieces]
quantile_derivative = [[interval(x) for x in derivative(a)] for a in quantile_pieces]
quantile_integral = [[interval(x) for x in integral(a)] for a in quantile_pieces]
float_coefficients = [[float(a) for a in arr] for arr in quantile_pieces]
interval_edges = [interval(x) for x in edges]
bin_widths = [interval(b - a) for a, b in zip(edges, edges[1:])]
edge_rewards = [interval(a[0]) for a in quantile_pieces] + [interval(sum(quantile_pieces[-1]))]
edge_lower_ticks = [x.lo for x in edge_rewards]
mean_reward = Fraction(0)
tails = [0] * len(interval_quantile_pieces)
for i in reversed(range(len(interval_quantile_pieces))):
    mean_reward += (edges[i + 1] - edges[i]) * sum(integral(quantile_pieces[i]))
    tails[i] = interval(mean_reward)
b_star = interval(1 + rate_exact * mean_reward)
check(0 < rate_exact < 1 and 0 < d_exact < quantile_pieces[0][0], 'Proposition 4.1: 0<lambda_*<1 and 0<d<Q_*(0)')
check(edges[-1] == 1 and all((x < y for x, y in zip(edges, edges[1:]))), 'Proposition 4.1: increasing quantile piece endpoints ending at 1')
check(b_star.lo > (lambda_star * d).hi, 'Proposition 4.1: b_*>lambda_* d')
derivative_lower_ticks = [math.floor(bernstein_min(derivative(f)) * SCALE) for f in quantile_pieces]
normalized_derivatives = []
for a in quantile_pieces:
    ff = a[:]
    row = []
    for k in range(1, len(a)):
        ff = [coefficient * Fraction(j, k) for j, coefficient in enumerate(ff) if j]
        row.append([interval(coefficient) for coefficient in ff])
    normalized_derivatives.append(row)

def inverse_at_ticks(i, y):
    """Enclose the local quantile root at one exact reward in integer ticks. Newton only supplies a center. The residual and Bernstein derivative lower bound certify both endpoints."""
    t = (y / SCALE - float_coefficients[i][0]) / (sum(float_coefficients[i]) - float_coefficients[i][0])
    z = interval(Fraction(float(min(1, max(0, t)))))
    lowticks = derivative_lower_ticks[i]
    for _ in range(NEWTON_CENTER_ITERATIONS):
        em = horner(interval_quantile_pieces[i], z) - Interval(y, y)
        val = em / horner(quantile_derivative[i], z)
        center_ticks = (z.lo + z.hi - val.lo - val.hi) // 2
        center_ticks = min(SCALE, max(0, center_ticks))
        z = Interval(center_ticks, center_ticks)
    err = horner(interval_quantile_pieces[i], z) - Interval(y, y)
    rad = (max(abs(err.lo), abs(err.hi)) * SCALE + lowticks - 1) // lowticks
    return (max(0, z.lo - rad), min(SCALE, z.hi + rad))

class StopLoss:
    """Stop-loss update and normalized time coefficients on one smooth branch."""

    def __init__(self, y, need_series=True):
        self.rank = []
        self.y0 = y
        self.i = -1
        if y.hi < edge_rewards[0].lo:
            self.value = b_star - lambda_star * y
            self.i = -1
            return
        if y.lo > edge_rewards[-1].hi:
            self.value = ONE
            self.i = -2
            return
        i = bisect_left(edge_lower_ticks, y.lo) - 1
        if not (0 <= i < len(interval_quantile_pieces) and y.lo >= edge_rewards[i].hi and (y.hi <= edge_rewards[i + 1].lo)):
            raise ArithmeticError('cell crossing')
        z = Interval(inverse_at_ticks(i, y.lo)[0], inverse_at_ticks(i, y.hi)[1])
        self.rank = [z]
        self.i = i
        self.value = 1 + lambda_star * (tails[i] - bin_widths[i] * horner(quantile_integral[i], z) - (1 - interval_edges[i] - bin_widths[i] * z) * y)
        if need_series:
            self.coef = [self.y0] + [horner(arr, z) for arr in normalized_derivatives[i]]
            self.der = Interval(max(derivative_lower_ticks[i], self.coef[1].lo), self.coef[1].hi)

    def nth(self, ys, j):
        """Return coefficient j of G(y(t)). Invert the local quantile series one coefficient at a time, then integrate G'(y) times y'."""
        if not j:
            return self.value
        if self.i < 0:
            return -lambda_star * ys[j] if self.i == -1 else ZERO
        if not hasattr(self, 'powers'):
            self.powers = [[ONE]] + [[ZERO] for _ in range(len(self.coef) - 1)]
        powr = self.powers
        k = j - 1
        if k > 0:
            for l in range(2, min(k, len(powr) - 1) + 1):
                powr[l].append(sum((self.rank[h] * powr[l - 1][k - h] for h in range(1, k) if k - h < len(powr[l - 1])), ZERO))
            for l in range(k + 1, len(powr)):
                powr[l].append(ZERO)
            zz = (ys[k] - sum((self.coef[l] * powr[l][k] for l in range(2, min(k + 1, len(powr)))), ZERO)) / self.der
            self.rank.append(zz)
            powr[1].append(zz)
        base = (-1 + interval_edges[self.i] + bin_widths[self.i] * self.rank[0]) * ys[j]
        return lambda_star * (base + bin_widths[self.i] * sum((self.rank[h] * ((j - h) * ys[j - h]) for h in range(1, j)), ZERO) / j)

def stop_loss_range(y):
    """Enclose the stop-loss update on an arbitrary reward interval, including knot crossings. The update is decreasing and globally Lipschitz with constant q < 1."""
    if y.lo == y.hi:
        try:
            return StopLoss(y, False).value
        except ArithmeticError:
            i = min(range(len(edge_rewards)), key=lambda i: abs(edge_rewards[i].lo - y.lo))
            base = edge_rewards[i]
            tail = tails[i] if i < len(interval_quantile_pieces) else ZERO
            value = 1 + lambda_star * (tail - (1 - interval_edges[i]) * base)
            radius = max(abs(y.lo - base.lo), abs(y.hi - base.hi)) + KNOT_GUARD_TICKS
            return Interval(value.lo - radius, value.hi + radius)
    return Interval(stop_loss_range(Interval(y.hi, y.hi)).lo, stop_loss_range(Interval(y.lo, y.lo)).hi)

def solution_coefficients(time, V_star_initial, U_star_initial, n):
    """Taylor coefficients for both Bellman states, including the division by remaining time in the pending state."""
    gv, gu = (StopLoss(V_star_initial), StopLoss(U_star_initial))
    if V_star_initial.hi < d.lo:
        pre = False
    elif V_star_initial.lo > d.hi:
        pre = True
    else:
        raise ArithmeticError('sure crossing')
    V_star = [V_star_initial]
    U_star = [U_star_initial]
    div_prev = ZERO
    for j in range(n):
        vf = gv.nth(V_star, j)
        uf = gu.nth(U_star, j)
        m = V_star[j] if pre else d if j == 0 else ZERO
        divj = (m - U_star[j] - div_prev) / time
        V_star.append(vf / (j + 1))
        U_star.append((uf + divj) / (j + 1))
        div_prev = divj
    return (V_star, U_star)

def step(t0, t1, V_star, U_star, deg=TAYLOR_DEGREE):
    """Prop. 4.1: check |V_*'|,|U_*'|<BOX_SPEED_LIMIT on the widened box.

    Given t0,t1 and starting value enclosures, return terminal enclosures.
    Use a Taylor remainder on one analytic branch or bisect/fall back.
    """
    h = interval(t1 - t0)
    start = interval(t0)
    time = Interval(start.lo, interval(t1).hi)
    rad = BOX_SPEED_LIMIT * h.hi
    vv = Interval(V_star.lo - rad, V_star.hi + rad)
    uu = Interval(U_star.lo - rad, U_star.hi + rad)
    gv = stop_loss_range(vv)
    gu = stop_loss_range(uu)
    ue = gu + (interval_max(d, vv) - uu) / time
    check(max(abs(gv.lo), abs(gv.hi), abs(ue.lo), abs(ue.hi)) < BOX_SPEED_LIMIT * SCALE, 'Proposition 4.1: step derivative magnitudes below box padding speed')
    try:
        a, b = solution_coefficients(time, vv, uu, deg + 1)
        aa = a[-1]
        bb = b[-1]
        rem = max(abs(aa.lo), abs(aa.hi), abs(bb.lo), abs(bb.hi))
        for _ in range(deg + 1):
            rem = (rem * h.hi + SCALE - 1) // SCALE
        if rem > REMAINDER_LIMIT_TICKS:
            raise ArithmeticError('remainder')
        a, b = solution_coefficients(start, V_star, U_star, deg)
        return (horner(a + [aa], h), horner(b + [bb], h))
    except ArithmeticError:
        if t1 - t0 < MIN_STEP:
            return (V_star + h * gv, U_star + h * ue)
        tm = (t0 + t1) / 2
        a, b = step(t0, tm, V_star, U_star, deg)
        return step(tm, t1, a, b, deg)

def verify(claimed_upper=STRICT_RATIO_UPPER):
    """Prop. 4.1: certify U_*(1)<=ONLINE_UPPER, P_*>=PROPHET_LOWER,
    and U_*(1)/P_*<claimed_upper. Return their three interval enclosures.
    """
    s = INITIAL_BRANCH_TIME
    time = interval(s)
    e = (-lambda_star * time).exp()
    V_star = b_star * (1 - e) / lambda_star
    U_star = (b_star * (time / lambda_star - (1 - e) / (lambda_star * lambda_star)) + d * (1 - e) / lambda_star) / time
    check(V_star.hi < d.lo and U_star.hi < edge_rewards[0].lo, 'Proposition 4.1: initial linear branch valid at s=1/4')
    for i in range(int(INITIAL_BRANCH_TIME * COARSE_TIME_DENOMINATOR), COARSE_TIME_DENOMINATOR):
        V_star, U_star = step(Fraction(i, COARSE_TIME_DENOMINATOR), Fraction(i + 1, COARSE_TIME_DENOMINATOR), V_star, U_star)
    P_star = 1 + d * (-lambda_star).exp()
    for i, arr in enumerate(quantile_pieces):
        h = edges[i + 1] - edges[i]
        a = edges[i]
        atom = Fraction(0)
        scale = Fraction(1)
        for j in range(PROPHET_TAYLOR_TERMS):
            atom += scale * sum((c / (k + j + 1) for k, c in enumerate(arr)))
            scale *= rate_exact * h / (j + 1)
        low = interval(atom)
        high = interval(PROPHET_REMAINDER_FACTOR * scale * sum((abs(c) for c in arr)))
        P_star = P_star + lambda_star * bin_widths[i] * (-lambda_star * (1 - interval_edges[i])).exp() * Interval(low.lo, low.hi + high.hi)
    ratio = U_star / P_star
    print('Online interval:', U_star)
    print('Prophet interval:', P_star)
    print('Ratio interval:', ratio)
    check(Fraction(U_star.hi, SCALE) <= ONLINE_UPPER,
          "Proposition 4.1: U_*(1) <= stated online upper", U_star)
    check(Fraction(P_star.lo, SCALE) >= PROPHET_LOWER,
          "Proposition 4.1: P_* >= stated positive prophet lower", P_star)
    check(Fraction(ratio.hi, SCALE) < claimed_upper,
          "Proposition 4.1: U_*(1)/P_* < claimed strict upper", ratio, claimed_upper)
    return U_star, P_star, ratio


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--claimed-upper', type=Fraction, default=STRICT_RATIO_UPPER,
                        help='Strict upper bound to certify (override for negative test).')
    verify(parser.parse_args().claimed_upper)
