"""Check the normalized bound for q <= 1/100 (Section 3 and Appendix A.2).

Run with Python 3. No input or third-party packages are needed. The analytic
reduction and the bracket for Gamma_star are assumptions of this check.
"""
from fractions import Fraction
from itertools import accumulate
from operator import floordiv

# Scaled integers represent real numbers times S, except where noted.
S = 10**20
G_LO = 74544032 * (S // 10**8)
G_HI = 74544034 * (S // 10**8)
N = 256                         # r and z spacing 1/N
R = 16
END = N * R
BINS = 256                      # uniform in sqrt(epsilon)
M = 256                         # uniform in sqrt(u)
EPS = [4 * S * k**2 // (5 * BINS**2) for k in range(BINS + 1)]
U = [S * k**2 // M**2 for k in range(M + 1)]


def ceil_div(a, b):
    return -((-a) // b)


def exponential(i):
    """Enclose exp(-i/N) by the degree 79 and 80 Taylor polynomials.

    The remainder has the sign of the next term, by Taylor's theorem.
    At degree k, term and total have common denominator k! N**k.
    """
    term = total = den = 1
    for k in range(1, 81):
        den *= k * N
        term *= -i
        total = total * (k * N) + term
    return S * (total - term) // den, ceil_div(S * total, den)


def P(g, t, rounding):
    """Round S times P_(g/S)(t/S) in the given direction."""
    return rounding(g * S**2, S**2 - g * t)


def aggregate():
    """Bound the integral of A and store upper bounds on T for each bin."""
    el, eh = zip(*(exponential(i) for i in range(END + 1)))
    tl = [S - ceil_div((N + i) * e, N) for i, e in enumerate(eh)]
    th = [S - (N + i) * e // N for i, e in enumerate(el)]

    # R_0(z) <= max(z exp(-z)) * (3 + 2u + u^2)/6 on cell j.
    # The first factor peaks at index h, the polynomial at u = v/m.
    r_bound = []
    m = 10 * N
    for j in range(END):
        h = j + 1 if j < N else j
        v = min(j + 1, m)
        polynomial = 3 * m**2 + 2 * v * m + v**2
        r_bound.append(ceil_div(h * eh[h] * polynomial, N * 6 * m**2))

    # The last column stands for z >= R. An entry stays at one when no
    # finite prefix below forces a better upper bound on T.
    bounds = [[S] * (END + 1) for _ in range(BINS)]
    reached = [0] * END
    loss = [0] * END             # units 1/S^2
    # On the r tail use A=1. Cell masses increase with g.
    integral = (P(G_HI, S, ceil_div) - P(G_HI, tl[-1], floordiv)) * S
    for i in range(END):
        # For a disjoint pair the lower bound on D uses the nearest
        # endpoints k/N and h/N. Use the sign of b to enclose b exp(-k/N).
        row = r_bound.copy()
        for j in range(END):
            if j == i:
                continue
            k, h = (i, j + 1) if j < i else (i + 1, j)
            b = h - k - N
            num = N * el[h] + b * (eh[k] if b < 0 else el[k])
            row[j] -= 100 * max(0, num // h)

        prefix = list(accumulate(row, max))
        top = max(prefix[-1], R * eh[-1])   # z tail, D >= 0
        upper_mass = P(G_HI, th[i + 1], ceil_div) - P(G_HI, tl[i], floordiv)
        lower_mass = P(G_LO, tl[i + 1], floordiv) - P(G_LO, th[i], ceil_div)
        lower_mass = max(0, lower_mass)
        integral += top * upper_mass
        for j in range(1, END):
            loss[j] += lower_mass * (top - prefix[j])
            # Strict excess over the upper end of a bin implies that
            # T(z) < t_0((i+1)/N) throughout cell j for that entire bin.
            k = reached[j]
            while k < BINS and loss[j] > EPS[k + 1] * S:
                bounds[k][j] = th[i + 1]
                k += 1
            reached[j] = k
    return ceil_div(integral, S), bounds


def envelope(v):
    """Bound W at the U nodes by searching for maximizing line indices."""
    # T(z) <= z on (0,1/N] gives 1-Nu, included in the j=1 line.
    # The last line (1-u)/R ensures the maximum is nonnegative.
    v[1] = max(v[1], ceil_div(S, N))
    w = [0] * (M + 1)

    def search(first, last, left, right):
        if first > last:
            return
        k = (first + last) // 2
        u = U[k]
        # Compare N(v[j]-u)/j exactly. Slopes -N/j strictly increase,
        # so a maximizer at this node bounds the index on either side.
        best = left
        for j in range(left + 1, right + 1):
            if (v[j] - u) * best > (v[best] - u) * j:
                best = j
        w[k] = min(S - u, ceil_div(N * (v[best] - u), best))
        search(first, k - 1, left, best)
        search(k + 1, last, best, right)

    search(0, M, 1, END)
    return w


def integrals(v):
    # W is a supremum of affine functions, hence lies below each chord.
    # For y=1/10 use the largest denominator reciprocal on each cell.
    w = envelope(v)
    plain = weighted = 0
    for k in range(M):
        area = (U[k + 1] - U[k]) * (w[k] + w[k + 1])   # scale 2 S^2
        plain += area
        weighted += ceil_div(100 * S * area, 200 * S**2 - 29 * G_HI * U[k + 1])
    return Fraction(plain, 2 * S**2), Fraction(weighted, S)


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    assert S % (5*BINS**2) == S % (M**2) == S % 10**8 == 0
    integral, bounds = aggregate()
    # Local a, c, d denote the upper bound on g, kappa and d_* respectively.
    a, c, d = Fraction(G_HI, S), Fraction(29, 20), Fraction(1, 10)

    def score(k, b0, bd):
        # Both endpoint expressions increase in a for nonnegative B_0.
        def endpoint(y, b):
            return ((a * c)**2 * b - c * (1 - a)) / (1 - c * y)
        tilt = max(endpoint(0, b0), endpoint(d, bd))
        return Fraction(integral - EPS[k], S) + tilt

    # For epsilon >= 4/5 use W <= 1-u and the largest reciprocal.
    worst = score(BINS, Fraction(1, 2), 1 / (2 * (1 - a * c * d)))
    index = BINS
    for k, v in enumerate(bounds):
        value = score(k, *integrals(v))
        if value > worst:
            worst, index = value, k
    if worst >= -Fraction(1, 10000):
        raise ArithmeticError("The required strict inequality was not certified")
    print("PASS  normalized bound, scale", S)
    print("Integral upper bound", integral)
    print("Uniform upper bound", ceil_div(worst.numerator * S, worst.denominator))
    print("Worst bin lower endpoint", EPS[index])


if __name__ == "__main__":
    main()
