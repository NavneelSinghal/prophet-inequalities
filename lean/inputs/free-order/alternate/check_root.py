"""Rational midpoint quadrature for the two bounds on Gamma_star."""
from fractions import Fraction

S = 10**26
N = 2**14
R = 22


def exp_bound(n, upper):
    """Enclose S exp(-1/n) by an alternating Taylor sum."""
    term = value = Fraction(1)
    for j in range(1, 7 if upper else 8):
        term /= -n * j
        value += term
    return (S * value).__ceil__() if upper else (S * value).__floor__()


def quadrature(g, upper):
    # z = exp(-r) and z / (delta + (1+r) z) at the midpoints.
    delta = 1 / g - 1
    num, den = delta.numerator, delta.denominator
    z, step = exp_bound(2 * N, upper), exp_bound(N, upper)
    total = 0
    for i in range(R * N):
        numerator = 2 * N * den * z
        denominator = 2 * N * num * S + (2 * N + 2 * i + 1) * den * z
        total += (S * numerator + (denominator - 1 if upper else 0)) // denominator
        if i + 1 < R * N:
            z = (z * step + (S - 1 if upper else 0)) // S
    integral = Fraction(total, N * S)
    error = Fraction(28 * (N + 1), 24 * N**3)
    # The last midpoint has r < R. The tail is bounded by 3 exp(-R).
    return integral + error + Fraction(3 * z, S) if upper else integral - error


def main():
    low, high = Fraction(74544032, 10**8), Fraction(74544034, 10**8)
    eps = Fraction(1, 10**8)
    assert quadrature(low, True) < 1 - eps
    assert quadrature(high, False) > 1 + eps
    assert Fraction(7456, 10000) * (1 + Fraction(198, 802) * Fraction(137, 100)) < Fraction(998, 1000)
    x = Fraction(137, 100)
    term = val = Fraction(1)
    for j in range(1, 11):
        term *= x / j
        val += term
    assert val * (1 - Fraction(7456, 10000)) > 1
    # Two remainder estimates used in the C++ logarithm routine.
    assert Fraction(94, 100)**1201 / (1201 * Fraction(6, 100)) < Fraction(1, 10**18)
    assert Fraction(1, 600)**6 / (6 * (1 - Fraction(1, 600))) < Fraction(1, 10**14)
    print("PASS   0.74544032 < Gamma_star < 0.74544034")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
