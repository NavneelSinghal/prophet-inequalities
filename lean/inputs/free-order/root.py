"""Enclose Gamma_star by convex quadrature (Appendix A.1).

Set u = exp(-r). The new integrand g/(1-g+g*u*(1-log(u))) is
convex because u*(1-log(u)) is concave and the reciprocal is
convex and decreasing on positive arguments. The midpoint and
trapezoidal rules give lower and upper bounds on the entire [0,1].
All operations are integer arithmetic. The limit at u=0 is g/(1-g).
"""

from fractions import Fraction

S = 10**26
N = 2**16
K = 10**8


def loss(x):
    # Return a lower approximation to S * [-log(1-x/S)] for x/S <= 1/2.
    # Each power, when floored at every step, loses <2 units. Each
    # divided summand loses <3. The tail after term 96 is <1 unit.
    assert 0 <= x <= S//2
    term, total = x, 0
    for k in range(1, 97):
        total += term // k
        term = term*x // S
    return total


LOG_TWO = loss(S//2)


def density(g, u, upper):
    # g is measured in units of 1/K, u in units of 1/S.
    if u == 0:
        z = 0
    else:
        v, k = u, 0
        while v < S//2:
            v *= 2
            k += 1
        z = k*LOG_TWO + loss(S-v)
        if not upper:
            z += 289*(k+1)
    num = g*S**3
    den = (K-g)*S*S+g*u*(S+z)
    return -((-num)//den) if upper else num//den


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    assert S % (2*N) == 0 and S < 97*2**96
    g, h = 74544032, 74544034
    trap = density(g, 0, True) + density(g, S, True)
    trap += 2*sum(density(g, i*S//N, True) for i in range(1, N))
    mid = sum(density(h, (2*i+1)*S//(2*N), False) for i in range(N))
    assert trap*K < 2*N*S*(K-1)
    assert mid*K > N*S*(K+1)
    # Auxiliary inequalities for the case d >= 0.802 in Section 2.
    assert Fraction(7456, 10000) * (1 + Fraction(198, 802) * Fraction(137, 100)) < Fraction(998, 1000)
    x = Fraction(137, 100)
    term = val = Fraction(1)
    for j in range(1, 11):
        term *= x / j
        val += term
    assert val * (1 - Fraction(7456, 10000)) > 1
    print('PASS  convex quadrature, 0.74544032 < Gamma_star < 0.74544034')
    print('Upper bound on J(0.74544032) in 10^-12 units', -((-trap*10**12)//(2*N*S)))
    print('Lower bound on J(0.74544034) in 10^-12 units', mid*10**12//(N*S))
    print('PASS  bound for d >= 0.802')


if __name__ == '__main__':
    main()
