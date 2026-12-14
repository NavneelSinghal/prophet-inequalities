"""Fixed-point interval primitives for Proposition 4.1 (upper instance).

All ticks are integer multiples of 10^-48. Four-corner multiplication and
sign-aware positive-denominator division implement directed rounding. exp/log
use the same series as the critical point verifier, at this different scale.
"""
from fractions import Fraction
import math
from core.checks import check

SCALE = 10 ** 48
EXP_DEGREE = 38  # Taylor polynomial on [-1,1].
EXP_REMAINDER_FACTOR = 3  # e<3 gives 3/(EXP_DEGREE+1)!.
LOG_TERMS = 40  # Odd terms through degree 79.
LOG_FIRST_OMITTED = 2 * LOG_TERMS + 1
LOG_REMAINDER_FACTOR = 3  # Geometric tail with |(x-1)/(x+1)|<=1/3.
LOG_ARGUMENT_DENOMINATOR = 3


def ceildiv(a, b):
    return -(-a // b)

class Interval:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        if hi < lo:
            raise ArithmeticError('reversed interval')
        self.lo, self.hi = (lo, hi)

    @classmethod
    def exact(cls, x):
        x = Fraction(x) * SCALE
        return cls(x.numerator // x.denominator, ceildiv(x.numerator, x.denominator))

    def __add__(self, other):
        if not isinstance(other, Interval):
            other = Interval.exact(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)
    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Interval):
            if isinstance(other, int):
                if other >= 0:
                    return Interval(self.lo * other, self.hi * other)
                return Interval(self.hi * other, self.lo * other)
            other = Interval.exact(other)
        p = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Interval(min(p) // SCALE, ceildiv(max(p), SCALE))
    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Interval):
            if isinstance(other, int):
                check(other > 0, 'upper interval division: integer denominator > 0')
                return Interval(self.lo // other, ceildiv(self.hi, other))
            other = Interval.exact(other)
        check(other.lo > 0, 'upper interval division: interval denominator > 0', (other.lo, other.hi))
        return Interval(self.lo * SCALE // (other.hi if self.lo >= 0 else other.lo), ceildiv(self.hi * SCALE, other.lo if self.hi >= 0 else other.hi))

    def __rtruediv__(self, other):
        return Interval.exact(other) / self

    def exp(self):
        check(-SCALE <= self.lo <= self.hi <= SCALE, 'upper exp: argument in [-1,1]')
        result = ONE
        for i in reversed(range(1, EXP_DEGREE + 1)):
            result = ONE + self * result / i
        err = ceildiv(EXP_REMAINDER_FACTOR * SCALE, math.factorial(EXP_DEGREE + 1))
        return Interval(result.lo - err, result.hi + err)

    def log(self):
        check(SCALE // 2 < self.lo <= self.hi < 2 * SCALE, 'upper log: argument in (1/2,2)')
        w = (self - 1) / (self + 1)
        w2 = w * w
        a = ZERO
        for i in reversed(range(LOG_TERMS)):
            a = ONE / (2 * i + 1) + w2 * a
        result = 2 * w * a
        err = ceildiv(LOG_REMAINDER_FACTOR * SCALE, LOG_FIRST_OMITTED * LOG_ARGUMENT_DENOMINATOR ** LOG_FIRST_OMITTED)
        return Interval(result.lo - err, result.hi + err)

    def __repr__(self):
        return f'[{self.lo}/{SCALE}, {self.hi}/{SCALE}]'
ZERO, ONE = map(Interval.exact, (0, 1))

def interval(x):
    return Interval.exact(x)

