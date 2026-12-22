"""Independent integer-ring and rational interpolation checks for D1-23 at cf3bf7b."""

from fractions import Fraction
from itertools import product
from math import comb, prod


# name, exponent, common denominator (None means a gate), closed box,
# pairs of (numerator or reported activation, one-letter offset).
FIXTURES = (
    ("two axes", 3, 4, ((1, 2), (1, 2)),
     ((1, (0, 0)), (2, (1, 0)), (1, (0, 1)), (3, (1, 1)))),
    ("duplicates", 5, 2, ((3, 6),),
     ((0, (0,)), (1, (0,)), (2, (2,)), (1, (2,)), (0, (4,)))),
    ("unit", 3, None, ((3, 4), (3, 4)),
     ((Fraction("7/8"), (1, 1)), (Fraction("1/8"), (0, 1)))),
    ("hole", 3, 1, ((1, 1),), ((1, (0,)), (1, (2,)))),
    ("large", 65, 1, ((0, 65),), ((1, (0,)), (1, (1,)))),
    ("empty product", 0, 1, ((-1, 0),), ()),
    ("no entries", 1, 1, (), ()),
    ("no axes", 2, 4, (), ((2, ()), (1, ()))),
    ("empty range", 1, 1, ((1, 0),), ((1, (1,)),)),
    ("threshold tie", 2, None, ((2, 2),),
     ((Fraction("1/2"), (1,)), (Fraction("3/8"), (2,)))),
)


def dual_weights(degree, left, right):
    """Write the interval coefficient functional as a sum of point evaluations."""
    values = [Fraction(0)] * (degree + 1)
    basis = [Fraction(1)]  # binomial(x, order)
    for order in range(degree + 1):
        weight = sum(c for j, c in enumerate(basis) if left <= j <= right)
        for q in range(order + 1):
            values[q] += weight * (-1) ** (order - q) * comb(order, q)
        basis = [(a - order * b) / (order + 1)
                 for a, b in zip([Fraction(0)] + basis, basis + [Fraction(0)])]
    return tuple((q, w) for q, w in enumerate(values) if w)


def interpolate(n, denom, box, pairs):
    # Use the original entries, including duplicates and zero terms.
    data = [(Fraction(int(v >= Fraction(1, 2))) if denom is None
             else Fraction(v, denom), point) for v, point in pairs]
    axes = [dual_weights(n * max((p[r] for _, p in data), default=0), lo, hi)
            for r, (lo, hi) in enumerate(box)]
    answer = Fraction(0)
    for node in product(*axes):  # interpolation nodes on score and budget axes
        polynomial = sum((v * prod(node[r][0] ** digit for r, digit in enumerate(p))
                          for v, p in data), Fraction(0))
        answer += prod(w for _, w in node) * polynomial ** n
    return answer


def geometric(base, length, modulus):
    """Return the power and the sum starting at exponent zero, without division."""
    if length == 0:
        return 1, 0
    p, s = geometric(base, length // 2, modulus)
    series = s * (1 + p) % modulus
    square = p * p % modulus
    if length % 2:
        return square * base % modulus, (series + square) % modulus
    return square, series


def ring(n, denom, box, pairs):
    if n == 0:
        return Fraction(all(lo <= 0 <= hi for lo, hi in box))
    terms = {}
    for value, point in pairs:
        if denom is None:
            value = int(2 * value.numerator >= value.denominator)
        if value:
            terms[point] = terms.get(point, 0) + value
    if not terms:
        return Fraction(0)
    mass = sum(terms.values())
    axes = []
    for r, (lo, hi) in enumerate(box):
        degree = n * max(p[r] for p in terms)
        lo, hi = max(lo, 0), min(hi, degree)
        if lo > hi:
            return Fraction(0)
        axes.append((2 ** degree.bit_length(), lo, hi - lo + 1))
    period = max([2] + [p for p, _, _ in axes])
    half = period // 2
    height = n * mass.bit_length()
    height += (-height) % half
    modulus = 2 ** height + 1
    if mass ** n >= modulus - 1:
        raise ArithmeticError("insufficient lift range")

    def visit(axis, point, multiplier):
        if axis == len(axes):
            total = sum(v * prod(pow(x, digit, modulus) for x, digit in zip(point, p))
                        for p, v in terms.items())
            return multiplier * pow(total, n, modulus) % modulus
        p, start, width = axes[axis]
        # Use positive phases for the box and reciprocal phases for the signal.
        step = pow(2, 2 * height // p, modulus)
        if pow(step, p, modulus) != 1 or (p > 1 and pow(step, p // 2, modulus) != modulus - 1):
            raise ArithmeticError("invalid axis root")
        total = 0
        for f in range(p):
            x = pow(step, f, modulus)
            weight = pow(x, start, modulus) * geometric(x, width, modulus)[1]
            total += visit(axis + 1, point + (pow(step, p - f, modulus),),
                           multiplier * weight % modulus)
        return total % modulus

    result = visit(0, (), 1)
    for p, _, _ in axes:
        while p > 1:
            result = (result + (result % 2) * modulus) // 2
            p //= 2
    if result > mass ** n:
        raise ArithmeticError("invalid lifted count")
    return Fraction(result, (denom or 1) ** n)


if __name__ == "__main__":
    for label, *inputs in FIXTURES:
        exact = interpolate(*inputs)
        lifted = ring(*inputs)
        if exact != lifted:
            raise ArithmeticError((label, exact, lifted))
        print(label, exact)
