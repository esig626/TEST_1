"""Finite rectangle test on nonnegative dyadic one-letter entries.

Only the dual frequencies are traversed. There is no table of sums or words.
The caller supplies one common fixed-point denominator 2**bits per entry.
"""
from fractions import Fraction
from math import prod


def rectangle_count(n, cells, box, bits=0):
    """Return the exact weighted count for inclusive integer coordinate ranges."""
    if type(n) is not int or type(bits) is not int or min(n, bits) < 0:
        raise ValueError("expected nonnegative integer count and fractional bits")
    limits = tuple((lo, hi) for lo, hi in box)
    if any(type(x) is not int for pair in limits for x in pair):
        raise ValueError("integer bounds required")
    dim = len(limits)
    entries = []
    top = [0] * dim
    mass = 0
    for offset, weight in cells:
        point = tuple(offset)
        if len(point) != dim or any(type(x) is not int or x < 0 for x in point):
            raise ValueError("incompatible or negative offset")
        if type(weight) is not int or weight < 0:
            raise ValueError("nonnegative integer numerator required")
        if weight:
            mass += weight
            entries.append((point, weight))
            for i, x in enumerate(point):
                top[i] = max(top[i], x)
    if n == 0:
        return Fraction(int(all(lo <= 0 <= hi for lo, hi in limits)))
    if not mass:
        return Fraction(0)

    clipped = [(max(0, lo), min(hi, n * x))
               for (lo, hi), x in zip(limits, top)]
    if any(lo > hi for lo, hi in clipped):
        return Fraction(0)
    periods = [1 << (n * x).bit_length() for x in top]
    size = prod(periods)
    common = max([2, *periods])
    # The absolute bound mass**n is strictly smaller than 2**half_bits.
    half_order = common // 2
    stride = (n * mass.bit_length() + half_order - 1) // half_order
    half_bits = stride * half_order
    modulus = (1 << half_bits) + 1

    def phase(index):
        power = index % common
        if power < half_order:
            return 1 << (stride * power)
        return -(1 << (stride * (power - half_order)))

    total = 0
    for index in range(size):
        # Mixed radix enumeration of frequencies, using only one at a time.
        quotient = index
        steps = []
        coefficient = 1
        for period, (lo, hi) in zip(periods, clipped):
            quotient, digit = divmod(quotient, period)
            step = digit * (common // period)
            steps.append(step)
            axis = 0
            for x in range(lo, hi + 1):
                axis = (axis + phase(-step * x)) % modulus
            coefficient = (coefficient * axis) % modulus
        if coefficient == 0:
            continue
        signal = 0
        for point, weight in entries:
            exponent = sum(x * step for x, step in zip(point, steps))
            signal = (signal + weight * phase(exponent)) % modulus
        total = (total + coefficient * pow(signal, n, modulus)) % modulus
    numerator = (total * pow(size, -1, modulus)) % modulus
    return Fraction(numerator, 1 << (bits * n))


def threshold_count(n, cells, box):
    """The caller certifies each exact rational report within 1/8 of [0,1] data."""
    def flags():
        for offset, estimate in cells:
            if type(estimate) not in (int, Fraction):
                raise ValueError("use exact rational activation reports")
            yield offset, int(estimate >= Fraction(1, 2))
    return rectangle_count(n, flags(), box)


if __name__ == "__main__":
    cases = [
        ("two axes", rectangle_count(3, [((0, 0), 1), ((1, 0), 2), ((0, 1), 1),
                                          ((1, 1), 3)], [(1, 2), (1, 2)], 2), Fraction(39, 16)),
        ("duplicates", rectangle_count(5, [((0,), 0), ((0,), 1), ((2,), 2),
                                            ((2,), 1), ((4,), 0)], [(3, 6)], 1), Fraction(45, 4)),
        ("unit", threshold_count(3, [((1, 1), Fraction(7, 8)), ((0, 1), Fraction(1, 8))],
                                 [(3, 4), (3, 4)]), 1),
        ("hole", rectangle_count(3, [((0,), 1), ((2,), 1)], [(1, 1)]), 0),
        ("large", rectangle_count(65, [((0,), 1), ((1,), 1)], [(0, 65)]), 2**65),
        ("empty product", rectangle_count(0, [], [(-1, 0)]), 1),
        ("no entries", rectangle_count(1, [], []), 0),
        ("no axes", rectangle_count(2, [((), 2), ((), 1)], [], 2), Fraction(9, 16)),
        ("empty range", rectangle_count(1, [((1,), 1)], [(1, 0)]), 0),
        ("threshold tie", threshold_count(2, [((1,), Fraction(1, 2)),
                                              ((2,), Fraction(3, 8))], [(2, 2)]), 1),
    ]
    for name, report, reference in cases:
        if report != reference:
            raise ArithmeticError((name, report, reference))
        print(name, report)
