"""D3-17, independent exact checks for the constants of D2-06.

No graph optimisation, numerical roots, logarithms or sampled observations.
All tests are over integers and Fractions. Run with Python 3.
"""
from fractions import Fraction as Q


def require(label, ok):
    if not ok:
        raise ArithmeticError(label)
    print("PASS", label)


L = 4096
beta = Q(15, 8)
r = 1 / beta
lower_x, upper_x = Q(1, 128), Q(1, 8)
min_d, max_d = Q(1, 4), Q(3, 2)
delta = Q(1, 10**6)
precision = 30
scale = 2**precision
tol = Q(1, scale)

# Exponents of N in the exceptional masses, including multiplicities.
narrow = max(-3, 2 - 2 * beta, 1 - Q(21, 8))
broad = max(-2, 1 - 3, 2 - 2 * beta, 2 - Q(25, 8))
require("row tails", narrow == -Q(13, 8) and broad == -Q(9, 8))
powers = [2, 3, beta, 2 * beta, Q(21, 8), Q(25, 8)]
require("eighth power denominator", all((8 * t).denominator == 1 and
        0 <= 8 * t <= 30 for t in map(Q, powers)))
require("vanishing uncovered and smoothing costs",
        1 - 2 * r < 0 and beta - 2 < 0 and 2 - 2 * beta < 0)
require("covered reward A exponent", Q(29, 8) - 2 * beta == -Q(1, 8))
narrow_A, broad_A, D = -Q(21, 8), -Q(25, 8), -Q(15, 4)
reward_weight = -2 * beta
require("double A and D scales", 2 * (narrow_A - broad_A) - 1 == 0 and
        -beta - broad_A <= -beta - D and
        reward_weight + 2 * (-beta - D) == 0)
require("single A path survives", narrow_A - 1 == -Q(29, 8))
require("double D logarithmic suppression", reward_weight - 2 * beta == 2 * D)

# Isolate the unique positive root c_n with integer power comparisons.
for n in (1, 2):
    value = r**8 * (1 - r)**7 / n**8
    a, b = 0, scale
    while b - a > 1:
        mid = (a + b) // 2
        if Q(mid, scale)**15 < value:
            a = mid
        else:
            b = mid
    lo, hi = Q(a, scale), Q(b, scale)
    require(f"c_{n} enclosure", Q(1, 4) <= lo and hi <= 1 and
            lo**15 <= value <= hi**15 and hi - lo == tol)
    print(f"c_{n} in [{a}/{scale}, {b}/{scale}]")
    require(f"cover penalty n={n}", L * lower_x * lo >= 8)
    require(f"root sandwich n={n}",
            8 * upper_x / 4 + L * min_d * lo * upper_x**2 > 1 and
            8 * lower_x + L * max_d * hi * lower_x**2 < 1)

# Bound rounding of the estimator g(z,c) = (1-L d c z^2)/(8z).
# Eventually z lies between 1/256 and 1/2. Each computed argument
# changes by at most 2^-30. Use the enlarged interval [1/512, 1].
require("rounding domain", Q(1, 256) - tol >= Q(1, 512) and
        Q(1, 2) + tol <= 1)
dg_dz = Q(512**2, 8) + L * max_d / 8
dg_dc = L * max_d / 8
require("rounding budget", (dg_dz + dg_dc) * tol < Q(1, 4000))

low = (139 + Q(1, 4)) / 284
high = (140 - Q(1, 4)) / 284
half_width = (high - low) / 2
require("promise midpoint", half_width == Q(1, 1136) and
        (high + low) / 2 == Q(279, 568))
require("one-sided success loss", (1 + delta)**2 - 1 <= 3 * delta)
slack = half_width - 32 * 3 * delta - Q(1, 4000)
require("strict asymptotic slack", slack > 0)
print("remaining absolute slack before o(1)", slack)
