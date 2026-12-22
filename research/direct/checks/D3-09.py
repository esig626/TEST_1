"""Independent integer enclosures of the D2-04 side conditions.

All root bounds use integer bisection at resolution 1/10**6. No floating
point, numerical summation of tails, or external dependencies are used.
"""

SCALE = 10**6


def certify(name, condition):
    if not condition:
        raise ValueError(name)
    print("PASS", name)


def lower_unit_root(name, num, den, order):
    """Return m with m/SCALE <= (num/den)**(1/order) < (m+1)/SCALE."""
    if not (0 <= num < den and order > 0):
        raise ValueError(name)
    lo, hi = 0, SCALE
    value = num * SCALE**order
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if mid**order * den <= value:
            lo = mid
        else:
            hi = mid
    certify(name, lo**order * den <= value < hi**order * den)
    print("  floor in millionths", lo)
    return lo


# H(G) <= 3/D by the escape of scales. Verify moments by integer bounds.
D = 2**1023
certify("remaining H mass", 3 * 1000 + D < 1000 * D)
certify("broad reverse moment", 9 * 2**256 * SCALE < D**2)
certify("narrow forward moment", 6 * 2**255 * SCALE < D)
certify("private event", 21 < 25)
# Bound (1+z)^2 + 16*(3/D)^2 + 4/D < 1+3z.
certify("order five tail", 144 * SCALE + 4 * D * SCALE < 999 * D**2)
# e0=1601/2000, a^2=20/21. Use upper enclosures for the reverse cost.
broad_cost = lower_unit_root(
    "reverse cost", (1601 * 21)**255 * (SCALE + 1), (2000 * 20)**255 * SCALE, 256
)
broad = SCALE - broad_cost - 1
narrow = lower_unit_root(
    "narrow forward", 399**256 * SCALE, 2000**256 * (SCALE + 1), 255
)
last = lower_unit_root("sixth forward", 399**5 * 1000, 2000**5 * 1003, 4)
certify("three strict lower bounds", broad > 158500 and narrow > 197000 and last > 132000)
certify("quoted sum", 3 * 158500 + 2 * 197000 + 132000 > SCALE)
print("  lower sum in millionths", 3 * broad + 2 * narrow + last)
# For the perturbed upper test use a strict rational bound sqrt(3) < 7/4.
certify("multiple broad", 3 * 4**2 < 7**2 and 3 * 4 + 7 < 5 * 4)
certify("single broad", (6 - 2) * (SCALE // 5) < SCALE)
certify("narrow only", (6 - 1) * (SCALE // 5) == SCALE)
ratio_num, ratio_den = 4 * 21, 5 * 20
certify("ratio in (0,1)", 0 < ratio_num < ratio_den)
factor = lower_unit_root("limited reverse", ratio_num**4, ratio_den**4, 5)
certify("each clipped term", 15 * (SCALE - factor) < 2 * SCALE)
certify("total with C", 3 * SCALE + 15 * (SCALE - factor) < 5 * SCALE)
certify("L3 disjoint intervals", 3999 * 1601 * 5 > 4000 * 2000 * 4)
