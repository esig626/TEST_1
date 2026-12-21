"""Independent integer enclosures of the D2-03 side conditions.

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


# Express a, z and 1-a-z in units of 1/21000.
total, a, z = 21000, 20000, 21
certify("remaining mass at A", (total - 2 * z) * 2**512 > 2 * total)
certify("private atom above 1/25", 25 * (total - a - z) > total)
# At baseline error 801/1000 use a downward rounded reverse contribution.
reverse = SCALE - 801 * total * SCALE // (1000 * a)
certify("reverse exact", (SCALE - reverse) * 1000 * a == 801 * total * SCALE)
# R has moment at most 1+2**(-256), C has moment at most 1001/1000.
narrow = lower_unit_root(
    "order 256", 199**256 * 2**256, 1000**256 * (2**256 + 1), 255
)
last = lower_unit_root("order 5", 199**5, 1000**4 * 1001, 4)
certify("two strict baselines", narrow > 197000 and last > 132000)
certify("quoted strict sum", 3 * reverse + 2 * 197000 + 132000 > SCALE)
print("  lower sum in millionths", 3 * reverse + 2 * narrow + last)
# At perturbed error 4/5, use sqrt(3)/5 as the bound on active private labels.
group = lower_unit_root("Cauchy bound", 3, 25, 2)
certify("two or more active", 3 * SCALE + 5 * (group + 1) < 5 * SCALE)
per_label = SCALE // 5
certify("one active", (6 - 2) * per_label < SCALE)
certify("no active without C", (6 - 1) * per_label == SCALE)
certify("ratio in (0,1)", 0 < 4 * total < 5 * (a + z))
factor = lower_unit_root("reverse fifth root", (4 * total)**4, (5 * (a + z))**4, 5)
certify("reverse contribution below 2/15", 15 * (SCALE - factor) < 2 * SCALE)
certify("total with C", 3 * SCALE + 15 * (SCALE - factor) < 5 * SCALE)
# Even the weaker error allowance delta*B separates at delta=1/2000.
certify("K3 disjoint intervals", 1999 * 801 * 5 > 4 * 2000 * 1000)
