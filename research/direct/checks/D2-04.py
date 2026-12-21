"""Exact rational coefficient checks for L1–L3. All constants are integers or ratios."""
from fractions import Fraction as Q


def less(name, left, right):
    if not left < right:
        raise ArithmeticError(name)
    print(f'PASS {name}')


z = Q(1, 1000)
mu = Q(1, 2**1023)
a2 = Q(20, 21)
e0 = Q(1601, 2000)
p0 = 1 - e0
e = Q(4, 5)
p = 1 - e
order = 256
tiny = Q(1, 10**6)
less('positive remainder', 3 * mu + z, 1)
less('private mass', p**2, 1 - a2)
less('rare moment surplus', 2**order * (3 * mu)**2, tiny)
less('narrow rare moment surplus', 2**(order - 1) * 6 * mu, tiny)
less('reverse lower', (e0 / a2)**(order - 1) * (1 + tiny),
     (1 - Q(317, 2000))**order)
less('narrow lower', Q(197, 1000)**(order - 1) * (1 + tiny), p0**order)
less('combined tail', (1 + z)**2 + 16 * (3 * mu)**2 + 4 * mu, 1 + 3 * z)
less('sixth lower', Q(132, 1000)**4 * (1 + 3 * z), p0**5)
less('strict violation', 1, 3 * Q(317, 2000) + 2 * Q(197, 1000) + Q(132, 1000))
less('power ratio', e, a2)
less('limited reverse', Q(13, 15)**5, (e / a2)**4)
less('multiple broad weights', 3, (1 / p - 3)**2)
less('single broad weight', 4 * p, 1)
less('accuracy separation', e + Q(1, 4000), e0)
