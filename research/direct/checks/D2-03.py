"""Integer and rational side conditions for K1–K3. No floating point inputs."""
from fractions import Fraction as Q


def less(name, low, high):
    if not low < high:
        raise ArithmeticError(name)
    print(f'PASS {name}')


a = Q(20, 21)
z = Q(1, 1000)
b = Q(1, 2**512)
e0 = Q(801, 1000)
p0 = 1 - e0
e = Q(4, 5)
p = 1 - e
less('positive H remainder', 2 * b + 2 * z, 1)
less('private mass', p**2, 1 - a - z)
less('narrow lower', Q(197, 1000)**255 * (1 + 2**256 * b), p0**256)
less('sixth lower', Q(132, 1000)**4 * (1 + z), p0**5)
less('strict violation', 1, 3 * (1 - e0 / a) + 2 * Q(197, 1000) + Q(132, 1000))
less('power ratio', e, a + z)
less('limited reverse', Q(13, 15)**5, (e / (a + z))**4)
less('multiple broad weights', 3, (1 / p - 3)**2)
less('single broad weight', 4 * p, 1)
less('accuracy separation', e + Q(1, 2000), e0)
