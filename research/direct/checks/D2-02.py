"""Exact rational side conditions for J2–J4. Run with python3, no dependencies."""

from fractions import Fraction as Q


def check(name, left, right, strict=True):
    if (left >= right if strict else left != right):
        raise ArithmeticError(name)
    relation = '<' if strict else '='
    print(f'{name}  {left} {relation} {right}')


p = Q(9, 25)
e = 1 - p
L = Q(9, 8)
mass = Q(1, 3)
gap = Q(1, 1000)
relax = gap / 2
thin = Q(1, 100)
check('all A ratio', mass * L, Q(3, 8), False)
check('all A mass', p, mass * L)
nb = mass * (1 - 1 / L)
check('private event', p ** 4, nb / (1 + nb))
check('one draw private event', p ** 4, Q(1, 24))
check('slope', Q(2, 9), Q(1, 4))
check('endpoint sum', p * (3 - Q(2, 9)), 1, False)
check('normalised tail', (1 / L) ** 24, Q(1, 10))
exponent = (1 - Q(1, 10)) * (1 - mass)
check('exponent', Q(3, 5), exponent, False)
exp_upper = 1 / (1 + exponent + exponent ** 2 / 2)
check('Taylor denominator', exp_upper, Q(50, 89), False)
check('Bernoulli loss', 24 * (1 + 2 / L) * gap, Q(1, 15), False)
check('strict violation', exp_upper, e - Q(1, 15))
check('admissible error', e + gap, 1)
check('small orders', Q(3, 4) ** 4, e)
check('surviving margin', Q(1, 4), 3 * (p - relax) / 4)
check('near vertex slope', p * 2 * thin / 9, relax * (3 - Q(2, 9)))
check('accuracy separation', Q(1, 4000) + relax, gap)
