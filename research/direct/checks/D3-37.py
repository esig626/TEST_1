"""Independent integer enclosures of the scalar comparisons audited in D3-33."""


def below(name, left, right):
    if not (0 <= left < right):
        raise ArithmeticError(name)
    print("PASS", name)


# m <= 1/R. Replace all three nonnegative corrections by 1/T.
R = 2**2044
T = 4096
below("broad tail", 9 * 2**256 * T, R * R)
below("narrow tail", 6 * 2**255 * T, R)
below("sixth tail", (144 + 10 * R) * T, R * R)
# Raw thresholds, with trial error 1601/2000 and a^2 = 20/21.
below("broad reverse", (1601 * 21)**255 * 2000 * (T + 1),
      ((2000 - 317) * 20)**255 * (2000 - 317) * T)
below("narrow forward", (197 * 2)**255 * 2000 * (T + 1),
      (2000 - 1601)**256 * T)
below("sixth forward", (132 * 2)**4 * 2000 * (1001**2 * T + 1000**2),
      (2000 - 1601)**5 * 1000**2 * T)
below("upper trial, reverse threshold", (13 * 5 * 20)**4 * 13,
      (15 * 4 * 21)**4 * 15)
numerator = 3 * 317 + 2 * 197 * 2 + 132 * 2
below("strict lower sum", 2000, numerator)
if numerator != 2003:
    raise ArithmeticError("sum")
# After multiplying by 2000 the separation condition is 399 delta < 1.
if (1601 * 5 - 4 * 2000) * 399 != (2000 - 1601) * 5:
    raise ArithmeticError("endpoint")
print("PASS sum 2003/2000 and threshold 1/399")
