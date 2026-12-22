"""Independent integer checks for the scalar estimates in D2-06."""

from math import gcd


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def row_checks():
    # N = t^8. A mass proportional to t^(-e) has numerator degree 30-e
    # over t^30. Count multiplicities using degrees 8 for N, 16 for J.
    v = 8
    private, other, h = 2*v, 3*v, 15
    narrow_a, broad_a, d_atom = 21, 25, 2*h
    den = 30
    for e in private, other, h, narrow_a, broad_a, d_atom:
        check(0 <= den-e <= den, "integer numerator")
    narrow = (den-other, den-d_atom+2*v, den-narrow_a+v)
    broad = (den-private, den-other+v, den-d_atom+2*v, den-broad_a+2*v)
    check(den-max(narrow) == 13 and den-max(broad) == 9, "tail degrees")

    # 1-2r = (h-2v)/h and beta-2 = (h-2v)/v share a numerator.
    check(h-2*v == -1 and 2*v-2*h == -14, "uncovered, smoothing and weights")
    # A single incident witness weight t^(-8) covers both A occurrences.
    a_bound = v + narrow_a
    check(a_bound == 29 and 2*h-a_bound == 1, "single A")
    for k in (1, 2):
        check(v+k*narrow_a <= k*a_bound, "covered A denominator")
        check(k*(broad_a-narrow_a) <= v and 2 <= 2**k, "narrow A ratio")
    check(2*(broad_a-narrow_a) == v, "double A exponent")
    # For a reward component use h^2 as weight, ignoring its log factor.
    worst = max(broad_a-h, d_atom-h)
    check(worst == d_atom-h and 2*worst == 2*h, "worst repeated ratio")
    check(2*h + 2*h == 2*d_atom, "double D denominator before log")
    print("Row, weight and repeated-atom exponent checks passed")


def reward_interval(n, scale):
    # For r = 8/15, (r/n)^8 (1-r)^7 is the fifteenth power of c_n.
    target = 8**8 * 7**7 * scale**15
    divisor = n**8 * 15**15
    # The matching expression exp(y)/(1+n exp(beta y)) gives the same power.
    check(target * (7*n)**8 * 15**15 == divisor * 8**8 * 7**15 * scale**15,
          "matching expression")
    lo, hi = 0, scale
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if divisor * mid**15 < target:
            lo = mid
        else:
            hi = mid
    check(divisor * lo**15 < target < divisor * hi**15, "open bracket")
    check(scale <= 4*lo and hi <= scale, "1/4 <= c_n <= 1")
    return lo, hi


row_checks()
L = 4096
scale = 10**15
Q = 2**30
# Compare the finer brackets to the reported intervals from D3-17.md.
reported = ((538066172, 538066173), (371780286, 371780287))
for n, (a, b) in enumerate(reported, 1):
    lower, upper = reward_interval(n, scale)
    print(f"{lower}/{scale} < c_{n} < {upper}/{scale}")
    check(b-a == 1 and 4*a >= Q and b <= Q, "dyadic width and range")
    check(a*scale < Q*lower and Q*upper < b*scale, "strict nesting")
    print(f"Inside ({a}/{Q}, {b}/{Q})")

# f(x) = 8 a x + L d c_n x^2 for 1/4 <= a <= 1, 1/4 <= d <= 3/2.
left, right = 128, 8  # Denominators of the two endpoints.
check(L >= 8 * 4 * left, "L c_n x >= 8")
check(2*8*left + 3*L < 2*left**2, "f(1/128) < 1")
check(L > 4*4*right**2, "f(1/8) > 1")
check(8 >= 4*2, "f' >= 2")
print("Coverage factor, endpoints and derivative passed")

# With delta = 1/D, the larger success has factor at most 1+delta
# up to asymptotic errors. A quadratic grows by at most (1+delta)^2.
D = 10**6
check((D+1)**2 - D**2 < 3*D, "relative inflation")
check(256 > left and 2*(D+1) < right*D, "margin for 1/256 < z < 1/2")
check(256 == 8*32, "factor on the error in f(z)")

# Start from [1/256, 1/2], and allow an error of 1/Q in z.
check(2*Q - 512 >= Q and Q + 2 <= 2*Q, "enlarged [1/512, 1]")
# For z,u in [1/512, 1] and c,w in [0, 1],
# |1/z - 1/u| <= 512^2 |z-u| and |zc-uw| <= |z-u| + |c-w|.
twice_ld = 3*L
check(twice_ld == 16*768, "coefficient of product error")
error_num = 512**2 + twice_ld
check(error_num*4000 < 8*Q, "two rounding errors")
print(f"Estimator rounding at most {error_num}/{8*Q} < 1/4000")

# Put the two promised ratios and their midpoint over 4 * 284.
gap_den = 4*284
low, high = 4*139+1, 4*140-1
midpoint = 2*(139+140)
check(high - midpoint == midpoint - low == 1, "promise gap")
check(midpoint*568 == gap_den*279 and gap_den == 1136, "promise midpoint")
check(3*gap_den > 4*high, "sparse case")
residual = D*4000 - gap_den*(32*3*4000 + D)
denominator = gap_den*D*4000
factor = gcd(residual, denominator)
num, den = residual//factor, denominator//factor
check((num, den) == (18967, 35500000), "remaining gap")
print(f"Slack before asymptotic errors = {num}/{den}")
