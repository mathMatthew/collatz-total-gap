"""Exact controls for the long-lap bounds and the eighth-multiple rational lap."""

from fractions import Fraction
from math import gcd

P = 49_373_105_075_258_054_570_781
J = 31_150_961_018_190_238_869_556


def log_bounds(z, terms=96):
    """Bound log((1+z)/(1-z)) for rational 0 < z < 1."""
    assert 0 < z < 1
    power = z
    result = Fraction(0)
    for i in range(terms):
        result += 2 * power / (2 * i + 1)
        power *= z * z
    return result, result + 2 * power / (1 - z * z)


def control(min_numerator, denominator, period):
    """Follow the integer map, then test the inequalities at scale 1/denominator."""
    assert denominator % 2 == 1 and gcd(min_numerator, denominator) == 1
    c = min_numerator
    values = []
    for _ in range(period):
        assert c not in values
        values.append(c)
        c = (3 * c + denominator) // 2 if c % 2 else c // 2
    assert c == min_numerator == min(values)
    assert denominator < c < period * denominator and max(values) >= 2 * c
    k = sum(v % 2 for v in values)
    assert 2**period * c**k <= (3 * c + denominator) ** k
    bits = tuple(v % 2 for v in values)
    spacing = True
    for i in range(1, period):
        h = next(h for h in range(period) if bits[h] != bits[(i + h) % period])
        spacing &= values[i] - c >= denominator * 2**h
    # Clear denominators in exp(6g) <= 1 + 2k/(x-1).
    packing = (c - denominator) * 2 ** (6 * period) <= (
        c - denominator + 2 * k * denominator
    ) * 3 ** (6 * k)
    print(f'p={period}, k={k}, x={c}/{denominator}, spacing={spacing}, packing={packing}')
    return spacing, packing


def check_two_runs(p, k):
    """Check the symbolic eighth-multiple construction on a materialized word."""
    assert k >= 9 and p - k >= 3
    word = (1,) * 4 + (0,) + (1,) * (k - 4) + (0,) * (p - k - 1)
    d = 2**p - 3**k
    if d <= 0:
        return
    x = Fraction(97 * 3 ** (k - 4) - 2 ** (k + 1), d)
    c = x
    for i, b in enumerate(word):
        assert c.denominator % 2 == 1 and c.numerator % 2 == b
        if i:
            assert c >= min((3 * x + 1) / 2, 2 * x)
            assert tuple(word[(i + h) % p] for h in range(6)) != word[:6]
        c = (3 * c + 1) / 2 if b else c / 2
    assert c == x


def check_large_counts():
    l2, u2 = log_bounds(Fraction(1, 3))
    l3, u3 = log_bounds(Fraction(1, 2))
    lo, hi = P * l2 - J * u3, P * u2 - J * l3
    assert 0 < lo and 50 * P * hi < 1
    for t in range(1, 8):
        assert t * J <= 364 * (2**71 - 1)
        assert t**2 * P * hi < 1 - Fraction(2, 3) ** 10
    p, k = 8 * P, 8 * J
    g_lo, g_hi = 8 * lo, 8 * hi
    assert 0 < g_lo < g_hi < Fraction(1, 1000)
    # x = (97/81 - 2(2/3)^k)/(exp(g)-1), with g <= exp(g)-1 <= g/(1-g).
    a = Fraction(97, 81)
    assert k >= 50
    ratio_lo = (a - 2 * Fraction(2, 3) ** 50) * (1 - g_hi) / (p * g_hi)
    ratio_hi = a / (p * g_lo)
    assert Fraction(949, 1000) < ratio_lo < ratio_hi < Fraction(951, 1000)
    assert ratio_lo * p > 2**71 and p * ratio_lo * g_lo > 1
    assert 2 * k >= p and 6 * g_hi < l2
    assert p > 97 and k - 4 >= (4 * p).bit_length()
    print('At the eighth multiple, 0.949 < x/p < 0.951. Both gap bounds hold.')


if __name__ == '__main__':
    assert control(11_513, 1631, 13) == (True, False)
    assert control(74_497, 6487, 16) == (True, True)
    assert control(13, 11, 14)[1] is False
    for p in range(15, 46):
        for k in range(9, p - 2):
            check_two_runs(p, k)
    check_large_counts()
