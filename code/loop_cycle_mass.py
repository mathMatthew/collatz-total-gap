"""Certificate for disjoint extra cycles, assuming every positive start below 2^71 reaches 1.

This is a verification floor for the entire basin. An integer inverse branch
below the floor would reach both 1 and the extra cycle, even when it is off that cycle.
"""

from bisect import bisect_left
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, lcm

import numpy as np

from node_longlap import log_bounds

if not __debug__:
    raise RuntimeError('the certificate requires Python assertions; run without -O')

FLOOR = 2**71
LEADING = 27
HORIZON = 525
PRECISION = 128
LAYERS = 24
SCALE = 2**38
BAND = 28
RESIDUES = (1, 2, 4, 5, 7, 8)
ACTIVE = (2, 8)
HIGH = 12
LOW = Fraction(447, 64)
POTENTIAL = {r: HIGH if r in ACTIVE else LOW for r in RESIDUES}
MAX_CHARGE = Fraction(321, 64)
DEBIT = Fraction(1, 64)
SLACK = Fraction(HORIZON, 3 * FLOOR)


def ceiling(x):
    return -(-x.numerator // x.denominator)


def short_inverse_gains(depth):
    """Largest 3^j/2^a over inverse paths with j <= depth odd operations."""
    modulus = 3**depth
    gains = [Fraction(1)] * modulus

    def extend(level, spent, residue, power):
        if level:
            gain = Fraction(power, 2**spent)
            if gain > 1:
                for r in range(residue, modulus, power):
                    gains[r] = max(gains[r], gain)
        if level == depth:
            return
        # Even an extension to full depth cannot gain if 2^spent >= 3^depth.
        for exponent in range(1, modulus.bit_length() - spent):
            new_power = 3 * power
            target = (3 * residue + 1) * pow(2**exponent, -1, new_power) % new_power
            extend(level + 1, spent + exponent, target, new_power)

    extend(0, 0, 0, 1)
    return gains


class ShellWeights:
    """Bound the total 1/b for the allowed high digits of one fixed parity word."""

    def __init__(self, gains):
        self.gains = gains
        self.modulus = len(gains)
        self.max_gain = max(gains)
        self.end_gains = short_inverse_gains(2)
        self.start_free = 0
        while LEADING * 2**self.start_free < FLOOR * self.max_gain:
            self.start_free += 1
        # The common denominator makes the search over ternary residues integer-only.
        self.denominator = lcm(*range(LEADING, 2 * LEADING))

    @cache
    def weight(self, length, least_b):
        if least_b >= 2 * LEADING or 2 * LEADING * 2**length <= FLOOR * Fraction(3, 2):
            return Fraction(0)
        if length >= self.start_free:
            return max(sum(Fraction(1, b) for b in range(least_b, 2 * LEADING)
                           if (b * 2**length + r) % 9 in ACTIVE) for r in range(9))
        totals = [0] * self.modulus
        power = 2**length
        for b in range(least_b, 2 * LEADING):
            upper = (b + 1) * power
            for r in range(2, self.modulus, 3):
                if r % 9 in ACTIVE and upper > FLOOR * self.gains[r]:
                    totals[(r - b * power) % self.modulus] += self.denominator // b
        return Fraction(max(totals), self.denominator)

    def phase(self, length):
        if length < self.start_free:
            return length
        return self.start_free + (length - self.start_free) % 6

    def at(self, length, odds, end_residue):
        # An even target can also be preceded by these inverse shortcut paths.
        end_floor = FLOOR * self.end_gains[end_residue]
        least_b = max(LEADING, end_floor // 3**odds)
        return self.weight(self.phase(length), least_b)


def next_residue(r, bit):
    return ((3 * r + 1 if bit else r) * 5) % 9


class ChargeGrid:
    """Upward rounding. Index zero is dead, and overflow always survives."""

    def __init__(self, precision):
        self.unit = 2 * precision
        self.grid = list(range(2 * precision))
        for exponent in range(1, 18):
            self.grid.extend(n << exponent for n in range(precision, 2 * precision))
        self.overflow = len(self.grid)
        self.edges = {}
        for r in RESIDUES:
            for bit in (0, 1):
                target = next_residue(r, bit)
                lower = POTENTIAL[target] * (1 - SLACK)
                indices = [0]
                for v in self.grid[1:]:
                    after = Fraction(3 * (v + self.unit) if bit else v, 2 * self.unit)
                    indices.append(self.index(after, lower))
                indices.append(self.overflow)
                self.edges[r, bit] = np.array(indices, dtype=np.intp)

    def index(self, value, lower):
        if value < lower:
            return 0
        return bisect_left(self.grid, ceiling(value * self.unit))


def reference_counts(max_length):
    """floor(log_3(2^m)), determined without logs."""
    counts = [0]
    power, odds = 1, 0
    for m in range(1, max_length + 1):
        if 3 * power <= 2**m:
            power *= 3
            odds += 1
        counts.append(odds)
    return counts


def shell_rewards(weights, refs, band, horizon):
    """Table of available leading coefficients and lower bounds on x/y."""
    data = []
    for m in range(horizon + 1):
        row = []
        for offset in range(-band, band + 2):
            odds = max(0, refs[m] + offset)
            # The last column is the absorbing high-count state. It must receive
            # the largest available reward, even if its represented count falls later.
            if offset == band + 1:
                factors = [weights.weight(weights.phase(m), LEADING)] * len(RESIDUES)
                ratio = Fraction(0)
            else:
                factors = [weights.at(m, odds, r) for r in RESIDUES]
                ratio = (1 - SLACK) * Fraction(2**m, 3**odds)
            row.append((factors, ratio))
        data.append(row)
    return data


def level_bound(grid, refs, data, low, high, horizon, band, debit):
    """Upper expectation over fair parity suffixes after a forced first odd step."""
    columns = np.arange(2 * band + 2, dtype=np.intp)
    children = {}
    for shift in (0, 1):
        for bit in (0, 1):
            idx = np.clip(columns + bit - shift, 0, columns[-1])
            idx[-1] = columns[-1]
            children[shift, bit] = idx[:, None]
    values = np.zeros((len(RESIDUES), len(columns), grid.overflow + 1), dtype=np.uint64)
    # A single added reward is at most MAX_CHARGE (sum_{B<=b<2B} 1/b <= 1).
    assert 2 * (horizon + 1) * (ceiling(MAX_CHARGE * SCALE) + 2) < 2**64
    for m in range(horizon, 0, -1):
        following = np.empty_like(values)
        shift = refs[m + 1] - refs[m]
        for i, r in enumerate(RESIDUES):
            even_row = values[RESIDUES.index(next_residue(r, 0))]
            odd_row = values[RESIDUES.index(next_residue(r, 1))]
            even = even_row[children[shift, 0], grid.edges[r, 0][None, :]]
            odd = odd_row[children[shift, 1], grid.edges[r, 1][None, :]]
            following[i] = (even + odd + 1) // 2
        payments = [[] for _ in RESIDUES]
        for factors, ratio in data[m]:
            thickness = max(0, high - max(low, debit * ratio))
            for i, factor in enumerate(factors):
                payments[i].append(ceiling(thickness * factor * SCALE))
        following[:, :, 1:] += np.array(payments, dtype=np.uint64)[:, :, None]
        values = following
    first = grid.index(3 * (HIGH + 1 - low) / 2, HIGH * (1 - SLACK))
    return Fraction(int(values[RESIDUES.index(8), 1 - refs[1] + band, first]), 2 * SCALE)


def certificate():
    weights = ShellWeights(short_inverse_gains(6))
    grid = ChargeGrid(PRECISION)
    refs = reference_counts(HORIZON + 1)
    data = shell_rewards(weights, refs, BAND, HORIZON)
    finite = Fraction(0)
    for j in range(LAYERS):
        low, high = MAX_CHARGE * j / LAYERS, MAX_CHARGE * (j + 1) / LAYERS
        finite += level_bound(grid, refs, data, low, high, HORIZON, BAND, DEBIT)
    # Above 2^525, the distinct-state occupation bound gives 1024 * 2^(-525/21).
    # The prose proof extends the bound to a finite disjoint union of cycles.
    assert HORIZON == 21 * 25
    tail = MAX_CHARGE * Fraction(1024, 2**25)
    total_to_odd = Fraction(4, 3) + Fraction(1, 3 * FLOOR)
    gap = (finite + tail) / (3 * (1 - DEBIT * total_to_odd))
    assert gap < Fraction(3, 125)
    print('finite positive charge after endpoint deductions:', finite)
    print('tail allowance:', tail)
    print('upper bound for the combined logarithmic gap:', gap, float(gap))
    return gap


def inverse_checks():
    depth = 6
    modulus = 3**depth
    gains = short_inverse_gains(depth)

    def visit(y, odds, steps):
        best = Fraction(3**odds, 2**steps)
        if odds == depth or steps + 1 >= modulus.bit_length():
            return best
        best = max(best, visit(2 * y, odds, steps + 1))
        if y % 3 == 2:
            best = max(best, visit((2 * y - 1) // 3, odds + 1, steps + 1))
        return best

    # An optimal path ends immediately after an odd inverse. Each run of
    # inverse doublings followed by an odd inverse gives one exponent a >= 1.
    for r, expected in enumerate(gains):
        assert visit(1000 * modulus + r, 0, 0) == expected


def grid_check():
    """Compare the rounded backward recurrence with explicit sums over short words."""
    horizon, band = 10, 2
    refs = reference_counts(horizon + 1)
    assert all(3**s <= 2**m < 3**(s + 1) for m, s in enumerate(refs))
    grid = ChargeGrid(16)
    weights = [Fraction(1, r + 1) for r in RESIDUES]

    def cell(m, s, overflow=False):
        if overflow:
            return weights, Fraction(0)
        return weights, Fraction(2**m, 3**s)

    data = [[cell(m, max(0, refs[m] + e), e == band + 1)
             for e in range(-band, band + 2)] for m in range(horizon + 1)]
    for low, high in ((Fraction(0), Fraction(1)), (Fraction(4), MAX_CHARGE)):
        exact = Fraction(0)
        rounded_paths = Fraction(0)
        for length in range(1, horizon + 1):
            for suffix in product((0, 1), repeat=length - 1):
                r, odds, count_offset = 2, 0, 0
                v = HIGH - low
                index = grid.index(v, 0)
                viable = True
                for t, bit in enumerate((1,) + suffix, 1):
                    v = (v + bit) * Fraction(3**bit, 2)
                    after = next_residue(r, bit)
                    viable &= v >= POTENTIAL[after] * (1 - SLACK)
                    if t == 1:
                        index = grid.index(v, HIGH * (1 - SLACK))
                    else:
                        index = grid.edges[r, bit][index]
                    if count_offset <= band:
                        count_offset = max(-band, min(band + 1, count_offset + bit
                                                     - (refs[t] - refs[t - 1])))
                    r, odds = after, odds + bit
                for raw in (True, False):
                    factors, ratio = cell(length, odds) if raw else data[length][count_offset + band]
                    pay = max(0, high - max(low, DEBIT * ratio)) * factors[RESIDUES.index(r)]
                    if raw and viable:
                        exact += pay / 2**length
                    if not raw and index:
                        rounded_paths += pay / 2**length
        bound = level_bound(grid, refs, data, low, high, horizon, band, DEBIT)
        assert exact <= rounded_paths <= bound <= rounded_paths + Fraction(2 * horizon, SCALE)


def horizon_obstruction():
    """Count actual starts whose whole canonical prefix stays above its start."""
    length, odds = 70, 45
    counts = [1]
    for t in range(1, length + 1):
        extended = [0] * (t + 1)
        for s, count in enumerate(counts):
            for bit in (0, 1):
                if 3**(s + bit) >= 2**t:
                    extended[s + bit] += count
        counts = extended
    assert counts[odds] == 315_356_241_137_505_268
    leading_digits = range(LEADING, 2 * LEADING)
    for residue in range(9):
        assert sum((b * 2**length + residue) % 9 == 8 for b in leading_digits) == 3
    starts = 3 * counts[odds]
    lower = starts * (1 - DEBIT) / (2 * LEADING * 2**length)
    assert lower > Fraction(14607967, 10**12)
    assert (LEADING * 2**length + 1) * Fraction(2, 3)**6 - 1 > FLOOR

    start = 37_652_606_054_496_038_281_211
    n, s = start, 0
    assert start % 9 == 8 and start // 2**length in leading_digits
    for t in range(1, 78):
        bit = n % 2
        s += bit
        n = (3 * n + 1) // 2 if bit else n // 2
        if t <= length:
            assert 3**s >= 2**t and n >= start
        if t == length:
            assert s == odds
        if t < 77:
            assert n >= FLOOR
    assert n == 2_208_325_520_657_864_842_585 < FLOOR
    print(f'Finite-horizon obstruction: {starts:,} distinct integer starts; example crosses floor at step 77.')


def first_period_windows(cap):
    """Bound the fraction of fixed-odd-count words passing the local necessary test."""
    p, k = 217_976_794_617, 137_528_045_312
    log2_lo, log2_hi = log_bounds(Fraction(1, 3), 64)
    log3_lo, log3_hi = log_bounds(Fraction(1, 2), 64)
    assert Fraction(6309, 10000) < log2_lo / log3_hi < log2_hi / log3_lo < Fraction(631, 1000)
    gap_lo, gap_hi = p * log2_lo - k * log3_hi, p * log2_hi - k * log3_lo
    assert 0 < gap_lo < gap_hi < Fraction(1, 10**12)
    assert k < (p + 1) * log2_lo / log3_hi < (p + 1) * log2_hi / log3_lo < k + 1
    rate = Fraction(39, 6250)
    assert Fraction(9, 2) * FLOOR * gap_lo / (p * Fraction(701, 100)) > rate
    assert gcd(p, k) == 1 and rate * p > 1_360_000_000
    # A centered binary word under independent bits of mean log_3(2).
    probabilities = (Fraction(3691, 10000), Fraction(631, 1000))
    past = future = 0
    depth = 12
    for word in product((0, 1), repeat=depth):
        weight = probabilities[1]**sum(word) * probabilities[0]**(depth - sum(word))
        residues = set(RESIDUES)
        for bit in word:
            residues = {next_residue(r, bit) for r in residues}
        past += weight * (1 if 2 in residues else Fraction(2, 3) if 8 in residues else 0)
        value, residue = Fraction(18), 2
        for bit in word:
            residue = next_residue(residue, bit)
            value = (value + bit) * Fraction(3**bit, 2)
            threshold = 18 if residue in ACTIVE else Fraction(175, 16)
            if value < Fraction(122, 125) * threshold:
                break
        else:
            normalized = (value - 4) / Fraction(13, 10)
            exponent = normalized.numerator.bit_length() - normalized.denominator.bit_length()
            if normalized < 2**exponent:
                exponent -= 1
            assert 0 <= exponent and 2**exponent <= normalized < 2**(exponent + 1)
            # log(2) < .694 and log(z) <= z - 1 for the remaining mantissa.
            future += weight * (exponent * Fraction(694, 1000) + normalized / 2**exponent - 1)
    assert past * future < Fraction(77, 100)
    assert 2**19 < 3**12
    assert (1 - probabilities[1]) * log2_lo**2 + (1 - probabilities[0]) * (log3_lo - log2_hi)**2 > Fraction(1, 4)
    steps, height = 3_000_000, 600
    mean = Fraction(77, 100) * (Fraction(1, height) + Fraction(8 * (height + 1), steps))
    blocks = p // (steps + 2 * depth)
    log_z_lo, _ = log_bounds(Fraction(3, 7), 64)  # log(5/2)
    assert p + 1 < 2**38
    assert blocks * (rate * log_z_lo - Fraction(3, 2) * mean) > (160 + 38) * log2_hi
    assert cap // gap_lo == cap // gap_hi == 26_522_530_002
    assert (12 * 10**9) * p > FLOOR and (12 * 10**9) * gap_hi < cap
    # A balanced rational word has all members above 9F/4 (section 6).
    assert gap_hi < Fraction(1, 1000)
    assert k / (9 * gap_hi * (1 + 2 * gap_hi)**2) > Fraction(9, 4) * FLOOR + 1
    assert 4 * k / (3 * gap_lo) < 2**80 and p > 81
    # A strip of width 3.49 and its reversal share all substring inequalities.
    # Their larger minimum exceeds the floor for every inverse path of depth three.
    assert 3**7 < 7**4 and 3**349 * (1 + 2 * gap_hi)**100 < 47**100
    assert p / (28 * (1 + 2 * gap_hi) * gap_hi) - Fraction(1, 4) > Fraction(7, 2) * FLOOR
    assert 47 * k / (3 * gap_lo) < 2**83
    assert 65 * k - 41 * p - 40 == 2_274_365_943
    print('First candidate period: over 1,360,000,000 cuts required; fraction < 2^(-160).')
    print('At t times its counts: fraction < 2^(-160t); all t >= 26,522,530,003 excluded.')


def rational_control():
    word = '11011011110011101010111111100111000111111101110100101010011001100'
    numerator = 149_779_452_904_706_329_327
    denominator = 420_491_770_248_316_829
    assert gcd(numerator, denominator) == 1
    assert numerator * pow(denominator, -1, 9) % 9 == 2
    inverse = Fraction(2 * numerator - denominator, 3 * denominator)
    assert inverse == Fraction(99_712_804_679_721_447_275, denominator)
    assert inverse < 256 < Fraction(numerator, denominator)
    values = []
    n = numerator
    for digit in word:
        assert n % 2 == int(digit)
        values.append(n)
        following = (3 * n + denominator) // 2 if n % 2 else n // 2
        # Equality of the integer quotients at one step implies it at every horizon.
        assert n // (2 * denominator) == following // (denominator * 3**int(digit))
        n = following
    p, k = len(values), word.count('1')
    assert (p, k) == (65, 41) and n == min(values) == numerator and len(set(values)) == p
    for i in range(p):
        for j in range(i):
            h = next(t for t in range(p) if word[(i + t) % p] != word[(j + t) % p])
            assert abs(values[i] - values[j]) >= denominator * 2**h
    print('Rational control: period 65, 41 odd, all 2080 pair spacings and all one-step quotients pass.')


def period_checks(cap):
    log2_lo, log2_hi = log_bounds(Fraction(1, 3), 140)
    log3_lo, log3_hi = log_bounds(Fraction(1, 2), 140)
    p = 10**30 + 216
    k = 630_929_753_571_457_437_099_527_114_479
    assert gcd(p, k) == 1
    assert cap < Fraction(457, 10000) < p * log2_lo - k * log3_hi
    assert p * log2_hi - k * log3_lo < Fraction(1, 20) < log3_lo
    assert 0 < 65 * log2_lo - 41 * log3_hi < 65 * log2_hi - 41 * log3_lo < cap
    for q, a in ((217_976_794_617, 137_528_045_312),
                 (49_373_105_075_258_054_570_781, 31_150_961_018_190_238_869_556)):
        assert gcd(q, a) == 1 and q * log2_lo > a * log3_hi
        error = q * log2_hi - a * log3_lo
        assert 0 < error < log3_lo / q

        def least_sum(count):
            return (count - 1) * (count * log3_lo / (2 * q) - error)

        limit, upper = 1, q + 1
        while upper - limit > 1:
            middle = (limit + upper) // 2
            if least_sum(middle) <= cap:
                limit = middle
            else:
                upper = middle
        assert least_sum(limit) <= cap < least_sum(limit + 1)
        print(f'Any {q:,} consecutive periods contain at most {limit:,} distinct cycle periods.')


if __name__ == '__main__':
    inverse_checks()
    grid_check()
    horizon_obstruction()
    rational_control()
    first_period_windows(certificate())
    period_checks(Fraction(3, 125))
