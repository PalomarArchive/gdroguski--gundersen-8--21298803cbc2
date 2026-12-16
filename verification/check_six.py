"""Finite character checks for SIX.md, using only Python's standard library.

Run with python3 -B check_six.py. No LP solver, input data, or floats.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product


def require(ok):
    if not ok:
        raise ArithmeticError("Character check failed")


def dot(a, u):
    return sum(x*y for x, y in zip(a, u)) % 8


def epsilon(a):
    return 1 if any((a[0]+x) % 8 == 0 for x in a[1:]) else -1


def average(a, label, perms):
    u = tuple(map(int, label))
    # Average over odd common multipliers of u and over the given permutations.
    # The odd-multiplier average is 1, -1, 0 at exponents 0, 4, other.
    values = (1, 0, 0, 0, -1, 0, 0, 0)
    return Fraction(sum(values[dot(a, tuple(u[j] for j in p))] for p in perms),
                    len(perms))


def main():
    chars = [a for a in product(range(1, 8), repeat=4)
             if all(sum((u*x) % 8 for x in a) == 16 for u in (1, 3, 5, 7))]
    require(len(chars) == 175)
    pair = [p for p in permutations(range(4)) if p[0]//2 == p[1]//2]
    single = [p for p in permutations(range(4)) if p[3] == 3]
    fixed = [p for p in single if p[2] == 2]
    require((len(pair), len(single), len(fixed)) == (8, 6, 2))

    def test(name, selected, group, coeffs, lower):
        hist = Counter()
        for a in chars:
            if not selected(a):
                continue
            value = sum(c * (epsilon(a) if k.startswith('s') else 1)
                        * average(a, k[-4:], group) for k, c in coeffs.items())
            require(value >= lower)
            hist[value] += 1
        require(hist)
        print(name, "characters", sum(hist.values()), "eigenvalue:count",
              ", ".join(f"{x}:{hist[x]}" for x in sorted(hist)))

    # s before an exponent vector means twist by the field automorphism.
    def double(a):
        return (a[2]+a[3]) % 2 == 0

    def single_sign(a):
        return a[3] % 2 == 0

    test("D1", lambda a: double(a) and epsilon(a) == 1, pair,
         {"0002": 4, "0011": 6, "0015": 2, "0022": 2,
          "0101": 8, "0215": 4, "0404": 3}, 5)
    test("D2", lambda a: double(a) and epsilon(a) == (-1)**((a[2]+a[3])//2),
         pair, {"0002": 4, "0011": 4, "0022": 3, "0237": 4, "0426": 4}, 3)
    test("S1", lambda a: single_sign(a) and epsilon(a) == 1,
         single, {"0011": 3}, 1)
    test("S2", lambda a: single_sign(a) and epsilon(a) == (-1)**a[2],
         fixed, {"0011": 2, "0242": 2, "0400": 1}, 1)
    test("S3", single_sign, single,
         {"s0000": 2, "s0040": 6, "s0022": 12}, 4)
    test("S4", single_sign, single,
         {"0001": 8, "0002": 5, "0011": 12, "0020": 3, "0021": 6,
          "s0022": 3, "s0002": -1}, 0)
    print("PASS")


if __name__ == "__main__":
    main()
