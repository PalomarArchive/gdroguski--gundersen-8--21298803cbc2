"""Exhaust the small finite calculations in the elliptic quartic argument.

Python 3 standard library only. Does not verify the geometric inputs.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def algebraic(a):
    return all(sum((u*x) % 8 for x in a) == 16 for u in (1, 3, 5, 7))


def line(a):
    return any((a[0]+x) % 8 == 0 for x in a[1:])


def orbit(a):
    return {tuple(u*x % 8 for x in b)
            for b in permutations(a) for u in (1, 3, 5, 7)}


def phase_average(a, step, size):
    # All exponents here are even. Use the exact real part of an eighth root.
    real = {0: 1, 2: 0, 4: -1, 6: 0}
    values = [real[(step*sum(c)) % 8] for c in combinations(a, size)]
    return Fraction(sum(values), len(values))


def check_characters():
    chars = {a for a in product(range(1, 8), repeat=4) if algebraic(a)}
    exc = {a for a in chars if not line(a)}
    assert (len(chars), len(exc)) == (175, 48)
    assert exc == orbit((1, 4, 5, 6))
    possible_M = {a for a in chars if a[1] == 4 and a[0] % 2 == 1
                  and (a[0]-a[3]) % 8 == 4}
    assert possible_M and possible_M <= exc
    print("Primitive characters:", len(chars), "line:", len(chars-exc),
          "exceptional:", len(exc), "possible M-difference support:", len(possible_M))
    histogram = Counter()
    for a in chars:
        signs = phase_average(a, 4, 1)
        pairs = phase_average(a, 4, 2)
        twisted = (-1 if a in exc else 1)*phase_average(a, 2, 2)
        odd = sum(x % 2 for x in a)
        assert signs == {4: -1, 0: 1, 2: 0}[odd]
        assert pairs == (Fraction(-1, 3) if odd == 2 else 1)
        assert twisted >= (Fraction(-1, 3) if odd == 0 else Fraction(1, 3))
        # Equivalent one-line weighted inequality, including every character.
        assert 4*signs + 3*pairs + 12*twisted >= 3
        histogram[(odd, "exceptional" if a in exc else "line",
                   str(signs), str(pairs), str(twisted))] += 1
    print("Odd entries, type, single sign, double sign, twisted i, count")
    for row, count in sorted(histogram.items()):
        print(*row, count)


def check_curves():
    # In the standard split equation a^8+b^8=c^8+d^8. Every diagonal
    # translate has a unique pair of monic quadrics in the indicated supports.
    forms = set()
    stabilizer = []
    for b, c, d in product(range(8), repeat=3):
        coeffs = (2*b % 8, (c+d) % 8, 2*(d-c) % 8, (b-2*c) % 8)
        forms.add(coeffs)
        if coeffs == (0, 0, 0, 0):
            stabilizer.append((0, b, c, d))
    assert len(forms) == 128
    assert len(stabilizer) == 4
    involutions = [g for g in stabilizer if any(g) and all(t in (0, 4) for t in g)]
    assert involutions == [(0, 0, 4, 4)]
    print("Stabilizer in diagonal phases:", stabilizer)
    print("Per partition:", len(forms), "All partitions:", 3*len(forms))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions when checking the characters.")
    check_characters()
    check_curves()
