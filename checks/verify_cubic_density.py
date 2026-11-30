#!/usr/bin/env python3
"""Exact arithmetic certificates accompanying the cubic residue density argument.

All polynomials use coefficients in ascending order. Run with Python 3.8+.
"""
from fractions import Fraction
from itertools import product
from math import isqrt, prod

X = [0, 1]
P6 = [112, 84, 56, 31, 15, 5, 1]
P3 = [-28, -7, 7, 2]
PERIOD = [64, -30, -1, 1]


def evaluate(poly, x):
    result = 0
    for c in reversed(poly):
        result = result * x + c
    return result


def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            c[i + j] += ai * bj
    return c


def trim(poly, p):
    poly = [c % p for c in poly]
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def remainder(a, b, p):
    a, b = trim(a, p), trim(b, p)
    while len(a) >= len(b):
        i = len(a) - len(b)
        coefficient = a[-1] * pow(b[-1], -1, p) % p
        for j, c in enumerate(b):
            a[i + j] = (a[i + j] - coefficient * c) % p
        a = trim(a, p)
    return a


def power_mod(a, exponent, f, p):
    result = [1]
    while exponent:
        if exponent % 2:
            result = remainder(multiply(result, a), f, p)
        a = remainder(multiply(a, a), f, p)
        exponent //= 2
    return result


def gcd_mod(a, b, p):
    a, b = trim(a, p), trim(b, p)
    while b:
        a, b = b, remainder(a, b, p)
    return trim([c * pow(a[-1], -1, p) for c in a], p)


def determinant(matrix):
    matrix = [[Fraction(x) for x in row] for row in matrix]
    n = len(matrix)
    det = 1
    for j in range(n):
        k = next((i for i in range(j, n) if matrix[i][j]), None)
        if k is None:
            return 0
        if k != j:
            matrix[k], matrix[j] = matrix[j], matrix[k]
            det *= -1
        pivot = matrix[j][j]
        det *= pivot
        for i in range(j + 1, n):
            ratio = matrix[i][j] / pivot
            for k in range(j + 1, n):
                matrix[i][k] -= ratio * matrix[j][k]
    return det


def discriminant(f):
    degree = len(f) - 1
    derivative = [i * f[i] for i in range(1, len(f))]
    rows = []
    for poly, copies in ((f, degree - 1), (derivative, degree)):
        for i in range(copies):
            rows.append([0] * i + poly[::-1] + [0] * (copies - 1 - i))
    return (-1) ** (degree * (degree - 1) // 2) * determinant(rows) / f[-1]


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def forward(x, p):
    return x * (1 + x) * pow(2, -1, p) % p


def backward(x, p):
    return 2 * x * pow(4 - x - x * x, -1, p) % p


def check_cycle(cycle, transform, poly, p):
    assert len(set(cycle)) == len(cycle)
    for i, x in enumerate(cycle):
        assert evaluate(poly, x) % p == 0
        assert transform(x, p) == cycle[(i + 1) % len(cycle)]


def rotations(seq):
    return [seq[i:] + seq[:i] for i in range(len(seq))]


def rank_mod_3(matrix):
    rows = [list(row) for row in matrix]
    pivot = 0
    for j in range(len(rows[0])):
        k = next((i for i in range(pivot, len(rows)) if rows[i][j] % 3), None)
        if k is None:
            continue
        rows[pivot], rows[k] = rows[k], rows[pivot]
        inv = pow(rows[pivot][j], -1, 3)
        rows[pivot] = [x * inv % 3 for x in rows[pivot]]
        for i in range(pivot + 1, len(rows)):
            scale = rows[i][j]
            rows[i] = [(x - scale * y) % 3 for x, y in zip(rows[i], rows[pivot])]
        pivot += 1
    return pivot


def check_galois_data():
    # Discriminants and the integer model of the conductor-91 cyclic cubic.
    assert discriminant(P6) == -(2**16) * 7**2 * 19**2 * 31**3
    assert discriminant(P3) == 91**2
    assert discriminant(PERIOD) == 182**2
    for x in range(4):
        assert evaluate(PERIOD, -2 * x - 2) == -4 * evaluate(P3, x)
        assert evaluate(P3, x + 1) == evaluate([-26, 13, 13, 2], x)
        assert evaluate(P3, x - 2) == evaluate([-2, -11, -5, 2], x)
    assert evaluate(PERIOD, 1) % 2 == 0 and evaluate([-30, -2, 3], 1) % 2 == 1
    for m, x in product(range(2), repeat=2):
        assert evaluate([-1, -(m + 3), -m, 1], x) % 2 == 1

    # Check the conductor-91 splitting test directly for small good primes.
    split_classes = {sign * pow(2, k, 91) % 91 for sign in (-1, 1) for k in range(12)}
    assert len(split_classes) == 24
    for small_prime in range(3, 1000, 2):
        if prime(small_prime) and small_prime not in (7, 13):
            count = sum(evaluate(P3, x) % small_prime == 0 for x in range(small_prime))
            assert count == (3 if small_prime % 91 in split_classes else 0)

    # Rabin irreducibility criterion for degree 6 over F_3.
    assert power_mod(X, 3**6, P6, 3) == X
    for exponent in (3**2, 3**3):
        poly = power_mod(X, exponent, P6, 3)
        poly[1] -= 1
        assert gcd_mod(poly, P6, 3) == [1]

    # At 41, all factors shown have multiplicity one. A cubic is irreducible
    # if it has no rational root in the residue field.
    cubic = [7, 4, -10, 1]
    factored = cubic
    for constant in (11, 18, -14):
        factored = multiply(factored, [constant, 1])
    assert trim(factored, 41) == trim(P6, 41)
    assert all(evaluate(cubic, x) % 41 for x in range(41))

    # $T^{\circ 3}(X)-X=\frac{X(X-1)P_6(X)}{128}$ certifies two three-cycles in char 0.
    for i in range(9):
        y = Fraction(i)
        for _ in range(3):
            y = y * (1 + y) / 2
        assert 128 * (y - i) == i * (i - 1) * evaluate(P6, i)


def check_kummer_data():
    p = 1237
    assert prime(p)
    blocks = [(367, 730, 860), (836, 1032, 1118)]
    for block in blocks:
        check_cycle(block, forward, P6, p)
    beta = (329, 486, 885)
    check_cycle(tuple(4 * b % p for b in beta), backward, P3, p)
    assert len(set(blocks[0] + blocks[1])) == 6
    omega = 300
    assert omega != 1 and pow(omega, 3, p) == 1
    log = {pow(omega, e, p): e for e in range(3)}
    residues = [
        tuple(log[pow(x, (p - 1) // 3, p)] for x in group)
        for group in [*blocks, beta]
    ]
    assert residues == [(0, 1, 2), (1, 2, 2), (0, 0, 2)]
    all_rows = []
    for a, b in (residues[:2], residues[1::-1]):
        for i, j, k in product(rotations(a), rotations(b), rotations(residues[2])):
            all_rows.append(i + j + k)
    assert rank_mod_3(all_rows) == 8
    assert rank_mod_3(rotations(residues[2])) == 3
    # The norm relation $\frac{\prod_i\alpha_i}{\prod_j\beta_j}$ supplies the matching upper bound.
    assert Fraction(P6[0], P6[-1]) / Fraction(-P3[0], P3[-1] * 4**3) == 8**3


def check_split_witnesses():
    p = 6469
    assert prime(p) and p % 3 == 1
    roots = (441, 3859, 5400)
    assert all(evaluate(P3, x) % p == 0 for x in roots)
    assert pow(2, (p - 1) // 3, p) != 1
    assert all(pow(x * pow(4, -1, p), (p - 1) // 3, p) == 1 for x in roots)

    p = 33_297_109
    assert prime(p) and p % 3 == 1
    blocks = [(8793371, 18343298, 28409400), (18703901, 27697928, 31240533)]
    roots = (5900819, 31863584, 12181257)
    for block in blocks:
        check_cycle(block, forward, P6, p)
    check_cycle(roots, backward, P3, p)
    assert len(set(blocks[0] + blocks[1])) == 6
    values = blocks[0] + blocks[1] + tuple(x * pow(4, -1, p) % p for x in roots)
    assert all(pow(x, (p - 1) // 3, p) == 1 for x in values)
    assert pow(2, (p - 1) // 3, p) != 1
    assert prod((p % q) for q in (2, 3, 7, 13, 19, 31)) != 0


if __name__ == "__main__":
    check_galois_data()
    check_kummer_data()
    check_split_witnesses()
    assert Fraction(2, 3 * 6 * 3**3) == Fraction(1, 243)
    assert Fraction(2, 3 * 108 * 3**8) == Fraction(1, 1_062_882)
    print("Verified cubic field model, discriminants, and P6 Galois cycle data.")
    print("Verified cubic-residue ranks 3 and 8 at 1237, and split witnesses.")
    print(r"Backward sector density \frac{1}{243}. Joint density \frac{1}{1062882}.")
