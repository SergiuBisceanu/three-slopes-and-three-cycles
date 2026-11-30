"""Check the period-three counts over every finite field of order below 127.

Run with Python 3.8+ and its standard library. Each extension modulus is
monic; the table records its coefficients in ascending order below the
leading term. Elements of the field are coefficient vectors in base p.
"""
from math import isqrt


EXTENSIONS = {
    (2, 2): (1, 1),
    (2, 3): (1, 1, 0),
    (2, 4): (1, 1, 0, 0),
    (2, 5): (1, 0, 1, 0, 0),
    (2, 6): (1, 1, 0, 0, 0, 0),
    (3, 2): (1, 0),
    (5, 2): (2, 0),
    (3, 3): (1, 2, 0),
    (7, 2): (1, 0),
    (3, 4): (2, 1, 0, 0),
    (11, 2): (1, 0),
    (5, 3): (1, 1, 0),
}


class Field:
    def __init__(self, p, modulus):
        self.p = p
        degree = len(modulus)
        self.q = p**degree
        elements = range(self.q)
        digits = [tuple(x // p**i % p for i in range(degree)) for x in elements]

        def encode(coefficients):
            return sum((c % p) * p**i for i, c in enumerate(coefficients))

        def multiply(left, right):
            coefficients = [0] * (2 * degree - 1)
            for i, a in enumerate(left):
                for j, b in enumerate(right):
                    coefficients[i + j] += a * b
            for k in range(len(coefficients) - 1, degree - 1, -1):
                for j, m in enumerate(modulus):
                    coefficients[k - degree + j] -= coefficients[k] * m
            return encode(coefficients[:degree])

        self.neg = [encode(-a for a in vector) for vector in digits]
        self.plus = [[encode(a + b for a, b in zip(x, y)) for y in digits] for x in digits]
        self.times = [[multiply(x, y) for y in digits] for x in digits]
        # Every nonzero residue has an inverse. This also verifies irreducibility.
        self.inv = [None] + [self.times[x].index(1) for x in range(1, self.q)]

    def add(self, *terms):
        result = 0
        for term in terms:
            result = self.plus[result][term]
        return result

    def mul(self, a, b):
        return self.times[a][b]


def root_profile(field, c):
    """Directly divide the monic dynatomic sextic by every linear factor."""
    add, mul = field.add, field.mul
    two, three = 2 % field.p, 3 % field.p
    c2 = mul(c, c)
    coefficients = [
        1, 1, add(mul(three, c), 1), add(mul(two, c), 1),
        add(mul(three, c2), mul(three, c), 1), add(c2, mul(two, c), 1),
        add(mul(c2, c), mul(two, c2), c, 1),
    ]
    roots = []
    for x in range(field.q):
        while len(coefficients) > 1:
            quotient = [coefficients[0]]
            for item in coefficients[1:]:
                quotient.append(add(item, mul(x, quotient[-1])))
            if quotient[-1]:
                break
            coefficients = quotient[:-1]
            roots.append(x)
    return len(roots), len(set(roots))


def parameter_sets(field):
    """Apply the two cubic-fibre tests and count all parameters with a root."""
    add, mul, neg = field.add, field.mul, field.neg
    values = set()
    for s in range(field.q):
        if s in (0, neg[1]):
            continue
        s2 = mul(s, s)
        numerator = add(mul(s2, s), s2, neg[mul(2, s)], neg[1])
        values.add(mul(numerator, field.inv[add(s2, s)]))
    seven = 7 % field.p
    inv_four = field.inv[4 % field.p]
    one_root, split, distinct = set(), set(), set()
    for z in values:
        radicand = add(mul(z, z), seven)
        c = mul(neg[radicand], inv_four)
        one_root.add(c)
        if neg[z] not in values:
            continue
        split.add(c)
        if z and add(radicand, z) and add(radicand, neg[z]):
            distinct.add(c)
    # The quadratic character equals the number of square roots minus one,
    # including for zero in characteristic three.
    chi = sum(mul(x, x) == (-3) % field.p for x in range(field.q)) - 1
    double_values = {z for z in values if z and neg[z] in values}
    assert 3 * len(values) == field.q + 2 * chi
    assert 2 * (len(values) - len(one_root)) == len(double_values)
    return one_root, split, distinct


def binary_parameter_sets(field, degree):
    splitting_parameters = set()
    for c in range(field.q):
        trace, conjugate = 0, c
        for _ in range(degree):
            trace = field.add(trace, conjugate)
            conjugate = field.mul(conjugate, conjugate)
        assert trace in (0, 1)
        if degree % 3 == 0 and trace == 0:
            splitting_parameters.add(c)
    assert len(splitting_parameters) == (field.q // 2 if degree % 3 == 0 else 0)
    return splitting_parameters, splitting_parameters, splitting_parameters


def small_fields():
    result = []
    for p in range(2, 127):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        n = 1
        while p**n < 127:
            modulus = (0,) if n == 1 else EXTENSIONS[p, n]
            result.append((p**n, p, modulus))
            n += 1
    return sorted(result)


def main():
    never_split, never_distinct = [], []
    for q, p, modulus in small_fields():
        field = Field(p, modulus)
        if p == 2:
            expected = binary_parameter_sets(field, len(modulus))
        else:
            expected = parameter_sets(field)
        one_root, split, distinct = set(), set(), set()
        for c in range(q):
            linear_factors, different_roots = root_profile(field, c)
            if linear_factors:
                one_root.add(c)
            if linear_factors == 6:
                split.add(c)
            if different_roots == 6:
                distinct.add(c)
        assert (one_root, split, distinct) == expected, q
        if p != 2 and not split:
            never_split.append(q)
        if p != 2 and not distinct:
            never_distinct.append(q)
        if q != p or p == 2:
            print(f'q={q}: {len(split)} splitting parameters, {len(distinct)} with six distinct roots')
    assert never_split == [3, 5, 9, 11, 17]
    assert never_distinct == [3, 5, 7, 9, 11, 13, 17, 19, 27, 41]
    print('Odd orders without complete splitting:', never_split)
    print('Odd orders without splitting into distinct factors:', never_distinct)


if __name__ == '__main__':
    main()
