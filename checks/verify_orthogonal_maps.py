#!/usr/bin/env python3
"""Verify the translated-subgroup examples and two Frobenius examples."""
from itertools import product


def check_switch(p, k, r, a, b, h):
    """Compute all partners promised by the proposition and the exact stabilizer."""
    subgroup = [x for x in range(1, p) if pow(x, k, p) == 1]
    symmetries = [x for x in range(1, p) if pow(x, r, p) == 1]
    slopes = {(a - e*b) * pow(1-e, -1, p) % p for e in subgroup if e != 1}
    assert len(subgroup) == k and len(symmetries) == r
    assert len(slopes) == k - 1 and {0, 1} <= slopes
    theta = [b*x % p for x in range(p)]
    support = set()
    for t, x in product(symmetries, subgroup):
        z = t*(h+x) % p
        assert z and z not in support
        support.add(z)
        theta[z] = (b*t*h + a*t*x) % p
    assert support == {z for z in range(p) if theta[z] != b*z % p}
    for s in slopes:
        assert len({(theta[z]-s*z) % p for z in range(p)}) == p
    actual = [t for t in range(1, p)
              if all(theta[t*z % p] == t*theta[z] % p for z in range(p))]
    assert actual == symmetries
    print(f"F_{p}: index {(p-1)//r}, {len(support)} changed inputs, "
          f"certified scalar partners {sorted(slopes - {0, 1})}")


class FiniteField:
    """Encode polynomial coefficients in base p, constant coefficient first."""

    def __init__(self, p, lower_coefficients):
        self.p = p
        self.modulus = tuple(lower_coefficients)
        self.degree = len(self.modulus)
        self.order = p**self.degree

    def coefficients(self, x):
        out = []
        for _ in range(self.degree):
            x, digit = divmod(x, self.p)
            out.append(digit)
        return out

    def encode(self, coefficients):
        return sum((c % self.p) * self.p**i for i, c in enumerate(coefficients))

    def sub(self, x, y):
        return self.encode(a-b for a, b in zip(self.coefficients(x),
                                                self.coefficients(y)))

    def mul(self, x, y):
        n = self.degree
        coeff = [0] * (2*n-1)
        for i, a in enumerate(self.coefficients(x)):
            for j, b in enumerate(self.coefficients(y)):
                coeff[i+j] += a*b
        for i in reversed(range(n, 2*n-1)):
            for j, mod in enumerate(self.modulus):
                coeff[i-n+j] -= coeff[i]*mod
        return self.encode(coeff[:n])

    def power(self, x, n):
        result = 1
        while n:
            if n % 2:
                result = self.mul(result, x)
            x = self.mul(x, x)
            n //= 2
        return result


def check_frobenius(field, s):
    nonzero = range(1, field.order)
    # This also checks the irreducibility of each defining polynomial:
    # every nonzero residue is a unit, with an explicit inverse.
    assert all(field.power(x, field.order - 1) == 1 for x in nonzero)
    powers = {field.power(x, s-1) for x in nonzero}
    a = next(x for x in nonzero if x not in powers)
    c = min(powers - {1})
    domain = range(field.order)
    theta = [field.mul(a, field.power(x, s)) for x in domain]
    for t in (0, 1, c):
        assert len({field.sub(theta[x], field.mul(t, x)) for x in domain}) == field.order
    # x=1 forces theta(t)=t*theta(1); test every surviving scalar on all inputs.
    candidates = [t for t in nonzero if theta[t] == field.mul(t, theta[1])]
    actual = [t for t in candidates
              if all(theta[field.mul(t, x)] == field.mul(t, theta[x]) for x in domain)]
    assert len(actual) == s-1
    print(f"F_{field.order}: Frobenius exponent {s}, "
          f"index {(field.order-1)//len(actual)}")


if __name__ == "__main__":
    check_switch(103, 6, 2, 56, 46, 2)
    check_switch(157, 6, 3, 144, 12, 2)
    check_switch(191, 5, 2, 149, 43, 1)
    check_frobenius(FiniteField(3, (1, 0, 0, 0, 2)), 3)
    check_frobenius(FiniteField(2, (1, 1, 0, 1, 1, 0, 0, 0)), 4)
