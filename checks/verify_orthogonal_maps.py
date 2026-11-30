#!/usr/bin/env python3
"""Verify the exceptional pairs in small fields and the three constructions."""
from itertools import product
from math import isqrt


FOUR = (0, 2, 0, -2)
FIVE = (0, 1, 2, -2, -1)


def check_blocks():
    """Check where each block sends its entries before reducing modulo p."""
    for word in (FOUR, FIVE):
        n = len(word)
        block = set(range(n))
        assert {i + y for i, y in enumerate(word)} == block
        for j, offset in [(2, 1), (3, 3)]:
            expected = (block - {offset, n - offset}) | {-offset, n + offset}
            assert {i + j*y for i, y in enumerate(word)} == expected


def check_prime_blocks(p):
    """Test the three required permutations and the full multiplicative stabilizer."""
    fives = 1 if p % 4 == 1 else 3
    fours = (p - 5*fives) // 4
    word = FIVE*fives + FOUR*fours
    assert len(word) == p
    center = 5*fives * pow(2, -1, p) % p
    g = word[center:] + word[:center]
    assert all(g[-x] == -g[x] for x in range(p))
    theta = [(2*x + 2*y) % p for x, y in enumerate(g)]
    for s in (0, 1, 4 * pow(3, -1, p) % p):
        assert len({(y - s*x) % p for x, y in enumerate(theta)}) == p

    # A symmetry must carry a value 2 of g to another value of g.
    assert 2 in g
    candidates = {y * pow(2, -1, p) % p for y in set(g)} - {0}
    if p <= 101:
        candidates = range(1, p)
    symmetries = {t for t in candidates
                  if all(theta[t*x % p] == t*theta[x] % p for x in range(p))}
    assert symmetries == {1, p - 1}


def check_prime_range():
    primes = {p for p in range(2, 10_001)
              if all(p % d for d in range(2, isqrt(p) + 1))}
    small = {p for p in primes if 13 <= p <= 1_000}
    safe = {p for p in primes if p >= 13 and (p - 1)//2 in primes}
    for p in sorted(small | safe):
        check_prime_blocks(p)
    print(f"Block construction: all {len(small)} primes from 13 to 1000 "
          f"and all {len(safe)} safe primes from 13 to 10000.")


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


def has_scalar_partner(field, index, logarithm):
    """Decide existence by assigning a multiplier to each of the given cosets."""

    def extend(labels, occupied, candidates):
        i = len(labels)
        if i == index:
            # The least index is the least period of the cyclic multiplier list.
            return all(labels != labels[h:] + labels[:h] for h in range(1, index))
        for multiplier, shifts in candidates:
            targets = {(j, (i + shift) % index) for j, shift in enumerate(shifts)}
            if occupied.isdisjoint(targets) and extend(labels + [multiplier],
                                                       occupied | targets, candidates):
                return True
        return False

    for partner in range(2, field.order):
        slopes = (0, 1, partner)
        candidates = []
        for multiplier in range(2, field.order):
            if multiplier == partner:
                continue
            # On coset i, the difference at slope s has multiplier m-s.
            # Its output coset is i + log(m-s) modulo the index.
            shifts = [logarithm[field.sub(multiplier, s)] for s in slopes]
            candidates.append((multiplier, shifts))
        if extend([], set(), candidates):
            return True
    return False


def check_small_fields():
    """Decide every admissible pair through order 13, including all ten exceptions."""
    fields = [FiniteField(p, (0,)) for p in (2, 3, 5, 7, 11, 13)]
    fields.extend((FiniteField(2, (1, 1)), FiniteField(2, (1, 1, 0)),
                   FiniteField(3, (1, 0))))
    exceptions = set()
    pairs = 0
    for field in fields:
        q = field.order
        for generator in range(1, q):
            powers = [field.power(generator, i) for i in range(q - 1)]
            if len(set(powers)) == q - 1:
                break
        else:
            raise AssertionError(f"No primitive element in field of order {q}")
        logarithm = {x: i for i, x in enumerate(powers)}
        for d in range(1, q):
            if (q - 1) % d == 0:
                pairs += 1
                if not has_scalar_partner(field, d, logarithm):
                    exceptions.add((q, d))
    assert pairs == 28
    assert exceptions == {(2, 1), (3, 1), (3, 2), (4, 3), (5, 2), (5, 4),
                          (7, 2), (7, 3), (7, 6), (13, 4)}, sorted(exceptions)
    print(f"Small fields: {pairs} pairs through order 13; exceptions {sorted(exceptions)}.")


if __name__ == "__main__":
    check_small_fields()
    check_blocks()
    check_prime_range()
    check_switch(103, 6, 2, 56, 46, 2)
    check_switch(157, 6, 3, 144, 12, 2)
    check_switch(191, 5, 2, 149, 43, 1)
    check_frobenius(FiniteField(3, (1, 0, 0, 0, 2)), 3)
    check_frobenius(FiniteField(2, (1, 1, 0, 1, 1, 0, 0, 0)), 4)
