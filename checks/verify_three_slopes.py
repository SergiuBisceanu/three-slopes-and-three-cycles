#!/usr/bin/env python3
"""Exact arithmetic for Three slopes force cubic cosets in a finite-field functional equation.

Run with Python 3.9+ using only its standard library. The default run scans
primes through 16,747 and separately checks the sharpness witness at 33,297,109.
With --skip-scan, the program still checks every displayed witness.
"""

import argparse
from fractions import Fraction
from itertools import permutations, product
from math import isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def prime_factors(n):
    """Distinct prime factors by trial division."""
    factors = set()
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            factors.add(divisor)
            while n % divisor == 0:
                n //= divisor
        divisor += 1
    if n > 1:
        factors.add(n)
    return factors


def primitive_two(p):
    return (p > 2 and all(p % i for i in range(2, isqrt(p) + 1))
            and all(pow(2, (p - 1) // q, p) != 1 for q in prime_factors(p - 1)))


def determinant(rows):
    """Exact determinant by fraction-free elimination with row pivoting."""
    size = len(rows)
    if size == 0:
        return 1
    sign, previous = 1, 1
    for column in range(size - 1):
        pivot_row = next((i for i in range(column, size) if rows[i][column]), None)
        if pivot_row is None:
            return 0
        if pivot_row != column:
            rows[column], rows[pivot_row] = rows[pivot_row], rows[column]
            sign = -sign
        pivot = rows[column][column]
        for i in range(column + 1, size):
            for j in range(column + 1, size):
                numerator = pivot * rows[i][j] - rows[i][column] * rows[column][j]
                value, remainder = divmod(numerator, previous)
                require(remainder == 0, "Inexact Bareiss division")
                rows[i][j] = value
        previous = pivot
    return sign * rows[-1][-1]


def resultant(a, b):
    """Sylvester determinant for integer coefficient lists in descending order."""
    m, n = len(a) - 1, len(b) - 1
    rows = [[0] * i + a + [0] * (n - 1 - i) for i in range(n)]
    rows += [[0] * i + b + [0] * (m - 1 - i) for i in range(m)]
    return determinant(rows)


P6 = [1, 5, 15, 31, 56, 84, 112]
P3 = [2, 7, -7, -28]
P2 = [1, 7, 14]


def evaluate(coefficients, x):
    value = 0
    for coefficient in coefficients:
        value = value*x + coefficient
    return value


def mobius(x, p):
    return (-2 - pow((x + 3) % p, -1, p)) % p


def polynomial_identities():
    # After clearing denominators each displayed identity has degree at most
    # eight. Nine distinct rational evaluations prove each polynomial identity.
    def triangular(x):
        return x*(1 + x)/2

    def transform(x):
        return -2 - 1/(x + 3)

    for a in map(Fraction, range(2, 11)):
        b = triangular(a)
        require(128*(triangular(triangular(b)) - a) == a*(a - 1)*evaluate(P6, a),
                "Fixed-coset factorization")
        require(4*(2*a*(2 - b) - b*(1 + b)) == -a*(a - 1)*evaluate(P2, a),
                "Transposition factorization")
        require((-a - 3)**3 - a - 1 == -(a + 2)*evaluate(P2, a),
                "Transposition cube identity")

        b, c = transform(a), transform(transform(a))
        require((a + 2)*c == -3*a - 7 and transform(c) == a, "Order of the Möbius map")
        q3 = evaluate(P3, a)
        require((a + 3)**3 * evaluate(P3, b) == -q3, "Möbius action on the cubic")
        denominator = (a + 2)*(a + 3)
        for u, v, w in ((a,b,c), (b,c,a), (c,a,b)):
            require(denominator*(2*v - u*(1 + w)) == q3, "Backward-cycle equations")
    require(evaluate(P3, -3) == 2 and evaluate(P3, -2) == -2, "Möbius poles")
    print("Cyclotomic polynomial identities verified over the rationals.")


def characteristic_zero_census():
    # The three branch eliminants have simple roots over C.
    for coefficients, expected in ((P6, -34535702462464), (P3, 8281), (P2, -7)):
        degree = len(coefficients) - 1
        derivative = [c*(degree-i) for i, c in enumerate(coefficients[:-1])]
        sign = (-1)**(degree*(degree-1)//2)
        require(sign*resultant(coefficients, derivative) == coefficients[0]*expected,
                "Discriminant of a branch eliminant")
        require(all(evaluate(coefficients, a) != 0 for a in (-1, 0, 1)),
                "Exclusion of zero, its preimage, and the diagonal root")

    # The transposition formula uses $c=\frac{b}{2-b}$, with $b=\frac{a(1+a)}{2}$.
    require(resultant(P2, [-1,-1,4]) == 72, "Transposition denominator")
    require(resultant(P3, [1,5,7]) != 0, "No backward root is a fixed point of M")

    # Each distinct-coordinate tuple prescribes a unique branch permutation.
    # The constant solutions are the origin and the all-ones tuple.
    count = 2 + (len(P6)-1) + (len(P3)-1) + 3*(len(P2)-1)
    require(count == 17, "Characteristic-zero count")

    determinants = {}
    for sigma in permutations(range(3)):
        # D[x_i(1+x_{sigma(i)}) - 2 x_{i+1}] at x=(1,1,1).
        jacobian = [[2*(i == j) + (sigma[i] == j) - 2*((i+1)%3 == j)
                     for j in range(3)] for i in range(3)]
        determinants[sigma] = determinant(jacobian)
    expected = {(0,1,2): 19, (1,2,0): 7, (2,0,1): 13,
                (1,0,2): 11, (0,2,1): 11, (2,1,0): 11}
    require(determinants == expected, "Six branch Jacobians at (1,1,1)")
    print("Characteristic zero: 17 geometric points. Branch determinants: 19, 7, 13, 11, 11, 11.")


# Cubic rows use a representative modulo cyclic rotation in C0, C1, C2 order.
# The quadratic row uses the original square/nonsquare assignment.
WITNESSES = {
    197: ("fixed", (109, 85)),
    6469: ("backward", (441, 3859, 5400)),
    6949: ("fixed", (196, 5408, 5240)),
    9181: ("fixed", (24, 300, 8426)),
    16747: ("fixed", (9084, 16209, 10477)),
}


def check_maps():
    # The two-cycle at 53 fails its square-class test.
    require(primitive_two(53), "Primitive root at 53")
    for a, b in ((19, 31), (31, 19)):
        require((a*a + 3*a + 6) % 53 == 0 and (2*b-a*(1+a)) % 53 == 0, "Cycle at 53")
        require(pow(a, 26, 53) == 52, "Nonsquare at 53")
    for p, (action, slopes) in WITNESSES.items():
        require(primitive_two(p), f"Prime and primitive-root tests at {p}")
        size = len(slopes)
        require(len(set(slopes)) == size, f"Slope cardinality at {p}")
        f = [0] * p
        x = 1
        for n in range(p - 1):
            i = n % size
            f[x] = slopes[i] * x % p
            x = 2*x % p
        require(len(set(f)) == p and f[0] == 0, f"Bijectivity at {p}")
        shift = -1 if action == "backward" else 0
        if action == "backward":
            require(all(mobius(a, p) == slopes[(i+1)%3] and evaluate(P3, a) % p == 0
                        for i, a in enumerate(slopes)), "Backward formula for witness")
        for i, a in enumerate(slopes):
            require(pow(a, (p - 1)//size, p) == pow(2, (shift % size)*((p - 1)//size), p),
                    f"Coset action at {p}, index {i}")
        if action == "backward":
            order = (p - 1) // 3
            require(pow(14, order, p) == 1 and
                    all(pow(14, order // q, p) != 1 for q in prime_factors(order)),
                    f"Order of 14 at {p}")
            require(all(f[f[f[x]]] == 14 * x % p for x in range(1, p)),
                    f"Third iterate at {p}")
        for x in range(1, p):
            require((f[-x] + f[x]) % p == 0, f"Oddness at {p}, x={x}")
            require((f[2*x % p] - f[x] - f[f[x]]) % p == 0, f"Functional equation at {p}, x={x}")
        print(f"Witness p={p}, {action}, slopes={slopes}, all {p - 1} nonzero inputs verified.")


def nonprimitive_witness():
    """Three non-coset slope fibres when doubling has multiple orbits."""
    p = 108343
    require(all(p % d for d in range(2, isqrt(p)+1)), "108343 is prime")
    order = 18057
    require(pow(2, order, p) == 1 and
            all(pow(2, order//q, p) != 1 for q in prime_factors(order)), "Order of 2 at 108343")

    slopes = (14108, 66012, 103638)
    sigma = (0, 2, 1)
    cubes_size, ninths_size = (p-1)//3, (p-1)//9
    require([pow(t,ninths_size,p) for t in (2, *slopes)] == [56069,1,56069,52273],
            "Cubic characters inside the cube subgroup")
    require(pow(3, cubes_size, p) == 56069, "The coset of 3 generates G/G³")
    for i, a in enumerate(slopes):
        require((a*(1+slopes[sigma[i]]) - 2*slopes[(i+1)%3]) % p == 0,
                "Transposition quotient equation")

    ninths = {pow(x,9,p) for x in range(1,p)}
    require(len(ninths) == ninths_size, "Order of the ninth-power subgroup")
    f = [0]*p
    for j in range(3):
        for i, a in enumerate(slopes):
            coset_representative = pow(3,j,p)*pow(2,i,p) % p
            for h in ninths:
                x = coset_representative*h % p
                require(f[x] == 0, "The nine input cosets are disjoint")
                f[x] = a*x % p
    require(len(set(f)) == p, "108343 witness is bijective")
    require(all((f[2*x%p] - f[x] - f[f[x]]) % p == 0 and (f[p-x]+f[x])%p == 0
                for x in range(1,p)), "108343 witness is odd and satisfies the equation")
    # 1 and 2 lie in the same cube coset and have different slopes.
    require(pow(2,cubes_size,p) == 1 and f[2] != 2*f[1]%p, "The fibres are not cube cosets")
    print(f"p={p}: nonprimitive witness verified on all {p-1} nonzero inputs.")


def sharp_bound_witness():
    """Check nine solutions without enumerating the 33-million-element field."""
    p = 33297109
    require(primitive_two(p), "Primality and primitive-root certificate at 33297109")
    factors = (2, 3, 13, 461, 463)
    require(prime_factors(p - 1) == set(factors), "Factorization of 33297108")
    residues = [pow(2, (p - 1)//q, p) for q in factors]
    require(residues == [33297108, 6503861, 17839099, 8246379, 26452566],
            "Primitive-root certificate residues")
    require(pow(4, (p - 1)//3, p) == 26793247, "Cube character for the sharpness witness")
    triples = [
        ("fixed", (8793371, 18343298, 28409400)),
        ("fixed", (18703901, 27697928, 31240533)),
        ("backward", (5900819, 31863584, 12181257)),
    ]
    solutions = set()
    for action, representative in triples:
        shift = 0 if action == "fixed" else -1
        target = pow(2, (shift % 3) * ((p - 1) // 3), p)
        for start in range(3):
            slopes = representative[start:] + representative[:start]
            require(len(set(slopes)) == 3, "Slope cardinality at sharp bound")
            for i, a in enumerate(slopes):
                require(pow(a, (p - 1) // 3, p) == target, "Coset check at sharp bound")
                if action == "backward":
                    require(evaluate(P3, a) % p == 0 and mobius(a, p) == slopes[(i+1)%3],
                            "Backward formula at the sharp bound")
                image = slopes[(i + shift) % 3]
                successor = slopes[(i + 1) % 3]
                require((a * (1 + image) - 2 * successor) % p == 0,
                        "Quotient equation at sharp bound")
            solutions.add(slopes)
    require(len(solutions) == 9, "Nine distinct three-slope permutations")
    print(f"p={p}: nine distinct three-slope witnesses certified on the cubic cosets.")


def symmetric_boundary():
    """Check the three displayed equations in Singh's question over small fields."""
    for p in (3, 5, 7):
        for x, y, z in product(range(p), repeat=3):
            coords = (x, y, z)
            t = x*y*z
            s1, s2 = x + y + z, x*y + y*z + z*x
            a = x*x*y + y*y*z + z*z*x
            b = x*y*y + y*z*z + z*x*x
            equations = ((s1+3)*t - 2*a, (s2-3)*t - 4*(b-a), (t-7)*t - 2*(a-2*b))
            symmetric = all(value % p == 0 for value in equations)
            branch = any(all((coords[i]*(1+permuted[i]) - 2*coords[(i+1)%3]) % p == 0
                             for i in range(3)) for permuted in permutations(coords))
            expected = branch or coords.count(0) >= 2
            require(symmetric == expected, f"Symmetric boundary at {p}, {coords}")
    print("Three-variable boundary verified over the fields of 3, 5 and 7 elements.")


def characteristic_two_boundary():
    # Represent 0, 1, alpha, 1+alpha by 0, 1, 2, 3 in F2[alpha]/(alpha²+alpha+1).
    def mul(a, b):
        shift = a << 1
        if shift & 4:
            shift ^= 0b111
        return (a if b & 1 else 0) ^ (shift if b & 2 else 0)

    branches, symmetric_locus = set(), set()
    for coords in product(range(4), repeat=3):
        x, y, z = coords
        e1, e2 = x ^ y ^ z, mul(x,y) ^ mul(y,z) ^ mul(z,x)
        t = mul(mul(x,y), z)
        if all(mul(t, e ^ 1) == 0 for e in (e1,e2,t)):
            symmetric_locus.add(coords)
        if any(all(mul(u, v ^ 1) == 0 for u, v in zip(coords, permuted))
               for permuted in permutations(coords)):
            branches.add(coords)
    require(branches == set(product((0,1), repeat=3)), "Boolean branch locus over F4")
    planes = {coords for coords in product(range(4), repeat=3) if 0 in coords}
    require(symmetric_locus == planes | {(1,1,1)}, "Characteristic-two boundary over F4")
    require((0,2,0) in symmetric_locus - branches, "A geometric extra point in characteristic two")
    print("F4: 8 branch points and 38 points on the symmetric locus.")


def scan():
    results = []
    for p in range(7, 16748, 6):
        if not primitive_two(p):
            continue
        cubes = {pow(x, 3, p) for x in range(1, p)}
        back_class = {4*h % p for h in cubes}
        inv2 = (p + 1)//2
        def triangular(x):
            return x*(1+x)*inv2 % p
        for a in cubes:
            b = triangular(a)
            c = triangular(b)
            if b in cubes and c in cubes and triangular(c) == a and a < min(b,c) and b != c:
                results.append((p, "fixed", (a,b,c)))
        for a in back_class:
            if evaluate(P3, a) % p:
                continue
            b = mobius(a, p)
            c = mobius(b, p)
            if b in back_class and c in back_class and a < min(b,c) and b != c:
                results.append((p, "backward", (a,b,c)))
    expected = [(p, action, slopes) for p, (action, slopes) in WITNESSES.items() if len(slopes)==3]
    require(sorted(results) == sorted(expected), "Complete scan through p=16747")
    print("Three-slope scan through 16747, one triple per cyclic rotation:", sorted(results))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-scan", action="store_true", help="skip the exhaustive prime scan")
    args = parser.parse_args()
    polynomial_identities()
    characteristic_zero_census()
    check_maps()
    nonprimitive_witness()
    sharp_bound_witness()
    symmetric_boundary()
    characteristic_two_boundary()
    if not args.skip_scan:
        scan()
