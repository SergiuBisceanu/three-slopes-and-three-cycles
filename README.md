# Three slopes and three-cycles

In the field with 197 elements, multiply each nonzero square by 109 and each nonsquare by 85. Both multipliers are squares, so this gives a permutation $f$. Doubling exchanges the two classes. The congruences $109(1+109)\equiv 2\cdot85$ and $85(1+85)\equiv 2\cdot109$ modulo 197 now give

```math
f(2x)=f(x)+f(f(x)).
```

Adarsh Singh had asked whether the identity was the only odd solution when $2$ is a primitive root. Here $2$ generates the multiplicative group, and $f$ is odd because $-1$ is a square. [Original question and example](https://mathoverflow.net/questions/504694/a-functional-equation-on-mathbbz-p-mathbbz/506255#506255)

## Three slopes force cubic cosets in a finite-field functional equation

Suppose $2$ generates $\mathbb F_p^\times$. If a permutation satisfying Singh's equation has exactly three slopes $\frac{f(x)}{x}$, then its slope classes are the three cosets of the cubes. The first example occurs at $p=6469$. There can be at most nine such permutations at one prime, and all nine occur at $p=33\,297\,109$.

[Paper · 10 pages](three-slopes.pdf) · [TeX](three-slopes.tex)

## Two quadratic three-cycles over a finite field

The slope recurrence in the first paper leads to a quadratic map. Here the parameter in $x\mapsto x^2+c$ is free. Morton and Raianu asked when its period-three polynomial can split completely. Over $\mathbb F_7$, taking $c=0$ gives $(x-1)^6$, with a fixed point as its only root. Among odd primes, exactly $3,5,11,17$ obstruct complete splitting. Requiring two disjoint three-cycles rules out four more primes, $7,13,19,41$. The theorem covers every finite field.

[Paper · 3 pages](two-quadratic-three-cycles.pdf) · [TeX](two-quadratic-three-cycles.tex)

## Orthogonal cyclotomic orthomorphisms of large least index

A permutation $\theta$ of $\mathbb F_q$ fixing zero has a scalar partner $b\ne0,1$ if $\theta(x)-x$ and $\theta(x)-bx$ both permute the field. The nonzero scalars $w$ with $\theta(wx)=w\theta(x)$ for every $x$ form its symmetry group. Its index in $\mathbb F_q^\times$ is the least cyclotomic index of $\theta$.

Fear and Wanless conjectured that every index $d\mid q-1$ occurs, apart from ten exceptional pairs $(q,d)$. The note proves this conjecture. For every prime $p\ge13$, blocks of lengths four and five give index $\frac{p-1}{2}$ with $b=\frac{4}{3}$.

[Paper · 2 pages](orthogonal-cyclotomic-maps.pdf) · [TeX](orthogonal-cyclotomic-maps.tex) · [Lean theorem](FearWanless/Classification.lean)

## Proofs and computations

The Lean proof covers both directions of the Fear–Wanless classification over an arbitrary finite field. It includes the ten exclusions and identifies the subgroup index above with the least index in the original definition by cosets. [Ten exceptions](FearWanless/Statement.lean) · [Proof of exclusion](FearWanless/Exceptions.lean) · [Two remaining families](FearWanless/Residual.lean) · [Coset criterion](FearWanless/Cyclotomy.lean)

From the repository root, run the following to check the proof with Lean and Mathlib 4.24.0.

```sh
lake exe cache get
lake build
```

The build verifies that every public theorem in the formalization uses only Lean's three standard axioms. Run `make check` for the finite computations (Python 3.9 or later), and `make papers` to typeset the papers with Tectonic.

The marginal ☡ marks a principal result. The typography draws on [Arun Debray's algebraic geometry notes](https://adebray.github.io/lecture_notes/m390c_AGnotes.pdf) and [Ravi Vakil's *The Rising Sea*](https://math.stanford.edu/~vakil/216blog/FOAGnov1817public.pdf).
