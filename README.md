# Three slopes and three-cycles

## Three slopes force cubic cosets in a finite-field functional equation

Let $2$ generate $\mathbb F_p^\times$ and let $f$ be a permutation of $\mathbb F_p^\times$ satisfying $f(2x)=f(x)+f(f(x))$. If $f(x)/x$ takes three values, its fibres are the three cosets of the cubes. There are at most nine such permutations, and the bound is attained.

[Paper](three-slopes.pdf) · [TeX](three-slopes.tex)

## Two quadratic three-cycles over a finite field

For an odd prime $p$, the third dynatomic polynomial of $x^2+c$ splits completely for some $c\in\mathbb F_p$ exactly when $p\notin\{3,5,11,17\}$. Requiring six distinct roots excludes four further primes, $7,13,19,41$. We give the criterion over every finite field.

[Paper](two-quadratic-three-cycles.pdf) · [TeX](two-quadratic-three-cycles.tex)

## Orthogonal cyclotomic orthomorphisms of large least index

Fear and Wanless conjectured that $\mathbb F_q$ admits orthogonal orthomorphisms of least indices $1$ and $d$ for every divisor $d$ of $q-1$, with just ten exceptional pairs $(q,d)$. We prove their conjecture. For every prime $p\ge13$, blocks of lengths four and five give an orthomorphism of least index $(p-1)/2$ orthogonal to $x\mapsto 4x/3$.

[Paper](orthogonal-cyclotomic-maps.pdf) · [TeX](orthogonal-cyclotomic-maps.tex) · [Lean theorem](FearWanless/Classification.lean)

The Lean proof gives both directions of Theorem 1 over an arbitrary finite field. It includes the ten exclusions, both families left open in 2017, and the prescribed partner $x\mapsto 4x/3$ for primes $p\ge13$. The formalization also identifies the stabilizer index with Fear and Wanless's least cyclotomic index. [Exclusions](FearWanless/Exceptions.lean) · [Remaining families](FearWanless/Residual.lean) · [Prime construction](FearWanless/Prime.lean) · [Coset criterion](FearWanless/Cyclotomy.lean)

With Lean and Mathlib pinned at 4.24.0, run the following from the repository root.

```sh
lake exe cache get
lake build
```

The build reports the axioms of the classification and checks every public declaration in the project against the same three standard Lean axioms.

The Bourbaki bend (☡) in the margin marks a principal result. The typography draws on [Arun Debray’s algebraic geometry notes](https://adebray.github.io/lecture_notes/m390c_AGnotes.pdf) and [Ravi Vakil’s The Rising Sea](https://math.stanford.edu/~vakil/216blog/FOAGnov1817public.pdf).

Build the papers with `make papers` (Tectonic). Run the finite arithmetic checks with `make check` (Python 3.9 or later).
