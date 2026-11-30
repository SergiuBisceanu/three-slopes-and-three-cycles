# Three slopes and three-cycles

## Three slopes force cubic cosets in a finite-field functional equation

Let $2$ generate $\mathbb F_p^\times$ and let $f$ be a permutation of $\mathbb F_p^\times$ satisfying $f(2x)=f(x)+f(f(x))$. If $f(x)/x$ takes three values, its fibres are the three cosets of the cubes. There are at most nine such permutations, and the bound is attained.

[Paper](three-slopes.pdf) · [TeX](three-slopes.tex)

## Two quadratic three-cycles over a finite field

For an odd prime $p$, the period-three polynomial of $x^2+c$ splits completely for some $c\in\mathbb F_p$ except at $3,5,11,17$. Requiring six distinct roots excludes four further primes, $7,13,19,41$. The paper gives the criterion over every finite field.

[Paper](two-quadratic-three-cycles.pdf) · [TeX](two-quadratic-three-cycles.tex)

## Orthogonal cyclotomic orthomorphisms of large least index

For $q=3d+1$ there exists an orthomorphism of $\mathbb F_q$ of least cyclotomic index $d$ orthogonal to a linear orthomorphism exactly when $q\notin\{7,13\}$. In the other family left by Fear and Wanless, the remaining possible exceptions have $q=2d+1$ with both $d$ and $q$ prime.

[Paper](orthogonal-cyclotomic-maps.pdf) · [TeX](orthogonal-cyclotomic-maps.tex)

The Bourbaki bend (☡) in the margin marks a principal result. The typography draws on [Arun Debray’s algebraic geometry notes](https://adebray.github.io/lecture_notes/m390c_AGnotes.pdf) and [Ravi Vakil’s The Rising Sea](https://math.stanford.edu/~vakil/216blog/FOAGnov1817public.pdf).

Build the papers with `make papers` (Tectonic). Run the finite arithmetic checks with `make check` (Python 3.9 or later).
