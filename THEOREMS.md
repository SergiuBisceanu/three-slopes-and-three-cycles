# The Fear–Wanless classification

[`FearWanless.classification`](FearWanless/Classification.lean) proves the conjecture following Theorem 11 of Fear and Wanless. For a finite field of order $q$ and a positive divisor $d$ of $q-1$, an orthomorphism of least index $d$ orthogonal to a scalar orthomorphism exists precisely when $(q,d)$ lies outside the ten exceptional pairs. This is the classification in [Orthogonal cyclotomic orthomorphisms of large least index](orthogonal-cyclotomic-maps.pdf).

The [root module](FearWanless.lean) checks the axiom dependencies of the library. The other two papers give their proofs in the text. The [finite computations](checks/) cover [period-three splitting](checks/verify_period_three_splitting.py), [the orthogonal maps](checks/verify_orthogonal_maps.py), [the three-slope examples](checks/verify_three_slopes.py) and [the cubic density calculation](checks/verify_cubic_density.py).

## Build instructions

Run the following commands from the repository root. The first two check the Lean proof with the pinned toolchain. The last two build the PDFs with Tectonic and run the computations with Python 3.

```sh
lake exe cache get
lake build
make papers
make check
```
