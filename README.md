# Lower bounds for canonical and multicolor van der Waerden numbers

This Lean 4 project formalizes the November 2026 preprint [A lower bound for the double logarithm of the canonical van der Waerden number H(k)](https://doi.org/10.5281/zenodo.24545889), including Corollary 4.1 on ordinary van der Waerden numbers. It uses natural logarithms and indexes the colored interval from zero.

## Build and check

Use the Lean version in `lean-toolchain` and the dependency revisions in `lake-manifest.json`. With Git, Elan, and the pinned dependencies available, run:

```sh
lake build
lake env lean Audit.lean
```

On a fresh machine, running `lake exe cache get` first can reduce the mathlib build time.

## Main results

* `Erdos190Lower.canonical_lower_bound` proves the double-logarithmic lower bound with leading coefficient 1/(16 log 2). `H k` is the least canonical length. Its existence is proved in `Canonical.lean`.
* `Erdos190Lower.multicolor_lower_bound` gives the same estimate for the ordinary van der Waerden number with floor(√k) colors.
* `Erdos190Lower.fixed_palette_lower_bound` proves that for each depth t there is a positive constant c such that, for all sufficiently large k and all r ≥ 2·4ᵗ, log W(k; r) ≥ c·k^(1+t/2)/(log k)^(6t). The constant and the threshold may depend on t. `Erdos190Lower.eight_color_lower_bound` is the t = 1 instance.

`Theorem.lean` combines the two torus colorings with the length induction. `FixedW.lean` uses the longer two-color base interval at fixed depth. `Audit.lean` checks the public statements and reports axiom dependencies.
