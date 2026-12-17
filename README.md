# RawLeans

The Rawlings group's Lean 4 library: matrix analysis, linear systems,
estimation and Riccati theory, and quadratic optimization, formalized on
Mathlib. The group's paper formalizations build on it.

- **API documentation:** https://sites.engineering.ucsb.edu/~jbraw/software/lean/RawLeans/docs/
- **Release:** `v0.7.1`, Lean `v4.33.1`, Mathlib `v4.33.1`
- **Axioms:** every declaration uses only Lean's three standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`); there is no `sorry`.

## Contents

| directory | |
|---|---|
| `RawLeans/Matrix` | quadratic forms, eigenvalue bounds, Euclidean and operator norms, the Moore–Penrose pseudoinverse, Schur complements, complexification |
| `RawLeans/LinearSystems` | controllability, observability, detectability and stabilizability; the Kalman decompositions; Schur stability; growth of matrix powers from the spectrum; linear-quadratic control |
| `RawLeans/Estimation` | the full-information estimation problem, arrival cost, the Kalman filter and its Riccati recursions, stability of the estimator |
| `RawLeans/Optimization` | equality-constrained quadratic minimization, Lagrangian and saddle-point characterizations, the trust-region subproblem |
| `RawLeans/Analysis` | geometric series and their convolutions |

`RawLeans.lean` imports every module.

## Using it

Require a release tag in your `lakefile.toml`:

```toml
[[require]]
name = "RawLeans"
git = "https://github.com/rawlings-group/RawLeans"
rev = "v0.7.1"
```

then `lake update RawLeans` and `import RawLeans` (or a single module, such as
`import RawLeans.LinearSystems.Detectability`). Use the same Lean toolchain
and Mathlib version as the release.

To build the library itself:

```
lake exe cache get
lake build
```

## Papers that use it

- J. B. Rawlings, T. Quah and M. A. Müller, *On asymptotic stability of the
  time-varying Kalman filter for unstabilizable linear systems: an
  optimization perspective*, CDC 2026:
  [rawlings-group/tvkf-cdc2026-lean](https://github.com/rawlings-group/tvkf-cdc2026-lean).

## License

Apache License 2.0; see `LICENSE`.
