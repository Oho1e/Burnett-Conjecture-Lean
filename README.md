# The Forward Burnett Conjecture in Lean 4

This project formalizes the forward high-frequency limit problem for
four-dimensional vacuum metrics. The metrics converge locally uniformly to
a smooth time-oriented Lorentzian metric and their first derivatives are
locally uniformly bounded. No coordinate gauge, spacetime symmetry, or
second-derivative scale bound is assumed.

The main theorem gives one nonnegative measure on the bundle of positive
cotangent rays. It is concentrated on the null cone, represents the
Einstein tensor by its second moment, and satisfies Hamiltonian transport.
On each globally hyperbolic open region the theorem also gives a
full-momentum realization with locally finite second moments.

## Reading the formalization

On a revision containing the sources, start with
`AnalysisFormalization/Results/CausalTransportStatements.lean`. The
hypotheses are grouped in `Admissible`. The conclusion is
`ForwardKineticLimit`. The proof of
`AnalysisFormalization.CausalTransportResults.forwardKineticLimit`
is in `AnalysisFormalization/Results/CausalTransportTheorems.lean`.

## Building

Use Lean 4.36.0 with the dependencies pinned in `lake-manifest.json`.
From a checkout containing `lean-toolchain`, run

```sh
lake exe cache get
lake build
```

An initial checkout without `lean-toolchain` contains only the project
description and build infrastructure. Refer to the checks on the exact
source revision for verification results.

## License

The code is licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
