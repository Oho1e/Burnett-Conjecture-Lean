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

Start with the [statement](AnalysisFormalization/Results/CausalTransportStatements.lean). The
hypotheses are grouped in `Admissible`. The conclusion is
`ForwardKineticLimit`. The proof of
`AnalysisFormalization.CausalTransportResults.forwardKineticLimit`
is in [CausalTransportTheorems.lean](AnalysisFormalization/Results/CausalTransportTheorems.lean).

## Building

Use Lean 4.36.0 with the dependencies pinned in `lake-manifest.json`.
From a checkout containing `lean-toolchain`, run

```sh
lake exe cache get
lake build
```

## Verification

The Linux workflow checks the source digest and pinned dependencies. It
builds three successive groups of 732, 818 and 735 project modules. Each
transfer is checked against the upstream job digest, commit, workflow,
run, attempt and file list. The final group builds the default Lake target.

After building, these commands run the declaration inventory and kernel
replay locally with Python 3.11 or later and Lean 4.36.0.

```sh
python3 -c "import json,sys;sys.path.insert(0,'ci');import run;print(json.dumps(run.source()[0]))" > modules.json
lake env lean --threads=2 --tstack=65536 --run ci/Inventory.lean modules.json records.jsonl
lake env lean --threads=2 --tstack=65536 --run ci/Replay.lean modules.json
```

The inventory traverses every declaration record, including repeated
proofs. The allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`. The workflow records a SHA-256 digest of the universe
parameters and structural type encoding of each declaration. Kernel replay
uses the same Lean version and the locked external dependencies. It checks
redundant proofs individually and separates nine compiler-generated
implementations from logical declarations.

The result of a check applies to the precise revision tested. The scope
of the theorem is given by its definitions and hypotheses.

## License

The code is licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
