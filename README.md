# The Forward Burnett Conjecture in Lean 4

**Working draft.** This Lean 4.36 development is open for independent
examination. See the [guide to the results](docs/Results.md) and the
[verification record](docs/Verification.md) for the precise scope of the checks.

## Main result

Consider a sequence of smooth four-dimensional vacuum metrics converging
locally uniformly to a smooth, time-oriented Lorentzian metric, with first
derivatives uniformly bounded on compact sets. The theorem assumes no
coordinate gauge, spacetime symmetry, or bound on second derivatives.

After passing to one subsequence, a single nonnegative measure on positive
cotangent rays is concentrated on the null cone, represents the Einstein
tensor by its second moment, and satisfies Hamiltonian transport. The
limiting scalar curvature vanishes.

On each globally hyperbolic open region the theorem also gives a measure
on the punctured cotangent bundle with locally finite second moments.
Global hyperbolicity enters at this step. The formal definition uses
piecewise C¹ causal curves. The theorem treats the forward problem with
a smooth limit. The reverse construction and nonsmooth limits lie outside
its scope.

| Start here | Lean declaration |
|---|---|
| Hypotheses | [`Admissible`](AnalysisFormalization/Results/CausalTransportStatements.lean#L33) |
| Conclusion and order of quantifiers | [`ForwardKineticLimit`](AnalysisFormalization/Results/CausalTransportStatements.lean#L109) |
| Proof | [`AnalysisFormalization.CausalTransportResults.forwardKineticLimit`](AnalysisFormalization/Results/CausalTransportTheorems.lean#L38) |

## Building and checking

Use [Lean 4.36.0](lean-toolchain) and the dependencies pinned in
[`lake-manifest.json`](lake-manifest.json). From the project root, run

```sh
lake exe cache get
lake --wfail build
```

The [verification guide](docs/Verification.md) shows how to inspect the main
theorem, check its axioms, and replay the project proofs. The historical checks for the
[earlier source revision](https://github.com/Oho1e/Burnett-Conjecture-Lean/tree/470d3a975754fd4b144b605fc0724d239e897c0b)
are recorded in its [Linux run](https://github.com/Oho1e/Burnett-Conjecture-Lean/actions/runs/49190127357).
The [coordinate examples](docs/Results.md#coordinate-oscillations-and-auxiliary-tests)
were added after that run.

## AI assistance and human review

**AI assistance.** Large language models were used extensively in the Lean
formalization to write and revise proofs, develop auxiliary lemmas, diagnose
errors, review hypotheses and dependencies, and implement automated checks.

**Human review.** A project contributor reviewed the main theorem and
several key intermediate results used in its proof, checking both the
fidelity of the formal statements to the intended mathematics and the
correctness of the corresponding Lean code. The review also covered
selected revisions and additions proposed during the audit. Human review
of the Lean 4.36 formalization is not yet complete.

Independent scrutiny of the definitions, hypotheses, and conclusions is
welcome. When reporting a concern, please include the commit and the
Lean declaration involved.

## License

The code is licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
