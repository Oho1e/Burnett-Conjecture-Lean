# The Forward Burnett Conjecture in Lean 4

This Lean 4.36.0 formalization is open for independent examination.
See the [guide to the results](docs/Results.md) for the hypotheses,
conclusions and corresponding Lean declarations.

## Manuscript

Yue Ma, Fei Tao and Weidong Zhang,
[*High-frequency vacuum limits with bounded first derivatives: a variational approach to the forward Burnett conjecture*](manuscript/burnett-20-12-2026.tex).

The manuscript cites the verified Lean revision below. The TeX file includes
the bibliography and can be compiled on its own with XeLaTeX.

## Verified source revision

At [`6001a08e00b6`](https://github.com/Oho1e/Burnett-Conjecture-Lean/tree/6001a08e00b6aabfd6cc185f85d7b048ecbbee72), all 2,294 project modules
built without warnings in both the [pull request check](https://github.com/Oho1e/Burnett-Conjecture-Lean/actions/runs/50467852851)
and the [main branch check](https://github.com/Oho1e/Burnett-Conjecture-Lean/actions/runs/50473794627).
The two Linux runs and a local Windows build produced identical declaration
indices. See the [verification record](docs/Verification.md#verified-source-revision)
for the scope of kernel replay and the commands to reproduce the checks.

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
theorem, check its axioms, and replay the project proofs.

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
This code license does not cover the manuscript.
