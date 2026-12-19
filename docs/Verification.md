# How to check the formalization

[Project overview](../README.md) · [Guide to the results](Results.md)

## Verified source revision

The [pull request run](https://github.com/Oho1e/Burnett-Conjecture-Lean/actions/runs/50467852851)
and the [main branch run](https://github.com/Oho1e/Burnett-Conjecture-Lean/actions/runs/50473794627)
checked the same Git tree as [commit `6001a08e00b6`](https://github.com/Oho1e/Burnett-Conjecture-Lean/tree/6001a08e00b6aabfd6cc185f85d7b048ecbbee72).
To reproduce these checks in a separate checkout, start with

```sh
git clone --no-tags https://github.com/Oho1e/Burnett-Conjecture-Lean.git
cd Burnett-Conjecture-Lean
git checkout --detach 6001a08e00b6aabfd6cc185f85d7b048ecbbee72
```

| Check | Result at this revision |
|---|---|
| Linux builds | 732, 818 and 744 modules per run, 2,294 in total, zero warnings |
| Declaration inventory | 28,500 records with 28,287 distinct names |
| Lean kernel replay | 28,278 logical names and 216 separate proof checks |
| Transitive axioms | `propext`, `Classical.choice`, `Quot.sound` |

The declaration index matched byte for byte across both Linux runs and
a local Windows build. Its SHA-256 is

```text
240ff991f2127998c93e8a2d2f0303a5b7056aae00c3ef30ad201061f28bc1bb
```

Replay uses Lean's own kernel. The independent checker result under
[Historical Linux checks](#historical-linux-checks) applies only to the
earlier revision specified there.

## Check the current source

Use Git, Elan, and Python 3.11 or later. Run these commands at the root
of the checkout you want to verify. The shell examples assume a POSIX
shell. A first build requires network access to fetch dependencies.

```sh
lake exe cache get
lake --wfail build
```

The toolchain is Lean 4.36.0. The [manifest](../lake-manifest.json) fixes
Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and pins
eight further dependencies. The commands below run in the project root.

## Inspect the main theorem

```sh
lake env lean --stdin <<'LEAN'
import AnalysisFormalization.Results.CausalTransportTheorems

#print AnalysisFormalization.CausalTransportResults.Admissible
#print AnalysisFormalization.CausalTransportResults.ForwardKineticLimit
#check AnalysisFormalization.CausalTransportResults.forwardKineticLimit
#print axioms AnalysisFormalization.CausalTransportResults.forwardKineticLimit
LEAN
```

The first two commands expose the hypotheses and conclusion. In the
conclusion, look for the choice of the subsequence and ray measure
before the quantifier over open regions. The last command lists the
axioms used by the proof. The expected set is `propext`,
`Classical.choice`, and `Quot.sound`.

## Check all project modules

Generate the import list, inspect declaration records, and replay the
proofs. The first command checks the source digest and module order.
The commands write `modules.json` and `records.jsonl` in the checkout.
Use a fresh directory if you need to preserve existing files of those names.

```sh
python3 -c "import json,sys;sys.path.insert(0,'ci');import run;print(json.dumps(run.source()[0]))" > modules.json
lake env lean --threads=2 --tstack=65536 -DwarningAsError=true --run ci/Inventory.lean modules.json records.jsonl
lake env lean --threads=2 --tstack=65536 -DwarningAsError=true --run ci/Replay.lean modules.json
```

Check that each command exits successfully. The final lines of the two
Lean checks should respectively read

```text
PASS union of direct dependencies from all project copies and external closure
PASS kernel replay 28278 names, 216 separate proof checks
```

Each project file uses the Lean module system. The build fails on
warnings. Both checks read the public, server and private parts together,
verify visible signatures against the full records and use the private
part to access the proofs.

[Inventory.lean](../ci/Inventory.lean) reads each copy of a declaration
and follows dependencies into the imported libraries. [Replay.lean](../ci/Replay.lean)
starts with the external dependencies and rechecks project declarations
using the same Lean kernel. It checks repeated proofs separately. Nine
compiler-generated implementations are treated separately from logical
declarations. The check verifies their relation to the original definitions
and checks for references from logical declarations.

## Declaration index

The [indexing code](../ci/proofs.py) records
the module, name, declaration kind, presence of a value, a digest of the
universe parameters and type expression, and the axiom dependencies.
To regenerate that index after running the inventory, use

```sh
python3 - <<'PY'
import json
import sys
from pathlib import Path

sys.path.insert(0, "ci")
from proofs import index

modules = json.loads(Path("modules.json").read_text(encoding="utf-8"))
stats = index(Path("records.jsonl"), Path("index.jsonl"), modules)
print(stats["index"])
PY
```

Expected SHA-256 of the index for the current source

```text
240ff991f2127998c93e8a2d2f0303a5b7056aae00c3ef30ad201061f28bc1bb
```

## Historical Linux checks

These runs predate the coordinate oscillation examples. To reproduce them
in a separate checkout, use the scripts and instructions at that revision.

```sh
git clone --no-tags https://github.com/Oho1e/Burnett-Conjecture-Lean.git
cd Burnett-Conjecture-Lean
git checkout --detach 470d3a975754fd4b144b605fc0724d239e897c0b
```

The [pull request run](https://github.com/Oho1e/Burnett-Conjecture-Lean/actions/runs/49180682218)
and the [main run](https://github.com/Oho1e/Burnett-Conjecture-Lean/actions/runs/49190127357)
tested the same Git tree, `fa4f20326439e2193a675dfd3c773c89656b5e5e`.
The [workflow](../.github/workflows/verify.yml) built groups of 732, 818,
and 735 modules on Linux. Each transfer was checked against the preceding
job's digest and file list, with the run, attempt, commit, and workflow
recorded. The final group built the default Lake target.

| Check | Result for the pinned revision |
|---|---|
| Project modules | 2,285 |
| Declaration records | 28,349 records with 28,131 distinct names |
| Lean kernel replay | 28,122 logical names and 221 separate checks of repeated proofs |
| Transitive axioms | `propext`, `Classical.choice`, `Quot.sound` |

The declaration index from each Linux run matched the index from a local
Windows build byte for byte. Its SHA-256 was

```text
f4a998c33ed65f6aab94a3d6b34a82bb3b91e5b64d2a508bb450aa5ac3051135
```

An additional local check used `lake comparator` with nanoda and Lean's
default kernel. Both accepted the main theorem and its proof dependencies
exported from the Windows build. That comparison used the project's
definitions and covered the main theorem only. The commands above reproduce
the Lean checks. The external comparison was run separately.

Machine verification establishes the formal statements under the stated
hypotheses and definitions. Assessing how those definitions capture the
intended mathematics requires mathematical judgment.
