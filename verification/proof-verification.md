# Verification record

Both pinned Lean projects were rebuilt under their present names, in fresh project build directories. Their external dependencies came from the local package caches. Across the two projects, all 18 archive commit IDs matched the Lake lockfiles. All 7,265 external Lean source files for 4.19 and all 9,515 for 4.33 matched their archived contents byte for byte. Compiled external libraries were reused from cache. All first-party and bundled Bernoulli theorem modules were elaborated from source. A second build and the project-specific audits then ran through the repository verifier. The source-build logs retain Lean's linter warnings.

All 318 first-party Lean files were compared with the preceding source release after translating imports and the paths used by the audits. All 142 files retained under `upstream/` matched it byte for byte, including 138 proof sources checked against their upstream Git blob IDs. Each theorem inventory was compared, row by row, with the preceding verified release. The comparison translates the module paths, module-qualified private names and two generated names for anonymous local instances. Every printed proposition and every explicitly named public theorem matched. The preceding source archive has SHA-256 `8d8e61e245b2dc8ac7514a2b475967001fd9ad1e12f3a789a209880eef9dff8b`. [Filename concordance](../docs/file-name-concordance.tsv)

| Project | Pinned Lean version | Theorem-source modules | Kernel-replayed theorems | Transitive axiom audit |
|---|---:|---:|---:|---|
| General game theory | 4.19.0 | 304 | 3300 | Passed |
| Fair-sign and four-point laws | 4.33.0 | 146 | 3123 | Passed |

The theorem counts include private lemmas, generated theorems and public endpoints. The two projects share part of the game proof. Their counts therefore have overlapping mathematical content. The transitive audits admit only `propext`, `Classical.choice` and `Quot.sound`. Upstream Tikhomirov proof modules are included in the 4.33 audit.

The second pass imported the external library dependencies in a new Lean environment, checked that none of the local theorem-source modules was already present, and replayed the local declarations with Lean's kernel. Every inventoried theorem had to appear in the resulting kernel environment. The reported propositions are the Lean pretty-printer's output. Build, audit and replay commands all exited successfully. Dependency checks use the pinned Lean kernel and external libraries. The independent mathematical reviews address theorem interpretation and the uses of published results.

| Evidence | General game theory | Fair-sign and four-point laws |
|---|---|---|
| Fresh project build | [Build log](matrix-games/source-build.log) | [Build log](bernoulli-tie-rates/source-build.log) |
| Final configuration | [Build log](matrix-games/verification-build.log) | [Build log](bernoulli-tie-rates/verification-build.log) |
| Axiom traversal | [Audit log](matrix-games/axiom-audit.log) | [Audit log](bernoulli-tie-rates/axiom-audit.log) |
| Kernel replay | [Replay log](matrix-games/kernel-replay.log) | [Replay log](bernoulli-tie-rates/kernel-replay.log) |
| Theorem-level inventory | [Definitions of the propositions](matrix-games/theorem-statements.tsv) | [Definitions of the propositions](bernoulli-tie-rates/theorem-statements.tsv) |
| Selected endpoint types | [Read principal statements](matrix-games/selected-theorems.md) | [Read principal statements](bernoulli-tie-rates/selected-theorems.md) |

Two literature inputs remain explicit hypotheses in the relevant theorem types. See the [claim ledger](../docs/equilibrium-fluctuations-and-ties.md) and the [literature-interface review](../review/literature-and-verifier-review.md). Finite examples were also recomputed by an independent [rational-arithmetic program](../review/finite_game_checks.py).

## Two compiler-generated local names

Lean 4.19 incorporates the root module into the names it generates for two anonymous local instances of `DiscreteMeasurableSpace`. The preceding release used `GameUniqueness` as its root module. This repository uses `MatrixGames`. The replay found the same proposition in each pair. The source declarations and their proof bodies are identical.

| Source | Previous generated name (last component) | Current generated name (last component) |
| --- | --- | --- |
| [Candidate pools](../proofs/matrix-games/MatrixGames/RowDeletedCandidatePools.lean) | `instDiscreteMeasurableSpaceFinset_gameUniqueness` | `instDiscreteMeasurableSpaceFinset_matrixGames` |
| [Support labels](../proofs/matrix-games/MatrixGames/RowDeletedSupportLabels.lean) | `instDiscreteMeasurableSpaceFinsetFin_gameUniqueness` | `instDiscreteMeasurableSpaceFinsetFin_matrixGames` |
