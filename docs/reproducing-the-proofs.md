# Reproducing the proofs

The repository contains two Lean projects. The general theory uses Lean 4.19.0. The exact fair-sign rate uses a formalization of Tikhomirov's Bernoulli singularity theorem pinned to Lean 4.33.0. A second project joins that proof to the game-theoretic argument and derives the four-point rate. Each project carries its own toolchain file and dependency lock. [General theorem](../proofs/matrix-games/Extensions/RandomGameUniversality.lean) · [Fair-sign theorem](../proofs/bernoulli-tie-rates/RademacherTieRate.lean) · [Upstream source hashes](../proofs/bernoulli-tie-rates/provenance/upstream-git-blobs.json)

## Run the verifier

Install Python 3.9 or later and the Elan toolchain manager with its `lake` launcher on your path. Open a terminal in the repository root, alongside the verification script. The first full run needs internet access to obtain the pinned dependencies and mathlib caches. [Verification script](../verify.py)

```sh
python verify.py --fetch
```

Use `python verify.py` to repeat the full run with the toolchains and dependencies already available. To restrict compilation to one project, append `--project matrix-games` or `--project bernoulli-tie-rates` to either command.

To check the release files, bundled upstream sources and finite-game examples using Python alone, run

```sh
python verify.py --source-only
```

This mode checks source integrity, local links and the recorded exact-arithmetic results. The full run also verifies the pinned Lean versions, elaborates the projects, checks transitive axiom dependencies and replays project declarations in a fresh Lean environment. It compares each inventoried theorem statement with the release record. New run logs are written under `check-results/`. [Verification record](../verification/proof-verification.md) · [Finite-game checks](../review/finite_game_checks.py)

## Read the evidence

In the general project, Lean imports follow the filenames. Public declarations keep the namespace used in earlier citations. For example, the following lines display the joint limit on the original board and its exact tie event.

```lean
import FluctuationsAboutTheSymmetryCenter

#check GameUniqueness.OriginalGame.joint
#check GameUniqueness.OriginalGame.tie_probability
```

| Evidence | General theory | Fair signs and four-point laws |
| --- | --- | --- |
| Selected theorem statements as printed by Lean | [Main statements](../verification/matrix-games/selected-theorems.md) | [Main statements](../verification/bernoulli-tie-rates/selected-theorems.md) |
| Full theorem inventories, including private and generated results | [General inventory](../verification/matrix-games/theorem-statements.tsv) | [Bernoulli inventory](../verification/bernoulli-tie-rates/theorem-statements.tsv) |

The general finite-alphabet application assumes a numerical estimate of Jain, Sah and Sawhney. The application to integer laws with nonnegative characteristic function assumes the exponent-one estimate of Bourgain, Vu and Wood. Lean checks the implications with these premises in their types. The reviews examine the mathematical interpretation of the declarations and the use of the literature. [Finite-alphabet interface](../proofs/matrix-games/Extensions/FiniteAlphabetSingularityRates.lean) · [Integer-law interface](../proofs/matrix-games/Extensions/LatticeTieAndSingularityRates.lean) · [Theorem-statement review](../review/theorem-statement-review.md) · [Mathematical review](../review/mathematical-review.md) · [Literature and verifier review](../review/literature-and-verifier-review.md)

For the argument in mathematical order, follow the exposition. To find a particular source file or track its earlier name, use the index and concordance. [Mathematical argument](equilibrium-fluctuations-and-ties.md) · [Proof index](proof-index.md) · [Filename concordance](file-name-concordance.tsv) · [Repository overview](../README.md)
