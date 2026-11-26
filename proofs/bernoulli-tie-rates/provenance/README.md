# Sources of the Bernoulli matrix proof

The fair-sign and four-point theorems use the formalization of Tikhomirov's Bernoulli matrix singularity theorem at revision `896822d055dbaee35de1ca04cf46c2bf203000c9`. The verifier checks all 138 bundled `Submission` proof files against their Git blob IDs. [Upstream revision](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9/annals_random_bernoulli_matrices) · [Git blob IDs](upstream-git-blobs.json) · [License](../upstream/LICENSE) · [Notices](../upstream/NOTICE)

The game-theoretic reduction was ported from the general proof project to the Lean version used by the Bernoulli proof. Its `Extracted from GameUniqueness.…` comments and the three records below use the module names from the original port. To locate such a source today, look up `lean419/GameUniqueness/<module>.lean` in the repository concordance and follow the corresponding `MatrixGames` path. Of the 1,902 archived line references across 19 modules, 1,893 match the current general sources verbatim. Six differ in whitespace, two in typeclass elaboration, and one in an `open` command. All nine differences were already present in the previous verified release. [Ported game proof](../TieRatesFromMatrixRank.lean) · [Filename concordance](../../../docs/file-name-concordance.tsv)

- [Module line ranges](original-game-module-lines.tsv)
- [Line-by-line correspondence](original-game-source-lines.tsv)
- [Original port diff](original-game-port.diff)
