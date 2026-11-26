import FiniteAlphabetSingularityRates
import SingularityUnderTruncation
import LatticeTruncationCardinality
import FourierBoundsUnderTruncation
import LatticeFourierInversion
import FiniteComparatorMeasures
import LatticeTieAndSingularityRates
import SignedGeometricPayoffs
import FluctuationsAboutTheSymmetryCenter
import SignedGeometricAtomTail
import LatticeRateExamples
import RandomConstraintExamples
import LatticeParseval
import FourierComparisonGap
import MatrixGames
import RandomConstraintLemmas
import MarkedPoissonCounts
import SmallAtomSingularityBound
import SmallAtomEntropyBounds
import SmallAtomRateCriterion
import DeterminantSpecialization
import AlgebraicallyIndependentPayoffs
import CollisionMassUnderTruncation
import TieAndSingularityRateEquivalence
import RationalAtomicTieRate
import RandomGameUniversality
import Lean.Util.CollectAxioms

/-! Check every theorem from a project module, including private helpers. Walk
shared dependencies only once, and reject any axiom outside Lean's standard
classical foundations. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- A new source file must be reachable from the public import, otherwise the
  -- declaration walk below would silently miss it.
  let files ← System.FilePath.readDir "MatrixGames"
  for file in files do
    if file.path.extension == some "lean" then
      let modName := Name.str `MatrixGames (file.path.fileStem.getD "")
      unless env.header.moduleNames.contains modName do
        throwError "module missing from the unified import: {modName}"
  let research : Array Name := #[`RandomConstraintLemmas,`MarkedPoissonCounts,`SmallAtomSingularityBound,`SmallAtomEntropyBounds,`SmallAtomRateCriterion,`DeterminantSpecialization,`AlgebraicallyIndependentPayoffs,`CollisionMassUnderTruncation,`TieAndSingularityRateEquivalence,`RationalAtomicTieRate,`RandomGameUniversality,`FiniteAlphabetSingularityRates,`SingularityUnderTruncation,`LatticeTruncationCardinality,`FourierBoundsUnderTruncation,`LatticeFourierInversion,`FiniteComparatorMeasures,`LatticeTieAndSingularityRates,`SignedGeometricPayoffs,`FluctuationsAboutTheSymmetryCenter,`SignedGeometricAtomTail,`LatticeRateExamples,`RandomConstraintExamples,`LatticeParseval,`FourierComparisonGap]
  for m in research do
    unless env.header.moduleNames.contains m do throwError "missing new theorem module {m}"
  let mut names : Array Name := #[]
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if (`MatrixGames).isPrefixOf moduleName || research.contains moduleName then
        match info with
        | .axiomInfo val =>
          -- Lean emits internal unsafe specialization stubs for executable
          -- code. The kernel disallows using them to prove theorems.
          unless val.isUnsafe && name.isInternal do throwError "project axiom: {name}"
        | .thmInfo _ => names := names.push name
        | _ => pure ()
  if names.isEmpty then throwError "no project theorems found"
  let walked := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in walked.2.axioms do
    unless allowed.contains ax do throwError "unapproved axiom: {ax}"
  logInfo m!"Verified {names.size} theorem declarations (including generated and private lemmas). Axioms: {walked.2.axioms}."
