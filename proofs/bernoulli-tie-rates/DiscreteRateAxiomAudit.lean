import RademacherTieRate
import FourPointTieAndSingularityRates
import Lean.Util.CollectAxioms

open Lean Elab Command

private def fairModule (name : Name) : Bool :=
  name == `ChallengeDeps || (`Submission).isPrefixOf name ||
  name == `DeterminantInterpolation || name == `FourPointPayoffLaw || name == `FourPointMatrixSingularity || name == `FourPointTieAndSingularityRates || name == `TieRatesFromMatrixRank || name == `RademacherMatrixSingularity || name == `RademacherTieRate

run_cmd do
  let env ← getEnv
  let target := `GameUniqueness.FourLaw.tie_root
  unless env.contains target do throwError "Missing fair-game endpoint"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := env.header.moduleNames.filter fairModule
  let sources ← System.FilePath.walkDir "upstream/Submission"
  let helpers := sources.filter (fun p => p.extension == some "lean")
  -- The extra modules include the two game endpoints, the statement definitions, the public
  -- submission, the game proof, the specialization and the final theorem.
  unless modules.size == helpers.size + 9 do
    throwError "The unified import reaches {modules.size} modules, expected {helpers.size + 9}"
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if fairModule env.header.moduleNames[idx.toNat]! then
        match info with
        | .axiomInfo val =>
          unless val.isUnsafe && name.isInternal do throwError "Additional axiom: {name}"
        | .thmInfo _ =>
          count := count + 1
          for ax in ← collectAxioms name do
            unless allowed.contains ax do throwError "Unapproved dependency of {name}: {ax}"
        | _ => pure ()
  let endpoint ← collectAxioms target
  if count == 0 then throwError "No theorem declarations were audited"
  logInfo m!"Verified {count} theorem declarations in {modules.size} project and upstream modules. Endpoint axioms: {endpoint}."

#check GameUniqueness.FairTieBase.fair_tie_root

#check GameUniqueness.FourLaw.tie_root
