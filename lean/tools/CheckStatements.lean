import Lean
import ProphetSecretary.Challenge

/- The challenge and solution give the same names to their theorems.
   Load the solution separately so that both types are available. -/
open Lean in
run_cmd do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names : Array String ← IO.ofExcept (cfg.getObjValAs? (Array String) "theorem_names")
  let solution ← importModules #[{module := `ProphetSecretary}] {}
  if solution.header.moduleNames.any (`ProphetSecretary.Challenge).isPrefixOf then
    throwError "the solution imports the challenge"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for name in names do
    let .thmInfo info ← getConstInfo name.toName
      | throwError "{name} is not a challenge theorem"
    let some (.thmInfo proof) := solution.find? name.toName
      | throwError "{name} is not a solution theorem"
    unless info.levelParams == proof.levelParams do
      throwError "universe parameters differ for {name}"
    -- Binder names can differ between the two elaborations.
    let .ok true := Kernel.isDefEq solution {} info.type proof.type
      | throwError "kernel comparison failed for {name}"
    unless info.type.eqv proof.type do
      throwError "elaborated theorem types differ for {name}"
    for dep in info.type.getUsedConstants do
      if seen.contains dep then continue
      seen := seen.insert dep
      for ax in ← collectAxioms dep do
        unless allowed.contains ax do
          throwError "the statement of {name} uses {ax} through {dep}"
  logInfo m!"Matched {names.size} elaborated theorem types and checked the axiom dependencies of {seen.toArray.size} constants."
