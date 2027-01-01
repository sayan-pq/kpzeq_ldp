import Lean
import Verification.Compare

/-! Load the private parts of the compiled project modules as well as their public exports.
The independent comparison applies to the two unconditional theorems and the reductions. -/
open Lean
open KPZLDP

example : fredholmInput → lemma2_1 → wedgeExpansion → Reference.main :=
  main_of_gram_and_wedges

example : fredholmInput → lemma2_1 → wedgeExpansion → Reference.refined :=
  refined_of_gram_and_wedges

example : fredholmInput → wedgeExpansion → Reference.main :=
  main_of_fredholm_and_wedges

example : fredholmInput → wedgeExpansion → Reference.refined :=
  refined_of_fredholm_and_wedges

example : fredholmInput → Reference.main := main_of_fredholm
example : fredholmInput → Reference.refined := refined_of_fredholm

example : Reference.main := theorem1_2_checked
example : Reference.refined := theorem1_2aStar_checked

#print axioms correctionNote_checked
#print axioms theorem1_2aStar_checked
#print axioms theorem1_2_checked

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut privates : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`KPZLDP).isPrefixOf mod || (`Verification).isPrefixOf mod do continue
    modules := modules + 1
    for ci in data.constants do
      count := count + 1
      if isPrivateName ci.name then privates := privates + 1
      if ci.isTheorem then proofs := proofs + 1
      if let .axiomInfo _ := ci then throwError "Local axiom in {mod} at {ci.name}"
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Placeholder in {mod} at {ci.name}"
      let extra := (← collectAxioms ci.name).filter (!allowed.contains ·)
      unless extra.isEmpty do throwError "Forbidden axioms in {mod} at {ci.name} {extra}"
  unless privates > 0 ∧ proofs > 0 do throwError "No private declarations or proofs found"
  logInfo m!"Audited {modules} modules and {count} declarations ({proofs} theorems, {privates} private names)."
