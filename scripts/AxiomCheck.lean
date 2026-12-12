import Iris
import Solution

open Lean Elab Command

/- Lists every theorem declared in the project modules whose axioms are not
among `propext`, `Classical.choice`, `Quot.sound`. Prints a summary and fails
if any such theorem exists. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless ci matches .thmInfo _ do continue
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`Iris).isPrefixOf modName || modName == `Solution do continue
    checked := checked + 1
    let axs ← liftCoreM <| collectAxioms n
    let extra := axs.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do bad := bad.push (n, extra)
  logInfo m!"axiom check: {checked} theorems checked, {bad.size} with disallowed axioms"
  for (n, extra) in bad do
    logInfo m!"  {n}: {extra}"
  unless bad.isEmpty do
    throwError "axiom check failed"

-- The Prove2.me goal theorem (Theorem thm:main) and its converse, for the log.
#print axioms Iris.PVersusNP.p_eq_np_of_complete_search
#print axioms Iris.PVersusNP.complete_search_iff_p_eq_np
#print axioms Iris.Public.forbidden_iff_sat
