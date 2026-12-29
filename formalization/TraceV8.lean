import Concentric4D
import Lean.Util.CollectAxioms
open Lean

/-! Trace direct references from declaration types and bodies, including private
proofs. Collect the union of their transitive axioms with a shared visited set. -/
set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  let mut names : Array Name := #[]
  let localName := fun (n : Name) =>
    let s := (privateToUserName? n).getD n
    (`Concentric4D).isPrefixOf s || (`ReviewV8).isPrefixOf s
  for (n, ci) in env.constants do
    unless localName n do continue
    if ci.isTheorem then names := names.push n
    let ty := ci.type.getUsedConstants.filter localName
    let vs := (ci.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.filter localName) |>.getD #[]
    let kind := if ci.isTheorem then "proof" else "other"
    logInfo m!"EDGE|{n}|{kind}|{String.intercalate "," (ty.toList.map toString)}|{String.intercalate "," (vs.toList.map toString)}"
  let (_,state) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  logInfo m!"ROOTS|{names.size}"
  logInfo m!"AXIOMS|{state.axioms.toList}"
  for n in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do
      throwError "Unexpected axiom: {n}"
