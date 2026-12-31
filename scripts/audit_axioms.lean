import MobilityMatters

/-! Axiom audit of the whole library: every theorem in the `MobilityMatters` namespace
may use only `propext`, `Classical.choice` and `Quot.sound` (so no `sorryAx`, no
`native_decide`).  Run after `lake build MobilityMatters`:
`lake env lean scripts/audit_axioms.lean` (about 5 s). -/
open Lean Elab Command

elab "#audit_sorry" : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc nm ci =>
    if (`MobilityMatters).isPrefixOf nm && ci matches .thmInfo _ then acc.push nm else acc
  let mut bad : Array Name := #[]
  for nm in names do
    let axs ← collectAxioms nm
    if axs.any (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound) then bad := bad.push nm
  logInfo m!"checked {names.size} theorems; non-standard axioms: {bad.size}\n{bad.toList.take 40}"

#audit_sorry
