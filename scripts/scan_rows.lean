/-
Lists every theorem of the compiled library whose statement is a survey row or its negation:
`POS|NEG <row> <theorem> <module> <non-standard axioms>`, one per line, tab-separated.
Run `python3 lean-hub/unbooked.py`, which compares the list with the trackers.  About 30 s; needs a
current build.  Output: the file named by `ROW_SCAN_OUT`.
-/
import MobilityMatters
import MobilityMatters.Representatives
import Lean
open Lean Meta Elab Command
partial def headName (e : Expr) : Name := e.getAppFn.constName?.getD .anonymous
run_cmd liftTermElabM do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, c) in env.constants.map₁.toList do
    if let .thmInfo t := c then
      if n.isInternal then continue
      let ty := t.type
      let (neg, b) := match ty with
        | .app (.const ``Not _) x => (true, x)
        | _ => (false, ty)
      let h := headName b
      if h == .anonymous then continue
      if h.isStr && (h.getString!.startsWith "obligation_") then
        let mod := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
        let ax ← collectAxioms n
        let bad := ax.filter (fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a))
        out := out.push s!"{if neg then "NEG" else "POS"}\t{h}\t{n}\t{mod.getD .anonymous}\t{bad.toList}"
  IO.FS.writeFile ((← IO.getEnv "ROW_SCAN_OUT").getD "/tmp/row-scan.tsv") ("\n".intercalate out.toList)
