module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# A safe three-robot run refutes solving (shared)

Documented shared entry point for the repeated private helper `safeRunFails` of the
`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and `...WOut` branches (task #5148).
The three copies differed only in the local definitions `SafeOrder`, `safeRun` and
`safeExecution` and the activation index; here they are abstract: a predicate `S` on three
consecutive positions (in activation order) whose first component forbids the first two
positions to coincide with the second and third, an activation index `act`, and an execution
`E` satisfying `S` at every round.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Saferunfails.safeRunFails_of_invariant` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Saferunfails

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- If an execution keeps a safety predicate `S` on its three consecutive positions at
every round, and `S p q r` forbids `p = q` together with `q = r`, then the rule does not
solve the three-robot instance `st`: gathering at any round would give `p = q` and
`q = r`, contradicting `S`. -/
theorem safeRunFails_of_invariant {d : ℕ} {u : HRule} (hd : 1 ≤ d)
    (st : Fin 3 → (Fin d → Bool))
    (E : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, st⟩ u)
    {S : (Fin d → Bool) → (Fin d → Bool) → (Fin d → Bool) → Prop}
    (act : ℕ → Fin 3)
    (hS : ∀ p q r, S p q r → (p = q → q ≠ r))
    (hInv : ∀ t, S (E.pos t (act t)) (E.pos t (act (t + 1))) (E.pos t (act (t + 2)))) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, st⟩ := by
  intro hs
  refine not_gathers_of_forall (pos := E.pos) (fun t hg => ?_) (hs.2 E)
  exact hS _ _ _ (hInv t) (hg (act t) (act (t + 1))) (hg (act (t + 1)) (act (t + 2)))

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Saferunfails
