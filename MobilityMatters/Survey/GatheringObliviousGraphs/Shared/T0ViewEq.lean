module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone

@[expose] public section

/-!
# Shared helper: equal occupied nodes give equal views on the hypercube

Source: factored out of three identical proofs (`t0_view_eq`, `qf_view_eq`, `cb_view_eq'`) in the
`HypercubeUPath3EndOutHighC…` files supporting [Cicerone2025Gathering] Corollary 1 p.8.

| Source | Lean name | Status |
| --- | --- | --- |
| helper: configurations with the same occupied nodes (seen through two frames) give the same view without multiplicity detection | `view_eq` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0ViewEq

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Two configurations with the same occupied nodes give the same view (no multiplicity
detection), whatever the robot's node and frame in each. -/
theorem view_eq {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (p p' : Fin d → Bool) (π π' : Equiv.Perm (Fin d))
    (h : ∀ z, (∃ r, c r = hframe p π z) ↔ (∃ r, c' r = hframe p' π' z)) :
    hview .none c p π = hview .none c' p' π' := by
  funext z
  rw [Shared.T0HviewNone.hview_none, Shared.T0HviewNone.hview_none]
  by_cases hz : ∃ r, c r = hframe p π z
  · simp only [hz, (h z).mp hz, ite_true]
  · have hz' : ¬ ∃ r, c' r = hframe p' π' z := fun h' => hz ((h z).mpr h')
    simp only [hz, hz', ite_false]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0ViewEq
