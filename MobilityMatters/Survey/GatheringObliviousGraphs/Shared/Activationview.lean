module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices

@[expose] public section

/-!
# Hypercubes, round robin: the view of the active robot in a three-robot run (shared)

Source: shared helper factored out of the three `HypercubeUPath3EndOutHighCOutTAQOutRStayW{Far,In,Out}`
files ([Cicerone2025Gathering] Corollary 1 p.8; cleanup task #4979); no survey claim.  Without
multiplicity detection the view of a robot reads occupancy only, so when three consecutive
activation indices `act t, act (t+1), act (t+2)` cover `Fin 3`, the view of the configuration
`c` equals the view of the configuration listed in activation order.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (view in activation order) | `activationView_of_cover` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activationview

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices

/-- **The view in activation order.** If the activation indices `act t, act (t+1), act (t+2)`
cover `Fin 3`, the view (no multiplicity detection) of the robot at `c (act t)` in the
configuration `c` is its view in the configuration `![c (act t), c (act (t+1)), c (act (t+2))]`. -/
theorem activationView_of_cover {d : ℕ} (act : ℕ → Fin 3) (c : Fin 3 → (Fin d → Bool))
    (t : ℕ) (π : Equiv.Perm (Fin d))
    (hcover : ∀ j : Fin 3, j = act t ∨ j = act (t + 1) ∨ j = act (t + 2)) :
    hview .none c (c (act t)) π =
      hview .none ![c (act t), c (act (t + 1)), c (act (t + 2))] (c (act t)) π := by
  funext z
  simp only [viewOccupancy]
  apply occupancyCongr
  rw [occThree]
  have he (x : Fin d → Bool) : (∃ j, c j = x) ↔
      c (act t) = x ∨ c (act (t + 1)) = x ∨ c (act (t + 2)) = x := by
    constructor
    · rintro ⟨j, hj⟩
      rcases hcover j with h | h | h
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (Or.inl (h ▸ hj))
      · exact Or.inr (Or.inr (h ▸ hj))
    · rintro (h | h | h)
      · exact ⟨act t, h⟩
      · exact ⟨act (t + 1), h⟩
      · exact ⟨act (t + 2), h⟩
  rw [he]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activationview
