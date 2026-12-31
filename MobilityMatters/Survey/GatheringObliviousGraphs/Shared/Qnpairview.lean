module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Shared helper `qnPairView`

On two occupied nodes `p, q` of `Q_d` (no multiplicity detection), the robot at `q` and the robot
at `p`, both with frame `1`, see the same view.  Used by the `HypercubeUPath3EndOutHighCOutTAQNbrR*`
files (`RStay`, `RNear`, `ROutFInBack`), which kept their local name `qnPairView` as a thin
application.  Source: [Cicerone2025Gathering] Corollary 1 p.8 (helper only, no survey claim).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnpairview

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

theorem viewNone {d k : ℕ} (c : Fin k → Fin d → Bool) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ j, c j = hframe p π z then 1 else 0 := by
  classical
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have hp : 0 < (Finset.univ.filter (fun i => c i = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega
  · have he : Finset.univ.filter (fun i => c i = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun j _ hj => h ⟨j, hj⟩)
    simp [he]

theorem pairOcc {d : ℕ} (p q x : Fin d → Bool) :
    (∃ j : Fin 2, (![p, q] : Fin 2 → Fin d → Bool) j = x) ↔ p = x ∨ q = x := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (by simpa using hj)
    · exact Or.inr (by simpa using hj)
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩

/-- On two occupied nodes both robots see the same view with frame `1`. -/
theorem qnPairView {d : ℕ} (p q : Fin d → Bool) :
    hview .none ![p, q] q 1 = hview .none ![p, q] p 1 := by
  funext z
  have hself (v : Fin d → Bool) : v = hframe v 1 z ↔ ∀ i, z i = false := by
    constructor
    · intro h i
      have hi := congrFun h i
      change v i = xor (v i) (z i) at hi
      cases hv : v i <;> cases hz : z i <;> simp [hv, hz] at hi ⊢
    · intro h
      funext i
      change v i = xor (v i) (z i)
      rw [h i]
      cases v i <;> rfl
  have hcross : p = hframe q 1 z ↔ q = hframe p 1 z := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      change p i = xor (q i) (z i) at hi
      change q i = xor (p i) (z i)
      cases hp : p i <;> cases hq : q i <;> cases hz : z i <;> simp [hp, hq, hz] at hi ⊢
    · intro h
      funext i
      have hi := congrFun h i
      change q i = xor (p i) (z i) at hi
      change p i = xor (q i) (z i)
      cases hp : p i <;> cases hq : q i <;> cases hz : z i <;> simp [hp, hq, hz] at hi ⊢
  simp only [viewNone, pairOcc, hself, hcross, or_comm]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnpairview
