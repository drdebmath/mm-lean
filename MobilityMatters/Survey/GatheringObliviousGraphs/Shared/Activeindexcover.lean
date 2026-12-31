module

public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# Cover lemma for a three-robot round-robin activation order

Source: shared helper factored out of the three `HypercubeUPath3EndOutHighCOutTAQOutRStayW{Far,In,Out}`
files (cleanup task #4888); no survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (three consecutive activations cover `Fin 3`) | `activeIndexCover_of_ne` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexcover

/-- If three consecutive activation indices `act t, act (t+1), act (t+2)` are pairwise
distinct, they cover every index of `Fin 3`. -/
theorem activeIndexCover_of_ne (act : ℕ → Fin 3) (t : ℕ)
    (h01 : act (t + 1) ≠ act t) (h02 : act (t + 2) ≠ act t)
    (h12 : act (t + 2) ≠ act (t + 1)) (j : Fin 3) :
    j = act t ∨ j = act (t + 1) ∨ j = act (t + 2) := by
  have h01 : (act (t + 1)).val ≠ (act t).val := fun h => h01 (Fin.ext h)
  have h02 : (act (t + 2)).val ≠ (act t).val := fun h => h02 (Fin.ext h)
  have h12 : (act (t + 2)).val ≠ (act (t + 1)).val := fun h => h12 (Fin.ext h)
  by_contra hn
  have hj₀ : j.val ≠ (act t).val := fun h => hn (Or.inl (Fin.ext h))
  have hj₁ : j.val ≠ (act (t + 1)).val := fun h => hn (Or.inr (Or.inl (Fin.ext h)))
  have hj₂ : j.val ≠ (act (t + 2)).val := fun h => hn (Or.inr (Or.inr (Fin.ext h)))
  have h₀ := (act t).isLt
  have h₁ := (act (t + 1)).isLt
  have h₂ := (act (t + 2)).isLt
  have hj := j.isLt
  omega

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexcover
