module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm

@[expose] public section

/-!
# Uniform circle formation: the radial line through the critical points of a path

| Source | Lean name | Status |
| --- | --- | --- |
| Helper (no paper statement): every point of `insert e (pathCritical S C e x)` lies on the line through the centre of `S` and `x` when `e` does | `pathCritical_line_shared` | PROVED |

The proof that every point of `insert e (pathCritical S C e x)` lies on the line
`center S + t • (x - center S)` when `e` does was copied three times in the Async
cautious-move files (`cautiousSeg_pathCritical_line` in `AsyncCircleCautiousSegments`,
`pcSeg_pathCritical_line` in `AsyncCirclePhaseCautious`, `icvSeg_pathCritical_line` in
`AsyncPreRegularIntercept`; cleanup task #5001). This module holds the single proof; those
names remain as thin applications. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

open Classical in
/-- If `e` lies on the line through the centre of `S` and `x`, every point of `insert e (pathCritical S C e x)` does too. -/
theorem pathCritical_line_shared {S C : Finset P} {e x q : P}
    (he : ∃ k : ℝ, e = center S + k • (x - center S))
    (hq : q ∈ insert e (pathCritical S C e x)) :
    ∃ t : ℝ, q = center S + t • (x - center S) := by
  rcases Finset.mem_insert.mp hq with h | h
  · rw [h]; exact he
  unfold pathCritical at h
  simp only at h
  have hray : ∀ p ∈ (insert e (C ∪ C.image fun q => center S +
      (dist q (center S) / dist x (center S)) • (x - center S))).filter
        (OnRay (center S) x), ∃ t : ℝ, p = center S + t • (x - center S) := by
    intro p hp
    obtain ⟨t, -, ht⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨t, ht⟩
  rcases Finset.mem_union.mp h with h | h
  · exact hray q h
  · obtain ⟨p1, hp1, p2, hp2, rfl⟩ := Finset.mem_image₂.mp h
    obtain ⟨t1, rfl⟩ := hray p1 hp1
    obtain ⟨t2, rfl⟩ := hray p2 hp2
    refine ⟨(t1 + t2) / 2, ?_⟩
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
