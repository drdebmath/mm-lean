module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract

@[expose] public section

/-!
# A Phase-2 layout has a corner

Shared helper of the Vaidyanathan2015Log `AnchorSight` and `RunBridge` modules
(deduplicated from their copies `corners_nonempty` / `rb_corners_nonempty`).

| source | Lean name | status |
|---|---|---|
| the corner set of a `Phase2Layout` is nonempty (diameter of the corner points is positive, `sSup ∅ = 0`) | `Phase2Layout.corners_nonempty` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- There is a corner: the diameter of the corner points is positive, and `sSup ∅ = 0`. -/
theorem Phase2Layout.corners_nonempty {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) :
    D.corners.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hd := D.diameter_pos
  rw [h, Finset.coe_empty, Set.image_empty] at hd
  unfold phase2Diameter at hd
  simp only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false,
    Real.sSup_empty, lt_self_iff_false] at hd

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
