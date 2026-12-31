module

public import MobilityMatters.Assemble.Plane.Fat
public import MobilityMatters.Survey.MutualVisibility.Goal

@[expose] public section

/-!
# Boundary and centre sight for fat robots

| Source | Lean declaration | Status |
| --- | --- | --- |
| Hub #718, Bose2020Fat §2 | `seesFat_imp_seesFatBoundary`, `boundary_sight_not_centre_sight` | PROVED (engine comparison) |
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Plane

/-- At centre distance at least two, centre sight implies boundary sight. -/
theorem seesFat_imp_seesFatBoundary {n : ℕ} {c : Config n} {i j : Fin n}
    (h : Survey.MutualVisibility.SeesFat c i j) (hsep : 2 ≤ dist (c i) (c j)) :
    SeesFatBoundary c i j :=
  seesFatBoundary_of_openSegment hsep h

/-- The converse fails even for three strictly separated fat robots. -/
theorem boundary_sight_not_centre_sight :
    ∃ c : Config 3, StrictFatConfig c ∧ SeesFatBoundary c 0 1 ∧
      ¬ Survey.MutualVisibility.SeesFat c 0 1 := by
  obtain ⟨c, hsep, hsee, x, hx, hx'⟩ := seesFatBoundary_strict
  refine ⟨c, hsep, hsee, fun h => ?_⟩
  have hmem : x ∈ openSegment ℝ (c 0) (c 1) ∩ Metric.closedBall (c 2) 1 := ⟨hx, hx'⟩
  simp only [h 2 (by decide) (by decide), Set.mem_empty_iff_false] at hmem

end MobilityMatters.Assemble.Plane
