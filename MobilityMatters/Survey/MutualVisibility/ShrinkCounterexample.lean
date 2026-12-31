module

public import MobilityMatters.Theorems.MutualVisibilityShrink
public import MobilityMatters.Survey.MutualVisibility.Goal

@[expose] public section

/-!
# `Shrink` collides: the counterexample read in the real plane

Moved verbatim from `Theorems/MutualVisibilityShrink.lean` (hub task 4642, 17 Dec 2026), because a
file of `Theorems/` does not import a family.

| source | Lean name | status |
|---|---|---|
| [DiLuna2017Mutual], counterexample of `Shrink`, read in the real plane | `not_goalTerminating_plane` | PROVED |
-/

namespace MobilityMatters.Theorems.MutualVisibilityShrink

/-- The rational number `q`, seen as a real number. -/
noncomputable def Q.toReal (q : Q) : ℝ := (q.num : ℝ) / q.den

/-- The point `p` of the rational plane, seen in the real plane of
`MobilityMatters.Plane`. -/
noncomputable def toPlane (p : QPt) : Plane.P := !₂[p.1.toReal, p.2.toReal]

/-- The counterexample, read in the **real** plane, is not a solution of the goal of the
family `mutual-visibility`: the goal with termination requires the four robots to end in
four distinct positions, and two of them share one. -/
theorem not_goalTerminating_plane (occ : Occlusion) (tie : TieRule) :
    ¬ Survey.MutualVisibility.GoalTerminating
        (fun t i => toPlane (conf occ tie t i).pos) := by
  intro h
  obtain ⟨hinj, -⟩ := h
  have h1 : toPlane (conf occ tie 2 0).pos = toPlane (conf occ tie 2 3).pos := by
    rw [(collision occ tie).1]
  exact absurd ((hinj 2) h1) (by decide)

#print axioms MobilityMatters.Theorems.MutualVisibilityShrink.not_goalTerminating_plane

end MobilityMatters.Theorems.MutualVisibilityShrink
