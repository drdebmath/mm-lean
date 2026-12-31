module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log.Program
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Support
public import MobilityMatters.Survey.MutualVisibility.Shared.CornersNonempty

@[expose] public section

/-!
# A parked anchor sees a robot of another colour

Stub of hub task #1741 (split).  Status: STATED ONLY until proved.

Before the finish round of Phase 2 (`Phase2Layout.state 4`, hub task #1886) every anchor (colour 3) sees a robot that is not
an anchor.  In the 12-colour program of `Program.lean` this keeps a parked anchor (colour 0) from reading its colour as the
start colour.

Hub task #4002: proved here (status table below).

Proof: take a corner `c` (there is one, since the diameter of the corner points is positive); the robot `l` nearest
to the anchor `i` on the segment from `i` to `c` is in sight (`exists_sees_on_segment`).  If `l` were an anchor, then
`i`, `l`, `c` stand at their final (state-5) points with `l` on the segment between the other two, against the strict
convex position of the final points (`phase2_strict`).

| source | Lean name | status |
|---|---|---|
| construction of [Sharma2016Complete] pp. 339–342 as transcribed in #1886: every anchor sees a non-anchor before the finish round | `anchor_sight` (`Program.AnchorSightStmt`) | PROVED |
| the positions of `Phase2Layout.state 4` are distinct | `state4_injective` | PROVED |
| a robot of colour 3 in state 4 is a non-corner at its arc point | `colour3_arc` | PROVED |
| the corner set is nonempty | `corners_nonempty` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.AnchorSight

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The positions of the configuration before the finish round are distinct. -/
theorem state4_injective {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) :
    Function.Injective (fun i => (D.state 4 i).1) := by
  classical
  have hf : (fun i => (D.state 4 i).1) =
      fun i => if D.scout i ∨ D.anchor i then D.arcPoint i else p i := by
    funext i
    by_cases hc : i ∈ D.corners <;> by_cases hs : D.scout i <;> by_cases ha : D.anchor i <;>
      simp [Phase2Layout.state, hc, hs, ha]
    · exact (hs.1 hc).elim
    · exact (hs.1 hc).elim
    · exact (ha.1 hc).elim
  rw [hf]
  exact Program.mix_injective D (fun i => D.scout i ∨ D.anchor i)
    (fun i h => h.elim (fun hs => hs.1) (fun ha => ha.1))

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- A robot of colour 3 before the finish round is not a corner and stands at its arc point. -/
theorem colour3_arc {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (l : Fin k)
    (hl : (D.state 4 l).2 = 3) : l ∉ D.corners ∧ (D.state 4 l).1 = D.arcPoint l := by
  classical
  by_cases hc : l ∈ D.corners
  · simp [Phase2Layout.state, hc] at hl
  · by_cases hs : D.scout l
    · simp [Phase2Layout.state, hc, hs] at hl
    · by_cases ha : D.anchor l
      · exact ⟨hc, by simp [Phase2Layout.state, hc, hs, ha]⟩
      · simp [Phase2Layout.state, hc, hs, ha] at hl

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- There is a corner: the diameter of the corner points is positive, and `sSup ∅ = 0`. -/
theorem corners_nonempty {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) : D.corners.Nonempty :=
  D.corners_nonempty

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The proof of `Program.AnchorSightStmt`. -/
theorem anchor_sight_aux : Program.AnchorSightStmt := by
  classical
  intro k p D i hi
  obtain ⟨c, hc⟩ := corners_nonempty D
  have hi' := colour3_arc D i hi
  have hci : c ≠ i := fun h => hi'.1 (h ▸ hc)
  obtain ⟨l, hli, hsees, hseg⟩ :=
    exists_sees_on_segment (fun l => (D.state 4 l).1) (state4_injective D) i c hci.symm
  by_cases hl3 : (D.state 4 l).2 = 3
  · exfalso
    have hl' := colour3_arc D l hl3
    have hlc : l ≠ c := fun h => hl'.1 (h ▸ hc)
    have h5 : ∀ x, x ∉ D.corners → (D.state 5 x).1 = D.arcPoint x := fun x hx => by
      simp [Phase2Layout.state, hx]
    have hc5 : (D.state 5 c).1 = p c := by simp [Phase2Layout.state, hc]
    have hc4 : (D.state 4 c).1 = p c := by simp [Phase2Layout.state, hc]
    have hmem : (D.state 5 l).1 ∈ convexHull ℝ ((fun x => (D.state 5 x).1) '' {i, c}) := by
      rw [Set.image_pair, convexHull_pair, h5 l hl'.1, h5 i hi'.1, hc5, ← hl'.2, ← hi'.2, ← hc4]
      exact hseg
    have hin := phase2_strict D _ _ hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hin
    rcases hin with h | h
    · exact hli h
    · exact hlc h
  · exact ⟨l, hli, hl3, hsees⟩

/-- **A parked anchor sees a robot of another colour** (`Program.AnchorSightStmt`). -/
theorem anchor_sight : Program.AnchorSightStmt := by
  exact anchor_sight_aux

end MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.AnchorSight
