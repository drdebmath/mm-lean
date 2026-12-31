module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Shared.SeenFirstCommon

@[expose] public section

/-!
# hullProg (hub task #1844): a half-plane holds the view iff it holds all robots

Status: PROVED (`view_side : Program.ViewSideStmt`; hub task #1922). Every robot `j ≠ i` is seen
or hidden behind a seen robot `j'` with `c j' - c i = μ • (c j - c i)`, `0 < μ ≤ 1` (the nearest
robot on the segment `(c i, c j]`, as in `Hull/SeenFirst.lean`, restated here as the helper
`seen_first'`), so the sign of `⟪c j - c i, n⟫` is that of `⟪c j' - c i, n⟫`.

| source | Lean name | status |
|---|---|---|
| a closed half-plane through the robot holds its view iff it holds all robots (new program, #1844) | `view_side` | PROVED |
| every robot is seen or hidden behind a seen robot (helper copy of `SeenFirst.seen_first`) | `seen_first'` | PROVED (thin application of `Shared.seen_first_common`, #6761) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.ViewSide

open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- A point of the open segment from `x` to `y` is `x + b • (y - x)` with `0 < b < 1`. -/
theorem openSegment_sub' {x y z : MobilityMatters.Plane.P} (h : z ∈ openSegment ℝ x y) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ z - x = b • (y - x) :=
  MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common h

/-- Every robot is seen, or hidden behind a seen robot in the same direction. -/
theorem seen_first' : SeenFirstStmt :=
  MobilityMatters.Survey.MutualVisibility.Shared.seen_first_common

/-- A seen robot's point is a point of the view. -/
theorem mem_pts_gview {k : ℕ} (c : MobilityMatters.Plane.Config k) (l : Fin k → Fin 2)
    (i j : Fin k) (h : j = i ∨ MobilityMatters.Plane.SeesOpaque c i j) :
    c j ∈ pts (gview c l i) := by
  classical
  unfold pts gview
  rw [Finset.image_image]
  exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem view_side : ViewSideStmt := by
  intro k c hc l i n
  classical
  constructor
  · intro h j
    by_cases hji : j = i
    · rw [hji, sub_self, inner_zero_left]
    · obtain ⟨j', -, hs, μ, hμ0, -, hμ⟩ := seen_first' k c hc i j hji
      have h1 := h (c j') (mem_pts_gview c l i j' (Or.inr hs))
      rw [hμ, real_inner_smul_left] at h1
      by_contra hneg
      have : 0 < μ * inner ℝ (c j - c i) n := mul_pos hμ0 (not_le.1 hneg)
      linarith
  · intro h x hx
    unfold pts gview at hx
    rw [Finset.image_image, Finset.mem_image] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact h j

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.ViewSide
