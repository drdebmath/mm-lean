module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.SeenFirst
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-!
# hullProg (hub task #1844): extreme in the view iff extreme in the hull

Status: PROVED (`view_ext : Program.ViewExtStmt`; hub task #1921). New program (#1844), no
paper attribution. The seen robots are a subset of all robots, so a robot extreme among all is
extreme in its view. Conversely every hidden robot `c j` satisfies `c j' - c i = μ (c j - c i)`
with `c j'` seen and `μ > 0` (`SeenFirst.seen_first`); a linear functional separating `c i` from
the hull of the seen robots (Hahn-Banach, the hull of a finite set is closed) then separates it
from every robot, hence from their hull.

| source | Lean name | status |
|---|---|---|
| extreme in the view iff extreme in the hull ([DiLuna2017Mutual] sect. 2.3 p. 10; new program, #1844) | `view_ext` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.ViewExt

open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- If `x` is outside the hull of a finite set `B`, and every point `a` of `A` has a point `b` of
`B` in the same direction from `x` (`b - x = μ (a - x)`, `μ > 0`), then `x` is outside the hull
of `A`. -/
theorem not_mem_hull_of_rays {x : MobilityMatters.Plane.P} {A B : Set MobilityMatters.Plane.P}
    (hB : B.Finite) (hx : x ∉ convexHull ℝ B)
    (hray : ∀ a ∈ A, ∃ b ∈ B, ∃ μ : ℝ, 0 < μ ∧ b - x = μ • (a - x)) :
    x ∉ convexHull ℝ A := by
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ B)
    (hB.isCompact_convexHull (𝕜 := ℝ)).isClosed hx
  have hA : A ⊆ {y | f y < f x} := by
    intro a ha
    obtain ⟨b, hb, μ, hμ, hba⟩ := hray a ha
    have hfb := hfu b (subset_convexHull ℝ B hb)
    have h1 : f b - f x = μ * (f a - f x) := by
      rw [← map_sub, hba, map_smul, map_sub, smul_eq_mul]
    show f a < f x
    by_contra h
    push Not at h
    nlinarith
  intro hxA
  have := convexHull_min hA (convex_halfSpace_lt f.toLinearMap.isLinear (f x)) hxA
  exact lt_irrefl (f x) this

theorem view_ext : ViewExtStmt := by
  intro k c hc l i
  classical
  have hmem : ∀ y, y ∈ (((pts (gview c l i)).erase (c i) : Finset _) : Set MobilityMatters.Plane.P) ↔
      ∃ j, j ≠ i ∧ MobilityMatters.Plane.SeesOpaque c i j ∧ c j = y := by
    intro y
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, pts,
      gview, Finset.image_image, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_def]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hne⟩
      have hji : j ≠ i := fun h => hne (h ▸ rfl)
      exact ⟨j, hji, hj.resolve_left hji, rfl⟩
    · rintro ⟨j, hji, hs, rfl⟩
      exact ⟨⟨j, Or.inr hs, rfl⟩, fun h => hji (hc h)⟩
  unfold IsExt ExtIn
  constructor
  · intro hV
    refine not_mem_hull_of_rays (Finset.finite_toSet _) hV ?_
    rintro a ⟨j, hji, rfl⟩
    obtain ⟨j', hj'i, hs, μ, hμ0, -, hμ⟩ := SeenFirst.seen_first k c hc i j hji
    exact ⟨c j', (hmem _).2 ⟨j', hj'i, hs, rfl⟩, μ, hμ0, hμ⟩
  · intro hE hV
    apply hE
    refine convexHull_mono ?_ hV
    intro y hy
    obtain ⟨j, hji, -, rfl⟩ := (hmem y).1 hy
    exact ⟨j, hji, rfl⟩

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.ViewExt
