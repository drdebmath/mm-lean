module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import Mathlib.Analysis.Convex.Side
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Anchor

@[expose] public section

/-!
# Phase 2, round 2 (hub task #2073 split): a scout of another side stays strictly inside this side line

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `dc_inside` | PROVED (given the crossing bounds) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

theorem dc_inside {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (hcross : ∀ m, D.scout m → 0 < (D.sideEdge m).height (D.state 2 m).1 ∧
      ∀ j, (D.sideEdge m).height (p j) < 0 → ∀ X ∈ segment ℝ (D.state 2 m).1 (p j),
        (D.sideEdge m).height X = 0 → ∀ l, l ≠ m → (D.sideEdge m).height (p l) = 0 →
          2 * |(D.sideEdge m).along X - (D.sideEdge m).along (p m)| <
            |(D.sideEdge m).along (p l) - (D.sideEdge m).along (p m)|)
    (i j : Fin k) (hi : D.scout i) (hj : D.scout j) (hh : (D.sideEdge i).height (p j) < 0) :
    (D.sideEdge i).height (D.state 2 j).1 < 0 := by
  let e := D.sideEdge i
  let f := D.sideEdge j
  let q := (D.state 2 j).1
  have hs := sc_side D hj.1
  have hne : D.edgeAt i ≠ D.edgeAt j := by
    intro hij
    have heq : e = f := congrArg D.edges hij
    change e.height (p j) < 0 at hh
    rw [heq, hs.1] at hh
    exact (lt_irrefl 0) hh
  obtain ⟨c, hc, hc₀⟩ : ∃ c, f.height (p c) < 0 ∧ e.height (p c) = 0 := by
    rcases D.unique_edge (D.edgeAt i) (D.edgeAt j) hne with h | h
    · exact ⟨e.a, h, (sc_edge_a e).2⟩
    · exact ⟨e.b, h, (sc_edge_b e).2⟩
  obtain ⟨hq, hbound⟩ := hcross j hj
  change 0 < f.height q at hq
  let d := f.height q - f.height (p c)
  have hd : 0 < d := sub_pos.mpr (hc.trans hq)
  let t := f.height q / d
  have ht : 0 ≤ t := div_nonneg hq.le hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).2 (by dsimp [d]; linarith only [hc])
  let X := (1 - t) • q + t • p c
  have hsum : 1 - t + t = 1 := sub_add_cancel 1 t
  have hX : X ∈ segment ℝ q (p c) :=
    ⟨1 - t, t, sub_nonneg.mpr ht₁, ht, hsum, rfl⟩
  have hX₀ : f.height X = 0 := by
    change f.height ((1 - t) • q + t • p c) = 0
    rw [an_height_comb f q (p c) (1 - t) t hsum]
    dsimp only [t]
    field_simp [hd.ne']
    dsimp only [d]
    ring
  -- The two endpoint bounds place the crossing in the open original edge.
  have hba := hbound c hc X hX hX₀ (D.sideEdge j).a
    (fun h => hj.1 (h ▸ (D.ends (D.edgeAt j)).1)) (sc_edge_a f).2
  have hbb := hbound c hc X hX hX₀ (D.sideEdge j).b
    (fun h => hj.1 (h ▸ (D.ends (D.edgeAt j)).2)) (sc_edge_b f).2
  rw [(sc_edge_a f).1, zero_sub, abs_neg, abs_of_pos hs.2.1] at hba
  rw [(sc_edge_b f).1, abs_of_pos (sub_pos.mpr hs.2.2)] at hbb
  have hopen : X ∈ openSegment ℝ (p f.a) (p f.b) := by
    apply an_open_line' f X _ _ hX₀ (sc_edge_a f).2 (sc_edge_b f).2
    rw [(sc_edge_a f).1, (sc_edge_b f).1]
    refine Or.inl ⟨?_, ?_⟩
    · linarith only [hba, neg_abs_le (f.along X - f.along (p j)), hs.2.1]
    · linarith only [hbb, le_abs_self (f.along X - f.along (p j)), hs.2.2]
  have hXneg : e.height X < 0 := by
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
    rw [← hcomb, an_height_comb e _ _ a b hab]
    rcases D.unique_edge (D.edgeAt j) (D.edgeAt i) hne.symm with h | h
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha h)
        (mul_nonpos_of_nonneg_of_nonpos hb.le (e.supports f.b))
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha.le (e.supports f.a))
        (mul_neg_of_pos_of_neg hb h)
  change e.height ((1 - t) • q + t • p c) < 0 at hXneg
  rw [an_height_comb e q (p c) (1 - t) t hsum, hc₀, mul_zero, add_zero] at hXneg
  exact lt_of_not_ge fun h => hXneg.not_ge (mul_nonneg (sub_nonneg.mpr ht₁) h)

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
