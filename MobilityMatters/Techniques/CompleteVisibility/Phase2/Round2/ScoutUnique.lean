module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import Mathlib.Analysis.Convex.Side
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Anchor

@[expose] public section

/-!
# Phase 2, round 2 (hub task #2073 split): at most one other round-2 scout lies on the observer side of the side line

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `dc_scout_unique` | PROVED (CONDITIONAL: `hcross`, `hinside`) |
| (helper) colour 2 in round 2 is a scout | `su_scout_of_colour` | PROVED |
| (helper) a point of height 0 lies on the side line | `su_mem_line` | PROVED |
| (helper) strictly on the positive side of the line | `su_height_pos` | PROVED |
| (helper) one side robot sees a given endpoint first | `su_one_sees` | PROVED |

The proof: a robot of colour 2 is a scout; a scout strictly on `q i`'s side of the line `L`
of `i`'s edge has height `0` on that edge (`hinside` rules out height `< 0`), so it belongs to
the same edge (`an_edgeAt`). Every scout of that edge sees an endpoint of it with no robot in
between; two side robots seeing the same endpoint coincide (the nearer blocks the farther).
So `i`, `j`, `j'` see endpoints among the two, and `j ≠ j'` would make two of the three
pairwise distinct robots see the same endpoint.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- Colour `2` in round 2 means scout. -/
theorem su_scout_of_colour {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (m : Fin k)
    (h : (D.state 2 m).2 = 2) : D.scout m := by
  by_contra hs
  by_cases hc : m ∈ D.corners <;> simp [Phase2Layout.state, hc, hs] at h

/-- A point of height `0` lies on the line of the edge. -/
theorem su_mem_line {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) (hz : e.height z = 0) :
    z ∈ line[ℝ, p e.a, p e.b] := by
  have hz' := an_on_line e z hz
  have hL := e.length_pos
  have : z = AffineMap.lineMap (p e.a) (p e.b) (e.along z / e.length) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, e.stop, add_sub_cancel_left,
      smul_smul, div_mul_cancel₀ _ hL.ne', add_comm]
    exact hz'
  rw [this]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- A point strictly on the same side of the line as a point of positive height has
positive height. -/
theorem su_height_pos {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (x y : P)
    (hx : 0 < e.height x) (hs : line[ℝ, p e.a, p e.b].SSameSide x y) : 0 < e.height y := by
  by_contra hy
  rw [not_lt] at hy
  rcases hy.lt_or_eq with hy | hy
  · set t := e.height x / (e.height x - e.height y) with ht
    have hd : 0 < e.height x - e.height y := by linarith
    have ht0 : 0 ≤ t := div_nonneg hx.le hd.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hd]; linarith
    have hw : Wbtw ℝ x (AffineMap.lineMap x y t) y := ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hz : e.height (AffineMap.lineMap x y t) = 0 := by
      rw [AffineMap.lineMap_apply_module, an_height_comb e x y (1 - t) t (by ring)]
      rw [ht]
      field_simp
      ring
    have hopp := hw.wOppSide₁₃ (su_mem_line e _ hz)
    rcases AffineSubspace.wSameSide_and_wOppSide_iff.1 ⟨hs.1, hopp⟩ with h | h
    · exact hs.2.1 h
    · exact hs.2.2 h
  · exact hs.2.2 (su_mem_line e y hy)

/-- Two side robots of an edge that both see the same endpoint of the edge coincide. -/
theorem su_one_sees {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (hp : Function.Injective p)
    {m1 m2 c : Fin k}
    (h1 : e.height (p m1) = 0) (h1a : 0 < e.along (p m1)) (h1b : e.along (p m1) < e.length)
    (h2 : e.height (p m2) = 0) (h2a : 0 < e.along (p m2)) (h2b : e.along (p m2) < e.length)
    (hc : c = e.a ∨ c = e.b) (hm1c : m1 ≠ c) (hm2c : m2 ≠ c)
    (s1 : SeesOpaque p m1 c) (s2 : SeesOpaque p m2 c) : m1 = m2 := by
  by_contra hne
  have hca : e.height (p c) = 0 ∧ (e.along (p c) = 0 ∨ e.along (p c) = e.length) := by
    rcases hc with rfl | rfl
    · exact ⟨(sc_edge_a e).2, Or.inl (sc_edge_a e).1⟩
    · exact ⟨(sc_edge_b e).2, Or.inr (sc_edge_b e).1⟩
  have hx : e.along (p m1) ≠ e.along (p m2) := by
    intro h
    apply hne
    apply hp
    rw [an_on_line e _ h1, an_on_line e _ h2, h]
  rcases lt_or_gt_of_ne hx with hlt | hlt <;> rcases hca.2 with h0 | h0
  · exact s2 m1 hne hm1c
      (an_open_line' e (p m1) (p m2) (p c) h1 h2 hca.1 (Or.inr ⟨by linarith, hlt⟩))
  · exact s1 m2 (Ne.symm hne) hm2c
      (an_open_line' e (p m2) (p m1) (p c) h2 h1 hca.1 (Or.inl ⟨hlt, by linarith⟩))
  · exact s1 m2 (Ne.symm hne) hm2c
      (an_open_line' e (p m2) (p m1) (p c) h2 h1 hca.1 (Or.inr ⟨by linarith, hlt⟩))
  · exact s2 m1 hne hm1c
      (an_open_line' e (p m1) (p m2) (p c) h1 h2 hca.1 (Or.inl ⟨hlt, by linarith⟩))

/-- A scout of the edge `E` sees an endpoint of `E`. -/
theorem su_scout_end {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {m : Fin k} (hm : D.scout m) :
    ∃ c, (c = (D.sideEdge m).a ∨ c = (D.sideEdge m).b) ∧ m ≠ c ∧ SeesOpaque p m c := by
  obtain ⟨-, c, hcC, hne, hh, hsee⟩ := hm
  exact ⟨c, (D.corner_on_edge (D.edgeAt m) c hcC).1 hh, hne, hsee⟩

theorem dc_scout_unique {k : ℕ} {p : Fin k → P} (D : Phase2Layout p)
    (hcross : ∀ m, D.scout m → 0 < (D.sideEdge m).height (D.state 2 m).1 ∧
      ∀ j, (D.sideEdge m).height (p j) < 0 → ∀ X ∈ segment ℝ (D.state 2 m).1 (p j),
        (D.sideEdge m).height X = 0 → ∀ l, l ≠ m → (D.sideEdge m).height (p l) = 0 →
          2 * |(D.sideEdge m).along X - (D.sideEdge m).along (p m)| <
            |(D.sideEdge m).along (p l) - (D.sideEdge m).along (p m)|)
    (hinside : ∀ m m', D.scout m → D.scout m' → (D.sideEdge m).height (p m') < 0 →
      (D.sideEdge m).height (D.state 2 m').1 < 0)
    (i : Fin k) (hi : D.scout i) (j j' : Fin k) (hj : j ≠ i) (hj' : j' ≠ i)
    (hc : (D.state 2 j).2 = 2) (hc' : (D.state 2 j').2 = 2)
    (hs : line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b].SSameSide (D.state 2 i).1 (D.state 2 j).1)
    (hs' : line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b].SSameSide (D.state 2 i).1
      (D.state 2 j').1) :
    j = j' := by
  have hp : Function.Injective p := D.boundary.1.1.1
  have hqi := (hcross i hi).1
  -- a colour-2 robot on `q i`'s side is a scout of `i`'s edge
  have hsame : ∀ m, (D.state 2 m).2 = 2 →
      line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b].SSameSide (D.state 2 i).1 (D.state 2 m).1 →
      D.scout m ∧ D.sideEdge m = D.sideEdge i := by
    intro m hcm hsm
    have hm := su_scout_of_colour D m hcm
    have hpos := su_height_pos (D.sideEdge i) _ _ hqi hsm
    have h0 : (D.sideEdge i).height (p m) = 0 := by
      rcases ((D.sideEdge i).supports m).lt_or_eq with h | h
      · exact absurd (hinside i m hi hm h) (not_lt.2 hpos.le)
      · exact h
    exact ⟨hm, an_sideEdge_eq D (an_edgeAt D (D.edgeAt i) m hm.1 h0)⟩
  obtain ⟨hjS, hjE⟩ := hsame j hc hs
  obtain ⟨hj'S, hj'E⟩ := hsame j' hc' hs'
  -- the facts of a scout of `i`'s edge
  have hfacts : ∀ m, D.scout m → D.sideEdge m = D.sideEdge i →
      (D.sideEdge i).height (p m) = 0 ∧ 0 < (D.sideEdge i).along (p m) ∧
        (D.sideEdge i).along (p m) < (D.sideEdge i).length ∧
        ∃ c, (c = (D.sideEdge i).a ∨ c = (D.sideEdge i).b) ∧ m ≠ c ∧ SeesOpaque p m c := by
    intro m hm hE
    have h := sc_side D hm.1
    have h' := su_scout_end D hm
    rw [hE] at h h'
    exact ⟨h.1, h.2.1, h.2.2, h'⟩
  obtain ⟨hi0, hia, hib, ci, hci, hic, hsi⟩ := hfacts i hi rfl
  obtain ⟨hj0, hja, hjb, cj, hcj, hjc, hsj⟩ := hfacts j hjS hjE
  obtain ⟨hj'0, hj'a, hj'b, cj', hcj', hj'c, hsj'⟩ := hfacts j' hj'S hj'E
  by_contra hjj
  rcases hci with rfl | rfl <;> rcases hcj with rfl | rfl <;> rcases hcj' with h | h <;>
    subst h <;>
    first
    | exact hjj (su_one_sees _ hp hj0 hja hjb hj'0 hj'a hj'b (by tauto) hjc hj'c hsj hsj')
    | exact hj (su_one_sees _ hp hj0 hja hjb hi0 hia hib (by tauto) hjc hic hsj hsi)
    | exact hj' (su_one_sees _ hp hj'0 hj'a hj'b hi0 hia hib (by tauto) hj'c hic hsj' hsi)

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
