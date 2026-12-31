module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the pairing of four rays into consecutive pairs is unique

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54 (the four still points pair
consecutively around the centre in the same way for every completion). Subtask of #1203
(`sixFamily_ratio`, pairing step).

`sixAdj c S s t`: seen from `c`, `s` and `t` are not collinear with `c` and the closed cone from `c`
spanned by `s - c` and `t - c` holds no other point of `S` (so `s, t` are consecutive around `c`
and their angle is below `π`). Proof: if the two pairings differ, the four still points form
a cycle `q1 - q2 - q3 - q4 - q1` of four such pairs. Orienting `q1, q2` counterclockwise, the
exclusions force the other three pairs to be counterclockwise too (`spu_cyc4pos`); the exclusion
of the fifth point `x` then puts all four `q_i - c` strictly on one side of the line through `c`
and `x`, where the cross product is a strict order (Grassmann-Plücker, `spu_trans`), and the
cyclic chain `q1 < q2 < q3 < q4 < q1` is impossible. The hypotheses `hray`, `hc` are not needed.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.30: the consecutive pairing of the still points is unique | `sixPair_unique` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

noncomputable section

/-- `s, t` are not collinear with `c` and the closed cone from `c` over `s, t` holds no other
point of `S`. -/
def sixAdj (c : P) (S : Finset P) (s t : P) : Prop :=
  cross (s - c) (t - c) ≠ 0 ∧ ∀ x ∈ S, x ≠ s → x ≠ t →
    ¬ (0 ≤ cross (s - c) (t - c) * cross (s - c) (x - c) ∧
      0 ≤ cross (s - c) (t - c) * cross (x - c) (t - c))

/-- `z` lies in the closed cone spanned by `p, q` (vectors from the centre). -/
def spuCone (p q z : P) : Prop := 0 ≤ cross p q * cross p z ∧ 0 ≤ cross p q * cross z q

/-- The planar cross product is antisymmetric: `cross v u = -cross u v`. -/
theorem spu_anti (u v : P) : cross v u = -cross u v := by unfold cross; ring

/-- If `z` is outside the closed cone spanned by `p, q`, it is also outside the cone spanned by `q, p` (the two cone conditions swap). -/
theorem spu_cone_symm {p q z : P} (h : ¬ spuCone p q z) : ¬ spuCone q p z := by
  intro hc; apply h
  have e1 : cross q p * cross q z = cross p q * cross z q := by unfold cross; ring
  have e2 : cross q p * cross z p = cross p q * cross p z := by unfold cross; ring
  unfold spuCone at hc ⊢; rw [e1, e2] at hc; exact ⟨hc.2, hc.1⟩

/-- If `cross p q > 0` and `z` is outside the closed cone spanned by `p, q`, then `cross p z < 0` or `cross z q < 0`. -/
theorem spu_not_cone_pos {p q z : P} (hk : 0 < cross p q) (h : ¬ spuCone p q z) :
    cross p z < 0 ∨ cross z q < 0 := by
  by_contra hc; push Not at hc; exact h ⟨mul_nonneg hk.le hc.1, mul_nonneg hk.le hc.2⟩

/-- If `cross p q < 0` and `z` is outside the closed cone spanned by `p, q`, then `0 < cross p z` or `0 < cross z q`. -/
theorem spu_not_cone_neg {p q z : P} (hk : cross p q < 0) (h : ¬ spuCone p q z) :
    0 < cross p z ∨ 0 < cross z q := by
  by_contra hc; push Not at hc
  exact h ⟨mul_nonneg_of_nonpos_of_nonpos hk.le hc.1, mul_nonneg_of_nonpos_of_nonpos hk.le hc.2⟩

/-- On one side of the line spanned by `y`, the cross product is transitive. -/
theorem spu_trans (ε : ℝ) (u v w y : P) (hu : 0 < ε * cross u y) (hv : 0 < ε * cross v y)
    (hw : 0 < ε * cross w y) (huv : 0 < cross u v) (hvw : 0 < cross v w) : 0 < cross u w := by
  have e : cross v y * cross u w = cross u y * cross v w + cross w y * cross u v := by
    unfold cross; ring
  have h : 0 < (ε * cross v y) * cross u w := by
    have : (ε * cross v y) * cross u w =
        (ε * cross u y) * cross v w + (ε * cross w y) * cross u v := by linear_combination ε * e
    rw [this]; exact add_pos (mul_pos hu hvw) (mul_pos hw huv)
  exact pos_of_mul_pos_right h hv.le

/-- Four cones of a cycle with `q1, q2` counterclockwise, each excluding the other points,
cannot all exclude `y`. -/
theorem spu_cyc4pos (p1 p2 p3 p4 y : P) (h12 : 0 < cross p1 p2) (h23 : cross p2 p3 ≠ 0)
    (h34 : cross p3 p4 ≠ 0) (h41 : cross p4 p1 ≠ 0)
    (n12_3 : ¬ spuCone p1 p2 p3) (n12_4 : ¬ spuCone p1 p2 p4) (n12_y : ¬ spuCone p1 p2 y)
    (n23_1 : ¬ spuCone p2 p3 p1) (n23_y : ¬ spuCone p2 p3 y)
    (n34_1 : ¬ spuCone p3 p4 p1) (n34_y : ¬ spuCone p3 p4 y)
    (n41_2 : ¬ spuCone p4 p1 p2) (n41_3 : ¬ spuCone p4 p1 p3) (n41_y : ¬ spuCone p4 p1 y) :
    False := by
  have a21 := spu_anti p1 p2
  have a32 := spu_anti p2 p3
  have a43 := spu_anti p3 p4
  have a14 := spu_anti p4 p1
  have a31 := spu_anti p1 p3
  have a42 := spu_anti p2 p4
  have b1 := spu_anti p1 y
  have b2 := spu_anti p2 y
  have b3 := spu_anti p3 y
  have b4 := spu_anti p4 y
  have k23 : 0 < cross p2 p3 := by
    rcases h23.lt_or_gt with h | h
    · exfalso
      rcases spu_not_cone_neg h n23_1 with h' | h' <;>
        rcases spu_not_cone_pos h12 n12_3 with h'' | h'' <;> linarith
    · exact h
  have k41 : 0 < cross p4 p1 := by
    rcases h41.lt_or_gt with h | h
    · exfalso
      rcases spu_not_cone_neg h n41_2 with h' | h' <;>
        rcases spu_not_cone_pos h12 n12_4 with h'' | h'' <;> linarith
    · exact h
  have k34 : 0 < cross p3 p4 := by
    rcases h34.lt_or_gt with h | h
    · exfalso
      rcases spu_not_cone_neg h n34_1 with h' | h' <;>
        rcases spu_not_cone_pos k41 n41_3 with h'' | h'' <;> linarith
    · exact h
  have D1 := spu_not_cone_pos h12 n12_y
  have D2 := spu_not_cone_pos k23 n23_y
  have D3 := spu_not_cone_pos k34 n34_y
  have D4 := spu_not_cone_pos k41 n41_y
  rcases lt_or_ge (cross p1 y) 0 with hy | hy
  · have e4 : cross p4 y < 0 := by rcases D4 with h | h <;> linarith
    have e3 : cross p3 y < 0 := by rcases D3 with h | h <;> linarith
    have e2 : cross p2 y < 0 := by rcases D2 with h | h <;> linarith
    have t13 := spu_trans (-1) p1 p2 p3 y (by linarith) (by linarith) (by linarith) h12 k23
    have t14 := spu_trans (-1) p1 p3 p4 y (by linarith) (by linarith) (by linarith) t13 k34
    linarith
  · have e2 : 0 < cross p2 y := by rcases D1 with h | h <;> linarith
    have e3 : 0 < cross p3 y := by rcases D2 with h | h <;> linarith
    have e4 : 0 < cross p4 y := by rcases D3 with h | h <;> linarith
    have e1 : 0 < cross p1 y := by rcases D4 with h | h <;> linarith
    have t13 := spu_trans 1 p1 p2 p3 y (by linarith) (by linarith) (by linarith) h12 k23
    have t14 := spu_trans 1 p1 p3 p4 y (by linarith) (by linarith) (by linarith) t13 k34
    linarith

/-- Four cones `p1p2`, `p2p3`, `p3p4`, `p4p1` of a cycle (all with non-zero cross product), each excluding the other cycle points and `y`, cannot exist. This removes the orientation assumption of `spu_cyc4pos` by reflecting the cycle when `cross p1 p2 < 0`. -/
theorem spu_cyc4 (p1 p2 p3 p4 y : P) (h12 : cross p1 p2 ≠ 0) (h23 : cross p2 p3 ≠ 0)
    (h34 : cross p3 p4 ≠ 0) (h41 : cross p4 p1 ≠ 0)
    (n12_3 : ¬ spuCone p1 p2 p3) (n12_4 : ¬ spuCone p1 p2 p4) (n12_y : ¬ spuCone p1 p2 y)
    (n23_1 : ¬ spuCone p2 p3 p1) (n23_4 : ¬ spuCone p2 p3 p4) (n23_y : ¬ spuCone p2 p3 y)
    (n34_1 : ¬ spuCone p3 p4 p1) (n34_2 : ¬ spuCone p3 p4 p2) (n34_y : ¬ spuCone p3 p4 y)
    (n41_2 : ¬ spuCone p4 p1 p2) (n41_3 : ¬ spuCone p4 p1 p3) (n41_y : ¬ spuCone p4 p1 y) :
    False := by
  rcases h12.lt_or_gt with h | h
  · refine spu_cyc4pos p2 p1 p4 p3 y (by rw [spu_anti]; linarith)
      (by rw [spu_anti]; exact neg_ne_zero.mpr h41) (by rw [spu_anti]; exact neg_ne_zero.mpr h34)
      (by rw [spu_anti]; exact neg_ne_zero.mpr h23)
      (spu_cone_symm n12_4) (spu_cone_symm n12_3) (spu_cone_symm n12_y)
      (spu_cone_symm n41_2) (spu_cone_symm n41_y)
      (spu_cone_symm n34_2) (spu_cone_symm n34_y)
      (spu_cone_symm n23_1) (spu_cone_symm n23_4) (spu_cone_symm n23_y)
  · exact spu_cyc4pos p1 p2 p3 p4 y h h23 h34 h41 n12_3 n12_4 n12_y n23_1 n23_y n34_1 n34_y
      n41_2 n41_3 n41_y

/-- The relation `sixAdj c S` is symmetric: `sixAdj c S s t` implies `sixAdj c S t s`. -/
theorem spu_adj_symm {c : P} {S : Finset P} {s t : P} (h : sixAdj c S s t) : sixAdj c S t s := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨by rw [spu_anti]; exact neg_ne_zero.mpr h0, fun x hx hxt hxs hc => h1 x hx hxs hxt ?_⟩
  have e1 : cross (t - c) (s - c) * cross (t - c) (x - c) =
      cross (s - c) (t - c) * cross (x - c) (t - c) := by unfold cross; ring
  have e2 : cross (t - c) (s - c) * cross (x - c) (s - c) =
      cross (s - c) (t - c) * cross (s - c) (x - c) := by unfold cross; ring
  rw [e1, e2] at hc; exact ⟨hc.2, hc.1⟩

/-- Two points related by `sixAdj c S` are distinct, since equal points have zero cross product. -/
theorem spu_ne {c : P} {S : Finset P} {s t : P} (h : sixAdj c S s t) : s ≠ t := by
  rintro rfl; exact h.1 (by unfold cross; ring)

/-- No cycle of four `sixAdj` pairs among points of `S` when a fifth point of `S` exists. -/
theorem spu_cyc {c : P} {S : Finset P} {x q1 q2 q3 q4 : P} (hx : x ∈ S) (h1 : q1 ∈ S)
    (h2 : q2 ∈ S) (h3 : q3 ∈ S) (h4 : q4 ∈ S) (d13 : q1 ≠ q3) (d24 : q2 ≠ q4) (x1 : x ≠ q1)
    (x2 : x ≠ q2) (x3 : x ≠ q3) (x4 : x ≠ q4) (a12 : sixAdj c S q1 q2) (a23 : sixAdj c S q2 q3)
    (a34 : sixAdj c S q3 q4) (a41 : sixAdj c S q4 q1) : False := by
  have d12 := spu_ne a12
  have d23 := spu_ne a23
  have d34 := spu_ne a34
  have d41 := spu_ne a41
  exact spu_cyc4 (q1 - c) (q2 - c) (q3 - c) (q4 - c) (x - c) a12.1 a23.1 a34.1 a41.1
    (a12.2 q3 h3 d13.symm d23.symm) (a12.2 q4 h4 d41 d24.symm) (a12.2 x hx x1 x2)
    (a23.2 q1 h1 d12 d13) (a23.2 q4 h4 d24.symm d34.symm) (a23.2 x hx x2 x3)
    (a34.2 q1 h1 d13 d41.symm) (a34.2 q2 h2 d23 d24) (a34.2 x hx x3 x4)
    (a41.2 q2 h2 d24 d12.symm) (a41.2 q3 h3 d34 d13.symm) (a41.2 x hx x4 x1)

/-- If the set `{a, b, c, d}` has cardinality four, then `a, b, c, d` are pairwise distinct. -/
theorem spu_four_ne {a b c d : P} (h : ({a, b, c, d} : Finset P).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h1 : a ∉ ({b, c, d} : Finset P) := fun hm => by
    rw [Finset.card_insert_of_mem hm] at h
    have := Finset.card_le_three (a := b) (b := c) (c := d); omega
  rw [Finset.card_insert_of_notMem h1] at h
  have h2 : b ∉ ({c, d} : Finset P) := fun hm => by
    rw [Finset.card_insert_of_mem hm] at h
    have := Finset.card_le_two (a := c) (b := d); omega
  rw [Finset.card_insert_of_notMem h2] at h
  have h3 : c ≠ d := fun e => by subst e; simp at h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩

-- `hray` and `hc` are part of the fixed statement but not needed by the proof.
set_option linter.unusedVariables false in
/-- Four points of `S` (no two on one ray from `c`, `c ∉ S`) with a fifth point `x ∈ S`: two
partitions of them into `sixAdj` pairs coincide. -/
theorem sixPair_unique {c : P} {S : Finset P} {x s1 s2 s3 s4 t1 t2 t3 t4 : P}
    (hray : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ¬ SameRay ℝ (y - c) (z - c)) (hc : c ∉ S)
    (hx : x ∈ S) (hxs : x ∉ ({s1, s2, s3, s4} : Finset P))
    (hsub : ({s1, s2, s3, s4} : Finset P) ⊆ S) (hcard : ({s1, s2, s3, s4} : Finset P).card = 4)
    (ht : ({t1, t2, t3, t4} : Finset P) = {s1, s2, s3, s4})
    (h12 : sixAdj c S s1 s2) (h34 : sixAdj c S s3 s4)
    (g12 : sixAdj c S t1 t2) (g34 : sixAdj c S t3 t4) :
    (({t1, t2} : Finset P) = {s1, s2} ∧ ({t3, t4} : Finset P) = {s3, s4}) ∨
      (({t1, t2} : Finset P) = {s3, s4} ∧ ({t3, t4} : Finset P) = {s1, s2}) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxs
  obtain ⟨x1, x2, x3, x4⟩ := hxs
  obtain ⟨ds12, ds13, ds14, ds23, ds24, ds34⟩ := spu_four_ne hcard
  have hs1 : s1 ∈ S := hsub (by simp)
  have hs2 : s2 ∈ S := hsub (by simp)
  have hs3 : s3 ∈ S := hsub (by simp)
  have hs4 : s4 ∈ S := hsub (by simp)
  have cycA : sixAdj c S s2 s4 → sixAdj c S s3 s1 → False := fun a b =>
    spu_cyc hx hs1 hs2 hs4 hs3 ds14 ds23 x1 x2 x4 x3 h12 a (spu_adj_symm h34) b
  have cycB : sixAdj c S s2 s3 → sixAdj c S s4 s1 → False := fun a b =>
    spu_cyc hx hs1 hs2 hs3 hs4 ds13 ds24 x1 x2 x3 x4 h12 a h34 b
  have m : ∀ t ∈ ({t1, t2, t3, t4} : Finset P), t = s1 ∨ t = s2 ∨ t = s3 ∨ t = s4 := by
    intro t ht'; rw [ht] at ht'; simpa using ht'
  have m1 := m t1 (by simp)
  have m2 := m t2 (by simp)
  have m3 := m t3 (by simp)
  have m4 := m t4 (by simp)
  obtain ⟨dt12, dt13, dt14, dt23, dt24, dt34⟩ :=
    spu_four_ne (show ({t1, t2, t3, t4} : Finset P).card = 4 by rw [ht]; exact hcard)
  clear m hsub hcard ht hray hc
  rcases m1 with rfl | rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl dt12) <;> rcases m3 with rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl dt13) <;> (try exact absurd rfl dt23) <;>
    rcases m4 with rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl dt14) <;> (try exact absurd rfl dt24) <;> (try exact absurd rfl dt34) <;>
    first
    | exact Or.inl ⟨by first | rfl | exact Finset.pair_comm _ _,
        by first | rfl | exact Finset.pair_comm _ _⟩
    | exact Or.inr ⟨by first | rfl | exact Finset.pair_comm _ _,
        by first | rfl | exact Finset.pair_comm _ _⟩
    | exact (cycA
        (by first | exact g12 | exact spu_adj_symm g12 | exact g34 | exact spu_adj_symm g34)
        (by first | exact g12 | exact spu_adj_symm g12 | exact g34 | exact spu_adj_symm g34)).elim
    | exact (cycB
        (by first | exact g12 | exact spu_adj_symm g12 | exact g34 | exact spu_adj_symm g34)
        (by first | exact g12 | exact spu_adj_symm g12 | exact g34 | exact spu_adj_symm g34)).elim

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
