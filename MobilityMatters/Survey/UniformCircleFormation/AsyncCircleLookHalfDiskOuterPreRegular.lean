module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupChsfCosLt
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry

@[expose] public section

/-!
# UCF ASYNC (#1272): Half-disk excludes Pre-regular

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.2.2, p. 41.

Proof (direct estimate in place of the paper's case analysis of the supporting polygon).
`|S| = n = 2m ≥ 6`. As in `AsyncPreRegularSED3`, the `m` marked edges hold disjoint pairs and
cover `S`, every point of `S` is at most `ρ cos (π / n)` along the outward normal of each marked
edge (with equality on that edge), `radius S ≤ ρ` and `ρ cos (π / n) + |o - c| / 2 ≤ radius S`.
The Half-disk principal line through `c = center S` has points `a`, `b` of `S` on `SEC` at both ends
(`chg_antipodal`). Choose the marked edge `j` whose outward normal `u` is within `π / 3` of the empty
side, so `cross v u > 0`. With `D` the common value of `⟨u, y - c⟩` on edge `j`:
* if `⟨v, u⟩ > 0` (resp. `< 0`), comparing with `a` (resp. `b`) forces both points of edge `j`
  onto the principal line at the position of `a` (resp. `b`), so they coincide;
* if `⟨v, u⟩ = 0`, then `D ≤ 0`, so `|o - c| ≥ ρ cos (π / n)` and
  `radius S ≥ (3 / 2) ρ cos (π / n) > ρ`, a contradiction.
This covers even sizes; odd sizes are not Pre-regular at all. No hypothesis on `SED/3` is used.

| Source | Lean name | Status |
| --- | --- | --- |
| Theorem 5.2.2, p. 41 | `halfDisk_outer_not_preRegular` | PROVED |

Helpers: `hdpr_prj`, `hdpr_prj_vertex`, `hdpr_prj_segment`, `hdpr_prj_le_dist`, `hdpr_prj_shift`,
`hdpr_cos_lt` (thin application of `ucf_cos_lt_cos_pi_div`; the others copy private helpers of `AsyncPreRegularSED3`),
`hdpr_select`, `hdpr_cross_sub`, `hdpr_dot_sub`, `hdpr_alpha`, `hdpr_seg`, `hdpr_poly`,
`hdpr_alg`, `hdpr_cos_ge`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The coordinate of `y - o` along the unit vector of angle `α`. -/
def hdpr_prj (o : P) (α : ℝ) (y : P) : ℝ :=
  (y.ofLp 0 - o.ofLp 0) * Real.cos α + (y.ofLp 1 - o.ofLp 1) * Real.sin α

/-- The coordinate along angle `α` of vertex `i` of the regular polygon `(o, ρ, φ, n)` is `ρ cos (φ + 2π i / n - α)`. -/
lemma hdpr_prj_vertex (o : P) (ρ φ : ℝ) (n i : ℕ) (α : ℝ) :
    hdpr_prj o α (polyVertex o ρ φ n i) = ρ * Real.cos (φ + 2 * Real.pi * i / n - α) := by
  simp [hdpr_prj, polyVertex, Real.cos_sub]; ring

/-- A point of a segment `[a, b]` has coordinate along `α` equal to a convex combination (weights `s, t ≥ 0`, `s + t = 1`) of the coordinates of `a` and `b`. -/
lemma hdpr_prj_segment {o a b y : P} {α : ℝ} (hy : y ∈ segment ℝ a b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      hdpr_prj o α y = s * hdpr_prj o α a + t * hdpr_prj o α b := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  refine ⟨s, t, hs, ht, hst, ?_⟩
  simp only [hdpr_prj, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (o.ofLp 0 * Real.cos α + o.ofLp 1 * Real.sin α) * hst

/-- The coordinate of `y - o` along any unit direction is at most the distance `dist y o`. -/
lemma hdpr_prj_le_dist (o y : P) (α : ℝ) : hdpr_prj o α y ≤ dist y o := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have := Real.sin_sq_add_cos_sq α
  unfold hdpr_prj
  nlinarith [sq_nonneg ((y.ofLp 0 - o.ofLp 0) * Real.sin α - (y.ofLp 1 - o.ofLp 1) * Real.cos α)]

/-- Changing the origin from `o` to `c` shifts the coordinate along `α` by the coordinate of `o - c` along `α`. -/
lemma hdpr_prj_shift (o c y : P) (α : ℝ) :
    hdpr_prj c α y = hdpr_prj o α y +
      ((o.ofLp 0 - c.ofLp 0) * Real.cos α + (o.ofLp 1 - c.ofLp 1) * Real.sin α) := by
  unfold hdpr_prj; ring

/-- `cos (u π / n) < cos (π / n)` for `3 ≤ |u| ≤ 2n - 3`. -/
lemma hdpr_cos_lt {n u : ℝ} (hn : 0 < n) (h1 : 3 ≤ |u|) (h2 : |u| ≤ 2 * n - 3) :
    Real.cos (u * Real.pi / n) < Real.cos (Real.pi / n) :=
  ucf_cos_lt_cos_pi_div hn h1 h2

/-- For every direction `β`, some marked edge has its outward normal within `π / 3` of `β`. -/
lemma hdpr_select {φ β : ℝ} {p m n : ℕ} (hm3 : 3 ≤ m) (hnR : (n : ℝ) = 2 * m) :
    ∃ j : ℕ, j < m ∧ 1 / 2 ≤
      Real.cos (φ + 2 * Real.pi * ((2 * j + p : ℕ) : ℝ) / n + Real.pi / n - β) := by
  have hpi := Real.pi_pos
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hn0 : (0 : ℝ) < n := by rw [hnR]; linarith
  set γ := (β - φ - (2 * p + 1) * Real.pi / n) / (4 * Real.pi / n)
  set k := round γ
  have hk := abs_sub_round γ
  have hm0 : (m : ℤ) ≠ 0 := by omega
  set q := k / m
  have hkm : 0 ≤ k % m := Int.emod_nonneg k hm0
  have hkm' : k % m < m := Int.emod_lt_of_pos k (by omega)
  have hlt : ((k % m).toNat : ℤ) < m := by rw [Int.toNat_of_nonneg hkm]; exact hkm'
  refine ⟨(k % m).toNat, by exact_mod_cast hlt, ?_⟩
  have hjZ : (((k % m).toNat : ℕ) : ℤ) = k - m * q := by
    rw [Int.toNat_of_nonneg hkm]; have := Int.emod_add_mul_ediv k m; linarith
  have hjR : (((k % m).toNat : ℕ) : ℝ) = (k : ℝ) - m * q := by exact_mod_cast hjZ
  set δ := φ + (4 * (k : ℝ) + 2 * p + 1) * Real.pi / n - β
  have hδ : δ = 4 * Real.pi / n * ((k : ℝ) - γ) := by
    simp only [δ, γ]; field_simp; ring
  have hα : φ + 2 * Real.pi * ((2 * (k % m).toNat + p : ℕ) : ℝ) / n + Real.pi / n - β
      = δ - (q : ℝ) * (2 * Real.pi) := by
    simp only [δ]; push_cast; rw [hjR, hnR]; field_simp; ring
  rw [hα, Real.cos_sub_int_mul_two_pi, ← Real.cos_abs, ← Real.cos_pi_div_three]
  have h4 : 0 < 4 * Real.pi / n := div_pos (by positivity) hn0
  have hδa : |δ| ≤ Real.pi / 3 := by
    rw [hδ, abs_mul, abs_of_pos h4, abs_sub_comm]
    have : 4 * Real.pi / n * |γ - k| ≤ 4 * Real.pi / n * (1 / 2) :=
      mul_le_mul_of_nonneg_left hk h4.le
    have : 4 * Real.pi / n * (1 / 2) ≤ Real.pi / 3 := by
      rw [hnR]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hδa

/-- The cross product with `v` is additive over differences relative to a base point `c`: `cross v (y - z) = cross v (y - c) - cross v (z - c)`. -/
lemma hdpr_cross_sub (v y z c : P) : cross v (y - z) = cross v (y - c) - cross v (z - c) := by
  simp only [cross, PiLp.sub_apply]; ring

/-- The dot product with `v` is additive over differences relative to a base point `c`: `dot v (y - z) = dot v (y - c) - dot v (z - c)`. -/
lemma hdpr_dot_sub (v y z c : P) : dot v (y - z) = dot v (y - c) - dot v (z - c) := by
  simp only [dot, PiLp.sub_apply]; ring

/-- The angle of the outward normal of marked edge `j`. -/
def hdpr_alpha (n p : ℕ) (φ : ℝ) (j : ℕ) : ℝ :=
  φ + 2 * Real.pi * ((2 * j + p : ℕ) : ℝ) / n + Real.pi / n

/-- Marked edge `j` of the polygon `(o, ρ, φ)` with `n` vertices and marking `p`. -/
def hdpr_seg (o : P) (ρ φ : ℝ) (n p j : ℕ) : Set P :=
  segment ℝ (polyVertex o ρ φ n (2 * j + p)) (polyVertex o ρ φ n (2 * j + p + 1))

/-- The marked edges: their points are extreme along their normals, and they cover `S`. -/
lemma hdpr_poly {S : Finset P} {o : P} {ρ φ : ℝ} {p m : ℕ} (hρ : 0 < ρ) (hm3 : 3 ≤ m)
    (hm : S.card = m + m)
    (hE : ∀ j : ℕ, EdgePair S o ρ φ (2 * j + p) ∧ EdgeEmpty S o ρ φ (2 * j + p + 1)) :
    (∀ j, ∀ y ∈ hdpr_seg o ρ φ S.card p j,
      hdpr_prj o (hdpr_alpha S.card p φ j) y = ρ * Real.cos (Real.pi / S.card)) ∧
    (∀ j k, j < m → k < m → j ≠ k → ∀ y ∈ hdpr_seg o ρ φ S.card p k,
      hdpr_prj o (hdpr_alpha S.card p φ j) y < ρ * Real.cos (Real.pi / S.card)) ∧
    (∀ x ∈ S, ∃ j, j < m ∧ x ∈ hdpr_seg o ρ φ S.card p j) := by
  classical
  set n := S.card with hnS
  have hpi := Real.pi_pos
  have hnR : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hn0 : (0 : ℝ) < n := by rw [hnR]; linarith
  set C1 := Real.cos (Real.pi / n) with hC1
  have hv1 : ∀ j k : ℕ, φ + 2 * Real.pi * ((2 * k + p : ℕ) : ℝ) / n - hdpr_alpha n p φ j
      = (4 * ((k : ℝ) - j) - 1) * Real.pi / n := by
    intro j k; simp only [hdpr_alpha]; push_cast; field_simp; ring
  have hv2 : ∀ j k : ℕ, φ + 2 * Real.pi * ((2 * k + p + 1 : ℕ) : ℝ) / n - hdpr_alpha n p φ j
      = (4 * ((k : ℝ) - j) + 1) * Real.pi / n := by
    intro j k; simp only [hdpr_alpha]; push_cast; field_simp; ring
  have hprj : ∀ j, ∀ y ∈ hdpr_seg o ρ φ n p j, hdpr_prj o (hdpr_alpha n p φ j) y = ρ * C1 := by
    intro j y hy
    unfold hdpr_seg at hy
    obtain ⟨s, t, -, -, hst, h⟩ := hdpr_prj_segment (o := o) (α := hdpr_alpha n p φ j) hy
    rw [h, hdpr_prj_vertex, hdpr_prj_vertex, hv1, hv2]
    have e1 : (4 * ((j : ℝ) - j) - 1) * Real.pi / n = -(Real.pi / n) := by ring
    have e2 : (4 * ((j : ℝ) - j) + 1) * Real.pi / n = Real.pi / n := by ring
    rw [e1, e2, Real.cos_neg]
    linear_combination (ρ * C1) * hst
  have hlt : ∀ j k, j < m → k < m → j ≠ k → ∀ y ∈ hdpr_seg o ρ φ n p k,
      hdpr_prj o (hdpr_alpha n p φ j) y < ρ * C1 := by
    intro j k hj hk hjk y hy
    unfold hdpr_seg at hy
    obtain ⟨s, t, hs, ht, hst, h⟩ := hdpr_prj_segment (o := o) (α := hdpr_alpha n p φ j) hy
    rw [h, hdpr_prj_vertex, hdpr_prj_vertex, hv1, hv2]
    have hjR : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    have hkR : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hb : ∀ e : ℝ, (e = 1 ∨ e = -1) →
        3 ≤ |4 * ((k : ℝ) - j) + e| ∧ |4 * ((k : ℝ) - j) + e| ≤ 2 * n - 3 := by
      intro e he
      rcases lt_or_gt_of_ne hjk with h' | h'
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h'
        rw [abs_of_pos (by rcases he with rfl | rfl <;> linarith)]
        constructor <;> rcases he with rfl | rfl <;> linarith
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h'
        rw [abs_of_neg (by rcases he with rfl | rfl <;> linarith)]
        constructor <;> rcases he with rfl | rfl <;> linarith
    obtain ⟨a1, a2⟩ := hb (-1) (Or.inr rfl)
    obtain ⟨b1, b2⟩ := hb 1 (Or.inl rfl)
    have A := hdpr_cos_lt hn0 a1 a2
    have B := hdpr_cos_lt hn0 b1 b2
    rw [← sub_eq_add_neg] at A
    have hA : ρ * Real.cos ((4 * ((k : ℝ) - j) - 1) * Real.pi / n) < ρ * C1 :=
      mul_lt_mul_of_pos_left A hρ
    have hB : ρ * Real.cos ((4 * ((k : ℝ) - j) + 1) * Real.pi / n) < ρ * C1 :=
      mul_lt_mul_of_pos_left B hρ
    set X := ρ * C1
    set a := ρ * Real.cos ((4 * ((k : ℝ) - j) - 1) * Real.pi / n)
    set b := ρ * Real.cos ((4 * ((k : ℝ) - j) + 1) * Real.pi / n)
    have hd : 0 < min (X - a) (X - b) := lt_min (by linarith) (by linarith)
    have h1 : min (X - a) (X - b) * s ≤ (X - a) * s :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hs
    have h2 : min (X - a) (X - b) * t ≤ (X - b) * t :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) ht
    have hm' : min (X - a) (X - b) * s + min (X - a) (X - b) * t = min (X - a) (X - b) := by
      rw [← mul_add, hst, mul_one]
    have hX : X * s + X * t = X := by rw [← mul_add, hst, mul_one]
    nlinarith [h1, h2, hd, hm', hX]
  refine ⟨hprj, hlt, ?_⟩
  let A : ℕ → Finset P := fun j => S.filter fun x => x ∈ hdpr_seg o ρ φ n p j
  have hAc : ∀ j, (A j).card = 2 := fun j => (hE j).1
  have hdisj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint A := by
    intro j hj k hk hjk
    simp only [Finset.coe_range, Set.mem_Iio] at hj hk
    refine Finset.disjoint_left.2 fun y hyj hyk => ?_
    have h1 := hprj j y (Finset.mem_filter.1 hyj).2
    have h2 := hlt j k hj hk hjk y (Finset.mem_filter.1 hyk).2
    linarith
  have hsub : (Finset.range m).biUnion A ⊆ S :=
    Finset.biUnion_subset.2 fun j _ => Finset.filter_subset _ _
  have hcard : ((Finset.range m).biUnion A).card = n := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun j _ => hAc j)]
    simp; omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  intro x hx
  rw [← heq] at hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
  exact ⟨j, Finset.mem_range.1 hj, (Finset.mem_filter.1 hxj).2⟩

/-- The sign argument on the edge facing the empty side, in coordinates along `v`. -/
lemma hdpr_alg {N D Pc Qc XA XB Xy cy R2 dyy : ℝ} (hN : 0 < N) (hQ : 0 < Qc) (hXA : 0 < XA)
    (hXB : XB < 0) (hNA : N * R2 = XA ^ 2) (hNB : N * R2 = XB ^ 2) (hDa : Pc * XA ≤ N * D)
    (hDb : Pc * XB ≤ N * D) (hidy : N * dyy = cy ^ 2 + Xy ^ 2) (hdist : dyy ≤ R2)
    (hcy : cy ≤ 0) (hidp : N * D = Pc * Xy + Qc * cy) :
    (0 < Pc → cy = 0 ∧ Xy = XA) ∧ (Pc < 0 → cy = 0 ∧ Xy = XB) ∧ (Pc = 0 → D ≤ 0) := by
  have hq : Qc * cy ≤ 0 := by nlinarith
  have hNd : N * dyy ≤ N * R2 := mul_le_mul_of_nonneg_left hdist hN.le
  have hXy : Xy ^ 2 ≤ XA ^ 2 := by nlinarith [sq_nonneg cy]
  have hXy' : Xy ^ 2 ≤ XB ^ 2 := by nlinarith [sq_nonneg cy]
  refine ⟨fun hP => ?_, fun hP => ?_, fun hP => ?_⟩
  · have e1 : Pc * XA ≤ Pc * Xy := by linarith
    have e2 : XA ≤ Xy := le_of_mul_le_mul_left e1 hP
    have e3 : Xy ≤ XA := by nlinarith
    have e4 : Xy = XA := le_antisymm e3 e2
    have e5 : Qc * cy = 0 := by rw [e4] at hidp; linarith
    exact ⟨(mul_eq_zero.1 e5).resolve_left hQ.ne', e4⟩
  · have e1 : Pc * XB ≤ Pc * Xy := by linarith
    have e2 : Xy ≤ XB := by nlinarith
    have e3 : XB ≤ Xy := by nlinarith
    have e4 : Xy = XB := le_antisymm e2 e3
    have e5 : Qc * cy = 0 := by rw [e4] at hidp; linarith
    exact ⟨(mul_eq_zero.1 e5).resolve_left hQ.ne', e4⟩
  · rw [hP, zero_mul, zero_add] at hidp
    by_contra hD0
    have := mul_pos hN (lt_of_not_ge hD0)
    linarith

/-- `cos (π / n) ≥ √3 / 2` for `n ≥ 6`. -/
lemma hdpr_cos_ge {n : ℝ} (h6 : 6 ≤ n) : Real.sqrt 3 / 2 ≤ Real.cos (Real.pi / n) := by
  have hpi := Real.pi_pos
  have hn0 : 0 < n := by linarith
  rw [← Real.cos_pi_div_six]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
  rw [div_le_div_iff₀ hn0 (by norm_num)]; nlinarith

/-- A Half-disk set of at least five points is not Pre-regular ([Flocchini2017Uniform], Theorem 5.2.2, p. 41). -/
theorem halfDisk_outer_not_preRegular {S : Finset P} (hn : 5 ≤ S.card)
    (hh : IsHalfDisk S) : ¬ IsPreRegular S := by
  classical
  intro hP
  obtain ⟨-, o, ρ, φ, p, hρ, hev, hE⟩ := hP
  obtain ⟨m, hm⟩ := hev
  have hm3 : 3 ≤ m := by omega
  obtain ⟨hprj, hlt, hcover⟩ := hdpr_poly hρ hm3 hm hE
  set n := S.card with hnS
  have hnR : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  set C1 := Real.cos (Real.pi / n) with hC1
  have hball : ∀ x ∈ S, dist x o ≤ ρ := by
    intro x hx
    obtain ⟨j, -, hj⟩ := hcover x hx
    unfold hdpr_seg at hj
    have := (convex_closedBall o ρ).segment_subset
      (Metric.mem_closedBall.2 (dist_polyVertex_center o hρ φ n (2 * j + p)).le)
      (Metric.mem_closedBall.2 (dist_polyVertex_center o hρ φ n (2 * j + p + 1)).le) hj
    exact Metric.mem_closedBall.1 this
  -- the smallest enclosing disk
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hsed := isSED_center hne
  have hR : radius S ≤ ρ := hsed.2 o ρ hball
  set c := center S
  set z : ℂ := ⟨o.ofLp 0 - c.ofLp 0, o.ofLp 1 - c.ofLp 1⟩
  set r := ‖z‖
  set β := Complex.arg z
  have hz0 : r * Real.cos β = o.ofLp 0 - c.ofLp 0 := Complex.norm_mul_cos_arg z
  have hz1 : r * Real.sin β = o.ofLp 1 - c.ofLp 1 := Complex.norm_mul_sin_arg z
  have hr0 : 0 ≤ r := norm_nonneg _
  have hshift : ∀ j y, hdpr_prj c (hdpr_alpha n p φ j) y =
      hdpr_prj o (hdpr_alpha n p φ j) y + r * Real.cos (hdpr_alpha n p φ j - β) := by
    intro j y
    rw [hdpr_prj_shift o, ← hz0, ← hz1, Real.cos_sub]; ring
  -- the edge facing the direction from `c` to `o`
  obtain ⟨j0, -, hj0⟩ := hdpr_select (φ := φ) (β := β) (p := p) hm3 hnR
  have hj0' : 1 / 2 ≤ Real.cos (hdpr_alpha n p φ j0 - β) := hj0
  have hcard0 : (S.filter fun x => x ∈ hdpr_seg o ρ φ n p j0).card = 2 := (hE j0).1
  obtain ⟨y0, hy0⟩ : (S.filter fun x => x ∈ hdpr_seg o ρ φ n p j0).Nonempty :=
    Finset.card_pos.1 (by omega)
  have hy0S := Finset.mem_filter.1 hy0
  have h1 : ρ * C1 + r * Real.cos (hdpr_alpha n p φ j0 - β) ≤ dist y0 c := by
    have := hdpr_prj_le_dist c y0 (hdpr_alpha n p φ j0)
    rw [hshift, hprj j0 y0 hy0S.2] at this
    exact this
  have h2 := hsed.1 y0 hy0S.1
  have h3 : r * (1 / 2) ≤ r * Real.cos (hdpr_alpha n p φ j0 - β) :=
    mul_le_mul_of_nonneg_left hj0' hr0
  have hC : Real.sqrt 3 / 2 ≤ C1 := hdpr_cos_ge (by rw [hnR]; linarith)
  have hs3 : (14 : ℝ) / 9 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hρC : ρ * (7 / 9) < ρ * C1 := mul_lt_mul_of_pos_left (by linarith) hρ
  have hRlow : ρ * C1 + r * (1 / 2) ≤ radius S := by linarith
  have hρ7 : 0 < ρ * (7 / 9) := by positivity
  have hr2 : 0 ≤ r * (1 / 2) := by positivity
  have hrpos : 0 < radius S := by linarith
  -- the ends of the principal line
  obtain ⟨v, hv0, hv⟩ := hh
  obtain ⟨a, haS, haO, hca, hda⟩ :=
    chg_antipodal hne hrpos hv0 (fun e he _ => hv e he) (s := 1) one_ne_zero
  obtain ⟨b, hbS, hbO, hcb, hdb⟩ :=
    chg_antipodal hne hrpos hv0 (fun e he _ => hv e he) (s := -1) (by norm_num)
  replace hca : cross v (a - c) = 0 := hca
  replace hcb : cross v (b - c) = 0 := hcb
  replace hda : 0 < 1 * dot v (a - c) := hda
  replace hdb : 0 < -1 * dot v (b - c) := hdb
  replace hv : ∀ x ∈ S, cross v (x - c) ≤ 0 := hv
  have hvid : ∀ u : P, dot v v * dot u u = cross v u ^ 2 + dot v u ^ 2 := fun u => by
    simp only [dot, cross]; ring
  have hNA : dot v v * radius S ^ 2 = dot v (a - c) ^ 2 := by
    have h := hvid (a - c)
    rw [← chg_dist_sq_dot, show dist a c = radius S from haO, hca] at h
    rw [h]; ring
  have hNB : dot v v * radius S ^ 2 = dot v (b - c) ^ 2 := by
    have h := hvid (b - c)
    rw [← chg_dist_sq_dot, show dist b c = radius S from hbO, hcb] at h
    rw [h]; ring
  have hXA : 0 < dot v (a - c) := by rw [one_mul] at hda; exact hda
  have hXB : dot v (b - c) < 0 := by linarith
  have hN : 0 < dot v v := by
    rcases (chg_dot_self_nonneg v).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hNA
      have := pow_pos hXA 2
      linarith
  -- the marked edge facing the empty side
  set zg : ℂ := ⟨-v.ofLp 1, v.ofLp 0⟩
  have hg0 : ‖zg‖ * Real.cos (Complex.arg zg) = -v.ofLp 1 := Complex.norm_mul_cos_arg zg
  have hg1 : ‖zg‖ * Real.sin (Complex.arg zg) = v.ofLp 0 := Complex.norm_mul_sin_arg zg
  have hgpos : 0 < ‖zg‖ := by
    refine norm_pos_iff.2 fun h0 => hv0 ?_
    have e0 : v.ofLp 0 = 0 := by have := congrArg Complex.im h0; simpa [zg] using this
    have e1 : v.ofLp 1 = 0 := by have := congrArg Complex.re h0; simpa [zg] using this
    ext i; fin_cases i
    · simpa using e0
    · simpa using e1
  obtain ⟨j, hjm, hj⟩ := hdpr_select (φ := φ) (β := Complex.arg zg) (p := p) hm3 hnR
  have hj' : 1 / 2 ≤ Real.cos (hdpr_alpha n p φ j - Complex.arg zg) := hj
  set α := hdpr_alpha n p φ j with hα
  set Pc := v.ofLp 0 * Real.cos α + v.ofLp 1 * Real.sin α with hPc
  set Qc := v.ofLp 0 * Real.sin α - v.ofLp 1 * Real.cos α with hQc
  have hQe : Qc = ‖zg‖ * Real.cos (α - Complex.arg zg) := by
    rw [hQc, Real.cos_sub]
    linear_combination (-Real.cos α) * hg0 + (-Real.sin α) * hg1
  have hQ : 0 < Qc := by rw [hQe]; exact mul_pos hgpos (by linarith)
  have hid : ∀ y : P, dot v v * hdpr_prj c α y = Pc * dot v (y - c) + Qc * cross v (y - c) := by
    intro y; simp only [hPc, hQc, dot, cross, hdpr_prj, PiLp.sub_apply]; ring
  set D := ρ * C1 + r * Real.cos (α - β) with hD
  have hle : ∀ y ∈ S, hdpr_prj c α y ≤ D := by
    intro y hy
    obtain ⟨k, hk, hyk⟩ := hcover y hy
    rw [hshift]
    rcases eq_or_ne j k with hjk | hjk
    · subst hjk; rw [hprj j y hyk]
    · have := hlt j k hjm hk hjk y hyk; linarith
  have hDa : Pc * dot v (a - c) ≤ dot v v * D := by
    have h := hid a; rw [hca, mul_zero, add_zero] at h
    rw [← h]; exact mul_le_mul_of_nonneg_left (hle a haS) hN.le
  have hDb : Pc * dot v (b - c) ≤ dot v v * D := by
    have h := hid b; rw [hcb, mul_zero, add_zero] at h
    rw [← h]; exact mul_le_mul_of_nonneg_left (hle b hbS) hN.le
  have claim : ∀ y ∈ S, hdpr_prj c α y = D →
      (0 < Pc → cross v (y - c) = 0 ∧ dot v (y - c) = dot v (a - c)) ∧
      (Pc < 0 → cross v (y - c) = 0 ∧ dot v (y - c) = dot v (b - c)) ∧
      (Pc = 0 → D ≤ 0) := by
    intro y hyS hyD
    have hdist : dot (y - c) (y - c) ≤ radius S ^ 2 := by
      rw [← chg_dist_sq_dot, sq, sq]
      exact mul_self_le_mul_self dist_nonneg (hsed.1 y hyS)
    have hidp := hid y
    rw [hyD] at hidp
    exact hdpr_alg hN hQ hXA hXB hNA hNB hDa hDb (hvid (y - c)) hdist (hv y hyS) hidp
  -- the two points of edge `j`
  obtain ⟨y1, y2, hne12, hA⟩ := Finset.card_eq_two.1 (hE j).1
  have hy1 := Finset.mem_filter.1 (show y1 ∈ _ from hA ▸ Finset.mem_insert_self y1 {y2})
  have hy2 := Finset.mem_filter.1
    (show y2 ∈ _ from hA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y2))
  have he1 : hdpr_prj c α y1 = D := by rw [hshift, hprj j y1 hy1.2]
  have he2 : hdpr_prj c α y2 = D := by rw [hshift, hprj j y2 hy2.2]
  obtain ⟨c1p, c1n, c10⟩ := claim y1 hy1.1 he1
  obtain ⟨c2p, c2n, -⟩ := claim y2 hy2.1 he2
  have same : cross v (y1 - c) = 0 → cross v (y2 - c) = 0 →
      dot v (y1 - c) = dot v (y2 - c) → False := by
    intro h1 h2 h3
    have hz := chg_zero_of hv0 (p := y1 - y2)
      (by rw [hdpr_cross_sub v y1 y2 c, h1, h2]; ring)
      (by rw [hdpr_dot_sub v y1 y2 c, h3]; ring)
    exact hne12 (sub_eq_zero.1 hz)
  rcases lt_trichotomy Pc 0 with hP | hP | hP
  · obtain ⟨h1, h1'⟩ := c1n hP
    obtain ⟨h2, h2'⟩ := c2n hP
    exact same h1 h2 (by rw [h1', h2'])
  · have hD0 := c10 hP
    have hcos := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (α - β)) hr0
    have hrC : ρ * C1 ≤ r := by linarith
    linarith
  · obtain ⟨h1, h1'⟩ := c1p hP
    obtain ⟨h2, h2'⟩ := c2p hP
    exact same h1 h2 (by rw [h1', h2'])

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
