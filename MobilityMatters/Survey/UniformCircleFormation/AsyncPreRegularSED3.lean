module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupCoradialCosLt

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Pre-regular sets have no point in `SED/3`

Source: [Flocchini2017Uniform] (arXiv version), §5.2 Theorem 5.2.5 p. 42 (with Lemma 5.2.1 and
Observation 4.1.1 as needed). Subtask of #973 (Lemma 5.3.10, part of #964/#751/#732, shared with
#731): during Move to Finish Line the configuration keeps robots in `SED/3`, hence it is never
Pre-regular.

Proof. `|S|` is even and at least five, so `n = |S| ≥ 6`. Along the outward normal of a marked
edge, its points sit at `ρ cos (π / n)` from `o` and every other marked edge lies strictly below,
so the `n / 2` marked edges hold disjoint pairs of points: they cover `S`. Hence `S` lies in the
disk `(o, ρ)` (so `radius S ≤ ρ`) and every point is at least `ρ cos (π / n) ≥ ρ √3 / 2` along
the normal of its edge. With `c = center S` and `r = |o - c|`, the marked edge whose normal is
within `2π / n ≤ π / 3` of the direction from `c` to `o` gives `ρ cos (π / n) + r / 2 ≤ radius S`,
and then every point is at distance at least `ρ cos (π / n) - r ≥ ρ (3 cos (π / n) - 2) > ρ / 3`
from `c`. (This replaces the paper's half-of-SEC argument by a direct estimate.)

| Source | Lean name | Status |
| --- | --- | --- |
| Theorem 5.2.5 | `preRegular_not_inSED3` | PROVED |

Helpers: `prj` (coordinate along a unit vector), `prj_vertex`, `prj_segment`, `prj_le_dist`,
`prj_shift`, `cos_lt_aux` (thin application of the shared `dupCoradial_cos_lt`), `preRegular_not_inSED3_aux`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

open Real in
/-- The coordinate of `y - o` along the unit vector of angle `α`. -/
noncomputable def prj (o : P) (α : ℝ) (y : P) : ℝ :=
  (y.ofLp 0 - o.ofLp 0) * cos α + (y.ofLp 1 - o.ofLp 1) * sin α

open Real in
/-- The coordinate of the polygon vertex `polyVertex o ρ φ n i` along the unit vector of angle `α`, measured from `o`. It equals `ρ * cos (φ + 2 * π * i / n - α)`: the radius times the cosine of the angle between the vertex direction and `α`. -/
private lemma prj_vertex (o : P) (ρ φ : ℝ) (n i : ℕ) (α : ℝ) :
    prj o α (polyVertex o ρ φ n i) = ρ * cos (φ + 2 * π * i / n - α) := by
  simp [prj, polyVertex, cos_sub]; ring

open Real in
/-- Projection is affine along a segment. If `y ∈ segment ℝ a b`, then `y` is a convex combination `s • a + t • b` with `0 ≤ s`, `0 ≤ t` and `s + t = 1`, and `prj o α y` is the same convex combination of `prj o α a` and `prj o α b`. -/
private lemma prj_segment {o a b y : P} {α : ℝ} (hy : y ∈ segment ℝ a b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ prj o α y = s * prj o α a + t * prj o α b := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  refine ⟨s, t, hs, ht, hst, ?_⟩
  simp only [prj, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (o.ofLp 0 * cos α + o.ofLp 1 * sin α) * hst

open Real in
/-- The coordinate of `y` along the unit vector of angle `α`, measured from `o`, does not exceed the distance `dist y o`. This is Cauchy--Schwarz for the unit direction `(cos α, sin α)`. -/
private lemma prj_le_dist (o y : P) (α : ℝ) : prj o α y ≤ dist y o := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have := sin_sq_add_cos_sq α
  unfold prj
  nlinarith [sq_nonneg ((y.ofLp 0 - o.ofLp 0) * sin α - (y.ofLp 1 - o.ofLp 1) * cos α)]

open Real in
/-- Changing the origin from `o` to `c` shifts every projected coordinate by the coordinate of `o - c` along the unit vector of angle `α`: `prj c α y = prj o α y + ((o.ofLp 0 - c.ofLp 0) * cos α + (o.ofLp 1 - c.ofLp 1) * sin α)`. -/
private lemma prj_shift (o c y : P) (α : ℝ) :
    prj c α y = prj o α y + ((o.ofLp 0 - c.ofLp 0) * cos α + (o.ofLp 1 - c.ofLp 1) * sin α) := by
  unfold prj; ring

open Real in
/-- `cos (u π / n) < cos (π / n)` for `3 ≤ |u| ≤ 2n - 3`. -/
private lemma cos_lt_aux {n u : ℝ} (hn : 0 < n) (h1 : 3 ≤ |u|) (h2 : |u| ≤ 2 * n - 3) :
    cos (u * π / n) < cos (π / n) :=
  dupCoradial_cos_lt hn h1 h2

open Real in
/-- Auxiliary form of Theorem 5.2.5. If `S` has at least five points (`hS : 5 ≤ S.card`) and is pre-regular (`hP : IsPreRegular S`), then no point `x ∈ S` lies in `SED/3` of `S`, i.e. `∀ x ∈ S, ¬ InSED3 S x`. -/
private theorem preRegular_not_inSED3_aux {S : Finset P} (hS : 5 ≤ S.card) (hP : IsPreRegular S) :
    ∀ x ∈ S, ¬ InSED3 S x := by
  classical
  obtain ⟨-, o, ρ, φ, p, hρ, hev, hE⟩ := hP
  obtain ⟨m, hm⟩ := hev
  have hm3 : 3 ≤ m := by omega
  set n := S.card with hn
  have hpi := pi_pos
  have hnR : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hn0 : (0 : ℝ) < n := by rw [hnR]; linarith
  set C1 := cos (π / n) with hC1
  let V : ℕ → P := polyVertex o ρ φ n
  let α : ℕ → ℝ := fun j => φ + 2 * π * ((2 * j + p : ℕ) : ℝ) / n + π / n
  let seg : ℕ → Set P := fun j => segment ℝ (V (2 * j + p)) (V (2 * j + p + 1))
  -- the two vertices of edge `k`, seen along the normal of edge `j`
  have hv1 : ∀ j k : ℕ, φ + 2 * π * ((2 * k + p : ℕ) : ℝ) / n - α j
      = (4 * ((k : ℝ) - j) - 1) * π / n := by
    intro j k; simp only [α]; push_cast; field_simp; ring
  have hv2 : ∀ j k : ℕ, φ + 2 * π * ((2 * k + p + 1 : ℕ) : ℝ) / n - α j
      = (4 * ((k : ℝ) - j) + 1) * π / n := by
    intro j k; simp only [α]; push_cast; field_simp; ring
  have hprj : ∀ j, ∀ y ∈ seg j, prj o (α j) y = ρ * C1 := by
    intro j y hy
    obtain ⟨s, t, -, -, hst, h⟩ := prj_segment (α := α j) hy
    rw [h, prj_vertex, prj_vertex, hv1, hv2]
    have e1 : (4 * ((j : ℝ) - j) - 1) * π / n = -(π / n) := by ring
    have e2 : (4 * ((j : ℝ) - j) + 1) * π / n = π / n := by ring
    rw [e1, e2, cos_neg]
    linear_combination (ρ * C1) * hst
  have hlt : ∀ j k, j < m → k < m → j ≠ k → ∀ y ∈ seg k, prj o (α j) y < ρ * C1 := by
    intro j k hj hk hjk y hy
    obtain ⟨s, t, hs, ht, hst, h⟩ := prj_segment (α := α j) hy
    rw [h, prj_vertex, prj_vertex, hv1, hv2]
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
    have A := cos_lt_aux hn0 a1 a2
    have B := cos_lt_aux hn0 b1 b2
    rw [← sub_eq_add_neg] at A
    have hA : ρ * cos ((4 * ((k : ℝ) - j) - 1) * π / n) < ρ * C1 := mul_lt_mul_of_pos_left A hρ
    have hB : ρ * cos ((4 * ((k : ℝ) - j) + 1) * π / n) < ρ * C1 := mul_lt_mul_of_pos_left B hρ
    set X := ρ * C1
    set a := ρ * cos ((4 * ((k : ℝ) - j) - 1) * π / n)
    set b := ρ * cos ((4 * ((k : ℝ) - j) + 1) * π / n)
    have hd : 0 < min (X - a) (X - b) := lt_min (by linarith) (by linarith)
    have h1 : min (X - a) (X - b) * s ≤ (X - a) * s :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hs
    have h2 : min (X - a) (X - b) * t ≤ (X - b) * t :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) ht
    have hm' : min (X - a) (X - b) * s + min (X - a) (X - b) * t = min (X - a) (X - b) := by
      rw [← mul_add, hst, mul_one]
    have hX : X * s + X * t = X := by rw [← mul_add, hst, mul_one]
    nlinarith [h1, h2, hd, hm', hX]
  -- every point of `S` lies on a marked edge
  let A : ℕ → Finset P := fun j => S.filter fun x => x ∈ seg j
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
  have hcover : ∀ x ∈ S, ∃ j, x ∈ seg j := by
    intro x hx
    rw [← heq] at hx
    obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.1 hx
    exact ⟨j, (Finset.mem_filter.1 hxj).2⟩
  have hball : ∀ x ∈ S, dist x o ≤ ρ := by
    intro x hx
    obtain ⟨j, hj⟩ := hcover x hx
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
  have hz0 : r * cos β = o.ofLp 0 - c.ofLp 0 := Complex.norm_mul_cos_arg z
  have hz1 : r * sin β = o.ofLp 1 - c.ofLp 1 := Complex.norm_mul_sin_arg z
  have hr0 : 0 ≤ r := norm_nonneg _
  have key : ∀ j, ∀ y ∈ seg j, ρ * C1 + r * cos (α j - β) ≤ dist y c := by
    intro j y hy
    have := prj_le_dist c y (α j)
    rw [prj_shift o, hprj j y hy, ← hz0, ← hz1] at this
    rw [cos_sub]; linarith
  -- an edge whose normal is within `2π / n` of the direction from `c` to `o`
  obtain ⟨j0, hj0⟩ : ∃ j : ℕ, 1 / 2 ≤ cos (α j - β) := by
    set γ := (β - φ - (2 * p + 1) * π / n) / (4 * π / n)
    set k := round γ
    have hk := abs_sub_round γ
    have hm0 : (m : ℤ) ≠ 0 := by omega
    set q := k / m
    have hkm : 0 ≤ k % m := Int.emod_nonneg k hm0
    refine ⟨(k % m).toNat, ?_⟩
    have hjZ : (((k % m).toNat : ℕ) : ℤ) = k - m * q := by
      rw [Int.toNat_of_nonneg hkm]; have := Int.emod_add_mul_ediv k m; linarith
    have hjR : (((k % m).toNat : ℕ) : ℝ) = (k : ℝ) - m * q := by exact_mod_cast hjZ
    set δ := φ + (4 * (k : ℝ) + 2 * p + 1) * π / n - β
    have hδ : δ = 4 * π / n * ((k : ℝ) - γ) := by
      simp only [δ, γ]; field_simp; ring
    have hα : α (k % m).toNat - β = δ - (q : ℝ) * (2 * π) := by
      simp only [α, δ]; push_cast; rw [hjR, hnR]; field_simp; ring
    rw [hα, cos_sub_int_mul_two_pi, ← cos_abs, ← cos_pi_div_three]
    have h4 : 0 < 4 * π / n := by positivity
    have hδa : |δ| ≤ π / 3 := by
      rw [hδ, abs_mul, abs_of_pos h4, abs_sub_comm]
      have : 4 * π / n * |γ - k| ≤ 4 * π / n * (1 / 2) := mul_le_mul_of_nonneg_left hk h4.le
      have : 4 * π / n * (1 / 2) ≤ π / 3 := by
        rw [hnR]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      linarith
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hδa
  have hy0 : (A j0).Nonempty := Finset.card_pos.1 (by rw [hAc]; norm_num)
  obtain ⟨y0, hy0⟩ := hy0
  have hy0S := Finset.mem_filter.1 hy0
  have h1 := key j0 y0 hy0S.2
  have h2 := hsed.1 y0 hy0S.1
  have h3 : r * (1 / 2) ≤ r * cos (α j0 - β) := mul_le_mul_of_nonneg_left hj0 hr0
  -- `cos (π / n) ≥ √3 / 2`
  have hC : sqrt 3 / 2 ≤ C1 := by
    rw [hC1, ← cos_pi_div_six]
    refine cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
    rw [div_le_div_iff₀ hn0 (by norm_num)]; nlinarith
  have hs3 : (14 : ℝ) / 9 < sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  intro x hx hin
  obtain ⟨j1, hj1⟩ := hcover x hx
  have h4 := key j1 x hj1
  have h5 : r * (-1) ≤ r * cos (α j1 - β) := mul_le_mul_of_nonneg_left (neg_one_le_cos _) hr0
  unfold InSED3 at hin
  have hρC : ρ * (7 / 9) < ρ * C1 := mul_lt_mul_of_pos_left (by linarith) hρ
  linarith


/-- Theorem 5.2.5: no point of a Pre-regular set of at least five points lies in `SED/3`. -/
theorem preRegular_not_inSED3 {S : Finset P} (hS : 5 ≤ S.card) (hP : IsPreRegular S) :
    ∀ x ∈ S, ¬ InSED3 S x := by
  exact preRegular_not_inSED3_aux hS hP

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
