module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChsfRadialParameter
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupChsfCosLt
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfSafeBOnLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfSafeBOffLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfSafeC

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix invariant, safe

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
Piece of task #1080: `centralHalf_inv_safe_core` is `centralHalf_inv_safe` stated for `CentralHalfInvCore`
(a definitional copy of `CentralHalfInv`, see AsyncCircleLookCentralHalfInvDefs.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.5, collision freedom | `centralHalf_inv_safe_core` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Scalar projection of `y - o` onto the unit direction `(cos α, sin α)`: `(y.ofLp 0 - o.ofLp 0) * cos α + (y.ofLp 1 - o.ofLp 1) * sin α`. -/
def chsf_projection (o : P) (α : ℝ) (y : P) : ℝ :=
  (y.ofLp 0 - o.ofLp 0) * Real.cos α + (y.ofLp 1 - o.ofLp 1) * Real.sin α

/-- For the `i`-th vertex of the regular `n`-gon centred at `o` with radius `ρ` and starting angle `φ`, the projection at angle `α` is `ρ * cos (φ + 2π i / n - α)`. -/
private lemma chsf_projection_vertex (o : P) (ρ φ : ℝ) (n i : ℕ) (α : ℝ) :
    chsf_projection o α (polyVertex o ρ φ n i) =
      ρ * Real.cos (φ + 2 * Real.pi * i / n - α) := by
  simp [chsf_projection, polyVertex, Real.cos_sub]; ring

/-- Projection at angle `α` preserves convex combinations on a segment: if `y ∈ segment ℝ a b`, there are `s, t ≥ 0` with `s + t = 1` and `chsf_projection o α y = s * chsf_projection o α a + t * chsf_projection o α b`. -/
private lemma chsf_projection_segment {o a b y : P} {α : ℝ} (hy : y ∈ segment ℝ a b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      chsf_projection o α y = s * chsf_projection o α a + t * chsf_projection o α b := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  refine ⟨s, t, hs, ht, hst, ?_⟩
  simp only [chsf_projection, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (o.ofLp 0 * Real.cos α + o.ofLp 1 * Real.sin α) * hst

/-- The projection of `y - o` at angle `α` is at most the distance `dist y o` (Cauchy-Schwarz on a unit direction). -/
private lemma chsf_projection_le_dist (o y : P) (α : ℝ) : chsf_projection o α y ≤ dist y o := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have := Real.sin_sq_add_cos_sq α
  unfold chsf_projection
  nlinarith [sq_nonneg ((y.ofLp 0 - o.ofLp 0) * Real.sin α - (y.ofLp 1 - o.ofLp 1) * Real.cos α)]

/-- Change of base point: `chsf_projection c α y = chsf_projection o α y + ((o.ofLp 0 - c.ofLp 0) * cos α + (o.ofLp 1 - c.ofLp 1) * sin α)`. -/
private lemma chsf_projection_shift (o c y : P) (α : ℝ) :
    chsf_projection c α y = chsf_projection o α y +
      ((o.ofLp 0 - c.ofLp 0) * Real.cos α + (o.ofLp 1 - c.ofLp 1) * Real.sin α) := by
  unfold chsf_projection
  ring

open Real in
/-- If `S` is a pre-regular set of at least five points, every point of `S` lies strictly outside the inner third `SED/3(S)` of the smallest enclosing disk: `∀ x ∈ S, ¬ InSED3 S x`. -/
private theorem chsf_preRegular_not_inSED3 {S : Finset P} (hS : 5 ≤ S.card) (hP : IsPreRegular S) :
    ∀ x ∈ S, ¬ InSED3 S x := by
  classical
  obtain ⟨-, o, ρ, φ, p, hρ, hev, hE⟩ := hP
  obtain ⟨m, hm⟩ := hev
  have hm3 : 3 ≤ m := by omega
  have hpi := pi_pos
  set n := S.card with hn
  have hnR : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hn0 : (0 : ℝ) < n := by rw [hnR]; linarith
  set C1 := cos (π / n) with hC1
  let V : ℕ → P := polyVertex o ρ φ n
  let α : ℕ → ℝ := fun j => φ + 2 * π * ((2 * j + p : ℕ) : ℝ) / n + π / n
  let seg : ℕ → Set P := fun j => segment ℝ (V (2 * j + p)) (V (2 * j + p + 1))
  have hv1 : ∀ j k : ℕ, φ + 2 * π * ((2 * k + p : ℕ) : ℝ) / n - α j
      = (4 * ((k : ℝ) - j) - 1) * π / n := by
    intro j k; simp only [α]; push_cast; field_simp; ring
  have hv2 : ∀ j k : ℕ, φ + 2 * π * ((2 * k + p + 1 : ℕ) : ℝ) / n - α j
      = (4 * ((k : ℝ) - j) + 1) * π / n := by
    intro j k; simp only [α]; push_cast; field_simp; ring
  have hprj : ∀ j, ∀ y ∈ seg j, chsf_projection o (α j) y = ρ * C1 := by
    intro j y hy
    obtain ⟨s, t, -, -, hst, h⟩ := chsf_projection_segment (α := α j) hy
    rw [h, chsf_projection_vertex, chsf_projection_vertex, hv1, hv2]
    have e1 : (4 * ((j : ℝ) - j) - 1) * π / n = -(π / n) := by ring
    have e2 : (4 * ((j : ℝ) - j) + 1) * π / n = π / n := by ring
    rw [e1, e2, cos_neg]
    linear_combination (ρ * C1) * hst
  have hlt : ∀ j k, j < m → k < m → j ≠ k → ∀ y ∈ seg k,
      chsf_projection o (α j) y < ρ * C1 := by
    intro j k hj hk hjk y hy
    obtain ⟨s, t, hs, ht, hst, h⟩ := chsf_projection_segment (α := α j) hy
    rw [h, chsf_projection_vertex, chsf_projection_vertex, hv1, hv2]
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
    have A := ucf_cos_lt_cos_pi_div hn0 a1 a2
    have B := ucf_cos_lt_cos_pi_div hn0 b1 b2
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
    have := chsf_projection_le_dist c y (α j)
    rw [chsf_projection_shift o, hprj j y hy, ← hz0, ← hz1] at this
    rw [cos_sub]; linarith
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

/-- Given `0 < c`, every point `q` of the segment from `x` to `o + c • (x - o)` lies on the ray from `o` through `x`: `q - o = μ • (x - o)` with `μ > 0`; when `c ≤ 1`, also `μ ≤ 1`. Thin application of `ucf_radial_segment_param`. -/
private theorem chsf_radial_parameter {o x q : P} {c : ℝ} (hc : 0 < c)
    (hq : q ∈ segment ℝ x (o + c • (x - o))) :
    ∃ μ : ℝ, 0 < μ ∧ (c ≤ 1 → μ ≤ 1) ∧ q - o = μ • (x - o) :=
  ucf_radial_segment_param hc hq

/-- For `u ≠ 0` and `0 < c`, the positive multiple `z = c • u` has strictly positive inner product with `u`: `0 < inner ℝ u z`. -/
private theorem chsf_inner_pos_of_smul {u z : P} {c : ℝ} (hu : u ≠ 0) (hc : 0 < c)
    (hz : z = c • u) : 0 < inner ℝ u z := by
  rw [hz, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_pos hc (pow_pos (norm_pos_iff.mpr hu) 2)

/-- If `u ≠ 0` and the angle between `u` and `z` is `π / 3`, then `u` and `z` are not parallel, so `cross u z ≠ 0`. -/
private theorem chsf_turn_off_line {u z : P} (hu : u ≠ 0)
    (hangle : InnerProductGeometry.angle u z = Real.pi / 3) : cross u z ≠ 0 := by
  intro hz
  obtain ⟨c, hc⟩ := chsc_parallel hu hz
  have hinner := chsc_turn_inner hangle
  rw [hc, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
  have hcpos : 0 < c := by
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _))) hinner
  rw [hc, InnerProductGeometry.angle_smul_right_of_pos _ _ hcpos,
    InnerProductGeometry.angle_self hu] at hangle
  linarith [Real.pi_pos]

/-- If `p - o ≠ 0` and `y - o` makes angle `π / 3` with `p - o`, then every point `q` of the segment from `p` to `y` satisfies `0 < inner ℝ (p - o) (q - o)`. -/
private theorem chsf_turn_faces {o p y q : P} (hp : p - o ≠ 0)
    (hangle : InnerProductGeometry.angle (p - o) (y - o) = Real.pi / 3)
    (hq : q ∈ segment ℝ p y) : 0 < inner ℝ (p - o) (q - o) := by
  obtain ⟨t, ht₀, ht₁, ht⟩ := chg_seg_param hq
  have hpp : 0 < inner ℝ (p - o) (p - o) := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hp) 2
  have hpy := chsc_turn_inner hangle
  rw [chsc_segment_combo ht, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le ht₀ with hzero | hpos
  · simpa only [← hzero, sub_zero, one_mul, zero_mul, add_zero] using hpp
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht₁) hpp.le) (mul_pos hpos hpy)

/-- Half-disk case A collision safety: under the Half-disk invariant `CentralHalfInvCore r path start s` at time `s`, for a principal direction `v` in case A (all robots collinear with `v` and a principal ray of fewer than three robots), if robot `i` is closest to the centre on the opposite principal ray `rayPts S v (-σ)` and `d` is either its anti-footprint (with `r.posAt s i ∉ SED/3`) or a turn point at angle `π / 3`, then the move segment from `r.posAt s i` to `d` is disjoint from every other robot's path `path s j` (`j ≠ i`). -/
private theorem chsf_caseA {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ k, r.posAt s k ∈ path s k)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s) {v : P} (hv : IsPrincipalDir (cfgAt r s) v)
    (hA : HalfCaseA (cfgAt r s) v) {i : Fin n} {σ : ℝ}
    (hcl : ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v (-σ)) (r.posAt s i))
    {d : P} (hd : (d = antiFoot (cfgAt r s) (r.posAt s i) ∧
      ¬ InSED3 (cfgAt r s) (r.posAt s i)) ∨ d ∈ turnPts (cfgAt r s) (r.posAt s i) (Real.pi / 3)) :
    ∀ j, j ≠ i → Disjoint (segment ℝ (r.posAt s i) d) (path s j) := by
  classical
  let S := cfgAt r s
  let x := r.posAt s
  let o := center S
  unfold CentralHalfInvCore at hinv
  obtain ⟨_, _, _, hR, _, _, _, hno, a, b, hab, hpa, hpb, _, hpaths⟩ := hinv
  have hxS (k : Fin n) : x k ∈ S :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hne (k : Fin n) : x k - o ≠ 0 := sub_ne_zero.mpr (hno k (x k) (hmem k))
  have hdpos (k : Fin n) : 0 < dist (x k) o := dist_pos.mpr (hno k (x k) (hmem k))
  have hdistinct {k l : Fin n} (hkl : k ≠ l) : x k ≠ x l := by
    intro he
    have hl : x k ∈ path s l := by
      rw [he]
      exact hmem l
    exact Set.disjoint_left.mp (hD k l hkl) (hmem k) hl
  have hline (k : Fin n) : cross v (x k - o) = 0 := hA.1 (x k) (hxS k)
  obtain ⟨ta, hta⟩ := chsc_parallel hv.1 (hline a)
  obtain ⟨ti, hti⟩ := chsc_parallel hv.1 (hline i)
  have hline_a (k : Fin n) : cross (x a - o) (x k - o) = 0 := by
    rw [hta, chsc_cross_left, hline k, mul_zero]
  have hrad {k : Fin n} {p : P} (hp : p ∈ segment ℝ (x k) (antiFoot S (x k))) :
      ∃ μ : ℝ, 0 < μ ∧ (¬ InSED3 S (x k) → μ ≤ 1) ∧ p - o = μ • (x k - o) := by
    have hc : 0 < radius S / 3 / dist (x k) o :=
      div_pos (div_pos hR (by norm_num)) (hdpos k)
    obtain ⟨μ, hμ, hμle, hpμ⟩ := chsf_radial_parameter (o := o) hc hp
    refine ⟨μ, hμ, fun hk => hμle ?_, hpμ⟩
    rw [div_le_one (hdpos k)]
    exact (not_le.mp hk).le
  change ClosestIn S (rayPts S v (-σ)) (x i) at hcl
  have hiray : 0 < -σ * dot v (x i - o) := by
    have hm := hcl.1
    unfold rayPts at hm
    exact (Finset.mem_filter.mp hm).2.2
  have hclosest {k : Fin n} {c : ℝ} (hc : 0 < c) (he : x k - o = c • (x i - o)) :
      dist (x i) o ≤ dist (x k) o := by
    apply hcl.2
    unfold rayPts
    refine Finset.mem_filter.mpr ⟨hxS k, hline k, ?_⟩
    change 0 < -σ * dot v (x k - o)
    rw [he, chsc_dot_right, mul_left_comm (-σ) c]
    exact mul_pos hc hiray
  intro j hji
  change Disjoint (segment ℝ (x i) d) (path s j)
  refine Set.disjoint_left.mpr ?_
  intro q hq hqj
  have hqi : q ≠ x i := by
    intro he
    rw [he] at hqj
    exact Set.disjoint_left.mp (hD i j hji.symm) (hmem i) hqj
  have hqspec : 0 < inner ℝ (x i - o) (q - o) ∧
      (cross v (q - o) = 0 → ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ q - o = μ • (x i - o)) := by
    rcases hd with ⟨he, hout⟩ | hy
    · rw [he] at hq
      obtain ⟨μ, hμ, hμle, hqμ⟩ := hrad (k := i) hq
      exact ⟨chsf_inner_pos_of_smul (hne i) hμ hqμ, fun _ => ⟨μ, hμ, hμle hout, hqμ⟩⟩
    · have hangle : InnerProductGeometry.angle (x i - o) (d - o) = Real.pi / 3 := hy.2
      refine ⟨chsf_turn_faces (hne i) hangle hq, fun hqline => ?_⟩
      have hdoff : cross v (d - o) ≠ 0 := by
        intro hdz
        apply chsf_turn_off_line (hne i) hangle
        rw [hti, chsc_cross_left, hdz, mul_zero]
      obtain ⟨t, _, _, ht⟩ := chg_seg_param hq
      rw [chsc_cross_affine ht, hline i, mul_zero, zero_add] at hqline
      have ht₀ := (mul_eq_zero.mp hqline).resolve_right hdoff
      rw [ht₀, zero_smul, sub_eq_zero] at ht
      exact (hqi ht).elim
  have hstrict
      (hclose : ∀ k, k ≠ j → SameRay ℝ (x k - o) (x j - o) → dist (x j) o < dist (x k) o)
      (hjface : 0 < inner ℝ (x j - o) (q - o)) : False := by
    have hijl : cross (x i - o) (x j - o) = 0 := by
      rw [hti, chsc_cross_left, hline j, mul_zero]
    obtain ⟨c, hc⟩ := chsc_parallel (hne i) hijl
    have hcpos : 0 < c := by
      by_contra! hneg
      rw [hc, real_inner_smul_left] at hjface
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hneg hqspec.1.le)) hjface
    exact (not_lt_of_ge (hclosest hcpos hc))
      (hclose i hji.symm (chsc_sameRay_pos (hne i) hcpos hc))
  by_cases hsingle : path s j = {x j}
  · have he : q = x j := by simpa only [hsingle, Set.mem_singleton_iff] using hqj
    obtain ⟨μ, hμ, hμle, hqμ⟩ := hqspec.2 (by rw [he]; exact hline j)
    have hxj : x j - o = μ • (x i - o) := by rw [← he]; exact hqμ
    have hle := hclosest hμ hxj
    have hdj : dist (x j) o = μ * dist (x i) o := by
      rw [dist_eq_norm, dist_eq_norm, hxj, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    have hμeq : μ = 1 := by
      refine le_antisymm hμle (le_of_not_gt fun hlt => ?_)
      apply (not_lt_of_ge hle)
      rw [hdj]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hlt (hdpos i)
    apply hqi
    rw [hμeq, one_smul] at hqμ
    exact sub_left_injective hqμ
  rcases hpaths j with h | ⟨hco, _, _⟩ | ⟨_, _, hsub, hclose⟩ | ⟨e, he⟩ |
    ⟨_, _, hclose, _, y, _, hangle, hsub, _⟩
  · exact hsingle h
  · obtain ⟨c, hc⟩ := chsc_parallel (hne a) (hline_a j)
    have hc₀ : c ≠ 0 := by
      intro hzero
      exact hne j (by simpa only [hzero, zero_smul] using hc)
    rcases lt_or_gt_of_ne hc₀ with hneg | hpos
    · have hjb : j ≠ b := by
        intro he
        subst j
        exact hsingle hpb
      have hb : x b - o = -(x a - o) := by
        have ha : x a - o = -(x b - o) := hab.2.2
        rw [ha, neg_neg]
      have hc' : x j - o = (-c) • (x b - o) := by
        rw [hc, hb, neg_smul, smul_neg, neg_neg]
      exact hco ⟨x b, hxS b, hdistinct hjb,
        (chsc_sameRay_pos (hne b) (neg_pos.mpr hneg) hc').symm⟩
    · have hja : j ≠ a := by
        intro he
        subst j
        exact hsingle hpa
      exact hco ⟨x a, hxS a, hdistinct hja, (chsc_sameRay_pos (hne a) hpos hc).symm⟩
  · obtain ⟨μ, hμ, _, hqμ⟩ := hrad (k := j) (hsub hqj)
    exact hstrict hclose (chsf_inner_pos_of_smul (hne j) hμ hqμ)
  · exact he.2.2.2.1 (hline_a j)
  · exact hstrict hclose (chsf_turn_faces (hne j) hangle (hsub hqj))

/-- A fresh Look under the invariant is safe (Lemmas 5.3.4–5.3.5). -/
theorem centralHalf_inv_safe_core {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start s : ℕ)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s) :
    centralHalfSafe r path s := by
  classical
  intro i hidle hlook j hji
  obtain ⟨-, d, hd, hpsub⟩ := laws.fresh s i hidle hlook
  refine Disjoint.mono_left hpsub ?_
  have hmem : ∀ k, r.posAt s k ∈ path s k := laws.pos_mem s
  have hseg : ∀ k, ∃ e, path s k = segment ℝ (r.posAt s k) e := by
    intro k
    cases hph : (r.state s).phase k with
    | idle => exact ⟨r.posAt s k, by rw [laws.idle s k hph, segment_same]⟩
    | looked a cf => exact ⟨_, laws.looked s k a cf hph⟩
    | moving e => exact ⟨e, laws.moving s k e hph⟩
  have hstay : Disjoint (segment ℝ (r.posAt s i) (r.posAt s i)) (path s j) := by
    rw [segment_same, Set.disjoint_singleton_left]
    exact Set.disjoint_left.1 (hD i j hji.symm) (hmem i)
  have hinj : Function.Injective (r.posAt s) := by
    intro a b hab
    by_contra hne
    exact Set.disjoint_left.1 (hD a b hne) (hmem a) (by rw [hab]; exact hmem b)
  have hS5 : 5 ≤ (cfgAt r s).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hn
  have hmemS : ∀ k, r.posAt s k ∈ cfgAt r s :=
    fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  obtain ⟨-, hH, hnc, -, -, -, ⟨k, hk⟩, -⟩ := id hinv
  unfold genDest orStay at hd
  by_cases hne : (genStep W Fs Cr (cfgAt r s) (r.posAt s i)).Nonempty
  swap
  · rw [if_neg hne, Set.mem_singleton_iff] at hd
    rw [hd]
    exact hstay
  rw [if_pos hne] at hd
  unfold genStep at hd
  by_cases hReg : IsRegular (cfgAt r s)
  · rw [if_pos hReg, Set.mem_singleton_iff] at hd
    rw [hd]
    exact hstay
  have hpre : ¬ IsPreRegular (cfgAt r s) := fun hP =>
    chsf_preRegular_not_inSED3 hS5 hP _ (hmemS k) hk
  rw [if_neg hReg, if_neg hpre, if_neg hnc, if_pos hH] at hd
  obtain ⟨v, hv, hdv⟩ := hd
  unfold halfDiskMoves at hdv
  by_cases hA : HalfCaseA (cfgAt r s) v
  · rw [if_pos hA] at hdv
    obtain ⟨σ, _, _, hcl, hif⟩ := hdv
    refine chsf_caseA r path start s hmem hD hinv hv hA hcl ?_ j hji
    by_cases hin : InSED3 (cfgAt r s) (r.posAt s i)
    · rw [if_pos hin] at hif
      exact Or.inr hif
    · rw [if_neg hin] at hif
      exact Or.inl ⟨hif, hin⟩
  rw [if_neg hA] at hdv
  by_cases hB : HalfCaseB (cfgAt r s) v
  · rw [if_pos hB] at hdv
    obtain ⟨σ, hσ, hno, e, he, heS, hxe, hmin, htie, rfl⟩ := hdv
    by_cases hl : cross v (r.posAt s i - center (cfgAt r s)) = 0
    · exact centralHalf_safe_caseB_online hn r path start s hmem hseg hD hinv hv hA hσ hno he heS
        hxe hmin htie hl j hji
    · exact centralHalf_safe_caseB_offline hn r path start s hmem hseg hD hinv hv hA hσ hno he heS
        hxe hmin htie hl j hji
  rw [if_neg hB] at hdv
  obtain ⟨σ, hσ, hcl, hy, hside⟩ := hdv
  exact centralHalf_safe_caseC hn r path start s hmem hseg hD hinv hv hA hB hσ hcl hy hside j hji

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
