module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeaveOuter
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the pending legs stay angularly separated after the Half-disk exit

Source: [Flocchini2017Uniform] (arXiv version), procedure Co-radial p. 36, Lemma 5.3.5 pp. 59-61,
applied at the time `t4` of Lemma 5.3.6 p. 63 (hub #5151, ruling of 20 Dec 2026: clause Sep of
the run invariant on `[t4, t1]`; consumer `half_exit_coRadial_leave_clean`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 at the Half-disk exit of Lemma 5.3.6, angular separation of the legs | `LegsSep` | DEFINITION |
| Lemma 5.3.5 pp. 59-61, run invariant Sep on `[t4, t1]` | `half_exit_legs_sep_inv` | PROVED |
| run invariant behind Sep (Sep, Block/Wide, inward radial legs isolated) | `LSInv`, `LSEnv` | DEFINITION (helper) |
| Sep and the invariant at `t4` from `HalfExitAt` | `ls_base`, `ls_classes` | PROVED (helper) |
| one event of a Co-radial configuration: a move, a fresh radial Look, a fresh turn | `ls_step`, `ls_move`, `ls_look_rad`, `ls_look_turn` | PROVED (helper) |
| procedure Co-radial p. 36 with the branch conditions of the turn | `lsp_dest` | PROVED (helper) |
| a leg in one main sector of a non-Half-disk set meets no other ray (copy of the `fa_core` argument, kept local for the import closure) | `lsp_sector_free` | PROVED (helper) |
| a segment avoiding the ray of `z` with both ends wider than `γ < π/2` stays wider than `γ` | `lsp_cone` | PROVED (helper) |

Proof. Let `c`, `R` be the centre and radius of `SED` at `t4` (fixed on `[t4, t1]`,
`half_exit_coRadial_disk_fixed`). Besides Sep the invariant `LSInv` carries: a robot off its ray of
`t4` is co-radial with nobody and its leg stays off that ray; every non-radial leg is either
*Block* (its robot strictly inside `SED/3`, co-radial with nobody, so procedure Co-radial is in
its first branch and nobody turns) or *Wide* (its robot is the closest of its ray and, for every
robot `z` still on its ray of `t4` and off the leg's ray, `θ(x, z) < 3 θ(d, z)`); a radial leg
moving inwards inside `SED/3` belongs to a robot co-radial with nobody. At `t4` this follows from
the leg classes of `HalfExitAt`: `EarlyRadial` legs lie in one main sector (`lsp_sector_free`),
lateral and inner legs are free past their start, `TurnsApart`, `TurnsWide` and `MoversClosest`.
A move along a leg keeps it (only the start of a non-radial leg is on its own ray, and a robot that
leaves its start becomes Block); a fresh radial *Look* keeps it; a fresh turn by `minGap / 3` misses
every radial leg (angle triangle inequality) and every Wide leg (`lsp_cone`), while Block legs
forbid turns.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Transitivity of `SameRay` from `c` for the vectors `a - c`, `b - c` and `e - c`. The hypothesis `hb : b ≠ c` keeps the middle vector nonzero, as required by the transitivity step; the conclusion is `SameRay ℝ (a - c) (e - c)`. -/
theorem lsp_trans {c a b e : P} (h1 : SameRay ℝ (a - c) (b - c)) (h2 : SameRay ℝ (b - c) (e - c))
    (hb : b ≠ c) : SameRay ℝ (a - c) (e - c) :=
  h1.trans h2 (fun h => absurd (sub_eq_zero.mp h) hb)

/-- If `d - c` and `p - c` lie on the same ray from `c` (`h`), then every point `q` on the segment from `p` to `d` also lies on that ray: `SameRay ℝ (q - c) (p - c)`. -/
theorem lsp_seg_ray {c p d q : P} (h : SameRay ℝ (d - c) (p - c)) (hq : q ∈ segment ℝ p d) :
    SameRay ℝ (q - c) (p - c) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  rw [hxd_seg_sub (c := c) hst rfl]
  exact ((SameRay.refl (p - c)).nonneg_smul_left hs).add_left (h.nonneg_smul_left ht)

/-- Along a segment from `p` to `d` that avoids `c` (`haway`), the only point on the ray of `p` from `c` is the start `p` itself, provided `d - c` is not on the ray of `p - c` (`hnr`). Thus `q ∈ segment ℝ p d` together with `SameRay ℝ (q - c) (p - c)` forces `q = p`. -/
theorem lsp_only_start {c p d q : P} (hnr : ¬ SameRay ℝ (d - c) (p - c))
    (haway : ∀ y ∈ segment ℝ p d, y ≠ c) (hq : q ∈ segment ℝ p d)
    (hr : SameRay ℝ (q - c) (p - c)) : q = p := by
  have hp : p ≠ c := haway p (left_mem_segment ℝ p d)
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have hq' := hxd_seg_sub (c := c) (a := p) (b := d) hst rfl
  obtain ⟨μ, hμ, hμe⟩ := hr.symm.exists_nonneg_left (sub_ne_zero.mpr hp)
  rcases eq_or_lt_of_le ht with ht0 | htpos
  · subst ht0
    have : s = 1 := by linarith
    subst this
    simp
  · exfalso
    have h1 : t • (d - c) = (μ - s) • (p - c) := by
      rw [sub_smul, hμe, hq']; abel
    have hdc : d - c = ((μ - s) / t) • (p - c) := by
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    by_cases hk : 0 ≤ (μ - s) / t
    · exact hnr (by rw [hdc]; exact SameRay.sameRay_nonneg_smul_left _ hk)
    · push Not at hk
      set k := (μ - s) / t with hkdef
      have h1k : (1 - k) ≠ 0 := by linarith
      have h1k' : 0 < 1 - k := by linarith
      apply haway ((-k / (1 - k)) • p + (1 / (1 - k)) • d)
      · refine ⟨-k / (1 - k), 1 / (1 - k), div_nonneg (by linarith) h1k'.le,
          div_nonneg (by norm_num) h1k'.le, ?_, rfl⟩
        field_simp
        ring
      · have hsum : -k / (1 - k) + 1 / (1 - k) = 1 := by field_simp; ring
        have h2 := hxd_seg_sub (c := c) hsum (rfl : (-k / (1 - k)) • p + (1 / (1 - k)) • d = _)
        rw [← sub_eq_zero, h2, hdc, smul_smul, ← add_smul]
        have : -k / (1 - k) + 1 / (1 - k) * k = 0 := by field_simp; ring
        rw [this, zero_smul]

/-- A point `q` on the subsegment from `p'` to `d` cannot be `p` when `p'` is a point of the segment from `p` to `d` distinct from `p` (`hp'`, `hne`). The subsegment stays strictly past `p'` away from `p`. -/
theorem lsp_not_back {p p' d q : P} (hp' : p' ∈ segment ℝ p d) (hne : p' ≠ p)
    (hq : q ∈ segment ℝ p' d) : q ≠ p := by
  rintro rfl
  have h1 : Wbtw ℝ q p' d := mem_segment_iff_wbtw.mp hp'
  have h2 : Wbtw ℝ p' q d := mem_segment_iff_wbtw.mp hq
  exact hne ((wbtw_swap_left_iff ℝ d).mp ⟨h1, h2⟩).symm

/-- If `d - c` is on the ray of `p - c` from `c` (`h`) and `p ≠ c`, then every `q` on the segment from `p` to `d` is at distance from `c` at least the smaller of the distances of the two ends: `min (dist p c) (dist d c) ≤ dist q c`. -/
theorem lsp_seg_min {c p d q : P} (h : SameRay ℝ (d - c) (p - c)) (hp : p ≠ c)
    (hq : q ∈ segment ℝ p d) : min (dist p c) (dist d c) ≤ dist q c := by
  obtain ⟨l, hl, hle⟩ := h.symm.exists_nonneg_left (sub_ne_zero.mpr hp)
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have hN := norm_nonneg (p - c)
  have hd : dist d c = l * ‖p - c‖ := by
    rw [dist_eq_norm, ← hle, norm_smul, Real.norm_of_nonneg hl]
  have hqn : dist (s • p + t • d) c = (s + t * l) * ‖p - c‖ := by
    rw [dist_eq_norm, hxd_seg_sub hst rfl, ← hle, smul_smul, ← add_smul, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have ht' : t = 1 - s := by linarith
  rw [hd, hqn, dist_eq_norm]
  rcases le_total l 1 with h1 | h1
  · refine min_le_of_right_le ?_
    rw [ht']
    nlinarith [mul_nonneg (mul_nonneg hs (sub_nonneg.2 h1)) hN]
  · refine min_le_of_left_le ?_
    rw [ht']
    nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 - s by linarith) (sub_nonneg.2 h1)) hN]

/-- The Euclidean angle at `c` from `a` to a fourth point `e` does not depend on which point on the ray from `c` is used: if `a - c` and `b - c` are on the same ray (`h`) and both `a` and `b` differ from `c`, then `EuclideanGeometry.angle a c e = EuclideanGeometry.angle b c e`. -/
theorem lsp_angle_dir {c a b : P} (e : P) (h : SameRay ℝ (a - c) (b - c)) (ha : a ≠ c)
    (hb : b ≠ c) : EuclideanGeometry.angle a c e = EuclideanGeometry.angle b c e := by
  obtain ⟨r, hr, hre⟩ := h.symm.exists_pos_left (sub_ne_zero.mpr hb) (sub_ne_zero.mpr ha)
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rw [← hre, InnerProductGeometry.angle_smul_left_of_pos _ _ hr]

/-- A nonzero Euclidean angle at `c`: if `a - c` and `b - c` are not on the same ray (`h`), then `0 < EuclideanGeometry.angle a c b`. -/
theorem lsp_angle_pos {c a b : P} (h : ¬ SameRay ℝ (a - c) (b - c)) :
    0 < EuclideanGeometry.angle a c b := by
  rcases (EuclideanGeometry.angle_nonneg a c b).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    apply h
    have h0 : InnerProductGeometry.angle (a - c) (b - c) = 0 := by
      have := h1.symm
      simpa [EuclideanGeometry.angle] using this
    obtain ⟨-, r, hr, hre⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0
    rw [hre]
    exact SameRay.sameRay_nonneg_smul_right _ hr.le

/-- Lagrange's identity for the local `dot` and `cross` forms on points `u` and `x`: `dot x x * dot u u = dot u x ^ 2 + cross u x ^ 2`. -/
theorem lsp_lagrange (u x : P) : dot x x * dot u u = dot u x ^ 2 + cross u x ^ 2 := by
  unfold dot cross; ring

/-- The cosine form of the angle at `c` between `p` and `z`: `Real.cos (EuclideanGeometry.angle p c z) * (‖p - c‖ * ‖z - c‖) = dot (z - c) (p - c)`, with no nondegeneracy hypothesis on `p` or `z`. -/
theorem lsp_cos_angle {c p z : P} :
    Real.cos (EuclideanGeometry.angle p c z) * (‖p - c‖ * ‖z - c‖) = dot (z - c) (p - c) := by
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rcases eq_or_ne (‖p - c‖ * ‖z - c‖) 0 with h0 | h0
  · rw [h0, mul_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · rw [norm_eq_zero.mp h, hxd_dot_zero]
    · rw [norm_eq_zero.mp h]; unfold dot; simp
  · rw [InnerProductGeometry.cos_angle, div_mul_cancel₀ _ h0, inner_eq_dot]
    unfold dot; ring

/-- The squared norm of a point `x` equals the local `dot` form with itself: `‖x‖ ^ 2 = dot x x`. -/
theorem lsp_norm_sq (x : P) : ‖x‖ ^ 2 = dot x x := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]

/-- Linear cone test for the angle at `c` from `p` to `z`, for `0 < γ < Real.pi / 2` and `p ≠ c`, `z ≠ c`. The two bounds `h1` and `h2` say that `Real.cos γ * cross (z - c) (p - c)` and its negative are both at most `Real.sin γ * dot (z - c) (p - c)`; together they give `EuclideanGeometry.angle p c z ≤ γ`. -/
theorem lsp_cone_of_lin {c p z : P} {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < Real.pi / 2)
    (hp : p ≠ c) (hz : z ≠ c)
    (h1 : Real.cos γ * cross (z - c) (p - c) ≤ Real.sin γ * dot (z - c) (p - c))
    (h2 : -(Real.cos γ * cross (z - c) (p - c)) ≤ Real.sin γ * dot (z - c) (p - c)) :
    EuclideanGeometry.angle p c z ≤ γ := by
  have hC : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ⟩
  have hS : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith [Real.pi_pos])
  have hSC := Real.sin_sq_add_cos_sq γ
  set X := dot (z - c) (p - c)
  set Y := cross (z - c) (p - c)
  set C := Real.cos γ
  set Sn := Real.sin γ
  have hX : 0 ≤ X := by
    by_contra hneg
    push Not at hneg
    nlinarith
  set N := ‖p - c‖ * ‖z - c‖ with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hN2 : N ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [hNdef, mul_pow, lsp_norm_sq, lsp_norm_sq, lsp_lagrange]
  have hsq : C ^ 2 * Y ^ 2 ≤ Sn ^ 2 * X ^ 2 := by nlinarith
  have hCN : C * N ≤ X := by
    by_contra hlt
    push Not at hlt
    nlinarith
  have hcos := lsp_cos_angle (c := c) (p := p) (z := z)
  by_contra hgt
  push Not at hgt
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hγ0.le (EuclideanGeometry.angle_le_pi p c z) hgt
  have hNpos : 0 < N := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    positivity
  nlinarith

/-- Converse of `lsp_cone_of_lin`: for `0 < γ < Real.pi / 2`, the angle bound `EuclideanGeometry.angle p c z ≤ γ` gives both linear bounds `Real.cos γ * cross (z - c) (p - c) ≤ Real.sin γ * dot (z - c) (p - c)` and `-(Real.cos γ * cross (z - c) (p - c)) ≤ Real.sin γ * dot (z - c) (p - c)`. -/
theorem lsp_lin_of_cone {c p z : P} {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < Real.pi / 2)
    (h : EuclideanGeometry.angle p c z ≤ γ) :
    Real.cos γ * cross (z - c) (p - c) ≤ Real.sin γ * dot (z - c) (p - c) ∧
    -(Real.cos γ * cross (z - c) (p - c)) ≤ Real.sin γ * dot (z - c) (p - c) := by
  have hC : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ⟩
  have hS : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith [Real.pi_pos])
  have hSC := Real.sin_sq_add_cos_sq γ
  have hle := Real.cos_le_cos_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg p c z)
    (by linarith [Real.pi_pos]) h
  have hcos := lsp_cos_angle (c := c) (p := p) (z := z)
  set X := dot (z - c) (p - c)
  set Y := cross (z - c) (p - c)
  set C := Real.cos γ
  set Sn := Real.sin γ
  set N := ‖p - c‖ * ‖z - c‖ with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hN2 : N ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [hNdef, mul_pow, lsp_norm_sq, lsp_norm_sq, lsp_lagrange]
  have hCN : C * N ≤ X := by nlinarith
  have hX : 0 ≤ X := le_trans (by positivity) hCN
  have hsq : C ^ 2 * Y ^ 2 ≤ Sn ^ 2 * X ^ 2 := by
    have h1 : (C * N) ^ 2 ≤ X ^ 2 := by nlinarith [mul_nonneg hC.le hN0]
    have h2 : (C * N) ^ 2 = C ^ 2 * X ^ 2 + C ^ 2 * Y ^ 2 := by rw [mul_pow, hN2]; ring
    have h3 : Sn ^ 2 * X ^ 2 = X ^ 2 - C ^ 2 * X ^ 2 := by linear_combination X ^ 2 * hSC
    linarith
  have hSX : 0 ≤ Sn * X := mul_nonneg hS.le hX
  have hsq' : (C * Y) ^ 2 ≤ (Sn * X) ^ 2 := by rw [mul_pow, mul_pow]; exact hsq
  have hab := abs_le_of_sq_le_sq' hsq' hSX
  exact ⟨hab.2, by linarith [hab.1]⟩

/-- A segment that avoids the centre and the ray of `z`, with both ends at angle more than `γ`
from `z`, keeps every point at angle more than `γ` from `z`. -/
theorem lsp_cone {c z a d : P} {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < Real.pi / 2) (hz : z ≠ c)
    (hseg : ∀ y ∈ segment ℝ a d, y ≠ c ∧ ¬ SameRay ℝ (y - c) (z - c))
    (ha : γ < EuclideanGeometry.angle a c z) (hd : γ < EuclideanGeometry.angle d c z) :
    ∀ y ∈ segment ℝ a d, γ < EuclideanGeometry.angle y c z := by
  intro q hq
  by_contra hle
  push Not at hle
  have hC : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ⟩
  have hS : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith [Real.pi_pos])
  set u := z - c with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hz
  obtain ⟨hq1, hq2⟩ := lsp_lin_of_cone hγ0 hγ hle
  obtain ⟨hqc, hqr⟩ := hseg q hq
  -- the side of `q`
  have hY : cross u (q - c) ≠ 0 := by
    intro hY0
    rw [hY0] at hq1 hq2
    have hX : 0 ≤ dot u (q - c) := by nlinarith
    rcases hX.lt_or_eq with hX | hX
    · exact hqr (hxd_line_sameRay (v := u) (s := 1) hY0 (hxd_cross_self u)
        (by linarith) (by have := hxd_dot_self_pos hu0; linarith))
    · exact hqc (sub_eq_zero.mp (hxd_eq_zero hu0 hY0 hX.symm))
  obtain ⟨σ, hσ, hσY⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * cross u (q - c) := by
    rcases lt_or_gt_of_ne hY with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set g : P → ℝ := fun p =>
    Real.sin γ * dot u (p - c) - σ * Real.cos γ * cross u (p - c) with hg
  have hgq : 0 ≤ g q := by
    simp only [hg]
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  -- each end gives a point of negative `g` between it and `q`
  have side : ∀ e ∈ segment ℝ a d, γ < EuclideanGeometry.angle e c z →
      ∃ p ∈ segment ℝ e q, g p < 0 := by
    intro e he hge
    by_cases hge0 : g e < 0
    · exact ⟨e, left_mem_segment ℝ e q, hge0⟩
    · push Not at hge0
      have hec := (hseg e he).1
      have hnot : ¬ (Real.cos γ * cross u (e - c) ≤ Real.sin γ * dot u (e - c) ∧
          -(Real.cos γ * cross u (e - c)) ≤ Real.sin γ * dot u (e - c)) := fun h =>
        absurd (lsp_cone_of_lin hγ0 hγ hec hz h.1 h.2) (not_le.mpr hge)
      have hσe : σ * cross u (e - c) < 0 := by
        simp only [hg] at hge0
        by_contra hpos
        push Not at hpos
        apply hnot
        rcases hσ with rfl | rfl
        · constructor <;> nlinarith
        · constructor <;> nlinarith
      obtain ⟨w, hw, hw0⟩ := hxd_seg_cross (v := σ • u) (c := c) (x := q) (q := e)
        (by rw [cross_smul_left]; exact hσY) (by rw [cross_smul_left]; exact hσe.le)
      rw [cross_smul_left] at hw0
      have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have hYw : cross u (w - c) = 0 := by
        rcases mul_eq_zero.mp hw0 with h | h
        · exact absurd h hσ0
        · exact h
      have hwad : w ∈ segment ℝ a d :=
        (convex_segment a d).segment_subset hq he (by rw [segment_symm]; exact
          (segment_symm ℝ q e) ▸ hw)
      obtain ⟨hwc, hwr⟩ := hseg w hwad
      have hXw : dot u (w - c) < 0 := by
        rcases lt_trichotomy (dot u (w - c)) 0 with h | h | h
        · exact h
        · exact absurd (sub_eq_zero.mp (hxd_eq_zero hu0 hYw h)) hwc
        · exact absurd (hxd_line_sameRay (v := u) (s := 1) hYw (hxd_cross_self u)
            (by linarith) (by have := hxd_dot_self_pos hu0; linarith)) hwr
      refine ⟨w, by rw [segment_symm]; exact hw, ?_⟩
      simp only [hg, hYw, mul_zero, sub_zero]
      nlinarith
  obtain ⟨p1, hp1, hg1⟩ := side a (left_mem_segment ℝ a d) ha
  obtain ⟨p2, hp2, hg2⟩ := side d (right_mem_segment ℝ a d) hd
  have w1 : Wbtw ℝ p1 q d :=
    (mem_segment_iff_wbtw.mp hq).trans_left_right (mem_segment_iff_wbtw.mp hp1)
  have w2 : Wbtw ℝ p2 q p1 := w1.symm.trans_left_right (mem_segment_iff_wbtw.mp hp2)
  obtain ⟨s, t, hs, ht, hst, hqe⟩ := mem_segment_iff_wbtw.mpr w2.symm
  have hlin : g q = s * g p1 + t * g p2 := by
    simp only [hg]
    rw [hxd_seg_sub hst hqe, hxd_dot_comb, hxd_cross_comb]
    ring
  have : s * g p1 + t * g p2 < 0 := by
    rcases eq_or_lt_of_le hs with hs0 | hs0
    · rw [← hs0] at hst ⊢
      have : t = 1 := by linarith
      rw [this]; linarith
    · nlinarith [mul_nonneg ht (le_of_lt (neg_pos.mpr hg2))]
  linarith

theorem lsp_angle_self {c a : P} (ha : a ≠ c) : EuclideanGeometry.angle a c a = 0 :=
  EuclideanGeometry.angle_self_of_ne ha

theorem lsp_angle_zero {c a b : P} (h : SameRay ℝ (a - c) (b - c)) (ha : a ≠ c) (hb : b ≠ c) :
    EuclideanGeometry.angle a c b = 0 := by
  rw [lsp_angle_dir b h ha hb]; exact lsp_angle_self hb

/-! ## Angular sectors (copy of the `fa_core` argument, kept local for the import closure) -/

theorem lsp_arg_dir {c y z : P} (h : SameRay ℝ (y - c) (z - c)) (hy : y ≠ c) (hz : z ≠ c) :
    argAt c y = argAt c z := by
  obtain ⟨r, hr, hre⟩ := h.symm.exists_pos_left (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hy)
  unfold argAt
  have : (⟨(y - c).ofLp 0, (y - c).ofLp 1⟩ : ℂ) = (r : ℂ) * ⟨(z - c).ofLp 0, (z - c).ofLp 1⟩ := by
    rw [← hre]; apply Complex.ext <;> simp
  rw [this, Complex.arg_real_mul _ hr]

theorem lsp_cw_of_mul {c x y : P} {Q : ℂ} (hx : x ≠ c) (hQ : Q ≠ 0)
    (h : zc (y - c) = zc (x - c) * Q) :
    cw c x y = toIcoMod Real.two_pi_pos 0 (-Complex.arg Q) := by
  have hX : zc (x - c) ≠ 0 := zc_ne (sub_ne_zero.mpr hx)
  have hA := Complex.arg_mul_coe_angle hX hQ
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hA
  obtain ⟨k, hk⟩ := hA
  show toIcoMod Real.two_pi_pos 0 (Complex.arg (zc (x - c)) - Complex.arg (zc (y - c))) = _
  rw [h]
  refine (toIcoMod_eq_toIcoMod Real.two_pi_pos).2 ⟨k, ?_⟩
  rw [zsmul_eq_mul]
  linear_combination hk

theorem lsp_zc_comb (u v : P) (s t : ℝ) : zc (s • u + t • v) = (s : ℂ) * zc u + (t : ℂ) * zc v := by
  apply Complex.ext <;> simp [zc]

theorem lsp_sector_core {c a b : P} (ha : a ≠ c) (hb : b ≠ c) (hπ : cw c a b < Real.pi) :
    ∀ y ∈ segment ℝ a b, y ≠ c ∧ cw c a y ≤ cw c a b := by
  have hX : zc (a - c) ≠ 0 := zc_ne (sub_ne_zero.mpr ha)
  have hD : zc (b - c) ≠ 0 := zc_ne (sub_ne_zero.mpr hb)
  obtain ⟨ω, hXD⟩ : ∃ ω, zc (a - c) * ω = zc (b - c) :=
    ⟨(zc (a - c))⁻¹ * zc (b - c), by rw [← mul_assoc, mul_inv_cancel₀ hX, one_mul]⟩
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hXD
    exact hD hXD.symm
  have hβω := lsp_cw_of_mul ha hω0 hXD.symm
  obtain ⟨hβ0, -⟩ := ucf_cw_mem c a b
  have hargω : Complex.arg ω ≤ 0 := by
    by_contra h
    have h' : 0 < Complex.arg ω := not_le.1 h
    rw [ucf_tm_neg (by linarith [Complex.arg_le_pi ω]) (by linarith)] at hβω
    linarith [Complex.arg_le_pi ω]
  have hβ : cw c a b = -Complex.arg ω := by
    rw [hβω]
    exact ucf_tm_nonneg (by linarith) (by linarith [Complex.neg_pi_lt_arg ω, Real.pi_pos])
  have hωpos : ω.im < 0 ∨ (ω.im = 0 ∧ 0 < ω.re) := by
    rcases lt_trichotomy ω.im 0 with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases lt_trichotomy ω.re 0 with h' | h' | h'
      · have := Complex.arg_eq_pi_iff.2 ⟨h', h⟩
        linarith [Real.pi_pos]
      · exact absurd (Complex.ext (by simp [h']) (by simp [h])) hω0
      · exact h'
    · have h1 := Complex.arg_nonneg_iff.2 h.le
      have h2 := Complex.arg_eq_zero_iff.1 (le_antisymm hargω h1)
      linarith [h2.2]
  have hωim : ω.im ≤ 0 := by rcases hωpos with h | ⟨h, -⟩ <;> linarith
  rintro y ⟨p, q, hp, hq, hpq, rfl⟩
  have hre : ((p : ℂ) + (q : ℂ) * ω).re = p + q * ω.re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have him : ((p : ℂ) + (q : ℂ) * ω).im = q * ω.im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, zero_add]
  have hQ : ((p : ℂ) + (q : ℂ) * ω).im < 0 ∨
      (((p : ℂ) + (q : ℂ) * ω).im = 0 ∧ 0 < ((p : ℂ) + (q : ℂ) * ω).re) := by
    rw [hre, him]
    rcases eq_or_lt_of_le hq with hq0 | hqpos
    · right
      rw [← hq0]
      exact ⟨by ring, by linarith⟩
    · rcases hωpos with h | ⟨h, h'⟩
      · exact Or.inl (mul_neg_of_pos_of_neg hqpos h)
      · right
        rw [h, mul_zero]
        exact ⟨rfl, by have := mul_pos hqpos h'; linarith⟩
  have hQ0 : ((p : ℂ) + (q : ℂ) * ω) ≠ 0 := by
    intro h0
    rw [h0] at hQ
    simp at hQ
  have hy : zc (p • a + q • b - c) = zc (a - c) * ((p : ℂ) + (q : ℂ) * ω) := by
    rw [hxd_seg_sub hpq rfl, lsp_zc_comb, ← hXD]; ring
  have hyc : p • a + q • b ≠ c := by
    intro h0
    have h1 : zc (p • a + q • b - c) = 0 := by
      rw [h0, sub_self]; apply Complex.ext <;> simp [zc]
    rw [hy] at h1
    exact mul_ne_zero hX hQ0 h1
  have hcw := lsp_cw_of_mul ha hQ0 hy
  rw [ucf_tm_nonneg (by
      rcases hQ with h | ⟨h, h'⟩
      · linarith [Complex.arg_neg_iff.2 h]
      · linarith [(Complex.arg_eq_zero_iff.2 ⟨h'.le, h⟩)])
    (by linarith [Complex.neg_pi_lt_arg ((p : ℂ) + (q : ℂ) * ω), Real.pi_pos])] at hcw
  have hQR : ω * ((p : ℂ) * ω⁻¹ + q) = (p : ℂ) + (q : ℂ) * ω := by
    linear_combination (p : ℂ) * mul_inv_cancel₀ hω0
  have hR0 : ((p : ℂ) * ω⁻¹ + q) ≠ 0 := by
    intro h0
    apply hQ0
    rw [← hQR, h0, mul_zero]
  have hRim' : ((p : ℂ) * ω⁻¹ + q).im = p * (-ω.im / Complex.normSq ω) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.inv_im]
  have hRim : 0 ≤ ((p : ℂ) * ω⁻¹ + q).im := by
    rw [hRim']
    exact mul_nonneg hp (div_nonneg (by linarith) (Complex.normSq_nonneg ω))
  have hRarg := Complex.arg_nonneg_iff.2 hRim
  have hsum := Complex.arg_mul hω0 hR0
    ⟨by linarith [Complex.neg_pi_lt_arg ω], by linarith [Complex.arg_le_pi ((p : ℂ) * ω⁻¹ + q)]⟩
  rw [hQR] at hsum
  refine ⟨hyc, ?_⟩
  rw [hcw, hβ]
  linarith

theorem lsp_cw_cross {c x y : P} (h : Real.pi ≤ cw c x y) : 0 ≤ cross (x - c) (y - c) := by
  obtain ⟨A, B, hA, hB, hcr, -⟩ := cw_cross_dot_trig c x y
  obtain ⟨-, hm2⟩ := ucf_cw_mem c x y
  have hs : Real.sin (cw c x y) ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := cw c x y - Real.pi) (by linarith)
      (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  rw [hcr]
  nlinarith [mul_nonneg hA hB]

/-- A leg inside one main sector of the other robots meets no other robot's ray (and avoids the
centre), when the configuration is not Half-disk. -/
theorem lsp_sector_free {S : Finset P} {x q : P} (hxc : x ≠ center S) (hqc : q ≠ center S)
    (hSc : ∀ z ∈ S, z ≠ center S) (hhalf : ¬ IsHalfDisk S)
    (hss : SameSector (center S) (S.erase x) x q) :
    ∀ y ∈ segment ℝ x q, y ≠ center S ∧
      ∀ z ∈ S, z ≠ x → ¬ SameRay ℝ (y - center S) (z - center S) := by
  rcases hss with h1 | h1
  · have hπ : cw (center S) x q < Real.pi := by
      by_contra hge
      push Not at hge
      apply hhalf
      refine ⟨-(x - center S), neg_ne_zero.mpr (sub_ne_zero.mpr hxc), fun e he => ?_⟩
      rw [hxd_cross_neg]
      by_cases hex : e = x
      · rw [hex, hxd_cross_self, neg_zero]
      · have := lsp_cw_cross (le_of_lt (lt_of_le_of_lt hge
          (h1 e (Finset.mem_erase.mpr ⟨hex, he⟩))))
        linarith
    intro y hy
    obtain ⟨hyc, hle⟩ := lsp_sector_core hxc hqc hπ y hy
    refine ⟨hyc, fun z hz hzx hr => ?_⟩
    have := h1 z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
    have heq : cw (center S) x y = cw (center S) x z := by
      unfold cw; rw [lsp_arg_dir hr hyc (hSc z hz)]
    linarith
  · have hπ : cw (center S) q x < Real.pi := by
      by_contra hge
      push Not at hge
      apply hhalf
      refine ⟨-(q - center S), neg_ne_zero.mpr (sub_ne_zero.mpr hqc), fun e he => ?_⟩
      rw [hxd_cross_neg]
      by_cases hex : e = x
      · rw [hex]
        have := lsp_cw_cross hge
        linarith
      · have := lsp_cw_cross (le_of_lt (lt_of_le_of_lt hge
          (h1 e (Finset.mem_erase.mpr ⟨hex, he⟩))))
        linarith
    intro y hy
    rw [segment_symm] at hy
    obtain ⟨hyc, hle⟩ := lsp_sector_core hqc hxc hπ y hy
    refine ⟨hyc, fun z hz hzx hr => ?_⟩
    have := h1 z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
    have heq : cw (center S) q y = cw (center S) q z := by
      unfold cw; rw [lsp_arg_dir hr hyc (hSc z hz)]
    linarith

/-! ## The run invariant over positions and pending ends -/

/-- The run invariant behind `LegsSep` (positions `p`, pending ends `d`, positions `P0` at `t4`,
centre `c`, radius `R`): Sep; robots off their ray of `t4` are co-radial with nobody and their legs
stay off that ray; a non-radial leg either starts strictly inside `SED/3` from a robot co-radial
with nobody, or starts at the closest robot of its ray and stays wide of the robots on their rays
of `t4`; a radial leg moving inwards inside `SED/3` belongs to a robot co-radial with nobody. -/
def LSInv {n : ℕ} (c : P) (R : ℝ) (P0 p d : Fin n → P) : Prop :=
  (∀ i j, i ≠ j → ∀ q ∈ segment ℝ (p i) (d i), ∀ q' ∈ segment ℝ (p j) (d j),
      SameRay ℝ (q - c) (q' - c) → SameRay ℝ (q - c) (p i - c) ∧ SameRay ℝ (q' - c) (p j - c)) ∧
  (∀ k, ¬ SameRay ℝ (p k - c) (P0 k - c) → ∀ j, j ≠ k → ¬ SameRay ℝ (p j - c) (p k - c)) ∧
  (∀ k, ¬ SameRay ℝ (p k - c) (P0 k - c) →
      ∀ y ∈ segment ℝ (p k) (d k), ¬ SameRay ℝ (y - c) (P0 k - c)) ∧
  (∀ i, ¬ SameRay ℝ (d i - c) (p i - c) →
    (dist (p i) c < R / 3 ∧ ∀ j, j ≠ i → ¬ SameRay ℝ (p j - c) (p i - c)) ∨
    ((∀ j, j ≠ i → SameRay ℝ (p j - c) (p i - c) → dist (p i) c < dist (p j) c) ∧
      ∀ k, SameRay ℝ (p k - c) (P0 k - c) → ¬ SameRay ℝ (p k - c) (p i - c) →
        EuclideanGeometry.angle (p i) c (p k) < 3 * EuclideanGeometry.angle (d i) c (p k))) ∧
  (∀ j, SameRay ℝ (d j - c) (p j - c) → dist (d j) c < dist (p j) c → dist (p j) c ≤ R / 3 →
    ∀ k, k ≠ j → ¬ SameRay ℝ (p k - c) (p j - c))

/-- Facts available at every time of `[t4, t1]` (from `HXDInv`, `HXOInv` and collision freedom). -/
structure LSEnv {n : ℕ} (c : P) (R : ℝ) (p d : Fin n → P) : Prop where
  away : ∀ i, ∀ y ∈ segment ℝ (p i) (d i), y ≠ c
  inj : Function.Injective p
  inner : ∀ i, dist (p i) c ≤ R / 3 → dist (d i) c ≤ R / 3
  outer : ∀ i, R / 3 < dist (p i) c →
    d i ∈ segment ℝ (p i) (c + (R / 3 / dist (p i) c) • (p i - c))
  hR : 0 < R

theorem ls_pc {n : ℕ} {c : P} {R : ℝ} {p d : Fin n → P} (E : LSEnv c R p d) (i : Fin n) :
    p i ≠ c :=
  E.away i (p i) (left_mem_segment ℝ _ _)

theorem ls_nonrad_in {n : ℕ} {c : P} {R : ℝ} {p d : Fin n → P} (E : LSEnv c R p d) {i : Fin n}
    (hnr : ¬ SameRay ℝ (d i - c) (p i - c)) : dist (p i) c ≤ R / 3 := by
  by_contra h
  push Not at h
  apply hnr
  obtain ⟨a, b, ha, hb, -, he⟩ := rif_seg_ray (E.outer i h)
  rw [he]
  exact SameRay.sameRay_nonneg_smul_left _
    (add_nonneg ha (mul_nonneg hb (div_nonneg (by linarith [E.hR]) dist_nonneg)))

theorem ls_out_ge {n : ℕ} {c : P} {R : ℝ} {p d : Fin n → P} (E : LSEnv c R p d) {i : Fin n}
    (h : R / 3 < dist (p i) c) {q : P} (hq : q ∈ segment ℝ (p i) (d i)) :
    R / 3 ≤ dist q c := by
  have hpc : 0 < dist (p i) c := lt_trans (by linarith [E.hR]) h
  have hq' : q ∈ segment ℝ (p i) (c + (R / 3 / dist (p i) c) • (p i - c)) :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (E.outer i h) hq
  obtain ⟨a, b, ha, hb, hab, he⟩ := rif_seg_ray hq'
  have hk : R / 3 / dist (p i) c ≤ 1 := (div_le_one hpc).mpr h.le
  have hk0 : 0 ≤ R / 3 / dist (p i) c := div_nonneg (by linarith [E.hR]) hpc.le
  have hdq : dist q c = (a + b * (R / 3 / dist (p i) c)) * dist (p i) c := by
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
  rw [hdq]
  have h2 : R / 3 / dist (p i) c * dist (p i) c = R / 3 := div_mul_cancel₀ _ hpc.ne'
  have hb' : b = 1 - a := by linarith
  rw [hb']
  nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.2 hk)) hpc.le]

theorem ls_conj1 {n : ℕ} {c : P} {R : ℝ} {P0 p d : Fin n → P} (E : LSEnv c R p d)
    (J : LSInv c R P0 p d) {i : Fin n} (hnr : ¬ SameRay ℝ (d i - c) (p i - c))
    (hcl : ∀ j, j ≠ i → SameRay ℝ (p j - c) (p i - c) → dist (p i) c < dist (p j) c)
    {j : Fin n} (hji : j ≠ i) {q : P} (hq : q ∈ segment ℝ (p j) (d j))
    (hd : SameRay ℝ (q - c) (p i - c)) : dist (p i) c ≤ dist q c := by
  have hqc := E.away j q hq
  have h1 := (J.1 j i hji q hq (p i) (left_mem_segment ℝ _ _) hd).1
  have hji' : SameRay ℝ (p j - c) (p i - c) := lsp_trans h1.symm hd hqc
  have hlt := hcl j hji hji'
  by_cases hrj : SameRay ℝ (d j - c) (p j - c)
  · by_cases hout : R / 3 < dist (p j) c
    · exact le_trans (ls_nonrad_in E hnr) (ls_out_ge E hout hq)
    · by_cases hdl : dist (d j) c < dist (p j) c
      · exact absurd hji'.symm (J.2.2.2.2 j hrj hdl (not_lt.mp hout) i (Ne.symm hji))
      · have := lsp_seg_min hrj (ls_pc E j) hq
        rw [min_eq_left (not_lt.mp hdl)] at this
        linarith
  · rw [lsp_only_start hrj (E.away j) hq h1]
    exact hlt.le

/-- One event moves one robot `m` along its leg; the pending ends stay. -/
theorem ls_move {n : ℕ} {c : P} {R : ℝ} {P0 p p' d : Fin n → P} (hP0 : ∀ k, P0 k ≠ c)
    (E : LSEnv c R p d) (E' : LSEnv c R p' d) (J : LSInv c R P0 p d) (m : Fin n)
    (hm : p' m ∈ segment ℝ (p m) (d m)) (hother : ∀ j, j ≠ m → p' j = p j) :
    LSInv c R P0 p' d := by
  by_cases hsame : p' m = p m
  · have : p' = p := funext fun j => by
      by_cases hj : j = m
      · rw [hj]; exact hsame
      · exact hother j hj
    rw [this]; exact J
  have J0 := J
  obtain ⟨Sep, J2, J6, J3, J5⟩ := J
  have hpm := ls_pc E m
  have hp'm := ls_pc E' m
  have K3 : SameRay ℝ (d m - c) (p m - c) → SameRay ℝ (p' m - c) (p m - c) := fun h =>
    lsp_seg_ray h hm
  have K4 : ∀ j, j ≠ m → SameRay ℝ (p' m - c) (p j - c) →
      SameRay ℝ (d m - c) (p m - c) ∧ SameRay ℝ (p m - c) (p j - c) := by
    intro j hj h
    have h1 := (Sep m j (Ne.symm hj) (p' m) hm (p j) (left_mem_segment ℝ _ _) h).1
    by_cases hr : SameRay ℝ (d m - c) (p m - c)
    · exact ⟨hr, lsp_trans h1.symm h hp'm⟩
    · exact absurd (lsp_only_start hr (E.away m) hm h1) hsame
  have Hsub : ∀ i, ∀ q ∈ segment ℝ (p' i) (d i), q ∈ segment ℝ (p i) (d i) := by
    intro i q hq
    by_cases hi : i = m
    · rw [hi] at hq ⊢
      exact (convex_segment _ _).segment_subset hm (right_mem_segment ℝ _ _) hq
    · rwa [hother i hi] at hq
  have Hray : ∀ i, ∀ q ∈ segment ℝ (p' i) (d i), SameRay ℝ (q - c) (p i - c) →
      SameRay ℝ (q - c) (p' i - c) := by
    intro i q hq h
    by_cases hi : i = m
    · rw [hi] at hq h ⊢
      by_cases hr : SameRay ℝ (d m - c) (p m - c)
      · exact lsp_trans h (K3 hr).symm hpm
      · exact absurd (lsp_only_start hr (E.away m) (Hsub m q hq) h) (lsp_not_back hm hsame hq)
    · rwa [hother i hi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij q hq q' hq' h
    obtain ⟨h1, h2⟩ := Sep i j hij q (Hsub i q hq) q' (Hsub j q' hq') h
    exact ⟨Hray i q hq h1, Hray j q' hq' h2⟩
  · intro k hk j hjk hjr
    by_cases hkm : k = m
    · subst hkm
      rw [hother j hjk] at hjr
      obtain ⟨hr, hjk'⟩ := K4 j hjk hjr.symm
      have hoff : ¬ SameRay ℝ (p k - c) (P0 k - c) := fun hon => hk (lsp_trans (K3 hr) hon hpm)
      exact J2 k hoff j hjk hjk'.symm
    · rw [hother k hkm] at hk hjr
      by_cases hjm : j = m
      · subst hjm
        obtain ⟨-, hjk'⟩ := K4 k hkm hjr
        exact J2 k hk j hjk hjk'
      · rw [hother j hjm] at hjr
        exact J2 k hk j hjk hjr
  · intro k hk y hy
    by_cases hkm : k = m
    · subst hkm
      by_cases hon : SameRay ℝ (p k - c) (P0 k - c)
      · by_cases hr : SameRay ℝ (d k - c) (p k - c)
        · exact absurd (lsp_trans (K3 hr) hon hpm) hk
        · intro hyP
          have hyk : SameRay ℝ (y - c) (p k - c) := lsp_trans hyP hon.symm (hP0 k)
          exact lsp_not_back hm hsame hy (lsp_only_start hr (E.away k) (Hsub k y hy) hyk)
      · exact J6 k hon y (Hsub k y hy)
    · rw [hother k hkm] at hk hy
      exact J6 k hk y hy
  · intro i hnr'
    by_cases him : i = m
    · subst him
      have hnr : ¬ SameRay ℝ (d i - c) (p i - c) := fun hr =>
        hnr' (lsp_trans hr (K3 hr).symm hpm)
      left
      have hne : p' i ≠ d i := fun h => hnr' (by rw [h])
      refine ⟨hxo_strict (ls_nonrad_in E hnr) (E.inner i (ls_nonrad_in E hnr)) hm hsame hne, ?_⟩
      intro j hji hjr
      rw [hother j hji] at hjr
      exact hnr (K4 j hji hjr.symm).1
    · rw [hother i him] at hnr' ⊢
      rcases J3 i hnr' with ⟨hlt, hiso⟩ | ⟨hcl, hang⟩
      · left
        refine ⟨hlt, fun j hji hjr => ?_⟩
        by_cases hjm : j = m
        · subst hjm
          exact hiso j hji (K4 i him hjr).2
        · rw [hother j hjm] at hjr
          exact hiso j hji hjr
      · right
        refine ⟨fun j hji hjr => ?_, fun k hk hki => ?_⟩
        · by_cases hjm : j = m
          · subst hjm
            have hle := ls_conj1 E J0 hnr' hcl hji hm hjr
            refine lt_of_le_of_ne hle fun heq => ?_
            have := hxo_ray_eq (ls_pc E i) hjr.symm heq
            exact hji (E'.inj (show p' i = p' j by rw [hother i him]; exact this)).symm
          · rw [hother j hjm] at hjr ⊢
            exact hcl j hji hjr
        · by_cases hkm : k = m
          · subst hkm
            by_cases hr : SameRay ℝ (d k - c) (p k - c)
            · have h3 := K3 hr
              have hon : SameRay ℝ (p k - c) (P0 k - c) := lsp_trans h3.symm hk hp'm
              have hki' : ¬ SameRay ℝ (p k - c) (p i - c) := fun h => hki (lsp_trans h3 h hpm)
              have := hang k hon hki'
              rw [EuclideanGeometry.angle_comm (p i) c (p' k),
                EuclideanGeometry.angle_comm (d i) c (p' k),
                lsp_angle_dir (p i) h3 hp'm hpm, lsp_angle_dir (d i) h3 hp'm hpm,
                EuclideanGeometry.angle_comm (p k) c (p i),
                EuclideanGeometry.angle_comm (p k) c (d i)]
              exact this
            · exfalso
              by_cases hon : SameRay ℝ (p k - c) (P0 k - c)
              · exact hsame (lsp_only_start hr (E.away k) hm (lsp_trans hk hon.symm (hP0 k)))
              · exact J6 k hon (p' k) hm hk
          · rw [hother k hkm] at hk hki ⊢
            exact hang k hk hki
  · intro j hrj hdl hle k hkj hkr
    by_cases hjm : j = m
    · subst hjm
      by_cases hr : SameRay ℝ (d j - c) (p j - c)
      · have hdp : dist (d j) c < dist (p j) c := by
          by_contra hge
          push Not at hge
          have := rif_seg_le hge (le_refl _) hm
          linarith
        have hpin : dist (p j) c ≤ R / 3 := by
          by_contra hout
          push Not at hout
          have := ls_out_ge E hout (right_mem_segment ℝ _ _)
          linarith
        rw [hother k hkj] at hkr
        exact J5 j hr hdp hpin k hkj (lsp_trans hkr (K3 hr) hp'm)
      · rw [hother k hkj] at hkr
        exact hr (K4 k hkj hkr.symm).1
    · rw [hother j hjm] at hrj hdl hle hkr
      by_cases hkm : k = m
      · subst hkm
        exact J5 j hrj hdl hle k hkj (K4 j hjm hkr).2
      · rw [hother k hkm] at hkr
        exact J5 j hrj hdl hle k hkj hkr

/-- A fresh *Look* of the waiting robot `k` gives it a radial leg. -/
theorem ls_look_rad {n : ℕ} {c : P} {R : ℝ} {P0 p d d' : Fin n → P}
    (_E : LSEnv c R p d) (E' : LSEnv c R p d') (J : LSInv c R P0 p d) (k : Fin n)
    (hdk : d k = p k) (hother : ∀ j, j ≠ k → d' j = d j)
    (hrad : SameRay ℝ (d' k - c) (p k - c))
    (h5 : dist (d' k) c < dist (p k) c → dist (p k) c ≤ R / 3 →
      ∀ j, j ≠ k → ¬ SameRay ℝ (p j - c) (p k - c)) :
    LSInv c R P0 p d' := by
  obtain ⟨Sep, J2, J6, J3, J5⟩ := J
  have Lk : ∀ q ∈ segment ℝ (p k) (d' k), SameRay ℝ (q - c) (p k - c) ∧ q ≠ c :=
    fun q hq => ⟨lsp_seg_ray hrad hq, E'.away k q hq⟩
  have hkk : p k ∈ segment ℝ (p k) (d k) := left_mem_segment ℝ _ _
  refine ⟨?_, J2, ?_, ?_, ?_⟩
  · intro i j hij q hq q' hq' h
    by_cases hik : i = k
    · subst hik
      rw [hother j (Ne.symm hij)] at hq'
      obtain ⟨hqk, hqc⟩ := Lk q hq
      exact ⟨hqk, (Sep i j hij (p i) hkk q' hq' (lsp_trans hqk.symm h hqc)).2⟩
    · rw [hother i hik] at hq
      by_cases hjk : j = k
      · subst hjk
        obtain ⟨hqk, hqc⟩ := Lk q' hq'
        exact ⟨(Sep i j hij q hq (p j) hkk (lsp_trans h hqk hqc)).1, hqk⟩
      · rw [hother j hjk] at hq'
        exact Sep i j hij q hq q' hq' h
  · intro j hj y hy hyP
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨hyk, hyc⟩ := Lk y hy
      exact hj (lsp_trans hyk.symm hyP hyc)
    · rw [hother j hjk] at hy
      exact J6 j hj y hy hyP
  · intro i hnr
    by_cases hik : i = k
    · subst hik; exact absurd hrad hnr
    · rw [hother i hik] at hnr ⊢
      exact J3 i hnr
  · intro j hrj hdl hle
    by_cases hjk : j = k
    · subst hjk; exact h5 hdl hle
    · rw [hother j hjk] at hrj hdl
      exact J5 j hrj hdl hle

/-- A fresh *Look* of the waiting robot `k` gives it a Co-radial turn by `g / 3`, `g` the
smallest positive angle between robots. -/
theorem ls_look_turn {n : ℕ} {c : P} {R : ℝ} {P0 p d d' : Fin n → P}
    (E : LSEnv c R p d) (E' : LSEnv c R p d') (J : LSInv c R P0 p d) (k : Fin n)
    (hdk : d k = p k) (hother : ∀ j, j ≠ k → d' j = d j)
    {D : P} {g : ℝ} (hD : d' k ∈ segment ℝ (p k) D)
    (hθ : EuclideanGeometry.angle (p k) c D = g / 3) (hg0 : 0 < g) (hgπ : g ≤ Real.pi)
    (hgap : ∀ a b, ¬ SameRay ℝ (p a - c) (p b - c) → g ≤ EuclideanGeometry.angle (p a) c (p b))
    (hb1 : ∀ j, dist (p j) c < R / 3 → ∃ i, i ≠ j ∧ SameRay ℝ (p i - c) (p j - c))
    (hcl : ∀ j, j ≠ k → SameRay ℝ (p j - c) (p k - c) → dist (p k) c < dist (p j) c)
    (hco : ∃ j, j ≠ k ∧ SameRay ℝ (p j - c) (p k - c)) :
    LSInv c R P0 p d' := by
  have hpk := ls_pc E k
  have hγ0 : 0 < g / 3 := by linarith
  have hγ : g / 3 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hturn : ∀ y ∈ segment ℝ (p k) D, y ≠ c ∧ EuclideanGeometry.angle (p k) c y ≤ g / 3 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hxd_turn_seg hpk hy (by rw [hθ]; exact hγ)
    exact ⟨h1, hθ ▸ h2⟩
  have hDr : ¬ SameRay ℝ (D - c) (p k - c) := by
    intro h
    have hDc := (hturn D (right_mem_segment ℝ _ _)).1
    have h0 : EuclideanGeometry.angle (p k) c D = 0 :=
      lsp_angle_zero h.symm hpk hDc
    linarith
  have hsub : ∀ y ∈ segment ℝ (p k) (d' k), y ∈ segment ℝ (p k) D := fun y hy =>
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hD hy
  by_cases hrk : SameRay ℝ (d' k - c) (p k - c)
  · have hdk' : d' k = p k := lsp_only_start hDr (fun y hy => (hturn y hy).1) hD hrk
    exact ls_look_rad E E' J k hdk hother hrk
      (fun h => by rw [hdk'] at h; exact absurd h (lt_irrefl _))
  obtain ⟨Sep, J2, J6, J3, J5⟩ := J
  have T2 : SameRay ℝ (p k - c) (P0 k - c) := by
    by_contra hoff
    obtain ⟨j, hjk, hj⟩ := hco
    exact J2 k hoff j hjk hj
  have hkk : p k ∈ segment ℝ (p k) (d k) := left_mem_segment ℝ _ _
  have T3 : ∀ y ∈ segment ℝ (p k) (d' k), y ≠ p k → ¬ SameRay ℝ (y - c) (p k - c) :=
    fun y hy hyk h => hyk (lsp_only_start hrk (E'.away k) hy h)
  have core : ∀ y ∈ segment ℝ (p k) (d' k), y ≠ p k → ∀ m, m ≠ k →
      ∀ q ∈ segment ℝ (p m) (d m), ¬ SameRay ℝ (y - c) (q - c) := by
    intro y hy hyk m hmk q hq h
    have hyc := E'.away k y hy
    have hqc := E.away m q hq
    have hang_y : EuclideanGeometry.angle (p k) c y ≤ g / 3 := (hturn y (hsub y hy)).2
    by_cases hrm : SameRay ℝ (d m - c) (p m - c)
    · have hym : SameRay ℝ (y - c) (p m - c) := lsp_trans h (lsp_seg_ray hrm hq) hqc
      by_cases hmk' : SameRay ℝ (p m - c) (p k - c)
      · exact T3 y hy hyk (lsp_trans hym hmk' (ls_pc E m))
      · have hg := hgap m k hmk'
        have htri := EuclideanGeometry.angle_le_angle_add_angle c (p k) y (p m)
        have h0 : EuclideanGeometry.angle y c (p m) = 0 := lsp_angle_zero hym hyc (ls_pc E m)
        rw [EuclideanGeometry.angle_comm (p m) c (p k)] at hg
        linarith
    · rcases J3 m hrm with ⟨hlt, hiso⟩ | ⟨hclm, hangm⟩
      · obtain ⟨i, him, hi⟩ := hb1 m hlt
        exact hiso i him hi
      · by_cases hkm : SameRay ℝ (p k - c) (p m - c)
        · have h1 := hclm k (Ne.symm hmk) hkm
          have h2 := hcl m hmk hkm.symm
          linarith
        · have hA := hangm k T2 hkm
          have hmk' : ¬ SameRay ℝ (p m - c) (p k - c) := fun h => hkm h.symm
          have hg := hgap m k hmk'
          have hcone := lsp_cone hγ0 hγ hpk (a := p m) (d := d m)
            (fun y' hy' => ⟨E.away m y' hy', fun hr => by
              by_cases hy'm : y' = p m
              · rw [hy'm] at hr; exact hmk' hr
              · exact hy'm (lsp_only_start hrm (E.away m) hy'
                  (Sep m k hmk y' hy' (p k) hkk hr).1)⟩)
            (by linarith) (by linarith) q hq
          have heq : EuclideanGeometry.angle q c (p k) = EuclideanGeometry.angle y c (p k) :=
            lsp_angle_dir (p k) h.symm hqc hyc
          rw [heq, EuclideanGeometry.angle_comm] at hcone
          linarith
  refine ⟨?_, J2, ?_, ?_, ?_⟩
  · intro i j hij q hq q' hq' h
    by_cases hik : i = k
    · subst hik
      rw [hother j (Ne.symm hij)] at hq'
      by_cases hqi : q = p i
      · rw [hqi] at h ⊢
        exact ⟨SameRay.rfl, (Sep i j hij (p i) hkk q' hq' h).2⟩
      · exact absurd h (core q hq hqi j (Ne.symm hij) q' hq')
    · rw [hother i hik] at hq
      by_cases hjk : j = k
      · subst hjk
        by_cases hqj : q' = p j
        · rw [hqj] at h ⊢
          exact ⟨(Sep i j hij q hq (p j) hkk h).1, SameRay.rfl⟩
        · exact absurd h.symm (core q' hq' hqj i hik q hq)
      · rw [hother j hjk] at hq'
        exact Sep i j hij q hq q' hq' h
  · intro j hj y hy
    by_cases hjk : j = k
    · subst hjk; exact absurd T2 hj
    · rw [hother j hjk] at hy; exact J6 j hj y hy
  · intro i hnr
    by_cases hik : i = k
    · subst hik
      right
      refine ⟨hcl, fun m _ hmi => ?_⟩
      have hmi' : ¬ SameRay ℝ (p i - c) (p m - c) := fun h => hmi h.symm
      have hg := hgap i m hmi'
      have htri := EuclideanGeometry.angle_le_angle_add_angle c (p i) (d' i) (p m)
      have hdk2 := (hturn (d' i) hD).2
      linarith
    · rw [hother i hik] at hnr ⊢
      exact J3 i hnr
  · intro j hrj hdl hle
    by_cases hjk : j = k
    · subst hjk; exact absurd hrj hrk
    · rw [hother j hjk] at hrj hdl
      exact J5 j hrj hdl hle

/-- Procedure Co-radial (p. 36) in a Co-radial configuration that is not Regular, Pre-regular,
Central or Half-disk, with the branch conditions kept for the turn (variant of `hxo_dest`). -/
theorem lsp_dest {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} {S : Finset P} {x D : P}
    (hreg : ¬ IsRegular S) (hpre : ¬ IsPreRegular S) (hcentral : ¬ IsCentral S)
    (hhalf : ¬ IsHalfDisk S) (hco : IsCoRadial S) (hD : D ∈ genDest W Fs Cr S x) :
    D = x ∨ (D = antiFoot S x ∧ InInt3 S x) ∨ (D = antiFoot S x ∧ ¬ InSED3 S x) ∨
      (D ∈ turnPts S x (minGap S / 3) ∧ ClosestCoRadial S x ∧
        ¬ ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y) := by
  classical
  have hstep : genStep W Fs Cr S x = coRadialDest S x := by
    simp [genStep, hreg, hpre, hcentral, hhalf, hco]
  rw [genDest, hstep, orStay] at hD
  split_ifs at hD
  · unfold coRadialDest at hD
    by_cases h1 : ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y
    · simp only [h1, ↓reduceIte] at hD
      by_cases h2 : ¬ IsCoRadialPt S x ∧ InInt3 S x
      · simp only [h2] at hD
        exact Or.inr (Or.inl ⟨Set.mem_singleton_iff.mp hD, h2.2⟩)
      · simp only [h2] at hD
        exact Or.inl (Set.mem_singleton_iff.mp hD)
    · simp only [h1, ↓reduceIte] at hD
      by_cases h3 : ∃ y ∈ S, ClosestCoRadial S y ∧ ¬ InSED3 S y
      · simp only [h3, ↓reduceIte] at hD
        by_cases h4 : ClosestCoRadial S x ∧ ¬ InSED3 S x
        · simp only [h4] at hD
          exact Or.inr (Or.inr (Or.inl ⟨Set.mem_singleton_iff.mp hD, h4.2⟩))
        · simp only [h4] at hD
          exact Or.inl (Set.mem_singleton_iff.mp hD)
      · simp only [h3, ↓reduceIte] at hD
        by_cases h5 : ClosestCoRadial S x
        · simp only [h5, ↓reduceIte] at hD
          exact Or.inr (Or.inr (Or.inr ⟨hD, h5, h1⟩))
        · simp only [h5, ↓reduceIte] at hD
          exact Or.inl (Set.mem_singleton_iff.mp hD)
  · exact Or.inl (Set.mem_singleton_iff.mp hD)

/-- The leg classes of `HalfExitAt`, in the form used by the invariant. -/
theorem ls_classes {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 : ℕ} (hx : HalfExitAt r t4)
    (E : LSEnv (center (cfgAt r t4)) (radius (cfgAt r t4)) (r.posAt t4) (pcPend r t4)) (i : Fin n) :
    pcPend r t4 i = r.posAt t4 i ∨
    (InInt3 (cfgAt r t4) (r.posAt t4 i) ∧ ∀ y ∈ segment ℝ (r.posAt t4 i) (pcPend r t4 i),
      ∀ j, j ≠ i → ¬ SameRay ℝ (y - center (cfgAt r t4)) (r.posAt t4 j - center (cfgAt r t4))) ∨
    ((∀ y ∈ segment ℝ (r.posAt t4 i) (pcPend r t4 i), y ≠ r.posAt t4 i →
      ∀ j, j ≠ i → ¬ SameRay ℝ (y - center (cfgAt r t4)) (r.posAt t4 j - center (cfgAt r t4))) ∧
      (¬ InInt3 (cfgAt r t4) (r.posAt t4 i) → IsCoRadialPt (cfgAt r t4) (r.posAt t4 i))) ∨
    pcPend r t4 i ∈ segment ℝ (r.posAt t4 i) (center (cfgAt r t4) +
      (radius (cfgAt r t4) / 3 / dist (r.posAt t4 i) (center (cfgAt r t4))) •
        (r.posAt t4 i - center (cfgAt r t4))) := by
  set S := cfgAt r t4 with hS
  have hne : ∀ j, j ≠ i → r.posAt t4 j ≠ r.posAt t4 i := fun j hj h => hj (hI t4 h)
  have hSc : ∀ z ∈ S, z ≠ center S := by
    intro z hz
    obtain ⟨k, rfl⟩ := rif_cfg r t4 hz
    exact ls_pc E k
  rcases hx.2.2.1 i with hfr | ⟨hxc, hint, q, hq, hdq, hss⟩ | ⟨hli, hcl⟩ | ⟨e, he, hex, hesec, hsr, hdseg⟩
  · exact Or.inl hfr
  · have hqc : q ≠ center S := by
      intro h
      have h' : dist q (center S) = radius S / 3 := hq
      rw [h, dist_self] at h'
      linarith [E.hR]
    have hfree := lsp_sector_free hxc hqc hSc hx.2.1 hss
    refine Or.inr (Or.inl ⟨hint, fun y hy j hj => ?_⟩)
    have hy' : y ∈ segment ℝ (r.posAt t4 i) q :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hdq hy
    exact (hfree y hy').2 (r.posAt t4 j) (rif_mem r t4 j) (hne j hj)
  · refine Or.inr (Or.inr (Or.inl ⟨fun y hy hyx j hj => ?_, hcl⟩))
    rcases hli with h | h
    · exact h.2.2.2 y hy hyx (r.posAt t4 j) (rif_mem r t4 j) (hne j hj)
    · exact h.2.2.2 y hy hyx (r.posAt t4 j) (rif_mem r t4 j) (hne j hj)
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hec : e ≠ center S := by
      intro h
      have h' : dist e (center S) = radius S := hesec
      rw [h, dist_self] at h'
      linarith [E.hR]
    rw [← hxo_af_eq S (ls_pc E i) hec hsr, hxo_af] at hdseg
    exact hdseg

/-- The invariant at the Half-disk exit `t4`. -/
theorem ls_base {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 : ℕ} (hx : HalfExitAt r t4)
    (E : LSEnv (center (cfgAt r t4)) (radius (cfgAt r t4)) (r.posAt t4) (pcPend r t4)) :
    LSInv (center (cfgAt r t4)) (radius (cfgAt r t4)) (r.posAt t4) (r.posAt t4) (pcPend r t4) := by
  set S := cfgAt r t4 with hS
  set c := center S with hc
  set R := radius S with hRd
  set p := r.posAt t4 with hp
  set d := pcPend r t4 with hd
  have hne : ∀ i j, j ≠ i → p j ≠ p i := fun i j hj h => hj (hI t4 h)
  have hcls := ls_classes r hI hx E
  have hrefill_rad : ∀ i, d i ∈ segment ℝ (p i) (c + (R / 3 / dist (p i) c) • (p i - c)) →
      SameRay ℝ (d i - c) (p i - c) := by
    intro i h
    obtain ⟨a, b, ha, hb, -, he⟩ := rif_seg_ray h
    rw [he]
    exact SameRay.sameRay_nonneg_smul_left _
      (add_nonneg ha (mul_nonneg hb (div_nonneg (by linarith [E.hR]) dist_nonneg)))
  -- freeness of the non-radial legs past their start
  have free : ∀ i, ¬ SameRay ℝ (d i - c) (p i - c) → ∀ y ∈ segment ℝ (p i) (d i), y ≠ p i →
      ∀ j, j ≠ i → ¬ SameRay ℝ (y - c) (p j - c) := by
    intro i hnr y hy hyi j hj
    rcases hcls i with hfr | ⟨-, hf⟩ | ⟨hf, -⟩ | hrf
    · exact absurd (by rw [hd, hp, hfr]) hnr
    · exact hf y hy j hj
    · exact hf y hy hyi j hj
    · exact absurd (hrefill_rad i hrf) hnr
  have side : ∀ i j, i ≠ j → ∀ q ∈ segment ℝ (p i) (d i), ∀ q' ∈ segment ℝ (p j) (d j),
      SameRay ℝ (q - c) (q' - c) → SameRay ℝ (q - c) (p i - c) := by
    intro i j hij q hq q' hq' h
    by_cases hri : SameRay ℝ (d i - c) (p i - c)
    · exact lsp_seg_ray hri hq
    by_cases hqi : q = p i
    · rw [hqi]
    exfalso
    by_cases hrj : SameRay ℝ (d j - c) (p j - c)
    · exact free i hri q hq hqi j (Ne.symm hij)
        (lsp_trans h (lsp_seg_ray hrj hq') (E.away j q' hq'))
    · exact hx.2.2.2.2.1 i j hij hri hrj q hq q' hq' h
  refine ⟨fun i j hij q hq q' hq' h => ⟨side i j hij q hq q' hq' h,
      side j i (Ne.symm hij) q' hq' q hq h.symm⟩,
    fun k hk => absurd SameRay.rfl hk, fun k hk => absurd SameRay.rfl hk, ?_, ?_⟩
  · intro i hnr
    rcases hcls i with hfr | ⟨hint, hf⟩ | ⟨hf, hcl⟩ | hrf
    · exact absurd (by rw [hd, hp, hfr]) hnr
    · exact Or.inl ⟨hint, fun j hj hjr =>
        hf (p i) (left_mem_segment ℝ _ _) j hj hjr.symm⟩
    · by_cases hiso : InInt3 S (p i) ∧ ¬ IsCoRadialPt S (p i)
      · exact Or.inl ⟨hiso.1, fun j hj hjr =>
          hiso.2 ⟨p j, rif_mem r t4 j, ⟨(hne i j hj).symm, hjr.symm⟩⟩⟩
      · right
        have hpend : pcPend r t4 i ≠ r.posAt t4 i := fun h => hnr (by rw [hd, h])
        refine ⟨fun j hj hjr => ?_, fun k _ hki => ?_⟩
        · have hco : IsCoRadialPt S (p i) := ⟨p j, rif_mem r t4 j, ⟨(hne i j hj).symm, hjr.symm⟩⟩
          exact (hx.2.2.2.2.2.2.2 i hpend hco).2 (p j) (rif_mem r t4 j)
            ⟨(hne i j hj).symm, hjr.symm⟩
        · have hor : ¬ InInt3 S (p i) ∨ IsCoRadialPt S (p i) := by
            by_cases hA : InInt3 S (p i)
            · exact Or.inr (by by_contra hB; exact hiso ⟨hA, hB⟩)
            · exact Or.inl hA
          exact hx.2.2.2.2.2.1 i hor hnr (p k) (rif_mem r t4 k) hki
    · exact absurd (hrefill_rad i hrf) hnr
  · intro j hrj hdl hle k hkj hkr
    rcases hcls j with hfr | ⟨-, hf⟩ | ⟨hf, -⟩ | hrf
    · rw [hd, hp, hfr] at hdl; exact lt_irrefl _ hdl
    · exact hf (p j) (left_mem_segment ℝ _ _) k hkj hkr.symm
    · have hdj : d j ≠ p j := fun h => by rw [h] at hdl; exact lt_irrefl _ hdl
      exact hf (d j) (right_mem_segment ℝ _ _) hdj k hkj
        (lsp_trans hrj hkr.symm (ls_pc E j))
    · have hk1 : 1 ≤ R / 3 / dist (p j) c :=
        (one_le_div (dist_pos.mpr (ls_pc E j))).mpr hle
      have := rif_radial_dist hk1 hrf
      linarith [dist_nonneg (x := p j) (y := d j)]

/-- One event of a Co-radial configuration (with the disk of `t4`) keeps the invariant. -/
theorem ls_step {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) {t4 w : ℕ} {c : P} {R : ℝ}
    (hP0 : ∀ k, r.posAt t4 k ≠ c)
    (E : LSEnv c R (r.posAt w) (pcPend r w))
    (E' : LSEnv c R (r.posAt (w + 1)) (pcPend r (w + 1)))
    (hcw : center (cfgAt r w) = c) (hrw : radius (cfgAt r w) = R)
    (hreg : ¬ IsRegular (cfgAt r w)) (hpre : ¬ IsPreRegular (cfgAt r w))
    (hcen : ¬ IsCentral (cfgAt r w)) (hhalf : ¬ IsHalfDisk (cfgAt r w))
    (hco : IsCoRadial (cfgAt r w))
    (J : LSInv c R (r.posAt t4) (r.posAt w) (pcPend r w)) :
    LSInv c R (r.posAt t4) (r.posAt (w + 1)) (pcPend r (w + 1)) := by
  by_cases hlook : ∃ k, r.ev w = .look k ∧ (r.state w).phase k = .idle
  · obtain ⟨k, hev, hidle⟩ := hlook
    obtain ⟨-, -, D, hD, τ, hpend⟩ := pc_look hT r w k hidle hev
    have hpos : r.posAt (w + 1) = r.posAt w := funext fun i => hxo_look_pos r w k i hev
    have hoth : ∀ j, j ≠ k → pcPend r (w + 1) j = pcPend r w j := by
      intro j hj
      refine (pc_other r w j ?_).1
      rintro ⟨h1, -⟩
      rw [hev] at h1
      injection h1 with h
      exact hj h.symm
    have hdk : pcPend r w k = r.posAt w k := by
      unfold pcPend pcPendS
      rw [hidle]
      rfl
    have hseg : pcPend r (w + 1) k ∈ segment ℝ (r.posAt w k) D := by
      rw [hpend]; exact stopPoint_mem_segment _ _ _ _
    rw [hpos] at E' ⊢
    have hpk := ls_pc E k
    rcases lsp_dest hreg hpre hcen hhalf hco hD with hDx | ⟨hDa, hint⟩ | ⟨hDa, hnin⟩ |
      ⟨hturn, hclS, hb1S⟩
    · rw [hDx] at hseg
      have h := rif_seg_self hseg
      exact ls_look_rad E E' J k hdk hoth (by rw [h])
        (fun hlt => absurd (h ▸ hlt) (lt_irrefl _))
    · have hDf : D = c + (R / 3 / dist (r.posAt w k) c) • (r.posAt w k - c) := by
        rw [hDa, hxo_af, hcw, hrw]
      rw [hDf] at hseg
      obtain ⟨a, b, ha, hb, -, he⟩ := rif_seg_ray hseg
      refine ls_look_rad E E' J k hdk hoth ?_ ?_
      · rw [he]
        exact SameRay.sameRay_nonneg_smul_left _
          (add_nonneg ha (mul_nonneg hb (div_nonneg (by linarith [E.hR]) dist_nonneg)))
      · intro hlt
        have hint' : dist (r.posAt w k) c < R / 3 := by
          have h := hint
          unfold InInt3 at h
          rwa [hcw, hrw] at h
        have hk1 : 1 ≤ R / 3 / dist (r.posAt w k) c :=
          (one_le_div (dist_pos.mpr hpk)).mpr hint'.le
        have := rif_radial_dist hk1 hseg
        linarith [dist_nonneg (x := r.posAt w k) (y := pcPend r (w + 1) k)]
    · have hDf : D = c + (R / 3 / dist (r.posAt w k) c) • (r.posAt w k - c) := by
        rw [hDa, hxo_af, hcw, hrw]
      rw [hDf] at hseg
      obtain ⟨a, b, ha, hb, -, he⟩ := rif_seg_ray hseg
      refine ls_look_rad E E' J k hdk hoth ?_ ?_
      · rw [he]
        exact SameRay.sameRay_nonneg_smul_left _
          (add_nonneg ha (mul_nonneg hb (div_nonneg (by linarith [E.hR]) dist_nonneg)))
      · intro _ hle
        exfalso
        apply hnin
        unfold InSED3
        rw [hcw, hrw]
        exact hle
    · set p := r.posAt w with hp
      have hθ : EuclideanGeometry.angle (p k) c D = minGap (cfgAt r w) / 3 := by
        have h := hturn.2
        unfold theta at h
        rwa [hcw] at h
      have hgap : ∀ a b, ¬ SameRay ℝ (p a - c) (p b - c) →
          minGap (cfgAt r w) ≤ EuclideanGeometry.angle (p a) c (p b) := by
        intro a b hab
        have h := (hxd_gap (rif_mem r w a) (rif_mem r w b)
          (by unfold theta; rw [hcw]; exact lsp_angle_pos hab)).2
        unfold theta at h
        rwa [hcw] at h
      have hg0 : 0 < minGap (cfgAt r w) := by
        by_contra hng
        apply hhalf
        refine ⟨p k - c, sub_ne_zero.mpr hpk, fun z hz => ?_⟩
        obtain ⟨i, rfl⟩ := rif_cfg r w hz
        rw [hcw]
        by_cases hr : SameRay ℝ (p i - c) (p k - c)
        · obtain ⟨l, -, hle⟩ := hr.exists_nonneg_right (sub_ne_zero.mpr hpk)
          rw [hle, ucf_cross_smul_right, hxd_cross_self, mul_zero]
        · exact absurd (hxd_gap (rif_mem r w i) (rif_mem r w k)
            (by unfold theta; rw [hcw]; exact lsp_angle_pos hr)).1 hng
      have hb1 : ∀ j, dist (p j) c < R / 3 → ∃ i, i ≠ j ∧ SameRay ℝ (p i - c) (p j - c) := by
        intro j hlt
        by_contra hno
        apply hb1S
        refine ⟨p j, rif_mem r w j, ?_, by unfold InInt3; rw [hcw, hrw]; exact hlt⟩
        rintro ⟨y, hy, hne, hsr⟩
        obtain ⟨i, rfl⟩ := rif_cfg r w hy
        rw [hcw] at hsr
        exact hno ⟨i, fun h => hne (by rw [h]), hsr.symm⟩
      have hcl : ∀ j, j ≠ k → SameRay ℝ (p j - c) (p k - c) → dist (p k) c < dist (p j) c := by
        intro j hjk hjr
        have hne : p k ≠ p j := fun h => hjk (E.inj h).symm
        have h := hclS.2 (p j) (rif_mem r w j) ⟨hne, by rw [hcw]; exact hjr.symm⟩
        rwa [hcw] at h
      have hco' : ∃ j, j ≠ k ∧ SameRay ℝ (p j - c) (p k - c) := by
        obtain ⟨y, hy, hne, hsr⟩ := hclS.1
        obtain ⟨j, rfl⟩ := rif_cfg r w hy
        rw [hcw] at hsr
        exact ⟨j, fun h => hne (by rw [h]), hsr.symm⟩
      exact ls_look_turn E E' J k hdk hoth hseg hθ hg0 (hxd_gap_le_pi _) hgap hb1 hcl hco'
  · have hl : ∀ j, ¬ (r.ev w = .look j ∧ (r.state w).phase j = .idle) := fun j hj =>
      hlook ⟨j, hj⟩
    have hpe : pcPend r (w + 1) = pcPend r w := funext fun j => (pc_other r w j (hl j)).1
    have hps : ∀ j, r.posAt (w + 1) j ∈ segment ℝ (r.posAt w j) (pcPend r w j) := fun j =>
      (pc_other r w j (hl j)).2
    rw [hpe] at E' ⊢
    by_cases hmv : ∃ m, r.posAt (w + 1) m ≠ r.posAt w m
    · obtain ⟨m, hm⟩ := hmv
      exact ls_move hP0 E E' J m (hps m) (fun j hj => hxo_one_mover r w m j (Ne.symm hj) hm)
    · have h : r.posAt (w + 1) = r.posAt w := funext fun j => by
        by_contra hne
        exact hmv ⟨j, hne⟩
      rw [h]
      exact J

/-- The pending legs at time `w` are angularly separated around the centre of `SED` at `t4`: if a
point `q` of the leg of robot `i` and a point `q'` of the leg of another robot `j` lie on one ray
from the centre, then `q` lies on the ray of robot `i` and `q'` on the ray of robot `j` (clause
Sep of the run invariant proposed in the #5151 finding, ruling of 20 Dec 2026). -/
def LegsSep {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t4 w : ℕ) : Prop :=
  ∀ i j, i ≠ j →
    ∀ q ∈ segment ℝ (r.posAt w i) (pcPend r w i), ∀ q' ∈ segment ℝ (r.posAt w j) (pcPend r w j),
      SameRay ℝ (q - center (cfgAt r t4)) (q' - center (cfgAt r t4)) →
      SameRay ℝ (q - center (cfgAt r t4)) (r.posAt w i - center (cfgAt r t4)) ∧
        SameRay ℝ (q' - center (cfgAt r t4)) (r.posAt w j - center (cfgAt r t4))

/-- Run invariant Sep on `[t4, t1]`: from the Half-disk exit `t4`, while the configuration is
Co-radial, the pending legs stay angularly separated (Lemma 5.3.5 pp. 59-61 at the exit of
Lemma 5.3.6 p. 63). -/
theorem half_exit_legs_sep_inv {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t1 : ℕ}
    (hx : HalfExitAt r t4) (h41 : t4 ≤ t1)
    (hco : ∀ t, t4 ≤ t → t < t1 → IsCoRadial (cfgAt r t)) (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    ∀ w, t4 ≤ w → w ≤ t1 → LegsSep r t4 w := by
  set c := center (cfgAt r t4) with hc
  set R := radius (cfgAt r t4) with hRd
  have hdisk := half_exit_coRadial_disk_fixed hn hT r hI hx h41 hco hnco
  have hxo := half_exit_coRadial_inv hn hT r hI hx h41 hco hnco
  have hmem := rif_mem r t4 ⟨0, by omega⟩
  have hoff : r.posAt t4 ⟨0, by omega⟩ ≠ c := by
    intro h
    apply hx.1
    change center (cfgAt r t4) ∈ cfgAt r t4
    rw [← hc, ← h]
    exact hmem
  have hR : 0 < R := (dist_pos.2 hoff).trans_le ((isSED_center ⟨_, hmem⟩).1 _ hmem)
  have hxd : ∀ m, t4 + m ≤ t1 → HXDInv r t4 (t4 + m) := by
    intro m
    induction m with
    | zero => intro _; exact hxd_base hn hI hx hR
    | succ m ih =>
      intro hm
      exact hxd_step hn hT r hI hx.2.1 hR (ih (by omega)) (hco (t4 + m) (by omega) (by omega))
  have env : ∀ w, t4 ≤ w → w ≤ t1 → LSEnv c R (r.posAt w) (pcPend r w) := by
    intro w hw hw1
    have h1 := hxd (w - t4) (by omega)
    rw [Nat.add_sub_cancel' hw] at h1
    exact ⟨h1.away, hI w, fun k => (hxo w hw hw1 k).1,
      fun k h => by have := (hxo w hw hw1 k).2.1 h; rwa [hxo_af] at this, hR⟩
  have hP0 : ∀ k, r.posAt t4 k ≠ c := fun k => ls_pc (env t4 le_rfl h41) k
  have key : ∀ m, t4 + m ≤ t1 →
      LSInv c R (r.posAt t4) (r.posAt (t4 + m)) (pcPend r (t4 + m)) := by
    intro m
    induction m with
    | zero => intro _; exact ls_base r hI hx (env t4 le_rfl h41)
    | succ m ih =>
      intro hm
      have hlt : t4 + m < t1 := by omega
      obtain ⟨hcw, hrw, hcl⟩ := hdisk (t4 + m) (by omega) hlt.le
      obtain ⟨hcen, hhalf, hpre, hreg⟩ := hcl hlt
      exact ls_step hT r hP0 (env (t4 + m) (by omega) hlt.le) (env (t4 + m + 1) (by omega) hm) hcw hrw
        hreg hpre hcen hhalf (hco (t4 + m) (by omega) hlt) (ih hlt.le)
  intro w hw hw1
  have h := (key (w - t4) (by omega)).1
  rw [Nat.add_sub_cancel' hw] at h
  exact h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
