module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterPaths

@[expose] public section

/-!
# UCF ASYNC (#1329): angle lemmas for Half-disk transfers

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6, angle along a case-B chord | `hdg_angle_seg_lt` | PROVED |
| antipodal angles | `hdg_angle_neg` | PROVED |
| collinearity by angle | `hdg_cross_eq_zero_iff` | PROVED |
| angle and distance determine a point of a half-plane | `hdg_eq_of_angle_dist` | PROVED |

Proofs: (1) `hdo_chord` (the angle decreases strictly inside the chord) and the endpoint on the
ray of `e`, at angle `0`; (2) `InnerProductGeometry.angle_neg_left`; (3) `cross² + dot² =
‖w‖²‖v‖²` (`hdo_id`) and `cos ∠ = dot / (‖w‖‖v‖)` (`hdo_cos`): `cross = 0` iff `cos ∠ = ±1`,
iff `∠ ∈ {0, π}` (`Real.injOn_cos`); (4) equal angle and norm give equal `dot` with `e - o`,
hence equal `cross²`, equal `cross` by the common half-plane, and a difference with zero `dot` and
`cross` against `e - o ≠ 0` is zero. Imports unchanged. Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem hdg_angle_def (e o q : P) :
    EuclideanGeometry.angle e o q = InnerProductGeometry.angle (e - o) (q - o) := by
  unfold EuclideanGeometry.angle
  rw [vsub_eq_sub, vsub_eq_sub]

/-- Along a segment from a point off the line of `e` to a point of the open ray of `e`, the angle
from `e` strictly decreases. -/
theorem hdg_angle_seg_lt {o e x q : P} {μ : ℝ} (hμ : 0 < μ) (he : e ≠ o)
    (hx : cross (e - o) (x - o) ≠ 0) (hq : q ∈ segment ℝ x (o + μ • (e - o))) (hqx : q ≠ x) :
    EuclideanGeometry.angle e o q < EuclideanGeometry.angle e o x := by
  rw [hdg_angle_def, hdg_angle_def]
  have hw : e - o ≠ 0 := sub_ne_zero.2 he
  rcases hdo_chord (p := x) (A := o + μ • (e - o)) (q := q) (w := e - o) (k := μ) hw hμ
      (by rw [add_sub_cancel_left]) hx hq with h | h | ⟨-, h⟩
  · exact absurd h hqx
  · rw [h, add_sub_cancel_left, hdo_angle_zero hw hμ rfl]
    exact hdo_angle_pos hx
  · exact h

/-- Angles from antipodal directions are supplementary. -/
theorem hdg_angle_neg {o e e' q : P} (h : e' - o = -(e - o)) :
    EuclideanGeometry.angle e' o q = Real.pi - EuclideanGeometry.angle e o q := by
  rw [hdg_angle_def, hdg_angle_def, h, InnerProductGeometry.angle_neg_left]

/-- A point off the centre is on the line of `e` exactly when its angle from `e` is `0` or `π`. -/
theorem hdg_cross_eq_zero_iff {o e q : P} (he : e ≠ o) (hq : q ≠ o) :
    cross (e - o) (q - o) = 0 ↔
      (EuclideanGeometry.angle e o q = 0 ∨ EuclideanGeometry.angle e o q = Real.pi) := by
  rw [hdg_angle_def]
  have hw : e - o ≠ 0 := sub_ne_zero.2 he
  have hv : q - o ≠ 0 := sub_ne_zero.2 hq
  generalize e - o = w at hw ⊢
  generalize q - o = v at hv ⊢
  have hN : 0 < ‖w‖ * ‖v‖ := mul_pos (norm_pos_iff.2 hw) (norm_pos_iff.2 hv)
  have hcos := hdo_cos w v
  rw [eq_div_iff hN.ne'] at hcos
  have hid := hdo_id w v
  rw [← hdo_norm_sq, ← hdo_norm_sq] at hid
  have h0 := InnerProductGeometry.angle_nonneg w v
  have hπ := InnerProductGeometry.angle_le_pi w v
  generalize InnerProductGeometry.angle w v = θ at hcos h0 hπ ⊢
  rw [← hcos] at hid
  constructor
  · intro hc
    rw [hc] at hid
    have hfac : (‖w‖ * ‖v‖) ^ 2 * ((Real.cos θ - 1) * (Real.cos θ + 1)) = 0 := by
      linear_combination hid
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd h (pow_ne_zero 2 hN.ne')
    rcases mul_eq_zero.1 h with h | h
    · left
      exact Real.injOn_cos ⟨h0, hπ⟩ ⟨le_refl 0, Real.pi_pos.le⟩
        (by rw [Real.cos_zero]; linarith)
    · right
      exact Real.injOn_cos ⟨h0, hπ⟩ ⟨Real.pi_pos.le, le_refl _⟩
        (by rw [Real.cos_pi]; linarith)
  · rintro (h | h)
    · rw [h, Real.cos_zero] at hid
      have h2 : cross w v ^ 2 = 0 := by linear_combination hid
      exact (pow_eq_zero_iff two_ne_zero).1 h2
    · rw [h, Real.cos_pi] at hid
      have h2 : cross w v ^ 2 = 0 := by linear_combination hid
      exact (pow_eq_zero_iff two_ne_zero).1 h2

/-- Two points in the same closed half-plane of a line through `o` (direction `w`, which contains
`e`), at the same angle from `e` and the same distance from `o`, coincide. -/
theorem hdg_eq_of_angle_dist {o e w q₁ q₂ : P} (hw : w ≠ 0) (he : e ≠ o)
    (hwe : cross w (e - o) = 0) (h₁ : cross w (q₁ - o) ≤ 0) (h₂ : cross w (q₂ - o) ≤ 0)
    (hθ : EuclideanGeometry.angle e o q₁ = EuclideanGeometry.angle e o q₂)
    (hd : dist q₁ o = dist q₂ o) : q₁ = q₂ := by
  have hu : e - o ≠ 0 := sub_ne_zero.2 he
  rw [hdg_angle_def, hdg_angle_def] at hθ
  rw [dist_eq_norm, dist_eq_norm] at hd
  obtain ⟨l, hl⟩ : ∃ l : ℝ, e - o = l • w := ⟨_, hdo_parallel hw hwe⟩
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hl
    exact hu hl
  suffices hs : q₁ - o = q₂ - o from sub_left_inj.1 hs
  generalize e - o = u at hu hl hθ
  generalize q₁ - o = v1 at h₁ hθ hd ⊢
  generalize q₂ - o = v2 at h₂ hθ hd ⊢
  by_cases h0 : ‖v1‖ = 0
  · have e1 := norm_eq_zero.1 h0
    have e2 := norm_eq_zero.1 (by rw [← hd]; exact h0)
    rw [e1, e2]
  have hN : ‖u‖ * ‖v1‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 hu) h0
  have hc1 := hdo_cos u v1
  have hc2 := hdo_cos u v2
  rw [hθ, hc2, ← hd] at hc1
  have hdot : dot u v1 = dot u v2 := (div_left_inj' hN).1 hc1.symm
  have hcr : ∀ v, cross u v = l * cross w v := by
    intro v
    rw [hl, hdo_cross_comm, hdo_cross_smul, hdo_cross_comm w v]
    ring
  have hV : dot v1 v1 = dot v2 v2 := by rw [← hdo_norm_sq, ← hdo_norm_sq, hd]
  have hsq : cross u v1 ^ 2 = cross u v2 ^ 2 := by
    have i1 := hdo_id u v1
    have i2 := hdo_id u v2
    rw [hdot, hV] at i1
    linear_combination i1 - i2
  have hcross : cross u v1 = cross u v2 := by
    rw [hcr v1, hcr v2] at hsq ⊢
    have hsq' : cross w v1 ^ 2 = cross w v2 ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hl0)
      linear_combination hsq
    have hfac : (cross w v1 - cross w v2) * (cross w v1 + cross w v2) = 0 := by
      linear_combination hsq'
    have e : cross w v1 = cross w v2 := by
      rcases mul_eq_zero.1 hfac with h | h
      · exact sub_eq_zero.1 h
      · exact le_antisymm (by linarith) (by linarith)
    rw [e]
  have hd0 : cross u (v1 - v2) = 0 := by rw [hdo_cross_sub, hcross, sub_self]
  have hd1 : dot u (v1 - v2) = 0 := by rw [hdo_dot_sub, hdot, sub_self]
  have i := hdo_id u (v1 - v2)
  rw [hd0, hd1] at i
  have hpos := hdo_dot_pos hu
  have hdd : dot (v1 - v2) (v1 - v2) = 0 := by
    have hm : dot u u * dot (v1 - v2) (v1 - v2) = 0 := by linear_combination -i
    exact (mul_eq_zero.1 hm).resolve_left hpos.ne'
  have hn2 : ‖v1 - v2‖ ^ 2 = 0 := by rw [hdo_norm_sq, hdd]
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hn2))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
