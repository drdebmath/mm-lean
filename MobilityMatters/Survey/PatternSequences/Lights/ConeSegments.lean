module

public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricPlan
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

/-!
# `pattern-sequences/lights-async`: sectors, lanes and segments (plane geometry)

Hub task #6869, part of [Das2020Luminous] Theorem 17 (`model_lights_async`, #6844).  Plane geometry
for the plans of `SymmetricPlan.lean`; this file does not import `EventSteps.lean`.  A robot that is
stopped on a straight move stays in its sector, in its lane or at its level, and its place is again
given by one complex coordinate.  No survey row is proved here.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| a sector is closed under sums and segments (used in #6867, not in the paper) | `cone_add`, `cone_segment` | PROVED |
| the point with a given coordinate in a sector | `place`, `rel_place`, `place_segment` | DEFINED, PROVED |
| lanes and heights along a segment | `lane_segment`, `height_segment` | PROVED |
| the points above the places of the leaders | `lane_above`, `height_above`, `above_mem` | PROVED |
| points between the centre and a point | `mem_segment_centre` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.ConeSegments

open MobilityMatters.Plane
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign

noncomputable section

variable {g μ m q : ℕ}

/-! ### Sectors -/

theorem arg_lt_pi (hq : 2 ≤ q) {z : ℂ} (hz : z ∈ Cone q) : z.arg < Real.pi := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine hz.2.2.trans_le ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

theorem re_pos_of_im (hq : 2 ≤ q) {z : ℂ} (hz : z ∈ Cone q) (h : z.im = 0) : 0 < z.re := by
  rcases lt_trichotomy z.re 0 with h1 | h1 | h1
  · exact absurd (Complex.arg_eq_pi_iff.2 ⟨h1, h⟩) (arg_lt_pi hq hz).ne
  · exact absurd (Complex.ext h1 h) hz.1
  · exact h1

private theorem cone_add_aux (hq : 2 ≤ q) {z w : ℂ} (hz : z ∈ Cone q) (hw : w ∈ Cone q)
    (h : z.arg ≤ w.arg) : z + w ∈ Cone q := by
  have iz := Complex.arg_nonneg_iff.1 hz.2.1
  have iw := Complex.arg_nonneg_iff.1 hw.2.1
  have both : (z + w).im = 0 → 0 < (z + w).re := fun h0 => by
    rw [Complex.add_im] at h0
    rw [Complex.add_re]
    exact add_pos (re_pos_of_im hq hz (by linarith)) (re_pos_of_im hq hw (by linarith))
  have hne : z + w ≠ 0 := fun h0 => by
    have := both (by rw [h0]; rfl)
    rw [h0] at this
    exact lt_irrefl _ this
  refine ⟨hne, Complex.arg_nonneg_iff.2 (by rw [Complex.add_im]; linarith), ?_⟩
  refine lt_of_le_of_lt ?_ hw.2.2
  by_contra hcon
  push Not at hcon
  have hb := arg_lt_pi hq hw
  have ha := hz.2.1
  have hu : 0 < ‖z + w‖ := norm_pos_iff.2 hne
  have e : ‖z + w‖ * Real.sin ((z + w).arg - w.arg) = ‖z‖ * Real.sin (z.arg - w.arg) := by
    have e1 := Complex.norm_mul_cos_arg (z + w)
    have e2 := Complex.norm_mul_sin_arg (z + w)
    have e3 := Complex.norm_mul_cos_arg z
    have e4 := Complex.norm_mul_sin_arg z
    have e5 := Complex.norm_mul_cos_arg w
    have e6 := Complex.norm_mul_sin_arg w
    rw [Complex.add_re] at e1
    rw [Complex.add_im] at e2
    rw [Real.sin_sub, Real.sin_sub]
    linear_combination Real.cos w.arg * e2 - Real.sin w.arg * e1 - Real.cos w.arg * e4 +
      Real.sin w.arg * e3 - Real.cos w.arg * e6 + Real.sin w.arg * e5
  have h1 : ‖z‖ * Real.sin (z.arg - w.arg) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have h2 := Complex.arg_le_pi (z + w)
  rcases lt_or_eq_of_le (show (z + w).arg - w.arg ≤ Real.pi by linarith [hw.2.1]) with h3 | h3
  · have := mul_pos hu (Real.sin_pos_of_pos_of_lt_pi (by linarith) h3)
    linarith
  · have h4 : (z + w).arg = Real.pi := by linarith [hw.2.1]
    obtain ⟨h5, h6⟩ := Complex.arg_eq_pi_iff.1 h4
    exact absurd (both h6) (by linarith)

/-- A sector is closed under sums. -/
theorem cone_add (hq : 2 ≤ q) {z w : ℂ} (hz : z ∈ Cone q) (hw : w ∈ Cone q) : z + w ∈ Cone q := by
  rcases le_total z.arg w.arg with h | h
  · exact cone_add_aux hq hz hw h
  · rw [add_comm]; exact cone_add_aux hq hw hz h

theorem cone_smul {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ Cone q) : (t : ℂ) * z ∈ Cone q := by
  refine ⟨mul_ne_zero (by exact_mod_cast ht.ne') hz.1, ?_, ?_⟩ <;> rw [Complex.arg_real_mul _ ht]
  · exact hz.2.1
  · exact hz.2.2

/-- A sector is convex: a robot stopped on a move inside its sector is in the sector. -/
theorem cone_segment (hq : 2 ≤ q) {z w y : ℂ} (hz : z ∈ Cone q) (hw : w ∈ Cone q)
    (h : y ∈ segment ℝ z w) : y ∈ Cone q := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  rw [Complex.real_smul, Complex.real_smul]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab; subst hab; simpa using hw
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab; subst hab; simpa using hz
  exact cone_add hq (cone_smul ha hz) (cone_smul hb hw)

/-! ### The point with a given coordinate -/

/-- The point with the coordinate `w` in the sector of the point `k`, seen from the centre `c`. -/
def place (c k : P) (w : ℂ) : P :=
  !₂[(pgC c + w * rel c k).re, (pgC c + w * rel c k).im]

theorem pgC_place (c k : P) (w : ℂ) : pgC (place c k w) = pgC c + w * rel c k := by
  apply Complex.ext <;> simp [pgC, place]

theorem rel_place (c k : P) (w : ℂ) : rel c (place c k w) = w * rel c k := by
  rw [rel, pgC_place, add_sub_cancel_left]

theorem rel_inj {c x y : P} (h : rel c x = rel c y) : x = y :=
  pgC_injective (sub_left_injective h)

theorem eq_place {c k x : P} {w : ℂ} : x = place c k w ↔ rel c x = w * rel c k :=
  ⟨fun h => h ▸ rel_place c k w, fun h => rel_inj (h.trans (rel_place c k w).symm)⟩

theorem place_one (c k : P) : place c k 1 = k := (eq_place.2 (one_mul _).symm).symm

theorem place_inj {c k : P} (hk : rel c k ≠ 0) {z w : ℂ} (h : place c k z = place c k w) :
    z = w := by
  have := congrArg (rel c) h
  rw [rel_place, rel_place] at this
  exact mul_right_cancel₀ hk this

theorem pgC_combo (a b : ℝ) (x y : P) : pgC (a • x + b • y) = a * pgC x + b * pgC y := by
  apply Complex.ext <;> simp [pgC]

/-- A point between two places of a sector is a place of the sector. -/
theorem place_segment {c k x : P} {z w : ℂ} (h : x ∈ segment ℝ (place c k z) (place c k w)) :
    ∃ y ∈ segment ℝ z w, x = place c k y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨a • z + b • w, ⟨a, b, ha, hb, hab, rfl⟩, pgC_injective ?_⟩
  have : (a : ℂ) + b = 1 := by exact_mod_cast hab
  rw [pgC_combo, pgC_place, pgC_place, pgC_place, Complex.real_smul, Complex.real_smul]
  linear_combination pgC c * this

/-- The points between the centre and `D`. -/
theorem mem_segment_centre {c x D : P} :
    x ∈ segment ℝ c D ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ rel c x = t * rel c D := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b, hb, by linarith, ?_⟩
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    rw [rel, rel, pgC_combo]
    linear_combination pgC c * this
  · rintro ⟨t, h0, h1, h⟩
    refine ⟨1 - t, t, by linarith, h0, by ring, pgC_injective ?_⟩
    rw [rel, rel] at h
    rw [pgC_combo]; push_cast
    linear_combination -h

/-! ### Lanes and heights -/

variable (p : Plan m g μ)

theorem lane_segment {z w y : ℂ} (h : y ∈ segment ℝ z w) (e : p.lane z = p.lane w) :
    p.lane y = p.lane z := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := h
  have h1 : p.lane (a • z + b • w) = a * p.lane z + b * p.lane w := by
    simp only [Plan.lane, Complex.real_smul, add_mul, mul_assoc, Complex.add_im,
      Complex.im_ofReal_mul]
  rw [h1, ← e, ← add_mul, hab, one_mul]

theorem height_segment {z w y : ℂ} (h : y ∈ segment ℝ z w) (e : p.height z = p.height w) :
    p.height y = p.height z := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := h
  have h1 : p.height (a • z + b • w) = a * p.height z + b * p.height w := by
    simp only [Plan.height, Complex.real_smul, add_mul, mul_assoc, Complex.add_re,
      Complex.re_ofReal_mul]
  rw [h1, ← e, ← add_mul, hab, one_mul]

section Dir
variable {p} (hd : ‖p.dir‖ = 1)
include hd

theorem dir_mul_conj : p.dir * (starRingEnd ℂ) p.dir = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]; simp

theorem at'_mul (u h : ℝ) : p.at' u h * (starRingEnd ℂ) p.dir = ⟨h, u⟩ := by
  rw [Plan.at', mul_assoc, dir_mul_conj hd, mul_one]

theorem lane_above (i j : Fin m) : p.lane (p.above i j) = p.lane (p.lead i) := by
  rw [Plan.above, Plan.lane, at'_mul hd]

theorem height_above (i j : Fin m) : p.height (p.above i j) = p.lvl j := by
  rw [Plan.above, Plan.height, at'_mul hd]

/-- A point above a place of the sector is in the sector. -/
theorem above_mem (hq : 2 ≤ q) {i j : Fin m} (hl : p.lead i ∈ Cone q) (hv : p.dir ∈ Cone q)
    (hb : p.height (p.lead i) < p.lvl j) : p.above i j ∈ Cone q := by
  have e : p.above i j = p.lead i + ((p.lvl j - p.height (p.lead i) : ℝ) : ℂ) * p.dir := by
    have h1 : p.lead i = (⟨p.height (p.lead i), p.lane (p.lead i)⟩ : ℂ) * p.dir := by
      have : (⟨p.height (p.lead i), p.lane (p.lead i)⟩ : ℂ) =
        p.lead i * (starRingEnd ℂ) p.dir := rfl
      rw [this, mul_assoc, mul_comm _ p.dir, dir_mul_conj hd, mul_one]
    generalize p.height (p.lead i) = h at h1 ⊢
    rw [Plan.above, Plan.at']
    generalize p.lane (p.lead i) = u at h1 ⊢
    rw [h1, ← add_mul]
    congr 1
    apply Complex.ext <;> simp
  rw [e]
  exact cone_add hq hl (cone_smul (by linarith) hv)
end Dir

end

end MobilityMatters.Survey.PatternSequences.Lights.ConeSegments
