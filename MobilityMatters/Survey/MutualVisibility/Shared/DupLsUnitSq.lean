module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Mutual visibility, fat robots: unit-disc distance facts in the plane

Shared helpers of `Fat/Bhagat2024Fat/EntrantsS1B4Seen` (`ls_*`) and `PhaseCertificateCore`
(`pc_*`), which each had a copy of the proofs.

| source | Lean name | status |
|---|---|---|
| squared distance in coordinates | `dus_dist_sq` | PROVED |
| `dist a b ≤ 1` in coordinates | `dus_unit_sq` | PROVED |
| `2 ≤ dist a b` in coordinates | `dus_sep_sq` | PROVED |
| two unit discs with centres `≥ 2` apart share only the midpoint | `dus_two_balls` | PROVED |
| a point of a unit disc is within one of the centre's height | `dus_vertical` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane

/-- Squared distance of two plane points in coordinates. -/
theorem dus_dist_sq (a b : P) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  have h : dist a b = Real.sqrt ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by
    simpa only [Fin.sum_univ_two, Real.dist_eq, sq_abs] using (EuclideanSpace.dist_eq a b)
  rw [h, Real.sq_sqrt (by positivity)]

/-- Being within distance `1` in coordinates. -/
theorem dus_unit_sq (a b : P) :
    dist a b ≤ 1 ↔ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 ≤ 1 := by
  rw [← dus_dist_sq a b]
  constructor
  · intro h
    have hm : 0 ≤ (1 - dist a b) * (1 + dist a b) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith only [hm]
  · intro h
    by_contra! hn
    have hm : 0 < (dist a b - 1) * (1 + dist a b) :=
      mul_pos (sub_pos.mpr hn) (by positivity)
    nlinarith only [h, hm]

/-- Distance at least `2` in coordinates. -/
theorem dus_sep_sq {a b : P} (h : 2 ≤ dist a b) :
    4 ≤ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [← dus_dist_sq a b]
  have hm : 0 ≤ (dist a b - 2) * (dist a b + 2) :=
    mul_nonneg (sub_nonneg.mpr h) (by positivity)
  nlinarith only [hm]

/-- Two unit discs with centres at least `2` apart share at most the midpoint. -/
theorem dus_two_balls {z a b : P} (ha : dist z a ≤ 1) (hb : dist z b ≤ 1)
    (hab : 2 ≤ dist a b) :
    z 0 = (a 0 + b 0) / 2 ∧ z 1 = (a 1 + b 1) / 2 := by
  have hs : (2 * z 0 - a 0 - b 0) ^ 2 + (2 * z 1 - a 1 - b 1) ^ 2 ≤ 0 := by
    nlinarith only [(dus_unit_sq z a).1 ha, (dus_unit_sq z b).1 hb, dus_sep_sq hab]
  have h0 : (2 * z 0 - a 0 - b 0) ^ 2 = 0 := by
    nlinarith only [hs, sq_nonneg (2 * z 0 - a 0 - b 0), sq_nonneg (2 * z 1 - a 1 - b 1)]
  have h1 : (2 * z 1 - a 1 - b 1) ^ 2 = 0 := by
    nlinarith only [hs, sq_nonneg (2 * z 0 - a 0 - b 0), sq_nonneg (2 * z 1 - a 1 - b 1)]
  have e0 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h0
  have e1 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h1
  constructor <;> linarith only [e0, e1]

/-- A point of a unit disc is within one of the centre's height. -/
theorem dus_vertical {z a : P} (h : dist z a ≤ 1) :
    z 1 - 1 ≤ a 1 ∧ a 1 ≤ z 1 + 1 := by
  have hs : (z 1 - a 1) ^ 2 ≤ 1 := by
    nlinarith only [(dus_unit_sq z a).1 h, sq_nonneg (z 0 - a 0)]
  constructor
  · by_contra! hn
    have hm : 0 < (z 1 - a 1 - 1) * (z 1 - a 1 + 1) :=
      mul_pos (by linarith only [hn]) (by linarith only [hn])
    nlinarith only [hs, hm]
  · by_contra! hn
    have hm : 0 < (a 1 - z 1 - 1) * (a 1 - z 1 + 1) :=
      mul_pos (by linarith only [hn]) (by linarith only [hn])
    nlinarith only [hs, hm]

end MobilityMatters.Survey.MutualVisibility.Shared
