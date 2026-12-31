module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Mutual visibility, fat robots: two unit discs at distance `≥ 2` (plane geometry)

Shared by `EntrantsS2SeesAbove` (`sa_*`) and `PhaseCertLookS1OffSecond` (`os_*`), which each had a
copy of the proofs.  New helper, no survey claim.

| Lean name | status |
|---|---|
| `dup_dsq`, `dup_le1`, `dup_ge2`, `dup_of_le1` (squared distance in coordinates) | PROVED |
| `dup_two_balls` (two closed unit discs with centres `≥ 2` apart share at most the midpoint) | PROVED |
| `dup_top` (a disc containing the top point of `d` is centred two units above `d`) | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared
open MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- The squared distance in coordinates. -/
theorem dup_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem dup_le1 {x y : P} (h : dist x y ≤ 1) : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1 := by
  rw [← dup_dsq]; nlinarith [dist_nonneg (x := x) (y := y)]

theorem dup_ge2 {x y : P} (h : 2 ≤ dist x y) : 4 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [← dup_dsq]; nlinarith

theorem dup_of_le1 {x y : P} (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1) : dist x y ≤ 1 := by
  have h2 := dup_dsq x y
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- Two closed unit discs with centres at distance `≥ 2` share at most the midpoint. -/
theorem dup_two_balls {z a b : P} (ha : dist z a ≤ 1) (hb : dist z b ≤ 1) (hab : 2 ≤ dist a b) :
    z 0 = (a 0 + b 0) / 2 ∧ z 1 = (a 1 + b 1) / 2 := by
  have h1 := dup_le1 ha
  have h2 := dup_le1 hb
  have h3 := dup_ge2 hab
  have hs : (2 * z 0 - a 0 - b 0) ^ 2 + (2 * z 1 - a 1 - b 1) ^ 2 ≤ 0 := by nlinarith
  have e0 : (2 * z 0 - a 0 - b 0) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z 0 - a 0 - b 0), sq_nonneg (2 * z 1 - a 1 - b 1)]
  have e1 : (2 * z 1 - a 1 - b 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z 0 - a 0 - b 0), sq_nonneg (2 * z 1 - a 1 - b 1)]
  have f0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e0
  have f1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1
  constructor <;> linarith

/-- A unit disc at distance `≥ 2` from robot `d` containing the top point of `d` is centred
two units above `d`. -/
theorem dup_top {p cd cl : P} (hp0 : p 0 = cd 0) (hp1 : p 1 = cd 1 + 1) (h : dist p cl ≤ 1)
    (hs : 2 ≤ dist cd cl) : cl 0 = cd 0 ∧ cl 1 = cd 1 + 2 := by
  have h1 := dup_le1 h
  have h2 := dup_ge2 hs
  rw [hp0, hp1] at h1
  have hY : 2 ≤ cl 1 - cd 1 := by nlinarith [sq_nonneg (cd 0 - cl 0)]
  have hX : (cd 0 - cl 0) ^ 2 = 0 := by nlinarith [sq_nonneg (cd 0 - cl 0)]
  have hX' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hX
  constructor
  · linarith
  · nlinarith

end MobilityMatters.Survey.MutualVisibility.Shared
