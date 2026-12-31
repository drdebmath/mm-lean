module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpSight

@[expose] public section

/-!
# Mutual visibility, fat robots: shared horizontal-line sight (cleanup #6609)

Shared by `PivotsS1UpLeft.ul_sight`/`ul_gap` and `PhaseCertNoEntryTopB2.outer_sight`/`start_gap`,
which proved the same lemmas twice.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3 (case S1), helper | `dup_outer_sight` | PROVED |
| [Bhagat2024Fat] §3.2-3.3 (case S1), helper | `dup_start_gap` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.DupOuterSight

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- Two unit-disc robots of a horizontal line see each other when no other robot lies between them on the line or within 2 above it in the span. -/
theorem dup_outer_sight {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (l n : Fin k) (_hln : l ≠ n) (Y : ℝ) (hl : c l 1 = Y) (hn : c n 1 = Y)
    (hbetw : ∀ m, m ≠ l → m ≠ n → c m 1 = Y →
      ¬ (min (c l 0) (c n 0) < c m 0 ∧ c m 0 < max (c l 0) (c n 0)))
    (hoff : ∀ m, m ≠ l → m ≠ n → c m 1 ≤ Y ∨ Y + 2 < c m 1 ∨
      max (c l 0) (c n 0) + 2 ≤ c m 0 ∨ c m 0 + 2 ≤ min (c l 0) (c n 0)) :
    SeesFatBoundary c l n := by
  refine ⟨!₂[c l 0, Y + 1], Metric.mem_sphere.2 (MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight.us_top (c l) Y hl),
    !₂[c n 0, Y + 1], Metric.mem_sphere.2 (MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight.us_top (c n) Y hn),
    fun m hml hmn => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  rw [segment_eq_image'] at hw
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hw
  rw [Metric.mem_closedBall] at hwb
  have hd := MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight.us_dsq
    (!₂[c l 0, Y + 1] + θ • (!₂[c n 0, Y + 1] - !₂[c l 0, Y + 1]) : P) (c m)
  obtain ⟨e0, e1⟩ := MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight.us_seg (c l 0) (c n 0) Y θ
  rw [e0, e1] at hd
  have hdn := dist_nonneg
    (x := (!₂[c l 0, Y + 1] + θ • (!₂[c n 0, Y + 1] - !₂[c l 0, Y + 1]) : P)) (y := c m)
  have hle : (c l 0 + θ * (c n 0 - c l 0) - c m 0) ^ 2 + (Y + 1 - c m 1) ^ 2 ≤ 1 := by
    rw [← hd]; nlinarith
  have hmax : c l 0 + θ * (c n 0 - c l 0) ≤ max (c l 0) (c n 0) := by
    rcases le_total (c l 0) (c n 0) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hmin : min (c l 0) (c n 0) ≤ c l 0 + θ * (c n 0 - c l 0) := by
    rcases le_total (c l 0) (c n 0) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  rcases hoff m hml hmn with hlow | hhigh | hR | hL
  · have hy : c m 1 = Y := by
      refine le_antisymm hlow ?_
      nlinarith [sq_nonneg (c l 0 + θ * (c n 0 - c l 0) - c m 0)]
    rw [hy] at hle
    have hsq : (c l 0 + θ * (c n 0 - c l 0) - c m 0) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    have hx : c l 0 + θ * (c n 0 - c l 0) = c m 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
      linarith
    have hb := hbetw m hml hmn hy
    rw [← hx] at hb
    rcases MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight.us_end hθ0 hθ1 hb with h | h
    · have h4 := hsep m l hml
      have hq := MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight.us_dsq (c m) (c l)
      rw [← hx, h, hy, hl] at hq
      nlinarith
    · have h4 := hsep m n hmn
      have hq := MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight.us_dsq (c m) (c n)
      rw [← hx, h, hy, hn] at hq
      nlinarith
  · nlinarith
  · have h2 : 2 ≤ c m 0 - (c l 0 + θ * (c n 0 - c l 0)) := by linarith
    nlinarith [sq_nonneg (Y + 1 - c m 1)]
  · have h2 : 2 ≤ (c l 0 + θ * (c n 0 - c l 0)) - c m 0 := by linarith
    nlinarith [sq_nonneg (Y + 1 - c m 1)]

/-- Two separated points of one horizontal line are at least 2 apart in `x`. -/
theorem dup_start_gap {x y : P} (hsep : 2 ≤ dist x y) (h1 : x 1 = y 1) (h0 : x 0 ≤ y 0) :
    x 0 + 2 ≤ y 0 := by
  have hd := MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight.us_dsq x y
  rw [h1, sub_self] at hd
  have hdn := dist_nonneg (x := x) (y := y)
  nlinarith

end MobilityMatters.Survey.MutualVisibility.Shared.DupOuterSight
