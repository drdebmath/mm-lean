module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS1Step
public import MobilityMatters.Survey.MutualVisibility.Shared.EUsSeg
public import MobilityMatters.Survey.MutualVisibility.Shared.EUsTop
public import MobilityMatters.Survey.MutualVisibility.Shared.DupEUsEnd
public import MobilityMatters.Survey.MutualVisibility.Shared.DupEBetween

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): shared geometry of PhaseCertS2NoEntPreEnt and PhaseCertS2NoEntPreWin (cleanup, hub task #6749)

The three theorems that `PhaseCertS2NoEntPreEnt` (`e_*`) and `PhaseCertS2NoEntPreWin` (`w_*`) proved twice, proved once.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 case S2 (helper, geometry, copy of #3613 `up_sight`) | `eup_sight` | PROVED |
| [Bhagat2024Fat] §3.2 case S2 (helper, geometry) | `eup_sees_line` | PROVED |
| [Bhagat2024Fat] §3.2 case S2 (helper, rule level) | `eup_far` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- **Two adjacent robots of a horizontal line see each other.** -/
theorem eup_sight {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (l n : Fin k) (_hln : l ≠ n) (Y : ℝ) (hl : c l 1 = Y) (hn : c n 1 = Y)
    (hbetw : ∀ m, m ≠ l → m ≠ n → c m 1 = Y →
      ¬ (min (c l 0) (c n 0) < c m 0 ∧ c m 0 < max (c l 0) (c n 0)))
    (hoff : ∀ m, m ≠ l → m ≠ n → c m 1 ≤ Y ∨ Y + 2 < c m 1) :
    SeesFatBoundary c l n := by
  refine ⟨!₂[c l 0, Y + 1], Metric.mem_sphere.2 (eus_top (c l) Y hl),
    !₂[c n 0, Y + 1], Metric.mem_sphere.2 (eus_top (c n) Y hn), fun m hml hmn => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  rw [segment_eq_image'] at hw
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hw
  rw [Metric.mem_closedBall] at hwb
  have hd := pc_dist_sq (!₂[c l 0, Y + 1] + θ • (!₂[c n 0, Y + 1] - !₂[c l 0, Y + 1]) : P) (c m)
  obtain ⟨e0, e1⟩ := eus_seg (c l 0) (c n 0) Y θ
  rw [e0, e1] at hd
  have hdn := dist_nonneg
    (x := (!₂[c l 0, Y + 1] + θ • (!₂[c n 0, Y + 1] - !₂[c l 0, Y + 1]) : P)) (y := c m)
  have hle : (c l 0 + θ * (c n 0 - c l 0) - c m 0) ^ 2 + (Y + 1 - c m 1) ^ 2 ≤ 1 := by
    rw [← hd]; nlinarith
  rcases hoff m hml hmn with hlow | hhigh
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
    rcases dup_e_us_end hθ0 hθ1 hb with h | h
    · have h4 := hsep m l hml
      have hq := pc_dist_sq (c m) (c l)
      rw [← hx, h, hy, hl] at hq
      nlinarith
    · have h4 := hsep m n hmn
      have hq := pc_dist_sq (c m) (c n)
      rw [← hx, h, hy, hn] at hq
      nlinarith
  · nlinarith

/-- **A high robot sees every robot of the highest other line** (plane geometry): if robot `d`
is more than `2` above the line `Y` and every other robot is not above `Y`, then `d` sees every
robot `l` on `Y` (segment between the top points). -/
theorem eup_sees_line {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (d l : Fin k) (Y : ℝ) (hl : c l 1 = Y) (hd : Y + 2 < c d 1)
    (hoth : ∀ m, m ≠ d → c m 1 ≤ Y) : SeesFatBoundary c d l := by
  refine ⟨!₂[c d 0, c d 1 + 1], Metric.mem_sphere.2 (eus_top (c d) (c d 1) rfl),
    !₂[c l 0, Y + 1], Metric.mem_sphere.2 (eus_top (c l) Y hl),
    fun m hmd hml => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := pc_segment_parameter _ _ w hw
  rw [Metric.mem_closedBall] at hwb
  have hu := (pc_unit_sq _ _).1 hwb
  have e0 : (!₂[c d 0, c d 1 + 1] + θ • (!₂[c l 0, Y + 1] - !₂[c d 0, c d 1 + 1]) : P) 0 =
      c d 0 + θ * (c l 0 - c d 0) := by simp
  have e1 : (!₂[c d 0, c d 1 + 1] + θ • (!₂[c l 0, Y + 1] - !₂[c d 0, c d 1 + 1]) : P) 1 =
      c d 1 + 1 + θ * (Y + 1 - (c d 1 + 1)) := by simp
  rw [e0, e1] at hu
  have hm := hoth m hmd
  have hs := pc_sep_sq (hsep l m (Ne.symm hml))
  have hA0 : 0 ≤ (1 - θ) * (c d 1 - Y) := mul_nonneg (by linarith) (by linarith)
  have h1 : (c d 0 + θ * (c l 0 - c d 0) - c m 0) ^ 2 +
      2 * ((Y - c m 1) + (1 - θ) * (c d 1 - Y)) ≤ 0 := by
    nlinarith [sq_nonneg ((Y - c m 1) + (1 - θ) * (c d 1 - Y))]
  have hsq := sq_nonneg (c d 0 + θ * (c l 0 - c d 0) - c m 0)
  have hb0 : (1 - θ) * (c d 1 - Y) ≤ 0 := by linarith
  have hθ' : θ = 1 := by
    by_contra h
    have hlt : θ < 1 := lt_of_le_of_ne hθ1 h
    have : 0 < (1 - θ) * (c d 1 - Y) := mul_pos (by linarith) (by linarith)
    linarith
  have hcm : c m 1 = Y := by linarith
  have hu0 : (c d 0 + θ * (c l 0 - c d 0) - c m 0) ^ 2 ≤ 0 := by linarith
  rw [hθ'] at hu0
  have e2 : c d 0 + 1 * (c l 0 - c d 0) - c m 0 = c l 0 - c m 0 := by ring
  rw [e2] at hu0
  rw [hl, hcm, sub_self] at hs
  norm_num at hs
  linarith

/-- **The horizontal target of a `vertical move` robot is beyond every seen lower robot**
(rule level, global coordinates): two seen robots below it lie on the same side of the target. -/
theorem eup_far {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (q₁ q₂ : P × Col) (h₁ : q₁ ∈ oth p O) (h₂ : q₂ ∈ oth p O)
    (hb₁ : q₁.1 1 < p 1) (hb₂ : q₂.1 1 < p 1) :
    0 < (q₁.1 0 - (gRule σ p cVmove O).2 0) * (q₂.1 0 - (gRule σ p cVmove O).2 0) := by
  have e1 : (gRule σ p cVmove O).2 = flipX σ (hDest (flipX σ p) (flipO σ O)) := by
    show flipX σ (bRule (flipX σ p) cVmove (flipO σ O)).2 = _
    simp [MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS1Step.p1_b_vmove]
  have k1 := dup_e_hd (flipX σ p) (flipO σ O) _ (oth_flip' hσ h₁)
    (by show flipX σ q₁.1 1 < flipX σ p 1; rw [flip_apply1, flip_apply1]; exact hb₁)
  have k2 := dup_e_hd (flipX σ p) (flipO σ O) _ (oth_flip' hσ h₂)
    (by show flipX σ q₂.1 1 < flipX σ p 1; rw [flip_apply1, flip_apply1]; exact hb₂)
  have hs : hSide (flipX σ p) (flipO σ O) = 1 ∨ hSide (flipX σ p) (flipO σ O) = -1 := by
    unfold hSide
    split_ifs <;> simp
  rw [e1, flip_apply0, hDest_x]
  generalize (8 * ((oth (flipX σ p) (flipO σ O)).card : ℝ) *
    (⌈farD (flipX σ p) (flipO σ O) + (flipX σ p 1 - hl2Y (flipX σ p) (flipO σ O))⌉₊ : ℝ)) = D
    at k1 k2 ⊢
  generalize hSide (flipX σ p) (flipO σ O) = s at hs ⊢
  simp only [flip_apply0] at k1 k2 ⊢
  rw [abs_lt] at k1 k2
  rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl
  · apply mul_pos_of_neg_of_neg <;> linarith
  · apply mul_pos <;> linarith
  · apply mul_pos <;> linarith
  · apply mul_pos_of_neg_of_neg <;> linarith

end MobilityMatters.Survey.MutualVisibility.Shared
