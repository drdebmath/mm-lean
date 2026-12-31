module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): two robots above all others see each other (al_sight)

Piece of hub task #3502 (`PivotsS1Align.align_s1`, case S1 of `ready_s1`, #3405), [Bhagat2024Fat]
§3.3 (pp. 88-89), plane geometry.  **To prove** `al_sight`: if two robots `x ≠ y` are more than 2
above the height `Y` and every other robot is on or below `Y`, then `x` sees `y` (boundary sight
`SeesFatBoundary`).  Route: take the top points `c x + (0, 1)` and `c y + (0, 1)` of the two discs;
the segment between them stays more than `Y + 3` high, while every other closed unit disc lies at
height at most `Y + 1`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3, geometry (piece of #3502) | `al_sight` | PROVED (hub task #3618) |

Helpers (hub task #3618): `als_top_sphere` (the top point is on the unit circle), `als_ball_y`
(a point of a closed unit disc is at most 1 above its centre), `als_seg_y` (a segment between two
points higher than `h` stays higher than `h`).  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1AlignSight

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The top point `a + (0, 1)` of the disc of centre `a`. -/
theorem als_top_sphere (a : P) : a + !₂[0, 1] ∈ Metric.sphere a 1 := by
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
    Fin.sum_univ_two]
  simp

/-- The height of a point is at most one more than the height of a disc centre it is in. -/
theorem als_ball_y {a z : P} (h : z ∈ Metric.closedBall a 1) : z 1 ≤ a 1 + 1 := by
  rw [Metric.mem_closedBall] at h
  have h1 : |z 1 - a 1| ≤ dist z a := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le z a 1
  have := (abs_le.1 (h1.trans h)).2
  linarith

/-- A point of the segment between two points higher than `h` is higher than `h`. -/
theorem als_seg_y {p q z : P} {h : ℝ} (hp : h < p 1) (hq : h < q 1)
    (hz : z ∈ segment ℝ p q) : h < z 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have : (a • p + b • q) 1 = a * p 1 + b * q 1 := by simp
  rw [this]
  rcases ha.eq_or_lt with rfl | ha'
  · simp at hab; subst hab; simpa using hq
  · have he : a * p 1 + b * q 1 - h = a * (p 1 - h) + b * (q 1 - h) := by
      linear_combination h * hab
    nlinarith [mul_pos ha' (sub_pos.2 hp), mul_nonneg hb (sub_pos.2 hq).le]

/-- **Two robots above every other robot see each other.** -/
theorem al_sight {k : ℕ} (c : Fin k → P) (x y : Fin k) (hxy : x ≠ y) (Y : ℝ)
    (hx : Y + 2 < c x 1) (hy : Y + 2 < c y 1)
    (hoth : ∀ m, m ≠ x → m ≠ y → c m 1 ≤ Y) :
    SeesFatBoundary c x y := by
  refine ⟨c x + !₂[0, 1], als_top_sphere _, c y + !₂[0, 1], als_top_sphere _, ?_⟩
  intro l hlx hly
  apply Set.eq_empty_iff_forall_notMem.2
  rintro z ⟨hzs, hzb⟩
  have hp : Y + 3 < (c x + !₂[0, 1] : P) 1 := by simp; linarith
  have hq : Y + 3 < (c y + !₂[0, 1] : P) 1 := by simp; linarith
  have h1 := als_seg_y hp hq hzs
  have h2 := als_ball_y hzb
  have h3 := hoth l hlx hly
  linarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1AlignSight
