module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.EUsSeg
public import MobilityMatters.Survey.MutualVisibility.Shared.EUsTop
public import MobilityMatters.Survey.MutualVisibility.Shared.DupEUsEnd

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): two adjacent robots of a horizontal line see each other (up_sight, plane geometry)

Piece of hub task #3501 (`PivotsS1Up.corners_up`, case S1 of `ready_s1`, #3405), [Bhagat2024Fat]
§3.2 case S1 and §3.3 (pp. 87-89).  Common hypotheses (where present): the S1 start of `ready_s1`
(`i ≠ j` on the topmost line `Y = start i 1`) and its two ends `a ≠ b` (least and largest `x` on the
topmost start line).  "No ready time up to `u`": no time `≤ u` has two robots `pivot` on one
horizontal line with every other robot `off`/`mid` and more than 8 below.
**To prove** `up_sight`: robots `l ≠ n` on the horizontal line `y = Y`, unit discs with centres at
least 2 apart, no other robot of the line strictly between them, and every other robot on or below
the line or more than 2 above it: then `l` and `n` see each other (boundary sight).  Route: the
segment between the top points `c l + (0, 1)` and `c n + (0, 1)` meets no other closed unit disc:
a robot of the line lies at horizontal distance at least 2 from the segment (`2 ≤ dist`), a robot
below the line at vertical distance more than 1, a robot more than 2 above at vertical distance
more than 1.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S1 (piece of #3501) | `up_sight` | PROVED (hub task #3613) |

Proof (hub task #3613): a point `w` of the segment has `w = (x, Y + 1)` with `x` between the
two `x`'s (`us_seg`).  A closed unit disc of a robot `m` containing `w` forces `c m 1 = Y`
(below the line the vertical gap exceeds 1; more than 2 above, too) and `c m 0 = x`; by `hbetw`
`x` is an end (`us_end`), so `c m` coincides with `c l` or `c n`, against `hsep`.  Helpers
`us_dsq`, `us_top`, `us_seg`, `us_end`.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The squared distance in coordinates. -/
theorem us_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- The top point of a unit disc lies on its boundary. -/
theorem us_top (x : P) (Y : ℝ) (hx : x 1 = Y) : dist (!₂[x 0, Y + 1] : P) x = 1 := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.eus_top x Y hx

/-- Coordinates of a point of the horizontal segment at height `Y + 1`. -/
theorem us_seg (a b Y θ : ℝ) :
    (!₂[a, Y + 1] + θ • (!₂[b, Y + 1] - !₂[a, Y + 1]) : P) 0 = a + θ * (b - a) ∧
    (!₂[a, Y + 1] + θ • (!₂[b, Y + 1] - !₂[a, Y + 1]) : P) 1 = Y + 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.eus_seg a b Y θ

/-- A point of the segment between `a` and `b` that is not strictly inside it is an end. -/
theorem us_end {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hb : ¬ (min a b < a + θ * (b - a) ∧ a + θ * (b - a) < max a b)) :
    a + θ * (b - a) = a ∨ a + θ * (b - a) = b :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_e_us_end h0 h1 hb

/-- **Two adjacent robots of a horizontal line see each other.** -/
theorem up_sight {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (l n : Fin k) (hln : l ≠ n) (Y : ℝ) (hl : c l 1 = Y) (hn : c n 1 = Y)
    (hbetw : ∀ m, m ≠ l → m ≠ n → c m 1 = Y →
      ¬ (min (c l 0) (c n 0) < c m 0 ∧ c m 0 < max (c l 0) (c n 0)))
    (hoff : ∀ m, m ≠ l → m ≠ n → c m 1 ≤ Y ∨ Y + 2 < c m 1) :
    SeesFatBoundary c l n := by
  refine ⟨!₂[c l 0, Y + 1], Metric.mem_sphere.2 (us_top (c l) Y hl),
    !₂[c n 0, Y + 1], Metric.mem_sphere.2 (us_top (c n) Y hn), fun m hml hmn => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  rw [segment_eq_image'] at hw
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hw
  rw [Metric.mem_closedBall] at hwb
  have hd := us_dsq (!₂[c l 0, Y + 1] + θ • (!₂[c n 0, Y + 1] - !₂[c l 0, Y + 1]) : P) (c m)
  obtain ⟨e0, e1⟩ := us_seg (c l 0) (c n 0) Y θ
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
    rcases us_end hθ0 hθ1 hb with h | h
    · have h4 := hsep m l hml
      have hq := us_dsq (c m) (c l)
      rw [← hx, h, hy, hl] at hq
      nlinarith
    · have h4 := hsep m n hmn
      have hq := us_dsq (c m) (c n)
      rw [← hx, h, hy, hn] at hq
      nlinarith
  · nlinarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpSight
