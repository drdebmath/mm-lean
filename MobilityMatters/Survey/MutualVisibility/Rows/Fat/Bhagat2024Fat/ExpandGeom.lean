module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): after doubling both arcs have free space (S4 geometry)

Piece of hub task #3418 (`Expand.expand_step`), [Bhagat2024Fat] §3.5 p. 93 (after the expansion
`a_l ≥ 5`, `b_l ≥ 4`).  **To prove** `doubled_free`: in a view whose radius `rad O` is `2 R` with
`R ≥ 5` and whose `vertex` robots are at most `R` above the pivotal line, FreeSpaceChecking
(`FreeS`) succeeds on both sides.  Pure geometry, used by `ExpandQuiet` and `ExpandRun`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.5 p. 93 (free space after doubling) | `doubled_free` | PROVED |

Status (hub task #3503, 12 Dec 2026): `doubled_free` PROVED (helpers `topY_bounds`: the top of
the arc robots lies between `pY O` and `pY O + R`; `doubled_free_side`: on that height the arc of
radius `2 R ≥ 10` leaves horizontal room at least `5`).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandGeom

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- Helper: the top height of the arc robots lies between `pY O` and `pY O + R`. -/
theorem topY_bounds (O : Finset (P × Col)) (s R : ℝ) (hR : 0 ≤ R)
    (hv : ∀ x ∈ O, x.2 = cVertex → x.1 1 ≤ pY O + R) :
    pY O ≤ topY O s ∧ topY O s ≤ pY O + R := by
  unfold topY
  split_ifs with h
  · refine ⟨le_max_left _ _, max_le (by linarith) (Finset.sup'_le _ _ fun x hx => ?_)⟩
    simp only [arcS, Finset.mem_filter] at hx
    exact hv x hx.1 hx.2.1
  · exact ⟨le_rfl, by linarith⟩

/-- Helper: one side of `doubled_free`. -/
theorem doubled_free_side (O : Finset (P × Col)) (R s : ℝ) (hR : 5 ≤ R) (hrad : rad O = 2 * R)
    (hs : s * s = 1) (hv : ∀ x ∈ O, x.2 = cVertex → x.1 1 ≤ pY O + R) : FreeS O s := by
  obtain ⟨h1, h2⟩ := topY_bounds O s R (by linarith) hv
  refine ⟨?_, by linarith⟩
  have hsq : (5 : ℝ) ≤ Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) := by
    rw [Real.le_sqrt' (by norm_num), hrad]
    nlinarith
  have : s * (arcX O s (topY O s) - cx O) = Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) := by
    unfold arcX
    rw [add_sub_cancel_left, ← mul_assoc, hs, one_mul]
  linarith

/-- **Both arcs are free after doubling** ([Bhagat2024Fat] §3.5 p. 93). -/
theorem doubled_free (O : Finset (P × Col)) (R : ℝ) (hR : 5 ≤ R) (hrad : rad O = 2 * R)
    (hv : ∀ x ∈ O, x.2 = cVertex → x.1 1 ≤ pY O + R) :
    FreeS O 1 ∧ FreeS O (-1) :=
  ⟨doubled_free_side O R 1 hR hrad (by norm_num) hv,
    doubled_free_side O R (-1) hR hrad (by norm_num) hv⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandGeom
