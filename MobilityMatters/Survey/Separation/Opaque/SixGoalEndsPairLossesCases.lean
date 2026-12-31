module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLosses

/-!
# Six robots: a bound for the depths that does not grow from loss to loss, and a loss without its third case

Hub task #8097 (continues #8078, `Opaque/SixGoalEndsPairLosses.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.  It stays OPEN whether a `Pair` can be lost again and again without `Goal3`** (item (3) of the task): no bound on the number of losses and no such run is given.  Proved for every choice:

* **Item (1), a bound that does not grow.**  Call a `Pair` *tame* if its depths are bounded by `SixGoalEndsPairLossesDepth K` with `6 K ≤ 11 W`; then nobody is deeper than `3 W`.  **From a tame `Pair` on every later `Pair` is tame, over any number of ways in** (`_steady`).
  **If ends go in again and again, every start comes to such a `Pair`** (`_settles`), after a number of ways in that is bounded by the first `K` and `W` (`_reaches`).  The old `_tame` asks for `6 K ≤ 5 W`; that is not shown here.  With `11` in place of `5` its conclusion holds as well (`_before`).
* **Item (2), case (3) of `SixGoalEndsPairLossesLoss`, is settled for all late losses**: from a tame `Pair` a way out takes nobody to a heir place (`_wayOut`), so a loss does not need it (`_before`, `_often`).  Rounds in which both ends go out with a robot deeper than `2 W` are not excluded themselves; they cause no loss.
* **The new residual** `SixGoalEndsPairLossesCasesLoss` has only the cases (1) and (2), every `Pair` in it is tame, and in case (1) the state before the round is in `SixGoalEndsPairLossesCasesShut`, a condition on ONE state.  It is contained in the old one (`_smaller`).

"The circle" is the one over the ends as diameter, `W` the distance of the ends in the same round, `R = W / 2`.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower; "deep" is measured from their level.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  `Departure`: an end goes in.
"Heir place": the place of the circle at the angle `brk m` on either side, `m` the number of colours of the palette.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase.

## Status

All names start with `sixGoalEndsPairLossesCases` or `SixGoalEndsPairLossesCases`; the table leaves this out.  All is for six robots, except the real forms.  "Run" stands for the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots).
"Both" stands for `FiveAfterBothRound col χ τ s o p e f u u'`: one round of `step5 χ` from the `Pair o` of `e`, `f`, distinct places, signs `1` or `-1`, both ends go in, and `u`, `u'` are the outermost of the others on the sides of `e` and `f`.  PROVED: axioms `propext`, `Classical.choice`, `Quot.sound` only.

| statement | name | status and hypotheses |
|---|---|---|
| **what a run without `Goal3` does, any start**: from some round on every `Pair` is tame and there are losses as in `Loss` after every round; or one `Pair` for ever, with the alternatives of `sixGoalEndsPairReturns_run` | `_run` | PROVED.  Run; never `Goal3` from `T` on |
| **ends that go in again and again: from some round on every `Pair` is tame, and two losses as in `Loss` after every round** | `_often` | PROVED.  Run; never `Circle` from `T` on; `Departure` again and again |
| two losses one after the other, tame in between, and before the second one (1) both ends went in from `Shut`, are replaced at once, and a robot is on a heir place; or (2) a round with resting ends in `SixGoalEndsPairLossesLong` | `Loss` | DEFINED |
| **`Loss` is contained in `SixGoalEndsPairLossesLoss`** | `_smaller` | PROVED for every sequence of configurations.  `Loss` |
| **from some round on every `Pair` is tame** | `_settles` | PROVED.  Run; `Departure` again and again |
| at the latest after `N` ways in | `_reaches` | PROVED.  Run; `Departure` again and again; `0 ≤ K`, `Depth K` in round `v`; `W₀ ≤ W`, `6 K ≤ 11 W + 4 N W₀` |
| **from a tame `Pair` on every later `Pair` is tame** | `_steady` | PROVED.  Run; tame in round `r`; `r ≤ t`; the `Pair` in round `t` |
| the tame state: `SixGoalEndsPairLossesDepth K` for some `K` with `0 ≤ K`, `6 K ≤ 11 W` | `Tame` | DEFINED, a condition on one configuration |
| all are at most `3 W` deep in it | `Tame.deep` | PROVED.  `Tame` |
| it lasts up to the next `Departure`; after it the next `Pair` is tame | `Tame.run`, `Tame.next` | PROVED.  Run; `Tame`; for `.run` no `Departure` in these rounds, for `.next` a `Departure` in the round |
| **a way out from a tame `Pair` takes nobody to a heir place** | `_wayOut` | PROVED.  Run; `2 ≤ m`; `Tame`; no `Departure` in the round, an end moves |
| **a loss from a tame `Pair` with nobody on a heir place needs a round with resting ends in `SixGoalEndsPairLossesLong`**, so ends of two colours | `_before` | PROVED.  Run; tame in round `v`, nobody on a heir place in it; `Departure` in round `t`, `v ≤ t`, none from `v` to before `t`; no `Circle` from `v` to before `t` |
| the state before both ends go in: both heir places taken, one robot off the circle hidden from each end by a robot of the circle | `Shut` | DEFINED, a condition on one configuration |
| both ends go in only from this state | `_shut` | PROVED.  Run; no `Circle` before the round; both ends go in |
| **the next `Pair` after a way in of one end or of both**: no `Pair` before it; `6 K' ≤ 11 W'` whatever `K` was, or `K' = 7 / 6 W + K` and `W' ≥ 2 W` | `_next` | PROVED.  Run; `0 ≤ K`, `Depth K` and `Departure` in round `r` |
| the climb to it, with its first round and four times the distance | `_climbed` | PROVED.  Run; `2 ≤ m`; `o = 1` or `o = -1`; not all in one column, `f` alone on top, all at most `K` below it, `0 ≤ K`, in round `x`; `x ≤ w`, `Pair o` of `u`, `f` in `w`; no `Departure` from `x` to before `w` |
| the last round of the climb | `_four` | PROVED.  `Run`; `o = 1` or `o = -1`; not all in one column; `u ≠ f` the ends, `f` alone on top and resting; `Pair o` of `u`, `f` after the round |
| **both ends go in: after the round every robot is at most `5 / 2` of the distance of the two new ends below each of them**, whatever the depths were before | `_drop` | PROVED.  Both, for `o = -1`; `2 ≤ m` |
| the same from the old level: at most `R + 3 / 2` of the old distance of `u`, `u'` | `_new` | PROVED.  Both, for `o = -1`; `2 ≤ m` |
| the depths before that round | `_old` | PROVED.  Both; `2 ≤ m`; the robot is no end |
| the same for a robot off the circle if `u'` is on the heir place | `_side` | PROVED.  Both; `2 ≤ m`; the robot is no end, off the circle; `u'` on the heir place of its side |
| both heir places are taken, by two robots | `_heirs` | PROVED.  Both |
| `u` or `u'` is on its heir place | `_one` | PROVED.  Both; a robot that is no end is off the circle |
| the upper one `k` of a level pair over a robot off the circle is on the circle | `_level` | PROVED.  Both; the three robots are no ends; that robot off the circle; `k ≠ l`, level, higher than it |
| seven different robots | `_seven` | PROVED.  A list of seven without repetition; conclusion `False` |
| the slope to a heir place; a place behind one of the circle; its depth; depths on a circle | `_slope`, `_ray`, `_real`, `_radius`, `_mid` | PROVED, on reals.  The hypotheses are those of the statements |
| `cos (brk m) ≤ 5 / 13` | `_cos` | PROVED.  `2 ≤ m` |
| whether a `Pair` can be lost again and again without `Goal3` | no name | OPEN |

## The proof

* **One end goes in.**  The new end `u` was on the circle beyond the middle column, seen from the other end `f`, and does not go inwards.  So it is at least `W / 2` from the column of `f`.  It comes to the level of `f` by a climb in which it sees `f` and one more robot, so the new distance is at least four times this: `W' ≥ 2 W`.
  With `K' = 7 / 6 W + K` of `sixGoalEndsPairLosses_next`, `6 K' - 11 W' ≤ 6 K - 11 W - 4 W`.  So the excess `6 K - 11 W` falls by `4 W` at least, and once it is not positive it stays so.
* **Both ends go in.**  All that they see is on the circle, so a robot `z` off it is hidden from both.  The two heir places are taken.  With `z` these are three of the four robots, so the outermost robot `u` or `u'` of one side is on its heir place.
  The robot that hides `z` from this end is not nearer to it than the heir place, so the ray to `z` has at most the slope `√((1 + c) / (1 - c)) ≤ 1 + 13 / 10 c`, `c = cos (brk m) ≤ 5 / 13`, and `z` is not beyond the other outermost robot.  This gives the depth `R + 3 / 2 D`, `D` the distance of the columns of `u`, `u'`.
  In the round the others stay on the circle.  `z` is blind; it lands in the disc over two level robots, which are on the circle, or above another robot.  The new ends are on the circle, at least `R - D'` deep, `D' ≥ D` their new distance.  So all are at most `5 / 2 D'` below them, and the old `K` does not occur.
* **Ways out.**  By `sixGoalEndsPairLosses_out` a robot on a heir place after a way out is deeper than `3 W`, `W` the old distance.  In a tame state it is at most `7 / 6 W + K ≤ 3 W` deep.

`_four` takes over a part of the proof of `sixGoalEndsPairLosses_climb`, `_climbed` that of `sixGoalEndsPairLosses_climbed`, `_before` and `_often` those of `sixGoalEndsPairLosses_before` and `_often`, with small changes.

## What is not covered

* **Whether a `Pair` can be lost again and again without `Goal3`** (item (3) of the task).  No bound on the number of losses, and no run with infinitely many.
* **Case (1) of `Loss`**: both ends went in from `Shut`, the two new ends are level at once and a robot is on a heir place.  Not excluded, and not shown to come in a run.
* **Case (2) of `Loss`**: `SixGoalEndsPairLossesLong`, ends of two colours.  Not excluded, and not shown to come in a run.
* Case (3) of the old residual before the first tame `Pair`: there a loss may need it; no run is given in which it does.  Rounds from a tame `Pair` in which both ends go out with a robot deeper than `2 W`: not excluded.
* The bound `6 K ≤ 5 W` of `sixGoalEndsPairLosses_tame` for the later `Pair`s: not shown; `_before` does without it.
* The colours of the new ends.
* That `Loss` is strictly smaller than `SixGoalEndsPairLossesLoss` in some run: only the containment is proved, no example is given.
* The low landings (`SixGoalEndsPairReturnsLow`), which belong to another task; `_run` has the alternatives of #8059 for a `Pair` that stays, unchanged.  So also whether a `Pair` can stay for ever without `Goal3`, and the residual `SixGoalEndsMovingFewLeft`.
* Losses after the full semicircle: `_before`, `_shut`, `_often`, `_run` do not treat them; the bound for the depths holds there too.
* A bound on the number of epochs until `Goal3`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Any other number of robots.
* The algorithm as printed, and Theorem 1 of the paper.

Everything marked PROVED is a proof in Lean; no computation is used, and no search or simulation was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCases
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsReturn
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLow
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLate
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingThree
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingFew
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothOne
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairStays
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairReturns
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base)
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLosses

noncomputable section

open Classical

/-! ## Real forms -/

/-- The slope of the ray to a heir place, for two colours or more. -/
theorem sixGoalEndsPairLossesCases_slope {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 5 / 13) : 1 + c ≤ (1 - c) * (1 + 13 / 10 * c) ^ 2 := by
  have := mul_nonneg (mul_nonneg c0 (sub_nonneg.2 c1)) (by linarith : 0 ≤ 169 / 100 * c + 156 / 100)
  nlinarith

/-- A place behind a place of the circle, seen from an end: the nearer the hiding place may be to the end, the deeper it can be. -/
theorem sixGoalEndsPairLossesCases_ray {W X V t z : ℝ} (t0 : 0 < t) (X0 : 0 < X) (hw : (t * V) ^ 2 = t * X * (W - t * X)) (hz : z ≤ t * X) (W0 : 0 < W) : z * V ^ 2 ≤ X ^ 2 * (W - z) := by
  have y0 : 0 < t * X := mul_pos t0 X0
  have h1 : t * X * V ^ 2 = X ^ 2 * (W - t * X) := by
    have : t * (t * X * V ^ 2) = t * (X ^ 2 * (W - t * X)) := by linear_combination X * hw
    exact mul_left_cancel₀ t0.ne' this
  refine le_of_mul_le_mul_left ?_ y0
  have h2 := mul_nonneg (mul_nonneg (sq_nonneg X) W0.le) (sub_nonneg.2 hz)
  calc t * X * (z * V ^ 2) = z * (t * X * V ^ 2) := by ring
    _ = z * (X ^ 2 * (W - t * X)) := by rw [h1]
    _ ≤ t * X * (X ^ 2 * (W - z)) := by nlinarith

/-- **How deep such a place is** if the hiding place is not nearer to the end than the heir place; `C` is how far the column `Y` can be beyond the middle. -/
theorem sixGoalEndsPairLossesCases_real {R C c Y V : ℝ} (R0 : 0 < R) (C0 : 0 ≤ C) (c0 : 0 ≤ c) (c1 : c ≤ 5 / 13) (Y0 : 0 ≤ Y) (hY : Y ≤ R + C) (h : R * (1 - c) * V ^ 2 ≤ Y ^ 2 * (2 * R - R * (1 - c))) :
    V ≤ R + 3 / 2 * (C + R * c) := by
  have h1 : (1 - c) * V ^ 2 ≤ Y ^ 2 * (1 + c) := by
    refine le_of_mul_le_mul_left ?_ R0
    linarith
  have h2 : (1 - c) * V ^ 2 ≤ (1 - c) * (Y * (1 + 13 / 10 * c)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (sixGoalEndsPairLossesCases_slope c0 c1) (sq_nonneg Y)
    linarith
  have h3 : V ^ 2 ≤ (Y * (1 + 13 / 10 * c)) ^ 2 := le_of_mul_le_mul_left h2 (by linarith)
  have h4 : V ≤ Y * (1 + 13 / 10 * c) := (abs_le_of_sq_le_sq' h3 (by positivity)).2
  have h5 : Y * (1 + 13 / 10 * c) ≤ (R + C) * (1 + 13 / 10 * c) := mul_le_mul_of_nonneg_right hY (by positivity)
  have h6 := mul_nonneg C0 (sub_nonneg.2 c1)
  have h7 := mul_nonneg R0.le c0
  nlinarith

/-- A place of a circle is at most the radius deep. -/
theorem sixGoalEndsPairLossesCases_radius {x y v : ℝ} (h0 : 0 ≤ x + y) (h : v ^ 2 = x * y) : v ≤ (x + y) / 2 :=
  (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x - y)]) (by linarith)).2

/-- A place of a circle is at least as deep as the radius less its distance from the middle column. -/
theorem sixGoalEndsPairLossesCases_mid {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (v0 : 0 ≤ v) (h : v ^ 2 = x * y) : min x y ≤ v := by
  refine (abs_le_of_sq_le_sq' ?_ v0).2
  rw [h]
  rcases le_total x y with k | k
  · rw [min_eq_left k]; nlinarith
  · rw [min_eq_right k]; nlinarith

theorem sixGoalEndsPairLossesCases_cos {m : ℕ} (m2 : 2 ≤ m) : Real.cos (brk m) ≤ 5 / 13 := by
  obtain ⟨-, h1⟩ := fiveDepartureCount_slope m2
  obtain ⟨c0, s0, c1⟩ := fiveNextPair_cos (m := m) (by omega)
  have h2 := Real.sin_sq_add_cos_sq (brk m)
  have h3 : (2 * Real.sin (brk m)) ^ 2 ≤ (3 * (1 - Real.cos (brk m))) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  by_contra h
  push Not at h
  nlinarith [mul_pos (sub_pos.2 c1) (sub_pos.2 h)]

/-! ## Both ends go in: the depths before the round -/

section Both

variable {m : ℕ} {p : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {o : ℝ} {a b e f h h' j k l u u' z : Fin 6}

/-- Seven robots are not six. -/
theorem sixGoalEndsPairLossesCases_seven (N : [a, b, h, h', z, u, u'].Nodup) : False := by
  have := N.length_le_card
  simp at this

/-- A robot off the circle, if the new end on the side of `f` is on the heir place. -/
theorem sixGoalEndsPairLossesCases_side (m2 : 2 ≤ m) (T : FiveAfterBothRound col χ τ s o p e f u u') (hh : FivePairRoundsHeir m (-o) p f e u') (ze : z ≠ e) (zf : z ≠ f) (out : fiveAfterBothIn o p e f (p z) ≠ 0) :
    p e 1 - p z 1 ≤ fiveFarWidth o p e f / 2 + 3 / 2 * (o * p u 0 - o * p u' 0) := by
  obtain ⟨hχ, hp, H, hs, he, hf, U, U'⟩ := id T
  have H' := Pair.swap H
  have S' := fiveAfterBoth_sight (m := m) (col := col) hχ hp H' hs hf
  obtain ⟨-, w, wf, we, hw, t, t0, t1, e0, e1⟩ := (fiveAfterBoth_shield hp H' S' zf ze).resolve_left (by rw [fiveAfterBoth_swap H]; exact out)
  have hW := fiveFarWidth_pos H
  have w0 := U'.le w wf we
  have z0 := U.le z ze zf
  have mid := (fiveAfterBoth_outer (m := m) (col := col) hχ hp H hs he U).1.2.2.2.2
  have zs := H.strict ze zf
  obtain ⟨h1, -⟩ := hh
  rw [fiveBills_width_swap] at h1
  obtain ⟨c0, -, -⟩ := fiveNextPair_cos (m := m) (by omega)
  have c1 := sixGoalEndsPairLossesCases_cos m2
  unfold fiveAfterBothIn at hw
  have eW : fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
  generalize fiveFarWidth o p e f = W at hW h1 eW ⊢
  generalize Real.cos (brk m) = c at h1 c0 c1
  have hw' : (t * (p f 1 - p z 1)) ^ 2 = t * (o * p z 0 - o * p f 0) * (W - t * (o * p z 0 - o * p f 0)) := by
    rw [← e1]
    have e2 : o * p w 0 - o * p f 0 = t * (o * p z 0 - o * p f 0) := by linarith
    rw [← e2, eW]
    linear_combination -hw
  have hz : W / 2 * (1 - c) ≤ t * (o * p z 0 - o * p f 0) := by linarith
  have r := sixGoalEndsPairLossesCases_ray t0 (sub_pos.2 zs.1) hw' hz hW
  have := sixGoalEndsPairLossesCases_real (R := W / 2) (C := o * p u 0 - (o * p e 0 + o * p f 0) / 2) (c := c) (Y := o * p z 0 - o * p f 0) (V := p f 1 - p z 1) (by linarith) (by linarith) c0.le c1
    (by linarith) (by linarith) (by rw [show 2 * (W / 2) = W by ring]; exact r)
  rw [H.lev] at this
  linarith

/-- The two heir places are taken, by two robots. -/
theorem sixGoalEndsPairLossesCases_heirs (T : FiveAfterBothRound col χ τ s o p e f u u') : ∃ h h', h ≠ e ∧ h ≠ f ∧ h' ≠ e ∧ h' ≠ f ∧ h ≠ h' ∧ FivePairRoundsHeir m o p e f h ∧ FivePairRoundsHeir m (-o) p f e h' := by
  obtain ⟨hχ, hp, H, hs, he, hf, U, U'⟩ := id T
  obtain ⟨h, h1, h2, -, hh, -⟩ := fivePairRounds_heirs hp H hs he
  obtain ⟨h', h1', h2', -, hh', -⟩ := fivePairRounds_heirs hp (Pair.swap H) hs hf
  have hm := Fin.pos (col e)
  have m1 := (fiveAfterBoth_heir H hm hh).2
  have m2 := (fiveAfterBoth_heir (Pair.swap H) hm hh').2
  exact ⟨h, h', h1, h2, h2', h1', fun k => by rw [k] at m1; linarith, hh, hh'⟩

/-- The outermost robot of the others is on the heir place if a robot of the heir place is not inside of it. -/
theorem sixGoalEndsPairLossesCases_one (T : FiveAfterBothRound col χ τ s o p e f u u') (ze : z ≠ e) (zf : z ≠ f) (out : fiveAfterBothIn o p e f (p z) ≠ 0) : FivePairRoundsHeir m o p e f u ∨ FivePairRoundsHeir m (-o) p f e u' := by
  obtain ⟨h, h', h1, h2, h1', h2', hn, hh, hh'⟩ := sixGoalEndsPairLossesCases_heirs T
  obtain ⟨hχ, hp, H, hs, he, hf, U, U'⟩ := id T
  have hm := Fin.pos (col e)
  have m1 := fiveAfterBoth_heir H hm hh
  have m2 := fiveAfterBoth_heir (Pair.swap H) hm hh'
  have k1 := (fiveAfterBoth_outer (m := m) (col := col) hχ hp H hs he U).1
  have k2 := (fiveAfterBoth_outer (m := m) (col := col) hχ hp (Pair.swap H) hs hf U').1
  have g1 := (fiveAfterBoth_next hp H (fiveAfterBoth_sight (m := m) (col := col) hχ hp H hs he) U).1
  have g2 := (fiveAfterBoth_next hp (Pair.swap H) (fiveAfterBoth_sight (m := m) (col := col) hχ hp (Pair.swap H) hs hf) U').1
  rw [fiveAfterBoth_swap H] at m2 g2
  by_contra hno
  obtain ⟨n1, n2⟩ := not_or.1 hno
  have a1 : h ≠ u := fun k => n1 (k ▸ hh)
  have a2 : h' ≠ u' := fun k => n2 (k ▸ hh')
  have a3 : h ≠ u' := fun k => by have := m1.2; rw [k] at this; linarith [k2.2.2.2.2]
  have a4 : h' ≠ u := fun k => by have := m2.2; rw [k] at this; linarith [k1.2.2.2.2]
  have a5 : h ≠ z := fun k => out (k ▸ m1.1)
  have a6 : h' ≠ z := fun k => out (k ▸ m2.1)
  have a7 : z ≠ u := fun k => out (k ▸ g1)
  have a8 : z ≠ u' := fun k => out (k ▸ g2)
  have a9 : u ≠ u' := fun k => by have := k1.2.2.2.2; rw [k] at this; linarith [k2.2.2.2.2]
  refine sixGoalEndsPairLossesCases_seven (a := e) (b := f) (h := h) (h' := h') (z := z) (u := u) (u' := u') ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨H.ne.symm, h1.symm, h1'.symm, ze.symm, U.ne.symm, U'.nf.symm⟩, ⟨h2.symm, h2'.symm, zf.symm, U.nf.symm, U'.ne.symm⟩, ⟨hn, a5, a1, a3⟩, ⟨a6, a4, a2⟩, ⟨a7, a8⟩, a9⟩

/-- **Both ends go in: how deep all others are before the round**, whatever the depths were before. -/
theorem sixGoalEndsPairLossesCases_old (m2 : 2 ≤ m) (T : FiveAfterBothRound col χ τ s o p e f u u') (ze : z ≠ e) (zf : z ≠ f) : p e 1 - p z 1 ≤ fiveFarWidth o p e f / 2 + 3 / 2 * (o * p u 0 - o * p u' 0) := by
  have H := T.pair
  have k1 := (fiveAfterBoth_outer (m := m) (col := col) T.choose T.inj H T.sign T.goE T.nextE).1
  have k2 := (fiveAfterBoth_outer (m := m) (col := col) T.choose T.inj (Pair.swap H) T.sign T.goF T.nextF).1
  by_cases out : fiveAfterBothIn o p e f (p z) = 0
  · unfold fiveAfterBothIn at out
    have := sixGoalEndsPairLossesCases_radius (x := o * p e 0 - o * p z 0) (y := o * p z 0 - o * p f 0) (v := p e 1 - p z 1) (by linarith [H.lt]) (by linear_combination -out)
    unfold fiveFarWidth
    linarith [k1.2.2.2.2, k2.2.2.2.2]
  rcases sixGoalEndsPairLossesCases_one T ze zf out with h | h
  · have := sixGoalEndsPairLossesCases_side m2 (fiveAfterBoth_mirror T) (by rw [neg_neg]; exact h) zf ze (by rw [fiveAfterBoth_swap H]; exact out)
    rw [fiveBills_width_swap, H.lev] at this
    linarith
  · exact sixGoalEndsPairLossesCases_side m2 T h ze zf out

/-- Two level robots between the ends with a robot off the circle below them are on the circle. -/
theorem sixGoalEndsPairLossesCases_level (T : FiveAfterBothRound col χ τ s o p e f u u') (ze : z ≠ e) (zf : z ≠ f) (out : fiveAfterBothIn o p e f (p z) ≠ 0) (ke : k ≠ e) (kf : k ≠ f) (le : l ≠ e) (lf : l ≠ f) (kl : k ≠ l)
    (lev : p k 1 = p l 1) (low : p z 1 < p k 1) : fiveAfterBothIn o p e f (p k) = 0 := by
  by_contra kout
  obtain ⟨h, h', h1, h2, h1', h2', hn, hh, hh'⟩ := sixGoalEndsPairLossesCases_heirs T
  obtain ⟨hχ, hp, H, hs, he, hf, U, U'⟩ := id T
  have hm := Fin.pos (col e)
  have m1 := (fiveAfterBoth_heir H hm hh).1
  have m2 := (fiveAfterBoth_heir (Pair.swap H) hm hh').1
  rw [fiveAfterBoth_swap H] at m2
  have d1 := hh.2
  have d2 := hh'.2
  rw [fiveBills_width_swap, H.lev] at d2
  have kz : k ≠ z := fun h => by rw [h] at low; exact lt_irrefl _ low
  have lz : l ≠ z := fun h => by rw [lev, h] at low; exact lt_irrefl _ low
  -- besides `z` and `k` there are only the two robots of the heir places
  have only : ∀ x, x ≠ e → x ≠ f → x ≠ z → x ≠ k → p x 1 = p h 1 := fun x xe xf xz xk => by
    by_cases xh : x = h
    · rw [xh]
    by_cases xh' : x = h'
    · rw [xh', d1, d2]
    exfalso
    refine sixGoalEndsPairLossesCases_seven (a := e) (b := f) (h := h) (h' := h') (z := z) (u := k) (u' := x) ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨H.ne.symm, h1.symm, h1'.symm, ze.symm, ke.symm, xe.symm⟩, ⟨h2.symm, h2'.symm, zf.symm, kf.symm, xf.symm⟩, ⟨hn, fun k => out (k ▸ m1), fun k => kout (k ▸ m1), Ne.symm xh⟩,
      ⟨fun k => out (k ▸ m2), fun k => kout (k ▸ m2), Ne.symm xh'⟩, ⟨kz.symm, xz.symm⟩, xk.symm⟩
  obtain ⟨-, w, we, wf, hw, t, t0, t1, -, e1⟩ := (fiveAfterBoth_shield hp H (fiveAfterBoth_sight (m := m) (col := col) hχ hp H hs he) ke kf).resolve_left kout
  have w1 := only w we wf (fun k => out (k ▸ hw)) (fun k => kout (k ▸ hw))
  have l1 := only l le lf lz kl.symm
  have := H.low k ke kf
  rw [w1, ← l1, ← lev] at e1
  nlinarith

/-- **Both ends go in: how deep every robot is after the round**, measured from the old level, whoever else moves. -/
theorem sixGoalEndsPairLossesCases_new (m2 : 2 ≤ m) (T : FiveAfterBothRound col χ τ s (-1) p a b u u') (j : Fin 6) :
    p a 1 - step5 χ 6 m col τ s p j 1 ≤ (p b 0 - p a 0) / 2 + 3 / 2 * (p u' 0 - p u 0) := by
  obtain ⟨hχ, hp, H, hs, he, hf, U, U'⟩ := id T
  have H' := Pair.swap H
  have S := fiveAfterBoth_sight (m := m) (col := col) hχ hp H hs he
  have S' := fiveAfterBoth_sight (m := m) (col := col) hχ hp H' hs hf
  have hall := fiveAfterBoth_outside hp H S
  have hab := fiveQuiet_lt H
  have k1 := (fiveAfterBoth_outer (m := m) (col := col) hχ hp H hs he U).1
  have k2 := (fiveAfterBoth_outer (m := m) (col := col) hχ hp H' hs hf U').1
  have uu : 0 ≤ p u' 0 - p u 0 := by linarith [k1.2.2.2.2, k2.2.2.2.2]
  have old : ∀ z, z ≠ a → z ≠ b → p a 1 - p z 1 ≤ (p b 0 - p a 0) / 2 + 3 / 2 * (p u' 0 - p u 0) := fun z za zb => by
    have := sixGoalEndsPairLossesCases_old m2 T za zb
    unfold fiveFarWidth at this
    linarith
  have circ : ∀ x : P, fiveAfterBothIn (-1) p a b x = 0 → p a 1 - x 1 ≤ (p b 0 - p a 0) / 2 := fun x hx => by
    unfold fiveAfterBothIn at hx
    have := sixGoalEndsPairLossesCases_radius (x := x 0 - p a 0) (y := p b 0 - x 0) (v := p a 1 - x 1) (by linarith) (by linear_combination -hx)
    linarith
  by_cases ja : j = a
  · rw [ja]
    obtain ⟨-, -, h⟩ := fiveInside_lands hp H hs he
    linarith [circ (step5 χ 6 m col τ s p a) (by unfold fiveAfterBothIn; linear_combination -h)]
  by_cases jb : j = b
  · rw [jb]
    obtain ⟨-, -, h⟩ := fiveInside_lands hp H' hs hf
    rw [H.lev] at h
    linarith [circ (step5 χ 6 m col τ s p b) (by unfold fiveAfterBothIn; linear_combination -h)]
  by_cases hm : step5 χ 6 m col τ s p j = p j
  · rw [hm]; exact old j ja jb
  obtain ⟨h, -, -, -, -, -, -, hh, -⟩ := sixGoalEndsPairLossesCases_heirs T
  by_cases out : fiveAfterBothIn (-1) p a b (p j) = 0
  · obtain ⟨k, -⟩ := (fiveAfterBoth_circle (m := m) (col := col) (τ := τ) hχ hp H hs ja jb hall out hh).resolve_left hm
    linarith [circ _ k]
  -- `j` is off the circle, so it sees neither end
  have na : ¬ SeesOpaque p j a := fun k => out (S j ja (StageInside.sees_symm k))
  have nb : ¬ SeesOpaque p j b := fun k => out (by rw [← fiveAfterBoth_swap H]; exact S' j jb (StageInside.sees_symm k))
  have hj : j ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨ja, jb⟩
  obtain ⟨k, hk, l, hl, g1, g2, lev, low, -, D | ⟨⟨v, hv, v0, v1⟩, K⟩⟩ := sixGoalEndsNever_blind hχ hp hs H (sixGoalEndsNever_card H.ne.symm).le hj na nb hm
  · obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
    obtain ⟨la, lb⟩ := fiveQuiet_inner.1 hl
    have kl := g1.trans g2
    have c1 := circ _ (sixGoalEndsPairLossesCases_level T ja jb out ka kb la lb (fun h => by rw [h] at kl; exact lt_irrefl _ kl) lev low)
    have d := sixGoalEndsPairReturns_disc kl D
    have := U.le k ka kb
    have := U'.le l lb la
    linarith
  · obtain ⟨w, hw, wz, sw, w0, w1⟩ := sixGoalEndsPairReturns_below hp H hj hv v0 v1
    have := K.near w wz sw w0
    rw [abs_of_neg (by linarith)] at this
    linarith [old w (fiveQuiet_inner.1 hw).1 (fiveQuiet_inner.1 hw).2]

/-- **The same measured from each of the two new ends**: at most `5 / 2` of their distance.  Nothing is said about the depths before the round. -/
theorem sixGoalEndsPairLossesCases_drop (m2 : 2 ≤ m) (T : FiveAfterBothRound col χ τ s (-1) p a b u u') :
    0 < step5 χ 6 m col τ s p u' 0 - step5 χ 6 m col τ s p u 0 ∧ ∀ t, t = u ∨ t = u' → ∀ j, step5 χ 6 m col τ s p t 1 - step5 χ 6 m col τ s p j 1 ≤ 5 / 2 * (step5 χ 6 m col τ s p u' 0 - step5 χ 6 m col τ s p u 0) := by
  have H := T.pair
  have k1 := (fiveAfterBoth_outer (m := m) (col := col) T.choose T.inj H T.sign T.goE T.nextE).1
  have k2 := (fiveAfterBoth_outer (m := m) (col := col) T.choose T.inj (Pair.swap H) T.sign T.goF T.nextF).1
  have new := sixGoalEndsPairLossesCases_new m2 T
  generalize step5 χ 6 m col τ s p = q at k1 k2 new ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := k1
  obtain ⟨b1, b2, b3, b4, b5⟩ := k2
  rw [fiveAfterBoth_swap H] at b1
  rw [H.lev] at b4
  refine ⟨by linarith, fun t ht j => ?_⟩
  have low : ∀ x : P, fiveAfterBothIn (-1) p a b x = 0 → x 1 < p a 1 → p a 0 ≤ x 0 → x 0 ≤ p b 0 → min (x 0 - p a 0) (p b 0 - x 0) ≤ p a 1 - x 1 := fun x h h1 h2 h3 => by
    unfold fiveAfterBothIn at h
    exact sixGoalEndsPairLossesCases_mid (by linarith) (by linarith) (by linarith) (by linear_combination -h)
  have nj := new j
  rcases ht with rfl | rfl
  · have := low (q t) a1 a4 (by linarith) (by linarith)
    rw [min_eq_left (by linarith)] at this
    linarith
  · have := low (q t) b1 b4 (by linarith) (by linarith)
    rw [min_eq_right (by linarith)] at this
    linarith

end Both

/-! ## The next `Pair`: it is tame if both ends went in, and the excess falls if one did -/

section Next

variable {m : ℕ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {o K : ℝ} {a b a' b' e f u : Fin 6} {r t v w x : ℕ}

/-- **The new end goes four times as far out** in the round in which it comes to the level of the other end. -/
theorem sixGoalEndsPairLossesCases_four (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (hb : Broad (c v)) (uf : u ≠ f) (Of : Outer (-o) (c v) f) (Ou : Outer o (c v) u) (low : ∀ j, j ≠ f → c v j 1 < c v f 1) (ef : c (v + 1) f = c v f)
    (P : Pair o (c (v + 1)) u f) : 4 * (o * c v u 0 - o * c v f 0) ≤ o * c (v + 1) u 0 - o * c (v + 1) f 0 := by
  obtain ⟨s, hs, es⟩ := hr.step v
  have hσ : u ∈ σ v := by
    by_contra h
    have := low u uf
    rw [← run_rounds_idle hr v u h, ← ef, P.lev] at this; exact lt_irrefl _ this
  have C := fiveDepartureBound_climb (m := m) (col := col) (χ := χ) (τ := σ v) (hr.inj v) hb ho Ou hs hσ ⟨f, low u uf⟩
  rw [← es] at C
  have hx : c (v + 1) u 1 = c v f 1 := by rw [← P.lev, ef]
  have sf : SeesOpaque (c v) u f := by
    obtain ⟨i, -, h2, h3⟩ := C.who
    by_cases hi : i = f
    · rwa [hi] at h2
    · exact absurd (h3.symm.trans hx) (low i hi).ne
  have pos : ∀ i, i ≠ f → o * c v f 0 < o * c v i 0 := fun i hi => by
    rcases Of i hi with h | ⟨-, h⟩
    · linarith
    · exact absurd h (not_lt.2 (low i hi).le)
  obtain ⟨l, hl⟩ : (fiveQuietInner u f).Nonempty := Finset.card_pos.1 (by rw [sixGoalEndsNever_card uf]; norm_num)
  obtain ⟨lu, lf⟩ := fiveQuiet_inner.1 hl
  obtain ⟨g, gf, gu, sg⟩ : ∃ g, g ≠ f ∧ g ≠ u ∧ SeesOpaque (c v) u g := by
    by_cases sl : SeesOpaque (c v) u l
    · exact ⟨l, lf, lu, sl⟩
    obtain ⟨g, gu, -, ⟨t, t0, t1, e0, -⟩, sg⟩ := StageInside.nearest (hr.inj v) sl
    refine ⟨g, fun h => ?_, gu, sg⟩
    have h1 := pos l lf
    have h2 := pos u uf
    rw [h] at e0
    have e2 : o * c v f 0 = (1 - t) * (o * c v u 0) + t * (o * c v l 0) := by rw [e0]; ring
    nlinarith [mul_pos t0 (sub_pos.2 h1), mul_pos (sub_pos.2 t1) (sub_pos.2 h2)]
  have := C.two g f gf gu uf.symm sg sf f u (Or.inr sf) (Or.inl rfl)
  rw [hx] at this
  rw [ef]
  linarith [low u uf]

/-- **The climb, with the first round of the next `Pair`**: `sixGoalEndsPairLosses_climbed`, and there is no `Pair` before it, and its ends are four times as far apart as at the start of the climb. -/
theorem sixGoalEndsPairLossesCases_climbed (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (m2 : 2 ≤ m) (ho : o = 1 ∨ o = -1) (hb0 : Broad (c x)) (low1 : ∀ j, j ≠ f → c x j 1 < c x f 1) (K0 : 0 ≤ K) (hK : ∀ j, c x f 1 - c x j 1 ≤ K) (xw : x ≤ w)
    (Pw : Pair o (c w) u f) (nd : ∀ k, x ≤ k → k < w → ¬ Departure (c k) (c (k + 1))) :
    ∃ v a b, x ≤ v ∧ v ≤ w ∧ Pair (-1) (c v) a b ∧ (∀ k, x ≤ k → k < v → ∀ a' b', ¬ Pair (-1) (c k) a' b') ∧ 4 * (o * c x u 0 - o * c x f 0) ≤ c v b 0 - c v a 0 ∧
      (∀ j ∈ fiveQuietInner a b, c v a 1 - c v j 1 ≤ 2 / 3 * (c v b 0 - c v a 0) + K) ∧ ∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j := by
  obtain ⟨v, h1, h2, P, -, st, wide, -, hh⟩ := sixGoalEndsPairLosses_climb hχ hr m2 ho hb0 low1 xw Pw nd
  have uf := Pw.ne.symm
  have D := sixGoalEndsPairLosses_climbDepth hχ hr ho uf hb0 K0 hK h1 st wide
  have mono : ∀ k, x ≤ k → k ≤ v → o * c x u 0 - o * c x f 0 ≤ o * c k u 0 - o * c k f 0 := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k h ih =>
      intro h'
      obtain ⟨ef, Of, Ou, low⟩ := st k h (by omega)
      have := (sixGoalEndsPairLosses_falls hχ hr ho (run_broad hχ hr hb0 k h) Of Ou low uf ef).2
      rw [ef]; linarith [ih (by omega)]
  obtain ⟨ef, Of, Ou, low⟩ := st v h1 le_rfl
  have four := sixGoalEndsPairLossesCases_four hr ho (run_broad hχ hr hb0 v h1) uf Of Ou low ef P
  have M := mono v h1 le_rfl
  have none : ∀ k, x ≤ k → k < v + 1 → ∀ a' b', ¬ Pair (-1) (c k) a' b' := fun k k1 k2 a' b' Q => by
    obtain ⟨-, -, -, low⟩ := st k k1 (by omega)
    by_cases h : a' = f
    · have := low b' (fun h' => Q.ne (h'.trans h.symm))
      rw [Q.lev, h] at this; exact lt_irrefl _ this
    · exact absurd (low a' h) (not_lt.2 (fiveQuiet_top Q f))
  rcases ho with rfl | rfl
  · refine ⟨v + 1, f, u, by omega, h2, Pair.swap P, none, by linarith, fun j _ => by linarith [D j], fun j hj => ?_⟩
    obtain ⟨h3, h4⟩ := fiveQuiet_inner.1 hj
    exact (hh j h4 h3).2
  · refine ⟨v + 1, u, f, by omega, h2, P, none, by linarith, fun j _ => by rw [← P.lev]; linarith [D j], fun j hj => ?_⟩
    obtain ⟨h3, h4⟩ := fiveQuiet_inner.1 hj
    exact (hh j h3 h4).1

/-- **The next `Pair` after a way in, of one end or of both.**  `W` is the distance of the old ends, `W'` that of the new ones.  The next `Pair` comes, no end going in and no `Pair` before it.  Its depths are bounded with a constant `K'` that is at most `11 / 6 W'`, whatever `K` was; or `K' = 7 / 6 W + K`
and the ends are twice as far apart as before.  Nobody is on a heir place in it, or both ends went in and it is there at once. -/
theorem sixGoalEndsPairLossesCases_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (K0 : 0 ≤ K) (D : SixGoalEndsPairLossesDepth K (c r) a b) (hd : Departure (c r) (c (r + 1))) :
    ∃ v a' b' K', r + 1 ≤ v ∧ (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧ (∀ k, r + 1 ≤ k → k < v → ∀ x y, ¬ Pair (-1) (c k) x y) ∧ 0 ≤ K' ∧ SixGoalEndsPairLossesDepth K' (c v) a' b' ∧
      (6 * K' ≤ 11 * (c v b' 0 - c v a' 0) ∨ (2 * (c r b 0 - c r a 0) ≤ c v b' 0 - c v a' 0 ∧ K' = 7 / 6 * (c r b 0 - c r a 0) + K)) ∧
      ((∀ j ∈ fiveQuietInner a' b', ¬ SixGoalEndsPairReturnsHeir m (c v) a' b' j) ∨ v = r + 1 ∧ SixGoalEndsPairLossesBothIn (c r) (c (r + 1))) := by
  have H := D.pair
  have hab := fiveQuiet_lt H
  have fall := D.fallAll hχ hr (sixGoalEndsNever_card H.ne.symm).le K0
  have hb := run_broad hχ hr (fiveInside_broad H) (r + 1) (Nat.le_succ r)
  have K1 : 0 ≤ 7 / 6 * (c r b 0 - c r a 0) + K := by linarith
  -- one end goes in
  have one : ∀ {o : ℝ} {e f : Fin 6}, Pair o (c r) e f → c r f 1 = c r a 1 → o * c r e 0 - o * c r f 0 = c r b 0 - c r a 0 → o * c (r + 1) e 0 < o * c r e 0 → o * c (r + 1) f 0 ≤ o * c r f 0 →
      ∃ v a' b' K', r + 1 ≤ v ∧ (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧ (∀ k, r + 1 ≤ k → k < v → ∀ x y, ¬ Pair (-1) (c k) x y) ∧ 0 ≤ K' ∧ SixGoalEndsPairLossesDepth K' (c v) a' b' ∧
        (6 * K' ≤ 11 * (c v b' 0 - c v a' 0) ∨ (2 * (c r b 0 - c r a 0) ≤ c v b' 0 - c v a' 0 ∧ K' = 7 / 6 * (c r b 0 - c r a 0) + K)) ∧
        ((∀ j ∈ fiveQuietInner a' b', ¬ SixGoalEndsPairReturnsHeir m (c v) a' b' j) ∨ v = r + 1 ∧ SixGoalEndsPairLossesBothIn (c r) (c (r + 1))) := fun {o e f} P l1 wid h1 h2 => by
    obtain ⟨u, w, U, h3, Pw, nd, low, le⟩ := sixGoalEndsPairLosses_oneIn hχ hr P h1 h2
    have half : (o * c r e 0 + o * c r f 0) / 2 < o * c r u 0 ∧ o * c r u 0 ≤ o * c (r + 1) u 0 := by
      obtain ⟨s, hs, es⟩ := hr.step r
      rw [es] at h1 ⊢
      have := (fiveAfterBoth_outer (m := m) (col := col) hχ (hr.inj r) P hs h1 U).1
      exact ⟨this.2.2.2.2, this.2.1⟩
    obtain ⟨v, a', b', g1, g2, P', none, four, d, nh⟩ := sixGoalEndsPairLossesCases_climbed hχ hr (sixGoalEndsPairLosses_colours hr P h1) P.ho hb low K1 (fun j => by rw [le, l1]; exact fall j) h3 Pw nd
    have := fiveQuiet_lt P'
    exact ⟨v, a', b', _, g1, fun k k1 k2 => nd k k1 (by omega), none, K1, ⟨P', fun j hj => by linarith [d j hj], fun k hk _ _ _ _ _ _ _ => d k hk⟩, Or.inr ⟨by linarith, rfl⟩, Or.inl nh⟩
  rcases fiveDepartures_round hχ hr H hd with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · exact one H H.lev (by ring) h1 h2
  · exact one (Pair.swap H) rfl (by ring) (by linarith) (by linarith)
  -- both ends go in
  have m2 := sixGoalEndsPairLosses_colours hr H h1
  obtain ⟨u, u', U, U', -, O, O'⟩ := fiveAfterBoth_who hχ hr H h1 h2
  obtain ⟨s, es, T⟩ := fiveAfterBoth_run hχ hr H h1 h2 U U'
  obtain ⟨pos, drop⟩ := sixGoalEndsPairLossesCases_drop m2 T
  rw [← es] at pos drop
  rcases sixGoalEndsPairLosses_bothIn hχ hr H h1 h2 with ⟨g, h, P⟩ | ⟨o', g, h, w, ho, h3, P, nd, low, le⟩
  · have eg := (O g).1 P.he
    have eh := (O' h).1 P.hf
    rw [eg, eh] at P
    have d := drop u (Or.inl rfl)
    exact ⟨r + 1, u, u', 11 / 6 * (c (r + 1) u' 0 - c (r + 1) u 0), le_rfl, fun k k1 k2 => by omega, fun k k1 k2 => by omega, by linarith, ⟨P, fun j _ => by linarith [d j], fun k _ _ _ _ _ _ _ _ => by linarith [d k]⟩, Or.inl (by linarith),
      Or.inr ⟨rfl, -1, a, b, H, h1, h2⟩⟩
  · -- the end `h` is alone on top, `g` climbs
    have outg : Outer o' (c (r + 1)) g ∧ Outer (-o') (c (r + 1)) h := by
      have ho'' := fiveInside_neg ho
      have back : ∀ y o₁, (o₁ = 1 ∨ o₁ = -1) → Outer o₁ (c w) y → Outer o₁ (c (r + 1)) y := fun y o₁ h' hg => by
        obtain ⟨x, hx⟩ := exists_outer (hr.inj (r + 1)) y h'
        have := fiveDepartureCount_outer (T := w) hχ hr hb h' hx (fun i i1 i2 => nd i i1 i2) w h3 le_rfl
        rwa [outer_unique hg this]
      exact ⟨back g o' ho P.he, back h (-o') ho'' P.hf⟩
    have who : (h = u ∨ h = u') ∧ o' * c (r + 1) g 0 - o' * c (r + 1) h 0 = c (r + 1) u' 0 - c (r + 1) u 0 := by
      rcases ho with rfl | rfl
      · have e1 := (O h).1 outg.2
        have e2 := (O' g).1 (by rw [neg_neg]; exact outg.1)
        rw [e1, e2]; exact ⟨Or.inl rfl, by ring⟩
      · have e1 := (O g).1 outg.1
        have e2 := (O' h).1 outg.2
        rw [e1, e2]; exact ⟨Or.inr rfl, by ring⟩
    obtain ⟨v, a', b', g1, g2, P', none, four, d, nh⟩ := sixGoalEndsPairLossesCases_climbed hχ hr m2 ho hb low (K := 5 / 2 * (c (r + 1) u' 0 - c (r + 1) u 0)) (by linarith) (drop h who.1) h3 P nd
    rw [who.2] at four
    have := fiveQuiet_lt P'
    exact ⟨v, a', b', _, g1, fun k k1 k2 => nd k k1 (by omega), none, by linarith, ⟨P', fun j hj => by linarith [d j hj], fun k hk _ _ _ _ _ _ _ => d k hk⟩, Or.inl (by linarith), Or.inl nh⟩

/-! ## The bound that does not grow -/

/-- **The tame state**, a condition on ONE configuration: a `Pair` whose depths are bounded by `SixGoalEndsPairLossesDepth K` with a constant `K` of at most `11 / 6` of the distance of the ends.  So nobody is deeper than three times this distance. -/
def SixGoalEndsPairLossesCasesTame (p : Config 6) (a b : Fin 6) : Prop := ∃ K, 0 ≤ K ∧ 6 * K ≤ 11 * (p b 0 - p a 0) ∧ SixGoalEndsPairLossesDepth K p a b

/-- In the tame state all robots are at most three times the distance of the ends deep. -/
theorem SixGoalEndsPairLossesCasesTame.deep (h : SixGoalEndsPairLossesCasesTame p a b) (j : Fin 6) : p a 1 - p j 1 ≤ 3 * (p b 0 - p a 0) := by
  obtain ⟨K, K0, K1, D⟩ := h
  have hab := fiveQuiet_lt D.pair
  by_cases ja : j = a
  · rw [ja]; linarith
  by_cases jb : j = b
  · rw [jb, D.pair.lev]; linarith
  linarith [D.all j (fiveQuiet_inner.2 ⟨ja, jb⟩)]

/-- It lasts as long as no end goes in. -/
theorem SixGoalEndsPairLossesCasesTame.run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : SixGoalEndsPairLossesCasesTame (c v) a b) (vt : v ≤ t) (nd : ∀ k, v ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) : SixGoalEndsPairLossesCasesTame (c t) a b := by
  obtain ⟨K, K0, K1, D⟩ := h
  obtain ⟨D', W⟩ := D.run hχ hr (sixGoalEndsNever_card D.pair.ne.symm).le K0 nd t vt le_rfl
  exact ⟨K, K0, by linarith, D'⟩

/-- **After a way in of one end or of both the next `Pair` is tame again**, and it is the first `Pair` after this round. -/
theorem SixGoalEndsPairLossesCasesTame.next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : SixGoalEndsPairLossesCasesTame (c r) a b) (hd : Departure (c r) (c (r + 1))) :
    ∃ v a' b', r + 1 ≤ v ∧ (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧ (∀ k, r + 1 ≤ k → k < v → ∀ x y, ¬ Pair (-1) (c k) x y) ∧ SixGoalEndsPairLossesCasesTame (c v) a' b' ∧
      ((∀ j ∈ fiveQuietInner a' b', ¬ SixGoalEndsPairReturnsHeir m (c v) a' b' j) ∨ v = r + 1 ∧ SixGoalEndsPairLossesBothIn (c r) (c (r + 1))) := by
  obtain ⟨K, K0, K1, D⟩ := h
  have hab := fiveQuiet_lt D.pair
  obtain ⟨v, a', b', K', h1, h2, h3, h4, D', h5, h6⟩ := sixGoalEndsPairLossesCases_next hχ hr K0 D hd
  refine ⟨v, a', b', h1, h2, h3, ⟨K', h4, ?_, D'⟩, h6⟩
  rcases h5 with h | ⟨h, e⟩
  · exact h
  · rw [e]; linarith

/-- **From a tame `Pair` on every later `Pair` is tame**, over any number of ways in. -/
theorem sixGoalEndsPairLossesCases_steady (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : SixGoalEndsPairLossesCasesTame (c r) a b) (rt : r ≤ t) (P : Pair (-1) (c t) a' b') : SixGoalEndsPairLossesCasesTame (c t) a' b' := by
  -- the last tame `Pair` that began up to round `t`, or the next one, with no `Pair` before it
  have key : ∀ t, r ≤ t → ∃ v x y, SixGoalEndsPairLossesCasesTame (c v) x y ∧ (∀ k, v ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) ∧ ∀ k, t ≤ k → k < v → ∀ x y, ¬ Pair (-1) (c k) x y := fun t h' => by
    induction t, h' using Nat.le_induction with
    | base => exact ⟨r, a, b, h, fun k k1 k2 => by omega, fun k k1 k2 => by omega⟩
    | succ t h' ih =>
      obtain ⟨v, x, y, S, nd, np⟩ := ih
      by_cases vt : v ≤ t
      swap
      · exact ⟨v, x, y, S, fun k k1 k2 => by omega, fun k k1 k2 => np k (by omega) k2⟩
      by_cases hd : Departure (c t) (c (t + 1))
      · obtain ⟨v', x', y', h1, h2, h3, h4, -⟩ := (S.run hχ hr vt nd).next hχ hr hd
        exact ⟨v', x', y', h4, fun k k1 k2 => by omega, h3⟩
      · refine ⟨v, x, y, S, fun k k1 k2 => ?_, fun k k1 k2 => by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 k2 with h | rfl
        · exact nd k k1 h
        · exact hd
  obtain ⟨v, x, y, S, nd, np⟩ := key t rt
  have vt : v ≤ t := by
    by_contra h
    exact np t le_rfl (by omega) a' b' P
  have S' := S.run hχ hr vt nd
  obtain ⟨K, -, -, D⟩ := id S'
  rw [outer_unique P.he D.pair.he, outer_unique P.hf D.pair.hf]
  exact S'

/-- **How soon it is reached**: with `6 K ≤ 11 W + 4 N W₀`, where `W₀` is at most the distance `W` of the ends, a `Pair` is tame at the latest after `N` ways in, if ends go in again and again. -/
theorem sixGoalEndsPairLossesCases_reaches (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (I : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) {W₀ : ℝ} (N : ℕ) : ∀ {v : ℕ} {K : ℝ} {a b : Fin 6}, 0 ≤ K → SixGoalEndsPairLossesDepth K (c v) a b →
    W₀ ≤ c v b 0 - c v a 0 → 6 * K ≤ 11 * (c v b 0 - c v a 0) + 4 * N * W₀ → ∃ v' a' b', v ≤ v' ∧ SixGoalEndsPairLossesCasesTame (c v') a' b' := by
  induction N with
  | zero => exact fun {v K a b} K0 D _ h => ⟨v, a, b, le_rfl, K, K0, by simpa using h, D⟩
  | succ N ih =>
    intro v K a b K0 D W0 h
    obtain ⟨t, t1, ht, nt⟩ := sixGoalEndsPairReturns_first (x := v) I
    obtain ⟨Dt, W1⟩ := D.run hχ hr (sixGoalEndsNever_card D.pair.ne.symm).le K0 nt t t1 le_rfl
    obtain ⟨v', a', b', K', h1, -, -, h4, D', h5, -⟩ := sixGoalEndsPairLossesCases_next hχ hr K0 Dt ht
    rcases h5 with h5 | ⟨h5, e⟩
    · exact ⟨v', a', b', by omega, K', h4, h5, D'⟩
    · have hab := fiveQuiet_lt Dt.pair
      push_cast at h
      obtain ⟨v'', a'', b'', g1, g2⟩ := ih h4 D' (by linarith) (by rw [e]; linarith)
      exact ⟨v'', a'', b'', by omega, g2⟩

/-- **If ends go in again and again, from some round on every `Pair` is tame**, from every start. -/
theorem sixGoalEndsPairLossesCases_settles (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (I : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) (S : ℕ) : ∃ V, S ≤ V ∧ ∀ r, V ≤ r → ∀ a b, Pair (-1) (c r) a b → SixGoalEndsPairLossesCasesTame (c r) a b := by
  obtain ⟨V, hV⟩ := exists_epochsBetween hr.ssync.2 109 S
  obtain ⟨x, x1, -, o, e, f, P0⟩ := SixGoalPair.sixGoalPair_all hχ m col σ c hr S V trivial hV
  obtain ⟨a, b, P⟩ := FiveDepartureCount.fiveDepartureCount_left P0
  obtain ⟨K, K0, D⟩ := sixGoalEndsPairLosses_some P
  have hab := sub_pos.2 (fiveQuiet_lt P)
  obtain ⟨N, hN⟩ := exists_nat_ge (6 * K / (4 * (c x b 0 - c x a 0)))
  rw [div_le_iff₀ (by linarith)] at hN
  obtain ⟨v, a', b', h1, h2⟩ := sixGoalEndsPairLossesCases_reaches hχ hr I N K0 D le_rfl (by linarith)
  exact ⟨v, x1.trans h1, fun r hr' a b P => sixGoalEndsPairLossesCases_steady hχ hr h2 hr' P⟩

/-! ## What comes before a loss of a tame `Pair` -/

/-- **A way out from a tame `Pair` takes nobody to a heir place.** -/
theorem sixGoalEndsPairLossesCases_wayOut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (m2 : 2 ≤ m) (h : SixGoalEndsPairLossesCasesTame (c r) a b) (nd : ¬ Departure (c r) (c (r + 1))) (M : SixGoalEndsMoveRound (c r) (c (r + 1))) :
    ∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c (r + 1)) a b j := fun j hj g => by
  obtain ⟨K, K0, K1, D⟩ := h
  obtain ⟨-, -, d⟩ := sixGoalEndsPairLosses_out hχ hr m2 D.pair nd M hj g
  linarith [D.fall hχ hr (sixGoalEndsNever_card D.pair.ne.symm).le K0 hj]

/-- **From a tame `Pair` with nobody on a heir place a loss needs ends of two colours and `SixGoalEndsPairLossesLong`**: the ways out of both ends, case (3) of `SixGoalEndsPairLossesLoss`, take nobody to a heir place. -/
theorem sixGoalEndsPairLossesCases_before (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : SixGoalEndsPairLossesCasesTame (c v) a b) (hv : ∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j) (vt : v ≤ t)
    (nd : ∀ k, v ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) (hd : Departure (c t) (c (t + 1))) (nC : ∀ k, v ≤ k → k < t → ¬ Circle (c k)) :
    ∃ s, v ≤ s ∧ s < t ∧ c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesLong m col (c s) a b := by
  have St : ∀ k, v ≤ k → k ≤ t → SixGoalEndsPairLossesCasesTame (c k) a b := fun k k1 k2 => h.run hχ hr k1 fun i i1 i2 => nd i i1 (by omega)
  have P : ∀ k, v ≤ k → k ≤ t → Pair (-1) (c k) a b := fun k k1 k2 => by obtain ⟨K, -, -, D⟩ := St k k1 k2; exact D.pair
  have m2 : 2 ≤ m := by
    have Q := P t vt le_rfl
    rcases fiveDepartures_who Q hd with h | h
    · exact sixGoalEndsPairLosses_colours hr Q h
    · exact sixGoalEndsPairLosses_colours hr (Pair.swap Q) (by linarith)
  have ht := sixGoalEndsPairReturns_taken hr (P t vt le_rfl) hd
  have hex : ∃ k, v ≤ k ∧ ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c k) a b j := ⟨t, vt, ht⟩
  obtain ⟨g1, j, hj, g2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨vt, ht⟩
  have hmin : ∀ k, v ≤ k → k < Nat.find hex → ¬ ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c k) a b j := fun k a b h => Nat.find_min hex b ⟨a, h⟩
  generalize Nat.find hex = x at g1 g2 hle hmin
  have vx : v < x := lt_of_le_of_ne g1 fun h => by
    subst h
    exact hv j hj g2
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  have Ps := P s (by omega) (by omega)
  refine ⟨s, by omega, by omega, ?_⟩
  by_cases M : SixGoalEndsMoveRound (c s) (c (s + 1))
  · exact absurd g2 (sixGoalEndsPairLossesCases_wayOut hχ hr m2 (St s (by omega) (by omega)) (nd s (by omega) (by omega)) M j hj)
  rw [sixGoalEndsMove_who Ps] at M
  push Not at M
  exact ⟨M.1, M.2, sixGoalEndsPairLosses_comes hχ hr Ps (nC s (by omega) (by omega)) M.1 M.2 hj g2 fun h => hmin s (by omega) (by omega) ⟨j, hj, h⟩⟩

/-- **The state before both ends go in, before the full semicircle**, a condition on ONE configuration: both heir places are taken, and a robot `z` off the circle is hidden from `a` by a robot of the circle and from `b` by a robot of the circle. -/
def SixGoalEndsPairLossesCasesShut (m : ℕ) (p : Config 6) (a b : Fin 6) : Prop := Pair (-1) p a b ∧ ∃ h h' w w' z, h ≠ h' ∧ FivePairRoundsHeir m (-1) p a b h ∧ FivePairRoundsHeir m 1 p b a h' ∧ FiveDepartureCountHides (-1) p a b w z ∧ FiveDepartureCountHides 1 p b a w' z

theorem sixGoalEndsPairLossesCases_shut (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (nC : ¬ Circle (c r)) (h : SixGoalEndsPairLossesBothIn (c r) (c (r + 1))) : ∃ a b, SixGoalEndsPairLossesCasesShut m (c r) a b := by
  have key : ∀ a b, Pair (-1) (c r) a b → -1 * c (r + 1) a 0 < -1 * c r a 0 → -1 * c r b 0 < -1 * c (r + 1) b 0 → SixGoalEndsPairLossesCasesShut m (c r) a b := fun a b H h1 h2 => by
    obtain ⟨u, u', U, U', -⟩ := fiveAfterBoth_who hχ hr H h1 h2
    obtain ⟨s, es, T⟩ := fiveAfterBoth_run hχ hr H h1 h2 U U'
    obtain ⟨h, h', -, -, -, -, hn, hh, hh'⟩ := sixGoalEndsPairLossesCases_heirs T
    obtain ⟨w, z, Z⟩ := fiveDepartureCount_hidden hχ (hr.inj r) H T.sign T.goE nC
    obtain ⟨g, w', wb, wa, hw, R⟩ := (fiveAfterBoth_shield (hr.inj r) (Pair.swap H) (fiveAfterBoth_sight hχ (hr.inj r) (Pair.swap H) T.sign T.goF) Z.zf Z.ze).resolve_left (by rw [fiveAfterBoth_swap H]; exact Z.out.ne)
    rw [neg_neg] at hh' g hw R
    exact ⟨H, h, h', w, w', z, hn, hh, hh', Z, wb, wa, Z.zf, Z.ze, hw, g, R⟩
  obtain ⟨o, e, f, H, h1, h2⟩ := h
  rcases H.ho with rfl | rfl
  · exact ⟨f, e, key f e (Pair.swap H) (by linarith) (by linarith)⟩
  · exact ⟨e, f, key e f H h1 h2⟩

end Next

/-! ## Six robots: losses again and again -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {S T : ℕ}

/-- **Two losses, one after the other, from round `S` on, with only two cases left between them.**  An end goes in in round `u` and the next time in round `t`; from round `v` in between `a`, `b` are a `Pair`, and it is tame.  And (1) both ends went in in round `u`, from a state in `SixGoalEndsPairLossesCasesShut`,
the two new ends are level at once, `v = u + 1`, and a robot is on a heir place in this round; or (2) in a round `s` from `v` to before `t` the ends rest and the configuration is in `SixGoalEndsPairLossesLong`. -/
def SixGoalEndsPairLossesCasesLoss (m : ℕ) (col : Fin 6 → Fin m) (c : ℕ → Config 6) (S : ℕ) : Prop := ∃ u v t a b, S ≤ u ∧ u < v ∧ v ≤ t ∧ Departure (c u) (c (u + 1)) ∧ (∀ k, u + 1 ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) ∧
  (∀ k, v ≤ k → k ≤ t → SixGoalEndsPairLossesCasesTame (c k) a b) ∧ Departure (c t) (c (t + 1)) ∧
  ((v = u + 1 ∧ SixGoalEndsPairLossesBothIn (c u) (c (u + 1)) ∧ (∃ x y, SixGoalEndsPairLossesCasesShut m (c u) x y) ∧ ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c v) a b j) ∨
    ∃ s, v ≤ s ∧ s < t ∧ c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesLong m col (c s) a b)

/-- **The new residual is in the old one**, `SixGoalEndsPairLossesLoss`. -/
theorem sixGoalEndsPairLossesCases_smaller (h : SixGoalEndsPairLossesCasesLoss m col c S) : SixGoalEndsPairLossesLoss m col c S := by
  obtain ⟨u, v, t, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨u, v, t, a, b, h1, h2, h3, h4, h5, fun k k1 k2 => by obtain ⟨K, -, -, D⟩ := h6 k k1 k2; exact D.pair, h7, ?_⟩
  rcases h8 with ⟨g1, g2, -, g3⟩ | ⟨s, s1, s2, ea, eb, L⟩
  · exact Or.inl ⟨g1, g2, g3⟩
  · exact Or.inr ⟨s, s1, s2, Or.inl ⟨ea, eb, L⟩⟩

/-- **Ends that go in again and again, without the full semicircle: from some round on every loss is of case (1) or (2)**, and every `Pair` is tame.  Case (3) is not needed any more. -/
theorem sixGoalEndsPairLossesCases_often (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (nC : ∀ r, T ≤ r → ¬ Circle (c r)) (I : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) :
    ∃ V, T ≤ V ∧ (∀ r, V ≤ r → ∀ a b, Pair (-1) (c r) a b → SixGoalEndsPairLossesCasesTame (c r) a b) ∧ ∀ S, V ≤ S → SixGoalEndsPairLossesCasesLoss m col c S := by
  obtain ⟨V, TV, tame⟩ := sixGoalEndsPairLossesCases_settles hχ hr I T
  refine ⟨V, TV, tame, fun S VS => ?_⟩
  obtain ⟨E, hE⟩ := exists_epochsBetween hr.ssync.2 109 S
  obtain ⟨x, x1, -, o, e, f, P0⟩ := SixGoalPair.sixGoalPair_all hχ m col σ c hr S E trivial hE
  obtain ⟨u, u1, hu, nu⟩ := sixGoalEndsPairReturns_first (x := x) I
  obtain ⟨a', b', P1⟩ := FiveDepartureCount.fiveDepartureCount_left P0
  obtain ⟨v, a, b, v1, nv, -, Sv, hh⟩ := ((tame x (by omega) a' b' P1).run hχ hr u1 nu).next hχ hr hu
  obtain ⟨t, t1, ht, nt⟩ := sixGoalEndsPairReturns_first (x := v) I
  refine ⟨u, v, t, a, b, by omega, by omega, t1, hu, fun k k1 k2 => ?_, fun k k1 k2 => Sv.run hχ hr k1 fun i i1 i2 => nt i i1 (by omega), ht, ?_⟩
  · by_cases h : k < v
    · exact nv k k1 h
    · exact nt k (not_lt.1 h) k2
  by_cases taken : ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c v) a b j
  · obtain ⟨j, hj, h⟩ := taken
    obtain ⟨h1, h2⟩ := hh.resolve_left fun h' => h' j hj h
    exact Or.inl ⟨h1, h2, sixGoalEndsPairLossesCases_shut hχ hr (nC u (by omega)) h2, j, hj, h⟩
  push Not at taken
  exact Or.inr (sixGoalEndsPairLossesCases_before hχ hr Sv taken t1 nt ht fun k k1 _ => nC k (by omega))

/-- **What a fair run of six robots does that never reaches `Goal3`**, from every start: from some round on losses as in `SixGoalEndsPairLossesCasesLoss` again and again, with every `Pair` tame; or one `Pair` stays for ever, with the alternatives of `sixGoalEndsPairReturns_run`. -/
theorem sixGoalEndsPairLossesCases_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∃ V, T ≤ V ∧ (∀ r, V ≤ r → ∀ a b, Pair (-1) (c r) a b → SixGoalEndsPairLossesCasesTame (c r) a b) ∧ ∀ S, V ≤ S → SixGoalEndsPairLossesCasesLoss m col c S) ∨ ∃ a b S, T ≤ S ∧ (∀ r, S ≤ r → Pair (-1) (c r) a b) ∧
      ((∀ U, ∃ r, U ≤ r ∧ SixGoalEndsPairReturnsLow (c r) (c (r + 1)) a b) ∨ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) →
        (∀ z ∈ fiveQuietInner a b, InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∨ SixGoalEndsPairReturnsUnder (c r) (c (r + 1)) a b z) ∧
        ((∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b → SixGoalEndsMovingFewLeft (c r) (c (r + 1)) a b)) := by
  refine (sixGoalEndsPairLosses_run hχ hr never).imp_left fun h => ?_
  refine sixGoalEndsPairLossesCases_often hχ hr (fun r h C => never r h (Or.inl C)) fun U => ?_
  obtain ⟨u, -, -, -, -, h1, -, -, h4, -⟩ := h (max U T) (le_max_right _ _)
  exact ⟨u, (le_max_left _ _).trans h1, h4⟩

end Six
end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCases
