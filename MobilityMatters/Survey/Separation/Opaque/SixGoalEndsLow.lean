module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsReturn
public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree

/-!
# Six robots with the same two ends: how a robot leaves the disc after a way out

Hub task #7898 (continues #7884, `Opaque/SixGoalEndsReturn.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.**  Item (1) asks: can a robot leave the disc after a way out of ONE end that left all four robots in the disc?  **YES, for every choice** (`_leaves`): a run of six robots of one colour in which this happens in the next round.
So the step by which `sixGoalEndsReturn_three` was to give `Goal3` fails as it was asked.  The start of this run is not near, and all four are outside the disc before the way out.
**It stays OPEN whether a robot can leave the disc LATE, after a way out before which all were near**, which is what `_three` needs.  For that case it is proved what must come first (`_rest`, `_after`, `_rightOnly`, `_leftOnly`, `_late`).  **Items (2) and (3) of the task are OPEN.**

"The disc" is the closed disc over the ends.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.
"Near" (`SixGoalEndsEpochsNear`): the square of the depth is at most `3 W` times the distance to the column of each end, `W` the distance of the ends.

## Status

All names start with `sixGoalEndsLow` or `SixGoalEndsLow`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.  "One round" stands for: `Chooser χ`, `Run`, at most four robots between the ends, a `Pair` of `a`, `b` before the round.
"Way out in `s`" stands for: `Chooser χ`, `Run`, a `Pair` of `a`, `b` in every round from `T` on (HYPOTHESIS ON THE RUN), `T ≤ s < r`, all between the ends near in round `s`, an end moves in round `s`.

| Statement | Name | Status, hypotheses |
|---|---|---|
| **after a way out of one end that left all four in the disc, a robot leaves it in the next round** | `sixGoalEndsLow_leaves` | PROVED, for every `χ` with `Chooser χ`; six robots of ONE colour, one start, one schedule |
| **who leaves the disc when all are in it: one of three shapes** | `sixGoalEndsLow_shape` | PROVED, one round; all between the ends in the disc, `z` moves and lands outside |
| first shape: `z` lands over two level robots `k`, `l`; exactly one of them hides its end from `z`, a fourth robot hides the other end | `SixGoalEndsLowOne` | DEFINED |
| second shape: `k`, `l` hide both ends, a lower robot is in the column of `z`, and `z` sinks across the middle column | `SixGoalEndsLowMid` | DEFINED |
| third shape: `z` sees both ends and sinks, above a robot in its column or between two robots of its level | `SixGoalEndsLowSeen` | DEFINED |
| **after a way out nobody leaves the disc before some robot between the ends has got another place** | `sixGoalEndsLow_rest` | PROVED, way out in `s`; at most four between the ends, in round `r` they have the places of round `s`, `z` moves |
| which of `k`, `l` has got another place, for a landing over them outside the disc | `sixGoalEndsLow_after` | PROVED, way out in `s`; `k`, `l` between the ends and level, `k` left of `l`, the place in the disc over them and outside the disc over the ends |
| **only the right end went out: `k` has got another place, or `l` is beyond the old place of the right end; in the other two shapes `z` is beyond it** | `sixGoalEndsLow_rightOnly` | PROVED, way out in `s`; at most four between the ends, `a` has the same place in `r` as in `s`, all in the disc in `r`, `z` moves and lands outside |
| the mirror image | `sixGoalEndsLow_leftOnly` | PROVED, the same with `b` in place of `a` |
| **the rounds from four in the disc to three, late in a run** | `sixGoalEndsLow_late` | PROVED, six robots; `Chooser χ`, `Run`, the same `Pair`, at least three in the disc and no `Goal3` in every round from `T` on (three HYPOTHESES ON THE RUN; whether a run has all of them is OPEN) |
| if `k` and `l` hide both ends, the disc over them is in the disc over the ends | `sixGoalEndsLow_scale` | PROVED, for places; `Z` in the disc and lower than the ends, `K`, `L` level on the two lines, `K` left of `L` |
| a place above one of the disc, towards the middle column | `sixGoalEndsLow_toMiddle` | PROVED, for places; the inequalities in the statement |
| a landing over `K`, `L` with `K` (or `L`) near for the old ends | `sixGoalEndsLow_keepLeft`, `_keepRight` | PROVED, for places; `K` left of `L` (level for `_keepRight`), the end on the side of the near one not further in, the other one at least three old distances from the end on its side |
| real numbers | `sixGoalEndsLow_scaleReal`, `_keepReal`, `_tieReal`, `_flankReal`, `_quarterReal` | PROVED, hypotheses: the inequalities in the statements |
| the six places of the run, its schedule, its two rounds | `sixGoalEndsLowCfg`, `sixGoalEndsLowZ`, `sixGoalEndsLowSched`, `_cfg`, `_z`, `_pair`, `_inj`, `_ssync`, `_goOne`, `_goFour`, `_deep` | DEFINED, PROVED; `_goOne` every `χ` and colouring, `_goFour` `Chooser χ` and one colour, each for an active robot; `_pair`, `_inj` for a right end at column `5800` or more |
| a robot leaves the disc late, after a way out before which all were near | no name | OPEN |

## The argument

*The run.*  The ends are `0` at `(0, 0)` and `1` at `(5800, 0)`.  Between them are `2` at `(902, -9450)`, `3` at `(990, -9801)`, `4` at `(1000, -9900)` and `5` at `(5500, -9450)`.  Robot `1` alone is active, sees all and goes to column `5800 + 6 (5800 + 9900) = 100000`; now all four are in the disc.
Then `4` alone is active.  `3` is on the line from `4` to `0`, and `5` on the line from `4` to the NEW place of `1`, so `4` sees neither end.  It takes `2` and `5` for the ends and goes down onto the circle over them, by at most `10 / 3` to the right, to a depth of more than `10100`; the disc has depth less than `9970` there.

*The shapes.*  Let `z` leave the disc while all four are in it.  If it sees no end, it is below two level robots `k`, `l`.  If both hide an end, they are the images of the ends under a scaling with centre `z`, so the disc over them is in the disc over the ends; only a sink can leave then, and only across the middle column.
Four robots leave room for one more hider, so otherwise exactly one of `k`, `l` hides its end.  If `z` sees an end, it sees both, and it goes onto the circle or sinks.

*After a late way out.*  The new distance of the ends is at least `4 W`.  If `k` still has its place, near for the old ends, and `l` is `3 W` or more from the right end, then `(d + s)² ≤ (A + u) (3 W + v)` keeps the landing in the disc: `d` is the depth of `k`, `A` its distance to the left end, `u`, `v` are the distances of the landing to the columns of `k`, `l`, and `s² ≤ u v`.
So if only the right end went out, `k` must have moved before, or a robot has gone beyond the old place of the right end.

No search was made for this task.  The numbers of the run were found by hand and checked with a few lines of arithmetic; the proofs do not use that.

## What is not covered

* (1) for late ways out: whether a robot can leave the disc after a way out before which all were near, also if only one end ever moves; so it is not proved that `sixGoalEndsReturn_three` gives `Goal3` when only one end moves from some round on.  `_leaves` is no counterexample to that: its start is not near and has no robot between the ends in the disc.
* (2): whether over fixed ends the change between four and three in the disc can go on for ever; neither excluded nor shown by a run.  `_late` only says what each such change looks like.
* (3): whether low landings can come for ever; no theorem here is about them, and no such run is given.
* What happens in the run of `_leaves` after round `2`; whether it reaches `Goal3`.
* `_leaves` for teams with more than one colour.
* Whether the second and the third shape occur in a run; whether the first one occurs with `k` hiding the left end (in `_leaves` it is `l` that hides its end).
* Ways in, changing ends, teams of more than six robots in `_late` and `_leaves`; a bound in rounds or epochs.
* `RevisedFive.Lifts5`, `FromLifts5`, `FromWidenings5`; Theorem 1 of the paper itself, the algorithm as printed, and its number of epochs or colours.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23), the stages of its proof (pp. 17-23) and Lemma 3 (pp. 18-19); arXiv 2510.22434.  The program, the run and the proofs here are ours.
Library: `SixGoalEndsReturn` (`_settle`, `_busy`, `_noLow`, `_one`, `_wide`), `SixGoalEndsNever` (`_blind`, `_inside`, `_mean`), `SixGoalEndsEpochs` (`_ends`, `_inside`), `SixGoalUnseen` (`_kind`), `FiveSettledRun` (`_drop`, `_inward`), `SixGoalEndsThree` (`_view`, `_sees`, `_twice`).
The proof of `_goOne` follows that of `SixGoalEndsThree.sixGoalEndsThree_goOne`, and that of `_goFour` follows `_goFour` there, which are for other places.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLow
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
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveFlagFive (fiveFlagFive_step)
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsReturn

noncomputable section

open Classical

/-! ## Places -/

section Places

variable {A B K L Z x : P}

/-- `z` is the origin, the ends are at `(-p, h)` and `(q, h)`, the level robots at `t` times these places. -/
theorem sixGoalEndsLow_scaleReal {p q h t ξ η : ℝ} (t0 : 0 < t) (t1 : t < 1) (e : h ^ 2 ≤ p * q) (H : (η - t * h) ^ 2 ≤ (ξ + t * p) * (t * q - ξ)) : (η - h) ^ 2 ≤ (ξ + p) * (q - ξ) := by
  have key : 0 ≤ t * ((ξ + p) * (q - ξ) - (η - h) ^ 2) := by
    have h1 : 0 ≤ (1 - t) * (ξ ^ 2 + η ^ 2 + t * (p * q - h ^ 2)) := mul_nonneg (by linarith) (add_nonneg (by positivity) (mul_nonneg t0.le (by linarith)))
    nlinarith
  linarith [nonneg_of_mul_nonneg_right key t0]

/-- **If both level robots `K`, `L` hide the ends `A`, `B` from `Z`, the disc over `K`, `L` is in the disc over the ends**, for `Z` in that disc. -/
theorem sixGoalEndsLow_scale (hab : A 0 < B 0) (lev : B 1 = A 1) (low : Z 1 < A 1) (hZ : InDisc A B Z) (kl : K 0 < L 0) (kz : K 1 = L 1) {t t' : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (k0 : K 0 = Z 0 + t * (A 0 - Z 0)) (k1 : K 1 = Z 1 + t * (A 1 - Z 1)) (l0 : L 0 = Z 0 + t' * (B 0 - Z 0)) (l1 : L 1 = Z 1 + t' * (B 1 - Z 1)) (hx : InDisc K L x) : InDisc A B x := by
  have e : t = t' := by
    have : (t - t') * (A 1 - Z 1) = 0 := by rw [lev] at l1; linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  subst e
  rw [inDisc_iff kl, k0, k1, l0] at hx
  rw [inDisc_iff hab] at hZ ⊢
  have h := sixGoalEndsLow_scaleReal (p := Z 0 - A 0) (q := B 0 - Z 0) (h := A 1 - Z 1) (ξ := x 0 - Z 0) (η := x 1 - Z 1) t0 t1 (by linarith [show (A 1 - Z 1) ^ 2 = (Z 1 - A 1) ^ 2 by ring]) (by
    rw [show x 1 - Z 1 - t * (A 1 - Z 1) = x 1 - (Z 1 + t * (A 1 - Z 1)) by ring, show x 0 - Z 0 + t * (Z 0 - A 0) = x 0 - (Z 0 + t * (A 0 - Z 0)) by ring,
      show t * (B 0 - Z 0) - (x 0 - Z 0) = Z 0 + t * (B 0 - Z 0) - x 0 by ring]
    exact hx)
  rw [show x 1 - Z 1 - (A 1 - Z 1) = x 1 - A 1 by ring, show x 0 - Z 0 + (Z 0 - A 0) = x 0 - A 0 by ring, show B 0 - Z 0 - (x 0 - Z 0) = B 0 - x 0 by ring] at h
  exact h

/-- A place not lower than the place `V` of the disc, in a column between that of `V` and its mirror image, is in the disc. -/
theorem sixGoalEndsLow_toMiddle {V : P} (hab : A 0 < B 0) (hV : InDisc A B V) (up : V 1 ≤ x 1) (low : x 1 ≤ A 1) (h : 0 ≤ (x 0 - V 0) * (A 0 + B 0 - V 0 - x 0)) : InDisc A B x := by
  rw [inDisc_iff hab] at hV ⊢
  nlinarith

/-- One of the two level robots is near for the old ends, the other one has not come too close to the other end: a landing in the disc over them is in the new disc.  `D` is the distance of the old ends. -/
theorem sixGoalEndsLow_keepReal {D A u v d s X Y : ℝ} (D0 : 0 ≤ D) (A0 : 0 ≤ A) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h1 : d ^ 2 ≤ 3 * D * A) (h3 : s ^ 2 ≤ u * v) (hX : A + u ≤ X) (hY : 3 * D + v ≤ Y) : (d + s) ^ 2 ≤ X * Y := by
  have h := sixGoalEndsNever_mean (x := d * s) (g := 3 * D * u) (h := v * A) (by positivity) (by positivity) (by
    calc (d * s) ^ 2 = d ^ 2 * s ^ 2 := by ring
      _ ≤ (3 * D * A) * (u * v) := mul_le_mul h1 h3 (sq_nonneg _) (by positivity)
      _ = _ := by ring)
  have := mul_le_mul hX hY (by positivity) (by linarith)
  nlinarith

/-- `K` near for the old ends `A`, `B`, and `L` at least three old distances away from the new right end `B'`. -/
theorem sixGoalEndsLow_keepLeft {A' B' : P} (hK : SixGoalEndsEpochsNear A B K) (kl : K 0 < L 0) (hx : InDisc K L x) (hab : A 0 < B 0) (ha : A' 0 ≤ A 0) (la : A' 1 = A 1) (hL : 3 * (B 0 - A 0) ≤ B' 0 - L 0) : InDisc A' B' x := by
  obtain ⟨x0, x1⟩ := sixGoalEndsNever_cols kl hx
  rw [inDisc_iff kl] at hx
  have := hK.left
  have h := sixGoalEndsLow_keepReal (D := B 0 - A 0) (A := K 0 - A 0) (u := x 0 - K 0) (v := L 0 - x 0) (d := K 1 - A 1) (s := x 1 - K 1) (X := x 0 - A' 0) (Y := B' 0 - x 0) (by linarith) (by linarith) (by linarith) (by linarith) hK.toA hx
    (by linarith) (by linarith)
  rw [inDisc_iff (by linarith), la]
  rwa [show K 1 - A 1 + (x 1 - K 1) = x 1 - A 1 by ring] at h

/-- The mirror image of `sixGoalEndsLow_keepLeft`. -/
theorem sixGoalEndsLow_keepRight {A' B' : P} (hL : SixGoalEndsEpochsNear A B L) (kl : K 0 < L 0) (lev : K 1 = L 1) (hx : InDisc K L x) (hab : A 0 < B 0) (hb : B 0 ≤ B' 0) (la : A' 1 = A 1) (hK : 3 * (B 0 - A 0) ≤ K 0 - A' 0) : InDisc A' B' x := by
  obtain ⟨x0, x1⟩ := sixGoalEndsNever_cols kl hx
  rw [inDisc_iff kl] at hx
  have := hL.right
  have h := sixGoalEndsLow_keepReal (D := B 0 - A 0) (A := B 0 - L 0) (u := L 0 - x 0) (v := x 0 - K 0) (d := L 1 - A 1) (s := x 1 - K 1) (X := B' 0 - x 0) (Y := x 0 - A' 0) (by linarith) (by linarith) (by linarith) (by linarith) hL.toB (by linarith)
    (by linarith) (by linarith)
  rw [inDisc_iff (by linarith), la]
  rwa [show L 1 - A 1 + (x 1 - K 1) = x 1 - A 1 by rw [lev]; ring, mul_comm] at h

/-- A place not lower than an old near place in its column, after a way out: `A`, `B` are the distances to the old ends, `X`, `Y` those to the new ones, `D` is the distance of the old ends. -/
theorem sixGoalEndsLow_tieReal {D A B X Y d : ℝ} (hD : A + B = D) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (h1 : d ^ 2 ≤ 3 * D * A) (h2 : d ^ 2 ≤ 3 * D * B) (hXY : 4 * D ≤ X + Y) (h : (A ≤ X ∧ D ≤ Y) ∨ (D ≤ X ∧ B ≤ Y)) : d ^ 2 ≤ X * Y := by
  have D0 : 0 ≤ D := by linarith
  have key : ∀ {A X Y : ℝ}, 0 ≤ A → A ≤ D → d ^ 2 ≤ 3 * D * A → 4 * D ≤ X + Y → A ≤ X → D ≤ Y → d ^ 2 ≤ X * Y := fun {A X Y} A0 AD h1 hXY hX hY => by
    rcases le_total D X with g | g
    · nlinarith [mul_nonneg (sub_nonneg.2 g) (sub_nonneg.2 hY), mul_le_mul_of_nonneg_left AD D0]
    · nlinarith [mul_le_mul_of_nonneg_left hX D0, mul_nonneg (A0.trans hX) (by linarith : 0 ≤ Y - 3 * D)]
  rcases h with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact key A0 (by linarith) h1 hXY hX hY
  · rw [mul_comm]; exact key B0 (by linarith) h2 (by linarith) hY hX

/-- A sink between two level places near for the old ends, after a way out: `A`, `B` are the distances of the robot to the old ends, `X`, `Y` those of its new place to the new ends, `e` is its new depth. -/
theorem sixGoalEndsLow_flankReal {D A B X Y d e g : ℝ} (hD : A + B = D) (g0 : 0 ≤ g) (gA : g ≤ A) (gB : g ≤ B) (e0 : 0 ≤ e) (h1 : d ^ 2 ≤ 3 * D * (A - g)) (h2 : d ^ 2 ≤ 3 * D * (B - g)) (he : e ≤ d + g / 3)
    (hX : A - g / 3 ≤ X) (hY : B - g / 3 ≤ Y) (hXY : 4 * D ≤ X + Y) : e ^ 2 ≤ X * Y := by
  have D0 : 0 ≤ D := by linarith
  have E : e ^ 2 ≤ (d + g / 3) ^ 2 := pow_le_pow_left₀ e0 he 2
  have key : ∀ {A X Y : ℝ}, g ≤ A → d ^ 2 ≤ 3 * D * (A - g) → A - g / 3 ≤ X → 3 * D + g / 6 ≤ Y → e ^ 2 ≤ X * Y := fun {A X Y} gA h1 hX hY =>
    E.trans (sixGoalEndsLow_keepReal (D := D) (A := A - g) (u := 2 * g / 3) (v := g / 6) D0 (by linarith) (by linarith) (by linarith) h1 (by nlinarith) (by linarith) hY)
  rcases le_total (3 * D + g / 6) Y with y | y
  · exact key gA h1 hX y
  rcases le_total (3 * D + g / 6) X with x | x
  · rw [mul_comm]; exact key gB h2 hY x
  have half : e ^ 2 ≤ (D / 2 - g / 3) * (3 * D + g / 6) := by
    rcases le_total A B with h | h
    · exact (key gA h1 le_rfl le_rfl).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    · exact (key gB h2 le_rfl le_rfl).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.2 x) (sub_nonneg.2 y), mul_nonneg D0 g0, mul_nonneg D0 D0]

/-- A sink between two level places of the disc, in the left quarter: `A`, `B` are the distances to the ends, `g` is at most the distance to the left one of the two places. -/
theorem sixGoalEndsLow_quarterReal {A B d e g t : ℝ} (A0 : 0 ≤ A) (AB : 3 * A ≤ B) (g0 : 0 ≤ g) (e0 : 0 ≤ e) (h : d ^ 2 ≤ (A - g) * (B + g)) (he : e ≤ d + g / 3) (t0 : 0 ≤ t) (tA : t ≤ A) : e ^ 2 ≤ (A + t) * (B - t) := by
  have E : e ^ 2 ≤ (d + g / 3) ^ 2 := pow_le_pow_left₀ e0 he 2
  have dB : 2 * d ≤ 3 * (B - A) := by
    have : d ^ 2 ≤ (3 * (B - A) / 2) ^ 2 := by nlinarith [mul_nonneg A0 g0, mul_nonneg g0 (by linarith : 0 ≤ B - A), mul_nonneg A0 (by linarith : 0 ≤ B - 3 * A), mul_nonneg (by linarith : 0 ≤ B) (by linarith : 0 ≤ B - 3 * A)]
    linarith [abs_le_of_sq_le_sq' this (by linarith)]
  nlinarith [mul_nonneg g0 (sub_nonneg.2 dB), mul_nonneg t0 (by linarith : 0 ≤ B - A - t)]

end Places

/-! ## The shape of a round in which a robot leaves the disc -/

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b z k l : Fin n} {r T : ℕ}

/-- **One hides, one does not.**  `z` is below the level robots `k`, `l` and lands at `x` in the disc over them; one of the two is on the line from `z` to its end, a fourth robot `y` is on the line from `z` to the other end, and the other one of the two is not. -/
def SixGoalEndsLowOne (p : Config n) (a b z k l : Fin n) (x : P) : Prop :=
  p k 0 < p z 0 ∧ p z 0 < p l 0 ∧ p k 1 = p l 1 ∧ p z 1 < p k 1 ∧ InDisc (p k) (p l) x ∧ ∃ y ∈ fiveQuietInner a b, y ≠ z ∧ y ≠ k ∧ y ≠ l ∧
    ((StageInside.Between p z k a ∧ StageInside.Between p z y b ∧ ¬ StageInside.Between p z l b) ∨ (StageInside.Between p z l b ∧ StageInside.Between p z y a ∧ ¬ StageInside.Between p z k a))

/-- **A sink across the middle column.**  Two level robots `k`, `l` hide both ends from `z`, there is a lower robot in the column of `z`, and `z` goes sideways to `x` by more than its distance to the mirror image of its column, but by less than a third of the way to `k` and to `l`. -/
def SixGoalEndsLowMid (p : Config n) (a b z : Fin n) (x : P) : Prop :=
  ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, StageInside.Between p z k a ∧ StageInside.Between p z l b ∧ p k 1 = p l 1 ∧ (∃ v ∈ fiveQuietInner a b, p v 0 = p z 0 ∧ p v 1 < p z 1 ∧ p v 1 < x 1) ∧ x 1 < p a 1 ∧
    |p a 0 + p b 0 - 2 * p z 0| < |x 0 - p z 0| ∧ 3 * |x 0 - p z 0| < p z 0 - p k 0 ∧ 3 * |x 0 - p z 0| < p l 0 - p z 0

/-- **A sink of a robot that sees both ends**: `z` sinks to `x` because there is a lower robot in its column, which stays lower, or because it is between two robots `v`, `w` of its level.  It goes sideways by less than a third of the way to each end, and not away from the middle column, except in the middle third. -/
structure SixGoalEndsLowSeen (p : Config n) (a b z : Fin n) (x : P) : Prop where
  sa : SeesOpaque p z a
  sb : SeesOpaque p z b
  low : x 1 < p a 1
  why : (∃ v ∈ fiveQuietInner a b, p v 0 = p z 0 ∧ p v 1 < p z 1 ∧ p v 1 < x 1) ∨ ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, p v 1 = p z 1 ∧ p w 1 = p z 1 ∧ p v 0 < p z 0 ∧ p z 0 < p w 0 ∧
    3 * (p z 1 - x 1) < p z 0 - p v 0 ∧ 3 * (p z 1 - x 1) < p w 0 - p z 0 ∧ 3 * |x 0 - p z 0| < p z 0 - p v 0 ∧ 3 * |x 0 - p z 0| < p w 0 - p z 0
  wa : 3 * |x 0 - p z 0| < p z 0 - p a 0
  wb : 3 * |x 0 - p z 0| < p b 0 - p z 0
  right : p z 0 ≤ x 0 ∨ (p b 0 - p a 0) / 3 ≤ x 0 - p a 0
  left : x 0 ≤ p z 0 ∨ (p b 0 - p a 0) / 3 ≤ p b 0 - x 0

/-- **How a robot leaves the disc over the ends when all robots between the ends are in it**: only in one of these three shapes. -/
theorem sixGoalEndsLow_shape (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (all : ∀ v ∈ fiveQuietInner a b, InDisc (c r a) (c r b) (c r v)) (hz : z ∈ fiveQuietInner a b)
    (hm : c (r + 1) z ≠ c r z) (out : ¬ InDisc (c r a) (c r b) (c (r + 1) z)) :
    (∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, SixGoalEndsLowOne (c r) a b z k l (c (r + 1) z)) ∨ SixGoalEndsLowMid (c r) a b z (c (r + 1) z) ∨ SixGoalEndsLowSeen (c r) a b z (c (r + 1) z) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hp := hr.inj r
  have hab := fiveQuiet_lt H
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
  have zl := fiveQuiet_low H hz
  rw [es] at hm out ⊢
  by_cases so : SeesOpaque (c r) z a ∨ SeesOpaque (c r) z b
  · refine Or.inr (Or.inr ?_)
    obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
    rcases sixGoalUnseen_kind hχ hp H hs za zb so hm with ⟨sa, sb, M⟩ | ⟨-, -, h, -⟩
    swap
    · exact absurd h out
    rcases M.kind with ⟨hC, dn, q⟩ | ⟨-, h, -⟩
    swap
    · exact absurd h out
    rcases fiveSettledRun_drop hχ hp H hs za zb (Or.inl sa) hC hm with ⟨hO, -⟩ | ⟨-, -, dh⟩
    · exact absurd (le_of_eq hO) out
    obtain ⟨R, q⟩ := q.resolve_left fun h => out (le_of_eq h)
    obtain ⟨c1, c2⟩ := fiveSettledRun_inward hχ hp H hs hz sa hC hm
    have low := M.low
    have sh := M.short
    generalize step5 χ n m col (σ r) s (c r) z = x at *
    have wa := sh a z0.ne
    have wb := sh b z1.ne'
    rw [abs_of_neg (by linarith : c r a 0 - c r z 0 < 0)] at wa
    rw [abs_of_pos (by linarith : 0 < c r b 0 - c r z 0)] at wb
    refine ⟨sa, sb, low, ?_, by linarith, by linarith, c1, c2⟩
    have inn : ∀ {v}, c r v 1 ≤ c r z 1 → v ∈ fiveQuietInner a b := fun {v} h => fiveQuiet_inner.2 ⟨fun e => by rw [e] at h; linarith, fun e => by rw [e, H.lev] at h; linarith⟩
    rcases R with ⟨v, vz, sv, v0, v1⟩ | ⟨v, w, sv, sw, v1, w1, v0, w0⟩
    · exact Or.inl ⟨v, inn v1.le, v0, v1, q v vz sv v0 v1⟩
    · have dv := dh v v0.ne
      have dw := dh w w0.ne'
      have hv := sh v v0.ne
      have hw := sh w w0.ne'
      rw [abs_of_neg (by linarith : c r v 0 - c r z 0 < 0)] at dv hv
      rw [abs_of_pos (by linarith : 0 < c r w 0 - c r z 0)] at dw hw
      exact Or.inr ⟨v, inn v1.le, w, inn w1.le, v1, w1, v0, w0, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨na, nb⟩ := not_or.1 so
  obtain ⟨k, hk, l, hl, kz, zl', lev, low, xl, Q⟩ := sixGoalEndsNever_blind hχ hp hs H four hz na nb hm
  obtain ⟨h, hh, hz1, -, B, -⟩ := fiveQuiet_hider hp H (Or.inl zl) na
  obtain ⟨h', hh', hz2, -, B', -⟩ := fiveQuiet_hider hp H (Or.inl zl) nb
  generalize step5 χ n m col (σ r) s (c r) z = x at *
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have up : c r h 0 < c r z 0 ∧ c r z 1 < c r h 1 := by
    obtain ⟨t, t0, t1, e0, e1⟩ := B
    constructor <;> nlinarith
  have up' : c r z 0 < c r h' 0 ∧ c r z 1 < c r h' 1 := by
    obtain ⟨t, t0, t1, e0, e1⟩ := B'
    rw [H.lev] at e1
    constructor <;> nlinarith
  have ne0 : ∀ {i j : Fin n}, c r i 0 < c r j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have ne1 : ∀ {i j : Fin n}, c r i 1 < c r j 1 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  -- both level robots hide the ends: a landing in the disc over them does not leave
  have both : StageInside.Between (c r) z k a → StageInside.Between (c r) z l b → ¬ InDisc (c r k) (c r l) x := fun ⟨t, t0, t1, e0, e1⟩ ⟨t', _, _, e0', e1'⟩ d =>
    out (sixGoalEndsLow_scale hab H.lev zl (all z hz) (kz.trans zl') lev t0 t1 e0 e1 e0' e1' d)
  have some : h = k ∨ h' = l := by
    by_contra no
    push Not at no
    exact sixGoalCircle_five four hz hk hl hh hh' (ne0 kz).symm (ne0 zl') hz1.symm hz2.symm (ne0 (kz.trans zl')) (Ne.symm no.1) (ne0 (kz.trans up'.1)) (ne0 (up.1.trans zl')).symm (Ne.symm no.2) (ne0 (up.1.trans up'.1))
  rcases Q with d | ⟨⟨v, hv, v0, v1⟩, S⟩
  · left
    refine ⟨k, hk, l, hl, kz, zl', lev, low, d, ?_⟩
    rcases some with rfl | rfl
    · exact ⟨h', hh', hz2, (ne0 (kz.trans up'.1)).symm, fun e => both B (e ▸ B') d, Or.inl ⟨B, B', fun g => both B g d⟩⟩
    · exact ⟨h, hh, hz1, fun e => both (e ▸ B) B' d, ne0 (up.1.trans zl'), Or.inr ⟨B', B, fun g => both g B' d⟩⟩
  · right; left
    have vk : v ≠ k := fun e => by rw [e] at v0; linarith
    have vl : v ≠ l := fun e => by rw [e] at v0; linarith
    have hk' : h = k := by
      by_contra no
      exact sixGoalCircle_five four hz hk hl hh hv (ne0 kz).symm (ne0 zl') hz1.symm (ne1 v1).symm (ne0 (kz.trans zl')) (Ne.symm no) vk.symm (ne0 (up.1.trans zl')).symm vl.symm (fun e => by rw [e] at up; linarith)
    have hl' : h' = l := by
      by_contra no
      exact sixGoalCircle_five four hz hk hl hh' hv (ne0 kz).symm (ne0 zl') hz2.symm (ne1 v1).symm (ne0 (kz.trans zl')) (ne0 (kz.trans up'.1)) vk.symm (Ne.symm no) vl.symm (fun e => by rw [e] at up'; linarith)
    subst hk' hl'
    have sv : SeesOpaque (c r) z v := by
      by_contra nv
      obtain ⟨w, hw, w1, w2, ⟨t, t0, t1, e0, e1⟩, -⟩ := fiveQuiet_hider hp H (Or.inl zl) nv
      rw [v0, sub_self, mul_zero, add_zero] at e0
      exact sixGoalCircle_five four hz hk hl hv hw (ne0 kz).symm (ne0 zl') (ne1 v1).symm w1.symm (ne0 (kz.trans zl')) vk.symm (fun e => by rw [← e] at e0; linarith) vl.symm (fun e => by rw [← e] at e0; linarith) w2.symm
    have dv := S.near v (ne1 v1) sv v0
    rw [abs_of_neg (by linarith : c r v 1 - c r z 1 < 0)] at dv
    have wk := S.wide h kz.ne
    have wl := S.wide h' zl'.ne'
    rw [abs_of_neg (by linarith : c r h 0 - c r z 0 < 0)] at wk
    rw [abs_of_pos (by linarith : 0 < c r h' 0 - c r z 0)] at wl
    refine ⟨h, hk, h', hl, B, B', lev, ⟨v, hv, v0, v1, by linarith⟩, by linarith [fiveQuiet_low H hk], ?_, by linarith, by linarith⟩
    by_contra le
    push Not at le
    refine out (sixGoalEndsLow_toMiddle hab (all v hv) (by linarith) (by linarith [fiveQuiet_low H hk]) ?_)
    rw [v0]
    obtain ⟨t, t0, t1, e0, e1⟩ := B
    obtain ⟨t', t0', t1', e0', e1'⟩ := B'
    have e : t = t' := by
      have : (t - t') * (c r a 1 - c r z 1) = 0 := by rw [H.lev] at e1'; linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    subst e
    rcases lt_trichotomy 0 (c r a 0 + c r b 0 - 2 * c r z 0) with g | g | g
    · have := S.left (by nlinarith)
      rw [abs_of_pos g, abs_of_nonneg (by linarith)] at le
      exact mul_nonneg (by linarith) (by linarith)
    · rw [← g, abs_zero] at le
      rw [abs_eq_zero.1 (le_antisymm le (abs_nonneg _)), zero_mul]
    · have := S.right (by nlinarith)
      rw [abs_of_neg g, abs_of_nonpos (by linarith)] at le
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-! ## Runs in which the same two robots stay the ends -/

/-- **What has to happen between a way out and a later round in which a robot leaves the disc.**  The way out is in round `s`, before it all between the ends were near; `W` is the distance of the ends then.
`k` has another place than in round `s`, or `l` is closer than `3 W` to the right end; `l` has another place, or `k` is closer than `3 W` to the left end; and `k` or `l` has another place. -/
theorem sixGoalEndsLow_after {x : P} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) {s : ℕ} (Ts : T ≤ s) (sr : s < r) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (M : SixGoalEndsMoveRound (c s) (c (s + 1))) (hk : k ∈ fiveQuietInner a b) (hl : l ∈ fiveQuietInner a b) (kl : c r k 0 < c r l 0) (lev : c r k 1 = c r l 1) (hx : InDisc (c r k) (c r l) x) (out : ¬ InDisc (c r a) (c r b) x) :
    (c r k ≠ c s k ∨ c r b 0 - c r l 0 < 3 * (c s b 0 - c s a 0)) ∧ (c r l ≠ c s l ∨ c r k 0 - c r a 0 < 3 * (c s b 0 - c s a 0)) ∧ (c r k ≠ c s k ∨ c r l ≠ c s l) := by
  have hab := fiveQuiet_lt (P s Ts)
  obtain ⟨-, -, -, -, W⟩ := sixGoalEndsEpochs_ends hχ hr (P s Ts) (sixGoalEndsNever_depart hχ hr (P s Ts) (P (s + 1) (by omega)) hk)
  have W := W M
  obtain ⟨g1, g2, g3⟩ := sixGoalEndsReturn_wide hχ hr P hk (u := s + 1) (v := r) (by omega) sr
  obtain ⟨h1, h2, h3⟩ := sixGoalEndsReturn_wide hχ hr P hk (u := s) (v := r) Ts sr.le
  refine ⟨?_, ?_, ?_⟩ <;> by_contra no <;> push Not at no <;> obtain ⟨n1, n2⟩ := no
  · exact out (sixGoalEndsLow_keepLeft (n1 ▸ N k hk) kl hx hab h1 h3 n2)
  · exact out (sixGoalEndsLow_keepRight (n1 ▸ N l hl) kl lev hx hab h2 h3 n2)
  · exact out (sixGoalEndsNever_inside (n1 ▸ N k hk) (n2 ▸ N l hl) kl lev hx hab h1 h2 h3 (by linarith))

/-- **After a way out nobody leaves the disc before some robot between the ends has got another place**: `s` is the round of the way out, all between the ends were near before it, and in round `r` they have the same places. -/
theorem sixGoalEndsLow_rest (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) {s : ℕ} (Ts : T ≤ s) (sr : s < r)
    (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (M : SixGoalEndsMoveRound (c s) (c (s + 1))) (same : ∀ v ∈ fiveQuietInner a b, c r v = c s v) (hz : z ∈ fiveQuietInner a b)
    (hm : c (r + 1) z ≠ c r z) : InDisc (c r a) (c r b) (c (r + 1) z) := by
  by_contra out
  have hab := fiveQuiet_lt (P s Ts)
  have Pr := P r (by omega)
  have hab' := fiveQuiet_lt Pr
  obtain ⟨-, -, -, -, W⟩ := sixGoalEndsEpochs_ends hχ hr (P s Ts) (sixGoalEndsNever_depart hχ hr (P s Ts) (P (s + 1) (by omega)) hz)
  have W := W M
  obtain ⟨g1, g2, g3⟩ := sixGoalEndsReturn_wide hχ hr P hz (u := s + 1) (v := r) (by omega) sr
  obtain ⟨h1, h2, h3⟩ := sixGoalEndsReturn_wide hχ hr P hz (u := s) (v := r) Ts sr.le
  have W' : 4 * (c s b 0 - c s a 0) ≤ c r b 0 - c r a 0 := by linarith
  have N' : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c r v) := fun v hv => by rw [same v hv]; exact N v hv
  have all : ∀ v ∈ fiveQuietInner a b, InDisc (c r a) (c r b) (c r v) := fun v hv => sixGoalEndsEpochs_inside hab (N' v hv) h1 h2 h3 W'
  -- a sink above a robot in the column
  have tie : ∀ v ∈ fiveQuietInner a b, c r v 0 = c r z 0 → c r v 1 ≤ c (r + 1) z 1 → c (r + 1) z 1 ≤ c r a 1 →
      ((c s b 0 - c s a 0 ≤ c r b 0 - c (r + 1) z 0 ∧ c r z 0 ≤ c (r + 1) z 0) ∨ (c s b 0 - c s a 0 ≤ c (r + 1) z 0 - c r a 0 ∧ c (r + 1) z 0 ≤ c r z 0)) → False := fun v hv v0 v1 lo q => by
    obtain ⟨n1, n2, n3, n4⟩ := N' v hv
    rw [v0] at n1 n2 n3 n4
    refine out ((inDisc_iff hab').2 (le_trans ?_ (sixGoalEndsLow_tieReal (by ring) (by linarith) (by linarith) n3 n4 (X := c (r + 1) z 0 - c r a 0) (Y := c r b 0 - c (r + 1) z 0) (by linarith) ?_)))
    · rw [h3] at lo ⊢; nlinarith
    · rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact Or.inl ⟨by linarith, q1⟩
      · exact Or.inr ⟨q1, by linarith⟩
  rcases sixGoalEndsLow_shape hχ hr four Pr all hz hm out with ⟨k, hk, l, hl, Q⟩ | Q | Q
  · obtain ⟨q1, q2, q3, -, q5, -⟩ := Q
    exact (sixGoalEndsLow_after hχ hr P Ts sr N M hk hl (q1.trans q2) q3 q5 out).2.2.elim (fun h => h (same k hk)) fun h => h (same l hl)
  · obtain ⟨k, hk, l, hl, Bk, Bl, lev, ⟨v, hv, v0, v1, v2⟩, lo, q1, q2, q3⟩ := Q
    have k0 := (fiveQuiet_strict Pr hk).1
    have l0 := (fiveQuiet_strict Pr hl).2
    refine tie v hv v0 v2.le lo.le ?_
    have m1 := neg_le_abs (c r a 0 + c r b 0 - 2 * c r z 0)
    have m2 := le_abs_self (c r a 0 + c r b 0 - 2 * c r z 0)
    rcases le_total (c r z 0) (c (r + 1) z 0) with g | g
    · rw [abs_of_nonneg (by linarith : 0 ≤ c (r + 1) z 0 - c r z 0)] at q1 q2 q3
      exact Or.inl ⟨by linarith, g⟩
    · rw [abs_of_nonpos (by linarith : c (r + 1) z 0 - c r z 0 ≤ 0)] at q1 q2 q3
      exact Or.inr ⟨by linarith, g⟩
  · have wa := Q.wa
    have wb := Q.wb
    have low := Q.low
    obtain ⟨a1, a2⟩ := abs_le.1 (le_refl |c (r + 1) z 0 - c r z 0|)
    rcases Q.why with ⟨v, hv, v0, -, v1⟩ | ⟨v, hv, w, hw, v1, w1, v0, w0, d1, d2, d3, d4⟩
    · refine tie v hv v0 v1.le low.le ?_
      rcases le_total (c r z 0) (c (r + 1) z 0) with g | g
      · rcases Q.left with h | h
        · have e : c (r + 1) z 0 = c r z 0 := le_antisymm h g
          have := (N' v hv).left
          have := (N' v hv).right
          rw [v0] at *
          rcases le_total (c s b 0 - c s a 0) (c r b 0 - c (r + 1) z 0) with y | y
          · exact Or.inl ⟨y, g⟩
          · exact Or.inr ⟨by linarith, h⟩
        · exact Or.inl ⟨by linarith, g⟩
      · rcases Q.right with h | h
        · have e : c (r + 1) z 0 = c r z 0 := le_antisymm g h
          rcases le_total (c s b 0 - c s a 0) (c r b 0 - c (r + 1) z 0) with y | y
          · exact Or.inl ⟨y, h⟩
          · exact Or.inr ⟨by linarith, g⟩
        · exact Or.inr ⟨by linarith, g⟩
    · obtain ⟨n1, -, n3, -⟩ := N' v hv
      obtain ⟨-, n2, -, n4⟩ := N' w hw
      have zl := fiveQuiet_low Pr hz
      rw [v1] at n3
      rw [w1] at n4
      obtain ⟨g, hg⟩ : ∃ g, g = min (c r z 0 - c r v 0) (c r w 0 - c r z 0) := ⟨_, rfl⟩
      have gv : g ≤ c r z 0 - c r v 0 := hg ▸ min_le_left _ _
      have gw : g ≤ c r w 0 - c r z 0 := hg ▸ min_le_right _ _
      have g0 : 0 ≤ g := hg ▸ le_min (by linarith) (by linarith)
      have dg : 3 * (c r z 1 - c (r + 1) z 1) ≤ g := hg ▸ le_min d1.le d2.le
      have sg : 3 * |c (r + 1) z 0 - c r z 0| ≤ g := hg ▸ le_min d3.le d4.le
      have D0 : 0 ≤ 3 * (c s b 0 - c s a 0) := by linarith
      have h := sixGoalEndsLow_flankReal (D := c s b 0 - c s a 0) (A := c r z 0 - c s a 0) (B := c s b 0 - c r z 0) (X := c (r + 1) z 0 - c r a 0) (Y := c r b 0 - c (r + 1) z 0) (d := c s a 1 - c r z 1) (e := c s a 1 - c (r + 1) z 1) (g := g)
        (by ring) g0 (by linarith) (by linarith) (by linarith) (by nlinarith [mul_nonneg D0 (sub_nonneg.2 gv)]) (by nlinarith [mul_nonneg D0 (sub_nonneg.2 gw)]) (by linarith) (by linarith) (by linarith) (by linarith)
      refine out ((inDisc_iff hab').2 ?_)
      rwa [h3, show (c (r + 1) z 1 - c s a 1) ^ 2 = (c s a 1 - c (r + 1) z 1) ^ 2 by ring]

/-- **Only the right end went out between the way out in round `s` and round `r`**, in which `z` leaves the disc: the left one `k` of the two level robots has another place than in round `s`, or `l` is beyond the place that the right end had in round `s`; in a sink across the middle column, `z` is beyond it. -/
theorem sixGoalEndsLow_rightOnly (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) {s : ℕ} (Ts : T ≤ s) (sr : s < r)
    (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (M : SixGoalEndsMoveRound (c s) (c (s + 1))) (fix : c r a = c s a) (all : ∀ v ∈ fiveQuietInner a b, InDisc (c r a) (c r b) (c r v)) (hz : z ∈ fiveQuietInner a b)
    (hm : c (r + 1) z ≠ c r z) (out : ¬ InDisc (c r a) (c r b) (c (r + 1) z)) :
    (∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, SixGoalEndsLowOne (c r) a b z k l (c (r + 1) z) ∧ (c r k ≠ c s k ∨ c s b 0 < c r l 0)) ∨ ((SixGoalEndsLowMid (c r) a b z (c (r + 1) z) ∨ SixGoalEndsLowSeen (c r) a b z (c (r + 1) z)) ∧ c s b 0 < c r z 0) := by
  have hab := fiveQuiet_lt (P s Ts)
  obtain ⟨-, -, -, -, W⟩ := sixGoalEndsEpochs_ends hχ hr (P s Ts) (sixGoalEndsNever_depart hχ hr (P s Ts) (P (s + 1) (by omega)) hz)
  have W := W M
  obtain ⟨g1, g2, g3⟩ := sixGoalEndsReturn_wide hχ hr P hz (u := s + 1) (v := r) (by omega) sr
  rw [fix] at g1
  rcases sixGoalEndsLow_shape hχ hr four (P r (by omega)) all hz hm out with ⟨k, hk, l, hl, Q⟩ | Q | Q
  · refine Or.inl ⟨k, hk, l, hl, Q, ?_⟩
    obtain ⟨q1, q2, q3, -, q5, -⟩ := Q
    refine (sixGoalEndsLow_after hχ hr P Ts sr N M hk hl (q1.trans q2) q3 q5 out).1.imp id fun h => ?_
    linarith
  · refine Or.inr ⟨Or.inl Q, ?_⟩
    obtain ⟨k, hk, l, hl, -, -, -, -, -, q1, q2, -⟩ := Q
    have := (fiveQuiet_strict (P r (by omega)) hk).1
    rw [fix] at this q1
    by_contra no
    push Not at no
    have := le_abs_self (c s a 0 + c r b 0 - 2 * c r z 0)
    linarith
  · refine Or.inr ⟨Or.inr Q, ?_⟩
    by_contra no
    push Not at no
    have Pr := P r (by omega)
    have wa := Q.wa
    have wb := Q.wb
    have low := Q.low
    have zl := fiveQuiet_low Pr hz
    obtain ⟨z0, z1⟩ := fiveQuiet_strict Pr hz
    rw [fix] at wa z0
    have x0 : c r z 0 ≤ c (r + 1) z 0 := by
      refine Q.right.resolve_right fun h => ?_
      rw [fix] at h
      linarith [le_abs_self (c (r + 1) z 0 - c r z 0)]
    rw [abs_of_nonneg (by linarith)] at wa wb
    rcases Q.why with ⟨v, hv, v0, -, v1⟩ | ⟨v, hv, w, hw, v1, w1, v0, w0, d1, d2, d3, d4⟩
    · refine out (sixGoalEndsLow_toMiddle (fiveQuiet_lt Pr) (all v hv) v1.le low.le ?_)
      rw [v0, fix]
      exact mul_nonneg (by linarith) (by linarith)
    · have dv := (inDisc_iff (fiveQuiet_lt Pr)).1 (all v hv)
      have va := (fiveQuiet_strict Pr hv).1
      rw [v1] at dv
      rw [fix] at dv va zl low
      have h := sixGoalEndsLow_quarterReal (A := c r z 0 - c s a 0) (B := c r b 0 - c r z 0) (d := c s a 1 - c r z 1) (e := c s a 1 - c (r + 1) z 1) (g := c r z 0 - c r v 0) (t := c (r + 1) z 0 - c r z 0)
        (by linarith) (by linarith) (by linarith) (by linarith) (by
          rw [show c r z 0 - c s a 0 - (c r z 0 - c r v 0) = c r v 0 - c s a 0 by ring, show c r b 0 - c r z 0 + (c r z 0 - c r v 0) = c r b 0 - c r v 0 by ring]; linarith)
        (by linarith) (by linarith) (by linarith)
      refine out ((inDisc_iff (fiveQuiet_lt Pr)).2 ?_)
      rw [fix]
      linarith [show (c r z 0 - c s a 0 + (c (r + 1) z 0 - c r z 0)) * (c r b 0 - c r z 0 - (c (r + 1) z 0 - c r z 0)) = (c (r + 1) z 0 - c s a 0) * (c r b 0 - c (r + 1) z 0) by ring]

/-- The mirror image: only the left end went out. -/
theorem sixGoalEndsLow_leftOnly (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) {s : ℕ} (Ts : T ≤ s) (sr : s < r)
    (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (M : SixGoalEndsMoveRound (c s) (c (s + 1))) (fix : c r b = c s b) (all : ∀ v ∈ fiveQuietInner a b, InDisc (c r a) (c r b) (c r v)) (hz : z ∈ fiveQuietInner a b)
    (hm : c (r + 1) z ≠ c r z) (out : ¬ InDisc (c r a) (c r b) (c (r + 1) z)) :
    (∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, SixGoalEndsLowOne (c r) a b z k l (c (r + 1) z) ∧ (c r l ≠ c s l ∨ c r k 0 < c s a 0)) ∨ ((SixGoalEndsLowMid (c r) a b z (c (r + 1) z) ∨ SixGoalEndsLowSeen (c r) a b z (c (r + 1) z)) ∧ c r z 0 < c s a 0) := by
  have hab := fiveQuiet_lt (P s Ts)
  obtain ⟨-, -, -, -, W⟩ := sixGoalEndsEpochs_ends hχ hr (P s Ts) (sixGoalEndsNever_depart hχ hr (P s Ts) (P (s + 1) (by omega)) hz)
  have W := W M
  obtain ⟨g1, g2, g3⟩ := sixGoalEndsReturn_wide hχ hr P hz (u := s + 1) (v := r) (by omega) sr
  rw [fix] at g2
  rcases sixGoalEndsLow_shape hχ hr four (P r (by omega)) all hz hm out with ⟨k, hk, l, hl, Q⟩ | Q | Q
  · refine Or.inl ⟨k, hk, l, hl, Q, ?_⟩
    obtain ⟨q1, q2, q3, -, q5, -⟩ := Q
    refine (sixGoalEndsLow_after hχ hr P Ts sr N M hk hl (q1.trans q2) q3 q5 out).2.1.imp id fun h => ?_
    linarith
  · refine Or.inr ⟨Or.inl Q, ?_⟩
    obtain ⟨k, hk, l, hl, -, -, -, -, -, q1, -, q2⟩ := Q
    have := (fiveQuiet_strict (P r (by omega)) hl).2
    rw [fix] at this q1
    by_contra no
    push Not at no
    have := neg_le_abs (c r a 0 + c s b 0 - 2 * c r z 0)
    linarith
  · refine Or.inr ⟨Or.inr Q, ?_⟩
    by_contra no
    push Not at no
    have Pr := P r (by omega)
    have wa := Q.wa
    have wb := Q.wb
    have low := Q.low
    have zl := fiveQuiet_low Pr hz
    obtain ⟨z0, z1⟩ := fiveQuiet_strict Pr hz
    rw [fix] at wb z1
    have x0 : c (r + 1) z 0 ≤ c r z 0 := by
      refine Q.left.resolve_right fun h => ?_
      rw [fix] at h
      linarith [neg_le_abs (c (r + 1) z 0 - c r z 0)]
    rw [abs_of_nonpos (by linarith)] at wa wb
    rcases Q.why with ⟨v, hv, v0, -, v1⟩ | ⟨v, hv, w, hw, v1, w1, v0, w0, d1, d2, d3, d4⟩
    · refine out (sixGoalEndsLow_toMiddle (fiveQuiet_lt Pr) (all v hv) v1.le low.le ?_)
      rw [v0, fix]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have dv := (inDisc_iff (fiveQuiet_lt Pr)).1 (all w hw)
      have va := (fiveQuiet_strict Pr hw).2
      rw [w1] at dv
      rw [fix] at dv va
      have h := sixGoalEndsLow_quarterReal (A := c s b 0 - c r z 0) (B := c r z 0 - c r a 0) (d := c r a 1 - c r z 1) (e := c r a 1 - c (r + 1) z 1) (g := c r w 0 - c r z 0) (t := c r z 0 - c (r + 1) z 0)
        (by linarith) (by linarith) (by linarith) (by linarith) (by
          rw [show c s b 0 - c r z 0 - (c r w 0 - c r z 0) = c s b 0 - c r w 0 by ring, show c r z 0 - c r a 0 + (c r w 0 - c r z 0) = c r w 0 - c r a 0 by ring]; linarith)
        (by linarith) (by linarith) (by linarith)
      refine out ((inDisc_iff (fiveQuiet_lt Pr)).2 ?_)
      rw [fix]
      linarith [show (c s b 0 - c r z 0 + (c r z 0 - c (r + 1) z 0)) * (c r z 0 - c r a 0 - (c r z 0 - c (r + 1) z 0)) = (c (r + 1) z 0 - c r a 0) * (c s b 0 - c (r + 1) z 0) by ring]

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {T : ℕ}

/-- **The change from four robots in the disc to three, late in a run without `Goal3`** over the same ends and with at least three in the disc all the time: a robot leaves the disc while the ends rest, in one of the three shapes; and after every late way out some robot between the ends has got another place before, in the first shape `k` or `l`. -/
theorem sixGoalEndsLow_late (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ s r, S ≤ s → s < r → SixGoalEndsMoveRound (c s) (c (s + 1)) → (sixGoalEndsExitIn (c r) a b).card = 4 → (sixGoalEndsExitIn (c (r + 1)) a b).card = 3 →
      c (r + 1) a = c r a ∧ c (r + 1) b = c r b ∧ (∃ v ∈ fiveQuietInner a b, c r v ≠ c s v) ∧ ∃ z ∈ fiveQuietInner a b, c (r + 1) z ≠ c r z ∧ ¬ InDisc (c r a) (c r b) (c (r + 1) z) ∧
        ((∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, SixGoalEndsLowOne (c r) a b z k l (c (r + 1) z) ∧ (c r k ≠ c s k ∨ c r l ≠ c s l)) ∨ SixGoalEndsLowMid (c r) a b z (c (r + 1) z) ∨ SixGoalEndsLowSeen (c r) a b z (c (r + 1) z)) := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  refine ⟨S, TS, fun s r Ss sr M c4 c3 => ?_⟩
  have Pr := P r (by omega)
  have rest : ¬ SixGoalEndsMoveRound (c r) (c (r + 1)) := fun M' => by
    have : (sixGoalEndsExitIn (c (r + 1)) a b).card = 4 := by rw [sixGoalEndsExitIn, Finset.filter_true_of_mem ((G r (by omega)).2 M'), four]
    omega
  rw [sixGoalEndsMove_who Pr] at rest
  push Not at rest
  obtain ⟨fb, fa⟩ | ⟨fa, fb⟩ : (c (r + 1) b = c r b ∧ c (r + 1) a = c r a) ∨ (c (r + 1) a = c r a ∧ c (r + 1) b = c r b) := by tauto
  all_goals
    have all : ∀ v ∈ fiveQuietInner a b, InDisc (c r a) (c r b) (c r v) := fun v hv => by
      have e : sixGoalEndsExitIn (c r) a b = fiveQuietInner a b := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [c4, four])
      exact (Finset.mem_filter.1 (show v ∈ sixGoalEndsExitIn (c r) a b by rw [e]; exact hv)).2
    obtain ⟨z, hz, out⟩ : ∃ z ∈ fiveQuietInner a b, ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) := by
      by_contra no
      push Not at no
      rw [sixGoalEndsExitIn, Finset.filter_true_of_mem no, four] at c3
      omega
    rw [fa, fb] at out
    have hm : c (r + 1) z ≠ c r z := fun e => out (e ▸ all z hz)
    refine ⟨fa, fb, ?_, z, hz, hm, out, (sixGoalEndsLow_shape hχ hr four.le Pr all hz hm out).imp ?_ id⟩
    · by_contra no
      push Not at no
      exact out (sixGoalEndsLow_rest hχ hr four.le P (TS.trans Ss) sr (G s Ss).1 M no hz hm)
    rintro ⟨k, hk, l, hl, Q⟩
    refine ⟨k, hk, l, hl, Q, ?_⟩
    obtain ⟨q1, q2, q3, -, q5, -⟩ := Q
    exact (sixGoalEndsLow_after hχ hr P (TS.trans Ss) sr (G s Ss).1 M hk hl (q1.trans q2) q3 q5 out).2.2

end Six

/-! ## A run in which a robot leaves the disc after a way out of one end -/

section Example

variable {χ : Choice} {E : ℝ}

/-- Six robots: the ends `0` at `(0, 0)` and `1` at `(E, 0)`; `2` and `5` level; `3` on the line from `0` to `4`; for `E = 100000` robot `5` is on the line from `4` to `1`. -/
def sixGoalEndsLowCfg (E : ℝ) (x : P) : Config 6 := ![!₂[0, 0], !₂[E, 0], !₂[902, -9450], !₂[990, -9801], x, !₂[5500, -9450]]

theorem sixGoalEndsLow_cfg (E : ℝ) (x : P) :
    (sixGoalEndsLowCfg E x 0 0 = 0 ∧ sixGoalEndsLowCfg E x 0 1 = 0) ∧ (sixGoalEndsLowCfg E x 1 0 = E ∧ sixGoalEndsLowCfg E x 1 1 = 0) ∧ (sixGoalEndsLowCfg E x 2 0 = 902 ∧ sixGoalEndsLowCfg E x 2 1 = -9450) ∧
    (sixGoalEndsLowCfg E x 3 0 = 990 ∧ sixGoalEndsLowCfg E x 3 1 = -9801) ∧ (sixGoalEndsLowCfg E x 4 0 = x 0 ∧ sixGoalEndsLowCfg E x 4 1 = x 1) ∧ (sixGoalEndsLowCfg E x 5 0 = 5500 ∧ sixGoalEndsLowCfg E x 5 1 = -9450) := by
  simp [sixGoalEndsLowCfg]

/-- The place of robot `4` at the start. -/
def sixGoalEndsLowZ : P := !₂[1000, -9900]

theorem sixGoalEndsLow_z : sixGoalEndsLowZ 0 = 1000 ∧ sixGoalEndsLowZ 1 = -9900 := by simp [sixGoalEndsLowZ]

theorem sixGoalEndsLow_pair {x : P} (hE : 5800 ≤ E) (x0 : 0 < x 0) (x1 : x 0 < 5800) (x2 : x 1 < 0) : Pair (-1) (sixGoalEndsLowCfg E x) 0 1 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsLow_cfg E x
  refine fiveSettledRun_pair (by rw [a0, b0]; linarith) (by rw [a1, b1]) fun j hj => ?_
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  rw [a0, a1, b0]
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl j0
  · exact absurd rfl j1
  · rw [q0, q1]; exact ⟨by linarith, by linarith, by linarith⟩
  · rw [l0, l1]; exact ⟨by linarith, by linarith, by linarith⟩
  · rw [k0, k1]; exact ⟨by linarith, by linarith, by linarith⟩
  · rw [y0, y1]; exact ⟨by linarith, by linarith, by linarith⟩

theorem sixGoalEndsLow_inj (hE : 5800 ≤ E) : Function.Injective (sixGoalEndsLowCfg E sixGoalEndsLowZ) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsLow_cfg E sixGoalEndsLowZ
  rw [sixGoalEndsLow_z.1] at k0
  intro i j hij
  have e0 := congrArg (fun y : P => y 0) hij
  rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp only [a0, b0, q0, l0, k0, y0] at e0; linarith)

/-- **Round one: the right end goes out**, from column `5800` to column `100000`. -/
theorem sixGoalEndsLow_goOne {m : ℕ} {col : Fin 6 → Fin m} {τ : Set (Fin 6)} (h1 : 1 ∈ τ) : step5 χ 6 m col τ (fun _ => 1) (sixGoalEndsLowCfg 5800 sixGoalEndsLowZ) 1 = !₂[100000, 0] := by
  have hp := sixGoalEndsLow_inj (le_refl (5800 : ℝ))
  have e := sixGoalEndsLow_cfg 5800 sixGoalEndsLowZ
  rw [sixGoalEndsLow_z.1, sixGoalEndsLow_z.2] at e
  rw [fiveFlagFive_step h1]
  generalize sixGoalEndsLowCfg 5800 sixGoalEndsLowZ = p at *
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  have sees : ∀ j, j ≠ 1 → SeesOpaque p 1 j := fun j hj => sixGoalEndsThree_sees fun l hl lj => by
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hj
      | exact absurd rfl hl
      | exact absurd rfl lj
      | (left; simp only [a0, a1, b0, b1, q0, q1, l0, l1, k0, k1, y0, y1]; norm_num)
  have hS := sixGoalEndsThree_view (col := col) sees
  have all : ∀ q ∈ sixGoalEndsThreeAll p 1, 0 ≤ q 0 ∧ q 0 < 5800 ∧ q 1 ≤ 0 := fun q hq => by
    obtain ⟨j, j1, rfl⟩ := sixGoalEndsThree_mem.1 hq
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, a1]; norm_num
    · exact absurd rfl j1
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · rw [k0, k1]; norm_num
    · rw [y0, y1]; norm_num
  have m0 : p 0 ∈ sixGoalEndsThreeAll p 1 := sixGoalEndsThree_mem.2 ⟨0, by decide, rfl⟩
  have m4 : p 4 ∈ sixGoalEndsThreeAll p 1 := sixGoalEndsThree_mem.2 ⟨4, by decide, rfl⟩
  have hR : RightTerm (p 1) (sixGoalEndsThreeAll p 1) := fun q hq => Or.inl (by rw [b0]; exact (all q hq).2.1)
  have hL : ¬ LeftTerm (p 1) (sixGoalEndsThreeAll p 1) := fun H => by
    have := H _ m0
    rw [a0, b0] at this; rcases this with h | ⟨h, -⟩ <;> linarith
  have eL : leftEnd (sixGoalEndsThreeAll p 1) = p 0 := by
    obtain ⟨l1', l2'⟩ := left_mem (S := sixGoalEndsThreeAll p 1) ⟨_, m0⟩
    have := l2' _ m0
    obtain ⟨j, j1, e⟩ := sixGoalEndsThree_mem.1 l1'
    rw [← e] at this ⊢
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd rfl j1
    all_goals (exfalso; simp only [q0, l0, k0, y0, a0] at this; linarith)
  have out : ¬ InDisc (p 0) (p 1) (p 4) := fun h => by
    rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, k0, k1] at h; norm_num at h
  have eA : insert (p 1) (sixGoalEndsThreeAll p 1) = Finset.univ.image p := by
    unfold sixGoalEndsThreeAll
    rw [← Finset.image_insert, Finset.insert_erase (Finset.mem_univ _)]
  have allA : ∀ q ∈ insert (p 1) (sixGoalEndsThreeAll p 1), 0 ≤ q 0 ∧ q 0 ≤ 5800 ∧ q 1 ≤ 0 ∧ -9900 ≤ q 1 := fun q hq => by
    rw [eA] at hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, a1]; norm_num
    · rw [b0, b1]; norm_num
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · rw [k0, k1]; norm_num
    · rw [y0, y1]; norm_num
  have hx : highOf (insert (p 1) (sixGoalEndsThreeAll p 1)) (fun q => q 0) = 5800 := by
    rw [FiveFresh.highOf_eq (Finset.mem_insert_self _ _) fun q hq => by rw [b0]; exact (allA q hq).2.1, b0]
  have lx : lowOf (insert (p 1) (sixGoalEndsThreeAll p 1)) (fun q => q 0) = 0 := by
    rw [InnerPoint.lowOf_eq (Finset.mem_insert_of_mem m0) fun q hq => by rw [a0]; exact (allA q hq).1, a0]
  have hy : highOf (insert (p 1) (sixGoalEndsThreeAll p 1)) (fun q => q 1) = 0 := by
    rw [FiveFresh.highOf_eq (Finset.mem_insert_self _ _) fun q hq => by rw [b1]; exact (allA q hq).2.2.1, b1]
  have ly : lowOf (insert (p 1) (sixGoalEndsThreeAll p 1)) (fun q => q 1) = -9900 := by
    rw [InnerPoint.lowOf_eq (Finset.mem_insert_of_mem m4) fun q hq => by rw [k1]; exact (allA q hq).2.2.2, k1]
  have card : (insert (p 1) (sixGoalEndsThreeAll p 1)).card = 6 := by rw [eA, Finset.card_image_of_injective _ hp]; simp
  unfold rule5By
  rw [hS, ite_eq_left (Or.inr hR)]
  unfold endRule5
  rw [ite_eq_left ⟨fun q hq => by rw [b0]; exact (all q hq).2.1.ne, fun q hq => by rw [b1]; exact (all q hq).2.2⟩, ite_eq_right hL, eL, ite_eq_left ⟨by rw [a1, b1], _, m4, by rw [k1, a1]; norm_num, out⟩]
  unfold farR span
  rw [hx, lx, hy, ly, card]
  exact P_ext (by simp; norm_num) (by simp)

/-- **Round two: robot `4` sees neither end and goes down onto the circle over `2` and `5`**, to the right by at most a third of the distance `10` to the column of `3`. -/
theorem sixGoalEndsLow_goFour (hχ : Chooser χ) {τ : Set (Fin 6)} (h1 : 4 ∈ τ) : ∃ x, 1000 ≤ x ∧ x ≤ 1000 + 10 / 3 ∧
    step5 χ 6 1 (fun _ => 0) τ (fun _ => 1) (sixGoalEndsLowCfg 100000 sixGoalEndsLowZ) 4 = lower (sixGoalEndsLowCfg 100000 sixGoalEndsLowZ 2) (sixGoalEndsLowCfg 100000 sixGoalEndsLowZ 5) x := by
  have hE : (5800 : ℝ) ≤ 100000 := by norm_num
  have hp := sixGoalEndsLow_inj hE
  have H : Pair (-1) (sixGoalEndsLowCfg 100000 sixGoalEndsLowZ) 0 1 := sixGoalEndsLow_pair hE (by rw [sixGoalEndsLow_z.1]; norm_num) (by rw [sixGoalEndsLow_z.1]; norm_num) (by rw [sixGoalEndsLow_z.2]; norm_num)
  have e := sixGoalEndsLow_cfg 100000 sixGoalEndsLowZ
  rw [sixGoalEndsLow_z.1, sixGoalEndsLow_z.2] at e
  rw [fiveFlagFive_step h1]
  generalize sixGoalEndsLowCfg 100000 sixGoalEndsLowZ = p at *
  obtain ⟨n1, n2⟩ := mid_not_outer H (j := 4) (by decide) (by decide)
  have hT := fivePairRounds_mid (col := fun _ : Fin 6 => (0 : Fin 1)) (t := 1) (Or.inl rfl) hp n1 n2
  rw [fl_one] at hT
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  have no0 : ¬ SeesOpaque p 4 0 := fun s => s 3 (by decide) (by decide) ⟨99 / 100, 1 / 100, by norm_num, by norm_num, by norm_num, P_ext
    (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a0, l0, k0]; norm_num) (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a1, l1, k1]; norm_num)⟩
  have no1 : ¬ SeesOpaque p 4 1 := fun s => s 5 (by decide) (by decide) ⟨21 / 22, 1 / 22, by norm_num, by norm_num, by norm_num, P_ext
    (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, y0, k0]; norm_num) (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b1, y1, k1]; norm_num)⟩
  have sees : ∀ j, j = 2 ∨ j = 3 ∨ j = 5 → SeesOpaque p 4 j := fun j hj => Distinct.sees_of fun l hl lj t t0 t1 e0 e1 => by
    rcases hj with rfl | rfl | rfl <;> rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hl
      | exact absurd rfl lj
      | (simp only [a0, a1, b0, b1, q0, q1, l0, l1, k0, k1, y0, y1] at e0 e1; linarith)
  obtain ⟨V, hV⟩ : ∃ V, V = globalView (fun _ : Fin 6 => (0 : Fin 1)) p 4 := ⟨_, rfl⟩
  rw [← hV] at hT ⊢
  have mem : ∀ y, y ∈ V.image Prod.fst ↔ y = p 2 ∨ y = p 3 ∨ y = p 5 := fun y => by
    rw [hV, mem_vis]
    constructor
    · rintro ⟨j, j4, s, rfl⟩
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd s no0
      · exact absurd s no1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl j4
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨2, by decide, sees 2 (by simp), rfl⟩
      · exact ⟨3, by decide, sees 3 (by simp), rfl⟩
      · exact ⟨5, by decide, sees 5 (by simp), rfl⟩
  have one : ¬ 1 < (viewAt (p 2) (p 5) (p 4) V).k := by
    have : (viewAt (p 2) (p 5) (p 4) V).k ≤ 1 := (Finset.card_le_univ _).trans (by simp)
    omega
  obtain ⟨S, hS⟩ : ∃ S, S = V.image Prod.fst := ⟨_, rfl⟩
  rw [← hS] at hT mem
  have m2 := (mem _).2 (Or.inl rfl)
  have m3 := (mem _).2 (Or.inr (Or.inl rfl))
  have m5 := (mem _).2 (Or.inr (Or.inr rfl))
  have eL : leftEnd S = p 2 := by
    obtain ⟨l1', l2'⟩ := left_mem (S := S) ⟨_, m2⟩
    have := l2' _ m2
    rcases (mem _).1 l1' with e | e | e
    · exact e
    · rw [e, l0, q0] at this; norm_num at this
    · rw [e, y0, q0] at this; norm_num at this
  have eR : rightEnd S = p 5 := by
    obtain ⟨l1', l2'⟩ := right_mem (S := S) ⟨_, m2⟩
    have := l2' _ m5
    rcases (mem _).1 l1' with e | e | e
    · rw [e, y0, q0] at this; norm_num at this
    · rw [e, l0, y0] at this; norm_num at this
    · exact e
  have eh : horiz (p 4) S = 10 := by
    have a : |p 3 0 - p 4 0| = 10 := by rw [l0, k0]; norm_num
    rw [Distinct.horiz_eq m3 (by rw [l0, k0]; norm_num), a]
    intro r hr _
    rw [a]
    rcases (mem _).1 hr with rfl | rfl | rfl
    · rw [q0, k0]; norm_num
    · rw [l0, k0]; norm_num
    · rw [y0, k0]; norm_num
  have ei : inward (p 2) (p 5) (p 4) = 1 := by
    unfold inward midX
    rw [ite_eq_right (by rw [q0, y0, k0]; norm_num)]
  have lt : p 2 0 < p 5 0 := by rw [q0, y0]; norm_num
  have din : InDisc (p 2) (p 5) (p 4) := by rw [inDisc_iff lt, q0, q1, y0, k0, k1]; norm_num
  have dc : ¬ OnCirc (p 2) (p 5) (p 4) := fun h => by rw [onCirc_iff lt, q0, q1, y0, k0, k1] at h; norm_num at h
  have g0 : 0 ≤ gap (p 2) (p 5) (p 4) := by
    unfold gap
    rw [sub_nonneg]
    exact Real.sqrt_le_iff.2 ⟨by unfold radius; positivity, din⟩
  unfold rule5By
  rw [← hS, ite_eq_right hT, eL, eR]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨by rw [q1, y1], lt⟩), ite_eq_right (by rw [k1, q1]; norm_num), ite_eq_right, ite_eq_right dc]
  swap
  · rintro (h | ⟨q, hq, q2, q5, h⟩)
    · rw [q1, k1] at h; norm_num at h
    · rcases (mem _).1 hq with rfl | rfl | rfl
      · exact q2 rfl
      · rw [q1, l1] at h; norm_num at h
      · exact q5 rfl
  unfold looseRule5By
  rw [ite_eq_right (not_not.2 din), ite_eq_right fun h => one h.2.1, ite_eq_right]
  swap
  · rintro (⟨q, hq, h, -⟩ | ⟨⟨q, hq, h, -⟩, -⟩)
    · rcases (mem _).1 hq with rfl | rfl | rfl
      · rw [q0, k0] at h; norm_num at h
      · rw [l0, k0] at h; norm_num at h
      · rw [y0, k0] at h; norm_num at h
    · rcases (mem _).1 hq with rfl | rfl | rfl
      · rw [q1, k1] at h; norm_num at h
      · rw [l1, k1] at h; norm_num at h
      · rw [y1, k1] at h; norm_num at h
  unfold downBy aim5
  generalize hw : χ _ = w
  have u : Unit2 w := hw ▸ hχ.unit _
  obtain ⟨⟨u0, u1⟩, -⟩ := u
  have t0 : 0 ≤ min (horiz (p 4) S / 3) (gap (p 2) (p 5) (p 4)) := le_min (by rw [eh]; norm_num) g0
  have t1 : min (horiz (p 4) S / 3) (gap (p 2) (p 5) (p 4)) ≤ 10 / 3 := (min_le_left _ _).trans (by rw [eh])
  refine ⟨_, ?_, ?_, rfl⟩
  · rw [ei, k0, one_mul]; nlinarith [mul_nonneg u0.le t0]
  · rw [ei, k0, one_mul]; nlinarith [mul_le_mul_of_nonneg_right u1.le t0]

/-- Where robot `4` lands: below the level of the ends and outside the disc over them. -/
theorem sixGoalEndsLow_deep {A B K L : P} {x : ℝ} (a0 : A 0 = 0) (a1 : A 1 = 0) (b0 : B 0 = 100000) (k0 : K 0 = 902) (k1 : K 1 = -9450) (l0 : L 0 = 5500) (x0 : 1000 ≤ x) (x1 : x ≤ 1000 + 10 / 3) :
    lower K L x 0 = x ∧ lower K L x 1 < 0 ∧ ¬ InDisc A B (lower K L x) := by
  have e0 : lower K L x 0 = x := rfl
  have e1 : lower K L x 1 = -9450 - √(radius K L ^ 2 - (x - midX K L) ^ 2) := by rw [← k1]; rfl
  have s : 660 ≤ √(radius K L ^ 2 - (x - midX K L) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    unfold radius midX
    rw [k0, l0, abs_of_pos (by norm_num)]
    nlinarith
  refine ⟨e0, by rw [e1]; linarith, fun h => ?_⟩
  rw [inDisc_iff (by rw [a0, b0]; norm_num), e0, e1, a0, a1, b0] at h
  nlinarith

/-- The schedule: `1` alone, then `4` alone, then always all. -/
def sixGoalEndsLowSched : RoundSchedule (Fin 6) := fun t => if t = 0 then {1} else if t = 1 then {4} else Set.univ

theorem sixGoalEndsLow_ssync : IsSSync sixGoalEndsLowSched := by
  refine ⟨fun t => ?_, fun i t => ⟨t + 2, by omega, ?_⟩⟩
  · unfold sixGoalEndsLowSched
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨0, trivial⟩
  · unfold sixGoalEndsLowSched
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; trivial

/-- **A robot can leave the disc after a way out of one end that left all four in it**, for every choice.  There is a fair run of six robots of one colour with the same ends `0`, `1` in the rounds `0`, `1`, `2`: in the first round only the right end moves, it goes out, and all four robots between the ends are in the disc after it;
in the second round only robot `4` moves, and it lands outside; exactly three are in the disc then. -/
theorem sixGoalEndsLow_leaves (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ (∀ r, r ≤ 2 → Pair (-1) (c r) 0 1) ∧
    (∀ i, i ≠ 1 → c 1 i = c 0 i) ∧ c 0 1 0 < c 1 1 0 ∧ SixGoalEndsMoveRound (c 0) (c 1) ∧ (sixGoalEndsExitIn (c 1) 0 1).card = 4 ∧
    (∀ i, i ≠ 4 → c 2 i = c 1 i) ∧ ¬ InDisc (c 2 0) (c 2 1) (c 2 4) ∧ (sixGoalEndsExitIn (c 2) 0 1).card = 3 := by
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ sixGoalEndsThree_twice sixGoalEndsLow_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) (sixGoalEndsLow_inj (le_refl (5800 : ℝ)))
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsLowSched (fun _ _ => 1) (sixGoalEndsLowCfg 5800 sixGoalEndsLowZ) := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsLowCfg 5800 sixGoalEndsLowZ := by rw [hc]; rfl
  have cs : ∀ t, c (t + 1) = step5 χ 6 1 (fun _ => 0) (sixGoalEndsLowSched t) (fun _ => 1) (c t) := fun t => by rw [hc]; rfl
  rw [← hc] at hr
  have rest : ∀ {t : ℕ} {i : Fin 6}, i ∉ sixGoalEndsLowSched t → c (t + 1) i = c t i := fun {t i} h => by rw [cs]; exact ite_eq_right h
  have s0 : sixGoalEndsLowSched 0 = {1} := rfl
  have s1 : sixGoalEndsLowSched 1 = {4} := by unfold sixGoalEndsLowSched; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have r0 : ∀ i, i ≠ 1 → c 1 i = c 0 i := fun i h => rest (by rw [s0]; exact h)
  have r1 : ∀ i, i ≠ 4 → c 2 i = c 1 i := fun i h => rest (by rw [s1]; exact h)
  have c1 : c 1 = sixGoalEndsLowCfg 100000 sixGoalEndsLowZ := by
    funext i
    by_cases h : i = 1
    · rw [h, cs, c0]; exact sixGoalEndsLow_goOne (by rw [s0]; rfl)
    · rw [r0 i h, c0]
      rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl h
  obtain ⟨x, x0, x1, ex⟩ := sixGoalEndsLow_goFour hχ (τ := sixGoalEndsLowSched 1) (by rw [s1]; rfl)
  have e4 : c 2 4 = lower (c 1 2) (c 1 5) x := by rw [cs, c1]; exact ex
  have e := sixGoalEndsLow_cfg 100000 sixGoalEndsLowZ
  rw [sixGoalEndsLow_z.1, sixGoalEndsLow_z.2, ← c1] at e
  have c2 : c 2 = sixGoalEndsLowCfg 100000 (c 2 4) := by
    funext i
    by_cases h : i = 4
    · rw [h]; rfl
    · rw [r1 i h, c1]
      rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl h
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  obtain ⟨d0, d1, d2⟩ := sixGoalEndsLow_deep a0 a1 b0 q0 q1 y0 x0 x1
  rw [← e4] at d0 d1 d2
  have b00 : c 0 1 0 = 5800 := by rw [c0]; exact (sixGoalEndsLow_cfg _ _).2.1.1
  have lt : c 0 1 0 < c 1 1 0 := by rw [b00, b0]; norm_num
  obtain ⟨z0, z1⟩ := sixGoalEndsLow_z
  have P0 : Pair (-1) (c 0) 0 1 := by rw [c0]; exact sixGoalEndsLow_pair le_rfl (by rw [z0]; norm_num) (by rw [z0]; norm_num) (by rw [z1]; norm_num)
  have P1 : Pair (-1) (c 1) 0 1 := by rw [c1]; exact sixGoalEndsLow_pair (by norm_num) (by rw [z0]; norm_num) (by rw [z0]; norm_num) (by rw [z1]; norm_num)
  have P2 : Pair (-1) (c 2) 0 1 := by rw [c2]; exact sixGoalEndsLow_pair (by norm_num) (by rw [d0]; linarith) (by rw [d0]; linarith) d1
  have lab : c 1 0 0 < c 1 1 0 := by rw [a0, b0]; norm_num
  have all : ∀ v ∈ fiveQuietInner (0 : Fin 6) 1, InDisc (c 1 0) (c 1 1) (c 1 v) := fun v hv => by
    obtain ⟨v0, v1⟩ := fiveQuiet_inner.1 hv
    rw [inDisc_iff lab, a0, a1, b0]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl v0
    · exact absurd rfl v1
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · rw [k0, k1]; norm_num
    · rw [y0, y1]; norm_num
  have out : ¬ InDisc (c 2 0) (c 2 1) (c 2 4) := by rw [r1 0 (by decide), r1 1 (by decide)]; exact d2
  refine ⟨_, c, hr, fun r h => ?_, r0, lt, (sixGoalEndsMove_who P0).2 (Or.inr fun h => ?_), ?_, r1, out, ?_⟩
  · interval_cases r <;> assumption
  · rw [h] at lt; exact lt_irrefl _ lt
  · rw [sixGoalEndsExitIn, Finset.filter_true_of_mem all, sixGoalEndsNever_card (by decide)]
  · have e : sixGoalEndsExitIn (c 2) 0 1 = {2, 3, 5} := by
      ext i
      unfold sixGoalEndsExitIn
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨v0, v1⟩ := fiveQuiet_inner.1 h
        rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl v0
        · exact absurd rfl v1
        · decide
        · decide
        · exact absurd h' out
        · decide
      · intro h
        have g : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 4 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> decide
        have hi := fiveQuiet_inner.2 ⟨g.1, g.2.1⟩
        exact ⟨hi, by rw [r1 0 (by decide), r1 1 (by decide), r1 i g.2.2]; exact all i hi⟩
    rw [e]; rfl

end Example

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsLow
