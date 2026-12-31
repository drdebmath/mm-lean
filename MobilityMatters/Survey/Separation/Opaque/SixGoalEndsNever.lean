module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit

/-!
# Six robots: exactly three of them in the disc does not last for ever, and a bound in the numbers of the start

Hub task #7872 (continues #7859, `Opaque/SixGoalEndsThree.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.  Whether every fair run of six robots reaches `Goal3` stays OPEN.**  Proved for every choice `χ` and every fair schedule:

* From a `Pair` with exactly three robots in the disc, a round comes in which this fails (`_threeEnds`), within `(J + 1) * 5681074258` epochs if `2 D² ≤ 4 ^ J W δ` (`_three`).  The numbers are those of the start: `D` is the depth of the one robot `y` outside the disc below the
  ends, `W` the distance of the ends, `δ` the distance of `y` to the closer one of the two end columns.  So the shape of the runs of #7859 can not go on for ever; there the start had to depend on the number of epochs.
* A run that never reaches `Goal3` has, from every round on, a later round in which an end goes in, or in which a robot between two level ends lands outside the disc over them (`_forever`).  A stretch without both, with any number of robots in the disc, reaches `Goal3` within
  `(J + 1) * 5681074258` epochs (`_goal`), with `J` as above for every robot that is outside at its start.

"Every choice" means every `χ` with `Chooser χ`; `Run` is a fair SSYNC run with distinct positions, every colour on two robots.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others strictly lower.  "The disc" is the closed disc over the ends, `W` their
distance.  `Departure`: an end goes in.  "Way out": an end moves in a round without a `Departure`; then `W` is at least four times as large.  Near (`SixGoalEndsEpochsNear`): the square of the depth is at most `3 W` times the distance to the column of each end.

## Status

All names start with `sixGoalEndsNever` or `SixGoalEndsNever`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.  "One round" stands for: `Chooser χ`, `Run`, at most four robots between the ends, a `Pair` of `a`, `b` before the
round and exactly one robot outside the disc then.  "And after it" adds the same `Pair` and exactly one outside after the round.

| Statement | Name | Status, hypotheses |
|---|---|---|
| **exactly three in the disc fails within `(J + 1) * 5681074258` epochs** | `sixGoalEndsNever_three` | PROVED, six robots; `Chooser χ`, `Run`, `Pair (-1) (c T) a b`, `y` between the ends and outside the disc in round `T`, `2 D² ≤ 4 ^ J W δ`, these epochs |
| **for all `a`, `b` and every round there is a later one without the `Pair` of `a`, `b` or without exactly three in the disc** | `sixGoalEndsNever_threeEnds` | PROVED, six robots; `Chooser χ`, `Run` |
| **`Goal3` within `(J + 1) * 5681074258` epochs if no end goes in and nobody lands outside** | `sixGoalEndsNever_goal` | PROVED, six robots; `Chooser χ`, `Run`, a `Pair` at the start, `2 D² ≤ 4 ^ J W δ` for each robot outside at the start, these epochs, in them no `Departure` and `SixGoalEndsExitNoExit` (both are HYPOTHESES ON THE RUN) |
| **a run without `Goal3` has a way in or a landing outside again and again** | `sixGoalEndsNever_forever` | PROVED, six robots, every start; `Chooser χ`, `Run`, `Goal3` in no round |
| `W δ`, and that it is positive | `sixGoalEndsNeverSize`, `sixGoalEndsNever_sizePos` | DEFINED, PROVED, hypotheses: `Pair`, `y` between the ends |
| exactly one robot between the ends is outside; two such robots are one | `SixGoalEndsNeverOne`, `SixGoalEndsNeverOne.eq` | DEFINED, PROVED, hypotheses: `SixGoalEndsNeverOne`, both between the ends and outside |
| six robots: four between the ends; exactly three in the disc iff exactly one outside | `sixGoalEndsNever_card`, `sixGoalEndsNever_three_iff` | PROVED, hypothesis: `a ≠ b` |
| who moves and sees neither end is below two level robots `k`, `l`, and lands in the disc over them or sinks above a robot in its column | `sixGoalEndsNever_blind` | PROVED, one round of the program; `Chooser χ`, distinct places, frames with signs `1`, `-1`, `Pair`, at most four robots between the ends, it is one of them, sees neither end and moves |
| **a landing is near, or in the disc over two level robots `k`, `l` that were higher** | `sixGoalEndsNever_land` | PROVED, one round; the robot is between the ends and moves |
| **the outside robot rests while it is level with another robot between the ends and a third one is lower** | `sixGoalEndsNever_rests` | PROVED; `Chooser χ`, `Run`, `Pair`, at most four between the ends, the three are between the ends, the first one outside the disc |
| an end that goes in ends the `Pair` of the same two robots | `sixGoalEndsNever_depart` | PROVED for every `n`; `Chooser χ`, `Run`, the `Pair` before and after the round, somebody between the ends |
| **after the round each robot between the ends is near, or is outside, has rested and was not near** | `sixGoalEndsNever_next` | PROVED, one round and after it |
| **if all between the ends are near, no end moves** | `sixGoalEndsNever_still` | PROVED, one round and after it; all near before the round |
| the phase after `j` ways out; one round of it; several rounds | `SixGoalEndsNeverPhase`, `SixGoalEndsNeverPhase.next`, `.later` | DEFINED, PROVED; the phase, the `Pair` in round `T`, `y` between the ends, and one round and after it, for `.later` in every round of the stretch |
| a resting outside robot bounds the ways out: `4 ^ j W δ < 2 D²` | `sixGoalEndsNever_far` | PROVED for every `n`; a `Pair` in the rounds `T` and `r`, `y` between the ends, at its old place and outside in round `r`, the ends went out on their level and are `4 ^ j` times as far apart |
| in a stretch without ways in and landings outside, who is outside has rested since its start | `sixGoalEndsNever_restsAll` | PROVED (stated for six robots); `Chooser χ`, `Run`, a `Pair` at the start, no `Departure`, `SixGoalEndsExitNoExit` |
| `Goal3` has nobody outside the disc over a `Pair` | `sixGoalEndsNever_notGoal` | PROVED for every `n`; `Pair`, a robot between the ends outside |
| a landing in the disc over two level places of the disc is near | `sixGoalEndsNever_near` | PROVED, for places; `a` left of `b`, `k` left of `l`, `k`, `l` level and in the disc, the landing in the disc over them |
| **a landing in the disc over two level near places is in the new disc after a way out** | `sixGoalEndsNever_inside` | PROVED, for places; the same with near in place of in the disc, the ends go out on their level and are then four times as far apart |
| a place of the disc is between the columns; the disc grows with the ends | `sixGoalEndsNever_cols`, `sixGoalEndsNever_grow` | PROVED, for places; the left end is left of the right one, for `_grow` the ends go out on their level |
| real numbers | `sixGoalEndsNever_nearReal`, `_mean`, `_insideReal`, `_sinkReal`, `_farReal`, `_power` | PROVED, hypotheses: the inequalities in the statements |
| every fair run of six robots reaches `Goal3`, or one that never does | no name | OPEN |

## The argument

*Why the run of #7859 stops.*  Its robot `5` rests for ever, so its distances `P`, `Q` to the end columns never get smaller, while `P + Q = W` grows at least by the factor 4 with each way out.  As long as it is outside, `P Q < D²`, hence `W δ / 2 < D²`.  After that all four
robots are in the disc, and no end goes out.

*Why no other run can do it with exactly three in the disc.*  Let `y` be the robot outside.  Each landing is near.  This is known for a robot that sees an end (`sixGoalEndsEpochs_landing`).  A robot `z` that sees neither end lands below two level robots `k`, `l`.  If both are in the
disc, the landing is near.  If `k` is the robot outside, it rests in this round, because it would need two more level robots above it, and there are only four robots.  Then either `k` is still outside after the round, and `z` is the one that is in the disc; or a way out has taken `k` into
the disc, and the landing is near for the new ends.  A sink above a robot in its column starts in the disc, and is short.  So the only robot that is not near is the first `y`, and only as long as it rests.

If all four are near, one way out takes all of them into the disc.  For a landing over `k`, `l` with depth `d + s`, `d² ≤ 3 W A` and `s² ≤ u v`, this is the inequality `(d + s)² ≤ (3 W + v) (A + u)`, and `3 W + v ≤ 4 W - (A + u)`.  Then nobody is outside, against "exactly three".
So there are at most `J + 1` ways out.  In every `5681074258` epochs there is one or `Goal3` (`sixGoalEndsMove_busy`), and `Goal3` has nobody outside.

*Any number in the disc.*  If no end goes in and nobody lands outside, all that is outside has rested since the start, and the first paragraph is enough.  Since a `Pair` comes from every start (`sixGoalPair_all`), a run without `Goal3` needs a way in or a landing outside after every round.

No computation is used, and no search was made for this task.

## What is not covered

* Whether every fair run of six robots reaches `Goal3`.  By `_forever` a run against it needs infinitely many rounds with a way in or with a landing outside the disc; whether these can come for ever is OPEN, also for the choice `chooseTwo`, and no such run is given.
* What comes after the round in which "exactly three in the disc" fails: an end may have gone in, all four or at most two may be in the disc, and the same state may come back.  `_three` does not bound how often it comes back.
* `_threeEnds` is for the same two robots `a`, `b`: a run in which the ends change again and again, with exactly three in the disc over the present ends, is not excluded.
* A bound in the numbers of the start for runs with ways in or landings outside, except as long as exactly three are in the disc; so no bound for all runs from a `Pair`.
* That `J + 1`, the factor 4 or the number `5681074258` are best possible.  Read from the proof of `SixGoalEndsThree.sixGoalEndsThree_start`, not stated by a theorem: for the starts of #7859 `D² / (W δ)` is of the order `7 ^ K`, so there the number of ways out does grow like its logarithm.
* Four robots in the disc with a robot that leaves it, at most two in the disc with landings outside, teams of more than six robots.
* `RevisedFive.Lifts5`, `FromLifts5`, `FromWidenings5`; Theorem 1 of the paper itself, the algorithm as printed, and its number of epochs or colours.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23), the stages of its proof (pp. 17-23) and Lemma 3 (pp. 18-19); arXiv 2510.22434.  The program, the bound and the proofs here are ours.
Library: `SixGoalEndsEpochs` (`_landing`, `_view`, `_inside`, `_nearOut`, `_ends`, `_needOut`), `SixGoalEndsExit` (`_grow`, `SixGoalEndsExitNoExit`, `sixGoalEndsExitIn`), `SixGoalEndsMove` (`_busy`), `FiveAfterBoth` (`_outer`), `SixGoalPair` (`_all`).
The proof of `_blind` repeats the first part of that of `SixGoalEndsEpochs.sixGoalEndsEpochs_exitBlind`, which has one hypothesis more.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalPair (sixGoalPair_all)
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit

noncomputable section

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b y z : Fin n} {r : ℕ}

/-! ## Real numbers -/

/-- A landing `s` below two places at depth `d` in the disc: near for both ends. -/
theorem sixGoalEndsNever_nearReal {A B u v d s W : ℝ} (hW : W = A + u + v + B) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h1 : d ^ 2 ≤ A * (W - A)) (h2 : d ^ 2 ≤ B * (W - B)) (h3 : s ^ 2 ≤ u * v) :
    (d + s) ^ 2 ≤ 3 * W * (A + u) ∧ (d + s) ^ 2 ≤ 3 * W * (B + v) := by
  have e : (d + s) ^ 2 ≤ 2 * d ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (d - s)]
  have a1 := mul_nonneg A0 A0
  have a2 := mul_nonneg B0 B0
  have a3 := mul_nonneg u0 v0
  have a4 := mul_nonneg u0 A0
  have a5 := mul_nonneg u0 B0
  have a6 := mul_nonneg v0 A0
  have a7 := mul_nonneg v0 B0
  have a8 := mul_nonneg A0 B0
  have a9 := mul_nonneg u0 u0
  have a10 := mul_nonneg v0 v0
  subst hW
  constructor <;> nlinarith

/-- The arithmetic and the geometric mean. -/
theorem sixGoalEndsNever_mean {x g h : ℝ} (g0 : 0 ≤ g) (h0 : 0 ≤ h) (e : x ^ 2 ≤ g * h) : 2 * x ≤ g + h := by
  by_contra c
  push Not at c
  nlinarith [sq_nonneg (g - h)]

/-- **A landing below two near places is in the disc over ends that are four times as far apart.** -/
theorem sixGoalEndsNever_insideReal {A B u v d s W X Y : ℝ} (hW : W = A + u + v + B) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h1 : d ^ 2 ≤ 3 * W * A) (h2 : d ^ 2 ≤ 3 * W * B)
    (h3 : s ^ 2 ≤ u * v) (hX : A + u ≤ X) (hY : B + v ≤ Y) (hXY : 4 * W ≤ X + Y) : (d + s) ^ 2 ≤ X * Y := by
  have W0 : 0 ≤ W := by linarith
  have key : ∀ {A u v : ℝ}, 0 ≤ A → 0 ≤ u → 0 ≤ v → d ^ 2 ≤ 3 * W * A → s ^ 2 ≤ u * v → (d + s) ^ 2 ≤ (3 * W + v) * (A + u) := fun {A u v} A0 u0 v0 h1 h3 => by
    have h := sixGoalEndsNever_mean (x := d * s) (g := 3 * W * u) (h := v * A) (by positivity) (by positivity) (by
      calc (d * s) ^ 2 = d ^ 2 * s ^ 2 := by ring
        _ ≤ (3 * W * A) * (u * v) := mul_le_mul h1 h3 (sq_nonneg _) (by positivity)
        _ = _ := by ring)
    nlinarith
  have k1 := key A0 u0 v0 h1 h3
  have k2 := key B0 v0 u0 h2 (by linarith [mul_comm u v])
  have p1 := mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 hY)
  have q0 : 0 ≤ A + u := by linarith
  have q1 : 0 ≤ B + v := by linarith
  rcases le_total (A + u) (B + v) with h | h
  · have p2 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hX)
    have p3 := mul_nonneg q0 (sub_nonneg.2 hXY)
    have p4 := mul_nonneg q0 B0
    have e : (3 * W + v) * (A + u) = (4 * W - (A + u)) * (A + u) - B * (A + u) := by rw [hW]; ring
    nlinarith
  · have p2 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hY)
    have p3 := mul_nonneg q1 (sub_nonneg.2 hXY)
    have p4 := mul_nonneg q1 A0
    have e : (3 * W + u) * (B + v) = (4 * W - (B + v)) * (B + v) - A * (B + v) := by rw [hW]; ring
    nlinarith

/-- A short sink of a robot in the disc is near for an end: `X` and `X'` are the distances to its column before and after it, `t` the depth after it. -/
theorem sixGoalEndsNever_sinkReal {X X' W d t : ℝ} (X0 : 0 ≤ X) (XW : X ≤ W) (t0 : 0 ≤ t) (h1 : d ^ 2 ≤ X * (W - X)) (h2 : t ≤ d + X / 3) (h3 : 2 * X ≤ 3 * X') : t ^ 2 ≤ 3 * W * X' := by
  have e1 : t ^ 2 ≤ (d + X / 3) ^ 2 := pow_le_pow_left₀ t0 h2 2
  have e2 : (d + X / 3) ^ 2 ≤ 2 * d ^ 2 + 2 * (X / 3) ^ 2 := by nlinarith [sq_nonneg (d - X / 3)]
  have e3 := mul_nonneg (X0.trans XW) (sub_nonneg.2 h3)
  nlinarith [mul_nonneg X0 X0, mul_nonneg X0 (sub_nonneg.2 XW)]

/-- **How often the ends can go out while one place stays outside.**  `X0`, `Y0` are its first distances to the two end columns, `X`, `Y` those later, `D` its depth. -/
theorem sixGoalEndsNever_farReal {X0 Y0 X Y D w : ℝ} (x0 : 0 < X0) (y0 : 0 < Y0) (hX : X0 ≤ X) (hY : Y0 ≤ Y) (hw : w ≤ X + Y) (out : X * Y < D ^ 2) : w * min X0 Y0 < 2 * D ^ 2 := by
  have m0 : 0 < min X0 Y0 := lt_min x0 y0
  have mX : min X0 Y0 ≤ X := (min_le_left _ _).trans hX
  have mY : min X0 Y0 ≤ Y := (min_le_right _ _).trans hY
  generalize min X0 Y0 = g at *
  have h := mul_le_mul_of_nonneg_right hw m0.le
  rcases le_total X Y with e | e
  · nlinarith [mul_nonneg (sub_nonneg.2 mX) (by linarith : 0 ≤ Y)]
  · nlinarith [mul_nonneg (sub_nonneg.2 mY) (by linarith : 0 ≤ X)]

/-! ## Places -/

section Places

variable {A B K L x A' B' : P}

/-- A place of the disc is between the columns. -/
theorem sixGoalEndsNever_cols (h : K 0 < L 0) (hx : InDisc K L x) : K 0 ≤ x 0 ∧ x 0 ≤ L 0 := by
  have e := (sq_nonneg _).trans ((inDisc_iff h).1 hx)
  constructor <;> by_contra c <;> push Not at c
  · nlinarith [mul_pos (sub_pos.2 c) (by linarith : 0 < L 0 - x 0)]
  · nlinarith [mul_pos (sub_pos.2 c) (by linarith : 0 < x 0 - K 0)]

/-- **A landing in the disc over two level places of the disc is near.** -/
theorem sixGoalEndsNever_near (hab : A 0 < B 0) (hk : InDisc A B K) (hl : InDisc A B L) (kl : K 0 < L 0) (lev : K 1 = L 1) (hx : InDisc K L x) : SixGoalEndsEpochsNear A B x := by
  obtain ⟨k0, -⟩ := sixGoalEndsNever_cols hab hk
  obtain ⟨-, l0⟩ := sixGoalEndsNever_cols hab hl
  obtain ⟨x0, x1⟩ := sixGoalEndsNever_cols kl hx
  rw [inDisc_iff hab] at hk hl
  rw [inDisc_iff kl] at hx
  rw [← lev] at hl
  obtain ⟨h1, h2⟩ := sixGoalEndsNever_nearReal (A := K 0 - A 0) (B := B 0 - L 0) (u := x 0 - K 0) (v := L 0 - x 0) (d := K 1 - A 1) (s := x 1 - K 1) (W := B 0 - A 0) (by ring) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith [show (K 0 - A 0) * (B 0 - A 0 - (K 0 - A 0)) = (K 0 - A 0) * (B 0 - K 0) by ring])
    (by linarith [show (B 0 - L 0) * (B 0 - A 0 - (B 0 - L 0)) = (L 0 - A 0) * (B 0 - L 0) by ring]) hx
  rw [show K 1 - A 1 + (x 1 - K 1) = x 1 - A 1 by ring] at h1 h2
  exact ⟨by linarith, by linarith, by rw [show x 0 - A 0 = K 0 - A 0 + (x 0 - K 0) by ring]; exact h1, by rw [show B 0 - x 0 = B 0 - L 0 + (L 0 - x 0) by ring]; exact h2⟩

/-- **A landing in the disc over two level near places is in the new disc after a way out.** -/
theorem sixGoalEndsNever_inside (hk : SixGoalEndsEpochsNear A B K) (hl : SixGoalEndsEpochsNear A B L) (kl : K 0 < L 0) (lev : K 1 = L 1) (hx : InDisc K L x)
    (hab : A 0 < B 0) (ha : A' 0 ≤ A 0) (hb : B 0 ≤ B' 0) (la : A' 1 = A 1) (W : 4 * (B 0 - A 0) ≤ B' 0 - A' 0) : InDisc A' B' x := by
  obtain ⟨x0, x1⟩ := sixGoalEndsNever_cols kl hx
  rw [inDisc_iff kl] at hx
  have h2 := hl.toB
  rw [← lev] at h2
  have h := sixGoalEndsNever_insideReal (A := K 0 - A 0) (B := B 0 - L 0) (u := x 0 - K 0) (v := L 0 - x 0) (d := K 1 - A 1) (s := x 1 - K 1) (W := B 0 - A 0) (X := x 0 - A' 0) (Y := B' 0 - x 0) (by ring)
    (by linarith [hk.left]) (by linarith [hl.right]) (by linarith) (by linarith) hk.toA h2 hx (by linarith) (by linarith) (by linarith)
  rw [inDisc_iff (by linarith), la]
  rwa [show K 1 - A 1 + (x 1 - K 1) = x 1 - A 1 by ring] at h

/-- The disc grows with the ends. -/
theorem sixGoalEndsNever_grow (hab : A 0 < B 0) (h : InDisc A B x) (ha : A' 0 ≤ A 0) (hb : B 0 ≤ B' 0) (la : A' 1 = A 1) : InDisc A' B' x := by
  obtain ⟨x0, x1⟩ := sixGoalEndsNever_cols hab h
  rw [inDisc_iff hab] at h
  rw [inDisc_iff (by linarith), la]
  exact h.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

end Places

/-! ## One round -/

/-- **A robot that sees neither end moves between two level robots `k`, `l` that are higher**, the ends of its view; here without the hypothesis of `sixGoalEndsEpochs_exitBlind` that it leaves the disc. -/
theorem sixGoalEndsNever_blind {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair (-1) p a b) (four : (fiveQuietInner a b).card ≤ 4)
    (hz : z ∈ fiveQuietInner a b) (na : ¬ SeesOpaque p z a) (nb : ¬ SeesOpaque p z b) (hm : step5 χ n m col τ s p z ≠ p z) :
    ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, p k 0 < p z 0 ∧ p z 0 < p l 0 ∧ p k 1 = p l 1 ∧ p z 1 < p k 1 ∧ step5 χ n m col τ s p z 1 < p k 1 ∧ (InDisc (p k) (p l) (step5 χ n m col τ s p z) ∨
      ((∃ v ∈ fiveQuietInner a b, p v 0 = p z 0 ∧ p v 1 < p z 1) ∧ SixGoalEndsEpochsSink p z k l (step5 χ n m col τ s p z))) := by
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have zl := fiveQuiet_low H hz
  obtain ⟨n1, n2⟩ := mid_not_outer H za zb
  obtain ⟨h, hh, hz1, ha1, B, sh⟩ := fiveQuiet_hider hp H (Or.inl zl) na
  obtain ⟨h', hh', hz2, hb2, B', sh'⟩ := fiveQuiet_hider hp H (Or.inl zl) nb
  have up : p h 0 < p z 0 ∧ p z 1 < p h 1 := by
    obtain ⟨t, t0, t1, e0, e1⟩ := B
    constructor <;> nlinarith
  have up' : p z 0 < p h' 0 ∧ p z 1 < p h' 1 := by
    obtain ⟨t, t0, t1, e0, e1⟩ := B'
    rw [H.lev] at e1
    constructor <;> nlinarith
  obtain ⟨k, l, V⟩ := sixGoalEndsEpochs_view (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 ⟨h, hz1, sh, up.1⟩ ⟨h', hz2, sh', up'.1⟩ ⟨h, hz1, sh, up.2⟩ hm
  have hk : k ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ V.sk), fun e => nb (e ▸ V.sk)⟩
  have hl : l ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ V.sl), fun e => nb (e ▸ V.sl)⟩
  have ck := V.ck
  have cl := V.cl
  have lev := V.lev
  have ne0 : ∀ {i j : Fin n}, p i 0 < p j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have ne1 : ∀ {i j : Fin n}, p i 1 < p j 1 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  rcases V.kind with e | ⟨g1, g2, g3⟩
  · exact (sixGoalCircle_five four hz hk hl hh hh' (ne0 ck).symm (ne0 cl) (ne1 up.2) (ne1 up'.2) (ne0 (ck.trans cl)) (ne1 (by rw [← e]; exact up.2)) (ne0 (ck.trans up'.1)) (ne0 (up.1.trans cl)).symm
      (ne1 (by rw [← lev, ← e]; exact up'.2)) (ne0 (up.1.trans up'.1))).elim
  refine ⟨k, hk, l, hl, ck, cl, lev, g1, g2, ?_⟩
  rcases g3 with g | ⟨v, vz, sv, v0, v1⟩ | ⟨v, w, sv, sw, v1, w1, v0, w0⟩
  · exact Or.inl g
  · exact (V.sink g1 ⟨v, vz, sv, v0, v1⟩).imp id fun S => ⟨⟨v, fiveQuiet_inner.2 ⟨fun e => na (e ▸ sv), fun e => nb (e ▸ sv)⟩, v0, v1⟩, S⟩
  · have hv : v ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ sv), fun e => nb (e ▸ sv)⟩
    have hw : w ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun e => na (e ▸ sw), fun e => nb (e ▸ sw)⟩
    exact (sixGoalCircle_five four hz hk hl hv hw (ne0 ck).symm (ne0 cl) (ne0 v0).symm (ne0 w0) (ne0 (ck.trans cl)) (ne1 (by rw [v1]; exact g1)).symm (ne0 (ck.trans w0)) (ne0 (v0.trans cl)).symm
      (ne1 (by rw [w1, ← lev]; exact g1)).symm (ne0 (v0.trans w0))).elim

/-- **Exactly one robot between the ends is outside the disc.** -/
def SixGoalEndsNeverOne (p : Config n) (a b : Fin n) : Prop := ∃ y ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p y) ∧ ∀ z ∈ fiveQuietInner a b, z ≠ y → InDisc (p a) (p b) (p z)

theorem SixGoalEndsNeverOne.eq (O : SixGoalEndsNeverOne p a b) (hy : y ∈ fiveQuietInner a b) (hz : z ∈ fiveQuietInner a b) (oy : ¬ InDisc (p a) (p b) (p y)) (oz : ¬ InDisc (p a) (p b) (p z)) : y = z := by
  obtain ⟨w, -, -, h⟩ := O
  exact (by_contra fun e => oy (h y hy e)).trans (by_contra fun e => oz (h z hz e)).symm

/-- **The landings of one round** if one robot is outside: near, or in the disc over two level robots that are higher. -/
theorem sixGoalEndsNever_land (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (O : SixGoalEndsNeverOne (c r) a b) (hz : z ∈ fiveQuietInner a b)
    (hm : c (r + 1) z ≠ c r z) : SixGoalEndsEpochsNear (c r a) (c r b) (c (r + 1) z) ∨ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c r k 0 < c r z 0 ∧ c r z 0 < c r l 0 ∧ c r k 1 = c r l 1 ∧ c r z 1 < c r k 1 ∧
      InDisc (c r k) (c r l) (c (r + 1) z) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hab := fiveQuiet_lt H
  by_cases so : SeesOpaque (c r) z a ∨ SeesOpaque (c r) z b
  · left
    rw [es] at hm ⊢
    exact sixGoalEndsEpochs_landing hχ (hr.inj r) hs H hz so hm
  obtain ⟨na, nb⟩ := not_or.1 so
  rw [es] at hm ⊢
  obtain ⟨k, hk, l, hl, h1, h2, h3, h4, h5, h | ⟨⟨v, hv, v0, v1⟩, S⟩⟩ := sixGoalEndsNever_blind hχ (hr.inj r) hs H four hz na nb hm
  · exact Or.inr ⟨k, hk, l, hl, h1, h2, h3, h4, h⟩
  left
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  have zl := fiveQuiet_low H hz
  have D : InDisc (c r a) (c r b) (c r z) := by
    by_contra oz
    refine absurd (O.eq hv hz (fun hd => oz ?_) oz) fun e => by rw [e] at v1; exact lt_irrefl _ v1
    rw [inDisc_iff hab, v0] at hd
    rw [inDisc_iff hab]
    nlinarith
  have kt := fiveQuiet_low H hk
  rw [inDisc_iff hab] at D
  generalize step5 χ n m col (σ r) s (c r) z = x at *
  have wa := S.wide a (by linarith)
  have wb := S.wide b (by linarith)
  have da := S.deep a (by linarith)
  have db := S.deep b (by linarith)
  rw [abs_of_neg (by linarith : c r a 0 - c r z 0 < 0)] at wa da
  rw [abs_of_pos (by linarith : 0 < c r b 0 - c r z 0)] at wb db
  have w1 := le_abs_self (x 0 - c r z 0)
  have w2 := neg_le_abs (x 0 - c r z 0)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have := sixGoalEndsNever_sinkReal (X := c r z 0 - c r a 0) (X' := x 0 - c r a 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r z 1) (t := c r a 1 - x 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
    rwa [show (c r a 1 - x 1) ^ 2 = (x 1 - c r a 1) ^ 2 by ring] at this
  · have := sixGoalEndsNever_sinkReal (X := c r b 0 - c r z 0) (X' := c r b 0 - x 0) (W := c r b 0 - c r a 0) (d := c r a 1 - c r z 1) (t := c r a 1 - x 1) (by linarith) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith)
    rwa [show (c r a 1 - x 1) ^ 2 = (x 1 - c r a 1) ^ 2 by ring] at this

/-- **The outside robot rests in a round if it is on one level with another robot between the ends and a third one is lower.**  It moves only if it sees neither end, and then two level robots are higher: that would be five. -/
theorem sixGoalEndsNever_rests (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) {l : Fin n} (hy : y ∈ fiveQuietInner a b) (hl : l ∈ fiveQuietInner a b)
    (hz : z ∈ fiveQuietInner a b) (yl : y ≠ l) (lev : c r y 1 = c r l 1) (low : c r z 1 < c r y 1) (out : ¬ InDisc (c r a) (c r b) (c r y)) : c (r + 1) y = c r y := by
  obtain ⟨s, hs, es⟩ := hr.step r
  obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 hy
  by_contra hm
  rw [es] at hm
  by_cases so : SeesOpaque (c r) y a ∨ SeesOpaque (c r) y b
  · have h := (pair_mid hχ (hr.inj r) H hs ya yb so).resolve_left hm
    exact out ((inDisc_iff (fiveQuiet_lt H)).2 h.2.2.1)
  obtain ⟨na, nb⟩ := not_or.1 so
  obtain ⟨k, hk, k', hk', h1, h2, h3, h4, -⟩ := sixGoalEndsNever_blind hχ (hr.inj r) hs H four hy na nb hm
  have ne1 : ∀ {i j : Fin n}, c r i 1 < c r j 1 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  exact sixGoalCircle_five four hy hl hz hk hk' yl (ne1 low).symm (ne1 h4) (ne1 (by linarith)) (ne1 (by linarith)).symm (ne1 (by linarith)) (ne1 (by linarith)) (ne1 (by linarith)) (ne1 (by linarith))
    fun e => by rw [e] at h1; linarith

/-- **An end that goes in ends the `Pair` of the same two robots**, if there is a robot between the ends. -/
theorem sixGoalEndsNever_depart (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (hy : y ∈ fiveQuietInner a b) : ¬ Departure (c r) (c (r + 1)) := fun hd => by
  obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 hy
  obtain ⟨s, hs, es⟩ := hr.step r
  have key : ∀ {o : ℝ} {e f : Fin n}, Pair o (c r) e f → Pair o (c (r + 1)) e f → y ≠ e → y ≠ f → o * c (r + 1) e 0 < o * c r e 0 → False := fun {o e f} P Q ye yf h => by
    obtain ⟨u, U⟩ := fiveAfterBoth_exists o (c r) ye yf
    rw [es] at h
    have h' := (fiveAfterBoth_outer hχ (hr.inj r) P hs h U).2 e U.ne.symm
    rw [← es] at h'
    rcases Q.he u U.ne with g | ⟨g, -⟩
    · linarith
    · rw [g] at h'; exact lt_irrefl _ h'
  rcases fiveDepartures_round hχ hr H hd with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · exact key H K ya yb h
  · exact key (Pair.swap H) (Pair.swap K) yb ya (by linarith)
  · exact key H K ya yb h

/-- **After a round every robot between the ends is near, or it is outside, has rested in the round and was not near before it.** -/
theorem sixGoalEndsNever_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (O : SixGoalEndsNeverOne (c r) a b)
    (O' : SixGoalEndsNeverOne (c (r + 1)) a b) (hz : z ∈ fiveQuietInner a b) : SixGoalEndsEpochsNear (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∨
      (c (r + 1) z = c r z ∧ ¬ SixGoalEndsEpochsNear (c r a) (c r b) (c r z) ∧ ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z)) := by
  obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  have hab := fiveQuiet_lt H
  have hab' := fiveQuiet_lt K
  by_cases D : InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z)
  · exact Or.inl (sixGoalEndsEpochs_nearOf hab' D)
  by_cases e : c (r + 1) z = c r z
  · by_cases N : SixGoalEndsEpochsNear (c r a) (c r b) (c r z)
    · left; rw [e]; exact sixGoalEndsEpochs_nearOut N h1 h2 l1
    · exact Or.inr ⟨e, N, D⟩
  left
  rcases sixGoalEndsNever_land hχ hr four H O hz e with N | ⟨k, hk, l, hl, k0, l0, lev, low, x⟩
  · exact sixGoalEndsEpochs_nearOut N h1 h2 l1
  have kl : k ≠ l := fun e => by rw [e] at k0; linarith
  -- each of the two is in the new disc at its old place
  have inn : ∀ i ∈ fiveQuietInner a b, ∀ j ∈ fiveQuietInner a b, i ≠ j → c r i 1 = c r j 1 → c r z 1 < c r i 1 → InDisc (c (r + 1) a) (c (r + 1) b) (c r i) := fun i hi j hj ij ll lo => by
    by_cases d : InDisc (c r a) (c r b) (c r i)
    · exact sixGoalEndsNever_grow hab d h1 h2 l1
    have rs := sixGoalEndsNever_rests hχ hr four H hi hj hz ij ll lo d
    by_contra o
    rw [← rs] at o
    have := O'.eq hi hz o D
    rw [this] at lo; exact lt_irrefl _ lo
  exact sixGoalEndsNever_near hab' (inn k hk l hl kl lev low) (inn l hl k hk kl.symm lev.symm (by linarith)) (k0.trans l0) lev x

/-- **If all are near, no end moves**: a way out would take all robots between the ends into the disc. -/
theorem sixGoalEndsNever_still (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (O : SixGoalEndsNeverOne (c r) a b)
    (O' : SixGoalEndsNeverOne (c (r + 1)) a b) (N : ∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) : ¬ SixGoalEndsMoveRound (c r) (c (r + 1)) := fun M => by
  obtain ⟨z, hz, D, -⟩ := O'
  obtain ⟨-, h1, h2, l1, W⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hz)
  have W := W M
  have hab := fiveQuiet_lt H
  by_cases e : c (r + 1) z = c r z
  · rw [e] at D
    exact D (sixGoalEndsEpochs_inside hab (N z hz) h1 h2 l1 W)
  rcases sixGoalEndsNever_land hχ hr four H O hz e with N' | ⟨k, hk, l, hl, k0, l0, lev, low, x⟩
  · exact D (sixGoalEndsEpochs_inside hab N' h1 h2 l1 W)
  · exact D (sixGoalEndsNever_inside (N k hk) (N l hl) (k0.trans l0) lev x hab h1 h2 l1 W)

/-! ## A stretch with exactly one robot outside -/

/-- The number of the start: the distance of the ends times the distance of `y` to the closer end column. -/
def sixGoalEndsNeverSize (p : Config n) (a b y : Fin n) : ℝ := (p b 0 - p a 0) * min (p y 0 - p a 0) (p b 0 - p y 0)

theorem sixGoalEndsNever_sizePos (H : Pair (-1) p a b) (hy : y ∈ fiveQuietInner a b) : 0 < sixGoalEndsNeverSize p a b y := by
  obtain ⟨h1, h2⟩ := fiveQuiet_strict H hy
  exact mul_pos (by linarith) (lt_min (by linarith) (by linarith))

/-- After `j` ways out from round `T` on: `y` has rested since `T` and is outside, and the ends are at least `4 ^ j` times as far apart; or all robots between the ends are near, and `4 ^ j` is bounded by the numbers of the start. -/
def SixGoalEndsNeverPhase (c : ℕ → Config n) (a b y : Fin n) (T j r : ℕ) : Prop :=
  (c r y = c T y ∧ ¬ InDisc (c r a) (c r b) (c r y) ∧ c r a 0 ≤ c T a 0 ∧ c T b 0 ≤ c r b 0 ∧ c r a 1 = c T a 1 ∧ 4 ^ j * (c T b 0 - c T a 0) ≤ c r b 0 - c r a 0) ∨
    ((∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) ∧ 4 ^ j * sixGoalEndsNeverSize (c T) a b y < 8 * (c T y 1 - c T a 1) ^ 2)

/-- An outside robot that has rested bounds the number of ways out. -/
theorem sixGoalEndsNever_far {T j : ℕ} (H : Pair (-1) (c T) a b) (K : Pair (-1) (c r) a b) (hy : y ∈ fiveQuietInner a b) (e : c r y = c T y) (o : ¬ InDisc (c r a) (c r b) (c r y)) (h1 : c r a 0 ≤ c T a 0)
    (h2 : c T b 0 ≤ c r b 0) (l : c r a 1 = c T a 1) (W : 4 ^ j * (c T b 0 - c T a 0) ≤ c r b 0 - c r a 0) : 4 ^ j * sixGoalEndsNeverSize (c T) a b y < 2 * (c T y 1 - c T a 1) ^ 2 := by
  obtain ⟨y0, y1⟩ := fiveQuiet_strict H hy
  rw [inDisc_iff (fiveQuiet_lt K), not_le, e, l] at o
  have := sixGoalEndsNever_farReal (X0 := c T y 0 - c T a 0) (Y0 := c T b 0 - c T y 0) (X := c T y 0 - c r a 0) (Y := c r b 0 - c T y 0) (w := 4 ^ j * (c T b 0 - c T a 0)) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) o
  unfold sixGoalEndsNeverSize
  rwa [← mul_assoc]

/-- **One round of the stretch**: the phase stays, and a round in which an end moves counts one more. -/
theorem SixGoalEndsNeverPhase.next {T j : ℕ} (S : SixGoalEndsNeverPhase c a b y T j r) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hy : y ∈ fiveQuietInner a b)
    (HT : Pair (-1) (c T) a b) (H : Pair (-1) (c r) a b) (K : Pair (-1) (c (r + 1)) a b) (O : SixGoalEndsNeverOne (c r) a b) (O' : SixGoalEndsNeverOne (c (r + 1)) a b) :
    SixGoalEndsNeverPhase c a b y T j (r + 1) ∧ (SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsNeverPhase c a b y T (j + 1) (r + 1)) := by
  obtain ⟨-, h1, h2, l1, W⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hy)
  have nx := fun z hz => sixGoalEndsNever_next hχ hr four H K O O' (z := z) hz
  rcases S with ⟨e, o, g1, g2, l, G⟩ | ⟨N, G⟩
  · have far := sixGoalEndsNever_far HT H hy e o g1 g2 l G
    have p0 : 0 ≤ (c T y 1 - c T a 1) ^ 2 := sq_nonneg _
    by_cases all : ∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c (r + 1) a) (c (r + 1) b) (c (r + 1) z)
    · exact ⟨Or.inr ⟨all, by linarith⟩, fun _ => Or.inr ⟨all, by rw [pow_succ]; linarith⟩⟩
    push Not at all
    obtain ⟨z, hz, nz⟩ := all
    obtain ⟨ez, nn, oz⟩ := (nx z hz).resolve_left nz
    have zy : z = y := O.eq hz hy (fun d => nn (sixGoalEndsEpochs_nearOf (fiveQuiet_lt H) d)) o
    subst zy
    refine ⟨Or.inl ⟨ez.trans e, oz, h1.trans g1, g2.trans h2, l1.trans l, by linarith⟩, fun M => Or.inl ⟨ez.trans e, oz, h1.trans g1, g2.trans h2, l1.trans l, ?_⟩⟩
    have := W M
    rw [pow_succ]; linarith
  · refine ⟨Or.inr ⟨fun z hz => (nx z hz).resolve_right fun h => h.2.1 (N z hz), G⟩, fun M => absurd M (sixGoalEndsNever_still hχ hr four H K O O' N)⟩

/-- The phase over several rounds. -/
theorem SixGoalEndsNeverPhase.later {T V j : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card ≤ 4) (hy : y ∈ fiveQuietInner a b)
    (HT : Pair (-1) (c T) a b) (P : ∀ r, T ≤ r → r ≤ V → Pair (-1) (c r) a b ∧ SixGoalEndsNeverOne (c r) a b) {u v : ℕ} (Tu : T ≤ u) (uv : u ≤ v) (vV : v ≤ V) (S : SixGoalEndsNeverPhase c a b y T j u) :
    SixGoalEndsNeverPhase c a b y T j v := by
  induction v, uv using Nat.le_induction with
  | base => exact S
  | succ v uv ih =>
    obtain ⟨H, O⟩ := P v (by omega) (by omega)
    obtain ⟨K, O'⟩ := P (v + 1) (by omega) vV
    exact ((ih (by omega)).next hχ hr four hy HT H K O O').1

/-- `Goal3` has nobody outside the disc over the ends of a `Pair`. -/
theorem sixGoalEndsNever_notGoal (H : Pair (-1) p a b) (hy : y ∈ fiveQuietInner a b) (out : ¬ InDisc (p a) (p b) (p y)) : ¬ Goal3 n m col p := by
  obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 hy
  have ab := H.ne
  have hab := fiveQuiet_lt H
  have no : ∀ a' b', ¬ InnerPoint.Diam p a' b' := fun a' b' D => by
    have le := fiveQuiet_top H
    have ina : a = a' ∨ a = b' := by
      by_contra h; push Not at h
      linarith [(D.below a h.1 h.2).1, le a']
    have inb : b = a' ∨ b = b' := by
      by_contra h; push Not at h
      linarith [(D.below b h.1 h.2).1, le a', H.lev]
    have lt := D.left
    rcases ina with rfl | rfl <;> rcases inb with h1 | h1
    · exact ab h1
    · subst h1; exact out (D.below y ya yb).2
    · rw [← h1] at lt; linarith
    · exact ab h1
  rintro (⟨a, b, D, -⟩ | ⟨-, a, b, D, -⟩) <;> exact no a b D

end

noncomputable section Six

open Classical

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {p : Config 6} {a b y : Fin 6} {T : ℕ}

/-- Six robots have four between the ends. -/
theorem sixGoalEndsNever_card (ab : a ≠ b) : (fiveQuietInner a b).card = 4 := by
  have h : fiveQuietInner a b = (Finset.univ.erase a).erase b := by
    ext j; simp only [fiveQuietInner, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact and_comm
  rw [h, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ab.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- **Exactly three robots in the disc**, of six, is exactly one outside. -/
theorem sixGoalEndsNever_three_iff (ab : a ≠ b) : (sixGoalEndsExitIn p a b).card = 3 ↔ SixGoalEndsNeverOne p a b := by
  have h := Finset.card_filter_add_card_filter_not (s := fiveQuietInner a b) fun z => InDisc (p a) (p b) (p z)
  rw [sixGoalEndsNever_card ab] at h
  change (sixGoalEndsExitIn p a b).card + _ = 4 at h
  have key : ((fiveQuietInner a b).filter fun z => ¬ InDisc (p a) (p b) (p z)).card = 1 ↔ SixGoalEndsNeverOne p a b := by
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨y, e⟩
      have h1 := Finset.mem_filter.1 (e ▸ Finset.mem_singleton_self y)
      exact ⟨y, h1.1, h1.2, fun z hz zy => by_contra fun o => zy (Finset.mem_singleton.1 (e ▸ Finset.mem_filter.2 ⟨hz, o⟩))⟩
    · rintro ⟨y, hy, o, all⟩
      refine ⟨y, Finset.ext fun z => ⟨fun hz => Finset.mem_singleton.2 (by_contra fun zy => (Finset.mem_filter.1 hz).2 (all z (Finset.mem_filter.1 hz).1 zy)), fun hz => ?_⟩⟩
      rw [Finset.mem_singleton.1 hz]; exact Finset.mem_filter.2 ⟨hy, o⟩
  rw [← key]; omega

/-- **(3) and (4) for the starts with exactly three robots in the disc.**  Let `y` be the robot outside, `D` its depth, `W` the distance of the ends, `δ` the distance of `y` to the closer end column, all at the start, and `2 D² ≤ 4 ^ J W δ`.
Then within `(J + 1) * 5681074258` epochs there is a round in which `a`, `b` are not the ends of a `Pair` or not exactly three robots are in the disc.  For every choice and every fair schedule. -/
theorem sixGoalEndsNever_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c T) a b) (hy : y ∈ fiveQuietInner a b) (out : ¬ InDisc (c T a) (c T b) (c T y)) {J V : ℕ}
    (hJ : 2 * (c T y 1 - c T a 1) ^ 2 ≤ 4 ^ J * sixGoalEndsNeverSize (c T) a b y) (hV : EpochsBetween σ ((J + 1) * 5681074258) T V) :
    ∃ r, T ≤ r ∧ r ≤ V ∧ ¬ (Pair (-1) (c r) a b ∧ (sixGoalEndsExitIn (c r) a b).card = 3) := by
  by_contra hno
  push Not at hno
  have ab : a ≠ b := H.ne.symm
  have four := (sixGoalEndsNever_card ab).le
  obtain ⟨t, t0, tN, E⟩ := epochs_of_between hV
  obtain ⟨L, hL⟩ : ∃ L, L = 5681074258 := ⟨_, rfl⟩
  rw [← hL] at hV tN E
  have hE : ∀ i, i < (J + 1) * L → RoundEpoch σ (t i) (t (i + 1)) := fun i hi => (E i hi).1
  have P : ∀ r, T ≤ r → r ≤ V → Pair (-1) (c r) a b ∧ SixGoalEndsNeverOne (c r) a b := fun r h1 h2 => ⟨(hno r h1 h2).1, (sixGoalEndsNever_three_iff ab).1 (hno r h1 h2).2⟩
  have main : ∀ i, i ≤ J + 1 → SixGoalEndsNeverPhase c a b y T i (t (i * L)) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.zero_mul, t0]; exact Or.inl ⟨rfl, out, le_rfl, le_rfl, rfl, by rw [pow_zero, one_mul]⟩
    | succ i ih =>
      intro hi
      have hi' : i * L + L ≤ (J + 1) * L := by
        have := Nat.mul_le_mul_right L hi
        rwa [Nat.succ_mul] at this
      have m1 : T ≤ t (i * L) := t0 ▸ E.mono (Nat.zero_le _) (by omega)
      have m2 : t (i * L + L) ≤ V := (E.mono hi' le_rfl).trans tN
      have B := sixGoalEndsMove_busy hχ hr hE (j := i * L) (by rw [← hL]; exact hi')
      rw [← hL] at B
      rw [Nat.succ_mul]
      rcases B with ⟨r, r1, r2, G⟩ | ⟨r, r1, r2, M⟩
      · obtain ⟨Q, w, hw, ow, -⟩ := P r (m1.trans r1) (r2.trans m2)
        exact absurd G (sixGoalEndsNever_notGoal Q hw ow)
      · have S := SixGoalEndsNeverPhase.later hχ hr four hy H P m1 r1 (by omega) (ih (by omega))
        obtain ⟨Q, O⟩ := P r (by omega) (by omega)
        obtain ⟨Q', O'⟩ := P (r + 1) (by omega) (by omega)
        exact SixGoalEndsNeverPhase.later hχ hr four hy H P (by omega) (by omega : r + 1 ≤ _) m2 ((S.next hχ hr four hy H Q Q' O O').2 M)
  have h1 : T ≤ t ((J + 1) * L) := t0 ▸ E.mono (Nat.zero_le _) le_rfl
  have p0 := sixGoalEndsNever_sizePos H hy
  have q0 : 0 < (4 : ℝ) ^ J * sixGoalEndsNeverSize (c T) a b y := by positivity
  rcases main (J + 1) le_rfl with ⟨e, o, g1, g2, l, G⟩ | ⟨-, G⟩
  · have := sixGoalEndsNever_far H (P _ h1 tN).1 hy e o g1 g2 l G
    rw [pow_succ] at this; linarith
  · rw [pow_succ] at G; linarith

/-- **A power of four over the numbers of the start.** -/
theorem sixGoalEndsNever_power {D g : ℝ} (g0 : 0 < g) : ∃ J : ℕ, D ≤ 4 ^ J * g := by
  obtain ⟨J, h⟩ := pow_unbounded_of_one_lt (D / g) (by norm_num : (1 : ℝ) < 4)
  exact ⟨J, ((div_lt_iff₀ g0).1 h).le⟩

/-- **No fair run of six robots has the same two level ends and exactly three robots in the disc for ever**, for every choice: from every round on there is a later round in which this fails. -/
theorem sixGoalEndsNever_threeEnds (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (a b : Fin 6) (T : ℕ) : ∃ r, T ≤ r ∧ ¬ (Pair (-1) (c r) a b ∧ (sixGoalEndsExitIn (c r) a b).card = 3) := by
  by_cases h : Pair (-1) (c T) a b ∧ (sixGoalEndsExitIn (c T) a b).card = 3
  swap
  · exact ⟨T, le_rfl, h⟩
  obtain ⟨H, h3⟩ := h
  obtain ⟨y, hy, out, -⟩ := (sixGoalEndsNever_three_iff H.ne.symm).1 h3
  obtain ⟨J, hJ⟩ := sixGoalEndsNever_power (D := 2 * (c T y 1 - c T a 1) ^ 2) (sixGoalEndsNever_sizePos H hy)
  obtain ⟨V, hV⟩ := exists_epochsBetween hr.ssync.2 ((J + 1) * 5681074258) T
  obtain ⟨r, h1, -, h2⟩ := sixGoalEndsNever_three hχ hr H hy out hJ hV
  exact ⟨r, h1, h2⟩

/-! ## Any number of robots in the disc, nobody goes in and nobody lands outside -/

/-- Who is outside has rested since the start, while no end goes in and nobody lands outside. -/
theorem sixGoalEndsNever_restsAll {V : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c T) a b) (D : ∀ r, T ≤ r → r < V → ¬ Departure (c r) (c (r + 1))) (L : SixGoalEndsExitNoExit c a b T V) :
    ∀ r, T ≤ r → r ≤ V → ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c r a) (c r b) (c r z) → c r z = c T z := by
  intro r Tr
  induction r, Tr using Nat.le_induction with
  | base => exact fun _ _ _ _ => rfl
  | succ r Tr ih =>
    intro rV z hz o
    have e : c (r + 1) z = c r z := by_contra fun h => o (L r Tr rV z hz h)
    have P := (sixGoalEndsExit_grow hχ hr H D L r Tr (by omega)).1
    obtain ⟨-, h1, h2, l1, -⟩ := sixGoalEndsEpochs_ends hχ hr P (D r Tr rV)
    refine e.trans (ih (by omega) z hz fun d => o ?_)
    rw [e]; exact sixGoalEndsNever_grow (fiveQuiet_lt P) d h1 h2 l1

/-- **(4) for the runs in which no end goes in and nobody lands outside the disc**, however many robots are in the disc: `Goal3` within `(J + 1) * 5681074258` epochs, if `2 D² ≤ 4 ^ J W δ` for the depth `D` and the distance `δ` to the closer
end column of every robot that is outside at the start. -/
theorem sixGoalEndsNever_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c T) a b) {J V : ℕ}
    (hJ : ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c T a) (c T b) (c T z) → 2 * (c T z 1 - c T a 1) ^ 2 ≤ 4 ^ J * sixGoalEndsNeverSize (c T) a b z) (hV : EpochsBetween σ ((J + 1) * 5681074258) T V)
    (D : ∀ r, T ≤ r → r < V → ¬ Departure (c r) (c (r + 1))) (L : SixGoalEndsExitNoExit c a b T V) : ∃ r, T ≤ r ∧ r ≤ V ∧ Goal3 6 m col (c r) := by
  by_contra hno
  push Not at hno
  obtain ⟨t, t0, tN, E⟩ := epochs_of_between hV
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 5681074258 := ⟨_, rfl⟩
  rw [← hQ] at hV tN E
  have hE : ∀ i, i < (J + 1) * Q → RoundEpoch σ (t i) (t (i + 1)) := fun i hi => (E i hi).1
  have G := sixGoalEndsExit_grow hχ hr H D L
  have wide : ∀ u v, T ≤ u → u ≤ v → v ≤ V → c u b 0 - c u a 0 ≤ c v b 0 - c v a 0 := fun u v Tu uv vV => by
    have := sixGoalEndsExit_grow hχ hr (G u Tu (by omega)).1 (fun r h1 h2 => D r (Tu.trans h1) h2) (fun r h1 h2 => L r (Tu.trans h1) h2) v uv vV
    linarith [this.2.1, this.2.2.1]
  have move : ∀ i, i ≤ J → ∃ r, t (i * Q) ≤ r ∧ r < t (i * Q + Q) ∧ t (i * Q + Q) ≤ V ∧ T ≤ t (i * Q) ∧ SixGoalEndsMoveRound (c r) (c (r + 1)) := fun i hi => by
    have hi' : i * Q + Q ≤ (J + 1) * Q := by
      have := Nat.mul_le_mul_right Q (Nat.succ_le_succ hi)
      rwa [Nat.succ_mul] at this
    have m1 : T ≤ t (i * Q) := t0 ▸ E.mono (Nat.zero_le _) (by omega)
    have m2 : t (i * Q + Q) ≤ V := (E.mono hi' le_rfl).trans tN
    have B := sixGoalEndsMove_busy hχ hr hE (j := i * Q) (by rw [← hQ]; exact hi')
    rw [← hQ] at B
    rcases B with ⟨r, r1, r2, g⟩ | ⟨r, r1, r2, M⟩
    · exact absurd g (hno r (m1.trans r1) (r2.trans m2))
    · exact ⟨r, r1, r2, m2, m1, M⟩
  have main : ∀ i, i ≤ J → 4 ^ i * (c T b 0 - c T a 0) ≤ c (t (i * Q)) b 0 - c (t (i * Q)) a 0 := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.zero_mul, t0, pow_zero, one_mul]
    | succ i ih =>
      intro hi
      obtain ⟨r, r1, r2, r3, r4, M⟩ := move i (by omega)
      have w1 := wide _ r r4 r1 (by omega)
      have w2 := (sixGoalEndsEpochs_ends hχ hr (G r (by omega) (by omega)).1 (D r (by omega) (by omega))).2.2.2.2 M
      have w3 := wide (r + 1) _ (by omega) r2 r3
      have := ih (by omega)
      rw [Nat.succ_mul, pow_succ]; linarith
  obtain ⟨r, r1, r2, r3, r4, M⟩ := move J le_rfl
  obtain ⟨P, g1, g2, l, inn⟩ := G r (by omega) (by omega)
  obtain ⟨z, hz, o⟩ := sixGoalEndsEpochs_needOut hχ hr P (D r (by omega) (by omega)) M
  have e := sixGoalEndsNever_restsAll hχ hr H D L r (by omega) (by omega) z hz o
  have oT : ¬ InDisc (c T a) (c T b) (c T z) := fun d => o (Finset.mem_filter.1 (inn (Finset.mem_filter.2 ⟨hz, d⟩))).2
  have := sixGoalEndsNever_far H P hz e o g1 g2 l ((main J le_rfl).trans (wide _ r r4 r1 (by omega)))
  linarith [hJ z hz oT]

/-- **What a fair run of six robots that never reaches `Goal3` has to do**, for every choice and every start: from every round on there is a later one in which an end goes in, or in which a robot between two level ends lands outside the disc over them. -/
theorem sixGoalEndsNever_forever (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, ¬ Goal3 6 m col (c r)) (T : ℕ) : ∃ r, T ≤ r ∧ (Departure (c r) (c (r + 1)) ∨
    ∃ a b z, Pair (-1) (c r) a b ∧ Pair (-1) (c (r + 1)) a b ∧ z ∈ fiveQuietInner a b ∧ c (r + 1) z ≠ c r z ∧ ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z)) := by
  by_contra hno
  push Not at hno
  obtain ⟨S, hS⟩ := exists_epochsBetween hr.ssync.2 109 T
  obtain ⟨u, Tu, -, o, e, f, H⟩ := sixGoalPair_all hχ m col σ c hr T S trivial hS
  obtain ⟨a, b, H⟩ : ∃ a b, Pair (-1) (c u) a b := by
    rcases H.ho with rfl | rfl
    · exact ⟨f, e, Pair.swap H⟩
    · exact ⟨e, f, H⟩
  have D : ∀ r, u ≤ r → ¬ Departure (c r) (c (r + 1)) := fun r h => (hno r (Tu.trans h)).1
  have P : ∀ r, u ≤ r → Pair (-1) (c r) a b := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact H
    | succ r h ih => exact (sixGoalEndsEpochs_ends hχ hr ih (D r h)).1
  choose! J hJ using fun z (hz : z ∈ fiveQuietInner a b) => sixGoalEndsNever_power (D := 2 * (c u z 1 - c u a 1) ^ 2) (sixGoalEndsNever_sizePos H hz)
  obtain ⟨V, hV⟩ := exists_epochsBetween hr.ssync.2 (((fiveQuietInner a b).sup J + 1) * 5681074258) u
  obtain ⟨r, -, -, g⟩ := sixGoalEndsNever_goal hχ hr H (fun z hz _ => (hJ z hz).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hz)) (sixGoalEndsNever_sizePos H hz).le)) hV
    (fun r h _ => D r h) fun r h _ z hz mv => by_contra fun o => o ((hno r (Tu.trans h)).2 a b z (P r h) (P (r + 1) (by omega)) hz mv)
  exact never r g

end Six

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsNever
