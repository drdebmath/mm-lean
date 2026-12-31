module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingShared

/-!
# Six robots with the same two ends: a late way out of one end when exactly two robots share the column next to the end that moved, and the end sees three robots

Hub task #7991 (continues #7960, `Opaque/SixGoalEndsMovingShared.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).
No survey row is booked.

**PARTIAL: a strict reduction.**  The file before leaves `SixGoalEndsMovingSharedLeft` open: exactly ONE end moves in a late way out, and in the column next to it there are three or four robots, or exactly two and the distance of the ends grows by less than the factor 64/9.
* **Exactly two robots there: SOLVED for the factor 52/9 or more, for every choice** (`_goal`).  An end that sees three or four of the robots between the ends BEFORE it moves always reaches this factor (`_grow`), so there no hypothesis on the factor is left.
* **OPEN with exactly two robots**: only rounds that start in a state in which the end that moves sees at most two of the four, and if it sees two, both are less deep than 7/36 of the distance of the ends (`_few`).  This is `SixGoalEndsMovingThreeFew`, a condition on ONE state.
* **OPEN: three or four robots in the column** (item (2) of the task).  Nothing about them is proved here.

The new residual is `SixGoalEndsMovingThreeLeft`.  It lies in the old one (`_smaller`), and strictly: an admitted run has a round in the old one and not in the new one, with `Goal3` neither before nor after it (`_occurs`).  It is still a condition on a round (two successive configurations).

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  "Near": `SixGoalEndsEpochsNear`.  "Low landing": `SixGoalEndsReturnLow`.  "Loose": strictly inside the disc.  "Blind": sees neither end.
"Outermost next to `f`": no robot between the ends has a column nearer to `f`.  Below `e` is the end that rests, `f` the one that moved, `o` the side of `e`; so each statement holds for both ends.  A "clean round" is `SixGoalInsideMovesClean`; "short rounds" are `SixGoalEndsLateHist`.  "The start" is `SixGoalEndsMovingThreeStart` in round `u`, "the state" is `SixGoalEndsMovingThreeAt`.
`W` is the distance of the ends before the way out, `W'` after it, `K` the distance of a robot to the column of `e`.

## Status

Every theorem about a run has the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (`_grow` only the second); those about one clean round get the first from it.  They are not repeated.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after ONE late way out of one end, exactly two robots sharing the column next to it, factor 52/9** | `sixGoalEndsMovingThree_goal` | PROVED for six robots.  Hypotheses: `Pair (-1)` with the same `a`, `b` in every round from `s` on; all four near before round `s`; no low landing in round `s`; exactly one end moves in it (`SixGoalEndsLateOneEnd`); `SixGoalEndsMovingThreeFar` for this round |
| the same, or the round is in the new residual | `sixGoalEndsMovingThree_reduce` | PROVED for six robots.  The hypotheses of `_goal` without the last one |
| **an end that sees three robots between the ends, or two and one of them as deep as 7/36 of the distance, goes out by the factor 52/9 or more** | `sixGoalEndsMovingThree_grow` | PROVED.  `Pair o` before round `s`; the other end rests; the end goes out; not `SixGoalEndsMovingThreeFew` before the round |
| with exactly two robots in the column the new residual starts in the state `SixGoalEndsMovingThreeFew` of the end that moves | `sixGoalEndsMovingThree_few` | PROVED for six robots.  `Pair (-1)` before and after round `s`; `SixGoalEndsMovingThreeLeft`; `SixGoalEndsMovingThreeTwo` |
| what every late way out looks like without `Goal3`: BOTH ends move, or the new residual | `sixGoalEndsMovingThree_both`; with the state before it `_open` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; never `Goal3` from `T` on |
| `Goal3` from round `T` on | `sixGoalEndsMovingThree_three` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; from `T` on no round moves both ends and none is in `SixGoalEndsMovingThreeLeft` |
| the new residual lies in the old one; the old condition implies the new one | `sixGoalEndsMovingThree_smaller`, `_wider` | PROVED.  Hypotheses: `SixGoalEndsMovingThreeLeft`; `Pair (-1)` and `SixGoalEndsMovingSharedFar` |
| it is strictly smaller | `sixGoalEndsMovingThree_occurs` (with `_cfg`) | PROVED for every choice, an example: one colour, a fair run, the first round, the distance grows from 100 to a value from 600 to 709.  All hypotheses of `_goal` on this round hold in it.  That the `Pair` stays for ever is NOT claimed |
| how far an end goes out, from below and from above | `sixGoalEndsMovingThree_rule`, `_far` | PROVED.  Distinct robots, `Pair o` before the round; the end sees the robots of a set `A` and `v`, all between the ends; no robot is deeper than `δ`; the end goes out |
| the start, from the way out | `sixGoalEndsMovingThree_start`, `_begin` | PROVED.  `_start`: `Pair o` before and after round `s`; `e` rests; the factor 52/9; all near before; each robot is near after it or in the disc over two level robots; exactly `i`, `j` share the outermost column next to `f` after it.  `_begin`: four robots between the ends; `Pair (-1)` before and after; all near before; no low landing; exactly one end moves; `SixGoalEndsMovingThreeFar` |
| at the start all are strictly inside, and the state holds | `SixGoalEndsMovingThreeStart.off`, `.at` | PROVED.  The start, `Pair o` |
| a robot alone outermost next to `f` is weakly outermost | `SixGoalEndsMovingThreeAlone.le` | PROVED.  `SixGoalEndsMovingThreeAlone` |
| all columns stay within `52 W / 27`, so in the third next to `e`; a loose robot alone outermost within `16 W / 9` | `SixGoalEndsMovingThreeStart.edge`, `.wide`, `.third`, `.loose` | PROVED.  The start, the state |
| at most two robots share the outermost column next to `f`; two of them move in one round only right from the start | `SixGoalEndsMovingThreeAt.two`, `.pair` | PROVED.  The start, the state; `.pair` also a clean round |
| `j` and a robot of its column do not both move in the last round with a move | `SixGoalEndsMovingThreeAt.joint` | PROVED.  The start, the state, a clean round; `i`, `j`, `y`, `z` are the robots between the ends; after it `z` is further from `e` than `i`, `j` is not on the circle, `z` is lower than `j`, `j` between `z` and `f`, `y` between `z` and `e`; `j` outermost before it |
| **the robot on the circle that `g` has gone past rests** | `SixGoalEndsMovingThreePast.rests` | PROVED.  `SixGoalEndsMovingThreePast`, a clean round |
| the state goes on for a round | `SixGoalEndsMovingThreeAt.next` | PROVED.  The start, the state, a clean round |
| the bound next to the end that rests stays | `SixGoalEndsMovingThreeStart.bound` | PROVED.  The start in round `u`; the state and short rounds from `u` to `r`; the robot is weakly outermost next to `e` and not on the circle |
| nobody leaves the disc in one round | `sixGoalEndsMovingThree_noExit` | PROVED.  Four robots between the ends; the start in round `u`; the state from `u` to `r`; `Pair o` after round `r`; short rounds up to `r` or `SixGoalInsideMovesDead`; the end `e` rests in round `r` |
| nobody leaves the disc, round after round, and the state of the rounds | `sixGoalEndsMovingThree_stay` | PROVED.  Four robots between the ends; the start in round `u`; `Pair o` and not `Goal3` in all rounds from `u` on |
| the inequality for two robots that move at once | `sixGoalEndsMovingThree_lineReal` | PROVED.  The inequalities of the statement |

## The proof

The frame is that of `SixGoalEndsMovingShared.lean`; `.bound`, `_noExit`, `_stay`, `_start`, `_begin`, `_goal`, `_reduce`, `_both`, `_three` follow its text, `_rule` and `_far` that of its `_rule` and `_deep`, and `_step`, `_last` are used from there.  New is the bound on the column next to `f`.
* **Before**, three steps outwards of less than a third were counted: `64 W / 27`, a third of `64 W / 9`.
* **Now**: both robots go to one column in one round only once, and then the lower one, `x`, is on the circle, `K ≤ 4 W / 3`.  The other one, `g`, goes past it, `K ≤ 16 W / 9`.  `g` saw `x`, so it does not land on the line from `x` to `f`.  A blind robot needs a loose robot on its line to `f`; only `g` is beyond `x`; so `x` sees an end, and on the circle it rests (`.rests`).
  The next step of `g` is less than a third of its distance to the column of `x`, and it ends on the circle: `K ≤ 13/9 · 4 W / 3 = 52 W / 27`.  This is a third of `52 W / 9`.
* **The landing of a blind robot** over two level robots stays in the disc if the outer one is loose, since `4 W + 16 W / 9 = 52 W / 9`.  If the outer one is on the circle, the inner one is level with it and nearer to `e`, so not in the disc.
* **Two robots that move at once** in the last round: `_lineReal` now also uses that the depth right after the way out is at most `√2 W`.

## What is not covered

* **Three or four robots in the outermost column next to the end that moved** (item (2)).  Neither excluded nor shown to happen.  The argument above does not carry over as it stands: with two robots beyond `x`, one of them can be on the line from `x` to `f`, so `x` may be blind and move.
* **Exactly two robots there and a factor below 52/9.**  By `_few` the end that moves then sees at most two of the four, and two only if both are less deep than 7/36 of the distance.  Neither excluded nor shown to happen.
* **Item (3)**: whether a run has the same `Pair` for ever.  It is a hypothesis of `_goal`, `_reduce`, `_both`, `_open`, `_three`.
* **Late ways out in which BOTH ends move.**  Nothing about them is proved here.
* Rounds with a low landing: `_goal` asks that the round of the way out has none.
* Runs in which less than three of the four are in the disc again and again (for `_both`, `_open` and `_three`).
* A bound on the number of epochs until `Goal3`.
* Ways in, changing ends, and starts without a `Pair`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Other numbers of robots: `_goal`, `_reduce`, `_few`, `_both`, `_open`, `_three` are for six.
* The algorithm as printed.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.

-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingThree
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

noncomputable section

open Classical

/-! ## Real numbers -/

/-- `Z` is on the circle over `0` and `W'`, a place at the distance `L ≤ 4 C / 3` is on its line to the end `W'`, at the depth `D`: impossible if `D² ≤ 4 W C`, `D² ≤ 2 W²`, `C ≤ W`, `C ≤ Z` and `W'` is at least `52 W / 9`. -/
theorem sixGoalEndsMovingThree_lineReal {W W' C Z L D h t : ℝ} (W0 : 0 < W) (far : 52 * W ≤ 9 * W') (C0 : 0 < C) (CW : C ≤ W) (CZ : C ≤ Z) (hL : 3 * L ≤ 4 * C) (e0 : W' - L = (1 - t) * (W' - Z)) (e1 : D = (1 - t) * h)
    (hc : h ^ 2 = Z * (W' - Z)) (hD : D ^ 2 ≤ 4 * W * C) (hD2 : D ^ 2 ≤ 2 * W * W) : False := by
  have k : D ^ 2 * (W' - Z) = Z * (W' - L) ^ 2 := by rw [e1, e0]; linear_combination (1 - t) ^ 2 * (W' - Z) * hc
  have W1 : 0 < W' := by linarith
  have a1 : C * (W' - L) ^ 2 ≤ D ^ 2 * W' := by
    have b1 : C * (W' - L) ^ 2 ≤ Z * (W' - L) ^ 2 := mul_le_mul_of_nonneg_right CZ (sq_nonneg _)
    nlinarith [mul_nonneg (sq_nonneg D) (C0.le.trans CZ)]
  have a3 : (W' - 4 * C / 3) ^ 2 ≤ (W' - L) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a4 : C * (W' - 4 * C / 3) ^ 2 ≤ D ^ 2 * W' := (mul_le_mul_of_nonneg_left a3 C0.le).trans a1
  have a5 : W' * (W' - 8 * C / 3) ≤ (W' - 4 * C / 3) ^ 2 := by nlinarith [sq_nonneg C]
  have a6 : C * (W' - 8 * C / 3) * W' ≤ D ^ 2 * W' := by nlinarith [mul_le_mul_of_nonneg_left a5 C0.le]
  have a7 := le_of_mul_le_mul_right a6 W1
  rcases le_total (2 * C) W with g | g
  · have : W' - 8 * C / 3 ≤ 4 * W := by
      refine le_of_mul_le_mul_left ?_ C0
      linarith
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 g) (sub_nonneg.2 CW), mul_le_mul_of_nonneg_left far C0.le, mul_pos W0 W0]

/-! ## The state after the way out -/

section Round

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o W : ℝ} {a b e f g i j l v w x y z : Fin n} {u r : ℕ}

/-- **The four robots right after the way out**: as `SixGoalEndsMovingSharedStart`, with the factor 52/9 in the place of 64/9, and the square of each depth is at most `2 W²`. -/
structure SixGoalEndsMovingThreeStart (W o : ℝ) (p : Config n) (e f a b : Fin n) : Prop where
  W0 : 0 < W
  far : 52 * W ≤ 9 * (o * p e 0 - o * p f 0)
  col : ∀ v, v ≠ e → v ≠ f → 0 < o * p e 0 - o * p v 0 ∧ o * p e 0 - o * p v 0 < W
  toE : ∀ v, v ≠ e → v ≠ f → (p v 1 - p e 1) ^ 2 ≤ 4 * W * (o * p e 0 - o * p v 0)
  deep : ∀ v, v ≠ e → v ≠ f → (p v 1 - p e 1) ^ 2 ≤ 2 * W * W
  ai : a ≠ e ∧ a ≠ f
  bi : b ≠ e ∧ b ≠ f
  ab : a ≠ b
  tie : p a 0 = p b 0
  rest : ∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0

/-- `g` is alone outermost next to `f`. -/
def SixGoalEndsMovingThreeAlone (o : ℝ) (p : Config n) (e f g : Fin n) : Prop := (g ≠ e ∧ g ≠ f) ∧ ∀ v, v ≠ e → v ≠ f → v ≠ g → o * p g 0 < o * p v 0

/-- **`g` has gone past `x`, and `x` is on the circle and cannot move**: `x` is within `4 W / 3`, `g` alone outermost next to `f` and at most a third further than `x`; and only `g` is beyond `x` and not on the line from `x` to `f`, or every robot sees an end. -/
def SixGoalEndsMovingThreePast (W o : ℝ) (p : Config n) (e f g x : Fin n) : Prop :=
  SixGoalEndsMovingThreeAlone o p e f g ∧ (x ≠ e ∧ x ≠ f) ∧ x ≠ g ∧ OnCirc (p e) (p f) (p x) ∧ 3 * (o * p e 0 - o * p x 0) ≤ 4 * W ∧ 3 * (o * p e 0 - o * p g 0) ≤ 4 * (o * p e 0 - o * p x 0) ∧
    (((∀ v, v ≠ e → v ≠ f → v ≠ g → v ≠ x → o * p x 0 < o * p v 0) ∧ turn (p f) (p g) (p x) ≠ 0) ∨ SixGoalInsideMovesDead p e f)

/-- **The outermost column next to `f` in a round after the way out**: `a`, `b` have not moved; or they share a column within `4 W / 3` and one is on the circle; or one robot is alone in it, within `4 W / 3`, or on the circle within `52 W / 27`, or it has gone past the other one. -/
def SixGoalEndsMovingThreeCol (W o : ℝ) (p0 p : Config n) (e f a b : Fin n) : Prop :=
  (p a = p0 a ∧ p b = p0 b ∧ ∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) ∨
    (p a 0 = p b 0 ∧ (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) ∧ 3 * (o * p e 0 - o * p a 0) ≤ 4 * W ∧ (OnCirc (p e) (p f) (p a) ∨ OnCirc (p e) (p f) (p b))) ∨
    (∃ g, SixGoalEndsMovingThreeAlone o p e f g ∧ (3 * (o * p e 0 - o * p g 0) ≤ 4 * W ∨ (OnCirc (p e) (p f) (p g) ∧ 27 * (o * p e 0 - o * p g 0) ≤ 52 * W))) ∨
    ∃ g x, SixGoalEndsMovingThreePast W o p e f g x

/-- **The state in a round after the way out**, before anybody left the disc. -/
structure SixGoalEndsMovingThreeAt (W o : ℝ) (p0 p : Config n) (e f a b : Fin n) : Prop where
  H : Pair o p e f
  ee : p e = p0 e
  ef : p f = p0 f
  D : ∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (p v)
  irr : ∀ v, v ≠ e → v ≠ f → OnCirc (p e) (p f) (p v) → ¬ FiveSingleBlindRat (p e) (p f) (p v)
  out : SixGoalEndsMovingThreeCol W o p0 p e f a b

/-- Right after the way out all are in the disc and none is on the circle. -/
theorem SixGoalEndsMovingThreeStart.off (S : SixGoalEndsMovingThreeStart W o p e f a b) (H : Pair o p e f) (ve : v ≠ e) (vf : v ≠ f) : InDisc (p e) (p f) (p v) ∧ ¬ OnCirc (p e) (p f) (p v) := by
  rw [sixGoalEndsLate_disc H.ho H.lev.symm, sixGoalEndsLate_circ H.ho H.lev.symm]
  obtain ⟨h1, h2⟩ := S.col v ve vf
  have := S.toE v ve vf
  have h3 : 4 * W * (o * p e 0 - o * p v 0) < (o * p e 0 - o * p v 0) * ((o * p e 0 - o * p f 0) - (o * p e 0 - o * p v 0)) := by
    rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith [S.far, S.W0]) h1
  exact ⟨by linarith, fun h => by linarith⟩

theorem SixGoalEndsMovingThreeStart.at (S : SixGoalEndsMovingThreeStart W o p e f a b) (H : Pair o p e f) : SixGoalEndsMovingThreeAt W o p p e f a b :=
  ⟨H, rfl, rfl, fun _ h1 h2 => (S.off H h1 h2).1, fun _ h1 h2 h => absurd h (S.off H h1 h2).2, Or.inl ⟨rfl, rfl, S.rest⟩⟩

theorem SixGoalEndsMovingThreeAlone.le (A : SixGoalEndsMovingThreeAlone o p e f g) (v1 : v ≠ e) (v2 : v ≠ f) : o * p g 0 ≤ o * p v 0 := by
  by_cases h : v = g
  · rw [h]
  · exact (A.2 v v1 v2 h).le

/-- A bound for the outermost column: within `4 W / 3`, or one robot is alone in it, on the circle within `52 W / 27`, or within `16 W / 9`. -/
theorem SixGoalEndsMovingThreeStart.edge (S : SixGoalEndsMovingThreeStart W o p0 e f a b) (R : SixGoalEndsMovingThreeAt W o p0 p e f a b) :
    (∀ v, v ≠ e → v ≠ f → 9 * (o * p e 0 - o * p v 0) ≤ 16 * W) ∨ ∃ g, SixGoalEndsMovingThreeAlone o p e f g ∧ OnCirc (p e) (p f) (p g) ∧ 27 * (o * p e 0 - o * p g 0) ≤ 52 * W := by
  have W0 := S.W0
  have ab : 3 * (o * p e 0 - o * p a 0) ≤ 4 * W → p a 0 = p b 0 → (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) → ∀ v, v ≠ e → v ≠ f → 9 * (o * p e 0 - o * p v 0) ≤ 16 * W := fun h t l v v1 v2 => by
    by_cases h1 : v = a
    · rw [h1]; linarith
    by_cases h2 : v = b
    · rw [h2, ← t]; linarith
    · linarith [l v v1 v2 h1 h2]
  rcases R.out with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩ | ⟨g, A, h | h⟩ | ⟨g, x, A, -, -, -, h1, h2, -⟩
  · have := (S.col a S.ai.1 S.ai.2).2
    rw [← R.ee, ← h1] at this
    exact Or.inl (ab (by linarith) (by rw [h1, h2]; exact S.tie) h3)
  · exact Or.inl (ab h3 h1 h2)
  · exact Or.inl fun v v1 v2 => by linarith [A.le v1 v2]
  · exact Or.inr ⟨g, A, h⟩
  · exact Or.inl fun v v1 v2 => by linarith [A.le v1 v2]

/-- All columns are within `52 W / 27` from `e`. -/
theorem SixGoalEndsMovingThreeStart.wide (S : SixGoalEndsMovingThreeStart W o p0 e f a b) (R : SixGoalEndsMovingThreeAt W o p0 p e f a b) : ∀ v, v ≠ e → v ≠ f → 27 * (o * p e 0 - o * p v 0) ≤ 52 * W := fun v v1 v2 => by
  rcases S.edge R with h | ⟨g, A, -, h⟩
  · linarith [h v v1 v2, S.W0]
  · linarith [A.le v1 v2]

/-- So all robots are in the third next to `e`. -/
theorem SixGoalEndsMovingThreeStart.third (S : SixGoalEndsMovingThreeStart W o p0 e f a b) (R : SixGoalEndsMovingThreeAt W o p0 p e f a b) : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0 := fun v v1 v2 => by
  have := S.far
  rw [← R.ee, ← R.ef] at this
  linarith [S.wide R v v1 v2]

/-- A robot alone outermost next to `f` and not on the circle is within `16 W / 9` from `e`. -/
theorem SixGoalEndsMovingThreeStart.loose (S : SixGoalEndsMovingThreeStart W o p0 e f a b) (R : SixGoalEndsMovingThreeAt W o p0 p e f a b) (hl : l ≠ e ∧ l ≠ f) (last : ∀ v, v ≠ e → v ≠ f → v ≠ l → o * p l 0 < o * p v 0) (lc : ¬ OnCirc (p e) (p f) (p l)) :
    9 * (o * p e 0 - o * p l 0) ≤ 16 * W := by
  rcases S.edge R with h | ⟨g, A, h, -⟩
  · exact h l hl.1 hl.2
  · have : l ≠ g := fun h' => lc (h' ▸ h)
    linarith [A.2 l hl.1 hl.2 this, last g A.1.1 A.1.2 this.symm]

/-- At most two robots share the outermost column. -/
theorem SixGoalEndsMovingThreeAt.two (S : SixGoalEndsMovingThreeStart W o p0 e f a b) (R : SixGoalEndsMovingThreeAt W o p0 p e f a b) (hj : j ≠ e ∧ j ≠ f) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (vj : v ≠ j) (wj : w ≠ j) (vw : v ≠ w)
    (last : ∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0) (v0 : p v 0 = p j 0) (w0 : p w 0 = p j 0) : False := by
  have v0' : o * p v 0 = o * p j 0 := by rw [v0]
  have w0' : o * p w 0 = o * p j 0 := by rw [w0]
  have key : (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) → False := fun l => by
    have la := last a S.ai.1 S.ai.2
    have : ∀ v, (v ≠ e ∧ v ≠ f) → o * p v 0 = o * p j 0 → v = a ∨ v = b := fun v hv h => by
      by_contra no
      obtain ⟨n1, n2⟩ := not_or.1 no
      linarith [l v hv.1 hv.2 n1 n2]
    rcases this v hv v0' with h1 | h1 <;> rcases this w hw w0' with h2 | h2 <;> rcases this j hj rfl with h3 | h3 <;>
      first | exact vw (h1.trans h2.symm) | exact vj (h1.trans h3.symm) | exact wj (h2.trans h3.symm)
  have al : ∀ g, SixGoalEndsMovingThreeAlone o p e f g → False := fun g A => by
    have lg := last g A.1.1 A.1.2
    by_cases h : v = g
    · linarith [A.2 w hw.1 hw.2 fun h' => vw (h.trans h'.symm)]
    · linarith [A.2 v hv.1 hv.2 h]
  rcases R.out with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨g, A, -⟩ | ⟨g, x, A, -⟩
  exacts [key h, key h, al g A, al g A]

/-- **Two robots of the outermost column move in one round only if neither moved since the way out**; so their depths have the bounds of the start. -/
theorem SixGoalEndsMovingThreeAt.pair (S : SixGoalEndsMovingThreeStart W o p0 e f a b) (R : SixGoalEndsMovingThreeAt W o p0 p e f a b) (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (hz : z ≠ e ∧ z ≠ f) (zj : z ≠ j)
    (last : ∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0) (z0 : p z 0 = p j 0) (mz : q z ≠ p z) (mj : q j ≠ p j) :
    o * p e 0 - o * p z 0 ≤ W ∧ (p z 1 - p e 1) ^ 2 ≤ 4 * W * (o * p e 0 - o * p z 0) ∧ (p z 1 - p e 1) ^ 2 ≤ 2 * W * W := by
  have z0' : o * p z 0 = o * p j 0 := by rw [z0]
  have key : (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) → ∀ v, (v ≠ e ∧ v ≠ f) → o * p v 0 = o * p j 0 → v = a ∨ v = b := fun l v hv h => by
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    linarith [l v hv.1 hv.2 n1 n2, last a S.ai.1 S.ai.2]
  have al : ∀ g, SixGoalEndsMovingThreeAlone o p e f g → False := fun g A => by
    have lg := last g A.1.1 A.1.2
    by_cases h : z = g
    · linarith [A.2 j hj.1 hj.2 fun h' => zj (h.trans h'.symm)]
    · linarith [A.2 z hz.1 hz.2 h]
  rcases R.out with ⟨h1, h2, h⟩ | ⟨-, h, -, k⟩ | ⟨g, A, -⟩ | ⟨g, x, A, -⟩
  · rw [R.ee]
    have : p z = p0 z := by rcases key h z hz z0' with e1 | e1 <;> rw [e1] <;> assumption
    rw [this]
    exact ⟨(S.col z hz.1 hz.2).2.le, S.toE z hz.1 hz.2, S.deep z hz.1 hz.2⟩
  · exfalso
    have nz := (sixGoalEndsMovingShared_step C hz (fun v v1 v2 => by rw [z0']; exact last v v1 v2) (S.third R z hz.1 hz.2) mz).1
    have nj := (sixGoalEndsMovingShared_step C hj last (S.third R j hj.1 hj.2) mj).1
    rcases key h z hz z0' with h1 | h1 <;> rcases key h j hj rfl with h2 | h2
    · exact zj (h1.trans h2.symm)
    · rw [h1] at nz; rw [h2] at nj; exact k.elim nz nj
    · rw [h1] at nz; rw [h2] at nj; exact k.elim nj nz
    · exact zj (h1.trans h2.symm)
  · exact (al g A).elim
  · exact (al g A).elim

/-- **`j` and a robot `x` of its column do not move at once in the last round**: after it `j` is not on the circle and on the line from `z` to `f`; `y` is between `z` and `e`; `z` is lower than `j`. -/
theorem SixGoalEndsMovingThreeAt.joint (S : SixGoalEndsMovingThreeStart W o p0 e f a b) (R : SixGoalEndsMovingThreeAt W o p0 p e f a b) (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (hz : z ≠ e ∧ z ≠ f) (zj : z ≠ j) (zy : z ≠ y)
    (all : ∀ v, v ≠ e ∧ v ≠ f → v = i ∨ v = j ∨ v = y ∨ v = z) (zi : o * q z 0 < o * q i 0) (jc : ¬ OnCirc (p e) (p f) (q j)) (zl : q z 1 < q j 1)
    (B1 : StageInside.Between q z j f) (B2 : StageInside.Between q z y e) (hx : x ≠ e ∧ x ≠ f) (xj : x ≠ j) (last : ∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0) (x0 : p x 0 = p j 0) (mx : q x ≠ p x) (mj : q j ≠ p j) : False := by
  have H := C.R.old
  have Hq := C.R.new
  have ho := H.ho
  have third := S.third R
  have near : ∀ v, (v ≠ e ∧ v ≠ f) → (∀ w, w ≠ e → w ≠ f → o * p v 0 ≤ o * p w 0) → SeesOpaque p v f := fun v hv l => sixGoalEndsShared_sees C.R.inj (Pair.swap H) hv.symm fun w w1 w2 => by linarith [l w w2 w1]
  -- `x` is `z`
  have xz : x = z := by
    by_contra n
    have lx : ∀ v, v ≠ e → v ≠ f → o * p x 0 ≤ o * p v 0 := fun v v1 v2 => by rw [x0]; exact last v v1 v2
    have le : o * q z 0 < o * q x 0 := by
      rcases all x hx with h | h | h | h
      · rw [h]; exact zi
      · exact absurd h xj
      · rw [h]; exact (sixGoalEndsLate_cols (o := -o) B2 (by linarith [(Hq.strict hz.1 hz.2).2])).2 |> fun h => by linarith
      · exact absurd h n
    have hxo := (sixGoalEndsMovingShared_step C hx lx (third x hx.1 hx.2) mx).2.1
    have lz : o * p x 0 < o * p z 0 := lt_of_le_of_ne (lx z hz.1 hz.2) fun h =>
      R.two S hj hx hz xj zj n last x0 (by rw [x0] at h; rcases ho with ho | ho <;> rw [ho] at h <;> linarith)
    by_cases nz : SixGoalInsideNear p z (q z)
    · exact lt_asymm le (sixGoalInside_order ho (C.nearS hx (Or.inr (near x hx lx))) nz lz)
    · have so : ¬ (SeesOpaque p z e ∨ SeesOpaque p z f) := fun so => nz (C.nearS hz so)
      obtain ⟨na, nb⟩ := not_or.1 so
      have hm : q z ≠ p z := fun h => nz (Or.inl h)
      obtain ⟨k, r, h, h', Q⟩ := sixGoalEndsLate_blind C hz na nb hm
      have L := Q.long hz hm nz
      have h1 := (sixGoalInsideMoves_cols ho L.lev L.cX L.dn (L.cr.trans L.ck)).1
      linarith [lx r L.ri.1 L.ri.2]
  subst xz
  have x0' : o * p x 0 = o * p j 0 := by rw [x0]
  have lastx : ∀ v, v ≠ e → v ≠ f → o * p x 0 ≤ o * p v 0 := fun v v1 v2 => by rw [x0']; exact last v v1 v2
  obtain ⟨-, -, st, k⟩ := sixGoalEndsMovingShared_step C hj last (third j hj.1 hj.2) mj
  obtain ⟨g, hg, gj, g0, g1⟩ := k.resolve_left jc
  have gx : g = x := by
    by_contra n; exact R.two S hj hg hx gj xj n last g0 x0
  rw [gx] at g1
  obtain ⟨-, lt', -, k'⟩ := sixGoalEndsMovingShared_step C hx lastx (third x hx.1 hx.2) mx
  have dj := (C.sighted hj (Or.inr (near j hj last)) mj).2.2.2.2.1
  have zc : OnCirc (p e) (p f) (q x) := by
    refine k'.resolve_right ?_
    rintro ⟨h, hh, h1, h2, h3⟩
    have hj' : h = j := by
      by_contra n; exact R.two S hj hh hx n xj h1 last (h2.trans x0) x0
    rw [hj'] at h3; linarith
  obtain ⟨CW, d4, d2⟩ := R.pair S C hj hx xj last x0 mx mj
  have far := S.far
  rw [← R.ee, ← R.ef] at far
  rw [sixGoalEndsLate_circ ho H.lev.symm] at zc
  obtain ⟨t, t0, t1, e0, e1⟩ := B1
  rw [C.R.ef] at e0 e1
  have zq := (Hq.strict hx.1 hx.2).1
  have C0 := (H.strict hx.1 hx.2).2
  have lowq := Hq.low j hj.1 hj.2
  rw [C.R.ee] at lowq
  rw [C.R.ef] at zq
  have dd : (q j 1 - p e 1) ^ 2 ≤ (p x 1 - p e 1) ^ 2 := by nlinarith
  refine sixGoalEndsMovingThree_lineReal (W := W) (W' := o * p e 0 - o * p f 0) (C := o * p e 0 - o * p x 0) (Z := o * p e 0 - o * q x 0) (L := o * p e 0 - o * q j 0) (D := q j 1 - p e 1) (h := q x 1 - p e 1) (t := t) S.W0 far (by linarith) CW (by linarith)
    (by linarith) ?_ ?_ zc (dd.trans d4) (dd.trans d2)
  · rw [e0]; ring
  · rw [e1, H.lev]; ring

/-- **The robot on the circle that `g` has gone past rests**: it is not blind, since `g` would have to be on its line to `f`. -/
theorem SixGoalEndsMovingThreePast.rests (Q : SixGoalEndsMovingThreePast W o p e f g x) (C : SixGoalInsideMovesClean χ col τ s o p q e f) : q x = p x := by
  obtain ⟨-, hx, -, cx, -, -, h⟩ := Q
  by_contra hm
  have so : ¬ (SeesOpaque p x e ∨ SeesOpaque p x f) := fun so => (C.sighted hx so hm).1.2.2 cx
  rcases h with ⟨ins, tn⟩ | D
  · obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, r, h, h', S⟩ := sixGoalEndsLate_blind C hx na nb hm
    have eg : h' = g := by
      by_contra n
      linarith [ins h' S.T.nh'.2.1 S.T.nh'.2.2 n S.T.nh'.1, S.T.ch']
    have B := S.T.B'
    rw [eg] at B
    exact tn (sixGoalInsideMoves_turnB B)
  · exact so (D.1 x hx.1 hx.2)

/-- **One round.**  The state goes on, if nobody leaves the disc; a step is short, or every robot sees an end after the round. -/
theorem SixGoalEndsMovingThreeAt.next (S : SixGoalEndsMovingThreeStart W o p0 e f a b) (R : SixGoalEndsMovingThreeAt W o p0 p e f a b) (C : SixGoalInsideMovesClean χ col τ s o p q e f) :
    SixGoalEndsMovingThreeAt W o p0 q e f a b ∧ ((∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)) ∨ SixGoalInsideMovesDead q e f) := by
  have third := S.third R
  have W0 := S.W0
  have ho := C.R.old.ho
  have far : ∀ v, v ≠ e → v ≠ f → ¬ SixGoalInsideNear p v (q v) → ∃ k r h h', SixGoalInsideMovesLong o p e f v k r h h' (q v) := fun v v1 v2 nv => by
    have hm : q v ≠ p v := fun h => nv (Or.inl h)
    have so : ¬ (SeesOpaque p v e ∨ SeesOpaque p v f) := fun so => nv (C.nearS ⟨v1, v2⟩ so)
    obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, r, h, h', Q⟩ := sixGoalEndsLate_blind C ⟨v1, v2⟩ na nb hm
    exact ⟨k, r, h, h', Q.long ⟨v1, v2⟩ hm nv⟩
  have K2 : (∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)) ∨ SixGoalInsideMovesDead q e f := by
    by_cases h : ∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)
    · exact Or.inl h
    · push Not at h
      obtain ⟨v, v1, v2, nv⟩ := h
      obtain ⟨k, r, h, h', L⟩ := far v v1 v2 nv
      exact Or.inr (C.long L)
  have sf : ∀ w, (w ≠ e ∧ w ≠ f) → (∀ v, v ≠ e → v ≠ f → o * p w 0 ≤ o * p v 0) → SeesOpaque p w f := fun w hw last => sixGoalEndsShared_sees C.R.inj (Pair.swap C.R.old) hw.symm fun v v1 v2 => by linarith [last v v2 v1]
  -- a robot of the outermost column does not come nearer to `e`
  have stp : ∀ w, (w ≠ e ∧ w ≠ f) → (∀ v, v ≠ e → v ≠ f → o * p w 0 ≤ o * p v 0) → q w ≠ p w → ¬ OnCirc (p e) (p f) (p w) ∧ o * q w 0 < o * p w 0 ∧ 3 * (o * p w 0 - o * q w 0) < o * p e 0 - o * p w 0 ∧
      (OnCirc (p e) (p f) (q w) ∨ ∃ g, (g ≠ e ∧ g ≠ f) ∧ g ≠ w ∧ p g 0 = p w 0 ∧ p g 1 < q w 1) := fun w hw last hm => sixGoalEndsMovingShared_step C hw last (third w hw.1 hw.2) hm
  have low : ∀ w, (w ≠ e ∧ w ≠ f) → (∀ v, v ≠ e → v ≠ f → o * p w 0 ≤ o * p v 0) → o * q w 0 ≤ o * p w 0 := fun w hw last => by
    by_cases hm : q w = p w
    · rw [hm]
    · exact (stp w hw last hm).2.1.le
  -- who was strictly inside this column stays so
  have ins : ∀ w, (w ≠ e ∧ w ≠ f) → (∀ v, v ≠ e → v ≠ f → o * p w 0 ≤ o * p v 0) → ∀ v, v ≠ e → v ≠ f → o * p w 0 < o * p v 0 → o * q w 0 < o * q v 0 := fun w hw last v v1 v2 h => by
    by_cases nv : SixGoalInsideNear p v (q v)
    · exact sixGoalInside_order ho (C.nearS hw (Or.inr (sf w hw last))) nv h
    · obtain ⟨k, r, h, h', L⟩ := far v v1 v2 nv
      have h1 := (sixGoalInsideMoves_cols ho L.lev L.cX L.dn (L.cr.trans L.ck)).1
      linarith [last r L.ri.1 L.ri.2, low w hw last]
  -- one of two robots `x`, `x'` of the column goes further than the other one
  have aln : ∀ x x', (x ≠ e ∧ x ≠ f) → (∀ v, v ≠ e → v ≠ f → o * p x 0 ≤ o * p v 0) → (∀ v, v ≠ e → v ≠ f → v ≠ x → v ≠ x' → o * p x 0 < o * p v 0) → o * q x 0 < o * q x' 0 → SixGoalEndsMovingThreeAlone o q e f x := fun x x' hx last rest lt =>
    ⟨hx, fun v v1 v2 v3 => by
      by_cases h : v = x'
      · rw [h]; exact lt
      · exact ins x hx last v v1 v2 (rest v v1 v2 v3 h)⟩
  have alone : ∀ x x', (x ≠ e ∧ x ≠ f) → (∀ v, v ≠ e → v ≠ f → o * p x 0 ≤ o * p v 0) → (∀ v, v ≠ e → v ≠ f → v ≠ x → v ≠ x' → o * p x 0 < o * p v 0) → o * q x 0 < o * q x' 0 → o * p e 0 - o * p x 0 ≤ W →
      SixGoalEndsMovingThreeCol W o p0 q e f a b := fun x x' hx last rest lt bd => by
    refine Or.inr (Or.inr (Or.inl ⟨x, aln x x' hx last rest lt, Or.inl ?_⟩))
    rw [C.R.ee]
    by_cases hm : q x = p x
    · rw [hm]; linarith
    · linarith [(stp x hx last hm).2.2.1]
  -- `g` goes past `x`, which is on the circle in the same column
  have past : ∀ g x, (g ≠ e ∧ g ≠ f) → (x ≠ e ∧ x ≠ f) → x ≠ g → p x 0 = p g 0 → (∀ v, v ≠ e → v ≠ f → o * p g 0 ≤ o * p v 0) → (∀ v, v ≠ e → v ≠ f → v ≠ g → v ≠ x → o * p g 0 < o * p v 0) → OnCirc (p e) (p f) (p x) → q x = p x → q g ≠ p g →
      3 * (o * p e 0 - o * p g 0) ≤ 4 * W → SixGoalEndsMovingThreeCol W o p0 q e f a b := fun g x hg hx xg x0 last rest cx rx mg bd => by
    obtain ⟨-, l1, l2, -⟩ := stp g hg last mg
    have x0' : o * p x 0 = o * p g 0 := by rw [x0]
    refine Or.inr (Or.inr (Or.inr ⟨g, x, aln g x hg last rest (by rw [rx, x0']; exact l1), hx, xg, ?_, ?_, ?_, Or.inl ⟨fun v v1 v2 v3 v4 => ?_, ?_⟩⟩))
    · rw [C.R.ee, C.R.ef, rx]; exact cx
    · rw [C.R.ee, rx, x0']; exact bd
    · rw [C.R.ee, rx, x0']; linarith
    · exact ins x hx (fun w w1 w2 => by rw [x0']; exact last w w1 w2) v v1 v2 (by rw [x0']; exact rest v v1 v2 v3 v4)
    · have sx : SeesOpaque p g x := by
        by_contra h
        obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest C.R.inj h
        obtain ⟨t, t0, t1, e0, e1⟩ := B
        have l0 : o * p l 0 = o * p g 0 := by rw [e0, x0]; ring
        have low1 := C.R.old.low g hg.1 hg.2
        have low2 := C.R.old.low x hx.1 hx.2
        have low3 : p l 1 < p e 1 := by rw [e1]; nlinarith
        have li := C.innerLow low3
        exact lt_irrefl _ ((rest l li.1 li.2 l1 l2).trans_eq l0)
      have := C.swap.offE hg.symm (Or.inl (sf g hg last)) mg xg hx.2 sx
      rw [C.R.ef, rx]
      intro h
      apply this
      unfold turn at h ⊢; linarith
  refine ⟨⟨C.R.new, C.R.ee.trans R.ee, C.R.ef.trans R.ef, fun v v1 v2 => by rw [C.R.ee, C.R.ef]; exact C.Dq v v1 v2, fun v v1 v2 => ?_, ?_⟩, K2⟩
  · rw [C.R.ee, C.R.ef]
    by_cases hm : q v = p v
    · rw [hm]; exact R.irr v v1 v2
    by_cases so : SeesOpaque p v e ∨ SeesOpaque p v f
    · exact (C.sighted ⟨v1, v2⟩ so hm).2.2.2.1.rat
    obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, r, h, h', Q⟩ := sixGoalEndsLate_blind C ⟨v1, v2⟩ na nb hm
    by_cases nv : SixGoalInsideNear p v (q v)
    · rcases Q.kind with g | ⟨g1, g2, g3⟩
      · exact fun h1 h2 => g.2.1 ⟨h1, h2⟩
      · exact fun h1 => absurd h1 ((SixGoalInsideMovesLong.mk ⟨v1, v2⟩ Q.ki Q.ri Q.T.nk Q.T.nr Q.T.nh.1 Q.T.nh'.1 Q.T.nh.2 Q.T.nh'.2 Q.T.ck Q.T.cr Q.T.lev Q.up Q.T.sh Q.T.sh' Q.T.ch Q.T.ch' Q.T.B Q.T.B' g3 Q.low g1 g2 Q.dn hm).inside C.R.old C.four (C.D v v1 v2)).2
    · exact fun h1 => absurd h1 ((Q.long ⟨v1, v2⟩ hm nv).inside C.R.old C.four (C.D v v1 v2)).2
  · have lasts : p a 0 = p b 0 → (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) → (∀ v, v ≠ e → v ≠ f → o * p a 0 ≤ o * p v 0) ∧ ∀ v, v ≠ e → v ≠ f → o * p b 0 ≤ o * p v 0 := fun t l => by
      have : ∀ v, v ≠ e → v ≠ f → o * p a 0 ≤ o * p v 0 := fun v v1 v2 => by
        by_cases h1 : v = a
        · rw [h1]
        by_cases h2 : v = b
        · rw [h2, t]
        · exact (l v v1 v2 h1 h2).le
      exact ⟨this, fun v v1 v2 => by rw [← t]; exact this v v1 v2⟩
    -- a robot alone in the column stays alone, and a step of it ends on the circle
    have sole : ∀ g, SixGoalEndsMovingThreeAlone o p e f g → SixGoalEndsMovingThreeAlone o q e f g ∧ (q g ≠ p g → OnCirc (p e) (p f) (q g) ∧ ¬ OnCirc (p e) (p f) (p g)) := fun g A => by
      have lg : ∀ v, v ≠ e → v ≠ f → o * p g 0 ≤ o * p v 0 := fun v v1 v2 => A.le v1 v2
      refine ⟨⟨A.1, fun v v1 v2 v3 => ins g A.1 lg v v1 v2 (A.2 v v1 v2 v3)⟩, fun hm => ?_⟩
      obtain ⟨n1, -, -, k⟩ := stp g A.1 lg hm
      refine ⟨k.resolve_right ?_, n1⟩
      rintro ⟨g', hg', gg, g0, -⟩
      have := A.2 g' hg'.1 hg'.2 gg
      rw [g0] at this; exact lt_irrefl _ this
    rcases R.out with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨g, A, h2⟩ | ⟨g, x, Q⟩
    · -- neither has moved yet
      have t : p a 0 = p b 0 := by rw [h1, h2]; exact S.tie
      obtain ⟨la, lb⟩ := lasts t h3
      have bd := (S.col a S.ai.1 S.ai.2).2
      rw [← R.ee, ← h1] at bd
      have h3' : ∀ v, v ≠ e → v ≠ f → v ≠ b → v ≠ a → o * p b 0 < o * p v 0 := fun v v1 v2 v3 v4 => by rw [← t]; exact h3 v v1 v2 v4 v3
      by_cases ma : q a = p a <;> by_cases mb : q b = p b
      · exact Or.inl ⟨ma.trans h1, mb.trans h2, fun v v1 v2 v3 v4 => ins a S.ai la v v1 v2 (h3 v v1 v2 v3 v4)⟩
      · refine alone b a S.bi lb h3' ?_ (by rw [← t]; linarith)
        rw [ma, t]; exact (stp b S.bi lb mb).2.1
      · refine alone a b S.ai la h3 ?_ (by linarith)
        rw [mb, ← t]; exact (stp a S.ai la ma).2.1
      · rcases lt_trichotomy (o * q a 0) (o * q b 0) with h | h | h
        · exact alone a b S.ai la h3 h (by linarith)
        · refine Or.inr (Or.inl ⟨by rcases ho with ho | ho <;> rw [ho] at h <;> linarith, fun v v1 v2 v3 v4 => ins a S.ai la v v1 v2 (h3 v v1 v2 v3 v4), by rw [C.R.ee]; linarith [(stp a S.ai la ma).2.2.1], ?_⟩)
          rw [C.R.ee, C.R.ef]
          -- the lower one goes to the circle
          by_contra no
          obtain ⟨na, nb⟩ := not_or.1 no
          obtain ⟨g, hg, ga, g0, g1⟩ := (stp a S.ai la ma).2.2.2.resolve_left na
          obtain ⟨g', hg', gb, g0', g1'⟩ := (stp b S.bi lb mb).2.2.2.resolve_left nb
          have e1 : g = b := by
            by_contra n'; have := h3 g hg.1 hg.2 ga n'; rw [g0] at this; exact lt_irrefl _ this
          have e2 : g' = a := by
            by_contra n'; have := h3 g' hg'.1 hg'.2 n' gb; rw [g0', t] at this; exact lt_irrefl _ this
          have da := (C.sighted S.ai (Or.inr (sf a S.ai la)) ma).2.2.2.2.1
          have db := (C.sighted S.bi (Or.inr (sf b S.bi lb)) mb).2.2.2.2.1
          rw [e1] at g1; rw [e2] at g1'
          linarith
        · exact alone b a S.bi lb h3' h (by rw [← t]; linarith)
    · -- they share a column and one of them is on the circle: it rests
      obtain ⟨la, lb⟩ := lasts h1 h2
      have rs : OnCirc (p e) (p f) (p a) → q a = p a := fun h => by by_contra hm; exact (stp a S.ai la hm).1 h
      have rs' : OnCirc (p e) (p f) (p b) → q b = p b := fun h => by by_contra hm; exact (stp b S.bi lb hm).1 h
      by_cases ma : q a = p a <;> by_cases mb : q b = p b
      · exact Or.inr (Or.inl ⟨by rw [ma, mb]; exact h1, fun v v1 v2 v3 v4 => ins a S.ai la v v1 v2 (h2 v v1 v2 v3 v4), by rw [C.R.ee, ma]; exact h3, by rw [C.R.ee, C.R.ef, ma, mb]; exact h4⟩)
      · exact past b a S.bi S.ai S.ab h1 lb (fun v v1 v2 v3 v4 => by rw [← h1]; exact h2 v v1 v2 v4 v3) (h4.resolve_right fun h => mb (rs' h)) ma mb (by rw [← h1]; exact h3)
      · exact past a b S.ai S.bi S.ab.symm h1.symm la h2 (h4.resolve_left fun h => ma (rs h)) mb ma h3
      · exact absurd h4 (not_or.2 ⟨fun h => ma (rs h), fun h => mb (rs' h)⟩)
    · -- one robot is alone in it
      obtain ⟨A', k⟩ := sole g A
      refine Or.inr (Or.inr (Or.inl ⟨g, A', ?_⟩))
      rw [C.R.ee, C.R.ef]
      by_cases hm : q g = p g
      · rw [hm]; exact h2
      obtain ⟨k1, k2⟩ := k hm
      have := (stp g A.1 (fun v v1 v2 => A.le v1 v2) hm).2.2.1
      exact Or.inr ⟨k1, by linarith [h2.resolve_right fun h => k2 h.1]⟩
    · -- `g` has gone past `x`, which rests
      have rx := Q.rests C
      obtain ⟨A, hx, xg, cx, b1, b2, h⟩ := Q
      obtain ⟨A', k⟩ := sole g A
      by_cases hm : q g = p g
      · refine Or.inr (Or.inr (Or.inr ⟨g, x, A', hx, xg, by rw [C.R.ee, C.R.ef, rx]; exact cx, by rw [C.R.ee, rx]; exact b1, by rw [C.R.ee, rx, hm]; exact b2, ?_⟩))
        rcases h with ⟨h, tn⟩ | D
        · refine K2.imp (fun N => ⟨fun v v1 v2 v3 v4 => sixGoalInside_order ho (Or.inl rx) (N v v1 v2) (h v v1 v2 v3 v4), by rw [C.R.ef, hm, rx]; exact tn⟩) id
        · exact Or.inr (C.dead D)
      · refine Or.inr (Or.inr (Or.inl ⟨g, A', Or.inr ?_⟩))
        rw [C.R.ee, C.R.ef]
        refine ⟨(k hm).1, ?_⟩
        have gx := A.2 x hx.1 hx.2 xg
        have sh := (C.nearS A.1 (Or.inr (sf g A.1 fun v v1 v2 => A.le v1 v2))).resolve_left hm x fun h => by rw [h] at gx; exact lt_irrefl _ gx
        have c1 := le_abs_self (q g 0 - p g 0)
        have c2 := neg_le_abs (q g 0 - p g 0)
        rcases ho with ho | ho <;> rw [ho] at gx b1 b2 ⊢
        · rw [abs_of_pos (show 0 < p x 0 - p g 0 by linarith)] at sh; linarith
        · rw [abs_of_neg (show p x 0 - p g 0 < 0 by linarith)] at sh; linarith


/-- **The bound next to `e` stays**: the statement and proof of `SixGoalEndsSharedStart.bound` for the new state. -/
theorem SixGoalEndsMovingThreeStart.bound (S : SixGoalEndsMovingThreeStart W o (c u) e f a b) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsMovingThreeAt W o (c u) (c t) e f a b) (Q : SixGoalEndsLateHist χ col σ o c e f u r) :
    ∀ t, u ≤ t → t ≤ r → ∀ v, (v ≠ e ∧ v ≠ f) → (∀ w, w ≠ e → w ≠ f → o * c t w 0 ≤ o * c t v 0) → ¬ OnCirc (c t e) (c t f) (c t v) → (c t v 1 - c t e 1) ^ 2 ≤ 4 * W * (o * c t e 0 - o * c t v 0) := fun t h => by
  have kW : 0 ≤ 4 * W := by linarith [S.W0]
  induction t, h using Nat.le_induction with
  | base => exact fun _ v hv _ _ => S.toE v hv.1 hv.2
  | succ t h ih =>
    intro h1 v hv top nc
    obtain ⟨s, C, N⟩ := Q t h (by omega)
    have back : ∀ w, w ≠ e → w ≠ f → o * c t w 0 ≤ o * c t v 0 := fun w w1 w2 => by
      by_contra no
      exact absurd (sixGoalInside_order C.R.old.ho (N v hv.1 hv.2) (N w w1 w2) (not_le.1 no)) (not_lt.2 (top w w1 w2))
    have ih := ih (by omega)
    rw [C.R.ee, C.R.ef] at nc
    rw [C.R.ee]
    by_cases hm : c (t + 1) v = c t v
    · rw [hm] at nc ⊢; exact ih v hv back nc
    obtain ⟨-, -, -, ne, g | ⟨g, hg, gv, g0, g1⟩⟩ := sixGoalEndsShared_edge C hv back hm
    · exact absurd g nc
    have le := sixGoalEndsShared_out C hv back (S.third (R t h (by omega)))
    have lt : o * c (t + 1) v 0 < o * c t v 0 := lt_of_le_of_ne le fun h => ne (by rcases C.R.old.ho with ho | ho <;> rw [ho] at h <;> linarith)
    have backg : ∀ w, w ≠ e → w ≠ f → o * c t w 0 ≤ o * c t g 0 := by rw [g0]; exact back
    have gc : ¬ OnCirc (c t e) (c t f) (c t g) := fun gc => by
      have eg : c (t + 1) g = c t g := by
        by_contra hm
        exact (sixGoalEndsShared_edge C hg backg hm).1 gc
      have := top g hg.1 hg.2
      rw [eg, g0] at this
      linarith
    have b1 := ih g hg backg gc
    have low := C.R.new.low v hv.1 hv.2
    rw [C.R.ee] at low
    have sq : (c (t + 1) v 1 - c t e 1) ^ 2 ≤ (c t g 1 - c t e 1) ^ 2 := by nlinarith
    rw [g0] at b1
    exact sq.trans (b1.trans (mul_le_mul_of_nonneg_left (by linarith) kW))

end Round

/-! ## Nobody leaves the disc any more -/

section Stay

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o W : ℝ} {a b e f v z : Fin n} {u r : ℕ}

/-- **No robot leaves the disc in round `r`**, if none did since the way out and the steps were short, or every robot sees an end. -/
theorem sixGoalEndsMovingThree_noExit (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsMovingThreeStart W o (c u) e f a b) (ur : u ≤ r) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsMovingThreeAt W o (c u) (c t) e f a b)
    (P : Pair o (c (r + 1)) e f) (Q : SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) (ee : c (r + 1) e = c r e) (hz : z ≠ e ∧ z ≠ f) : InDisc (c r e) (c r f) (c (r + 1) z) := by
  by_contra out
  have Rr := R r ur le_rfl
  have H := Rr.H
  have ho := H.ho
  have hp := hr.inj r
  have hm : c (r + 1) z ≠ c r z := fun h => out (h ▸ Rr.D z hz.1 hz.2)
  obtain ⟨k, l, y, hk, hl, hy, lz, zk, lev, zl, hx, ⟨yz, yk, yl⟩, one⟩ := sixGoalEndsLate_shape hχ hr four H Rr.D hz (S.third Rr) out
  have kz : k ≠ z := fun h => by rw [h] at zk; exact lt_irrefl _ zk
  have lz' : l ≠ z := fun h => by rw [h] at lz; exact lt_irrefl _ lz
  have kl : k ≠ l := fun h => by rw [h] at zk; linarith
  obtain ⟨w, -, -, -, -, all0⟩ := sixGoalInsideMoves_fourth four hz hk hl kz.symm lz'.symm kl
  have all : ∀ v, v ≠ e ∧ v ≠ f → v = k ∨ v = l ∨ v = y ∨ v = z := fun v hv => by
    have h1 : y = w := by have h1 := all0 y hy; tauto
    have h2 := all0 v hv
    rw [← h1] at h2; tauto
  have blind : ¬ SeesOpaque (c r) z e ∧ ¬ SeesOpaque (c r) z f := by
    rcases one with ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩
    · exact ⟨sixGoalInsideMoves_hides b1 kz hk.1, sixGoalInsideMoves_hides b2 yz hy.2⟩
    · exact ⟨sixGoalInsideMoves_hides b2 yz hy.1, sixGoalInsideMoves_hides b1 lz' hl.2⟩
  have Q := Q.resolve_right fun h => (h.1 z hz.1 hz.2).elim blind.1 blind.2
  have mid : o * c r l 0 < o * c r y 0 ∧ o * c r y 0 < o * c r k 0 ∧ c r y 1 < c r k 1 := by
    obtain ⟨s, hs, es⟩ := hr.step r
    have low := P.low z hz.1 hz.2
    rw [ee] at low
    rw [es] at hm low
    obtain ⟨z0, z1⟩ := H.strict hz.1 hz.2
    rcases one with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · obtain ⟨g1, g2⟩ := sixGoalEndsLate_beyond hχ hp H four hs (Rr.D z hz.1 hz.2) hz hk hl hy lz zk lev yz yk yl b1 b2 b3 hm low
      exact ⟨g1, by linarith [(sixGoalEndsLate_cols b2 z0).2], g2⟩
    · obtain ⟨g1, g2⟩ := sixGoalEndsLate_beyond (o := -o) hχ hp (Pair.swap H) (by rw [sixGoalInsideMoves_innerSwap]; exact four) hs ((fiveQuiet_disc_swap H.lev.symm).1 (Rr.D z hz.1 hz.2)) hz.symm hl.symm hk.symm hy.symm (by linarith) (by linarith) lev.symm yz yl yk
        b1 b2 b3 hm (by rw [H.lev]; exact low)
      exact ⟨by linarith [(sixGoalEndsLate_cols (o := -o) b2 (by linarith)).2], by linarith, by rw [lev]; exact g2⟩
  obtain ⟨m1, m2, m3⟩ := mid
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  have firstR : ∀ v, v ≠ e → v ≠ f → v ≠ k → o * c r v 0 < o * c r k 0 := fun v v1 v2 v3 => by
    rcases all v ⟨v1, v2⟩ with g | g | g | g
    · exact absurd g v3
    all_goals rw [g]; linarith
  have lastR : ∀ v, v ≠ e → v ≠ f → v ≠ l → o * c r l 0 < o * c r v 0 := fun v v1 v2 v3 => by
    rcases all v ⟨v1, v2⟩ with g | g | g | g
    · rw [g]; linarith
    · exact absurd g v3
    all_goals rw [g]; linarith
  have kc : ¬ OnCirc (c r e) (c r f) (c r k) := by
    rcases one with ⟨b1, -, -⟩ | ⟨b1, b2, -⟩
    · exact (sixGoalReturns_between hp H (Rr.D z hz.1 hz.2) (le_of_eq ce) hz.1 b1).2.2
    have jc := (sixGoalReturns_between hp H (Rr.D z hz.1 hz.2) (le_of_eq cf) hz.2 b1).2.2
    intro ic
    -- the last round in which anybody moved
    have ku := (S.off (R u le_rfl ur).H hk.1 hk.2).2
    obtain ⟨t, ut, tr, t1, t2⟩ := sixGoalEndsLate_last c (r - u) u r (by omega) fun h => ku (by rw [h]; exact ic)
    obtain ⟨s, C, N⟩ := Q t ut tr
    have Rt := R t ut tr.le
    have e1 := C.R.ee
    have e2 := C.R.ef
    rw [← t2] at b1 b2 ic jc lev m3 zl firstR lastR
    rw [e1, e2] at ic jc
    have far := S.far
    rw [← Rt.ee, ← Rt.ef] at far
    exact sixGoalEndsMovingShared_last C N (S.third Rt) (fun v w hv hw vj wj vw last v0 w0 => Rt.two S hl hv hw vj wj vw last v0 w0)
      (fun x hx xj last x0 mx mj => (Rt.joint S C hl hz lz'.symm yz.symm (fun v hv => by have := all v hv; tauto) (firstR z hz.1 hz.2 kz.symm) jc (by rw [← lev]; exact zl) b1 b2 hx xj last x0 mx mj).elim) hk hl hy hz kl yk yl kz.symm lz'.symm yz all firstR lastR ic jc lev (by rw [← lev]; exact m3) (by rw [← lev]; exact zl) b1 b2
      (by by_contra no; push Not at no; exact t1 (funext no).symm)
  have top := sixGoalEndsShared_back Q hk fun v v1 v2 => by
    by_cases h : v = k
    · rw [h]
    · exact (firstR v v1 v2 h).le
  -- the landing is over a robot with the bound of a near one
  have t1 := S.bound R Q r ur le_rfl k hk (top r ur le_rfl) kc
  have hx' := sixGoalInside_cols lev ho hx (by linarith)
  rw [sixGoalEndsLate_disc ho lev] at hx
  refine out ?_
  rw [sixGoalEndsLate_disc ho H.lev.symm]
  have t3 := (H.strict hk.1 hk.2).2
  have far := S.far
  rw [← Rr.ee, ← Rr.ef] at far
  have wl : 9 * (o * c r e 0 - o * c r l 0) ≤ 16 * W := by
    by_cases lc : OnCirc (c r e) (c r f) (c r l)
    · exfalso
      have dk := Rr.D k hk.1 hk.2
      have w1 := S.wide Rr l hl.1 hl.2
      rw [sixGoalEndsLate_disc ho H.lev.symm, lev] at dk
      rw [sixGoalEndsLate_circ ho H.lev.symm] at lc
      have : 0 < (o * c r k 0 - o * c r l 0) * ((o * c r e 0 - o * c r f 0) - (o * c r e 0 - o * c r k 0) - (o * c r e 0 - o * c r l 0)) := mul_pos (by linarith) (by linarith [S.W0])
      nlinarith
    · exact S.loose Rr hl lastR lc
  have W0 := S.W0
  have fin := sixGoalEndsLow_keepReal (D := 4 * W / 3) (A := o * c r e 0 - o * c r k 0) (u := o * c r k 0 - o * c (r + 1) z 0) (v := o * c (r + 1) z 0 - o * c r l 0) (d := c r k 1 - c r e 1) (s := c (r + 1) z 1 - c r k 1) (X := o * c r e 0 - o * c (r + 1) z 0)
    (Y := (o * c r e 0 - o * c r f 0) - (o * c r e 0 - o * c (r + 1) z 0)) (by linarith) (by linarith) (by linarith [hx'.2]) (by linarith [hx'.1]) (t1.trans (le_of_eq (by ring))) (hx.trans (le_of_eq (by ring))) (by linarith) (by linarith)
  rwa [show c r k 1 - c r e 1 + (c (r + 1) z 1 - c r k 1) = c (r + 1) z 1 - c r e 1 by ring] at fin

/-- **After such a way out nobody leaves the disc any more, and the ends rest**, as long as `Goal3` does not come. -/
theorem sixGoalEndsMovingThree_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsMovingThreeStart W o (c u) e f a b) (P : ∀ r, u ≤ r → Pair o (c r) e f) (never : ∀ r, u ≤ r → ¬ Goal3 n m col (c r)) :
    ∀ r, u ≤ r → (∀ t, u ≤ t → t ≤ r → SixGoalEndsMovingThreeAt W o (c u) (c t) e f a b) ∧ (SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact ⟨fun t h1 h2 => by rw [le_antisymm h2 h1]; exact S.at (P u le_rfl), Or.inl fun t h1 h2 => by omega⟩
  | succ r h ih =>
    obtain ⟨R, Q⟩ := ih
    have Rr := R r h le_rfl
    obtain ⟨ee, ef⟩ := sixGoalEndsLate_endsRest hχ hr Rr.H (P (r + 1) (by omega)) Rr.D S.ai
    obtain ⟨s, hs, es⟩ := hr.step r
    have C : SixGoalInsideMovesClean χ col (σ r) s o (c r) (c (r + 1)) e f := ⟨⟨hχ, hr.inj r, hs, es, Rr.H, P (r + 1) (by omega), ee, ef⟩, hr.inj (r + 1), four, Rr.D,
      fun z z1 z2 => sixGoalEndsMovingThree_noExit hχ hr four S h R (P (r + 1) (by omega)) Q ee ⟨z1, z2⟩, sixGoalEndsLate_loose Rr.H Rr.D (never r h), fun v v1 v2 v3 v4 => absurd v4 (Rr.irr v v1 v2 v3)⟩
    obtain ⟨N, K⟩ := Rr.next S C
    refine ⟨fun t h1 h2 => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le h2 with g | g
      · rw [g]; exact N
      · exact R t h1 (by omega)
    · rcases Q with Q | Q
      · refine K.imp (fun K t h1 h2 => ?_) id
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 h2) with g | g
        · subst g; exact ⟨s, C, K⟩
        · exact Q t h1 g
      · exact Or.inr (C.dead Q)

end Stay

/-! ## How far the end goes -/

section Far

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {o δ : ℝ} {e f v : Fin n} {A : Finset (Fin n)}

/-- **How far an end goes out**: `W` is the distance of the ends, the end sees all robots of `A`, and `v`, between the ends; no robot is deeper than `δ`.  The new distance is at least `W + (|A| + 2) (W + depth of v)` and at most `W + n (W + δ)`.  In the frame of the end.
The proof follows `sixGoalEndsMovingShared_rule`, which has two robots in the place of `A`. -/
theorem sixGoalEndsMovingThree_rule (hm : 0 < m) (H : Pair o q e f) (hq : Function.Injective q)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨ (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hA : ∀ w ∈ A, w ≠ e ∧ w ≠ f ∧ SeesOpaque q e w) (hv : v ≠ e ∧ v ≠ f) (sv : SeesOpaque q e v) (hδ : ∀ j, q e 1 - q j 1 ≤ δ) (out : o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) :
    (o * q e 0 - o * q f 0) + (A.card + 2) * ((o * q e 0 - o * q f 0) + (q e 1 - q v 1)) ≤ o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 - o * q f 0 ∧
      o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 - o * q f 0 ≤ (o * q e 0 - o * q f 0) + n * ((o * q e 0 - o * q f 0) + δ) := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have hvS : q v ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨v, hv.1, sv, rfl⟩
  have hS : ((globalView col q e).image Prod.fst).Nonempty := ⟨_, hfS⟩
  have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_cases h : j = f
    · rw [h, H.lev]
    · exact (H.low j hj h).le
  have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧ ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
    refine ⟨fun y hy h => ?_, hle⟩
    have h2 := hle y hy
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    rcases H.he j hj with h' | ⟨-, h'⟩
    · rw [h] at h'; exact lt_irrefl _ h'
    · linarith
  have hend : ∀ y ∈ (globalView col q e).image Prod.fst, -o * q f 0 ≤ -o * y 0 → y = q f := fun y hy h => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_contra hne
    have hjf : j ≠ f := fun h => hne (by rw [h])
    rcases H.hf j hjf with h' | ⟨-, h'⟩
    · linarith
    · have := H.low j hj hjf; rw [H.lev] at h'; linarith
  obtain ⟨T, hTd⟩ : ∃ T, T = insert (q e) ((globalView col q e).image Prod.fst) := ⟨_, rfl⟩
  have eT : q e ∈ T := by rw [hTd]; exact Finset.mem_insert_self _ _
  have fT : q f ∈ T := by rw [hTd]; exact Finset.mem_insert_of_mem hfS
  have vT : q v ∈ T := by rw [hTd]; exact Finset.mem_insert_of_mem hvS
  have mT : ∀ y ∈ T, ∃ j, y = q j := fun y hy => by
    rw [hTd] at hy
    rcases Finset.mem_insert.1 hy with h | h
    · exact ⟨e, h⟩
    · obtain ⟨j, -, -, h⟩ := mem_vis.1 h; exact ⟨j, h.symm⟩
  have inn : ∀ y ∈ T, o * y 0 ≤ o * q e 0 ∧ o * q f 0 ≤ o * y 0 ∧ y 1 ≤ q e 1 ∧ q e 1 - y 1 ≤ δ := fun y hy => by
    obtain ⟨j, rfl⟩ := mT y hy
    refine ⟨?_, ?_, ?_, hδ j⟩
    all_goals
      by_cases h1 : j = e
      · subst h1; first | exact le_rfl | exact H.lt.le
      by_cases h2 : j = f
      · subst h2; first | exact le_rfl | exact H.lt.le | exact H.lev.le
      first
      | exact (H.strict h1 h2).2.le
      | exact (H.strict h1 h2).1.le
      | exact (H.low j h1 h2).le
  have neT : T.Nonempty := ⟨_, eT⟩
  have c1 : ((A.card : ℝ) + 2) ≤ T.card := by
    have sub : (insert e (insert f A)).image q ⊆ T := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_insert] at hy
      obtain ⟨j, rfl | rfl | h, rfl⟩ := hy
      · exact eT
      · exact fT
      · obtain ⟨h1, -, h3⟩ := hA j h
        rw [hTd]; exact Finset.mem_insert_of_mem (mem_vis.2 ⟨j, h1, h3, rfl⟩)
    have := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hq, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]; exact ⟨H.ne.symm, fun h => (hA e h).1 rfl⟩), Finset.card_insert_of_notMem fun h => (hA f h).2.1 rfl] at this
    exact_mod_cast this
  have c2 : (T.card : ℝ) ≤ n := by
    have sub : T ⊆ Finset.univ.image q := fun y hy => by
      obtain ⟨j, rfl⟩ := mT y hy; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  obtain ⟨y1, m1, k1⟩ := highOf_mem neT fun y : P => y 0
  obtain ⟨y2, m2, k2⟩ := lowOf_mem neT fun y : P => y 0
  obtain ⟨y3, m3, k3⟩ := highOf_mem neT fun y : P => y 1
  obtain ⟨y4, m4, k4⟩ := lowOf_mem neT fun y : P => y 1
  have l1 := Distinct.lowOf_le eT fun y : P => y 0
  have l2 := Distinct.le_highOf eT fun y : P => y 0
  have l3 := Distinct.lowOf_le fT fun y : P => y 0
  have l4 := Distinct.le_highOf fT fun y : P => y 0
  have l6 := Distinct.le_highOf eT fun y : P => y 1
  have l7 := Distinct.lowOf_le vT fun y : P => y 1
  simp only at k1 k2 k3 k4 l1 l2 l3 l4 l6 l7
  have i1 := inn y1 m1
  have i2 := inn y2 m2
  have i3 := inn y3 m3
  have i4 := inn y4 m4
  have hlt := H.lt
  have hvl := (inn _ vT).2.2.1
  have s1 : (o * q e 0 - o * q f 0) + (q e 1 - q v 1) ≤ span T ∧ span T ≤ (o * q e 0 - o * q f 0) + δ := by
    unfold span
    rcases H.ho with ho | ho <;> rw [ho] at i1 i2 hlt ⊢ <;> constructor <;> linarith
  have b1 : ((A.card : ℝ) + 2) * ((o * q e 0 - o * q f 0) + (q e 1 - q v 1)) ≤ T.card * span T := mul_le_mul c1 s1.1 (by linarith) (Nat.cast_nonneg _)
  have b2 : (T.card : ℝ) * span T ≤ n * ((o * q e 0 - o * q f 0) + δ) := mul_le_mul c2 s1.2 (by linarith [s1.1]) (Nat.cast_nonneg _)
  revert out
  unfold endRule5
  rw [ite_eq_left hc]
  rcases hT with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · obtain ⟨r1, r2⟩ := right_mem hS
    have hr : rightEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q e 0 < q f 0 := by linarith
    rw [ite_eq_left h, hr]
    by_cases hW : Wide5 (q e) (q f) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW, ← hTd]
      have h7 : farL T 0 = lowOf T (fun y : P => y 0) - T.card * span T := rfl
      rw [h7]
      exact fun _ => ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hW]
      intro h'
      unfold endDest3 at h'
      split_ifs at h' with hL
      · exact absurd h' (not_lt.2 (end_go hm (Or.inl ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd h' (lt_irrefl _)
  · obtain ⟨r1, r2⟩ := left_mem hS
    have hr : leftEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q f 0 < q e 0 := by linarith
    rw [ite_eq_right h, hr]
    by_cases hW : Wide5 (q f) (q e) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW, ← hTd]
      have h7 : farR T 0 = highOf T (fun y : P => y 0) + T.card * span T := rfl
      rw [h7]
      exact fun _ => ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hW]
      intro h'
      unfold endDest3 at h'
      split_ifs at h' with hL
      · exact absurd h' (not_lt.2 (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd h' (lt_irrefl _)

/-- The same for a round, by the text of `sixGoalEndsMovingShared_deep`. -/
theorem sixGoalEndsMovingThree_far {τ : Set (Fin n)} {s : Fin n → ℝ} (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (hA : ∀ w ∈ A, w ≠ e ∧ w ≠ f ∧ SeesOpaque p e w) (hv : v ≠ e ∧ v ≠ f) (sv : SeesOpaque p e v)
    (hδ : ∀ j, p e 1 - p j 1 ≤ δ) (out : o * p e 0 < o * step5 χ n m col τ s p e 0) :
    (o * p e 0 - o * p f 0) + (A.card + 2) * ((o * p e 0 - o * p f 0) + (p e 1 - p v 1)) ≤ o * step5 χ n m col τ s p e 0 - o * p f 0 ∧
      o * step5 χ n m col τ s p e 0 - o * p f 0 ≤ (o * p e 0 - o * p f 0) + n * ((o * p e 0 - o * p f 0) + δ) := by
  have hσ : e ∈ τ := by
    by_contra h
    rw [show step5 χ n m col τ s p e = p e from ite_eq_right h] at out
    exact lt_irrefl _ out
  have hq := fl_inj (hs e) hp
  have G := H.flip (hs e)
  have hT : (o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
      (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧ ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have h := G.he
    have hl := G.lt
    rcases G.ho with h1 | h1
    · rw [h1] at h hl
      refine Or.inr ⟨h1, (term_iff hq).2.2 h, fun h' => ?_⟩
      have := ((term_iff hq).1.1 h').le f
      linarith
    · rw [h1] at h
      exact Or.inl ⟨h1, (term_iff hq).1.2 h⟩
  have e1 : step5 χ n m col τ s p e = Program.flip (s e) (endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e) ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have : step5 χ n m col τ s p e = Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
      rw [← dest5 (hs e)]; exact ite_eq_left hσ
    rw [this]; unfold rule5By
    rw [ite_eq_left (hT.imp (fun h => h.2) fun h => h.2.1)]
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  have h2 := sixGoalEndsMovingThree_rule (col := col) (A := A) (δ := δ) (col e).pos G hq hT (fun w hw => ⟨(hA w hw).1, (hA w hw).2.1, (sees_flip (hs e) p e w).2 (hA w hw).2.2⟩) hv ((sees_flip (hs e) p e v).2 sv) (fun j => by simp only [flip_one']; exact hδ j)
  rw [e1, e3] at out ⊢
  simp only [flip_zero', flip_one', e2] at h2
  exact h2 out

end Far

/-! ## The way out itself -/

section Out

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f i j v : Fin n} {s : ℕ}

/-- **Exactly two robots share the outermost column next to an end that moved**, after the round from `p` to `q`. -/
def SixGoalEndsMovingThreeTwo (p q : Config n) (a b : Fin n) : Prop :=
  (q b ≠ p b → ∃ i ∈ fiveQuietInner a b, ∃ j ∈ fiveQuietInner a b, i ≠ j ∧ q i 0 = q j 0 ∧ ∀ v ∈ fiveQuietInner a b, v ≠ i → v ≠ j → q v 0 < q i 0) ∧
    (q a ≠ p a → ∃ i ∈ fiveQuietInner a b, ∃ j ∈ fiveQuietInner a b, i ≠ j ∧ q i 0 = q j 0 ∧ ∀ v ∈ fiveQuietInner a b, v ≠ i → v ≠ j → q i 0 < q v 0)

/-- **A condition on a ROUND, from `p` to `q`**: the distance of the ends grows at least by the factor 52/9, and exactly two robots share the outermost column next to an end that moved. -/
def SixGoalEndsMovingThreeFar (p q : Config n) (a b : Fin n) : Prop := 52 * (p b 0 - p a 0) ≤ 9 * (q b 0 - q a 0) ∧ SixGoalEndsMovingThreeTwo p q a b

/-- **What is left of a late way out of one end**: three or four robots share the outermost column next to the end that moved, or exactly two and the distance of the ends grew by less than the factor 52/9. -/
def SixGoalEndsMovingThreeLeft (p q : Config n) (a b : Fin n) : Prop := SixGoalEndsMovingSharedLeft p q a b ∧ ¬ SixGoalEndsMovingThreeFar p q a b

/-- The new residual is contained in the old one, for the same round. -/
theorem sixGoalEndsMovingThree_smaller (h : SixGoalEndsMovingThreeLeft p q a b) : SixGoalEndsMovingSharedLeft p q a b := h.1

/-- The condition of `SixGoalEndsMovingShared.lean` implies the new one. -/
theorem sixGoalEndsMovingThree_wider (H : Pair (-1) p a b) (h : SixGoalEndsMovingSharedFar p q a b) : SixGoalEndsMovingThreeFar p q a b := ⟨by linarith [h.1, H.lt], h.2⟩

/-- **A condition on ONE state**: the end `e` sees at most two of the robots between the ends, and if it sees two, the depth of each robot it sees is less than 7/36 of the distance of the ends. -/
def SixGoalEndsMovingThreeFew (p : Config n) (e f : Fin n) : Prop :=
  ∀ A : Finset (Fin n), (∀ w ∈ A, w ≠ e ∧ w ≠ f ∧ SeesOpaque p e w) → A.card ≤ 2 ∧ (A.card = 2 → ∀ v ∈ A, 36 * (p e 1 - p v 1) < 7 * |p e 0 - p f 0|)

/-- **An end that is not in the state `SixGoalEndsMovingThreeFew` goes out at least by the factor 52/9.** -/
theorem sixGoalEndsMovingThree_grow (hr : Run (step5 χ) col σ c) (H : Pair o (c s) e f) (ef : c (s + 1) f = c s f) (out : o * c s e 0 < o * c (s + 1) e 0) (F : ¬ SixGoalEndsMovingThreeFew (c s) e f) :
    52 * (o * c s e 0 - o * c s f 0) ≤ 9 * (o * c (s + 1) e 0 - o * c (s + 1) f 0) := by
  obtain ⟨t, ht, es⟩ := hr.step s
  have W0 := H.lt
  have wa : |c s e 0 - c s f 0| = o * c s e 0 - o * c s f 0 := by
    rcases H.ho with ho | ho <;> rw [ho] at W0 ⊢
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ, ∀ j, c s e 1 - c s j 1 ≤ δ :=
    ⟨∑ j, |c s e 1 - c s j 1|, fun j => (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |c s e 1 - c s j 1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))⟩
  have out' := out
  rw [es] at out'
  have key : ∀ (A : Finset (Fin n)) (v : Fin n), (∀ w ∈ A, w ≠ e ∧ w ≠ f ∧ SeesOpaque (c s) e w) → v ∈ A →
      (o * c s e 0 - o * c s f 0) + (A.card + 2) * ((o * c s e 0 - o * c s f 0) + (c s e 1 - c s v 1)) ≤ o * c (s + 1) e 0 - o * c (s + 1) f 0 := fun A v hA hv => by
    have := (sixGoalEndsMovingThree_far (hr.inj s) H ht hA ⟨(hA v hv).1, (hA v hv).2.1⟩ (hA v hv).2.2 hδ out').1
    rw [← es] at this
    rw [ef]; exact this
  unfold SixGoalEndsMovingThreeFew at F
  push Not at F
  obtain ⟨A, hA, F⟩ := F
  by_cases h3 : A.card ≤ 2
  · obtain ⟨c2, v, hv, d⟩ := F h3
    have := key A v hA hv
    rw [wa] at d
    rw [c2] at this
    push_cast at this
    linarith
  · obtain ⟨v, hv⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    have := key A v hA hv
    have low := H.low v (hA v hv).1 (hA v hv).2.1
    have h3' : (3 : ℝ) ≤ A.card := by exact_mod_cast (by omega : 3 ≤ A.card)
    nlinarith [mul_le_mul_of_nonneg_right h3' (by linarith : 0 ≤ (o * c s e 0 - o * c s f 0) + (c s e 1 - c s v 1))]


/-- **From the way out to the state after it**, for the end `e` that rests. -/
theorem sixGoalEndsMovingThree_start (H : Pair o (c s) e f) (K : Pair o (c (s + 1)) e f) (ee : c (s + 1) e = c s e) (far : 52 * (o * c s e 0 - o * c s f 0) ≤ 9 * (o * c (s + 1) e 0 - o * c (s + 1) f 0)) (N : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c s v))
    (land : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c (s + 1) v) ∨ ∃ k l, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ o * c s l 0 < o * c s k 0 ∧ c s k 1 = c s l 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v))
    (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (ij : i ≠ j) (tie : c (s + 1) i 0 = c (s + 1) j 0) (rest : ∀ v, v ≠ e → v ≠ f → v ≠ i → v ≠ j → o * c (s + 1) i 0 < o * c (s + 1) v 0) :
    SixGoalEndsMovingThreeStart (o * c s e 0 - o * c s f 0) o (c (s + 1)) e f i j := by
  have W0 : 0 < o * c s e 0 - o * c s f 0 := by linarith [H.lt]
  have G : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 4 o (c s e) (c s f) (c (s + 1) v) := fun v v1 v2 => by
    rcases land v v1 v2 with ⟨g1, g2, g3, g4⟩ | ⟨k, l, hk, hl, c1, lev, D⟩
    · exact ⟨g1.trans (by nlinarith [mul_nonneg W0.le g3]), g2.trans (by nlinarith [mul_nonneg W0.le (sub_nonneg.2 g4)]), g3, g4⟩
    · exact sixGoalEndsLate_overNear H.ho (N k hk.1 hk.2) (N l hl.1 hl.2) lev c1 D
  refine ⟨W0, far, fun v v1 v2 => ⟨by linarith [(K.strict v1 v2).2], ?_⟩, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).1, fun v v1 v2 => ?_, hi, hj, ij, tie, rest⟩
  swap
  · obtain ⟨g1, g2, -, -⟩ := G v v1 v2
    rw [ee]; nlinarith
  obtain ⟨-, g2, -, g4⟩ := G v v1 v2
  have low := K.low v v1 v2
  rw [ee] at low ⊢
  refine lt_of_le_of_ne g4 fun h => ?_
  rw [h, sub_self, mul_zero] at g2
  nlinarith [sq_nonneg (c (s + 1) v 1 - c s e 1)]

/-- **The state after a late way out of one end**, for both ends. -/
theorem sixGoalEndsMovingThree_begin (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b) (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsMovingThreeFar (c s) (c (s + 1)) a b) :
    ∃ W i j, SixGoalEndsMovingThreeStart W (-1) (c (s + 1)) a b i j ∨ SixGoalEndsMovingThreeStart W 1 (c (s + 1)) b a i j := by
  have land : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c (s + 1) v) ∨ ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c s k 0 < c s l 0 ∧ c s k 1 = c s l 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v) := fun v hv => by
    by_cases hm : c (s + 1) v = c s v
    · rw [hm]; exact Or.inl (N v hv)
    rcases sixGoalEndsReturn_land hχ hr four.le H hv hm with h | ⟨-, -, k, hk, l, hl, h1, h2, h3, -, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, l, hl, h1.trans h2, h3, h⟩
    · exact absurd ⟨v, hv, hm, Or.inl h⟩ L
  obtain ⟨W, I1, I2⟩ := I
  rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · obtain ⟨i, hi, j, hj, ij, t, l⟩ := I1 eb
    exact ⟨_, i, j, Or.inl (sixGoalEndsMovingThree_start H K ea (by linarith) (fun v v1 v2 => sixGoalEndsLate_nearL (N v (fiveQuiet_inner.2 ⟨v1, v2⟩))) (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v1, v2⟩)).imp sixGoalEndsLate_nearL
      fun ⟨k, hk, l, hl, h1, h2, h3⟩ => ⟨k, l, fiveQuiet_inner.1 hk, fiveQuiet_inner.1 hl, by linarith, h2, h3⟩) (fiveQuiet_inner.1 hi) (fiveQuiet_inner.1 hj) ij t fun v v1 v2 v3 v4 => by linarith [l v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3 v4])⟩
  · obtain ⟨i, hi, j, hj, ij, t, l⟩ := I2 ea
    have H' : Pair 1 (c s) b a := by have := Pair.swap H; rwa [neg_neg] at this
    have K' : Pair 1 (c (s + 1)) b a := by have := Pair.swap K; rwa [neg_neg] at this
    exact ⟨_, i, j, Or.inr (sixGoalEndsMovingThree_start H' K' eb (by linarith) (fun v v1 v2 => sixGoalEndsLate_nearR H.lev.symm (N v (fiveQuiet_inner.2 ⟨v2, v1⟩))) (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v2, v1⟩)).imp (sixGoalEndsLate_nearR H.lev.symm)
      fun ⟨k, hk, l, hl, h1, h2, h3⟩ => ⟨l, k, (fiveQuiet_inner.1 hl).symm, (fiveQuiet_inner.1 hk).symm, by linarith, h2.symm, (fiveQuiet_disc_swap h2).1 h3⟩) (fiveQuiet_inner.1 hi).symm (fiveQuiet_inner.1 hj).symm ij t fun v v1 v2 v3 v4 => by
        linarith [l v (fiveQuiet_inner.2 ⟨v2, v1⟩) v3 v4])⟩

end Out

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **`Goal3` after ONE late way out of one end with a SHARED outermost column next to the end that moved**: all four were near before it, no landing of this round is low, exactly one end moves, exactly two robots share this column after it, the distance of the ends grows at least by the factor 52/9, and the two ends stay a `Pair`. -/
theorem sixGoalEndsMovingThree_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsMovingThreeFar (c s) (c (s + 1)) a b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  have four := sixGoalEndsNever_card (P s le_rfl).ne.symm
  obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never (s + 1) le_rfl
  rw [sixGoalEndsMove_who (P r (by omega))] at Mr
  obtain ⟨W, i, j, S | S⟩ := sixGoalEndsMovingThree_begin hχ hr four (P s le_rfl) (P (s + 1) (by omega)) N L M I
  · have R := (sixGoalEndsMovingThree_stay hχ hr four S (fun r h => P r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P (r + 1) (by omega)) R.D S.ai
    exact Mr.elim (fun h => h h1) fun h => h h2
  · have P' : ∀ r, s ≤ r → Pair 1 (c r) b a := fun r h => by have := Pair.swap (P r h); rwa [neg_neg] at this
    have R := (sixGoalEndsMovingThree_stay hχ hr (by rw [sixGoalInsideMoves_innerSwap]; exact four) S (fun r h => P' r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P' (r + 1) (by omega)) R.D S.ai
    exact Mr.elim (fun h => h h2) fun h => h h1

/-- **`Goal3` after one late way out of one end, unless it is in the new residual** `SixGoalEndsMovingThreeLeft`. -/
theorem sixGoalEndsMovingThree_reduce (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) : (∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r)) ∨ SixGoalEndsMovingThreeLeft (c s) (c (s + 1)) a b := by
  by_cases I : SixGoalEndsSharedFree (c s) (c (s + 1)) a b
  · exact Or.inl (sixGoalEndsShared_goal hχ hr P N L M I)
  by_cases F : SixGoalEndsMovingThreeFar (c s) (c (s + 1)) a b
  · exact Or.inl (sixGoalEndsMovingThree_goal hχ hr P N L M F)
  · exact Or.inr ⟨⟨⟨M, I⟩, fun h => F (sixGoalEndsMovingThree_wider (P s le_rfl) h)⟩, F⟩

/-- **What every late way out looks like in a run without `Goal3`** with the same ends and always at least three of the four in the disc: BOTH ends move, or the round is in the new residual. -/
theorem sixGoalEndsMovingThree_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ s, S ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → (c (s + 1) a ≠ c s a ∧ c (s + 1) b ≠ c s b) ∨ SixGoalEndsMovingThreeLeft (c s) (c (s + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have low : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) low
  obtain ⟨S', TS', G'⟩ := sixGoalEndsShared_both hχ hr P three never
  refine ⟨max S S', by omega, fun s hs M => (G' s (by omega) M).imp id fun h => ?_⟩
  refine (sixGoalEndsMovingThree_reduce hχ hr (fun r h => P r (by omega)) (G s (by omega)).1 (low s (by omega)) h.1).resolve_left ?_
  rintro ⟨r, r1, r2⟩
  exact never r (by omega) r2

end Six

section Three

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {T : ℕ}

/-- **`Goal3` from round `T` on**, if no way out moves both ends and none is in the new residual. -/
theorem sixGoalEndsMovingThree_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card)
    (one : ∀ r, T ≤ r → ¬ (c (r + 1) a ≠ c r a ∧ c (r + 1) b ≠ c r b)) (left : ∀ r, T ≤ r → ¬ SixGoalEndsMovingThreeLeft (c r) (c (r + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨S, TS, G⟩ := sixGoalEndsMovingThree_both hχ hr P three never
  obtain ⟨r, r1, M⟩ := sixGoalEndsReturn_busy hχ hr never S TS
  exact (G r r1 M).elim (one r (by omega)) (left r (by omega))

end Three

/-! ## The residual and the state before the way out -/

section State

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **A round of the new residual with exactly two robots in the shared column starts in a state in which the end that moves sees few robots**: at most two of the four, and if two, both less deep than 7/36 of the distance of the ends. -/
theorem sixGoalEndsMovingThree_few (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (h : SixGoalEndsMovingThreeLeft (c s) (c (s + 1)) a b) (two : SixGoalEndsMovingThreeTwo (c s) (c (s + 1)) a b) :
    (c (s + 1) b ≠ c s b → SixGoalEndsMovingThreeFew (c s) b a) ∧ (c (s + 1) a ≠ c s a → SixGoalEndsMovingThreeFew (c s) a b) := by
  have four := sixGoalEndsNever_card H.ne.symm
  obtain ⟨y, hy⟩ : (fiveQuietInner a b).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨-, a0, b0, a1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hy)
  have b1 : c (s + 1) b 1 = c s b 1 := by rw [K.lev, a1, H.lev]
  have H' : Pair 1 (c s) b a := by have := Pair.swap H; rwa [neg_neg] at this
  constructor
  · intro mb
    by_contra F
    have ea : c (s + 1) a = c s a := (h.1.1.1.elim (fun g => g.1) fun g => absurd g.2 mb)
    have := sixGoalEndsMovingThree_grow hr H' ea (by linarith [lt_of_le_of_ne b0 fun g => mb (P_ext g.symm b1)]) F
    exact h.2 ⟨by linarith, two⟩
  · intro ma
    by_contra F
    have eb : c (s + 1) b = c s b := (h.1.1.1.elim (fun g => absurd g.1 ma) fun g => g.2)
    have := sixGoalEndsMovingThree_grow hr H eb (by linarith [lt_of_le_of_ne a0 fun g => ma (P_ext g a1)]) F
    exact h.2 ⟨by linarith, two⟩

/-- **What every late way out looks like in a run without `Goal3`**, with the state before it: BOTH ends move; or not exactly two robots share the column next to the end that moved (the number is not stated here); or the end that moved saw few robots. -/
theorem sixGoalEndsMovingThree_open (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ s, S ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → (c (s + 1) a ≠ c s a ∧ c (s + 1) b ≠ c s b) ∨ (SixGoalEndsMovingThreeLeft (c s) (c (s + 1)) a b ∧
      (SixGoalEndsMovingThreeTwo (c s) (c (s + 1)) a b → (c (s + 1) b ≠ c s b → SixGoalEndsMovingThreeFew (c s) b a) ∧ (c (s + 1) a ≠ c s a → SixGoalEndsMovingThreeFew (c s) a b))) := by
  obtain ⟨S, TS, G⟩ := sixGoalEndsMovingThree_both hχ hr P three never
  exact ⟨S, TS, fun s hs M => (G s hs M).imp id fun h => ⟨h, sixGoalEndsMovingThree_few hχ hr (P s (by omega)) (P (s + 1) (by omega)) h⟩⟩

end State


/-! ## An example -/

section Occurs

/-- Six places: the ends `0`, `1` at the distance 100; `3` and `5` share the outermost column next to `1`; `3` is outside the disc over the ends; all are nearly level. -/
def sixGoalEndsMovingThreeCfg : Config 6 := fun i => ![!₂[0, 0], !₂[100, 0], !₂[25, -6/5], !₂[4999/50, -3/2], !₂[50, -1], !₂[4999/50, -1]] i

theorem sixGoalEndsMovingThree_cfg :
    (sixGoalEndsMovingThreeCfg 0 0 = 0 ∧ sixGoalEndsMovingThreeCfg 0 1 = 0) ∧ (sixGoalEndsMovingThreeCfg 1 0 = 100 ∧ sixGoalEndsMovingThreeCfg 1 1 = 0) ∧ (sixGoalEndsMovingThreeCfg 2 0 = 25 ∧ sixGoalEndsMovingThreeCfg 2 1 = -6/5) ∧
    (sixGoalEndsMovingThreeCfg 3 0 = 4999/50 ∧ sixGoalEndsMovingThreeCfg 3 1 = -3/2) ∧ (sixGoalEndsMovingThreeCfg 4 0 = 50 ∧ sixGoalEndsMovingThreeCfg 4 1 = -1) ∧ (sixGoalEndsMovingThreeCfg 5 0 = 4999/50 ∧ sixGoalEndsMovingThreeCfg 5 1 = -1) := by
  simp [sixGoalEndsMovingThreeCfg]

/-- **The new residual is strictly smaller**, for every choice: there is a fair run of six robots of one colour whose first round is a way out of one end, all four robots between the ends are near before it, no landing is low, the round IS in the old residual `SixGoalEndsMovingSharedLeft` and NOT in the new one,
and `Goal3` holds neither before nor after the round. -/
theorem sixGoalEndsMovingThree_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ Pair (-1) (c 0) 0 1 ∧ Pair (-1) (c 1) 0 1 ∧
    (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 ∧ SixGoalEndsMovingSharedLeft (c 0) (c 1) 0 1 ∧ SixGoalEndsMovingThreeFar (c 0) (c 1) 0 1 ∧
    ¬ SixGoalEndsMovingThreeLeft (c 0) (c 1) 0 1 ∧ ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsMovingThree_cfg
  have inj : Function.Injective sixGoalEndsMovingThreeCfg := by
    intro i j hij
    have e0 := congrArg (fun y : P => y 0) hij
    have e1 := congrArg (fun y : P => y 1) hij
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [a0, b0, q0, l0, k0, y0] at e0; norm_num at e0; done)
      | (exfalso; simp only [y1, l1] at e1; norm_num at e1)
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ SixGoalEndsThree.sixGoalEndsThree_twice sixGoalEndsShared_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) inj
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsSharedSched (fun _ _ => 1) sixGoalEndsMovingThreeCfg := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsMovingThreeCfg := by rw [hc]; rfl
  rw [← hc] at hr
  have rest : ∀ i, i ≠ 1 → c 1 i = c 0 i := fun i h => run_rounds_idle hr 0 i fun h' => h h'
  rw [← c0] at a0 a1 b0 b1 q0 q1 l0 l1 k0 k1 y0 y1
  have P0 : Pair (-1) (c 0) 0 1 := fiveSettledRun_pair (by rw [a0, b0]; norm_num) (by rw [a1, b1]) fun j hj => by
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
    rw [a0, a1, b0]
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · rw [k0, k1]; norm_num
    · rw [y0, y1]; norm_num
  have P0' : Pair 1 (c 0) 1 0 := by have := Pair.swap P0; rwa [neg_neg] at this
  have s4 : SeesOpaque (c 0) 1 4 := by
    refine FiveLevel.sees_of_turn fun l h1 h2 => ?_
    unfold turn
    rw [b0, b1, k0, k1]
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, a1]; norm_num
    · exact absurd rfl h1
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · exact absurd rfl h2
    · rw [y0, y1]; norm_num
  have s5 : SeesOpaque (c 0) 1 5 := by
    refine FiveLevel.sees_of_turn fun l h1 h2 => ?_
    unfold turn
    rw [b0, b1, y0, y1]
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, a1]; norm_num
    · exact absurd rfl h1
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · rw [k0, k1]; norm_num
    · exact absurd rfl h2
  have s3 : SeesOpaque (c 0) 1 3 := by
    refine FiveLevel.sees_of_turn fun l h1 h2 => ?_
    unfold turn
    rw [b0, b1, l0, l1]
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, a1]; norm_num
    · exact absurd rfl h1
    · rw [q0, q1]; norm_num
    · exact absurd rfl h2
    · rw [k0, k1]; norm_num
    · rw [y0, y1]; norm_num
  have lt : (1 : ℝ) * c 0 1 0 < 1 * c 1 1 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0').2 ⟨rfl, 3, by decide, by decide, s3, ?_⟩
    unfold Cap; rw [a0, b0, b1, l0, l1]; norm_num
  obtain ⟨P1', b1', -⟩ := sixGoalEndsMove_outTo hχ hr P0' lt (by rw [rest 0 (by decide)])
  have P1 : Pair (-1) (c 1) 0 1 := Pair.swap P1'
  have far : 600 ≤ c 1 1 0 ∧ c 1 1 0 ≤ 709 := by
    obtain ⟨s, hs, es⟩ := hr.step 0
    rw [zero_add] at es
    rw [es] at lt ⊢
    have := sixGoalEndsMovingThree_far (A := {3, 4, 5}) (v := 3) (δ := 3 / 2) (hr.inj 0) P0' hs (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨by decide, by decide, s3⟩
      · exact ⟨by decide, by decide, s4⟩
      · exact ⟨by decide, by decide, s5⟩) (by decide) s3 (fun j => by
        rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [b1, a1]; norm_num
        · rw [b1]; norm_num
        · rw [b1, q1]; norm_num
        · rw [b1, l1]; norm_num
        · rw [b1, k1]; norm_num
        · rw [b1, y1]; norm_num) lt
    rw [a0, b0, b1, l1, show ({3, 4, 5} : Finset (Fin 6)).card = 3 by decide] at this
    push_cast at this
    constructor <;> linarith [this.1, this.2]
  have ne : c 1 1 ≠ c 0 1 := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  have out : ¬ InDisc (c 0 0) (c 0 1) (c 0 3) := by rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, l0, l1]; norm_num
  have i3 : (3 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i5 : (5 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have one : SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 := Or.inl ⟨rest 0 (by decide), ne⟩
  have F : SixGoalEndsMovingThreeFar (c 0) (c 1) 0 1 := by
    refine ⟨by rw [rest 0 (by decide), a0, b0]; linarith [far.1], fun _ => ⟨3, i3, 5, i5, by decide, by rw [rest 3 (by decide), rest 5 (by decide), l0, y0], fun v hv h3 h5 => ?_⟩, fun h => absurd (rest 0 (by decide)) h⟩
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rw [rest v j1, rest 3 (by decide), l0]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0]; norm_num
    · exact absurd rfl h3
    · rw [k0]; norm_num
    · exact absurd rfl h5
  have L : SixGoalEndsMovingSharedLeft (c 0) (c 1) 0 1 := by
    refine ⟨⟨one, fun h => ?_⟩, fun h => by have := h.1; rw [rest 0 (by decide), a0, b0] at this; linarith [far.2]⟩
    obtain ⟨j, hj, h⟩ := h.1 ne
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
    have h3 := h 3 i3
    have h5 := h 5 i5
    rw [rest j j1, rest 3 (by decide), l0] at h3
    rw [rest j j1, rest 5 (by decide), y0] at h5
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact j0 rfl
    · exact j1 rfl
    · have := h3 (by decide); rw [q0] at this; norm_num at this
    · have := h5 (by decide); rw [l0] at this; exact lt_irrefl _ this
    · have := h3 (by decide); rw [k0] at this; norm_num at this
    · have := h3 (by decide); rw [y0] at this; exact lt_irrefl _ this
  refine ⟨_, c, hr, P0, P1, fun v hv => ?_, ?_, one, L, F, fun h => h.2 F, FiveOutside.fiveOutside_goal P0 i3 out, ?_⟩
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    constructor <;> rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl j0
      | exact absurd rfl j1
      | (simp only [a0, a1, b0, q0, q1, l0, l1, k0, k1, y0, y1]; norm_num)
  · rintro ⟨z, hz, h, -⟩
    exact h (rest z (fiveQuiet_inner.1 hz).2)
  · rintro (h | ⟨⟨i, j, h⟩, -⟩)
    · obtain ⟨a', b', D, hC⟩ := h
      have E : Ends (c 1) 0 1 := ⟨fiveQuiet_lt P1, fun i ia ib => fiveQuiet_strict P1 (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩
      obtain ⟨e1, e2⟩ := TwoGrid.ends_unique E (TwoGrid.diam_ends D)
      have := onCirc_of_onC D (hC 2)
      rw [e1, e2, onCirc_iff (fiveQuiet_lt P1)] at this
      rw [rest 0 (by decide), rest 2 (by decide), a0, a1, q0, q1] at this
      linarith [far.1]
    · exact h rfl

end Occurs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingThree
