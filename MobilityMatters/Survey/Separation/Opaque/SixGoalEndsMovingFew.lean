module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingThree
public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared

/-!
# Six robots with the same two ends: a late way out of one end leads to `Goal3` when exactly two robots share the column next to the end that moved

Hub task #8014 (continues #7991, `Opaque/SixGoalEndsMovingThree.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).
No survey row is booked.

**PARTIAL: item (1) of the task in full, item (2) open.**  The file before leaves `SixGoalEndsMovingThreeLeft` open: exactly ONE end moves in a late way out, and in the column next to it there are three or four robots, or exactly two and the distance of the ends grows by less than the factor 52/9; the end then saw at most two robots (`SixGoalEndsMovingThreeFew`).
* **Exactly two robots there: SOLVED, for every choice** (`_goal`), with no condition on the factor or on what the end saw.
* **OPEN: three or four robots in the column** (item (2)).  Nothing about them is proved here except that they are what is left (`_many`).

The new residual is `SixGoalEndsMovingFewLeft`.  It lies in the old one (`_smaller`); a round that is in the old one and not in the new one leads to `Goal3` under the hypotheses of `_goal`; and it is strictly smaller: an admitted run has such a round, with `Goal3` neither before nor after it (`_occurs`).  It is still a condition on a round (two successive configurations), not on one state.

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  "Near": `SixGoalEndsEpochsNear`.  "Low landing": `SixGoalEndsReturnLow`.  "Loose": strictly inside the disc.  "Blind": sees neither end.
"Outermost next to `f`": no robot between the ends has a column nearer to `f`; "alone outermost": `SixGoalEndsMovingThreeAlone`.  Below `e` is the end that rests, `f` the one that moved, `o` the side of `e`; so each statement holds for both ends.  A "clean round" is `SixGoalInsideMovesClean`; "short rounds" are `SixGoalEndsLateHist`; "dead" is `SixGoalInsideMovesDead`.
"The start" is `SixGoalEndsMovingFewStart`, "the state" is `SixGoalEndsMovingFewAt`; its round is "early" (`SixGoalEndsMovingFewEarly`) or "late" (`SixGoalEndsMovingFewLate`).
`W` is the distance of the ends before the way out, `W'` after it, `K` the distance of a robot to the column of `e`.

## Status

The theorems about a run (`_goal`, `_reduce`, `_both`, `_all`, `_begin`, `_start`, `_five`, `_stay`, `_noExit`, `_shape`) have the hypotheses `Chooser χ` and `Run (step5 χ) col σ c`.  They are not repeated.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after ONE late way out of one end, exactly two robots sharing the column next to it** | `sixGoalEndsMovingFew_goal` | PROVED for six robots.  Hypotheses: `Pair (-1)` with the same `a`, `b` in every round from `s` on; all four near before round `s`; no low landing in round `s`; exactly one end moves in it (`SixGoalEndsLateOneEnd`); `SixGoalEndsMovingThreeTwo` for this round |
| the same, or the round is in the new residual | `sixGoalEndsMovingFew_reduce` | PROVED for six robots.  The hypotheses of `_goal` without the last one |
| what every late way out looks like without `Goal3`: BOTH ends move, or the new residual | `sixGoalEndsMovingFew_both` | PROVED for six robots, from some round `S ≥ T` on.  Hypotheses: the same `Pair (-1)` from `T` on; always at least three of the four in the disc; never `Goal3` from `T` on |
| `Goal3` from round `T` on | `sixGoalEndsMovingFew_all` | PROVED for six robots.  Hypotheses: the same `Pair (-1)` from `T` on; always at least three of the four in the disc; from `T` on no round moves both ends and none is in `SixGoalEndsMovingFewLeft` |
| the new residual lies in the old one | `sixGoalEndsMovingFew_smaller` | PROVED.  `SixGoalEndsMovingFewLeft` |
| in the new residual three different robots share the outermost column next to the only end that moved | `sixGoalEndsMovingFew_many` (from `_three`, on finite sets) | PROVED.  `SixGoalEndsMovingFewLeft`; a robot between the ends exists.  `_three`: a nonempty set, no element alone has the largest value, no two alone share it |
| it is strictly smaller | `sixGoalEndsMovingFew_occurs` (with `_cfg`) | PROVED for every choice (`Chooser χ`), an example: one colour, a fair run, the first round, the distance grows from 100 to a value from 400 to 512.  `Pair (-1)` holds before and after the round, and so do the other hypotheses of `_goal` on this round.  That the `Pair` stays for ever is NOT claimed |
| how far an end goes out at most if it sees at most three places | `sixGoalEndsMovingFew_rule`, `_far` | PROVED.  Distinct robots; `Pair o` before the round; no robot is deeper than `δ`; the end goes out.  `_rule`: at most three places in the view; `_far`: `SixGoalEndsMovingThreeFew` |
| **the end that goes out goes out by the factor 5 or more, if two robots share a column after the round** | `sixGoalEndsMovingFew_five` | PROVED.  `Pair o` before round `s`; `e` rests; `f` goes out; two different robots between the ends are in one column after it |
| of three robots two are on one line through an end that sees at most two | `sixGoalEndsMovingFew_rays` | PROVED.  Distinct robots, `Pair o`, `SixGoalEndsMovingThreeFew` for `f` |
| two level robots on one such line are one robot | `SixGoalEndsMovingFewRay.level` | PROVED.  The line, distinct robots, `Pair o` |
| **a robot that lands blind over two level robots has depth² at most `3 W K`** | `sixGoalEndsMovingFew_blind` | PROVED.  `Chooser χ`; distinct robots; every frame is 1 or -1; `Pair o`; at most four robots between the ends; `SixGoalEndsMovingThreeFew` for `f`; the robot sees no end, moves, and has this bound before; `k`, `l` level, higher than it, on both sides of it; the landing is in the disc over them |
| the start, from the way out | `sixGoalEndsMovingFew_start`, `_begin` | PROVED.  `_start`: at most four robots between the ends; `Pair o` before and after round `s`; `SixGoalEndsMovingThreeFew` for `f` before it; `e` rests, `f` goes out; all near for `e` with the factor 3 before; each robot is so after it or lands blind over two level robots; exactly `i`, `j` share the outermost column next to `f` after it.  `_begin`: four robots between the ends; `Pair (-1)` before and after; all near before; no low landing; exactly one end moves; `SixGoalEndsMovingThreeTwo`; `SixGoalEndsMovingThreeFew` for the end that moves |
| at the start all are strictly inside, and the state holds | `SixGoalEndsMovingFewStart.off`, `.at` | PROVED.  The start, `Pair o` |
| in the early rounds all are within `5 W / 3`, a loose robot alone outermost within `4 W / 3`; at most two robots share the outermost column | `SixGoalEndsMovingFewEarly.wide`, `.two` | PROVED.  The start, an early round; `.wide` also: `e` is where it was at the start |
| in the late rounds one robot is alone outermost within `64 W / 27`, the others are within `5 W / 3` | `SixGoalEndsMovingFewLate.wide` (with `_cntLe`, `_powLe`) | PROVED.  `0 < W`, four robots between the ends, a late round |
| each robot is in the third next to `e` or alone outermost; in an early round all are in that third | `SixGoalEndsMovingFewAt.third`, `.thirds` | PROVED.  The start, the state; `.third` also four robots between the ends; `.thirds` an early round |
| two robots of the outermost column move in one round only right from the start; the last round with a move | `SixGoalEndsMovingFewEarly.pair`, `.joint` | PROVED.  The start; `e` (for `.joint` also `f`) as at the start; all in the third next to `e`; an early round, a clean round; the positions named in the statement |
| moves in a clean round: of a robot that sees an end, of one that sees none, of one alone outermost; how far a short step goes | `sixGoalEndsMovingFew_sight`, `_out`, `_noSight`, `_sees`, `_sole`, `_shortE`, `_shortF` | PROVED.  A clean round (`_shortE`, `_shortF`: a short step, `o` is 1 or -1); `_out` also the third next to `e` |
| not level with a robot of the circle further from `e` | `sixGoalEndsMovingFew_noLevel` | PROVED.  `Pair o`; one robot in the disc, one on the circle; the two distances to `e` add up to less than that of the ends |
| **a robot of the shared second column moves: columns and robots of the circle, counted together, grow** | `sixGoalEndsMovingFew_token` | PROVED.  A clean round; `g` alone outermost and on the circle; `x` second; all others see an end; the two distances to `e` add up to less than that of the ends |
| an early round is followed by an early or late one, a late one by a late one; the state goes on | `SixGoalEndsMovingFewEarly.next`, `SixGoalEndsMovingFewLate.next`, `SixGoalEndsMovingFewAt.next` | PROVED.  A clean round.  The first: the start, `e` as at the start, all in the third next to `e`, an early round.  The second: `0 < W`, `5 W ≤ W'`, a late round.  The third: the start, the state |
| the bound next to the end that rests stays | `SixGoalEndsMovingFewStart.bound` | PROVED.  The start in round `u`; the state and short rounds from `u` to `r`; the robot is weakly outermost next to `e` and not on the circle |
| how a robot can leave the disc at all | `sixGoalEndsMovingFew_noSink`, `_shape` | PROVED.  All between the ends in the disc, `Pair`; the robot is in the third next to an end (`_shape`: next to `e`) or alone outermost; `_shape` also four robots between the ends |
| nobody leaves the disc in one round | `sixGoalEndsMovingFew_noExit` | PROVED.  Four robots between the ends; the start in round `u`; the state from `u` to `r`; `Pair o` after round `r`; short rounds up to `r` or dead; `e` rests in round `r` |
| nobody leaves the disc, round after round, and the state of the rounds | `sixGoalEndsMovingFew_stay` | PROVED.  Four robots between the ends; the start in round `u`; `Pair o` and not `Goal3` in all rounds from `u` on |
| two inequalities on real numbers | `sixGoalEndsMovingFew_lineReal`, `_viewReal` | PROVED.  The inequalities of the statements |

## The proof

If the factor is 52/9 or more, or the end saw more than two robots, `sixGoalEndsMovingThree_reduce` and `_few` give `Goal3`.  So let `f` have seen at most two robots.
* **The factor is at least 5.**  Two robots that share a column after the round were possible only because each end saw two robots (`sixGoalEndsBothShared_two`), and this pushes `f` out by `5 W` at least.  So the third next to `e` reaches to `5 W / 3`.
* **The depths.**  All four robots are on two lines through `f`.  A blind robot that lands over `k`, `l` is on the line of `l`, and `k` hides `e` from it.  This gives depth² at most `3 W K` where the file before has `4 W K`.  A landing over two level robots then stays in the disc if the outer one is within `2 W`.
* **Early rounds**: all are within `5 W / 3`.
* **Late rounds**: only one robot, `g`, may be beyond the third, and it is alone outermost.  If the second one, `x`, is alone in its column, three cases are kept.  If `x` shares its column, `g` is on the circle, and each move out of this column adds a column or a robot of the circle.  There are at most five of these, so `3 K ≤ (4/3)^5 W` for `x`, less than `5 W`.
* **Leaving the disc** needs a robot in the third or alone outermost (`_shape`); it is excluded in both kinds of rounds.  So the ends rest, and as in the file before the run ends in `Goal3`.

`.bound`, `_noExit`, `_stay`, `_start`, `_begin`, `_both`, `_all`, `_occurs` follow the text of the file before, `_rule` and `_far` that of the upper bounds there.

## What is not covered

* **Three or four robots in the outermost column next to the only end that moved** (item (2), `SixGoalEndsMovingFewLeft`).  Neither excluded nor shown to happen.  The argument above starts from exactly two robots in that column and does not carry over as it stands.
* **Late ways out in which BOTH ends move.**  Nothing about them is proved here.
* Whether a run has the same `Pair` for ever.  It is a hypothesis of `_goal`, `_reduce`, `_both`, `_all`.
* Rounds with a low landing: `_goal` and `_reduce` ask that the round of the way out has none.
* Runs in which less than three of the four are in the disc again and again (for `_both` and `_all`).
* A bound on the number of epochs until `Goal3`.
* Ways in, changing ends, and starts without a `Pair`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Other numbers of robots: `_goal`, `_reduce`, `_both`, `_all` are for six.
* The algorithm as printed.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingFew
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
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared

noncomputable section

open Classical

/-! ## Real numbers -/

/-- `Z` is on the circle over `0` and `W'`, a place at the distance `L ≤ 4 C / 3` is on its line to the end `W'`, at the depth `D`: impossible if `D² ≤ 3 W C`, `D² ≤ 2 W²`, `C ≤ W`, `C ≤ Z` and `W'` is at least `5 W`. -/
theorem sixGoalEndsMovingFew_lineReal {W W' C Z L D h t : ℝ} (W0 : 0 < W) (far : 5 * W ≤ W') (C0 : 0 < C) (CW : C ≤ W) (CZ : C ≤ Z) (hL : 3 * L ≤ 4 * C) (e0 : W' - L = (1 - t) * (W' - Z)) (e1 : D = (1 - t) * h)
    (hc : h ^ 2 = Z * (W' - Z)) (hD : D ^ 2 ≤ 3 * W * C) (hD2 : D ^ 2 ≤ 2 * W * W) : False := by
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
  have a8 : C * (5 * W - 8 * C / 3) ≤ C * (W' - 8 * C / 3) := mul_le_mul_of_nonneg_left (by linarith) C0.le
  rcases le_total (4 * C) (3 * W) with g | g
  · have : 5 * W - 8 * C / 3 ≤ 3 * W := by
      refine le_of_mul_le_mul_left ?_ C0
      linarith
    nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 g) (sub_nonneg.2 CW), mul_pos W0 W0]

/-- The landing of a robot that lands blind over two level robots `k`, `l`, if it was on the line of `l` to the end that moves: `λ = 1 - t`, all distances to the column of the other end. -/
theorem sixGoalEndsMovingFew_viewReal {W t Kz dz Kk d Kl X s : ℝ} (W0 : 0 < W) (t1 : t < 1) (ed : d = (1 - t) * dz) (ek : Kk = (1 - t) * Kz) (k0 : 0 < Kk) (dz0 : dz ≠ 0) (ray : dz * (W - Kl) = d * (W - Kz)) (near : dz ^ 2 ≤ 3 * W * Kz)
    (x0 : Kk ≤ X) (x1 : X ≤ Kl) (disc : s ^ 2 ≤ (X - Kk) * (Kl - X)) : (d + s) ^ 2 ≤ 3 * W * X := by
  have hl : W - Kl = (1 - t) * (W - Kz) := mul_left_cancel₀ dz0 (by rw [ray, ed]; ring)
  have hd : d ^ 2 ≤ 3 * ((1 - t) * W) * Kk := by
    rw [ed, ek]
    nlinarith [mul_le_mul_of_nonneg_left near (sq_nonneg (1 - t))]
  have := sixGoalEndsLow_keepReal (D := (1 - t) * W) (A := Kk) (u := X - Kk) (v := Kl - X) (d := d) (s := s) (X := X) (Y := 3 * W) (mul_nonneg (by linarith) W0.le) k0.le (by linarith) (by linarith) hd disc (by linarith) (by nlinarith [W0])
  linarith

/-! ## An end that sees at most two robots -/

section View

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {o : ℝ} {e f k l u v w z : Fin n} {x : P}

/-- `u` and `v` are on one line through the end `f`. -/
def SixGoalEndsMovingFewRay (o : ℝ) (p : Config n) (f u v : Fin n) : Prop := (p u 1 - p f 1) * (o * p v 0 - o * p f 0) = (p v 1 - p f 1) * (o * p u 0 - o * p f 0)

/-- **All robots are on two rays from an end that sees at most two of them**: of three robots two are on one ray. -/
theorem sixGoalEndsMovingFew_rays (hp : Function.Injective p) (H : Pair o p e f) (F : SixGoalEndsMovingThreeFew p f e) (hu : u ≠ e ∧ u ≠ f) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) :
    SixGoalEndsMovingFewRay o p f u v ∨ SixGoalEndsMovingFewRay o p f u w ∨ SixGoalEndsMovingFewRay o p f v w := by
  have key : ∀ {k}, k ≠ e ∧ k ≠ f → ∃ v, (v ≠ f ∧ v ≠ e) ∧ SeesOpaque p f v ∧ ∃ t : ℝ, 0 < t ∧ p v 0 - p f 0 = t * (p k 0 - p f 0) ∧ p v 1 - p f 1 = t * (p k 1 - p f 1) := fun {k} hk => by
    by_cases h : SeesOpaque p f k
    · exact ⟨k, hk.symm, h, 1, one_pos, by ring, by ring⟩
    obtain ⟨v, v1, v2, ⟨t, t0, t1, e0, e1⟩, sv⟩ := StageInside.nearest hp h
    have := H.low k hk.1 hk.2
    refine ⟨v, ⟨v1, fun h => ?_⟩, sv, t, t0, by rw [e0]; ring, by rw [e1]; ring⟩
    rw [h, H.lev] at e1
    rw [← H.lev] at this
    nlinarith [H.lev]
  have same : ∀ {k k' v : Fin n} {t t' : ℝ}, 0 < t → 0 < t' → p v 0 - p f 0 = t * (p k 0 - p f 0) → p v 1 - p f 1 = t * (p k 1 - p f 1) → p v 0 - p f 0 = t' * (p k' 0 - p f 0) → p v 1 - p f 1 = t' * (p k' 1 - p f 1) →
      SixGoalEndsMovingFewRay o p f k k' := fun {k k' v t t'} t0 t0' a0 a1 b0 b1 => by
    unfold SixGoalEndsMovingFewRay
    refine mul_left_cancel₀ (mul_ne_zero t0.ne' t0'.ne') ?_
    calc t * t' * ((p k 1 - p f 1) * (o * p k' 0 - o * p f 0)) = o * ((t * (p k 1 - p f 1)) * (t' * (p k' 0 - p f 0))) := by ring
      _ = o * ((t' * (p k' 1 - p f 1)) * (t * (p k 0 - p f 0))) := by rw [← a1, ← b0, ← b1, ← a0]
      _ = _ := by ring
  obtain ⟨u', hu', su, t, t0, a0, a1⟩ := key hu
  obtain ⟨v', hv', sv, t', t0', b0, b1⟩ := key hv
  obtain ⟨w', hw', sw, t'', t0'', c0, c1⟩ := key hw
  by_cases h1 : u' = v'
  · rw [← h1] at b0 b1; exact Or.inl (same t0 t0' a0 a1 b0 b1)
  by_cases h2 : u' = w'
  · rw [← h2] at c0 c1; exact Or.inr (Or.inl (same t0 t0'' a0 a1 c0 c1))
  by_cases h3 : v' = w'
  · rw [← h3] at c0 c1; exact Or.inr (Or.inr (same t0' t0'' b0 b1 c0 c1))
  exfalso
  have := (F {u', v', w'} fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨hu'.1, hu'.2, su⟩
    · exact ⟨hv'.1, hv'.2, sv⟩
    · exact ⟨hw'.1, hw'.2, sw⟩).1
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3] at this
  omega

/-- Two level robots on one ray are one robot. -/
theorem SixGoalEndsMovingFewRay.level (R : SixGoalEndsMovingFewRay o p f u v) (hp : Function.Injective p) (H : Pair o p e f) (hu : u ≠ e ∧ u ≠ f) (h : p u 1 = p v 1) : u = v := by
  unfold SixGoalEndsMovingFewRay at R
  have low := H.low u hu.1 hu.2
  rw [← H.lev] at low
  rw [← h] at R
  have := mul_left_cancel₀ (show p u 1 - p f 1 ≠ 0 by linarith [H.lev]) R
  exact hp (P_ext (by rcases H.ho with ho | ho <;> rw [ho] at this <;> linarith) h)

/-- **A robot that lands blind over two level robots `k`, `l` is near for the other end `e`, with the factor 3**, if the end `f` sees at most two robots: `z` is on the ray of `l`, and `k` hides `e` from it. -/
theorem sixGoalEndsMovingFew_blind {τ : Set (Fin n)} {s : Fin n → ℝ} (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Pair o p e f) (four : (fiveQuietInner e f).card ≤ 4) (F : SixGoalEndsMovingThreeFew p f e)
    (hz : z ≠ e ∧ z ≠ f) (na : ¬ SeesOpaque p z e) (nb : ¬ SeesOpaque p z f) (hm : step5 χ n m col τ s p z ≠ p z) (hk : k ≠ e ∧ k ≠ f) (hl : l ≠ e ∧ l ≠ f) (zk : o * p z 0 < o * p k 0) (lz : o * p l 0 < o * p z 0) (lev : p k 1 = p l 1) (up : p z 1 < p k 1)
    (N : (p z 1 - p e 1) ^ 2 ≤ 3 * (o * p e 0 - o * p f 0) * (o * p e 0 - o * p z 0)) (D : InDisc (p k) (p l) x) : (x 1 - p e 1) ^ 2 ≤ 3 * (o * p e 0 - o * p f 0) * (o * p e 0 - o * x 0) := by
  have ne0 : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have Hl := H.lev
  obtain ⟨k', r, h, h', T⟩ := sixGoalInside_to (m := m) (col := col) (τ := τ) hχ hp H hs hz.1 hz.2 na nb hm
  have ki : k' ≠ e ∧ k' ≠ f := ⟨fun h => na (h ▸ T.sk), fun h => nb (h ▸ T.sk)⟩
  have ri : r ≠ e ∧ r ≠ f := ⟨fun h => na (h ▸ T.sr), fun h => nb (h ▸ T.sr)⟩
  have kk : k' = k := by
    by_contra kk
    have rl : r = l := by
      by_contra rl
      exact sixGoalCircle_five four (fiveQuiet_inner.2 hz) (fiveQuiet_inner.2 hk) (fiveQuiet_inner.2 hl) (fiveQuiet_inner.2 ki) (fiveQuiet_inner.2 ri) (ne0 zk) (ne0 lz).symm (ne0 T.ck) (ne0 T.cr).symm (ne0 (lz.trans zk)).symm (Ne.symm kk) (ne0 (T.cr.trans zk)).symm
        (ne0 (lz.trans T.ck)) (Ne.symm rl) (ne0 (T.cr.trans T.ck)).symm
    have l1 : p k' 1 = p k 1 := by rw [T.lev, rl, lev]
    rcases sixGoalEndsMovingFew_rays hp H F ki hk hl with R | R | R
    · exact kk (R.level hp H ki l1)
    · exact ne0 (lz.trans T.ck) (R.level hp H ki (l1.trans lev)).symm
    · exact ne0 (lz.trans zk) (R.level hp H hk lev).symm
  subst kk
  obtain ⟨-, -, low, -⟩ := T.kind.resolve_left fun h => by linarith
  have zl := H.low z hz.1 hz.2
  have kl := H.low k' hk.1 hk.2
  obtain ⟨z0, z1⟩ := H.strict hz.1 hz.2
  obtain ⟨k0, k1⟩ := H.strict hk.1 hk.2
  obtain ⟨l0, l1⟩ := H.strict hl.1 hl.2
  have nkl : ¬ SixGoalEndsMovingFewRay o p f k' l := fun R => ne0 (lz.trans zk) (R.level hp H hk lev).symm
  -- `z` is on the ray of `l`
  have Rz : SixGoalEndsMovingFewRay o p f z l := by
    rcases sixGoalEndsMovingFew_rays hp H F hz hk hl with R | R | R
    · exfalso
      unfold SixGoalEndsMovingFewRay at R
      nlinarith [mul_pos (show 0 < p k' 1 - p z 1 by linarith) (show 0 < o * p k' 0 - o * p f 0 by linarith), mul_pos (show 0 < p f 1 - p k' 1 by linarith) (show 0 < o * p k' 0 - o * p z 0 by linarith)]
    · exact R
    · exact absurd R nkl
  -- `k` hides `e` from it
  have hh : h = k' := by
    by_contra hh
    have hi := T.nh.2
    have hlow := low h T.nh.1 T.sh hh (ne0 (T.cr.trans T.ch)).symm
    have hout : o * p h 0 ≤ o * p k' 0 := (T.outk h T.nh.1 T.sh).elim le_of_lt fun g => by rw [g.1]
    obtain ⟨h0, h1⟩ := H.strict hi.1 hi.2
    rcases sixGoalEndsMovingFew_rays hp H F hi hk hl with R | R | R
    · unfold SixGoalEndsMovingFewRay at R
      nlinarith [mul_pos (show 0 < p k' 1 - p h 1 by linarith) (show 0 < o * p k' 0 - o * p f 0 by linarith), mul_nonneg (show 0 ≤ p f 1 - p k' 1 by linarith) (show 0 ≤ o * p k' 0 - o * p h 0 by linarith)]
    · obtain ⟨t, t0, t1, e0, e1⟩ := T.B
      unfold SixGoalEndsMovingFewRay at R Rz
      have a0 : o * p h 0 - o * p f 0 = (o * p z 0 - o * p f 0) + t * (o * p e 0 - o * p z 0) := by rw [e0]; ring
      have a1 : p h 1 - p f 1 = (1 - t) * (p z 1 - p f 1) := by rw [e1, ← Hl]; ring
      rw [a0, a1] at R
      have b0 : (p l 1 - p f 1) * (o * p l 0 - o * p f 0) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
      have : t * (o * p e 0 - o * p f 0) * ((p l 1 - p f 1)) = 0 := by linear_combination (1 - t) * Rz - R
      exact mul_ne_zero (mul_ne_zero t0.ne' (by linarith)) (by linarith) this
    · exact nkl R
  obtain ⟨t, t0, t1, e0, e1⟩ := T.B
  rw [hh] at e0 e1
  have hc := sixGoalInside_cols lev H.ho D (lz.trans zk)
  rw [sixGoalEndsLate_disc H.ho lev] at D
  have fin := sixGoalEndsMovingFew_viewReal (W := o * p e 0 - o * p f 0) (t := t) (Kz := o * p e 0 - o * p z 0) (dz := p z 1 - p e 1) (Kk := o * p e 0 - o * p k' 0) (d := p k' 1 - p e 1) (Kl := o * p e 0 - o * p l 0) (X := o * p e 0 - o * x 0) (s := x 1 - p k' 1)
    (by linarith) t1 (by rw [e1]; ring) (by rw [e0]; ring) (by linarith) (by linarith) (by
      unfold SixGoalEndsMovingFewRay at Rz
      rw [lev, ← Hl]
      linear_combination Rz) N (by linarith [hc.2]) (by linarith [hc.1]) (by linarith)
  rwa [show p k' 1 - p e 1 + (x 1 - p k' 1) = x 1 - p e 1 by ring] at fin

end View

/-! ## The state after the way out -/

section Round

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o W : ℝ} {a b e f g i j k l t v w x y z : Fin n} {u r : ℕ}

/-- **The four robots right after the way out**: as `SixGoalEndsMovingThreeStart`, with the factor 5 for the distance of the ends, and the factor 3 for the depths. -/
structure SixGoalEndsMovingFewStart (W o : ℝ) (p : Config n) (e f a b : Fin n) : Prop where
  W0 : 0 < W
  far : 5 * W ≤ o * p e 0 - o * p f 0
  col : ∀ v, v ≠ e → v ≠ f → 0 < o * p e 0 - o * p v 0 ∧ o * p e 0 - o * p v 0 < W
  toE : ∀ v, v ≠ e → v ≠ f → (p v 1 - p e 1) ^ 2 ≤ 3 * W * (o * p e 0 - o * p v 0)
  deep : ∀ v, v ≠ e → v ≠ f → (p v 1 - p e 1) ^ 2 ≤ 2 * W * W
  ai : a ≠ e ∧ a ≠ f
  bi : b ≠ e ∧ b ≠ f
  ab : a ≠ b
  tie : p a 0 = p b 0
  rest : ∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0

/-- **The outermost column next to `f` in the early rounds**: `a`, `b` have not moved; or they share a column within `4 W / 3` and one is on the circle; or one robot is alone in it, within `4 W / 3`, or on the circle within `5 W / 3`. -/
def SixGoalEndsMovingFewEarly (W o : ℝ) (p0 p : Config n) (e f a b : Fin n) : Prop :=
  (p a = p0 a ∧ p b = p0 b ∧ ∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) ∨
    (p a 0 = p b 0 ∧ (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) ∧ 3 * (o * p e 0 - o * p a 0) ≤ 4 * W ∧ (OnCirc (p e) (p f) (p a) ∨ OnCirc (p e) (p f) (p b))) ∨
    ∃ g, SixGoalEndsMovingThreeAlone o p e f g ∧ (3 * (o * p e 0 - o * p g 0) ≤ 4 * W ∨ (OnCirc (p e) (p f) (p g) ∧ 3 * (o * p e 0 - o * p g 0) ≤ 5 * W))

/-- The columns of the robots between the ends other than `g`, and those of them on the circle, counted together. -/
def sixGoalEndsMovingFewCnt (p : Config n) (e f g : Fin n) : ℕ :=
  sixGoalEndsBothSharedCols p ((fiveQuietInner e f).erase g) + sixGoalEndsBothSharedOn (p e) (p f) p ((fiveQuietInner e f).erase g)

/-- `x` is second next to `f`, alone in its column, and `g` is the outermost one. -/
def SixGoalEndsMovingFewNext (o : ℝ) (p : Config n) (e f g x : Fin n) : Prop := ∀ v, v ≠ e → v ≠ f → v ≠ g → v ≠ x → o * p x 0 < o * p v 0

/-- **The late rounds**: `g` is alone outermost next to `f`, and it may be beyond the third next to `e`.  `x` is second.
Either `x` is alone in its column: on the circle, and `g` is not on the line from `x` to `f`; or both are on the circle; or `g` is, and `x` is within `8 W / 5`.
Or `g` is on the circle, `x` shares its column with a robot `y`, and the columns and the robots of the circle are counted. -/
def SixGoalEndsMovingFewLate (W o : ℝ) (p : Config n) (e f : Fin n) : Prop :=
  ∃ g x, SixGoalEndsMovingThreeAlone o p e f g ∧ (x ≠ e ∧ x ≠ f) ∧ x ≠ g ∧
    ((SixGoalEndsMovingFewNext o p e f g x ∧
      ((OnCirc (p e) (p f) (p x) ∧ 3 * (o * p e 0 - o * p x 0) ≤ 4 * W ∧ 3 * (o * p e 0 - o * p g 0) ≤ 4 * (o * p e 0 - o * p x 0) ∧ turn (p f) (p g) (p x) ≠ 0) ∨
        (OnCirc (p e) (p f) (p g) ∧ 27 * (o * p e 0 - o * p g 0) ≤ 64 * W ∧ OnCirc (p e) (p f) (p x) ∧ 3 * (o * p e 0 - o * p x 0) ≤ 5 * W) ∨
        (OnCirc (p e) (p f) (p g) ∧ 9 * (o * p e 0 - o * p g 0) ≤ 16 * W ∧ 5 * (o * p e 0 - o * p x 0) ≤ 8 * W))) ∨
      (OnCirc (p e) (p f) (p g) ∧ 9 * (o * p e 0 - o * p g 0) ≤ 16 * W ∧ (∃ y, (y ≠ e ∧ y ≠ f) ∧ y ≠ g ∧ y ≠ x ∧ p y 0 = p x 0) ∧ (∀ v, v ≠ e → v ≠ f → v ≠ g → o * p x 0 ≤ o * p v 0) ∧
        3 * (o * p e 0 - o * p x 0) ≤ (4 / 3 : ℝ) ^ sixGoalEndsMovingFewCnt p e f g * W))

/-- **The state in a round after the way out**, before anybody left the disc. -/
structure SixGoalEndsMovingFewAt (W o : ℝ) (p0 p : Config n) (e f a b : Fin n) : Prop where
  H : Pair o p e f
  ee : p e = p0 e
  ef : p f = p0 f
  D : ∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (p v)
  irr : ∀ v, v ≠ e → v ≠ f → OnCirc (p e) (p f) (p v) → ¬ FiveSingleBlindRat (p e) (p f) (p v)
  out : SixGoalEndsMovingFewEarly W o p0 p e f a b ∨ SixGoalEndsMovingFewLate W o p e f

/-- Right after the way out all are in the disc and none is on the circle. -/
theorem SixGoalEndsMovingFewStart.off (S : SixGoalEndsMovingFewStart W o p e f a b) (H : Pair o p e f) (ve : v ≠ e) (vf : v ≠ f) : InDisc (p e) (p f) (p v) ∧ ¬ OnCirc (p e) (p f) (p v) := by
  rw [sixGoalEndsLate_disc H.ho H.lev.symm, sixGoalEndsLate_circ H.ho H.lev.symm]
  obtain ⟨h1, h2⟩ := S.col v ve vf
  have := S.toE v ve vf
  have h3 : 3 * W * (o * p e 0 - o * p v 0) < (o * p e 0 - o * p v 0) * ((o * p e 0 - o * p f 0) - (o * p e 0 - o * p v 0)) := by
    rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith [S.far, S.W0]) h1
  exact ⟨by linarith, fun h => by linarith⟩

theorem SixGoalEndsMovingFewStart.at (S : SixGoalEndsMovingFewStart W o p e f a b) (H : Pair o p e f) : SixGoalEndsMovingFewAt W o p p e f a b :=
  ⟨H, rfl, rfl, fun _ h1 h2 => (S.off H h1 h2).1, fun _ h1 h2 h => absurd h (S.off H h1 h2).2, Or.inl (Or.inl ⟨rfl, rfl, S.rest⟩)⟩

/-- In the early rounds all are within `5 W / 3`; a robot alone outermost and not on the circle is within `4 W / 3`. -/
theorem SixGoalEndsMovingFewEarly.wide (S : SixGoalEndsMovingFewStart W o p0 e f a b) (ee : p e = p0 e) (E : SixGoalEndsMovingFewEarly W o p0 p e f a b) :
    (∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ 5 * W) ∧ ∀ l, l ≠ e → l ≠ f → ¬ OnCirc (p e) (p f) (p l) → (∀ v, v ≠ e → v ≠ f → v ≠ l → o * p l 0 < o * p v 0) → 3 * (o * p e 0 - o * p l 0) ≤ 4 * W := by
  have W0 := S.W0
  have ab : 3 * (o * p e 0 - o * p a 0) ≤ 4 * W → p a 0 = p b 0 → (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) → ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ 4 * W := fun h t l v v1 v2 => by
    by_cases h1 : v = a
    · rw [h1]; linarith
    by_cases h2 : v = b
    · rw [h2, ← t]; linarith
    · linarith [l v v1 v2 h1 h2]
  have fin : (∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ 4 * W) → (∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ 5 * W) ∧ ∀ l, l ≠ e → l ≠ f → ¬ OnCirc (p e) (p f) (p l) → (∀ v, v ≠ e → v ≠ f → v ≠ l → o * p l 0 < o * p v 0) → 3 * (o * p e 0 - o * p l 0) ≤ 4 * W :=
    fun h => ⟨fun v v1 v2 => by linarith [h v v1 v2], fun l l1 l2 _ _ => h l l1 l2⟩
  rcases E with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩ | ⟨g, A, h⟩
  · have := (S.col a S.ai.1 S.ai.2).2
    rw [← ee, ← h1] at this
    exact fin (ab (by linarith) (by rw [h1, h2]; exact S.tie) h3)
  · exact fin (ab h3 h1 h2)
  · refine ⟨fun v v1 v2 => ?_, fun l l1 l2 lc last => ?_⟩
    · have := A.le v1 v2
      rcases h with h | ⟨-, h⟩ <;> linarith
    · by_cases lg : l = g
      · rw [lg] at lc ⊢; exact h.resolve_right fun h => lc h.1
      · linarith [A.2 l l1 l2 lg, last g A.1.1 A.1.2 (Ne.symm lg)]

/-- With two robots in one column at most five columns and robots of the circle are counted. -/
theorem sixGoalEndsMovingFew_cntLe (four : (fiveQuietInner e f).card = 4) (hg : g ≠ e ∧ g ≠ f) (hx : x ≠ e ∧ x ≠ f) (xg : x ≠ g) (hy : y ≠ e ∧ y ≠ f) (yg : y ≠ g) (yx : y ≠ x) (h : p y 0 = p x 0) : sixGoalEndsMovingFewCnt p e f g ≤ 5 := by
  have c3 : ((fiveQuietInner e f).erase g).card = 3 := by rw [Finset.card_erase_of_mem (fiveQuiet_inner.2 hg), four]
  have h1 : sixGoalEndsBothSharedOn (p e) (p f) p ((fiveQuietInner e f).erase g) ≤ 3 := (Finset.card_filter_le _ _).trans c3.le
  have h2 : sixGoalEndsBothSharedCols p ((fiveQuietInner e f).erase g) ≤ 2 := by
    have hle : sixGoalEndsBothSharedCols p ((fiveQuietInner e f).erase g) ≤ 3 := Finset.card_image_le.trans c3.le
    by_contra no
    have : (((fiveQuietInner e f).erase g).image fun v => p v 0).card = ((fiveQuietInner e f).erase g).card := by
      unfold sixGoalEndsBothSharedCols at hle no; omega
    exact yx (Finset.card_image_iff.1 this (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨yg, fiveQuiet_inner.2 hy⟩)) (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨xg, fiveQuiet_inner.2 hx⟩)) h)
  unfold sixGoalEndsMovingFewCnt
  omega

theorem sixGoalEndsMovingFew_powLe {N : ℕ} (h : N ≤ 5) : (4 / 3 : ℝ) ^ N ≤ 1024 / 243 := (pow_le_pow_right₀ (by norm_num) h).trans (by norm_num)

/-- In the late rounds `g` is within `64 W / 27`, and the others are within `5 W / 3`. -/
theorem SixGoalEndsMovingFewLate.wide (W0 : 0 < W) (four : (fiveQuietInner e f).card = 4) (Q : SixGoalEndsMovingFewLate W o p e f) :
    ∃ g, SixGoalEndsMovingThreeAlone o p e f g ∧ 27 * (o * p e 0 - o * p g 0) ≤ 64 * W ∧ ∀ v, v ≠ e → v ≠ f → v ≠ g → 3 * (o * p e 0 - o * p v 0) ≤ 5 * W := by
  obtain ⟨g, x, A, hx, xg, ⟨ins, h⟩ | ⟨-, h1, ⟨y, hy, yg, yx, e0⟩, top, h2⟩⟩ := Q
  · have key : 27 * (o * p e 0 - o * p g 0) ≤ 64 * W ∧ 3 * (o * p e 0 - o * p x 0) ≤ 5 * W := by
      rcases h with ⟨-, h1, h2, -⟩ | ⟨-, h1, -, h2⟩ | ⟨-, h1, h2⟩ <;> constructor <;> linarith
    refine ⟨g, A, key.1, fun v v1 v2 v3 => ?_⟩
    by_cases h : v = x
    · rw [h]; exact key.2
    · linarith [ins v v1 v2 v3 h, key.2]
  · refine ⟨g, A, by linarith, fun v v1 v2 v3 => ?_⟩
    have := mul_le_mul_of_nonneg_right (sixGoalEndsMovingFew_powLe (sixGoalEndsMovingFew_cntLe (p := p) four A.1 hx xg hy yg yx e0)) W0.le
    linarith [top v v1 v2 v3]

/-- **Each robot is in the third next to `e`, or it is alone outermost next to `f`.** -/
theorem SixGoalEndsMovingFewAt.third (S : SixGoalEndsMovingFewStart W o p0 e f a b) (four : (fiveQuietInner e f).card = 4) (R : SixGoalEndsMovingFewAt W o p0 p e f a b) (hv : v ≠ e ∧ v ≠ f) :
    3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0 ∨ SixGoalEndsMovingThreeAlone o p e f v := by
  have far := S.far
  rw [← R.ee, ← R.ef] at far
  rcases R.out with E | Q
  · exact Or.inl (by linarith [(E.wide S R.ee).1 v hv.1 hv.2])
  · obtain ⟨g, A, -, h⟩ := Q.wide S.W0 four
    by_cases vg : v = g
    · rw [vg]; exact Or.inr A
    · exact Or.inl (by linarith [h v hv.1 hv.2 vg])

/-- A robot of the disc is not level with a robot of the circle that is further from `e`, if the two columns are not too far from `e`. -/
theorem sixGoalEndsMovingFew_noLevel (H : Pair o p e f) (Dk : InDisc (p e) (p f) (p k)) (gc : OnCirc (p e) (p f) (p g)) (lev : p k 1 = p g 1) (gk : o * p g 0 < o * p k 0) (h : (o * p e 0 - o * p k 0) + (o * p e 0 - o * p g 0) < o * p e 0 - o * p f 0) : False := by
  rw [sixGoalEndsLate_disc H.ho H.lev.symm, lev] at Dk
  rw [sixGoalEndsLate_circ H.ho H.lev.symm] at gc
  have : 0 < (o * p k 0 - o * p g 0) * ((o * p e 0 - o * p f 0) - (o * p e 0 - o * p k 0) - (o * p e 0 - o * p g 0)) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- **A move of a robot that sees an end**: it was strictly inside, its step is short, its column changes, it goes down, and it goes to the circle, or above a robot that was in its column, or it was between two robots of its level. -/
theorem sixGoalEndsMovingFew_sight (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (hm : q j ≠ p j) :
    ¬ OnCirc (p e) (p f) (p j) ∧ SixGoalInsideNear p j (q j) ∧ q j 0 ≠ p j 0 ∧ q j 1 < p j 1 ∧
      (OnCirc (p e) (p f) (q j) ∨ (∃ g, (g ≠ e ∧ g ≠ f) ∧ g ≠ j ∧ p g 0 = p j 0 ∧ p g 1 < p j 1 ∧ p g 1 < q j 1) ∨ ∃ k l, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ p k 1 = p j 1 ∧ p l 1 = p j 1 ∧ o * p j 0 < o * p k 0 ∧ o * p l 0 < o * p j 0) := by
  have il := C.R.old.low j hj.1 hj.2
  obtain ⟨⟨-, -, h1⟩, -, -, M, dn, -⟩ := C.sighted hj so hm
  refine ⟨h1, C.nearS hj so, M.ne, dn, ?_⟩
  rcases M.kind with ⟨-, -, k2⟩ | ⟨k1, -⟩
  · refine k2.imp id ?_
    rintro ⟨⟨g, g1, g2, g3, g4⟩ | ⟨k, l, -, -, k3, k4, k5, k6⟩, low⟩
    · exact Or.inl ⟨g, C.innerLow (g4.trans il), g1, g3, g4, low g g1 g2 g3 g4⟩
    · have hk := C.innerLow (v := k) (by rw [k3]; exact il)
      have hl := C.innerLow (v := l) (by rw [k4]; exact il)
      rcases C.R.old.ho with ho | ho <;> rw [ho]
      · exact Or.inr ⟨l, k, hl, hk, k4, k3, by linarith, by linarith⟩
      · exact Or.inr ⟨k, l, hk, hl, k3, k4, by linarith, by linarith⟩
  · exact absurd k1 h1

/-- A step from inside, in the third next to `e`, goes away from `e`. -/
theorem sixGoalEndsMovingFew_out (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) (third : 3 * (o * p e 0 - o * p j 0) ≤ o * p e 0 - o * p f 0) : o * q j 0 ≤ o * p j 0 := by
  by_cases hm : q j = p j
  · rw [hm]
  obtain ⟨⟨-, -, h1⟩, se, sf, -, -, -⟩ := C.sighted hj so hm
  exact (sixGoalEndsLate_inward C hj se sf h1 hm).elim id fun h => by linarith

/-- How far a short step goes, against a robot nearer to `e` or against one nearer to `f`. -/
theorem sixGoalEndsMovingFew_shortE (ho : o = 1 ∨ o = -1) (N : SixGoalInsideNear p j (q j)) (h : o * p j 0 < o * p w 0) : 3 * (o * p j 0 - o * q j 0) ≤ o * p w 0 - o * p j 0 := by
  rcases N with N | N
  · rw [N]; linarith
  have sh := N w fun e => by rw [e] at h; exact lt_irrefl _ h
  have b1 := le_abs_self (q j 0 - p j 0)
  have b2 := neg_le_abs (q j 0 - p j 0)
  rcases ho with ho | ho <;> rw [ho] at h ⊢
  · rw [abs_of_pos (show 0 < p w 0 - p j 0 by linarith)] at sh; linarith
  · rw [abs_of_neg (show p w 0 - p j 0 < 0 by linarith)] at sh; linarith

theorem sixGoalEndsMovingFew_shortF (ho : o = 1 ∨ o = -1) (N : SixGoalInsideNear p j (q j)) (h : o * p w 0 < o * p j 0) : 3 * (o * p j 0 - o * q j 0) ≤ o * p j 0 - o * p w 0 := by
  rcases N with N | N
  · rw [N]; linarith
  have sh := N w fun e => by rw [e] at h; exact lt_irrefl _ h
  have b1 := le_abs_self (q j 0 - p j 0)
  have b2 := neg_le_abs (q j 0 - p j 0)
  rcases ho with ho | ho <;> rw [ho] at h ⊢
  · rw [abs_of_neg (show p w 0 - p j 0 < 0 by linarith)] at sh; linarith
  · rw [abs_of_pos (show 0 < p w 0 - p j 0 by linarith)] at sh; linarith

/-- **A move of a robot that sees no end**: a loose robot is on each side of it; its step is short, or it lands strictly between the columns of two level robots, and all robots it sees are on the circle over them. -/
theorem sixGoalEndsMovingFew_noSight (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hv : v ≠ e ∧ v ≠ f) (so : ¬ (SeesOpaque p v e ∨ SeesOpaque p v f)) (hm : q v ≠ p v) :
    ∃ h h', SixGoalReturnsLoose p e f h ∧ SixGoalReturnsLoose p e f h' ∧ o * p v 0 < o * p h 0 ∧ o * p h' 0 < o * p v 0 ∧ StageInside.Between p v h' f ∧ (SixGoalInsideNear p v (q v) ∨ ∃ k r, SixGoalInsideMovesLong o p e f v k r h h' (q v)) := by
  obtain ⟨na, nb⟩ := not_or.1 so
  obtain ⟨k, r, h, h', S⟩ := sixGoalEndsLate_blind C hv na nb hm
  exact ⟨h, h', S.lh, S.lh', S.T.ch, S.T.ch', S.T.B', or_iff_not_imp_left.2 fun nv => ⟨k, r, S.long hv hm nv⟩⟩

/-- The robot alone outermost next to `f` sees `f`. -/
theorem sixGoalEndsMovingFew_sees (C : SixGoalInsideMovesClean χ col τ s o p q e f) (A : SixGoalEndsMovingThreeAlone o p e f g) : SeesOpaque p g f :=
  sixGoalEndsShared_sees C.R.inj (Pair.swap C.R.old) A.1.symm fun v v1 v2 => by linarith [A.le v2 v1]

/-- **A robot alone outermost next to `f` moves from inside to the circle.** -/
theorem sixGoalEndsMovingFew_sole (C : SixGoalInsideMovesClean χ col τ s o p q e f) (A : SixGoalEndsMovingThreeAlone o p e f g) (hm : q g ≠ p g) : ¬ OnCirc (p e) (p f) (p g) ∧ OnCirc (p e) (p f) (q g) := by
  obtain ⟨h1, -, -, -, h | ⟨w, hw, wg, w0, -⟩ | ⟨-, l, -, hl, -, -, -, l0⟩⟩ := sixGoalEndsMovingFew_sight C A.1 (Or.inr (sixGoalEndsMovingFew_sees C A)) hm
  · exact ⟨h1, h⟩
  · have := A.2 w hw.1 hw.2 wg
    rw [w0] at this; exact absurd this (lt_irrefl _)
  · linarith [A.le hl.1 hl.2]

/-! ## The late rounds go on -/

/-- **A robot arrives or a column parts**, when a robot of the shared second column moves and `g` is on the circle. -/
theorem sixGoalEndsMovingFew_token (C : SixGoalInsideMovesClean χ col τ s o p q e f) (A : SixGoalEndsMovingThreeAlone o p e f g) (gc : OnCirc (p e) (p f) (p g)) (hx : x ≠ e ∧ x ≠ f) (xg : x ≠ g) (top : ∀ v, v ≠ e → v ≠ f → v ≠ g → o * p x 0 ≤ o * p v 0)
    (sg : ∀ v, v ≠ e → v ≠ f → v ≠ g → SeesOpaque p v e ∨ SeesOpaque p v f) (sum : (o * p e 0 - o * p x 0) + (o * p e 0 - o * p g 0) < o * p e 0 - o * p f 0) (ht : t ≠ e ∧ t ≠ f) (tg : t ≠ g) (t0 : p t 0 = p x 0) (hm : q t ≠ p t) :
    sixGoalEndsMovingFewCnt p e f g + 1 ≤ sixGoalEndsMovingFewCnt q e f g := by
  have mem : ∀ {v}, v ∈ (fiveQuietInner e f).erase g ↔ v ≠ g ∧ (v ≠ e ∧ v ≠ f) := by intro v; rw [Finset.mem_erase, fiveQuiet_inner]
  obtain ⟨m1, m2, m3⟩ := sixGoalEndsBothShared_mono (p := p) (q := q) (S := (fiveQuietInner e f).erase g) (A := p e) (B := p f) (fun v hv => C.nearS (mem.1 hv).2 (sg v (mem.1 hv).2.1 (mem.1 hv).2.2 (mem.1 hv).1)) fun v hv hc => by
    obtain ⟨v1, v2⟩ := mem.1 hv
    by_cases h : q v = p v
    · rw [h]; exact hc
    · exact absurd hc (sixGoalEndsMovingFew_sight C v2 (sg v v2.1 v2.2 v1) h).1
  unfold sixGoalEndsMovingFewCnt
  rw [C.R.ee, C.R.ef]
  obtain ⟨u, hu, low⟩ := (((fiveQuietInner e f).erase g).filter fun w => p w 0 = p x 0).exists_min_image (fun w => p w 1) ⟨t, Finset.mem_filter.2 ⟨mem.2 ⟨tg, ht⟩, t0⟩⟩
  obtain ⟨uS, u0⟩ := Finset.mem_filter.1 hu
  obtain ⟨ug, ui⟩ := mem.1 uS
  by_cases same : q u 0 = q t 0
  swap
  · have := m3 u uS t (mem.2 ⟨tg, ht⟩) (u0.trans t0.symm) same
    omega
  have nt := (sixGoalEndsMovingFew_sight C ht (sg t ht.1 ht.2 tg) hm).2.2.1
  have mu : q u ≠ p u := fun h => nt (by rw [← same, h, u0, t0])
  have u0' : o * p u 0 = o * p x 0 := by rw [u0]
  obtain ⟨nc, -, -, -, h | ⟨w, hw, -, w0, w1, -⟩ | ⟨-, l, -, hl, -, l1, -, l0⟩⟩ := sixGoalEndsMovingFew_sight C ui (sg u ui.1 ui.2 ug) mu
  · have : sixGoalEndsBothSharedOn (p e) (p f) p ((fiveQuietInner e f).erase g) < sixGoalEndsBothSharedOn (p e) (p f) q ((fiveQuietInner e f).erase g) := by
      refine Finset.card_lt_card ⟨fun v hv => ?_, fun hs => nc (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨uS, h⟩))).2⟩
      obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
      obtain ⟨v3, v4⟩ := mem.1 v1
      refine Finset.mem_filter.2 ⟨v1, ?_⟩
      by_cases h : q v = p v
      · rw [h]; exact v2
      · exact absurd v2 (sixGoalEndsMovingFew_sight C v4 (sg v v4.1 v4.2 v3) h).1
    omega
  · refine absurd (low w (Finset.mem_filter.2 ⟨mem.2 ⟨fun h => ?_, hw⟩, w0.trans u0⟩)) (not_le.2 w1)
    have := A.2 x hx.1 hx.2 xg
    rw [← h, w0, u0] at this; exact lt_irrefl _ this
  · by_cases lg : l = g
    · rw [lg] at l1 l0
      exact (sixGoalEndsMovingFew_noLevel C.R.old (C.D u ui.1 ui.2) gc l1.symm l0 (by linarith)).elim
    · linarith [top l hl.1 hl.2 lg]

/-- **A late round is followed by a late round.** -/
theorem SixGoalEndsMovingFewLate.next (W0 : 0 < W) (far : 5 * W ≤ o * p e 0 - o * p f 0) (Q : SixGoalEndsMovingFewLate W o p e f) (C : SixGoalInsideMovesClean χ col τ s o p q e f) : SixGoalEndsMovingFewLate W o q e f := by
  have H := C.R.old
  have ho := H.ho
  have ne0 : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have wd := Q.wide W0 C.four
  obtain ⟨g, x, A, hx, xg, Q⟩ := Q
  obtain ⟨gK, oK⟩ : 27 * (o * p e 0 - o * p g 0) ≤ 64 * W ∧ ∀ v, v ≠ e → v ≠ f → v ≠ g → 3 * (o * p e 0 - o * p v 0) ≤ 5 * W := by
    obtain ⟨g', A', h1, h2⟩ := wd
    have : g' = g := by
      by_contra h
      linarith [A.2 g' A'.1.1 A'.1.2 h, A'.2 g A.1.1 A.1.2 (Ne.symm h)]
    rw [this] at h1 h2; exact ⟨h1, h2⟩
  have sf := sixGoalEndsMovingFew_sees C A
  have gn : SixGoalInsideNear p g (q g) := C.nearS A.1 (Or.inr sf)
  have gx := A.2 x hx.1 hx.2 xg
  have ge := (H.strict A.1.1 A.1.2).2
  have xe := (H.strict hx.1 hx.2).2
  -- nobody is level with `g` on the circle
  have nol : ∀ k, k ≠ e → k ≠ f → OnCirc (p e) (p f) (p g) → p k 1 = p g 1 → o * p g 0 < o * p k 0 → False := fun k k1 k2 gc lev gk => sixGoalEndsMovingFew_noLevel H (C.D k k1 k2) gc lev gk (by linarith)
  have rg : OnCirc (p e) (p f) (p g) → q g = p g := fun gc => by by_contra hm; exact (sixGoalEndsMovingFew_sole C A hm).1 gc
  rcases Q with ⟨ins, K⟩ | ⟨gc, gK', ⟨y, hy, yg, yx, e0⟩, top, hN⟩
  · -- `x` is second and alone
    have beyond : ∀ v, v ≠ e → v ≠ f → o * p v 0 < o * p x 0 → v = g := fun v v1 v2 h => by
      by_contra vg
      by_cases vx : v = x
      · rw [vx] at h; exact lt_irrefl _ h
      · linarith [ins v v1 v2 vg vx]
    -- the ones behind `x` stay behind it
    have keep : SixGoalInsideNear p x (q x) → o * q x 0 ≤ o * p x 0 → (OnCirc (p e) (p f) (p g) ∨ OnCirc (p e) (p f) (p x)) → SixGoalEndsMovingFewNext o q e f g x := fun nx xo cc v v1 v2 vg vx => by
      have vx0 := ins v v1 v2 vg vx
      by_cases hm : q v = p v
      · rw [hm]; linarith
      by_cases so : SeesOpaque p v e ∨ SeesOpaque p v f
      · exact sixGoalInside_order ho nx (C.nearS ⟨v1, v2⟩ so) vx0
      obtain ⟨h, h', lh, lh', ch, ch', -, N | ⟨k, r, L⟩⟩ := sixGoalEndsMovingFew_noSight C ⟨v1, v2⟩ so hm
      · exact sixGoalInside_order ho nx N vx0
      have c1 := (sixGoalInsideMoves_cols ho L.lev L.cX L.dn (L.cr.trans L.ck)).1
      by_cases hr : r = g
      · exfalso
        rcases cc with gc | xc
        · exact nol k L.ki.1 L.ki.2 gc (by rw [L.lev, hr]) (by rw [← hr]; exact L.cr.trans L.ck)
        have sx : SeesOpaque p v x := by
          by_contra ns
          obtain ⟨l, ll, l1, l2, B⟩ := C.blocker ⟨v1, v2⟩ hx vx ns
          obtain ⟨b1, b2⟩ := sixGoalEndsLate_cols B vx0
          exact sixGoalCircle_five C.four.le (fiveQuiet_inner.2 ⟨v1, v2⟩) (fiveQuiet_inner.2 A.1) (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 lh.1) (fiveQuiet_inner.2 ll.1) vg vx (ne0 ch) l1.symm xg.symm (ne0 (gx.trans (vx0.trans ch))) (ne0 (gx.trans b1))
            (ne0 (vx0.trans ch)) l2.symm (ne0 (b2.trans ch)).symm
        have xk : x ≠ k := ne0 (vx0.trans L.ck)
        have xr : x ≠ r := by rw [hr]; exact xg
        exact (SixGoalInsideMovesLong.inside (X := p x) { L with cX := L.seen x (Ne.symm vx) sx, dn := L.low x (Ne.symm vx) sx xk xr, ne := fun h => vx (C.R.inj h).symm } H C.four (C.D v v1 v2)).2 xc
      · have : o * p x 0 ≤ o * p r 0 := by
          by_contra no
          exact hr (beyond r L.ri.1 L.ri.2 (not_le.1 no))
        linarith
    have alone : SixGoalInsideNear p x (q x) → SixGoalEndsMovingFewNext o q e f g x → SixGoalEndsMovingThreeAlone o q e f g := fun nx N => ⟨A.1, fun v v1 v2 v3 => by
      have h := sixGoalInside_order ho gn nx gx
      by_cases vx : v = x
      · rw [vx]; exact h
      · exact h.trans (N v v1 v2 v3 vx)⟩
    rcases K with ⟨xc, k1, k2, tn⟩ | ⟨gc, k1, xc, k2⟩ | ⟨gc, k1, k2⟩
    · -- `x` is on the circle and rests
      have rx : q x = p x := by
        by_contra hm
        by_cases so : SeesOpaque p x e ∨ SeesOpaque p x f
        · exact (sixGoalEndsMovingFew_sight C hx so hm).1 xc
        obtain ⟨h, h', -, lh', -, ch', B, -⟩ := sixGoalEndsMovingFew_noSight C hx so hm
        rw [beyond h' lh'.1.1 lh'.1.2 ch'] at B
        exact tn (sixGoalInsideMoves_turnB B)
      have N := keep (Or.inl rx) (by rw [rx]) (Or.inr xc)
      refine ⟨g, x, alone (Or.inl rx) N, hx, xg, Or.inl ⟨N, ?_⟩⟩
      by_cases hm : q g = p g
      · exact Or.inl (by rw [C.R.ee, C.R.ef, rx, hm]; exact ⟨xc, k1, k2, tn⟩)
      · refine Or.inr (Or.inl ?_)
        rw [C.R.ee, C.R.ef, rx]
        exact ⟨(sixGoalEndsMovingFew_sole C A hm).2, by linarith [sixGoalEndsMovingFew_shortE ho gn ge], xc, by linarith⟩
    · -- both are on the circle and rest
      have rx : q x = p x := by
        by_contra hm
        by_cases so : SeesOpaque p x e ∨ SeesOpaque p x f
        · exact (sixGoalEndsMovingFew_sight C hx so hm).1 xc
        obtain ⟨h, h', -, lh', -, ch', B, -⟩ := sixGoalEndsMovingFew_noSight C hx so hm
        rw [beyond h' lh'.1.1 lh'.1.2 ch'] at lh'
        exact lh'.2.2 gc
      have N := keep (Or.inl rx) (by rw [rx]) (Or.inl gc)
      exact ⟨g, x, alone (Or.inl rx) N, hx, xg, Or.inl ⟨N, Or.inr (Or.inl (by rw [C.R.ee, C.R.ef, rx, rg gc]; exact ⟨gc, k1, xc, k2⟩))⟩⟩
    · -- `x` rests or goes to the circle
      have so : SeesOpaque p x e ∨ SeesOpaque p x f := by
        by_contra so
        by_cases hm : q x = p x
        · -- a blocker beyond `x` is `g`
          have nb := (not_or.1 so).2
          obtain ⟨l, l1, l2, B, -⟩ := StageInside.nearest C.R.inj nb
          have ll := sixGoalReturns_between C.R.inj H (C.D x hx.1 hx.2) (le_of_eq (circ_ends H.lev.symm).2) hx.2 B
          rw [beyond l ll.1.1 ll.1.2 (sixGoalEndsLate_cols B (H.strict hx.1 hx.2).1).2] at ll
          exact ll.2.2 gc
        obtain ⟨h, h', -, lh', -, ch', -, -⟩ := sixGoalEndsMovingFew_noSight C hx so hm
        rw [beyond h' lh'.1.1 lh'.1.2 ch'] at lh'
        exact lh'.2.2 gc
      have nx := C.nearS hx so
      have xo := sixGoalEndsMovingFew_out C hx so (by linarith)
      have N := keep nx xo (Or.inl gc)
      refine ⟨g, x, alone nx N, hx, xg, Or.inl ⟨N, ?_⟩⟩
      by_cases hm : q x = p x
      · exact Or.inr (Or.inr (by rw [C.R.ee, C.R.ef, hm, rg gc]; exact ⟨gc, k1, k2⟩))
      · refine Or.inr (Or.inl ?_)
        rw [C.R.ee, C.R.ef, rg gc]
        refine ⟨gc, by linarith, ?_, by linarith [sixGoalEndsMovingFew_shortF ho nx gx]⟩
        obtain ⟨-, -, -, -, h | ⟨w, hw, wx, w0, -⟩ | ⟨-, l, -, hl, -, l1, -, l0⟩⟩ := sixGoalEndsMovingFew_sight C hx so hm
        · exact h
        · exfalso
          by_cases wg : w = g
          · rw [← wg, w0] at gx; exact lt_irrefl _ gx
          · have := ins w hw.1 hw.2 wg wx
            rw [w0] at this; exact lt_irrefl _ this
        · rw [beyond l hl.1 hl.2 l0] at l1
          exact (nol x hx.1 hx.2 gc l1.symm gx).elim
  · -- `x` shares its column: nobody is blind
    have y0' : o * p y 0 = o * p x 0 := by rw [e0]
    have sg : ∀ v, v ≠ e → v ≠ f → v ≠ g → SeesOpaque p v e ∨ SeesOpaque p v f := fun v v1 v2 vg => by
      by_contra so
      obtain ⟨na, nb⟩ := not_or.1 so
      obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
      obtain ⟨h, -, -, B, -⟩ := StageInside.nearest C.R.inj na
      obtain ⟨h', -, -, B', -⟩ := StageInside.nearest C.R.inj nb
      have lh := sixGoalReturns_between C.R.inj H (C.D v v1 v2) (le_of_eq ce) v1 B
      have lh' := sixGoalReturns_between C.R.inj H (C.D v v1 v2) (le_of_eq cf) v2 B'
      have ch := (sixGoalEndsLate_cols (o := -o) B (by linarith [(H.strict v1 v2).2])).2
      have ch' := (sixGoalEndsLate_cols B' (H.strict v1 v2).1).2
      have hg : h ≠ g := fun e => lh.2.2 (e ▸ gc)
      have hg' : h' ≠ g := fun e => lh'.2.2 (e ▸ gc)
      have vh : v ≠ h := ne0 (by linarith)
      have hh : h' ≠ h := ne0 (by linarith)
      have who : ∀ w, (w ≠ e ∧ w ≠ f) → w ≠ g → w = v ∨ w = h ∨ w = h' := fun w hw wg => by
        by_contra no
        simp only [not_or] at no
        exact sixGoalCircle_five C.four.le (fiveQuiet_inner.2 ⟨v1, v2⟩) (fiveQuiet_inner.2 lh.1) (fiveQuiet_inner.2 lh'.1) (fiveQuiet_inner.2 A.1) (fiveQuiet_inner.2 hw) vh (ne0 ch').symm vg (Ne.symm no.1) hh.symm hg (Ne.symm no.2.1) hg' (Ne.symm no.2.2) (Ne.symm wg)
      rcases who x hx xg with h1 | h1 | h1 <;> rcases who y hy yg with h2 | h2 | h2 <;> rw [h1] at y0' yx <;> rw [h2] at y0' yx <;> first | exact yx rfl | linarith
    have near : ∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v) := fun v v1 v2 => by
      by_cases vg : v = g
      · rw [vg]; exact gn
      · exact C.nearS ⟨v1, v2⟩ (sg v v1 v2 vg)
    have mem : ∀ {v}, v ∈ (fiveQuietInner e f).erase g ↔ v ≠ g ∧ (v ≠ e ∧ v ≠ f) := by intro v; rw [Finset.mem_erase, fiveQuiet_inner]
    have A' : SixGoalEndsMovingThreeAlone o q e f g := ⟨A.1, fun v v1 v2 v3 => sixGoalInside_order ho gn (near v v1 v2) (A.2 v v1 v2 v3)⟩
    have cl := sixGoalEndsMovingFew_cntLe (p := p) C.four A.1 hx xg hy yg yx e0
    have pl := mul_le_mul_of_nonneg_right (sixGoalEndsMovingFew_powLe cl) W0.le
    have mono : sixGoalEndsMovingFewCnt p e f g ≤ sixGoalEndsMovingFewCnt q e f g := by
      obtain ⟨m1, m2, -⟩ := sixGoalEndsBothShared_mono (p := p) (q := q) (S := (fiveQuietInner e f).erase g) (A := p e) (B := p f) (fun v hv => near v (mem.1 hv).2.1 (mem.1 hv).2.2) fun v hv hc => by
        obtain ⟨v1, v2⟩ := mem.1 hv
        by_cases h : q v = p v
        · rw [h]; exact hc
        · exact absurd hc (sixGoalEndsMovingFew_sight C v2 (sg v v2.1 v2.2 v1) h).1
      unfold sixGoalEndsMovingFewCnt
      rw [C.R.ee, C.R.ef]; omega
    obtain ⟨x', hx', top'⟩ := ((fiveQuietInner e f).erase g).exists_min_image (fun v => o * q v 0) ⟨x, mem.2 ⟨xg, hx⟩⟩
    obtain ⟨xg', hx'⟩ := mem.1 hx'
    have top' : ∀ v, v ≠ e → v ≠ f → v ≠ g → o * q x' 0 ≤ o * q v 0 := fun v v1 v2 v3 => top' v (mem.2 ⟨v3, v1, v2⟩)
    -- `x'` was in the column of `x`
    have x0 : p x' 0 = p x 0 := by
      have : o * p x' 0 = o * p x 0 := by
        refine le_antisymm ?_ (top x' hx'.1 hx'.2 xg')
        by_contra no
        exact absurd (sixGoalInside_order ho (near x hx.1 hx.2) (near x' hx'.1 hx'.2) (not_le.1 no)) (not_lt.2 (top' x hx.1 hx.2 xg))
      rcases ho with ho | ho <;> rw [ho] at this <;> linarith
    have x0' : o * p x' 0 = o * p x 0 := by rw [x0]
    refine ⟨g, x', A', hx', xg', ?_⟩
    by_cases sh : ∃ y', (y' ≠ e ∧ y' ≠ f) ∧ y' ≠ g ∧ y' ≠ x' ∧ q y' 0 = q x' 0
    · refine Or.inr ⟨by rw [C.R.ee, C.R.ef, rg gc]; exact gc, by rw [C.R.ee, rg gc]; exact gK', sh, top', ?_⟩
      rw [C.R.ee]
      by_cases hm : q x' = p x'
      · rw [hm, x0']
        exact hN.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) mono) W0.le)
      · have tk := sixGoalEndsMovingFew_token C A gc hx xg top sg (by linarith [oK x hx.1 hx.2 xg]) hx' xg' x0 hm
        have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 / 3 by norm_num) tk) W0.le
        rw [pow_succ] at h1
        have h2 := sixGoalEndsMovingFew_shortE ho (near x' hx'.1 hx'.2) (H.strict hx'.1 hx'.2).2
        rw [x0'] at h2
        linarith
    · refine Or.inl ⟨fun v v1 v2 v3 v4 => lt_of_le_of_ne (top' v v1 v2 v3) fun h => sh ⟨v, ⟨v1, v2⟩, v3, v4, by rcases ho with ho | ho <;> rw [ho] at h <;> linarith⟩, Or.inr (Or.inr ?_)⟩
      rw [C.R.ee, C.R.ef, rg gc]
      have h2 := sixGoalEndsMovingFew_shortF ho (near x' hx'.1 hx'.2) (A.2 x' hx'.1 hx'.2 xg')
      rw [x0'] at h2
      exact ⟨gc, gK', by linarith⟩


/-! ## The early rounds -/

/-- In the early rounds at most two robots share the outermost column. -/
theorem SixGoalEndsMovingFewEarly.two (S : SixGoalEndsMovingFewStart W o p0 e f a b) (E : SixGoalEndsMovingFewEarly W o p0 p e f a b) (hj : j ≠ e ∧ j ≠ f) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (vj : v ≠ j) (wj : w ≠ j) (vw : v ≠ w)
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
  rcases E with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨g, A, -⟩
  exacts [key h, key h, al g A]

/-- **Two robots of the outermost column move in one round only if neither moved since the way out**; so their depths have the bounds of the start. -/
theorem SixGoalEndsMovingFewEarly.pair (S : SixGoalEndsMovingFewStart W o p0 e f a b) (ee : p e = p0 e) (third : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0) (E : SixGoalEndsMovingFewEarly W o p0 p e f a b) (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (hz : z ≠ e ∧ z ≠ f) (zj : z ≠ j)
    (last : ∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0) (z0 : p z 0 = p j 0) (mz : q z ≠ p z) (mj : q j ≠ p j) :
    o * p e 0 - o * p z 0 ≤ W ∧ (p z 1 - p e 1) ^ 2 ≤ 3 * W * (o * p e 0 - o * p z 0) ∧ (p z 1 - p e 1) ^ 2 ≤ 2 * W * W := by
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
  rcases E with ⟨h1, h2, h⟩ | ⟨-, h, -, k⟩ | ⟨g, A, -⟩
  · rw [ee]
    have : p z = p0 z := by rcases key h z hz z0' with e1 | e1 <;> rw [e1] <;> assumption
    rw [this]
    exact ⟨(S.col z hz.1 hz.2).2.le, S.toE z hz.1 hz.2, S.deep z hz.1 hz.2⟩
  · exfalso
    have nz := (sixGoalEndsMovingShared_step C hz (fun v v1 v2 => by rw [z0']; exact last v v1 v2) (third z hz.1 hz.2) mz).1
    have nj := (sixGoalEndsMovingShared_step C hj last (third j hj.1 hj.2) mj).1
    rcases key h z hz z0' with h1 | h1 <;> rcases key h j hj rfl with h2 | h2
    · exact zj (h1.trans h2.symm)
    · rw [h1] at nz; rw [h2] at nj; exact k.elim nz nj
    · rw [h1] at nz; rw [h2] at nj; exact k.elim nj nz
    · exact zj (h1.trans h2.symm)
  · exact (al g A).elim

/-- **`j` and a robot `x` of its column do not move at once in the last round**: after it `j` is not on the circle and on the line from `z` to `f`; `y` is between `z` and `e`; `z` is lower than `j`. -/
theorem SixGoalEndsMovingFewEarly.joint (S : SixGoalEndsMovingFewStart W o p0 e f a b) (ee : p e = p0 e) (ef : p f = p0 f) (third : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0) (E : SixGoalEndsMovingFewEarly W o p0 p e f a b) (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (hz : z ≠ e ∧ z ≠ f) (zj : z ≠ j) (zy : z ≠ y)
    (all : ∀ v, v ≠ e ∧ v ≠ f → v = i ∨ v = j ∨ v = y ∨ v = z) (zi : o * q z 0 < o * q i 0) (jc : ¬ OnCirc (p e) (p f) (q j)) (zl : q z 1 < q j 1)
    (B1 : StageInside.Between q z j f) (B2 : StageInside.Between q z y e) (hx : x ≠ e ∧ x ≠ f) (xj : x ≠ j) (last : ∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0) (x0 : p x 0 = p j 0) (mx : q x ≠ p x) (mj : q j ≠ p j) : False := by
  have H := C.R.old
  have Hq := C.R.new
  have ho := H.ho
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
      E.two S hj hx hz xj zj n last x0 (by rw [x0] at h; rcases ho with ho | ho <;> rw [ho] at h <;> linarith)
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
    by_contra n; exact E.two S hj hg hx gj xj n last g0 x0
  rw [gx] at g1
  obtain ⟨-, lt', -, k'⟩ := sixGoalEndsMovingShared_step C hx lastx (third x hx.1 hx.2) mx
  have dj := (C.sighted hj (Or.inr (near j hj last)) mj).2.2.2.2.1
  have zc : OnCirc (p e) (p f) (q x) := by
    refine k'.resolve_right ?_
    rintro ⟨h, hh, h1, h2, h3⟩
    have hj' : h = j := by
      by_contra n; exact E.two S hj hh hx n xj h1 last (h2.trans x0) x0
    rw [hj'] at h3; linarith
  obtain ⟨CW, d4, d2⟩ := E.pair S ee third C hj hx xj last x0 mx mj
  have far := S.far
  rw [← ee, ← ef] at far
  rw [sixGoalEndsLate_circ ho H.lev.symm] at zc
  obtain ⟨t, t0, t1, e0, e1⟩ := B1
  rw [C.R.ef] at e0 e1
  have zq := (Hq.strict hx.1 hx.2).1
  have C0 := (H.strict hx.1 hx.2).2
  have lowq := Hq.low j hj.1 hj.2
  rw [C.R.ee] at lowq
  rw [C.R.ef] at zq
  have dd : (q j 1 - p e 1) ^ 2 ≤ (p x 1 - p e 1) ^ 2 := by nlinarith
  refine sixGoalEndsMovingFew_lineReal (W := W) (W' := o * p e 0 - o * p f 0) (C := o * p e 0 - o * p x 0) (Z := o * p e 0 - o * q x 0) (L := o * p e 0 - o * q j 0) (D := q j 1 - p e 1) (h := q x 1 - p e 1) (t := t) S.W0 far (by linarith) CW (by linarith)
    (by linarith) ?_ ?_ zc (dd.trans d4) (dd.trans d2)
  · rw [e0]; ring
  · rw [e1, H.lev]; ring

/-- **An early round is followed by an early or a late round**; a step is short, or every robot sees an end after the round. -/
theorem SixGoalEndsMovingFewEarly.next (S : SixGoalEndsMovingFewStart W o p0 e f a b) (ee : p e = p0 e) (third : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0) (E : SixGoalEndsMovingFewEarly W o p0 p e f a b) (C : SixGoalInsideMovesClean χ col τ s o p q e f) :
    SixGoalEndsMovingFewEarly W o p0 q e f a b ∨ SixGoalEndsMovingFewLate W o q e f := by
  have W0 := S.W0
  have ho := C.R.old.ho
  have far : ∀ v, v ≠ e → v ≠ f → ¬ SixGoalInsideNear p v (q v) → ∃ k r h h', SixGoalInsideMovesLong o p e f v k r h h' (q v) := fun v v1 v2 nv => by
    have hm : q v ≠ p v := fun h => nv (Or.inl h)
    have so : ¬ (SeesOpaque p v e ∨ SeesOpaque p v f) := fun so => nv (C.nearS ⟨v1, v2⟩ so)
    obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, r, h, h', Q⟩ := sixGoalEndsLate_blind C ⟨v1, v2⟩ na nb hm
    exact ⟨k, r, h, h', Q.long ⟨v1, v2⟩ hm nv⟩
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
      (SixGoalEndsMovingFewEarly W o p0 q e f a b ∨ SixGoalEndsMovingFewLate W o q e f) := fun x x' hx last rest lt bd => by
    refine Or.inl (Or.inr (Or.inr ⟨x, aln x x' hx last rest lt, Or.inl ?_⟩))
    rw [C.R.ee]
    by_cases hm : q x = p x
    · rw [hm]; linarith
    · linarith [(stp x hx last hm).2.2.1]
  -- `g` goes past `x`, which is on the circle in the same column
  have past : ∀ g x, (g ≠ e ∧ g ≠ f) → (x ≠ e ∧ x ≠ f) → x ≠ g → p x 0 = p g 0 → (∀ v, v ≠ e → v ≠ f → o * p g 0 ≤ o * p v 0) → (∀ v, v ≠ e → v ≠ f → v ≠ g → v ≠ x → o * p g 0 < o * p v 0) → OnCirc (p e) (p f) (p x) → q x = p x → q g ≠ p g →
      3 * (o * p e 0 - o * p g 0) ≤ 4 * W → (SixGoalEndsMovingFewEarly W o p0 q e f a b ∨ SixGoalEndsMovingFewLate W o q e f) := fun g x hg hx xg x0 last rest cx rx mg bd => by
    obtain ⟨-, l1, l2, -⟩ := stp g hg last mg
    have x0' : o * p x 0 = o * p g 0 := by rw [x0]
    refine Or.inr ⟨g, x, aln g x hg last rest (by rw [rx, x0']; exact l1), hx, xg, Or.inl ⟨fun v v1 v2 v3 v4 => ?_, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩⟩
    · exact ins x hx (fun w w1 w2 => by rw [x0']; exact last w w1 w2) v v1 v2 (by rw [x0']; exact rest v v1 v2 v3 v4)
    · rw [C.R.ee, C.R.ef, rx]; exact cx
    · rw [C.R.ee, rx, x0']; exact bd
    · rw [C.R.ee, rx, x0']; linarith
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
  have lasts : p a 0 = p b 0 → (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) → (∀ v, v ≠ e → v ≠ f → o * p a 0 ≤ o * p v 0) ∧ ∀ v, v ≠ e → v ≠ f → o * p b 0 ≤ o * p v 0 := fun t l => by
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
  rcases E with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨g, A, h2⟩
  · -- neither has moved yet
    have t : p a 0 = p b 0 := by rw [h1, h2]; exact S.tie
    obtain ⟨la, lb⟩ := lasts t h3
    have bd := (S.col a S.ai.1 S.ai.2).2
    rw [← ee, ← h1] at bd
    have h3' : ∀ v, v ≠ e → v ≠ f → v ≠ b → v ≠ a → o * p b 0 < o * p v 0 := fun v v1 v2 v3 v4 => by rw [← t]; exact h3 v v1 v2 v4 v3
    by_cases ma : q a = p a <;> by_cases mb : q b = p b
    · exact Or.inl (Or.inl ⟨ma.trans h1, mb.trans h2, fun v v1 v2 v3 v4 => ins a S.ai la v v1 v2 (h3 v v1 v2 v3 v4)⟩)
    · refine alone b a S.bi lb h3' ?_ (by rw [← t]; linarith)
      rw [ma, t]; exact (stp b S.bi lb mb).2.1
    · refine alone a b S.ai la h3 ?_ (by linarith)
      rw [mb, ← t]; exact (stp a S.ai la ma).2.1
    · rcases lt_trichotomy (o * q a 0) (o * q b 0) with h | h | h
      · exact alone a b S.ai la h3 h (by linarith)
      · refine Or.inl (Or.inr (Or.inl ⟨by rcases ho with ho | ho <;> rw [ho] at h <;> linarith, fun v v1 v2 v3 v4 => ins a S.ai la v v1 v2 (h3 v v1 v2 v3 v4), by rw [C.R.ee]; linarith [(stp a S.ai la ma).2.2.1], ?_⟩))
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
    · exact Or.inl (Or.inr (Or.inl ⟨by rw [ma, mb]; exact h1, fun v v1 v2 v3 v4 => ins a S.ai la v v1 v2 (h2 v v1 v2 v3 v4), by rw [C.R.ee, ma]; exact h3, by rw [C.R.ee, C.R.ef, ma, mb]; exact h4⟩))
    · exact past b a S.bi S.ai S.ab h1 lb (fun v v1 v2 v3 v4 => by rw [← h1]; exact h2 v v1 v2 v4 v3) (h4.resolve_right fun h => mb (rs' h)) ma mb (by rw [← h1]; exact h3)
    · exact past a b S.ai S.bi S.ab.symm h1.symm la h2 (h4.resolve_left fun h => ma (rs h)) mb ma h3
    · exact absurd h4 (not_or.2 ⟨fun h => ma (rs h), fun h => mb (rs' h)⟩)
  · -- one robot is alone in it
    obtain ⟨A', k⟩ := sole g A
    by_cases hm : q g = p g
    · refine Or.inl (Or.inr (Or.inr ⟨g, A', ?_⟩))
      rw [C.R.ee, C.R.ef, hm]; exact h2
    obtain ⟨k1, k2⟩ := k hm
    have h2 := h2.resolve_right fun h => k2 h.1
    have sg := (stp g A.1 (fun v v1 v2 => A.le v1 v2) hm).2.2.1
    have gn : SixGoalInsideNear p g (q g) := C.nearS A.1 (Or.inr (sf g A.1 fun v v1 v2 => A.le v1 v2))
    by_cases cl : ∃ v, (v ≠ e ∧ v ≠ f) ∧ v ≠ g ∧ o * p v 0 - o * p g 0 ≤ W
    · -- somebody is close behind it
      obtain ⟨v, hv, vg, hW⟩ := cl
      refine Or.inl (Or.inr (Or.inr ⟨g, A', Or.inr ?_⟩))
      rw [C.R.ee, C.R.ef]
      exact ⟨k1, by linarith [sixGoalEndsMovingFew_shortE ho gn (A.2 v hv.1 hv.2 vg)]⟩
    push Not at cl
    have small : ∀ v, v ≠ e → v ≠ f → v ≠ g → 3 * (o * p e 0 - o * p v 0) < W := fun v v1 v2 v3 => by linarith [cl v ⟨v1, v2⟩ v3]
    -- a short step ends within `4 W / 9`, a long one within `4 W / 3`
    have nb : ∀ v, v ≠ e → v ≠ f → v ≠ g → SixGoalInsideNear p v (q v) → 9 * (o * p e 0 - o * q v 0) ≤ 4 * W := fun v v1 v2 v3 N => by
      linarith [sixGoalEndsMovingFew_shortE ho N (C.R.old.strict v1 v2).2, small v v1 v2 v3]
    have fb : ∀ v, v ≠ e → v ≠ f → v ≠ g → 3 * (o * p e 0 - o * q v 0) ≤ 4 * W := fun v v1 v2 v3 => by
      by_cases N : SixGoalInsideNear p v (q v)
      · linarith [nb v v1 v2 v3 N]
      · obtain ⟨k, r, h, h', L⟩ := far v v1 v2 N
        have h1 := (sixGoalInsideMoves_cols ho L.lev L.cX L.dn (L.cr.trans L.ck)).1
        linarith [A.le L.ri.1 L.ri.2]
    have blind : ∀ v, v ≠ e → v ≠ f → ¬ SixGoalInsideNear p v (q v) → ¬ SeesOpaque p v e ∧ ¬ SeesOpaque p v f := fun v v1 v2 nv => not_or.1 fun so => nv (C.nearS ⟨v1, v2⟩ so)
    have oneB : ∀ v w, (v ≠ e ∧ v ≠ f) → (w ≠ e ∧ w ≠ f) → ¬ SixGoalInsideNear p v (q v) → ¬ SixGoalInsideNear p w (q w) → v = w := fun v w hv hw nv nw => by
      obtain ⟨v1, v2⟩ := blind v hv.1 hv.2 nv
      obtain ⟨w1, w2⟩ := blind w hw.1 hw.2 nw
      have H := C.R.old
      rcases ho with ho | ho <;> rw [ho] at H
      · exact sixGoalEndsBothShared_oneBlind (Pair.swap H) (fun v h1 h2 => (fiveQuiet_disc_swap H.lev.symm).1 (C.D v h2 h1)) C.R.inj (by rw [sixGoalInsideMoves_innerSwap]; exact C.four) hv.symm hw.symm v2 v1 w2 w1
      · exact sixGoalEndsBothShared_oneBlind H C.D C.R.inj C.four hv hw v1 v2 w1 w2
    have mem : ∀ {v}, v ∈ (fiveQuietInner e f).erase g ↔ v ≠ g ∧ (v ≠ e ∧ v ≠ f) := by intro v; rw [Finset.mem_erase, fiveQuiet_inner]
    obtain ⟨y, hy⟩ : ((fiveQuietInner e f).erase g).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (fiveQuiet_inner.2 A.1), C.four]; omega)
    obtain ⟨x, hx, top⟩ := ((fiveQuietInner e f).erase g).exists_min_image (fun v => o * q v 0) ⟨y, hy⟩
    obtain ⟨xg, hx'⟩ := mem.1 hx
    have top : ∀ v, v ≠ e → v ≠ f → v ≠ g → o * q x 0 ≤ o * q v 0 := fun v v1 v2 v3 => top v (mem.2 ⟨v3, v1, v2⟩)
    have gK : 9 * (o * p e 0 - o * q g 0) ≤ 16 * W := by linarith
    refine Or.inr ⟨g, x, A', hx', xg, ?_⟩
    by_cases sh : ∃ y, (y ≠ e ∧ y ≠ f) ∧ y ≠ g ∧ y ≠ x ∧ q y 0 = q x 0
    · refine Or.inr ⟨by rw [C.R.ee, C.R.ef]; exact k1, by rw [C.R.ee]; exact gK, sh, top, ?_⟩
      obtain ⟨y, hy, yg, yx, y0⟩ := sh
      have x9 : 9 * (o * p e 0 - o * q x 0) ≤ 4 * W := by
        by_cases N : SixGoalInsideNear p x (q x)
        · exact nb x hx'.1 hx'.2 xg N
        by_cases N' : SixGoalInsideNear p y (q y)
        · rw [← y0]; exact nb y hy.1 hy.2 yg N'
        · exact absurd (oneB y x hy hx' N' N) yx
      have c1 : 1 ≤ sixGoalEndsMovingFewCnt q e f g := by
        have : 0 < sixGoalEndsBothSharedCols q ((fiveQuietInner e f).erase g) := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hx⟩
        unfold sixGoalEndsMovingFewCnt; omega
      have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 / 3 by norm_num) c1) W0.le
      rw [pow_one] at h1
      rw [C.R.ee]; linarith
    · refine Or.inl ⟨fun v v1 v2 v3 v4 => lt_of_le_of_ne (top v v1 v2 v3) fun h => sh ⟨v, ⟨v1, v2⟩, v3, v4, by rcases ho with ho | ho <;> rw [ho] at h <;> linarith⟩, Or.inr (Or.inr ?_)⟩
      rw [C.R.ee, C.R.ef]
      exact ⟨k1, gK, by linarith [fb x hx'.1 hx'.2 xg]⟩


/-- In the early rounds all are in the third next to `e`. -/
theorem SixGoalEndsMovingFewAt.thirds (S : SixGoalEndsMovingFewStart W o p0 e f a b) (R : SixGoalEndsMovingFewAt W o p0 p e f a b) (E : SixGoalEndsMovingFewEarly W o p0 p e f a b) : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0 := fun v v1 v2 => by
  have far := S.far
  rw [← R.ee, ← R.ef] at far
  linarith [(E.wide S R.ee).1 v v1 v2]

/-- **One round.**  The state goes on, if nobody leaves the disc; a step is short, or every robot sees an end after the round. -/
theorem SixGoalEndsMovingFewAt.next (S : SixGoalEndsMovingFewStart W o p0 e f a b) (R : SixGoalEndsMovingFewAt W o p0 p e f a b) (C : SixGoalInsideMovesClean χ col τ s o p q e f) :
    SixGoalEndsMovingFewAt W o p0 q e f a b ∧ ((∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)) ∨ SixGoalInsideMovesDead q e f) := by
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
  have wide := S.far
  rw [← R.ee, ← R.ef] at wide
  refine ⟨⟨C.R.new, C.R.ee.trans R.ee, C.R.ef.trans R.ef, fun v v1 v2 => by rw [C.R.ee, C.R.ef]; exact C.Dq v v1 v2, fun v v1 v2 => ?_, R.out.elim (fun E => E.next S R.ee (R.thirds S E) C) fun Q => Or.inr (Q.next S.W0 wide C)⟩, K2⟩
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
/-- **The bound next to `e` stays**: the argument of `SixGoalEndsSharedStart.bound`, with the factor 3. -/
theorem SixGoalEndsMovingFewStart.bound (S : SixGoalEndsMovingFewStart W o (c u) e f a b) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsMovingFewAt W o (c u) (c t) e f a b) (Q : SixGoalEndsLateHist χ col σ o c e f u r) (four : (fiveQuietInner e f).card = 4) :
    ∀ t, u ≤ t → t ≤ r → ∀ v, (v ≠ e ∧ v ≠ f) → (∀ w, w ≠ e → w ≠ f → o * c t w 0 ≤ o * c t v 0) → ¬ OnCirc (c t e) (c t f) (c t v) → (c t v 1 - c t e 1) ^ 2 ≤ 3 * W * (o * c t e 0 - o * c t v 0) := fun t h => by
  have kW : 0 ≤ 3 * W := by linarith [S.W0]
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
    have le := sixGoalEndsMovingFew_out C hv (Or.inl (sixGoalEndsShared_sees C.R.inj C.R.old hv back)) (((R t h (by omega)).third S four hv).resolve_right fun A => by
      have two : ∀ w, (w ≠ e ∧ w ≠ f) → w = v := fun w hw => by
        by_contra n; linarith [A.2 w hw.1 hw.2 n, back w hw.1 hw.2]
      exact S.ab ((two a S.ai).trans (two b S.bi).symm))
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

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o W : ℝ} {a b e f v z : Fin n} {u r : ℕ}

/-- **No sink of a robot `z` leaves the disc if `z` is in the third next to one end, or alone outermost.**  The first two cases follow the proof of `sixGoalEndsLate_noSink`, which asks for the third of all robots. -/
theorem sixGoalEndsMovingFew_noSink {x : P} (H : Pair (-1) p a b) (all : ∀ v ∈ fiveQuietInner a b, InDisc (p a) (p b) (p v)) (hz : z ∈ fiveQuietInner a b)
    (third : (3 * (p z 0 - p a 0) ≤ p b 0 - p a 0 ∨ 3 * (p b 0 - p z 0) ≤ p b 0 - p a 0) ∨ (∀ v ∈ fiveQuietInner a b, v ≠ z → p v 0 < p z 0) ∨ ∀ v ∈ fiveQuietInner a b, v ≠ z → p z 0 < p v 0) (out : ¬ InDisc (p a) (p b) x) : ¬ (SixGoalEndsLowMid p a b z x ∨ SixGoalEndsLowSeen p a b z x) := by
  have hab := fiveQuiet_lt H
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H hz
  rcases third with third | far
  swap
  · -- no robot shares its column, and there are not robots on both sides of it
    have one : ∀ v ∈ fiveQuietInner a b, p v 0 = p z 0 → p v 1 < p z 1 → False := fun v hv h h' => by
      have vz : v ≠ z := fun e => by rw [e] at h'; exact lt_irrefl _ h'
      rcases far with t | t <;> have := t v hv vz <;> rw [h] at this <;> exact lt_irrefl _ this
    rintro (⟨-, -, -, -, -, -, -, ⟨v, hv, h, h', -⟩, -⟩ | Q)
    · exact one v hv h h'
    rcases Q.why with ⟨v, hv, h, h', -⟩ | ⟨v, hv, w, hw, -, -, vz, zw, -⟩
    · exact one v hv h h'
    · rcases far with t | t
      · linarith [t w hw fun e => by rw [e] at zw; exact lt_irrefl _ zw]
      · linarith [t v hv fun e => by rw [e] at vz; exact lt_irrefl _ vz]
  rintro (Q | Q)
  · obtain ⟨k, hk, l, hl, -, -, -, -, -, q1, q2, q3⟩ := Q
    have k0 := (fiveQuiet_strict H hk).1
    have l0 := (fiveQuiet_strict H hl).2
    have := le_abs_self (p a 0 + p b 0 - 2 * p z 0)
    have := neg_le_abs (p a 0 + p b 0 - 2 * p z 0)
    rcases third with t | t <;> have := t <;> linarith
  · have wa := Q.wa
    have wb := Q.wb
    have low := Q.low
    have zl := fiveQuiet_low H hz
    have a1 := le_abs_self (x 0 - p z 0)
    have a2 := neg_le_abs (x 0 - p z 0)
    refine out ?_
    rcases Q.why with ⟨v, hv, v0, v1, v2⟩ | ⟨v, hv, w, hw, v1, w1, vz, zw, d1, d2, -, -⟩
    · refine sixGoalEndsLow_toMiddle hab (all v hv) v2.le low.le ?_
      rw [v0]
      rcases third with t | t
      · have := t
        have x0 : p z 0 ≤ x 0 := Q.right.elim id fun h => by linarith
        exact mul_nonneg (by linarith) (by linarith)
      · have := t
        have x0 : x 0 ≤ p z 0 := Q.left.elim id fun h => by linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have Dv := (inDisc_iff hab).1 (all v hv)
      have Dw := (inDisc_iff hab).1 (all w hw)
      have v0 := (fiveQuiet_strict H hv).1
      have w0 := (fiveQuiet_strict H hw).2
      rw [inDisc_iff hab]
      rcases third with t | t
      · have := t
        have x0 : p z 0 ≤ x 0 := Q.right.elim id fun h => by linarith
        have h := sixGoalEndsLate_flankReal (W := p b 0 - p a 0) (Z := p z 0 - p a 0) (V := p v 0 - p a 0) (d := p a 1 - p v 1) (h := p a 1 - x 1) (X := x 0 - p a 0) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith
      · have := t
        have x0 : x 0 ≤ p z 0 := Q.left.elim id fun h => by linarith
        have h := sixGoalEndsLate_flankReal (W := p b 0 - p a 0) (Z := p b 0 - p z 0) (V := p b 0 - p w 0) (d := p a 1 - p w 1) (h := p a 1 - x 1) (X := p b 0 - x 0) (by linarith) (by linarith) (by nlinarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith

/-- **How a robot leaves the disc if it is in the third next to the end `e`, or alone outermost next to `f`**: only blind, with one level robot hiding its end and one that does not. -/
theorem sixGoalEndsMovingFew_shape (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (H : Pair o (c r) e f) (all : ∀ v, v ≠ e → v ≠ f → InDisc (c r e) (c r f) (c r v)) (hz : z ≠ e ∧ z ≠ f)
    (third : 3 * (o * c r e 0 - o * c r z 0) ≤ o * c r e 0 - o * c r f 0 ∨ SixGoalEndsMovingThreeAlone o (c r) e f z) (out : ¬ InDisc (c r e) (c r f) (c (r + 1) z)) :
    ∃ k l y, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ (y ≠ e ∧ y ≠ f) ∧ SixGoalEndsLateOne o (c r) e f z k l y (c (r + 1) z) := by
  have hm : c (r + 1) z ≠ c r z := fun h => out (h ▸ all z hz.1 hz.2)
  rcases H.ho with rfl | rfl
  · have K : Pair (-1) (c r) f e := Pair.swap H
    have ds := fun y => fiveQuiet_disc_swap (y := y) H.lev.symm
    have hz' : z ∈ fiveQuietInner f e := fiveQuiet_inner.2 hz.symm
    have all' : ∀ v ∈ fiveQuietInner f e, InDisc (c r f) (c r e) (c r v) := fun v hv => (ds _).1 (all v (fiveQuiet_inner.1 hv).2 (fiveQuiet_inner.1 hv).1)
    have out' : ¬ InDisc (c r f) (c r e) (c (r + 1) z) := fun h => out ((ds _).2 h)
    rcases sixGoalEndsLow_shape hχ hr (by rw [sixGoalInsideMoves_innerSwap, four]) K all' hz' hm out' with ⟨k, hk, l, hl, q1, q2, q3, q4, q5, y, hy, y1, y2, y3, q⟩ | Q
    · refine ⟨l, k, y, (fiveQuiet_inner.1 hl).symm, (fiveQuiet_inner.1 hk).symm, (fiveQuiet_inner.1 hy).symm, by linarith, by linarith, q3.symm, by rw [← q3]; exact q4, (fiveQuiet_disc_swap q3).1 q5, ⟨y1, y3, y2⟩, q.symm⟩
    · refine absurd Q (sixGoalEndsMovingFew_noSink K all' hz' (third.imp (fun h => Or.inr (by linarith)) fun A => Or.inr fun v hv n => by linarith [A.2 v (fiveQuiet_inner.1 hv).2 (fiveQuiet_inner.1 hv).1 n]) out')
  · have hz' : z ∈ fiveQuietInner e f := fiveQuiet_inner.2 hz
    have all' : ∀ v ∈ fiveQuietInner e f, InDisc (c r e) (c r f) (c r v) := fun v hv => all v (fiveQuiet_inner.1 hv).1 (fiveQuiet_inner.1 hv).2
    rcases sixGoalEndsLow_shape hχ hr four.le H all' hz' hm out with ⟨k, hk, l, hl, q1, q2, q3, q4, q5, y, hy, y1, y2, y3, q⟩ | Q
    · exact ⟨k, l, y, fiveQuiet_inner.1 hk, fiveQuiet_inner.1 hl, fiveQuiet_inner.1 hy, by linarith, by linarith, q3, q4, q5, ⟨y1, y2, y3⟩, q⟩
    · refine absurd Q (sixGoalEndsMovingFew_noSink H all' hz' (third.imp (fun h => Or.inl (by linarith)) fun A => Or.inl fun v hv n => by linarith [A.2 v (fiveQuiet_inner.1 hv).1 (fiveQuiet_inner.1 hv).2 n]) out)

/-- **No robot leaves the disc in round `r`**, if none did since the way out and the steps were short, or every robot sees an end. -/
theorem sixGoalEndsMovingFew_noExit (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsMovingFewStart W o (c u) e f a b) (ur : u ≤ r) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsMovingFewAt W o (c u) (c t) e f a b)
    (P : Pair o (c (r + 1)) e f) (Q : SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) (ee : c (r + 1) e = c r e) (hz : z ≠ e ∧ z ≠ f) : InDisc (c r e) (c r f) (c (r + 1) z) := by
  by_contra out
  have Rr := R r ur le_rfl
  have H := Rr.H
  have ho := H.ho
  have hp := hr.inj r
  have hm : c (r + 1) z ≠ c r z := fun h => out (h ▸ Rr.D z hz.1 hz.2)
  obtain ⟨k, l, y, hk, hl, hy, lz, zk, lev, zl, hx, ⟨yz, yk, yl⟩, one⟩ := sixGoalEndsMovingFew_shape hχ hr four H Rr.D hz (Rr.third S four hz) out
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
  -- in a late round nobody can leave the disc
  have wfar := S.far
  rw [← Rr.ee, ← Rr.ef] at wfar
  have yo : SixGoalReturnsLoose (c r) e f y := by
    rcases one with ⟨-, b2, -⟩ | ⟨-, b2, -⟩
    · exact sixGoalReturns_between hp H (Rr.D z hz.1 hz.2) (le_of_eq cf) hz.2 b2
    · exact sixGoalReturns_between hp H (Rr.D z hz.1 hz.2) (le_of_eq ce) hz.1 b2
  have early : ¬ SixGoalEndsMovingFewLate W o (c r) e f := fun Q => by
    have W0 := S.W0
    obtain ⟨g', A', wg, -⟩ := Q.wide W0 four
    obtain ⟨g, x, A, hx', xg, Q⟩ := Q
    have who : ∀ g, SixGoalEndsMovingThreeAlone o (c r) e f g → g = l := fun g A => by
      by_contra n
      linarith [A.2 l hl.1 hl.2 (Ne.symm n), lastR g A.1.1 A.1.2 n]
    have eg := who g A
    have eg' := who g' A'
    subst eg
    rw [eg'] at wg
    have circ : ¬ OnCirc (c r e) (c r f) (c r g) := fun gc => sixGoalEndsMovingFew_noLevel H (Rr.D k hk.1 hk.2) gc lev (lz.trans zk) (by linarith)
    rcases Q with ⟨ins, ⟨xc, -, -, tn⟩ | ⟨gc, -⟩ | ⟨gc, -⟩⟩ | ⟨gc, -⟩
    · rcases all x hx' with h | h | h | h
      · have := ins y hy.1 hy.2 yl (by rw [h]; exact yk)
        rw [h] at this; linarith
      · exact xg h
      · exact yo.2.2 (h ▸ xc)
      · rcases one with ⟨-, b2, -⟩ | ⟨b1, -, -⟩
        · have h1 := (sixGoalEndsLate_cols b2 (H.strict hz.1 hz.2).1).2
          have := ins y hy.1 hy.2 yl (by rw [h]; exact yz)
          rw [h] at this; linarith
        · rw [h] at tn; exact tn (sixGoalInsideMoves_turnB b1)
    all_goals exact circ gc
  have Er := Rr.out.resolve_right early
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
    have Et := Rt.out.resolve_right fun Q => early (t2 ▸ Q.next S.W0 far C)
    exact sixGoalEndsMovingShared_last C N (Rt.thirds S Et) (fun v w hv hw vj wj vw last v0 w0 => Et.two S hl hv hw vj wj vw last v0 w0)
      (fun x hx xj last x0 mx mj => (Et.joint S Rt.ee Rt.ef (Rt.thirds S Et) C hl hz lz'.symm yz.symm (fun v hv => by have := all v hv; tauto) (firstR z hz.1 hz.2 kz.symm) jc (by rw [← lev]; exact zl) b1 b2 hx xj last x0 mx mj).elim) hk hl hy hz kl yk yl kz.symm lz'.symm yz all firstR lastR ic jc lev (by rw [← lev]; exact m3) (by rw [← lev]; exact zl) b1 b2
      (by by_contra no; push Not at no; exact t1 (funext no).symm)
  have top := sixGoalEndsShared_back Q hk fun v v1 v2 => by
    by_cases h : v = k
    · rw [h]
    · exact (firstR v v1 v2 h).le
  -- the landing is over a robot with the bound of a near one
  have t1 := S.bound R Q four r ur le_rfl k hk (top r ur le_rfl) kc
  have hx' := sixGoalInside_cols lev ho hx (by linarith)
  rw [sixGoalEndsLate_disc ho lev] at hx
  refine out ?_
  rw [sixGoalEndsLate_disc ho H.lev.symm]
  have t3 := (H.strict hk.1 hk.2).2
  have far := S.far
  rw [← Rr.ee, ← Rr.ef] at far
  have wl : 3 * (o * c r e 0 - o * c r l 0) ≤ 4 * W := by
    have w1 := (Er.wide S Rr.ee).1
    refine (Er.wide S Rr.ee).2 l hl.1 hl.2 (fun lc => ?_) lastR
    exact sixGoalEndsMovingFew_noLevel H (Rr.D k hk.1 hk.2) lc lev (lz.trans zk) (by linarith [w1 k hk.1 hk.2, w1 l hl.1 hl.2, S.W0])
  have W0 := S.W0
  have fin := sixGoalEndsLow_keepReal (D := W) (A := o * c r e 0 - o * c r k 0) (u := o * c r k 0 - o * c (r + 1) z 0) (v := o * c (r + 1) z 0 - o * c r l 0) (d := c r k 1 - c r e 1) (s := c (r + 1) z 1 - c r k 1) (X := o * c r e 0 - o * c (r + 1) z 0)
    (Y := (o * c r e 0 - o * c r f 0) - (o * c r e 0 - o * c (r + 1) z 0)) W0.le (by linarith) (by linarith [hx'.2]) (by linarith [hx'.1]) t1 (hx.trans (le_of_eq (by ring))) (by linarith) (by linarith)
  rwa [show c r k 1 - c r e 1 + (c (r + 1) z 1 - c r k 1) = c (r + 1) z 1 - c r e 1 by ring] at fin

/-- **After such a way out nobody leaves the disc any more, and the ends rest**, as long as `Goal3` does not come. -/
theorem sixGoalEndsMovingFew_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsMovingFewStart W o (c u) e f a b) (P : ∀ r, u ≤ r → Pair o (c r) e f) (never : ∀ r, u ≤ r → ¬ Goal3 n m col (c r)) :
    ∀ r, u ≤ r → (∀ t, u ≤ t → t ≤ r → SixGoalEndsMovingFewAt W o (c u) (c t) e f a b) ∧ (SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact ⟨fun t h1 h2 => by rw [le_antisymm h2 h1]; exact S.at (P u le_rfl), Or.inl fun t h1 h2 => by omega⟩
  | succ r h ih =>
    obtain ⟨R, Q⟩ := ih
    have Rr := R r h le_rfl
    obtain ⟨ee, ef⟩ := sixGoalEndsLate_endsRest hχ hr Rr.H (P (r + 1) (by omega)) Rr.D S.ai
    obtain ⟨s, hs, es⟩ := hr.step r
    have C : SixGoalInsideMovesClean χ col (σ r) s o (c r) (c (r + 1)) e f := ⟨⟨hχ, hr.inj r, hs, es, Rr.H, P (r + 1) (by omega), ee, ef⟩, hr.inj (r + 1), four, Rr.D,
      fun z z1 z2 => sixGoalEndsMovingFew_noExit hχ hr four S h R (P (r + 1) (by omega)) Q ee ⟨z1, z2⟩, sixGoalEndsLate_loose Rr.H Rr.D (never r h), fun v v1 v2 v3 v4 => absurd v4 (Rr.irr v v1 v2 v3)⟩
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


/-! ## The way out itself -/

section Out

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f i j v : Fin n} {s : ℕ}

/-- **Two robots share a column after the round: the end `f` that goes out goes out at least by the factor 5**, since it saw two robots (`sixGoalEndsBothShared_two`). -/
theorem sixGoalEndsMovingFew_five (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c s) e f) (ee : c (s + 1) e = c s e) (out : o * c (s + 1) f 0 < o * c s f 0) (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (ij : i ≠ j) (tie : c (s + 1) i 0 = c (s + 1) j 0) :
    5 * (o * c s e 0 - o * c s f 0) ≤ o * c (s + 1) e 0 - o * c (s + 1) f 0 := by
  obtain ⟨t, ht, es⟩ := hr.step s
  have H' := Pair.swap H
  obtain ⟨v, w, hv, hw, vw, sv, sw⟩ := sixGoalEndsBothShared_two hχ (hr.inj s) H' ht hi.symm hj.symm ij (by rw [es] at tie; exact tie)
  obtain ⟨δ, hδ⟩ : ∃ δ, ∀ j, c s f 1 - c s j 1 ≤ δ :=
    ⟨∑ j, |c s f 1 - c s j 1|, fun j => (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |c s f 1 - c s j 1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))⟩
  have := (sixGoalEndsMovingThree_far (A := {v, w}) (hr.inj s) H' ht (fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨hv.1, hv.2, sv⟩
    · exact ⟨hw.1, hw.2, sw⟩) hv sv hδ (by rw [← es]; linarith)).1
  rw [← es, Finset.card_pair vw] at this
  push_cast at this
  have low := H'.low v hv.1 hv.2
  rw [ee]
  linarith

/-- **From the way out to the state after it**, for the end `e` that rests, if the end `f` that moves sees at most two robots: a robot that lands blind is near for `e` with the factor 3. -/
theorem sixGoalEndsMovingFew_start (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card ≤ 4) (H : Pair o (c s) e f) (K : Pair o (c (s + 1)) e f) (F : SixGoalEndsMovingThreeFew (c s) f e) (ee : c (s + 1) e = c s e) (out : o * c (s + 1) f 0 < o * c s f 0)
    (N : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c s v))
    (land : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c (s + 1) v) ∨ (c (s + 1) v ≠ c s v ∧ ¬ SeesOpaque (c s) v e ∧ ¬ SeesOpaque (c s) v f ∧
      ∃ k l, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ o * c s v 0 < o * c s k 0 ∧ o * c s l 0 < o * c s v 0 ∧ c s k 1 = c s l 1 ∧ c s v 1 < c s k 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v)))
    (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (ij : i ≠ j) (tie : c (s + 1) i 0 = c (s + 1) j 0) (rest : ∀ v, v ≠ e → v ≠ f → v ≠ i → v ≠ j → o * c (s + 1) i 0 < o * c (s + 1) v 0) :
    SixGoalEndsMovingFewStart (o * c s e 0 - o * c s f 0) o (c (s + 1)) e f i j := by
  have W0 : 0 < o * c s e 0 - o * c s f 0 := by linarith [H.lt]
  have G : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 4 o (c s e) (c s f) (c (s + 1) v) ∧ (c (s + 1) v 1 - c s e 1) ^ 2 ≤ 3 * (o * c s e 0 - o * c s f 0) * (o * c s e 0 - o * c (s + 1) v 0) := fun v v1 v2 => by
    rcases land v v1 v2 with ⟨g1, g2, g3, g4⟩ | ⟨hm, na, nb, k, l, hk, hl, vk, lv, lev, up, D⟩
    · exact ⟨⟨g1.trans (by nlinarith [mul_nonneg W0.le g3]), g2.trans (by nlinarith [mul_nonneg W0.le (sub_nonneg.2 g4)]), g3, g4⟩, g1⟩
    · refine ⟨sixGoalEndsLate_overNear H.ho (N k hk.1 hk.2) (N l hl.1 hl.2) lev (lv.trans vk) D, ?_⟩
      obtain ⟨t, ht, es⟩ := hr.step s
      exact sixGoalEndsMovingFew_blind (m := m) (col := col) (τ := σ s) hχ (hr.inj s) ht H four F ⟨v1, v2⟩ na nb (by rw [← es]; exact hm) hk hl vk lv lev up (N v v1 v2).1 D
  refine ⟨W0, sixGoalEndsMovingFew_five hχ hr H ee out hi hj ij tie, fun v v1 v2 => ⟨by linarith [(K.strict v1 v2).2], ?_⟩, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).2, fun v v1 v2 => ?_, hi, hj, ij, tie, rest⟩
  swap
  · obtain ⟨⟨-, g2, -, -⟩, g1⟩ := G v v1 v2
    rw [ee]; nlinarith
  obtain ⟨⟨-, g2, -, g4⟩, -⟩ := G v v1 v2
  have low := K.low v v1 v2
  rw [ee] at low ⊢
  refine lt_of_le_of_ne g4 fun h => ?_
  rw [h, sub_self, mul_zero] at g2
  nlinarith [sq_nonneg (c (s + 1) v 1 - c s e 1)]

/-- **The state after a late way out of one end that saw at most two robots**, for both ends. -/
theorem sixGoalEndsMovingFew_begin (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b) (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsMovingThreeTwo (c s) (c (s + 1)) a b)
    (F : (c (s + 1) b ≠ c s b → SixGoalEndsMovingThreeFew (c s) b a) ∧ (c (s + 1) a ≠ c s a → SixGoalEndsMovingThreeFew (c s) a b)) :
    ∃ W i j, SixGoalEndsMovingFewStart W (-1) (c (s + 1)) a b i j ∨ SixGoalEndsMovingFewStart W 1 (c (s + 1)) b a i j := by
  have land : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c (s + 1) v) ∨ (c (s + 1) v ≠ c s v ∧ ¬ SeesOpaque (c s) v a ∧ ¬ SeesOpaque (c s) v b ∧
      ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, c s k 0 < c s v 0 ∧ c s v 0 < c s l 0 ∧ c s k 1 = c s l 1 ∧ c s v 1 < c s k 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v)) := fun v hv => by
    by_cases hm : c (s + 1) v = c s v
    · rw [hm]; exact Or.inl (N v hv)
    rcases sixGoalEndsReturn_land hχ hr four.le H hv hm with h | ⟨na, nb, k, hk, l, hl, h1, h2, h3, h4, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hm, na, nb, k, hk, l, hl, h1, h2, h3, h4, h⟩
    · exact absurd ⟨v, hv, hm, Or.inl h⟩ L
  obtain ⟨I1, I2⟩ := I
  obtain ⟨y, hy⟩ : (fiveQuietInner a b).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨-, a0, b0, a1, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hy)
  have b1 : c (s + 1) b 1 = c s b 1 := by rw [K.lev, a1, H.lev]
  rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · obtain ⟨i, hi, j, hj, ij, t, l⟩ := I1 eb
    exact ⟨_, i, j, Or.inl (sixGoalEndsMovingFew_start hχ hr four.le H K (F.1 eb) ea (by linarith [lt_of_le_of_ne b0 fun g => eb (P_ext g.symm b1)]) (fun v v1 v2 => sixGoalEndsLate_nearL (N v (fiveQuiet_inner.2 ⟨v1, v2⟩)))
      (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v1, v2⟩)).imp sixGoalEndsLate_nearL
        fun ⟨hm, na, nb, k, hk, l, hl, h1, h2, h3, h4, h5⟩ => ⟨hm, na, nb, k, l, fiveQuiet_inner.1 hk, fiveQuiet_inner.1 hl, by linarith, by linarith, h3, h4, h5⟩)
      (fiveQuiet_inner.1 hi) (fiveQuiet_inner.1 hj) ij t fun v v1 v2 v3 v4 => by linarith [l v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3 v4])⟩
  · obtain ⟨i, hi, j, hj, ij, t, l⟩ := I2 ea
    have H' : Pair 1 (c s) b a := by have := Pair.swap H; rwa [neg_neg] at this
    have K' : Pair 1 (c (s + 1)) b a := by have := Pair.swap K; rwa [neg_neg] at this
    exact ⟨_, i, j, Or.inr (sixGoalEndsMovingFew_start hχ hr (by rw [sixGoalInsideMoves_innerSwap]; exact four.le) H' K' (F.2 ea) eb (by linarith [lt_of_le_of_ne a0 fun g => ea (P_ext g a1)]) (fun v v1 v2 => sixGoalEndsLate_nearR H.lev.symm (N v (fiveQuiet_inner.2 ⟨v2, v1⟩)))
      (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v2, v1⟩)).imp (sixGoalEndsLate_nearR H.lev.symm)
        fun ⟨hm, na, nb, k, hk, l, hl, h1, h2, h3, h4, h5⟩ => ⟨hm, nb, na, l, k, (fiveQuiet_inner.1 hl).symm, (fiveQuiet_inner.1 hk).symm, by linarith, by linarith, h3.symm, by rw [← h3]; exact h4, (fiveQuiet_disc_swap h3).1 h5⟩)
      (fiveQuiet_inner.1 hi).symm (fiveQuiet_inner.1 hj).symm ij t fun v v1 v2 v3 v4 => by linarith [l v (fiveQuiet_inner.2 ⟨v2, v1⟩) v3 v4])⟩

/-- **What is left of a late way out of one end**, a condition on the round from `p` to `q`: exactly one end moves, and next to it three or four robots share the outermost column (`sixGoalEndsMovingFew_many`). -/
def SixGoalEndsMovingFewLeft (p q : Config n) (a b : Fin n) : Prop := SixGoalEndsMovingThreeLeft p q a b ∧ ¬ SixGoalEndsMovingThreeTwo p q a b

/-- The new residual is contained in the old one, for the same round. -/
theorem sixGoalEndsMovingFew_smaller (h : SixGoalEndsMovingFewLeft p q a b) : SixGoalEndsMovingThreeLeft p q a b := h.1

/-- Neither one robot alone nor exactly two in the first column: three different ones share it. -/
theorem sixGoalEndsMovingFew_three {S : Finset (Fin n)} {g : Fin n → ℝ} (ne : S.Nonempty) (one : ¬ ∃ j ∈ S, ∀ v ∈ S, v ≠ j → g v < g j) (two : ¬ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ g i = g j ∧ ∀ v ∈ S, v ≠ i → v ≠ j → g v < g i) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ g i = g j ∧ g j = g k ∧ ∀ v ∈ S, g v ≤ g i := by
  obtain ⟨i, hi, top⟩ := S.exists_max_image g ne
  push Not at one two
  obtain ⟨j, hj, ji, h⟩ := one i hi
  have ij := le_antisymm h (top j hj)
  obtain ⟨k, hk, ki, kj, h'⟩ := two i hi j hj ji.symm ij
  have ik := le_antisymm h' (top k hk)
  exact ⟨i, hi, j, hj, k, hk, ji.symm, ki.symm, kj.symm, ij, ij.symm.trans ik, top⟩

/-- **In the new residual three different robots share the outermost column next to the only end that moved.** -/
theorem sixGoalEndsMovingFew_many (ne : (fiveQuietInner a b).Nonempty) (h : SixGoalEndsMovingFewLeft p q a b) :
    (q a = p a ∧ q b ≠ p b ∧ ∃ i ∈ fiveQuietInner a b, ∃ j ∈ fiveQuietInner a b, ∃ k ∈ fiveQuietInner a b, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ q i 0 = q j 0 ∧ q j 0 = q k 0 ∧ ∀ v ∈ fiveQuietInner a b, q v 0 ≤ q i 0) ∨
      (q b = p b ∧ q a ≠ p a ∧ ∃ i ∈ fiveQuietInner a b, ∃ j ∈ fiveQuietInner a b, ∃ k ∈ fiveQuietInner a b, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ q i 0 = q j 0 ∧ q j 0 = q k 0 ∧ ∀ v ∈ fiveQuietInner a b, q i 0 ≤ q v 0) := by
  obtain ⟨⟨⟨⟨M, I⟩, -⟩, -⟩, T⟩ := h
  rcases M with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · exact Or.inl ⟨ea, eb, sixGoalEndsMovingFew_three (g := fun v => q v 0) ne (fun h => I ⟨fun _ => h, fun h => absurd ea h⟩) fun h => T ⟨fun _ => h, fun h => absurd ea h⟩⟩
  · refine Or.inr ⟨eb, ea, ?_⟩
    obtain ⟨i, hi, j, hj, k, hk, ij, ik, jk, h1, h2, h3⟩ := sixGoalEndsMovingFew_three (g := fun v => -q v 0) ne (fun ⟨j, hj, h⟩ => I ⟨fun h => absurd eb h, fun _ => ⟨j, hj, fun v hv vj => by linarith [h v hv vj]⟩⟩)
      fun ⟨i, hi, j, hj, ij, h0, h⟩ => T ⟨fun h => absurd eb h, fun _ => ⟨i, hi, j, hj, ij, by linarith, fun v hv v1 v2 => by linarith [h v hv v1 v2]⟩⟩
    exact ⟨i, hi, j, hj, k, hk, ij, ik, jk, by linarith, by linarith, fun v hv => by linarith [h3 v hv]⟩

end Out

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **`Goal3` after ONE late way out of one end, if exactly two robots share the outermost column next to the end that moved**: all four were near before it, no landing of this round is low, exactly one end moves, and the two ends stay a `Pair`.  There is no condition on the distance of the ends or on what the end sees. -/
theorem sixGoalEndsMovingFew_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsMovingThreeTwo (c s) (c (s + 1)) a b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  rcases sixGoalEndsMovingThree_reduce hχ hr P N L M with h | h
  · exact h
  have F := sixGoalEndsMovingThree_few hχ hr (P s le_rfl) (P (s + 1) (by omega)) h I
  by_contra never
  push Not at never
  have four := sixGoalEndsNever_card (P s le_rfl).ne.symm
  obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never (s + 1) le_rfl
  rw [sixGoalEndsMove_who (P r (by omega))] at Mr
  obtain ⟨W, i, j, S | S⟩ := sixGoalEndsMovingFew_begin hχ hr four (P s le_rfl) (P (s + 1) (by omega)) N L M I F
  · have R := (sixGoalEndsMovingFew_stay hχ hr four S (fun r h => P r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P (r + 1) (by omega)) R.D S.ai
    exact Mr.elim (fun h => h h1) fun h => h h2
  · have P' : ∀ r, s ≤ r → Pair 1 (c r) b a := fun r h => by have := Pair.swap (P r h); rwa [neg_neg] at this
    have R := (sixGoalEndsMovingFew_stay hχ hr (by rw [sixGoalInsideMoves_innerSwap]; exact four) S (fun r h => P' r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P' (r + 1) (by omega)) R.D S.ai
    exact Mr.elim (fun h => h h2) fun h => h h1

/-- **`Goal3` after one late way out of one end, unless three or four robots share the column next to it.** -/
theorem sixGoalEndsMovingFew_reduce (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) : (∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r)) ∨ SixGoalEndsMovingFewLeft (c s) (c (s + 1)) a b := by
  by_cases I : SixGoalEndsMovingThreeTwo (c s) (c (s + 1)) a b
  · exact Or.inl (sixGoalEndsMovingFew_goal hχ hr P N L M I)
  · exact (sixGoalEndsMovingThree_reduce hχ hr P N L M).imp id fun h => ⟨h, I⟩

/-- **What every late way out looks like in a run without `Goal3`** with the same ends and always at least three of the four in the disc: BOTH ends move, or the round is in the new residual. -/
theorem sixGoalEndsMovingFew_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ s, S ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → (c (s + 1) a ≠ c s a ∧ c (s + 1) b ≠ c s b) ∨ SixGoalEndsMovingFewLeft (c s) (c (s + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have low : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) low
  obtain ⟨S', TS', G'⟩ := sixGoalEndsMovingThree_both hχ hr P three never
  refine ⟨max S S', by omega, fun s hs M => (G' s (by omega) M).imp id fun h => ?_⟩
  refine (sixGoalEndsMovingFew_reduce hχ hr (fun r h => P r (by omega)) (G s (by omega)).1 (low s (by omega)) h.1.1.1).resolve_left ?_
  rintro ⟨r, r1, r2⟩
  exact never r (by omega) r2

/-- **`Goal3` from round `T` on**, if no way out moves both ends and none is in the new residual. -/
theorem sixGoalEndsMovingFew_all (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card)
    (one : ∀ r, T ≤ r → ¬ (c (r + 1) a ≠ c r a ∧ c (r + 1) b ≠ c r b)) (left : ∀ r, T ≤ r → ¬ SixGoalEndsMovingFewLeft (c r) (c (r + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨S, TS, G⟩ := sixGoalEndsMovingFew_both hχ hr P three never
  obtain ⟨r, r1, M⟩ := sixGoalEndsReturn_busy hχ hr never S TS
  exact (G r r1 M).elim (one r (by omega)) (left r (by omega))

end Six

/-! ## An example -/

section Far

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {o δ : ℝ} {e f : Fin n}

/-- **How far an end goes out at most if it sees at most three places**: `W` is the distance of the ends, no robot is deeper than `δ`; the new distance is at most `W + 4 (W + δ)`.  In the frame of the end; the proof is that of the upper bound of `sixGoalEndsMovingThree_rule`. -/
theorem sixGoalEndsMovingFew_rule (hm : 0 < m) (H : Pair o q e f)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨ (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (few : ((globalView col q e).image Prod.fst).card ≤ 3) (hδ : ∀ j, q e 1 - q j 1 ≤ δ) (out : o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) :
    o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 - o * q f 0 ≤ (o * q e 0 - o * q f 0) + 4 * ((o * q e 0 - o * q f 0) + δ) := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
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
  have c2 : (T.card : ℝ) ≤ 4 := by
    have := Finset.card_insert_le (q e) ((globalView col q e).image Prod.fst)
    rw [← hTd] at this
    exact_mod_cast this.trans (by omega)
  obtain ⟨y1, m1, k1⟩ := highOf_mem neT fun y : P => y 0
  obtain ⟨y2, m2, k2⟩ := lowOf_mem neT fun y : P => y 0
  obtain ⟨y3, m3, k3⟩ := highOf_mem neT fun y : P => y 1
  obtain ⟨y4, m4, k4⟩ := lowOf_mem neT fun y : P => y 1
  have l1 := Distinct.lowOf_le eT fun y : P => y 0
  have l2 := Distinct.le_highOf eT fun y : P => y 0
  have l3 := Distinct.lowOf_le fT fun y : P => y 0
  have l4 := Distinct.le_highOf fT fun y : P => y 0
  have l6 := Distinct.le_highOf eT fun y : P => y 1
  simp only at k1 k2 k3 k4 l1 l2 l3 l4 l6
  have i1 := inn y1 m1
  have i2 := inn y2 m2
  have i3 := inn y3 m3
  have i4 := inn y4 m4
  have hlt := H.lt
  have s1 : 0 ≤ span T ∧ span T ≤ (o * q e 0 - o * q f 0) + δ := by
    unfold span
    rcases H.ho with ho | ho <;> rw [ho] at i1 i2 hlt ⊢ <;> constructor <;> linarith
  have b2 : (T.card : ℝ) * span T ≤ 4 * ((o * q e 0 - o * q f 0) + δ) := mul_le_mul c2 s1.2 s1.1 (by norm_num)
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
      exact fun _ => by linarith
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
      exact fun _ => by linarith
    · rw [ite_eq_right hW]
      intro h'
      unfold endDest3 at h'
      split_ifs at h' with hL
      · exact absurd h' (not_lt.2 (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd h' (lt_irrefl _)

/-- The same for a round, for an end that sees at most two robots between the ends. -/
theorem sixGoalEndsMovingFew_far {τ : Set (Fin n)} {s : Fin n → ℝ} (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (F : SixGoalEndsMovingThreeFew p e f)
    (hδ : ∀ j, p e 1 - p j 1 ≤ δ) (out : o * p e 0 < o * step5 χ n m col τ s p e 0) :
    o * step5 χ n m col τ s p e 0 - o * p f 0 ≤ (o * p e 0 - o * p f 0) + 4 * ((o * p e 0 - o * p f 0) + δ) := by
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
  have few : ((globalView col (fl (s e) p) e).image Prod.fst).card ≤ 3 := by
    have h2 := (F (Finset.univ.filter fun w => w ≠ e ∧ w ≠ f ∧ SeesOpaque p e w) fun w hw => (Finset.mem_filter.1 hw).2).1
    have sub : (globalView col (fl (s e) p) e).image Prod.fst ⊆ (insert f (Finset.univ.filter fun w => w ≠ e ∧ w ≠ f ∧ SeesOpaque p e w)).image (fl (s e) p) := fun y hy => by
      obtain ⟨j, hj, sj, rfl⟩ := mem_vis.1 hy
      refine Finset.mem_image_of_mem _ ?_
      by_cases h : j = f
      · rw [h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, h, (sees_flip (hs e) p e j).1 sj⟩)
    have := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_insert_le _ _))
    omega
  have e1 : step5 χ n m col τ s p e = Program.flip (s e) (endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e) ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have : step5 χ n m col τ s p e = Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
      rw [← dest5 (hs e)]; exact ite_eq_left hσ
    rw [this]; unfold rule5By
    rw [ite_eq_left (hT.imp (fun h => h.2) fun h => h.2.1)]
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  have h2 := sixGoalEndsMovingFew_rule (col := col) (δ := δ) (col e).pos G hT few (fun j => by simp only [flip_one']; exact hδ j)
  rw [e1, e3] at out ⊢
  simp only [flip_zero', e2] at h2
  exact h2 out

end Far

section Occurs

/-- Six places: the ends `0`, `1` at the distance 100; `3` and `5` share the outermost column next to `1`, `3` hides `4` and `5` hides `2` from `1`; `3` is outside the disc over the ends. -/
def sixGoalEndsMovingFewCfg : Config 6 := fun i => ![!₂[0, 0], !₂[100, 0], !₂[2499/25, -2], !₂[4999/50, -3/2], !₂[2499/25, -3], !₂[4999/50, -1]] i

theorem sixGoalEndsMovingFew_cfg :
    (sixGoalEndsMovingFewCfg 0 0 = 0 ∧ sixGoalEndsMovingFewCfg 0 1 = 0) ∧ (sixGoalEndsMovingFewCfg 1 0 = 100 ∧ sixGoalEndsMovingFewCfg 1 1 = 0) ∧ (sixGoalEndsMovingFewCfg 2 0 = 2499/25 ∧ sixGoalEndsMovingFewCfg 2 1 = -2) ∧
    (sixGoalEndsMovingFewCfg 3 0 = 4999/50 ∧ sixGoalEndsMovingFewCfg 3 1 = -3/2) ∧ (sixGoalEndsMovingFewCfg 4 0 = 2499/25 ∧ sixGoalEndsMovingFewCfg 4 1 = -3) ∧ (sixGoalEndsMovingFewCfg 5 0 = 4999/50 ∧ sixGoalEndsMovingFewCfg 5 1 = -1) := by
  simp [sixGoalEndsMovingFewCfg]

/-- **The new residual is strictly smaller**, for every choice: there is a fair run of six robots of one colour whose first round is a way out of one end, all four robots between the ends are near before it, no landing is low, exactly two robots share the column next to the end that moved,
the round IS in the old residual `SixGoalEndsMovingThreeLeft` and NOT in the new one, and `Goal3` holds neither before nor after the round. -/
theorem sixGoalEndsMovingFew_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ Pair (-1) (c 0) 0 1 ∧ Pair (-1) (c 1) 0 1 ∧
    (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 ∧ SixGoalEndsMovingThreeTwo (c 0) (c 1) 0 1 ∧ SixGoalEndsMovingThreeLeft (c 0) (c 1) 0 1 ∧
    ¬ SixGoalEndsMovingFewLeft (c 0) (c 1) 0 1 ∧ ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0', y1⟩⟩ := sixGoalEndsMovingFew_cfg
  have inj : Function.Injective sixGoalEndsMovingFewCfg := by
    intro i j hij
    have e0 := congrArg (fun y : P => y 0) hij
    have e1 := congrArg (fun y : P => y 1) hij
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [a0, b0, q0, l0, k0, y0'] at e0; norm_num at e0; done)
      | (exfalso; simp only [y1, l1, q1, k1] at e1; norm_num at e1)
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ SixGoalEndsThree.sixGoalEndsThree_twice sixGoalEndsShared_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) inj
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsSharedSched (fun _ _ => 1) sixGoalEndsMovingFewCfg := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsMovingFewCfg := by rw [hc]; rfl
  rw [← hc] at hr
  have rest : ∀ i, i ≠ 1 → c 1 i = c 0 i := fun i h => run_rounds_idle hr 0 i fun h' => h h'
  rw [← c0] at a0 a1 b0 b1 q0 q1 l0 l1 k0 k1 y0' y1
  have P0 : Pair (-1) (c 0) 0 1 := fiveSettledRun_pair (by rw [a0, b0]; norm_num) (by rw [a1, b1]) fun j hj => by
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
    rw [a0, a1, b0]
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0, q1]; norm_num
    · rw [l0, l1]; norm_num
    · rw [k0, k1]; norm_num
    · rw [y0', y1]; norm_num
  have P0' : Pair 1 (c 0) 1 0 := by have := Pair.swap P0; rwa [neg_neg] at this
  have s3 : SeesOpaque (c 0) 1 3 := fun l h1 h2 ⟨x, y, x0, y0, xy, h⟩ => by
    have h := congrArg (fun z : P => z 0) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, l0] at h
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0] at h; linarith
    · exact h1 rfl
    · rw [q0] at h; linarith
    · exact h2 rfl
    · rw [k0] at h; linarith
    · rw [y0'] at h; linarith
  have h2 : ¬ SeesOpaque (c 0) 1 2 := sixGoalInsideMoves_hides (y := 5) ⟨1 / 2, by norm_num, by norm_num, by rw [b0, q0, y0']; norm_num, by rw [b1, q1, y1]; norm_num⟩ (by decide) (by decide)
  have h4 : ¬ SeesOpaque (c 0) 1 4 := sixGoalInsideMoves_hides (y := 3) ⟨1 / 2, by norm_num, by norm_num, by rw [b0, k0, l0]; norm_num, by rw [b1, k1, l1]; norm_num⟩ (by decide) (by decide)
  have F1 : SixGoalEndsMovingThreeFew (c 0) 1 0 := fun A hA => by
    have sub : A ⊆ {3, 5} := fun w hw => by
      obtain ⟨w1, w0, sw⟩ := hA w hw
      rcases sixGoalEndsMove_six w with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl w0
      · exact absurd rfl w1
      · exact absurd sw h2
      · simp
      · exact absurd sw h4
      · simp
    refine ⟨(Finset.card_le_card sub).trans (by decide), fun _ v hv => ?_⟩
    have := sub hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rw [b1, l1, b0, a0]; norm_num
    · rw [b1, y1, b0, a0]; norm_num
  have lt : (1 : ℝ) * c 0 1 0 < 1 * c 1 1 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0').2 ⟨rfl, 3, by decide, by decide, s3, ?_⟩
    unfold Cap; rw [a0, b0, b1, l0, l1]; norm_num
  obtain ⟨P1', b1', -⟩ := sixGoalEndsMove_outTo hχ hr P0' lt (by rw [rest 0 (by decide)])
  have P1 : Pair (-1) (c 1) 0 1 := Pair.swap P1'
  have far : 400 ≤ c 1 1 0 ∧ c 1 1 0 ≤ 512 := by
    constructor
    · have := (sixGoalEndsMove_outTo hχ hr P0' lt (by rw [rest 0 (by decide)])).2.2
      unfold FiveFar.fiveFarWidth at this
      rw [zero_add, rest 0 (by decide), a0, b0] at this
      linarith
    obtain ⟨s, hs, es⟩ := hr.step 0
    rw [zero_add] at es
    rw [es] at lt ⊢
    have := sixGoalEndsMovingFew_far (δ := 3) (hr.inj 0) P0' hs F1 (fun j => by
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [b1, a1]; norm_num
      · rw [b1]; norm_num
      · rw [b1, q1]; norm_num
      · rw [b1, l1]; norm_num
      · rw [b1, k1]; norm_num
      · rw [b1, y1]; norm_num) lt
    rw [a0, b0] at this
    linarith
  have ne : c 1 1 ≠ c 0 1 := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  have out : ¬ InDisc (c 0 0) (c 0 1) (c 0 3) := by rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, l0, l1]; norm_num
  have i3 : (3 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i5 : (5 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have one : SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 := Or.inl ⟨rest 0 (by decide), ne⟩
  have F : SixGoalEndsMovingThreeTwo (c 0) (c 1) 0 1 := by
    refine ⟨fun _ => ⟨3, i3, 5, i5, by decide, by rw [rest 3 (by decide), rest 5 (by decide), l0, y0'], fun v hv h3 h5 => ?_⟩, fun h => absurd (rest 0 (by decide)) h⟩
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rw [rest v j1, rest 3 (by decide), l0]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0]; norm_num
    · exact absurd rfl h3
    · rw [k0]; norm_num
    · exact absurd rfl h5
  have L : SixGoalEndsMovingThreeLeft (c 0) (c 1) 0 1 := by
    refine ⟨⟨⟨one, fun h => ?_⟩, fun h => by have := h.1; rw [rest 0 (by decide), a0, b0] at this; linarith [far.2]⟩, fun h => by have := h.1; rw [rest 0 (by decide), a0, b0] at this; linarith [far.2]⟩
    obtain ⟨j, hj, h⟩ := h.1 ne
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
    have h3 := h 3 i3
    have h5 := h 5 i5
    rw [rest j j1, rest 3 (by decide), l0] at h3
    rw [rest j j1, rest 5 (by decide), y0'] at h5
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact j0 rfl
    · exact j1 rfl
    · have := h3 (by decide); rw [q0] at this; norm_num at this
    · have := h5 (by decide); rw [l0] at this; exact lt_irrefl _ this
    · have := h3 (by decide); rw [k0] at this; norm_num at this
    · have := h3 (by decide); rw [y0'] at this; exact lt_irrefl _ this
  refine ⟨_, c, hr, P0, P1, fun v hv => ?_, ?_, one, F, L, fun h => h.2 F, FiveOutside.fiveOutside_goal P0 i3 out, ?_⟩
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    constructor <;> rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl j0
      | exact absurd rfl j1
      | (simp only [a0, a1, b0, q0, q1, l0, l1, k0, k1, y0', y1]; norm_num)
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

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingFew
