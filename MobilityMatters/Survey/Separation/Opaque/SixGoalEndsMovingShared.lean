module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsShared

/-!
# Six robots with the same two ends: a late way out of one end when two robots share the column next to the end that moved

Hub task #7960 (continues #7938, `Opaque/SixGoalEndsShared.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).
No survey row is booked.

**PARTIAL: a strict reduction.**  The file before leaves `SixGoalEndsSharedLeft` open: in a late way out exactly ONE end moves, and after it the outermost column next to that end has two robots or more.
* **Exactly two robots there, and the distance of the ends grows at least by the factor 64/9: SOLVED, for every choice.**  Nobody leaves the disc any more and `Goal3` comes (`_goal`).  ONE such way out is enough.
* **OPEN: the new residual `SixGoalEndsMovingSharedLeft`.**  It is `SixGoalEndsSharedLeft` with THREE or FOUR robots in that column, or with a growth factor below 64/9.  It lies in the old residual (`_smaller`), and strictly: an admitted run has a round in the old one and not in the new one, with `Goal3` neither before nor after it (`_occurs`).

**A round, not a state.**  `SixGoalEndsMovingSharedFar p q a b` and both residuals are conditions on TWO successive configurations `p`, `q`: which end moved, and the distance of the ends before and after.  Only the part on the shared column speaks of `q` alone; the configuration after the round does not decide the condition.

**What the factor means.**  It is always at least 5 when the end that moves sees two robots between the ends; with the depth `d` of one of them the new distance is at least `5 W + 4 d` (`_deep`; `W` is the old distance).  So `d ≥ 19 W / 36` is enough for 64/9.  That the factor is always reached is NOT proved.

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  "Near": the square of the depth is at most three times the distance of the ends times the distance to the column of
each end (`SixGoalEndsEpochsNear`).  "Low landing": `SixGoalEndsReturnLow`.  "Loose": strictly inside the disc.  "Blind": sees neither end.  "Weakly outermost next to `f`": no robot between the ends has a column nearer to `f`; others may share its column.
Below `e` is the end that rests, `f` the one that moved, `o` the side of `e`; so each statement holds for both ends.  A "clean round" is `SixGoalInsideMovesClean`; "short rounds" are `SixGoalEndsLateHist`.  "The start" is `SixGoalEndsMovingSharedStart` in round `u`, "the state" is `SixGoalEndsMovingSharedAt`.

## Status

Every theorem about a run has the hypotheses `Chooser χ` and `Run (step5 χ) col σ c`; those about one clean round get the first from it.  They are not repeated.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after ONE late way out of one end, two robots sharing the column next to the end that moved** | `sixGoalEndsMovingShared_goal` | PROVED for six robots.  Hypotheses: `Pair (-1)` with the same `a`, `b` in every round from `s` on; all four near before round `s`; no low landing in round `s`; exactly one end moves in it (`SixGoalEndsLateOneEnd`); `SixGoalEndsMovingSharedFar` for this round |
| the same, or the round is in the new residual | `sixGoalEndsMovingShared_reduce` | PROVED for six robots.  The hypotheses of `_goal` without the last one |
| what every late way out looks like without `Goal3`: BOTH ends move, or `SixGoalEndsMovingSharedLeft` | `sixGoalEndsMovingShared_both` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; never `Goal3` from `T` on |
| `Goal3` from round `T` on | `sixGoalEndsMovingShared_three` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; from `T` on no round moves both ends and none is in `SixGoalEndsMovingSharedLeft` |
| the new residual lies in the old one | `sixGoalEndsMovingShared_smaller` | PROVED.  Hypothesis: `SixGoalEndsMovingSharedLeft` |
| it is strictly smaller | `sixGoalEndsMovingShared_occurs` (with `_cfg`) | PROVED for every choice, an example: one colour, a fair run, the first round.  All hypotheses of `_goal` on this round hold in it.  That the `Pair` stays for ever is NOT claimed |
| an end that goes out goes further, the deeper a robot in its sight is | `sixGoalEndsMovingShared_rule`, `_deep` | PROVED.  Distinct robots, `Pair o` before the round; the end sees two robots between the ends and goes out |
| the start, from the way out | `sixGoalEndsMovingShared_start`, `_begin` | PROVED.  `_start`: `Pair o` before and after round `s`; `e` rests; the factor 64/9; all near before; each robot is near after it or in the disc over two level robots; exactly `i`, `j` share the outermost column next to `f` after it.  `_begin`: four robots between the ends; `Pair (-1)` before and after; all near before; no low landing; exactly one end moves; `SixGoalEndsMovingSharedFar` |
| at the start all are strictly inside, and the state holds | `SixGoalEndsMovingSharedStart.off`, `.at` | PROVED.  The start, `Pair o` |
| all columns stay within 64/27 of the old distance from `e`, so in the third next to `e` | `SixGoalEndsMovingSharedStart.wide`, `.third` | PROVED.  The start, the state |
| at most two robots share the outermost column next to `f`; two of them move in one round only if near | `SixGoalEndsMovingSharedAt.two`, `.pair` | PROVED.  The start, the state; `.pair` also a clean round |
| the state goes on for a round | `SixGoalEndsMovingSharedAt.next` | PROVED.  The start, the state, a clean round |
| the bound next to the end that rests stays | `SixGoalEndsMovingSharedStart.bound` | PROVED.  The start in round `u`; the state and short rounds from `u` to `r`; the robot is weakly outermost next to `e` and not on the circle |
| a step of a robot weakly outermost next to `f` | `sixGoalEndsMovingShared_step` | PROVED.  A clean round; the robot is in the third next to `e` and moves |
| the last round with a move does not end with `i` on the circle, level with a loose `j` | `sixGoalEndsMovingShared_last` | PROVED.  A clean round with short steps; all in the third next to `e`; `i`, `j`, `y`, `z` are the robots between the ends, different; after the round `i` is alone outermost next to `e` and `j` next to `f`, `i` is on the circle, `j` is not, they are level, `y`, `z` lower, `j` between `z` and `f`, `y` between `z` and `e`; before it at most two robots share the outermost column next to `f`, and they are near if both move; somebody moves.  Conclusion: `False` |
| nobody leaves the disc in one round | `sixGoalEndsMovingShared_noExit` | PROVED.  Four robots between the ends; the start in round `u`; the state from `u` to `r`; `Pair o` after round `r`; short rounds up to `r` or `SixGoalInsideMovesDead`; the end `e` rests in round `r` |
| nobody leaves the disc, round after round, and the state of the rounds | `sixGoalEndsMovingShared_stay` | PROVED.  Four robots between the ends; the start in round `u`; `Pair o` and not `Goal3` in all rounds from `u` on |
| the inequality for three robots that move at once | `sixGoalEndsMovingShared_lineReal` | PROVED.  The inequalities of the statement |

## The proof

The frame is that of `SixGoalEndsShared.lean`: only a blind robot could leave the disc, and only over two level robots `k`, `l`, where `k` is outermost next to `e` and `l` next to `f`.  There `l` was alone in its column from the start.  Now `l` can sink over its mate.
* **The column next to `f`.**  A robot of it moves away from `e` by less than a third of its distance, and it lands on the circle or higher than a mate; on the circle it rests.  Two robots share it, so there are at most three steps outwards: within `4 W / 3`, `16 W / 9`, `64 W / 27`.  The last number is a third of `64 W / 9`: this is where the factor comes from.
* **`k` loose.**  It has `depth² ≤ 4 W K`, `K` its distance to the column of `e`; this and `64 W / 27 ≤ W' - 4 W` keep the landing over `k`, `l` in the disc.
* **`k` on the circle.**  Then look at the LAST round in which any of the four moved (`_last`).  If `l` moved in it, its mate is the robot `z` with `l` on its line to `f`.  If `k` rested, `y` hid it from `l`, was higher and had no reason to sink.  If `z` rested, `l` saw it and does not land on that line.  If `k`, `l`, `z` all moved, `z` went to the circle, and `_lineReal` excludes it.
  If `l` rested, the argument of `sixGoalEndsShared_turns` goes through; its text is followed, and so is that of `sixGoalEndsLate_rule`, `_five` in `_rule`, `_deep`.

## What is not covered

* **The rest of the shared case**: `SixGoalEndsMovingSharedLeft`, three or four robots in the outermost column next to the end that moved, or a growth factor below 64/9.  Neither excluded nor shown to happen.
* **Late ways out in which BOTH ends move.**  Nothing about them is proved here.
* That the late ways out of a run satisfy `SixGoalEndsMovingSharedFar`.  It is a hypothesis.
* Rounds with a low landing: `_goal` asks that the round of the way out has none.
* Runs in which less than three of the four are in the disc again and again (for `_both` and `_three`).
* A bound on the number of epochs until `Goal3`.
* Ways in, changing ends, and starts without a `Pair`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Other numbers of robots: `_goal`, `_reduce`, `_both`, `_three` are for six.
* The algorithm as printed.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingShared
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

noncomputable section

open Classical

/-! ## Real numbers -/

/-- `Z` is on the circle over `0` and `W'`, and a place at the distance `L` is on its line to the end `W'`, less than `2 √(W C)` below the ends: this is impossible if `L ≤ 4 C / 3`, `C ≤ W`, `C ≤ Z` and `W'` is at least `64 W / 9`. -/
theorem sixGoalEndsMovingShared_lineReal {W W' C Z L D h t : ℝ} (W0 : 0 < W) (far : 64 * W ≤ 9 * W') (C0 : 0 < C) (CW : C ≤ W) (CZ : C ≤ Z) (hL : 3 * L ≤ 4 * C) (e0 : W' - L = (1 - t) * (W' - Z)) (e1 : D = (1 - t) * h)
    (hc : h ^ 2 = Z * (W' - Z)) (hD : D ^ 2 ≤ 4 * W * C) (ZW : Z < W') : False := by
  have k : D ^ 2 * (W' - Z) = Z * (W' - L) ^ 2 := by rw [e1, e0]; linear_combination (1 - t) ^ 2 * (W' - Z) * hc
  have a1 : C * (W' - L) ^ 2 ≤ C * (4 * W * W') := by
    have b1 : C * (W' - L) ^ 2 ≤ Z * (W' - L) ^ 2 := mul_le_mul_of_nonneg_right CZ (sq_nonneg _)
    have b2 : D ^ 2 * (W' - Z) ≤ 4 * W * C * (W' - Z) := mul_le_mul_of_nonneg_right hD (by linarith)
    have b3 : 0 ≤ 4 * W * C * Z := mul_nonneg (by positivity) (by linarith)
    linarith [show 4 * W * C * (W' - Z) = C * (4 * W * W') - 4 * W * C * Z by ring]
  have a2 := le_of_mul_le_mul_left a1 C0
  have a3 : (W' - 4 * W / 3) ^ 2 ≤ (W' - L) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have W1 : 0 < W' := by linarith
  nlinarith [mul_nonneg W1.le (sub_nonneg.2 far), mul_pos W0 W1, mul_pos W0 W0]

/-! ## The robots next to the end that moved -/

section Round

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o W : ℝ} {a b e f g i j v w y z : Fin n} {u r : ℕ}

/-- **A step of a robot that is weakly outermost next to `f`**, in the third next to `e`: it was strictly inside, it goes away from `e` by less than a third of its distance to the column of `e`, and it ends on the circle or higher than a robot that was in its column. -/
theorem sixGoalEndsMovingShared_step (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (last : ∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0) (third : 3 * (o * p e 0 - o * p j 0) ≤ o * p e 0 - o * p f 0) (hm : q j ≠ p j) :
    ¬ OnCirc (p e) (p f) (p j) ∧ o * q j 0 < o * p j 0 ∧ 3 * (o * p j 0 - o * q j 0) < o * p e 0 - o * p j 0 ∧ (OnCirc (p e) (p f) (q j) ∨ ∃ g, (g ≠ e ∧ g ≠ f) ∧ g ≠ j ∧ p g 0 = p j 0 ∧ p g 1 < q j 1) := by
  have cs := fun y => fiveEndlessRun_circ_swap (Y := y) C.R.old.lev.symm
  obtain ⟨h1, sf, se, ne, k⟩ := sixGoalEndsShared_edge C.swap hj.symm (fun v v1 v2 => by linarith [last v v2 v1]) hm
  have nc : ¬ OnCirc (p e) (p f) (p j) := fun h => h1 ((cs _).1 h)
  obtain ⟨-, -, -, M, -, -⟩ := C.sighted hj (Or.inr sf) hm
  have x0 := (C.R.old.strict hj.1 hj.2).2
  have sh := M.short e fun h => by rw [h] at x0; exact lt_irrefl _ x0
  have le : o * q j 0 ≤ o * p j 0 := (sixGoalEndsLate_inward C hj se sf nc hm).elim id fun h => by linarith
  have b1 := le_abs_self (q j 0 - p j 0)
  have b2 := neg_le_abs (q j 0 - p j 0)
  refine ⟨nc, lt_of_le_of_ne le fun h => ne (by rcases C.R.old.ho with ho | ho <;> rw [ho] at h <;> linarith), ?_, k.imp (cs _).2 fun ⟨g, g1, g2⟩ => ⟨g, g1.symm, g2⟩⟩
  rcases C.R.old.ho with ho | ho <;> rw [ho] at x0 ⊢
  · rw [abs_of_pos (show 0 < p e 0 - p j 0 by linarith)] at sh; linarith
  · rw [abs_of_neg (show p e 0 - p j 0 < 0 by linarith)] at sh; linarith

/-- **The last round with a move does not end with `i` on the circle and level with `j`.**  `i` is next to `e`, `j` next to `f` and strictly inside, `z` has `j` on its line to `f` and `y` on its line to `e`.
Here `j` may move in this round, also together with `i`.  At most two robots share the outermost column next to `f` before the round (`two`), and if two of them move, they are near (`tie`). -/
theorem sixGoalEndsMovingShared_last (C : SixGoalInsideMovesClean χ col τ s o p q e f) (near : ∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)) (third : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0)
    (two : ∀ v w, (v ≠ e ∧ v ≠ f) → (w ≠ e ∧ w ≠ f) → v ≠ j → w ≠ j → v ≠ w → (∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0) → p v 0 = p j 0 → p w 0 = p j 0 → False)
    (tie : ∀ z, (z ≠ e ∧ z ≠ f) → z ≠ j → (∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0) → p z 0 = p j 0 → q z ≠ p z → q j ≠ p j →
      ∃ W, 0 < W ∧ 64 * W ≤ 9 * (o * p e 0 - o * p f 0) ∧ o * p e 0 - o * p z 0 ≤ W ∧ (p z 1 - p e 1) ^ 2 ≤ 4 * W * (o * p e 0 - o * p z 0))
    (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (hy : y ≠ e ∧ y ≠ f) (hz : z ≠ e ∧ z ≠ f) (ij : i ≠ j) (yi : y ≠ i) (yj : y ≠ j) (zi : z ≠ i) (zj : z ≠ j) (yz : y ≠ z) (all : ∀ v, v ≠ e ∧ v ≠ f → v = i ∨ v = j ∨ v = y ∨ v = z)
    (firstQ : ∀ v, v ≠ e → v ≠ f → v ≠ i → o * q v 0 < o * q i 0) (lastQ : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * q j 0 < o * q v 0) (ic : OnCirc (p e) (p f) (q i)) (jc : ¬ OnCirc (p e) (p f) (q j)) (lev : q i 1 = q j 1) (yl : q y 1 < q j 1) (zl : q z 1 < q j 1)
    (B1 : StageInside.Between q z j f) (B2 : StageInside.Between q z y e) (moved : ∃ v, q v ≠ p v) : False := by
  have H := C.R.old
  have Hq := C.R.new
  have ho := H.ho
  have ce := (circ_ends H.lev.symm).1
  -- the weak order before the round
  have bk : ∀ {v w}, (v ≠ e ∧ v ≠ f) → (w ≠ e ∧ w ≠ f) → o * q v 0 < o * q w 0 → o * p v 0 ≤ o * p w 0 := fun {v w} hv hw h => by
    by_contra no
    exact lt_asymm h (sixGoalInside_order ho (near w hw.1 hw.2) (near v hv.1 hv.2) (not_le.1 no))
  have eq0 : ∀ {v w : Fin n}, o * p v 0 = o * p w 0 → p v 0 = p w 0 := fun h => by rcases ho with ho | ho <;> rw [ho] at h <;> linarith
  have top : ∀ v, v ≠ e → v ≠ f → o * p v 0 ≤ o * p i 0 := fun v v1 v2 => by
    by_cases h : v = i
    · rw [h]
    · exact bk ⟨v1, v2⟩ hi (firstQ v v1 v2 h)
  have last : ∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0 := fun v v1 v2 => by
    by_cases h : v = j
    · rw [h]
    · exact bk hj ⟨v1, v2⟩ (lastQ v v1 v2 h)
  have ord : o * p z 0 ≤ o * p y 0 := bk hz hy (by linarith [(sixGoalEndsLate_cols (o := -o) B2 (by linarith [(Hq.strict hz.1 hz.2).2])).2])
  have ylo : SixGoalReturnsLoose q e f y := sixGoalReturns_between C.injq Hq (by rw [C.R.ee, C.R.ef]; exact C.Dq z hz.1 hz.2) (le_of_eq (circ_ends Hq.lev.symm).1) hz.1 B2
  have Tf : turn (p f) (q j) (q z) = 0 := by rw [← C.R.ef]; exact sixGoalInsideMoves_turnB B1
  have Te : turn (p e) (q y) (q z) = 0 := by rw [← C.R.ee]; exact sixGoalInsideMoves_turnB B2
  -- in the view of a robot, who hides another one is strictly between
  have hid : ∀ {v w}, (v ≠ e ∧ v ≠ f) → (w ≠ e ∧ w ≠ f) → v ≠ w → ¬ SeesOpaque p v w → ∃ l, SixGoalReturnsLoose p e f l ∧ l ≠ v ∧ l ≠ w ∧ StageInside.Between p v l w := fun hv hw vw h => C.blocker hv hw vw h
  by_cases mj : q j = p j
  swap
  · -- `j` moves: it sinks over `z` in its column
    obtain ⟨-, lt, st, k⟩ := sixGoalEndsMovingShared_step C hj last (third j hj.1 hj.2) mj
    obtain ⟨g, hg, gj, g0, g1⟩ := k.resolve_left jc
    have sjf : SeesOpaque p j f := sixGoalEndsShared_sees C.R.inj (Pair.swap H) hj.symm fun v v1 v2 => by linarith [last v v2 v1]
    obtain ⟨-, -, -, M, dj, -⟩ := C.sighted hj (Or.inr sjf) mj
    have g0' : o * p g 0 = o * p j 0 := by rw [g0]
    have z0 : p z 0 = p j 0 := by
      rcases all g hg with h | h | h | h
      · rw [h] at g0'
        exact eq0 (le_antisymm (ord.trans ((top y hy.1 hy.2).trans g0'.le)) (last z hz.1 hz.2))
      · exact absurd h gj
      · rw [h] at g0'
        exact eq0 (le_antisymm (ord.trans g0'.le) (last z hz.1 hz.2))
      · rw [← h]; exact g0
    have one : ∀ v, (v ≠ e ∧ v ≠ f) → v ≠ j → v ≠ z → o * p j 0 < o * p v 0 := fun v hv vj vz =>
      lt_of_le_of_ne (last v hv.1 hv.2) fun h => two v z hv hz vj zj vz last (eq0 h.symm) z0
    have gz : g = z := by
      by_contra h
      have := one g hg gj h
      rw [g0'] at this; exact lt_irrefl _ this
    subst gz
    have z0' : o * p g 0 = o * p j 0 := g0'
    have jy := one y hy yj yz
    have ji := one i hi ij zi.symm
    by_cases mi : q i = p i
    · -- `i` rests on the circle: `y` hides it from `j` and is higher; `y` moves without a reason
      have ip : OnCirc (p e) (p f) (p i) := by rw [← mi]; exact ic
      have li : p i 1 = q j 1 := by rw [← mi]; exact lev
      obtain ⟨l, ll, l1, l2, B⟩ := hid hj hi ij.symm fun h => M.lev i ij h li
      have lc := (sixGoalEndsLate_cols (o := -o) B (by linarith))
      have ly : l = y := by
        rcases all l ll.1 with h | h | h | h
        · exact absurd h l2
        · exact absurd h l1
        · exact h
        · rw [h] at lc; linarith [lc.2]
      subst ly
      have hi1 : q j 1 < p l 1 := by
        obtain ⟨t, t0, t1, -, e1⟩ := B
        rw [e1, li]; nlinarith
      have my : q l ≠ p l := fun h => by rw [h] at yl; linarith
      have eS : ∀ v, (v ≠ e ∧ v ≠ f) → o * p l 0 < o * p v 0 → v = i := fun v hv h => by
        rcases all v hv with h' | h' | h' | h'
        · exact h'
        all_goals rw [h'] at h; linarith
      have se : SeesOpaque p l e := by
        by_contra h
        obtain ⟨l', a1, a2, B', -⟩ := StageInside.nearest C.R.inj h
        have ll' := sixGoalReturns_between C.R.inj H (C.D l hy.1 hy.2) (le_of_eq ce) hy.1 B'
        have := (sixGoalEndsLate_cols (o := -o) B' (by linarith [(H.strict hy.1 hy.2).2])).2
        have h' := eS l' ll'.1 (by linarith)
        rw [h'] at ll'; exact ll'.2.2 ip
      rcases C.sinks hy (Or.inl se) my ylo with ⟨v, hv, v1, -, v0, -⟩ | ⟨v, w, hv, hw, v1, w1, v0, w0⟩
      · have v0' : o * p v 0 = o * p l 0 := by rw [v0]
        rcases all v hv with h | h | h | h
        · rw [h] at v0'; linarith [lc.1, lc.2]
        · rw [h] at v0'; linarith
        · exact v1 h
        · rw [h] at v0'; linarith
      · rcases ho with ho | ho
        · have := eS w hw (by rw [ho]; linarith)
          rw [this] at w1; linarith
        · have := eS v hv (by rw [ho]; linarith)
          rw [this] at v1; linarith
    by_cases mz : q g = p g
    · -- `z` rests: `j` sees it in its column and does not land on its line to `f`
      have sjz : SeesOpaque p j g := by
        by_contra h
        obtain ⟨l, ll, l1, l2, ⟨t, -, -, e0, -⟩⟩ := hid hj hz zj.symm h
        refine two l g ll.1 hz l1 zj l2 last ?_ z0
        rw [e0, z0]; ring
      refine C.swap.offE hj.symm (Or.inl sjf) mj zj hz.2 sjz ?_
      rw [mz] at Tf
      unfold turn at Tf ⊢; linarith
    · -- all three move: `z` goes to the circle
      have lastz : ∀ v, v ≠ e → v ≠ f → o * p g 0 ≤ o * p v 0 := fun v v1 v2 => by rw [z0']; exact last v v1 v2
      obtain ⟨-, lt', -, k'⟩ := sixGoalEndsMovingShared_step C hz lastz (third g hz.1 hz.2) mz
      have sgf : SeesOpaque p g f := sixGoalEndsShared_sees C.R.inj (Pair.swap H) hz.symm fun v v1 v2 => by linarith [lastz v v2 v1]
      obtain ⟨-, -, -, -, dz, -⟩ := C.sighted hz (Or.inr sgf) mz
      have zc : OnCirc (p e) (p f) (q g) := by
        refine k'.resolve_right ?_
        rintro ⟨h, hh, h1, h2, h3⟩
        have hj' : h = j := by
          by_contra hj'
          have := one h hh hj' h1
          rw [← z0', h2] at this; exact lt_irrefl _ this
        rw [hj'] at h3; linarith
      obtain ⟨W, W0, far, CW, dd⟩ := tie g hz zj last z0 mz mj
      rw [sixGoalEndsLate_circ ho H.lev.symm] at zc
      obtain ⟨t, t0, t1, e0, e1⟩ := B1
      rw [C.R.ef] at e0 e1
      have zq := (Hq.strict hz.1 hz.2).1
      have C0 := (H.strict hz.1 hz.2).2
      have lowq := Hq.low j hj.1 hj.2
      rw [C.R.ee] at lowq
      rw [C.R.ef] at zq
      refine sixGoalEndsMovingShared_lineReal (W := W) (W' := o * p e 0 - o * p f 0) (C := o * p e 0 - o * p g 0) (Z := o * p e 0 - o * q g 0) (L := o * p e 0 - o * q j 0) (D := q j 1 - p e 1) (h := q g 1 - p e 1) (t := t) W0 far (by linarith) CW (by linarith)
        (by linarith) ?_ ?_ zc ?_ (by linarith)
      · rw [e0]; ring
      · rw [e1, H.lev]; ring
      · refine le_trans ?_ dd
        nlinarith
  -- `j` rests
  have la : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * p j 0 < o * p v 0 := fun v v1 v2 v3 => lt_of_le_of_ne (last v v1 v2) fun h => by
    have h2 := lastQ v v1 v2 v3
    rw [mj] at h2
    by_cases mv : q v = p v
    · rw [mv, h] at h2; exact lt_irrefl _ h2
    · have := (sixGoalEndsMovingShared_step C ⟨v1, v2⟩ (fun w w1 w2 => by rw [← h]; exact last w w1 w2) (third v v1 v2) mv).2.1
      linarith
  have jy := la y hy.1 hy.2 yj
  have jz := la z hz.1 hz.2 zj
  have ij' := la i hi.1 hi.2 ij
  have iy := top y hy.1 hy.2
  have iz := top z hz.1 hz.2
  have f0 := (H.strict hj.1 hj.2).1
  have e0 := (H.strict hi.1 hi.2).2
  have si := sixGoalEndsShared_sees C.R.inj H hi top
  -- where `i` is higher than `j`, or on the circle and at rest
  have ip : q j 1 < p i 1 ∨ (p i = q i ∧ OnCirc (p e) (p f) (p i)) := by
    by_cases mi : q i = p i
    · exact Or.inr ⟨mi.symm, by rw [← mi]; exact ic⟩
    · left; rw [← lev]; exact (C.sighted hi (Or.inl si) mi).2.2.2.2.1
  have iout : o * q i 0 ≤ o * p i 0 := sixGoalEndsShared_out C hi top third
  have eSide : ∀ v, v ≠ e ∧ v ≠ f → o * p y 0 < o * p v 0 → v = i := fun v hv h => by
    rcases all v hv with rfl | rfl | rfl | rfl
    · rfl
    · linarith
    · exact absurd h (lt_irrefl _)
    · linarith
  have fSide : ∀ v, v ≠ e ∧ v ≠ f → o * p v 0 < o * p z 0 → v = j := fun v hv h => by
    rcases all v hv with rfl | rfl | rfl | rfl
    · linarith
    · rfl
    · linarith
    · exact absurd h (lt_irrefl _)
  -- a blind move of `y` needs `i` level with `z` or `j`
  have yBlind : ¬ SeesOpaque p y e → ¬ SeesOpaque p y f → q y ≠ p y → p z 1 < q j 1 → q j 1 < p i 1 → False := fun na nb hm hzj hij => by
    obtain ⟨k, l, h, h', S⟩ := sixGoalEndsLate_blind C hy na nb hm
    have ek := eSide k S.ki S.T.ck
    have := S.T.lev
    rw [ek] at this
    have cr := S.T.cr
    rcases all l S.ri with h | h | h | h
    · rw [h] at cr; linarith
    · rw [h, ← mj] at this; linarith
    · rw [h] at cr; exact lt_irrefl _ cr
    · rw [h] at this; linarith
  by_cases hm : q z = p z
  · by_cases hy' : q y = p y
    · -- only `i` moves: a robot at rest hides `j` from it and is higher than `j`
      have mi : q i ≠ p i := fun h => by
        obtain ⟨v, hv⟩ := moved
        by_cases v1 : v = e
        · exact hv (by rw [v1]; exact C.R.ee)
        by_cases v2 : v = f
        · exact hv (by rw [v2]; exact C.R.ef)
        rcases all v ⟨v1, v2⟩ with rfl | rfl | rfl | rfl
        exacts [hv h, hv mj, hv hy', hv hm]
      obtain ⟨-, -, -, M, dn, -⟩ := C.sighted hi (Or.inl si) mi
      obtain ⟨l, ll, l1, l2, ⟨t, t0, t1, -, e1⟩⟩ := hid hi hj ij fun h => M.lev j ij.symm h (by rw [lev, mj])
      have hl : q j 1 < p l 1 := by
        rw [e1, ← mj]; rw [lev] at dn; nlinarith
      rcases all l ll.1 with h | h | h | h
      · exact l1 h
      · exact l2 h
      · rw [h, ← hy'] at hl; linarith
      · rw [h, ← hm] at hl; linarith
    have iz' : o * p z 0 < o * p i 0 := by rw [← hm]; exact (firstQ z hz.1 hz.2 zi).trans_le iout
    have syz : SeesOpaque p y z := by
      by_contra h
      obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest C.R.inj h
      obtain ⟨a1, a2⟩ := sixGoalUnseen_weak (o := -o) B (by linarith)
      have vi : v ≠ e ∧ v ≠ f := ⟨fun h => by rw [h] at a1; linarith, fun h => by rw [h] at a2; linarith⟩
      rcases all v vi with h | h | h | h
      · rw [h] at a1 B
        have := (sixGoalEndsLate_cols (o := o) B (by linarith)).2
        linarith
      · rw [h] at a2; linarith
      · exact v1 h
      · exact v2 h
    by_cases so : SeesOpaque p y e ∨ SeesOpaque p y f
    · refine C.offE hy so hy' yz.symm hz.1 syz ?_
      rw [hm] at Te
      unfold turn at Te ⊢
      linarith
    · obtain ⟨na, nb⟩ := not_or.1 so
      refine yBlind na nb hy' (by rw [← hm]; exact zl) (ip.resolve_right fun h => ?_)
      obtain ⟨k, l, h1, h', S⟩ := sixGoalEndsLate_blind C hy na nb hy'
      have := eSide h1 S.T.nh.2 S.T.ch
      exact S.lh.2.2 (this ▸ h.2)
  · have szj : SeesOpaque p z j := by
      by_contra h
      obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest C.R.inj h
      obtain ⟨a1, a2⟩ := sixGoalEndsLate_cols B jz
      exact v2 (fSide v ⟨fun h => by rw [h] at a2; linarith, fun h => by rw [h] at a1; linarith⟩ a2)
    by_cases so : SeesOpaque p z e ∨ SeesOpaque p z f
    · refine C.swap.offE hz.symm so.symm hm zj.symm hj.2 szj ?_
      rw [mj] at Tf
      exact Tf
    obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, l, h1, h', S⟩ := sixGoalEndsLate_blind C hz na nb hm
    have el := fSide l S.ri S.T.cr
    have eh' := fSide h' S.T.nh'.2 S.T.ch'
    have zup := S.up
    have klev := S.T.lev
    have ck := S.T.ck
    rw [el, ← mj] at klev
    rcases all k S.ki with h | h | h | h
    · -- `i` is the end of the view
      subst h
      obtain ⟨i1, i2⟩ := ip.resolve_left fun h => by linarith
      have eh : h1 = y := by
        rcases all h1 S.T.nh.2 with h | h | h | h
        · exact absurd (h ▸ i2) S.lh.2.2
        · have := S.T.ch; rw [h] at this; linarith
        · exact h
        · exact absurd h S.T.nh.1
      have zy := S.T.ch
      rw [eh] at zy
      have nr : ¬ FiveQuietReason p z := by
        have zlow := H.low z hz.1 hz.2
        rintro (⟨g, g1, -, g3, g4⟩ | ⟨g, g', -, -, g3, g4, g5, g6⟩)
        · rcases all g (C.innerLow (g4.trans zlow)) with h | h | h | h
          · rw [h] at g3; rw [g3] at ck; exact lt_irrefl _ ck
          · rw [h] at g3; rw [g3] at jz; exact lt_irrefl _ jz
          · rw [h] at g3; rw [g3] at zy; exact lt_irrefl _ zy
          · exact g1 h
        · have hg := C.innerLow (v := g) (by rw [g3]; exact zlow)
          have hg' := C.innerLow (v := g') (by rw [g4]; exact zlow)
          rcases ho with ho | ho
          · have := fSide g hg (by rw [ho]; linarith)
            rw [this, ← mj] at g3; linarith
          · have := fSide g' hg' (by rw [ho]; linarith)
            rw [this, ← mj] at g4; linarith
      have KL : p k 1 = p j 1 := by rw [klev, mj]
      by_cases on : OnCirc (p k) (p l) (p z)
      · obtain ⟨t, t0, t1, a0, a1⟩ := S.T.B'
        rw [eh'] at a0 a1
        rw [el] at on
        exact sixGoalEndsLate_chord ho H.lev.symm i2 KL e0 ij' f0 t0 t1 a0 a1 on (C.D z hz.1 hz.2)
      · have on' := (S.down on).resolve_right nr
        rw [el] at on'
        obtain ⟨t, t0, t1, a0, a1⟩ := B1
        rw [C.R.ef, mj] at a0 a1
        exact sixGoalEndsLate_chord ho H.lev.symm i2 KL e0 ij' f0 t0 t1 a0 a1 on' (C.Dq z hz.1 hz.2)
    · rw [h] at ck; linarith
    · -- `y` is the end of the view, and `i` is hidden behind it
      subst h
      have hij : q j 1 < p i 1 := by
        by_cases ns : SeesOpaque p z i
        · rcases S.T.outk i zi.symm ns with g | ⟨g, g'⟩
          · linarith
          · rw [klev] at g'
            refine lt_of_le_of_ne g' fun h => yi (C.R.inj (P_ext g.symm (by rw [klev, h])))
        obtain ⟨v, v1, v2, B, -⟩ := StageInside.nearest C.R.inj ns
        obtain ⟨a1, a2⟩ := sixGoalEndsLate_cols (o := -o) B (by linarith)
        have vi : v ≠ e ∧ v ≠ f := ⟨fun h => by rw [h] at a1; linarith, fun h => by rw [h] at a2; linarith⟩
        rcases all v vi with h | h | h | h
        · exact absurd h v2
        · rw [h] at a2; linarith
        · obtain ⟨t, t0, t1, -, b1⟩ := B
          rw [h, klev] at b1
          rw [klev] at zup
          nlinarith
        · exact absurd h v1
      have hy' : q k ≠ p k := fun h => by rw [h] at yl; linarith
      by_cases so : SeesOpaque p k e ∨ SeesOpaque p k f
      · rcases C.sinks hy so hy' ylo with ⟨g, g1, g2, -, g3, g4⟩ | ⟨g, g', hg, hg', g3, g4, g5, g6⟩
        · rcases all g g1 with h | h | h | h
          · rw [h] at g4; linarith
          · rw [h] at g3; rw [g3] at jy; exact lt_irrefl _ jy
          · exact g2 h
          · rw [h] at g3; rw [g3] at ck; exact lt_irrefl _ ck
        · rcases ho with ho | ho
          · have := eSide g' hg' (by rw [ho]; linarith)
            rw [this] at g4; linarith
          · have := eSide g hg (by rw [ho]; linarith)
            rw [this] at g3; linarith
      · obtain ⟨na', nb'⟩ := not_or.1 so
        exact yBlind na' nb' hy' (by linarith) hij
    · exact absurd h S.T.nk

/-! ## The state after the way out -/

/-- **The four robots right after the way out**: `W` was the distance of the ends before it and is at most 9/64 of the new one, `e` is the end that rests; the depth of each robot is bounded by its distance to the column of `e`; exactly `a` and `b` share the outermost column next to `f`. -/
structure SixGoalEndsMovingSharedStart (W o : ℝ) (p : Config n) (e f a b : Fin n) : Prop where
  W0 : 0 < W
  far : 64 * W ≤ 9 * (o * p e 0 - o * p f 0)
  col : ∀ v, v ≠ e → v ≠ f → 0 < o * p e 0 - o * p v 0 ∧ o * p e 0 - o * p v 0 < W
  toE : ∀ v, v ≠ e → v ≠ f → (p v 1 - p e 1) ^ 2 ≤ 4 * W * (o * p e 0 - o * p v 0)
  ai : a ≠ e ∧ a ≠ f
  bi : b ≠ e ∧ b ≠ f
  ab : a ≠ b
  tie : p a 0 = p b 0
  rest : ∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0

/-- **The outermost column next to `f` in a round after the way out**: `a`, `b` have not moved; or they share a column within `4 W / 3` and one is on the circle; or one robot is alone in it, within `16 W / 9`, or on the circle within `64 W / 27`. -/
def SixGoalEndsMovingSharedCol (W o : ℝ) (p0 p : Config n) (e f a b : Fin n) : Prop :=
  (p a = p0 a ∧ p b = p0 b ∧ ∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) ∨
    (p a 0 = p b 0 ∧ (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) ∧ 3 * (o * p e 0 - o * p a 0) ≤ 4 * W ∧ (OnCirc (p e) (p f) (p a) ∨ OnCirc (p e) (p f) (p b))) ∨
    ∃ g, (g ≠ e ∧ g ≠ f) ∧ (∀ v, v ≠ e → v ≠ f → v ≠ g → o * p g 0 < o * p v 0) ∧ (9 * (o * p e 0 - o * p g 0) ≤ 16 * W ∨ (OnCirc (p e) (p f) (p g) ∧ 27 * (o * p e 0 - o * p g 0) ≤ 64 * W))

/-- **The state in a round after the way out**, before anybody left the disc. -/
structure SixGoalEndsMovingSharedAt (W o : ℝ) (p0 p : Config n) (e f a b : Fin n) : Prop where
  H : Pair o p e f
  ee : p e = p0 e
  ef : p f = p0 f
  D : ∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (p v)
  irr : ∀ v, v ≠ e → v ≠ f → OnCirc (p e) (p f) (p v) → ¬ FiveSingleBlindRat (p e) (p f) (p v)
  out : SixGoalEndsMovingSharedCol W o p0 p e f a b

/-- Right after the way out all are in the disc and none is on the circle. -/
theorem SixGoalEndsMovingSharedStart.off (S : SixGoalEndsMovingSharedStart W o p e f a b) (H : Pair o p e f) (ve : v ≠ e) (vf : v ≠ f) : InDisc (p e) (p f) (p v) ∧ ¬ OnCirc (p e) (p f) (p v) := by
  rw [sixGoalEndsLate_disc H.ho H.lev.symm, sixGoalEndsLate_circ H.ho H.lev.symm]
  obtain ⟨h1, h2⟩ := S.col v ve vf
  have := S.toE v ve vf
  have h3 : 4 * W * (o * p e 0 - o * p v 0) < (o * p e 0 - o * p v 0) * ((o * p e 0 - o * p f 0) - (o * p e 0 - o * p v 0)) := by
    rw [mul_comm]; exact mul_lt_mul_of_pos_left (by linarith [S.far, S.W0]) h1
  exact ⟨by linarith, fun h => by linarith⟩

theorem SixGoalEndsMovingSharedStart.at (S : SixGoalEndsMovingSharedStart W o p e f a b) (H : Pair o p e f) : SixGoalEndsMovingSharedAt W o p p e f a b :=
  ⟨H, rfl, rfl, fun _ h1 h2 => (S.off H h1 h2).1, fun _ h1 h2 h => absurd h (S.off H h1 h2).2, Or.inl ⟨rfl, rfl, S.rest⟩⟩

/-- All columns are within `64 W / 27` from `e`. -/
theorem SixGoalEndsMovingSharedStart.wide (S : SixGoalEndsMovingSharedStart W o p0 e f a b) (R : SixGoalEndsMovingSharedAt W o p0 p e f a b) : ∀ v, v ≠ e → v ≠ f → 27 * (o * p e 0 - o * p v 0) ≤ 64 * W := fun v v1 v2 => by
  have W0 := S.W0
  have ab : ∀ x, o * p e 0 - o * p a 0 ≤ x → p a 0 = p b 0 → (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) → o * p e 0 - o * p v 0 ≤ x := fun x h t l => by
    by_cases h1 : v = a
    · rw [h1]; exact h
    by_cases h2 : v = b
    · rw [h2, ← t]; exact h
    · linarith [l v v1 v2 h1 h2]
  rcases R.out with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩ | ⟨g, hg, h1, h2⟩
  · have := (S.col a S.ai.1 S.ai.2).2
    rw [← R.ee, ← h1] at this
    linarith [ab W this.le (by rw [h1, h2]; exact S.tie) h3]
  · linarith [ab (4 * W / 3) (by linarith) h1 h2]
  · have : 27 * (o * p e 0 - o * p g 0) ≤ 64 * W := h2.elim (fun h => by linarith) And.right
    by_cases h : v = g
    · rw [h]; exact this
    · linarith [h1 v v1 v2 h]

/-- So all robots are in the third next to `e`. -/
theorem SixGoalEndsMovingSharedStart.third (S : SixGoalEndsMovingSharedStart W o p0 e f a b) (R : SixGoalEndsMovingSharedAt W o p0 p e f a b) : ∀ v, v ≠ e → v ≠ f → 3 * (o * p e 0 - o * p v 0) ≤ o * p e 0 - o * p f 0 := fun v v1 v2 => by
  have := S.far
  rw [← R.ee, ← R.ef] at this
  linarith [S.wide R v v1 v2]

/-- At most two robots share the outermost column. -/
theorem SixGoalEndsMovingSharedAt.two (S : SixGoalEndsMovingSharedStart W o p0 e f a b) (R : SixGoalEndsMovingSharedAt W o p0 p e f a b) (hj : j ≠ e ∧ j ≠ f) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (vj : v ≠ j) (wj : w ≠ j) (vw : v ≠ w)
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
  rcases R.out with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨g, hg, h1, -⟩
  · exact key h
  · exact key h
  · have lg := last g hg.1 hg.2
    by_cases h : v = g
    · linarith [h1 w hw.1 hw.2 fun h' => vw (h.trans h'.symm)]
    · linarith [h1 v hv.1 hv.2 h]

/-- **Two robots of the outermost column move in one round only if neither moved since the way out**; so they are near. -/
theorem SixGoalEndsMovingSharedAt.pair (S : SixGoalEndsMovingSharedStart W o p0 e f a b) (R : SixGoalEndsMovingSharedAt W o p0 p e f a b) (C : SixGoalInsideMovesClean χ col τ s o p q e f) (hj : j ≠ e ∧ j ≠ f) (hz : z ≠ e ∧ z ≠ f) (zj : z ≠ j)
    (last : ∀ v, v ≠ e → v ≠ f → o * p j 0 ≤ o * p v 0) (z0 : p z 0 = p j 0) (mz : q z ≠ p z) (mj : q j ≠ p j) :
    o * p e 0 - o * p z 0 ≤ W ∧ (p z 1 - p e 1) ^ 2 ≤ 4 * W * (o * p e 0 - o * p z 0) := by
  have z0' : o * p z 0 = o * p j 0 := by rw [z0]
  have key : (∀ v, v ≠ e → v ≠ f → v ≠ a → v ≠ b → o * p a 0 < o * p v 0) → ∀ v, (v ≠ e ∧ v ≠ f) → o * p v 0 = o * p j 0 → v = a ∨ v = b := fun l v hv h => by
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    linarith [l v hv.1 hv.2 n1 n2, last a S.ai.1 S.ai.2]
  rcases R.out with ⟨h1, h2, h⟩ | ⟨-, h, -, k⟩ | ⟨g, hg, h1, -⟩
  · rw [R.ee]
    have : p z = p0 z := by rcases key h z hz z0' with e1 | e1 <;> rw [e1] <;> assumption
    rw [this]
    exact ⟨(S.col z hz.1 hz.2).2.le, S.toE z hz.1 hz.2⟩
  · exfalso
    have nz := (sixGoalEndsMovingShared_step C hz (fun v v1 v2 => by rw [z0']; exact last v v1 v2) (S.third R z hz.1 hz.2) mz).1
    have nj := (sixGoalEndsMovingShared_step C hj last (S.third R j hj.1 hj.2) mj).1
    rcases key h z hz z0' with h1 | h1 <;> rcases key h j hj rfl with h2 | h2
    · exact zj (h1.trans h2.symm)
    · rw [h1] at nz; rw [h2] at nj; exact k.elim nz nj
    · rw [h1] at nz; rw [h2] at nj; exact k.elim nj nz
    · exact zj (h1.trans h2.symm)
  · exfalso
    have lg := last g hg.1 hg.2
    by_cases h : z = g
    · linarith [h1 j hj.1 hj.2 fun h' => zj (h.trans h'.symm)]
    · linarith [h1 z hz.1 hz.2 h]

/-- **One round.**  The state goes on, if nobody leaves the disc; a step is short, or every robot sees an end after the round. -/
theorem SixGoalEndsMovingSharedAt.next (S : SixGoalEndsMovingSharedStart W o p0 e f a b) (R : SixGoalEndsMovingSharedAt W o p0 p e f a b) (C : SixGoalInsideMovesClean χ col τ s o p q e f) :
    SixGoalEndsMovingSharedAt W o p0 q e f a b ∧ ((∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)) ∨ SixGoalInsideMovesDead q e f) := by
  have third := S.third R
  have W0 := S.W0
  have ho := C.R.old.ho
  have far : ∀ v, v ≠ e → v ≠ f → ¬ SixGoalInsideNear p v (q v) → ∃ k r h h', SixGoalInsideMovesLong o p e f v k r h h' (q v) := fun v v1 v2 nv => by
    have hm : q v ≠ p v := fun h => nv (Or.inl h)
    have so : ¬ (SeesOpaque p v e ∨ SeesOpaque p v f) := fun so => nv (C.nearS ⟨v1, v2⟩ so)
    obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨k, r, h, h', Q⟩ := sixGoalEndsLate_blind C ⟨v1, v2⟩ na nb hm
    exact ⟨k, r, h, h', Q.long ⟨v1, v2⟩ hm nv⟩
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
    · have sw : SeesOpaque p w f := sixGoalEndsShared_sees C.R.inj (Pair.swap C.R.old) hw.symm fun v v1 v2 => by linarith [last v v2 v1]
      exact sixGoalInside_order ho (C.nearS hw (Or.inr sw)) nv h
    · obtain ⟨k, r, h, h', L⟩ := far v v1 v2 nv
      have h1 := (sixGoalInsideMoves_cols ho L.lev L.cX L.dn (L.cr.trans L.ck)).1
      linarith [last r L.ri.1 L.ri.2, low w hw last]
  -- one of two robots `x`, `x'` of the column goes further than the other one
  have alone : ∀ x x', (x ≠ e ∧ x ≠ f) → (∀ v, v ≠ e → v ≠ f → o * p x 0 ≤ o * p v 0) → (∀ v, v ≠ e → v ≠ f → v ≠ x → v ≠ x' → o * p x 0 < o * p v 0) → o * q x 0 < o * q x' 0 → 3 * (o * p e 0 - o * p x 0) ≤ 4 * W →
      SixGoalEndsMovingSharedCol W o p0 q e f a b := fun x x' hx last rest lt bd => by
    refine Or.inr (Or.inr ⟨x, hx, fun v v1 v2 v3 => ?_, Or.inl ?_⟩)
    · by_cases h : v = x'
      · rw [h]; exact lt
      · exact ins x hx last v v1 v2 (rest v v1 v2 v3 h)
    · rw [C.R.ee]
      by_cases hm : q x = p x
      · rw [hm]; linarith
      · linarith [(stp x hx last hm).2.2.1]
  refine ⟨⟨C.R.new, C.R.ee.trans R.ee, C.R.ef.trans R.ef, fun v v1 v2 => by rw [C.R.ee, C.R.ef]; exact C.Dq v v1 v2, fun v v1 v2 => ?_, ?_⟩, ?_⟩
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
    rcases R.out with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨g, hg, h1, h2⟩
    · -- neither has moved yet
      have t : p a 0 = p b 0 := by rw [h1, h2]; exact S.tie
      obtain ⟨la, lb⟩ := lasts t h3
      have bd := (S.col a S.ai.1 S.ai.2).2
      rw [← R.ee, ← h1] at bd
      by_cases ma : q a = p a <;> by_cases mb : q b = p b
      · exact Or.inl ⟨ma.trans h1, mb.trans h2, fun v v1 v2 v3 v4 => ins a S.ai la v v1 v2 (h3 v v1 v2 v3 v4)⟩
      · refine alone b a S.bi lb (fun v v1 v2 v3 v4 => by rw [← t]; exact h3 v v1 v2 v4 v3) ?_ (by rw [← t]; linarith)
        rw [ma, t]; exact (stp b S.bi lb mb).2.1
      · refine alone a b S.ai la (fun v v1 v2 v3 v4 => h3 v v1 v2 v3 v4) ?_ (by linarith)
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
          have sa : SeesOpaque p a f := sixGoalEndsShared_sees C.R.inj (Pair.swap C.R.old) S.ai.symm fun v v1 v2 => by linarith [la v v2 v1]
          have sb : SeesOpaque p b f := sixGoalEndsShared_sees C.R.inj (Pair.swap C.R.old) S.bi.symm fun v v1 v2 => by linarith [lb v v2 v1]
          have da := (C.sighted S.ai (Or.inr sa) ma).2.2.2.2.1
          have db := (C.sighted S.bi (Or.inr sb) mb).2.2.2.2.1
          rw [e1] at g1; rw [e2] at g1'
          linarith
        · exact alone b a S.bi lb (fun v v1 v2 v3 v4 => by rw [← t]; exact h3 v v1 v2 v4 v3) h (by rw [← t]; linarith)
    · -- they share a column and one of them is on the circle: it rests
      obtain ⟨la, lb⟩ := lasts h1 h2
      have rs : OnCirc (p e) (p f) (p a) → q a = p a := fun h => by by_contra hm; exact (stp a S.ai la hm).1 h
      have rs' : OnCirc (p e) (p f) (p b) → q b = p b := fun h => by by_contra hm; exact (stp b S.bi lb hm).1 h
      by_cases ma : q a = p a <;> by_cases mb : q b = p b
      · exact Or.inr (Or.inl ⟨by rw [ma, mb]; exact h1, fun v v1 v2 v3 v4 => ins a S.ai la v v1 v2 (h2 v v1 v2 v3 v4), by rw [C.R.ee, ma]; exact h3, by rw [C.R.ee, C.R.ef, ma, mb]; exact h4⟩)
      · refine alone b a S.bi lb (fun v v1 v2 v3 v4 => by rw [← h1]; exact h2 v v1 v2 v4 v3) ?_ (by rw [← h1]; exact h3)
        rw [ma, h1]; exact (stp b S.bi lb mb).2.1
      · refine alone a b S.ai la h2 ?_ h3
        rw [mb, ← h1]; exact (stp a S.ai la ma).2.1
      · exact absurd h4 (not_or.2 ⟨fun h => ma (rs h), fun h => mb (rs' h)⟩)
    · -- one robot is alone in it
      have lg : ∀ v, v ≠ e → v ≠ f → o * p g 0 ≤ o * p v 0 := fun v v1 v2 => by
        by_cases h : v = g
        · rw [h]
        · exact (h1 v v1 v2 h).le
      refine Or.inr (Or.inr ⟨g, hg, fun v v1 v2 v3 => ins g hg lg v v1 v2 (h1 v v1 v2 v3), ?_⟩)
      rw [C.R.ee, C.R.ef]
      by_cases hm : q g = p g
      · rw [hm]; exact h2
      obtain ⟨n1, -, n3, k⟩ := stp g hg lg hm
      refine Or.inr ⟨k.resolve_right ?_, by linarith [h2.resolve_right fun h => n1 h.1]⟩
      rintro ⟨g', hg', gg, g0, -⟩
      have := h1 g' hg'.1 hg'.2 gg
      rw [g0] at this; exact lt_irrefl _ this
  · by_cases h : ∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)
    · exact Or.inl h
    · push Not at h
      obtain ⟨v, v1, v2, nv⟩ := h
      obtain ⟨k, r, h, h', L⟩ := far v v1 v2 nv
      exact Or.inr (C.long L)

/-- **The bound next to `e` stays**: the statement and proof of `SixGoalEndsSharedStart.bound` for the new state. -/
theorem SixGoalEndsMovingSharedStart.bound (S : SixGoalEndsMovingSharedStart W o (c u) e f a b) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsMovingSharedAt W o (c u) (c t) e f a b) (Q : SixGoalEndsLateHist χ col σ o c e f u r) :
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
theorem sixGoalEndsMovingShared_noExit (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsMovingSharedStart W o (c u) e f a b) (ur : u ≤ r) (R : ∀ t, u ≤ t → t ≤ r → SixGoalEndsMovingSharedAt W o (c u) (c t) e f a b)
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
      (fun z hz zj last z0 mz mj => ⟨W, S.W0, far, Rt.pair S C hl hz zj last z0 mz mj⟩) hk hl hy hz kl yk yl kz.symm lz'.symm yz all firstR lastR ic jc lev (by rw [← lev]; exact m3) (by rw [← lev]; exact zl) b1 b2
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
  have wl := S.wide Rr l hl.1 hl.2
  have W0 := S.W0
  have fin := sixGoalEndsLow_keepReal (D := 4 * W / 3) (A := o * c r e 0 - o * c r k 0) (u := o * c r k 0 - o * c (r + 1) z 0) (v := o * c (r + 1) z 0 - o * c r l 0) (d := c r k 1 - c r e 1) (s := c (r + 1) z 1 - c r k 1) (X := o * c r e 0 - o * c (r + 1) z 0)
    (Y := (o * c r e 0 - o * c r f 0) - (o * c r e 0 - o * c (r + 1) z 0)) (by linarith) (by linarith) (by linarith [hx'.2]) (by linarith [hx'.1]) (t1.trans (le_of_eq (by ring))) (hx.trans (le_of_eq (by ring))) (by linarith) (by linarith)
  rwa [show c r k 1 - c r e 1 + (c (r + 1) z 1 - c r k 1) = c (r + 1) z 1 - c r e 1 by ring] at fin

/-- **After such a way out nobody leaves the disc any more, and the ends rest**, as long as `Goal3` does not come. -/
theorem sixGoalEndsMovingShared_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (S : SixGoalEndsMovingSharedStart W o (c u) e f a b) (P : ∀ r, u ≤ r → Pair o (c r) e f) (never : ∀ r, u ≤ r → ¬ Goal3 n m col (c r)) :
    ∀ r, u ≤ r → (∀ t, u ≤ t → t ≤ r → SixGoalEndsMovingSharedAt W o (c u) (c t) e f a b) ∧ (SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact ⟨fun t h1 h2 => by rw [le_antisymm h2 h1]; exact S.at (P u le_rfl), Or.inl fun t h1 h2 => by omega⟩
  | succ r h ih =>
    obtain ⟨R, Q⟩ := ih
    have Rr := R r h le_rfl
    obtain ⟨ee, ef⟩ := sixGoalEndsLate_endsRest hχ hr Rr.H (P (r + 1) (by omega)) Rr.D S.ai
    obtain ⟨s, hs, es⟩ := hr.step r
    have C : SixGoalInsideMovesClean χ col (σ r) s o (c r) (c (r + 1)) e f := ⟨⟨hχ, hr.inj r, hs, es, Rr.H, P (r + 1) (by omega), ee, ef⟩, hr.inj (r + 1), four, Rr.D,
      fun z z1 z2 => sixGoalEndsMovingShared_noExit hχ hr four S h R (P (r + 1) (by omega)) Q ee ⟨z1, z2⟩, sixGoalEndsLate_loose Rr.H Rr.D (never r h), fun v v1 v2 v3 v4 => absurd v4 (Rr.irr v v1 v2 v3)⟩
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

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {o : ℝ} {e f v w : Fin n}

/-- **An end that goes out and sees two robots between the ends goes further, the deeper the robot `v` is**: `sixGoalEndsLate_rule` with the depth of `v`, whose proof this one follows.  In the frame of the end. -/
theorem sixGoalEndsMovingShared_rule (hm : 0 < m) (H : Pair o q e f) (hq : Function.Injective q)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨ (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (vw : v ≠ w) (sv : SeesOpaque q e v) (sw : SeesOpaque q e w) (out : o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) :
    5 * (o * q e 0 - o * q f 0) + 4 * (q e 1 - q v 1) ≤ o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 - o * q f 0 := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have hvS : q v ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨v, hv.1, sv, rfl⟩
  have hwS : q w ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨w, hw.1, sw, rfl⟩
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
  have big : (|q e 0 - q f 0| + (q e 1 - q v 1)) * 4 ≤ ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) := by
    have h1 := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
    have h2 := Finset.mem_insert_of_mem (b := q e) hfS
    have h3 : 4 ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by
      have sub : ({e, f, v, w} : Finset (Fin n)).image q ⊆ insert (q e) ((globalView col q e).image Prod.fst) := by
        intro y hy
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hy
        obtain ⟨j, rfl | rfl | rfl | rfl, rfl⟩ := hy
        · exact h1
        · exact h2
        · exact Finset.mem_insert_of_mem hvS
        · exact Finset.mem_insert_of_mem hwS
      have := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ hq] at this
      have c4 : ({e, f, v, w} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [H.ne.symm, hv.1.symm, hw.1.symm]), Finset.card_insert_of_notMem (by simp [hv.2.symm, hw.2.symm]), Finset.card_pair vw]
      omega
    have h3' : (4 : ℝ) ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by exact_mod_cast h3
    have l1 := Distinct.lowOf_le h1 fun y : P => y 0
    have l2 := Distinct.le_highOf h1 fun y : P => y 0
    have l3 := Distinct.lowOf_le h2 fun y : P => y 0
    have l4 := Distinct.le_highOf h2 fun y : P => y 0
    have l5 := Distinct.lowOf_le h1 fun y : P => y 1
    have l6 := Distinct.le_highOf h1 fun y : P => y 1
    have l7 := Distinct.lowOf_le (Finset.mem_insert_of_mem (b := q e) hvS) fun y : P => y 1
    have h4 : |q e 0 - q f 0| + (q e 1 - q v 1) ≤ span (insert (q e) ((globalView col q e).image Prod.fst)) := by
      unfold span; simp only at l1 l2 l3 l4 l5 l6 l7
      have := abs_le.2 (⟨by linarith, by linarith⟩ : -(highOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun y : P => y 0) - lowOf (insert (q e) ((globalView col q e).image Prod.fst)) fun y : P => y 0) ≤ q e 0 - q f 0 ∧ _)
      linarith
    have h5 := hle _ hvS
    have h6 := abs_nonneg (q e 0 - q f 0)
    nlinarith [mul_le_mul h3' h4 (by linarith) (by linarith)]
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hlt := H.lt
  revert out
  unfold endRule5
  rw [ite_eq_left hc]
  rcases hT with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · obtain ⟨r1, r2⟩ := right_mem hS
    have hr : rightEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q e 0 < q f 0 := by linarith
    rw [ite_eq_left h, hr]
    by_cases hW : Wide5 (q e) (q f) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW]
      have h6 := Distinct.lowOf_le hz fun y : P => y 0
      have h7 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 ≤ q e 0 - 4 * ((q f 0 - q e 0) + (q e 1 - q v 1)) := by
        show lowOf _ _ - _ * _ ≤ _
        rw [abs_sub_comm, abs_of_pos (by linarith)] at big
        simp only at h6; linarith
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
    · rw [ite_eq_left hW]
      have h6 := Distinct.le_highOf hz fun y : P => y 0
      have h7 : q e 0 + 4 * ((q e 0 - q f 0) + (q e 1 - q v 1)) ≤ farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
        show _ ≤ highOf _ _ + _ * _
        rw [abs_of_pos (by linarith)] at big
        simp only at h6; linarith
      exact fun _ => by linarith
    · rw [ite_eq_right hW]
      intro h'
      unfold endDest3 at h'
      split_ifs at h' with hL
      · exact absurd h' (not_lt.2 (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd h' (lt_irrefl _)

/-- The same for a round: an end that goes out and sees two of the robots between the ends, `v` and `w`. -/
theorem sixGoalEndsMovingShared_deep {τ : Set (Fin n)} {s : Fin n → ℝ} (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (vw : v ≠ w) (sv : SeesOpaque p e v) (sw : SeesOpaque p e w)
    (out : o * p e 0 < o * step5 χ n m col τ s p e 0) : 5 * (o * p e 0 - o * p f 0) + 4 * (p e 1 - p v 1) ≤ o * step5 χ n m col τ s p e 0 - o * p f 0 := by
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
  have h2 := sixGoalEndsMovingShared_rule (col := col) (col e).pos G hq hT hv hw vw ((sees_flip (hs e) p e v).2 sv) ((sees_flip (hs e) p e w).2 sw)
  rw [e1, e3] at out ⊢
  simp only [flip_zero', flip_one', e2] at h2
  exact h2 out

end Far

/-! ## The way out itself -/

section Out

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f i j v : Fin n} {s : ℕ}

/-- **A condition on a ROUND, from `p` to `q`** (two successive configurations): the distance of the ends grows at least by the factor 64/9, and exactly two robots share the outermost column next to an end that moved, after the round. -/
def SixGoalEndsMovingSharedFar (p q : Config n) (a b : Fin n) : Prop :=
  64 * (p b 0 - p a 0) ≤ 9 * (q b 0 - q a 0) ∧ (q b ≠ p b → ∃ i ∈ fiveQuietInner a b, ∃ j ∈ fiveQuietInner a b, i ≠ j ∧ q i 0 = q j 0 ∧ ∀ v ∈ fiveQuietInner a b, v ≠ i → v ≠ j → q v 0 < q i 0) ∧
    (q a ≠ p a → ∃ i ∈ fiveQuietInner a b, ∃ j ∈ fiveQuietInner a b, i ≠ j ∧ q i 0 = q j 0 ∧ ∀ v ∈ fiveQuietInner a b, v ≠ i → v ≠ j → q i 0 < q v 0)

/-- **What is left of a late way out of one end**: two robots or more share the outermost column next to the end that moved, and there are three or more, or the distance of the ends grew by less than the factor 64/9. -/
def SixGoalEndsMovingSharedLeft (p q : Config n) (a b : Fin n) : Prop := SixGoalEndsSharedLeft p q a b ∧ ¬ SixGoalEndsMovingSharedFar p q a b

/-- The new residual is contained in the old one, for the same round. -/
theorem sixGoalEndsMovingShared_smaller (h : SixGoalEndsMovingSharedLeft p q a b) : SixGoalEndsSharedLeft p q a b := h.1

/-- **From the way out to the state after it**, for the end `e` that rests. -/
theorem sixGoalEndsMovingShared_start (H : Pair o (c s) e f) (K : Pair o (c (s + 1)) e f) (ee : c (s + 1) e = c s e) (far : 64 * (o * c s e 0 - o * c s f 0) ≤ 9 * (o * c (s + 1) e 0 - o * c (s + 1) f 0)) (N : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c s v))
    (land : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 3 o (c s e) (c s f) (c (s + 1) v) ∨ ∃ k l, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ o * c s l 0 < o * c s k 0 ∧ c s k 1 = c s l 1 ∧ InDisc (c s k) (c s l) (c (s + 1) v))
    (hi : i ≠ e ∧ i ≠ f) (hj : j ≠ e ∧ j ≠ f) (ij : i ≠ j) (tie : c (s + 1) i 0 = c (s + 1) j 0) (rest : ∀ v, v ≠ e → v ≠ f → v ≠ i → v ≠ j → o * c (s + 1) i 0 < o * c (s + 1) v 0) :
    SixGoalEndsMovingSharedStart (o * c s e 0 - o * c s f 0) o (c (s + 1)) e f i j := by
  have W0 : 0 < o * c s e 0 - o * c s f 0 := by linarith [H.lt]
  have G : ∀ v, v ≠ e → v ≠ f → SixGoalEndsLateNear 4 o (c s e) (c s f) (c (s + 1) v) := fun v v1 v2 => by
    rcases land v v1 v2 with ⟨g1, g2, g3, g4⟩ | ⟨k, l, hk, hl, c1, lev, D⟩
    · exact ⟨g1.trans (by nlinarith [mul_nonneg W0.le g3]), g2.trans (by nlinarith [mul_nonneg W0.le (sub_nonneg.2 g4)]), g3, g4⟩
    · exact sixGoalEndsLate_overNear H.ho (N k hk.1 hk.2) (N l hl.1 hl.2) lev c1 D
  refine ⟨W0, far, fun v v1 v2 => ⟨by linarith [(K.strict v1 v2).2], ?_⟩, fun v v1 v2 => by rw [ee]; exact (G v v1 v2).1, hi, hj, ij, tie, rest⟩
  obtain ⟨-, g2, -, g4⟩ := G v v1 v2
  have low := K.low v v1 v2
  rw [ee] at low ⊢
  refine lt_of_le_of_ne g4 fun h => ?_
  rw [h, sub_self, mul_zero] at g2
  nlinarith [sq_nonneg (c (s + 1) v 1 - c s e 1)]

/-- **The state after a late way out of one end**, for both ends. -/
theorem sixGoalEndsMovingShared_begin (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b) (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsMovingSharedFar (c s) (c (s + 1)) a b) :
    ∃ W i j, SixGoalEndsMovingSharedStart W (-1) (c (s + 1)) a b i j ∨ SixGoalEndsMovingSharedStart W 1 (c (s + 1)) b a i j := by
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
    exact ⟨_, i, j, Or.inl (sixGoalEndsMovingShared_start H K ea (by linarith) (fun v v1 v2 => sixGoalEndsLate_nearL (N v (fiveQuiet_inner.2 ⟨v1, v2⟩))) (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v1, v2⟩)).imp sixGoalEndsLate_nearL
      fun ⟨k, hk, l, hl, h1, h2, h3⟩ => ⟨k, l, fiveQuiet_inner.1 hk, fiveQuiet_inner.1 hl, by linarith, h2, h3⟩) (fiveQuiet_inner.1 hi) (fiveQuiet_inner.1 hj) ij t fun v v1 v2 v3 v4 => by linarith [l v (fiveQuiet_inner.2 ⟨v1, v2⟩) v3 v4])⟩
  · obtain ⟨i, hi, j, hj, ij, t, l⟩ := I2 ea
    have H' : Pair 1 (c s) b a := by have := Pair.swap H; rwa [neg_neg] at this
    have K' : Pair 1 (c (s + 1)) b a := by have := Pair.swap K; rwa [neg_neg] at this
    exact ⟨_, i, j, Or.inr (sixGoalEndsMovingShared_start H' K' eb (by linarith) (fun v v1 v2 => sixGoalEndsLate_nearR H.lev.symm (N v (fiveQuiet_inner.2 ⟨v2, v1⟩))) (fun v v1 v2 => (land v (fiveQuiet_inner.2 ⟨v2, v1⟩)).imp (sixGoalEndsLate_nearR H.lev.symm)
      fun ⟨k, hk, l, hl, h1, h2, h3⟩ => ⟨l, k, (fiveQuiet_inner.1 hl).symm, (fiveQuiet_inner.1 hk).symm, by linarith, h2.symm, (fiveQuiet_disc_swap h2).1 h3⟩) (fiveQuiet_inner.1 hi).symm (fiveQuiet_inner.1 hj).symm ij t fun v v1 v2 v3 v4 => by
        linarith [l v (fiveQuiet_inner.2 ⟨v2, v1⟩) v3 v4])⟩

end Out

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **`Goal3` after ONE late way out of one end with a SHARED outermost column next to the end that moved**: all four were near before it, no landing of this round is low, exactly one end moves, exactly two robots share this column after it, the distance of the ends grows at least by the factor 64/9, and the two ends stay a `Pair`. -/
theorem sixGoalEndsMovingShared_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) (I : SixGoalEndsMovingSharedFar (c s) (c (s + 1)) a b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  have four := sixGoalEndsNever_card (P s le_rfl).ne.symm
  obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never (s + 1) le_rfl
  rw [sixGoalEndsMove_who (P r (by omega))] at Mr
  obtain ⟨W, i, j, S | S⟩ := sixGoalEndsMovingShared_begin hχ hr four (P s le_rfl) (P (s + 1) (by omega)) N L M I
  · have R := (sixGoalEndsMovingShared_stay hχ hr four S (fun r h => P r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P (r + 1) (by omega)) R.D S.ai
    exact Mr.elim (fun h => h h1) fun h => h h2
  · have P' : ∀ r, s ≤ r → Pair 1 (c r) b a := fun r h => by have := Pair.swap (P r h); rwa [neg_neg] at this
    have R := (sixGoalEndsMovingShared_stay hχ hr (by rw [sixGoalInsideMoves_innerSwap]; exact four) S (fun r h => P' r (by omega)) never r hr1).1 r hr1 le_rfl
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr R.H (P' (r + 1) (by omega)) R.D S.ai
    exact Mr.elim (fun h => h h2) fun h => h h1

/-- **`Goal3` after one late way out of one end, unless it is in the new residual** `SixGoalEndsMovingSharedLeft`. -/
theorem sixGoalEndsMovingShared_reduce (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) : (∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r)) ∨ SixGoalEndsMovingSharedLeft (c s) (c (s + 1)) a b := by
  by_cases I : SixGoalEndsSharedFree (c s) (c (s + 1)) a b
  · exact Or.inl (sixGoalEndsShared_goal hχ hr P N L M I)
  by_cases F : SixGoalEndsMovingSharedFar (c s) (c (s + 1)) a b
  · exact Or.inl (sixGoalEndsMovingShared_goal hχ hr P N L M F)
  · exact Or.inr ⟨⟨M, I⟩, F⟩

/-- **What every late way out looks like in a run without `Goal3`** with the same ends and always at least three of the four in the disc: BOTH ends move, or the round is in the new residual. -/
theorem sixGoalEndsMovingShared_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ s, S ≤ s → SixGoalEndsMoveRound (c s) (c (s + 1)) → (c (s + 1) a ≠ c s a ∧ c (s + 1) b ≠ c s b) ∨ SixGoalEndsMovingSharedLeft (c s) (c (s + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have low : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) low
  obtain ⟨S', TS', G'⟩ := sixGoalEndsShared_both hχ hr P three never
  refine ⟨max S S', by omega, fun s hs M => (G' s (by omega) M).imp id fun h => ?_⟩
  refine (sixGoalEndsMovingShared_reduce hχ hr (fun r h => P r (by omega)) (G s (by omega)).1 (low s (by omega)) h.1).resolve_left ?_
  rintro ⟨r, r1, r2⟩
  exact never r (by omega) r2

end Six

section Three

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {T : ℕ}

/-- **`Goal3` from round `T` on**, if no way out moves both ends and none is in the new residual. -/
theorem sixGoalEndsMovingShared_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card)
    (one : ∀ r, T ≤ r → ¬ (c (r + 1) a ≠ c r a ∧ c (r + 1) b ≠ c r b)) (left : ∀ r, T ≤ r → ¬ SixGoalEndsMovingSharedLeft (c r) (c (r + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨S, TS, G⟩ := sixGoalEndsMovingShared_both hχ hr P three never
  obtain ⟨r, r1, M⟩ := sixGoalEndsReturn_busy hχ hr never S TS
  exact (G r r1 M).elim (one r (by omega)) (left r (by omega))

end Three

/-! ## An example -/

section Occurs

/-- Six places: the ends `0`, `1` at the distance 100; `3` and `5` share the outermost column next to `1`; `4` is outside the disc over the ends. -/
def sixGoalEndsMovingSharedCfg : Config 6 := fun i => ![!₂[0, 0], !₂[100, 0], !₂[25, -20], !₂[60, -30], !₂[50, -60], !₂[60, -10]] i

theorem sixGoalEndsMovingShared_cfg :
    (sixGoalEndsMovingSharedCfg 0 0 = 0 ∧ sixGoalEndsMovingSharedCfg 0 1 = 0) ∧ (sixGoalEndsMovingSharedCfg 1 0 = 100 ∧ sixGoalEndsMovingSharedCfg 1 1 = 0) ∧ (sixGoalEndsMovingSharedCfg 2 0 = 25 ∧ sixGoalEndsMovingSharedCfg 2 1 = -20) ∧
    (sixGoalEndsMovingSharedCfg 3 0 = 60 ∧ sixGoalEndsMovingSharedCfg 3 1 = -30) ∧ (sixGoalEndsMovingSharedCfg 4 0 = 50 ∧ sixGoalEndsMovingSharedCfg 4 1 = -60) ∧ (sixGoalEndsMovingSharedCfg 5 0 = 60 ∧ sixGoalEndsMovingSharedCfg 5 1 = -10) := by
  simp [sixGoalEndsMovingSharedCfg]

/-- **The new residual is strictly smaller**, for every choice: there is a fair run of six robots of one colour whose first round is a way out of one end, all four robots between the ends are near before it, no landing is low, the round IS in the old residual `SixGoalEndsSharedLeft` and NOT in the new one,
and `Goal3` holds neither before nor after the round. -/
theorem sixGoalEndsMovingShared_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ Pair (-1) (c 0) 0 1 ∧ Pair (-1) (c 1) 0 1 ∧
    (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 ∧ SixGoalEndsSharedLeft (c 0) (c 1) 0 1 ∧ SixGoalEndsMovingSharedFar (c 0) (c 1) 0 1 ∧
    ¬ SixGoalEndsMovingSharedLeft (c 0) (c 1) 0 1 ∧ ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsMovingShared_cfg
  have inj : Function.Injective sixGoalEndsMovingSharedCfg := by
    intro i j hij
    have e0 := congrArg (fun y : P => y 0) hij
    have e1 := congrArg (fun y : P => y 1) hij
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [a0, b0, q0, l0, k0, y0] at e0; norm_num at e0; done)
      | (exfalso; simp only [y1, l1] at e1; norm_num at e1)
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ SixGoalEndsThree.sixGoalEndsThree_twice sixGoalEndsShared_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) inj
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsSharedSched (fun _ _ => 1) sixGoalEndsMovingSharedCfg := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsMovingSharedCfg := by rw [hc]; rfl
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
  have lt : (1 : ℝ) * c 0 1 0 < 1 * c 1 1 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0').2 ⟨rfl, 4, by decide, by decide, s4, ?_⟩
    unfold Cap; rw [a0, b0, b1, k0, k1]; norm_num
  obtain ⟨P1', b1', -⟩ := sixGoalEndsMove_outTo hχ hr P0' lt (by rw [rest 0 (by decide)])
  have P1 : Pair (-1) (c 1) 0 1 := Pair.swap P1'
  have far : 740 ≤ c 1 1 0 := by
    obtain ⟨s, hs, es⟩ := hr.step 0
    rw [zero_add] at es
    rw [es] at lt ⊢
    have := sixGoalEndsMovingShared_deep (v := 4) (w := 5) (hr.inj 0) P0' hs (by decide) (by decide) (by decide) s4 s5 lt
    rw [a0, b0, b1, k1] at this
    linarith
  have ne : c 1 1 ≠ c 0 1 := fun h => by rw [h] at lt; exact lt_irrefl _ lt
  have out : ¬ InDisc (c 0 0) (c 0 1) (c 0 4) := by rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, k0, k1]; norm_num
  have i3 : (3 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i5 : (5 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have one : SixGoalEndsLateOneEnd (c 0) (c 1) 0 1 := Or.inl ⟨rest 0 (by decide), ne⟩
  have F : SixGoalEndsMovingSharedFar (c 0) (c 1) 0 1 := by
    refine ⟨by rw [rest 0 (by decide), a0, b0]; linarith, fun _ => ⟨3, i3, 5, i5, by decide, by rw [rest 3 (by decide), rest 5 (by decide), l0, y0], fun v hv h3 h5 => ?_⟩, fun h => absurd (rest 0 (by decide)) h⟩
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rw [rest v j1, rest 3 (by decide), l0]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q0]; norm_num
    · exact absurd rfl h3
    · rw [k0]; norm_num
    · exact absurd rfl h5
  have L : SixGoalEndsSharedLeft (c 0) (c 1) 0 1 := by
    refine ⟨one, fun h => ?_⟩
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
  refine ⟨_, c, hr, P0, P1, fun v hv => ?_, ?_, one, L, F, fun h => h.2 F, FiveOutside.fiveOutside_goal P0 i4 out, ?_⟩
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
      linarith
    · exact h rfl

end Occurs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingShared
