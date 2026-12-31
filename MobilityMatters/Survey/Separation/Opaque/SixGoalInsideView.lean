module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalInsideOne

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, full views with exactly one robot outside

Hub task #7726 (continues #7719, `Opaque/SixGoalInsideOne.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23).

**The epochs with a full view while exactly one robot is outside are at most 196299, a constant.  With the account of #7719: while the ends rest, from every start, for every choice and all colours, there are at most 5681074148 epochs in a row
without `Goal3`.  So within 5681074149 epochs from level ends above all others comes `Goal3`, or an end is at another place.**  Nothing is assumed on the run after the start but, for the first two, that the ends rest.  The rounds in which the ends
move are not bounded here, so `FiveCircleFlagGoal χ 6 K` stays open for every `K`, and no survey row is booked.

"Every choice" means every `χ` with `Chooser χ`, a hypothesis.  "Between the ends": every robot but the ends `a`, `b`.  "The disc" is the closed disc over the ends, "the circle" its border.  "Loose": strictly inside the disc.  `Goal3`: all
robots are on one full semicircle, or there are two colours and it is the end phase.  "Rational place": `FiveSingleBlindRat`, the places of the circle from which a robot may dive.  "Full view", in a round that starts with exactly one robot
outside: a robot of the circle moves, it sees an end, and all that it sees between the ends is on the circle (`sixGoalInsideOneViewRounds`).  "Far" is `SixGoalInsideOneFar`: the robot looks at `z` through the inside of the disc; "near": not far.

"Epochs window": `Chooser χ`, `Run`, exactly four robots between the ends, `Pair (-1)` in the round `t 0` (the ends are level, all others strictly lower and between their columns), the ends rest from `t 0` to `t N`, and the rounds from `t i`
to before `t (i + 1)` are an epoch for every `i < N`.  "One round" is `SixGoalInsideOneRd`: `Chooser χ`, one round of `step5`, a `Pair` before and after it, the ends rest, distinct positions before and after it, frames with the signs `1`, `-1`,
exactly four robots between the ends, `z` is one of them, is outside and rests, the other three are in the disc before and after it.  "No blind move" is `SixGoalInsideViewNb`: every robot of the disc between the ends sees an end or rests.  "Nobody new" is
`¬ SixGoalInsideViewNew`: nobody gets pinned in the round.

## Status

| source | Lean name | status |
|---|---|---|
| **at most 196299 epochs have a full view while exactly one robot is outside** | `sixGoalInsideView_epochs` | PROVED, hypotheses: Epochs window; `Goal3` is not used |
| **at most 5681074148 epochs in a row without `Goal3` while the ends rest** | `sixGoalInsideView_all` | PROVED, hypotheses: Epochs window; no `Goal3` in the rounds from `t 0` to before `t N` |
| **`Goal3` or an end at another place within 5681074149 epochs** | `sixGoalInsideView_goalOrMove` | PROVED, hypotheses: `Chooser χ`, `Run`, four robots between the ends, `Pair (-1)` in the round `t 0`, 5681074149 epochs from `t 0` |
| **(1) a near robot of the circle that makes a short step never lands behind a resting near robot of the circle, seen from `z`** | `sixGoalInsideView_behind` | PROVED, for places; hypotheses: `A`, `B` level, `Z` strictly between their columns, `U`, `H`, `X` on the circle and below the ends, `U`, `H` near, `X` far, `Z`, `H`, `X` on one line, `H ≠ U`, `X` not in the column of `U`, the step from `U` to `X` shorter than a third of the distance to the columns of `A`, `B` and, if it is another one, of `H`; these are contradictory, which is the claim |
| **a robot of the circle on the segment from an end to `z` that makes a short step along the circle stays near** | `sixGoalInsideView_leave` | PROVED, for places; hypotheses: `A`, `B` level, `U`, `X` on the circle and below the ends, `Z = A + l (U - A)` with `l > 1`, `U` strictly on the side of `B` from `A`, `B` on that side too, the step shorter than a third of the distance to the columns of `A` and of `Z` |
| the same two in coordinates, and one side of the first | `sixGoalInsideView_poly`, `_coord`, `_leaveCoord`, `_behindHalf` | PROVED, hypotheses: as in the statements, inequalities between real numbers that say the above; for `_behindHalf` also that the step goes towards `A` |
| a place of the lower half of a circle by the tangent of half its angle | `sixGoalInsideView_half`, `_halfNear`, `_halfDiff` | PROVED, hypotheses: for `_half` radius and depth positive, the place on the circle; for `_halfNear` radius positive; none for `_halfDiff` |
| (2) pinned: at an irrational place of the circle, near, on no line through `z` and an end | `SixGoalInsideViewPin`, `SixGoalInsideViewNew`, `SixGoalInsideViewNb` | DEFINED |
| **(2) a pinned robot rests and stays pinned** | `sixGoalInsideView_pinRest`, `_pinNext` | PROVED, hypotheses: One round, No blind move, the robot is pinned |
| who sees `z`, moves and is then near on the circle gets pinned; so does who moves and then hides `z` | `sixGoalInsideView_newPin`, `_hideNew` | PROVED, hypotheses: One round, No blind move, the robot is in the disc between the ends, sees `z` and moves, and is on the circle after the round; for `_newPin` it is near after the round; for `_hideNew` it is then between `z` and a robot of the disc |
| **who leaves its place on the segment from an end to `z` gets pinned** | `SixGoalInsideViewSit`, `sixGoalInsideView_sitNext`, `_leaveE` | DEFINED, PROVED, hypotheses: One round; for `_sitNext` No blind move, a robot of the circle on the segment; for `_leaveE` the robot is on the segment from `e` and on the circle after the round, its step is short and ends below the ends |
| who is on the line through an end and `z` is between them | `sixGoalInsideView_line` | PROVED, hypotheses: One round, the robot is in the disc between the ends, on this line |
| tools for one round | `sixGoalInsideView_farSwap`, `_farRest`, `_nearSees`, `_outIs`, `_moveZ`, `_circZ` | PROVED, hypotheses: One round; for `_farRest` the robot rests; for `_nearSees` it is of the disc, on the circle and near; for `_outIs` it is outside; for `_moveZ` No blind move, it is of the disc and sees `z`; for `_circZ` it is on the circle, sees `z` and its move is a `FiveQuietMove` |
| one robot alone strictly inside: the moves, nobody comes behind another one, the next state | `SixGoalInsideViewSolo`, `sixGoalInsideView_soloMove`, `_soloNoNew`, `_soloNext` | DEFINED, PROVED, hypotheses: One round, No blind move, the state `SixGoalInsideViewSolo`; for `_soloNoNew`, `_soloNext` also Nobody new; for `_soloMove`, `_soloNoNew` the robots named are of the disc and not the loose one |
| all of the disc on the circle: the next state | `SixGoalInsideViewHid`, `SixGoalInsideViewFew`, `sixGoalInsideView_onSeen`, `_onNext` | DEFINED, PROVED, hypotheses: One round, No blind move, Nobody new, all of the disc on the circle; for `_onSeen` also nobody is hidden from `z` by a robot of the circle |
| at most one far robot at a rational place, also after the round | `sixGoalInsideView_fewNext` | PROVED, hypotheses: One round, No blind move, somebody is loose, the state `SixGoalInsideViewFew` |
| **the states without full views last until somebody gets pinned** | `SixGoalInsideViewOver`, `sixGoalInsideView_overNext`, `_viewNot` | DEFINED, PROVED, hypotheses: One round; for `_overNext` No blind move, Nobody new, the state; for `_viewNot` all of the disc on the circle and one of them does not see `z` |
| **an end that does not see `z` has a robot of the circle on its segment to `z`** | `sixGoalInsideView_touch` | PROVED, hypotheses: One round, the state is not `SixGoalInsideViewOver`, all of the disc are on the circle or one is alone strictly inside as in `SixGoalInsideViewSolo`, the end does not see `z` |
| the weight, at most 19 | `SixGoalInsideViewTidy`, `sixGoalInsideViewPins`, `sixGoalInsideViewRank`, `sixGoalInsideViewWeight`, `sixGoalInsideView_rankLe`, `_weightLe`, `_pinsLe`, `_rankOf`, `_rankOn` | DEFINED, PROVED, hypotheses: none for `_rankLe`, `_weightLe`; for `_pinsLe` four robots between the ends, `z` one of them; for `_rankOf` the rank is `1` or `3`; for `_rankOn` the state is not over and all of the disc are on the circle |
| **the weight does not go up** | `sixGoalInsideView_rankNext`, `_weightNext` | PROVED, hypotheses: One round, No blind move; for `_rankNext` also Nobody new |
| the resets, at most 9814 rounds | `sixGoalInsideViewResets`, `sixGoalInsideView_resetsLe` | DEFINED, PROVED, hypotheses: `Chooser χ`, `Run`, four robots between the ends, `Pair (-1)` in the round `u`, the ends rest from `u` to `T`, `u ≤ T` |
| the weight of a round of the run | `sixGoalInsideViewOf`, `sixGoalInsideView_ofEq`, `_ofLe` | DEFINED, PROVED, hypotheses: for `_ofEq` `z` is the only robot outside; none for `_ofLe` |
| a round that is no reset | `sixGoalInsideView_calm` | PROVED, hypotheses: `Chooser χ`, `Run`, four robots between the ends, `Pair (-1)` before and after the round, the ends rest in it, it is no reset and between `u` and `T` |
| **in an epoch without a reset and with a full view the weight goes down** | `sixGoalInsideView_epoch` | PROVED, hypotheses: `Chooser χ`, `Run`, four robots between the ends, `Pair (-1)` in the round `u`, the ends rest from `u` to `T`, an epoch between `u` and `T`, no reset in it |
| (4) a bound on the rounds in which the ends move; `FiveCircleFlagGoal χ 6 K` | no name | NOT STATED here, OPEN for every `K` |
| more or fewer than four robots between the ends | no name | NOT STATED here |
| the best constants | no name | NOT STATED; nothing is claimed on how far 196299 or 5681074148 are from the truth |

The bounds do not depend on the number `m` of colours.  An admitted fair run with the ends at rest that never reaches `Goal3`, the other possible answer of the task, does not exist by `sixGoalInsideView_all`.

## The mirrored case

The bounds over a run are stated for `Pair (-1)`, the end `a` on the left.  A `Pair 1` with the ends `a`, `b` is a `Pair (-1)` with the ends `b`, `a` (`Pair.swap`), and the disc is the same.  The lemmas on one round are for both signs `o`.

## The argument

Let `z` be the robot outside, at rest.

*Geometry.*  A place of the circle is written `(R (1 - t²) / (1 + t²), 2 R t / (1 + t²))`, with heights downwards.  With `z = (u, v)` it is near iff `(R + u) t² - 2 v t + (R - u) ≤ 0`, and `z` is on the line of the places `k` and `T` iff
`(R + u) k T - v (k + T) + (R - u) = 0`.  Both lemmas are then inequalities between polynomials.  A short step is shorter than a third of the way to every other column; in the second lemma the factor `1/3` is just enough.

*Pinned robots.*  A near robot of the circle always sees `z`.  From an irrational place it moves only if it is on a line through `z` and an end.  So a pinned robot rests.  Who sees `z` and moves ends at an irrational place off these lines; if
it is near then, it is pinned.  Who is on the segment from an end to `z` is near and stays near when it moves, by the second lemma, so it gets pinned.  Only a near robot hides `z`; so who moves and then hides `z` gets pinned too.

*States that are over.*  While nobody gets pinned, three kinds of states last, and none has a full view.  First: all are on the circle and all see `z`.  Second: one robot is alone strictly inside, nobody is hidden by a robot of the circle, and no
other one is far at a rational place; here the first lemma is needed, since the loose robot may stand between two others.  Third: a robot of the circle is on the segment from each end to `z`.  Then the third robot could only be hidden by one of
these two, but their lines through `z` meet the circle again only at the ends.

*The other states.*  A full view needs all three on the circle and one of them hidden.  Only the hidden one can dive, from a far rational place, and soon no other one is at such a place.  So the states with a full view are followed by states of the
same kind, by states with one robot alone strictly inside, or by states that are over.  In every epoch each end is active and rests, so at that time it does not see `z`.  In such a state a robot of the circle is then on its segment to `z`; if a
loose robot is there, another one hides `z` from it and is on the same segment.  It stays there until it gets pinned.  So after one epoch the third kind of state is reached, or somebody got pinned.

*The count.*  The weight is five times the number of robots that are not pinned, plus a rank from `0` to `4`, together at most 19.  It goes up only at a reset: an event (a move outside, a way into the disc or out of it), at most 408, or a round
with a blind move, at most 9406.  In an epoch with a full view it goes down, or there is a reset.  So there are at most `19 + 20 · 9814 = 196299` such epochs, and `5652610793 + 145 · 196299 = 5681074148`.

## What is a computation and what is a proof

All statements marked PROVED are proved in Lean and use no computation.  The finite search reported in #7719 is not used, and no new search was made.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalInsideView
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalSecond
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack
open MobilityMatters.Survey.Separation.Opaque.SixGoalDives
open MobilityMatters.Survey.Separation.Opaque.SixGoalAfterDive
open MobilityMatters.Survey.Separation.Opaque.SixGoalAnyStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideOne

noncomputable section

open Classical

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {p q : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f g h h' i j k l r v w x y z : Fin n} {A B X Y Z : P} {u T N : ℕ}

/-! ## Geometry -/

/-- A place of the lower half of the circle, written with the tangent `t` of half its angle. -/
theorem sixGoalInsideView_half {R x y : ℝ} (hR : 0 < R) (hy : 0 < y) (h : x ^ 2 + y ^ 2 = R ^ 2) : ∃ t : ℝ, 0 < t ∧ x = R * (1 - t ^ 2) / (1 + t ^ 2) ∧ y = 2 * R * t / (1 + t ^ 2) := by
  have h1 : 0 < x + R := by
    by_contra h'; push Not at h'
    nlinarith [mul_pos hy hy]
  have hd : (0 : ℝ) < 1 + (y / (x + R)) ^ 2 := by positivity
  refine ⟨y / (x + R), div_pos hy h1, ?_, ?_⟩
  · rw [eq_div_iff hd.ne']; field_simp; linear_combination (x + R) * h
  · rw [eq_div_iff hd.ne']; field_simp; linear_combination h

theorem sixGoalInsideView_halfNear {R t u v : ℝ} (hR : 0 < R) : u * (R * (1 - t ^ 2) / (1 + t ^ 2)) + v * (2 * R * t / (1 + t ^ 2)) - R ^ 2 = -(R * ((R + u) * t ^ 2 - 2 * v * t + (R - u))) / (1 + t ^ 2) := by
  have hd : (0 : ℝ) < 1 + t ^ 2 := by positivity
  field_simp; ring

theorem sixGoalInsideView_halfDiff {R t k : ℝ} : R * (1 - t ^ 2) / (1 + t ^ 2) - R * (1 - k ^ 2) / (1 + k ^ 2) = 2 * R * (k ^ 2 - t ^ 2) / ((1 + t ^ 2) * (1 + k ^ 2)) := by
  have hd : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hk : (0 : ℝ) < 1 + k ^ 2 := by positivity
  field_simp; ring

/-- The polynomial form of `sixGoalInsideView_behind`: `t` moves to `T`, `k` rests, `w s ^ 2 - 2 v s + r ≤ 0` says that `s` is near. -/
theorem sixGoalInsideView_poly {t k T w v r : ℝ} (ht : 0 < t) (hk : 0 < k) (tT : t < T) (hw : 0 < w) (nt : w * t ^ 2 - 2 * v * t + r ≤ 0) (nk : w * k ^ 2 - 2 * v * k + r ≤ 0) (fT : 0 < w * T ^ 2 - 2 * v * T + r)
    (hl : w * (k * T) - v * (k + T) + r = 0) (kt : k ≠ t) (sa : 3 * (T ^ 2 - t ^ 2) < 1 + T ^ 2) (sh : 3 * (T ^ 2 - t ^ 2) * (1 + k ^ 2) < |k ^ 2 - t ^ 2| * (1 + T ^ 2)) : False := by
  have f1 : 0 < (T - k) * (w * T - v) := by nlinarith
  have f2 : (k - T) * (w * k - v) ≤ 0 := by nlinarith
  rcases lt_trichotomy T k with h | h | h
  · have g : w * k ≤ v := by
      by_contra h'; push Not at h'
      nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h')]
    have h1 : 0 < k + T - 2 * t := by linarith
    nlinarith [mul_nonneg h1.le (sub_nonneg.2 g), mul_pos hw (mul_pos (sub_pos.2 (tT.trans h)) (sub_pos.2 (tT.trans h)))]
  · rw [h] at f1; simp at f1
  · have g : v ≤ w * k := by
      by_contra h'; push Not at h'
      nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h')]
    rcases lt_or_gt_of_ne kt with h2 | h2
    · -- `k < t < T`
      have h3 : t - k < T - t := by
        by_contra h'; push Not at h'
        have h1 : 0 ≤ 2 * t - k - T := by linarith
        nlinarith [mul_nonneg h1 (sub_nonneg.2 g), mul_pos hw (mul_pos (sub_pos.2 h2) (sub_pos.2 h2))]
      rw [abs_of_neg (by nlinarith)] at sh
      set s := t - k with hs
      have s0 : 0 < s := by linarith
      have hk' : k = t - s := by linarith
      have i1 : 2 * s * (2 * t + s) ≤ 2 * (T ^ 2 - t ^ 2) := by nlinarith
      have i2 : 2 * (T ^ 2 - t ^ 2) * (1 + k ^ 2) < (t ^ 2 - k ^ 2) * (1 + t ^ 2) := by
        have : (t ^ 2 - k ^ 2) * (2 * (1 + T ^ 2)) < (t ^ 2 - k ^ 2) * (3 * (1 + t ^ 2)) := mul_lt_mul_of_pos_left (by linarith) (by nlinarith)
        nlinarith
      have i3 : 1 + t ^ 2 < 2 * (1 + k ^ 2) := by rw [hk']; nlinarith
      have i4 : (t ^ 2 - k ^ 2) * (1 + t ^ 2) < (t ^ 2 - k ^ 2) * (2 * (1 + k ^ 2)) := mul_lt_mul_of_pos_left i3 (by nlinarith)
      have i5 : 2 * (T ^ 2 - t ^ 2) * (1 + k ^ 2) < 2 * (t ^ 2 - k ^ 2) * (1 + k ^ 2) := by linarith
      have i6 := lt_of_mul_lt_mul_right i5 (by positivity)
      rw [hk'] at i6
      nlinarith
    · rw [abs_of_pos (by nlinarith)] at sh
      have g1 : 0 < (T - k) * (T + k) * (1 + t ^ 2) := mul_pos (mul_pos (sub_pos.2 h) (add_pos (ht.trans tT) hk)) (by positivity)
      have g2 : 0 < (T - t) * (T + t) * (1 + k ^ 2) := mul_pos (mul_pos (sub_pos.2 tT) (add_pos (ht.trans tT) ht)) (by positivity)
      linarith

/-- `sixGoalInsideView_behind` in coordinates from the middle of the ends, with the end towards which the step goes at `(-R, 0)` and heights downwards. -/
theorem sixGoalInsideView_coord {R u v x y a b X Y : ℝ} (hR : 0 < R) (hu : -R < u) (cx : x ^ 2 + y ^ 2 = R ^ 2) (y0 : 0 < y) (ch : a ^ 2 + b ^ 2 = R ^ 2) (b0 : 0 < b) (cX : X ^ 2 + Y ^ 2 = R ^ 2) (Y0 : 0 < Y)
    (nx : R ^ 2 ≤ u * x + v * y) (nh : R ^ 2 ≤ u * a + v * b) (fX : u * X + v * Y < R ^ 2) (hl : (a - u) * (Y - v) - (b - v) * (X - u) = 0) (Xx : X < x) (ax : a ≠ x)
    (sa : 3 * (x - X) < x + R) (sh : 3 * (x - X) < |a - x|) : False := by
  obtain ⟨t, t0, rfl, rfl⟩ := sixGoalInsideView_half hR y0 cx
  obtain ⟨k, k0, rfl, rfl⟩ := sixGoalInsideView_half hR b0 ch
  obtain ⟨T, T0, rfl, rfl⟩ := sixGoalInsideView_half hR Y0 cX
  have dt : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have dk : (0 : ℝ) < 1 + k ^ 2 := by positivity
  have dT : (0 : ℝ) < 1 + T ^ 2 := by positivity
  have near : ∀ s : ℝ, R ^ 2 ≤ u * (R * (1 - s ^ 2) / (1 + s ^ 2)) + v * (2 * R * s / (1 + s ^ 2)) ↔ (R + u) * s ^ 2 - 2 * v * s + (R - u) ≤ 0 := fun s => by
    have ds : (0 : ℝ) < 1 + s ^ 2 := by positivity
    rw [← sub_nonneg, sixGoalInsideView_halfNear hR]
    constructor
    · intro h
      by_contra h'; push Not at h'
      exact absurd h (not_le.2 (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hR h')) ds))
    · exact fun h => div_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hR.le h)) ds.le
  have fT := not_le.1 (mt (near T).2 (not_le.2 fX))
  have e1 := sixGoalInsideView_halfDiff (R := R) (t := t) (k := T)
  have e2 := sixGoalInsideView_halfDiff (R := R) (t := k) (k := t)
  have tT : t < T := by
    have h : 0 < 2 * R * (T ^ 2 - t ^ 2) / ((1 + t ^ 2) * (1 + T ^ 2)) := by rw [← e1]; linarith
    rw [div_pos_iff_of_pos_right (by positivity)] at h
    by_contra h'; push Not at h'
    nlinarith [mul_nonneg hR.le (show 0 ≤ t ^ 2 - T ^ 2 by nlinarith)]
  have kT : k ≠ T := by rintro rfl; linarith
  refine sixGoalInsideView_poly t0 k0 tT (by linarith : 0 < R + u) ((near t).1 nx) ((near k).1 nh) fT ?_ (fun h => ax (by rw [h])) ?_ ?_
  · have h : (R * (1 - k ^ 2) / (1 + k ^ 2) - u) * (2 * R * T / (1 + T ^ 2) - v) - (2 * R * k / (1 + k ^ 2) - v) * (R * (1 - T ^ 2) / (1 + T ^ 2) - u) =
        2 * R * (T - k) * ((R + u) * (k * T) - v * (k + T) + (R - u)) / ((1 + k ^ 2) * (1 + T ^ 2)) := by field_simp; ring
    rw [h, div_eq_zero_iff] at hl
    have h1 := hl.resolve_right (by positivity)
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (by positivity) (sub_ne_zero.2 kT.symm))
  · rw [e1] at sa
    have h : R * (1 - t ^ 2) / (1 + t ^ 2) + R = 2 * R * (1 + T ^ 2) / ((1 + t ^ 2) * (1 + T ^ 2)) := by field_simp; ring
    rw [h, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at sa
    by_contra h'; push Not at h'
    nlinarith [mul_le_mul_of_nonneg_left h' (by linarith : (0 : ℝ) ≤ 2 * R)]
  · rw [e1, e2, abs_div, abs_of_pos (show 0 < (1 + k ^ 2) * (1 + t ^ 2) by positivity), abs_mul, abs_of_pos (show 0 < 2 * R by linarith), abs_sub_comm, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)] at sh
    have h1 : 2 * R * (1 + t ^ 2) * (3 * (T ^ 2 - t ^ 2) * (1 + k ^ 2)) < 2 * R * (1 + t ^ 2) * (|k ^ 2 - t ^ 2| * (1 + T ^ 2)) := by linarith
    exact lt_of_mul_lt_mul_left h1 (by positivity)

/-- `sixGoalInsideView_leave` in coordinates from the middle of the ends, with the end at `(-R, 0)`, heights downwards, and `z = e + l (g - e)`. -/
theorem sixGoalInsideView_leaveCoord {R l x y X Y : ℝ} (hR : 0 < R) (hl : 1 < l) (cx : x ^ 2 + y ^ 2 = R ^ 2) (y0 : 0 < y) (cX : X ^ 2 + Y ^ 2 = R ^ 2) (Y0 : 0 < Y) (sa : 3 * |X - x| < x + R) (sz : 3 * |X - x| < (l - 1) * (x + R)) :
    R ^ 2 ≤ (-R + l * (x + R)) * X + l * y * Y := by
  obtain ⟨t, t0, rfl, rfl⟩ := sixGoalInsideView_half hR y0 cx
  obtain ⟨T, T0, rfl, rfl⟩ := sixGoalInsideView_half hR Y0 cX
  have dt : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have dT : (0 : ℝ) < 1 + T ^ 2 := by positivity
  have h : R * (1 - t ^ 2) / (1 + t ^ 2) + R = 2 * R * (1 + T ^ 2) / ((1 + T ^ 2) * (1 + t ^ 2)) := by field_simp; ring
  rw [sixGoalInsideView_halfDiff, h, abs_div, abs_of_pos (show 0 < (1 + T ^ 2) * (1 + t ^ 2) by positivity), abs_mul, abs_of_pos (show 0 < 2 * R by linarith)] at sa sz
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at sa
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at sz
  have R2 : 0 < 2 * R := by linarith
  have sa' : 3 * |t ^ 2 - T ^ 2| < 1 + T ^ 2 := lt_of_mul_lt_mul_left (by linarith : 2 * R * (3 * |t ^ 2 - T ^ 2|) < 2 * R * (1 + T ^ 2)) R2.le
  have sz' : 3 * |t ^ 2 - T ^ 2| < (l - 1) * (1 + T ^ 2) := lt_of_mul_lt_mul_left (by linarith : 2 * R * (3 * |t ^ 2 - T ^ 2|) < 2 * R * ((l - 1) * (1 + T ^ 2))) R2.le
  have e : (-R + l * (R * (1 - t ^ 2) / (1 + t ^ 2) + R)) * (R * (1 - T ^ 2) / (1 + T ^ 2)) + l * (2 * R * t / (1 + t ^ 2)) * (2 * R * T / (1 + T ^ 2)) - R ^ 2 =
      2 * R ^ 2 * ((l - 1) * (1 - T ^ 2 + 2 * t * T) - (T - t) ^ 2) / ((1 + t ^ 2) * (1 + T ^ 2)) := by field_simp; ring
  rw [← sub_nonneg, e]
  refine div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
  have l0 : 0 < l - 1 := by linarith
  rcases le_total T t with h1 | h1
  · rw [abs_of_nonneg (by nlinarith)] at sz'
    have : (l - 1) * (1 + T ^ 2) ≤ (l - 1) * (1 - T ^ 2 + 2 * t * T) := mul_le_mul_of_nonneg_left (by nlinarith) l0.le
    nlinarith
  · have n : t ^ 2 - T ^ 2 ≤ 0 := by nlinarith
    rw [abs_of_nonpos n] at sa' sz'
    have A0 : 0 < 1 - T ^ 2 + 2 * t * T := by nlinarith
    have k1 : 3 * (T ^ 2 - t ^ 2) * (1 - T ^ 2 + 2 * t * T) ≤ (l - 1) * (1 + T ^ 2) * (1 - T ^ 2 + 2 * t * T) := mul_le_mul_of_nonneg_right (by linarith) A0.le
    have k2 : (T - t) * (1 + T ^ 2) ≤ 3 * (T + t) * (1 - T ^ 2 + 2 * t * T) := by
      have j1 : 0 < 1 + 3 * t ^ 2 - 2 * T ^ 2 := by linarith
      nlinarith [mul_pos T0 j1, mul_pos t0 (mul_pos T0 T0)]
    have k3 := mul_le_mul_of_nonneg_left k2 (sub_nonneg.2 h1)
    have k4 : (T - t) ^ 2 * (1 + T ^ 2) ≤ (l - 1) * (1 - T ^ 2 + 2 * t * T) * (1 + T ^ 2) := by nlinarith
    have := le_of_mul_le_mul_right k4 dT
    linarith

/-- **A near robot of the circle that makes a short step towards `A` never lands behind a resting near robot of the circle.**  `U` moves to `X`, `H` rests, seen from `Z`.  This side only; `sixGoalInsideView_behind` has both. -/
theorem sixGoalInsideView_behindHalf {A B Z U H X : P} {o : ℝ} (ho : o = 1 ∨ o = -1) (lev : A 1 = B 1) (AB : o * B 0 < o * A 0) (zA : o * Z 0 < o * A 0) (cU : OnCirc A B U) (cH : OnCirc A B H) (cX : OnCirc A B X)
    (lU : U 1 < A 1) (lH : H 1 < A 1) (lX : X 1 < A 1) (nU : ¬ 0 < (U 0 - Z 0) * (U 0 - midX A B) + (U 1 - Z 1) * (U 1 - A 1)) (nH : ¬ 0 < (H 0 - Z 0) * (H 0 - midX A B) + (H 1 - Z 1) * (H 1 - A 1))
    (fX : 0 < (X 0 - Z 0) * (X 0 - midX A B) + (X 1 - Z 1) * (X 1 - A 1)) (hl : turn Z H X = 0) (dir : o * U 0 < o * X 0) (hu : H 0 ≠ U 0) (sA : |X 0 - U 0| < |A 0 - U 0| / 3) (sH : |X 0 - U 0| < |H 0 - U 0| / 3) : False := by
  rw [sixGoalInside_circIff lev] at cU cH cX
  unfold midX at nU nH fX
  unfold turn at hl
  push Not at nU nH
  have Ua : o * U 0 < o * A 0 := by rcases ho with rfl | rfl <;> nlinarith
  rcases ho with rfl | rfl
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at sA
    rw [abs_of_pos (by linarith)] at sH
    refine sixGoalInsideView_coord (R := (A 0 - B 0) / 2) (u := (A 0 + B 0) / 2 - Z 0) (v := A 1 - Z 1) (x := (A 0 + B 0) / 2 - U 0) (y := A 1 - U 1) (a := (A 0 + B 0) / 2 - H 0) (b := A 1 - H 1) (X := (A 0 + B 0) / 2 - X 0) (Y := A 1 - X 1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun h => hu (by linarith)) (by linarith) ?_
    rw [show (A 0 + B 0) / 2 - H 0 - ((A 0 + B 0) / 2 - U 0) = -(H 0 - U 0) by ring, abs_neg]; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at sA
    rw [abs_of_neg (by linarith)] at sH
    refine sixGoalInsideView_coord (R := (B 0 - A 0) / 2) (u := Z 0 - (A 0 + B 0) / 2) (v := A 1 - Z 1) (x := U 0 - (A 0 + B 0) / 2) (y := A 1 - U 1) (a := H 0 - (A 0 + B 0) / 2) (b := A 1 - H 1) (X := X 0 - (A 0 + B 0) / 2) (Y := A 1 - X 1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun h => hu (by linarith)) (by linarith) ?_
    rw [show H 0 - (A 0 + B 0) / 2 - (U 0 - (A 0 + B 0) / 2) = H 0 - U 0 by ring]; linarith

/-- **A near robot of the circle that makes a short step never lands behind a resting near robot of the circle.**  `U` moves to `X`, `H` rests, seen from `Z`; `Z` is between the columns of `A` and `B`. -/
theorem sixGoalInsideView_behind {A B Z U H X : P} {o : ℝ} (ho : o = 1 ∨ o = -1) (lev : A 1 = B 1) (zA : o * Z 0 < o * A 0) (zB : o * B 0 < o * Z 0) (cU : OnCirc A B U) (cH : OnCirc A B H) (cX : OnCirc A B X)
    (lU : U 1 < A 1) (lH : H 1 < A 1) (lX : X 1 < A 1) (nU : ¬ 0 < (U 0 - Z 0) * (U 0 - midX A B) + (U 1 - Z 1) * (U 1 - A 1)) (nH : ¬ 0 < (H 0 - Z 0) * (H 0 - midX A B) + (H 1 - Z 1) * (H 1 - A 1))
    (fX : 0 < (X 0 - Z 0) * (X 0 - midX A B) + (X 1 - Z 1) * (X 1 - A 1)) (hl : turn Z H X = 0) (HU : H ≠ U) (ne : X 0 ≠ U 0) (sA : |X 0 - U 0| < |A 0 - U 0| / 3) (sB : |X 0 - U 0| < |B 0 - U 0| / 3) (sH : H 0 ≠ U 0 → |X 0 - U 0| < |H 0 - U 0| / 3) : False := by
  have hu : H 0 ≠ U 0 := fun h => HU (sixGoalInsideMoves_sameCol lev cH cU lH lU h)
  have o0 : o ≠ 0 := by rcases ho with h | h <;> rw [h] <;> norm_num
  rcases lt_or_gt_of_ne (fun h => ne (mul_left_cancel₀ o0 h) : o * X 0 ≠ o * U 0) with h | h
  · have m : midX B A = midX A B := by unfold midX; ring
    exact sixGoalInsideView_behindHalf (A := B) (B := A) (Z := Z) (U := U) (H := H) (X := X) (o := -o) (by rcases ho with h | h <;> rw [h] <;> norm_num) lev.symm (by linarith) (by linarith) ((fiveEndlessRun_circ_swap lev).1 cU) ((fiveEndlessRun_circ_swap lev).1 cH)
      ((fiveEndlessRun_circ_swap lev).1 cX) (by linarith) (by linarith) (by linarith) (by rwa [m, ← lev]) (by rwa [m, ← lev]) (by rwa [m, ← lev]) hl (by linarith) hu sB (sH hu)
  · exact sixGoalInsideView_behindHalf ho lev (by linarith) zA cU cH cX lU lH lX nU nH fX hl h hu sA (sH hu)

/-- **A robot of the circle on the segment from the end `A` to `Z` that makes a short step along the circle stays near.** -/
theorem sixGoalInsideView_leave {A B Z U X : P} {o l : ℝ} (ho : o = 1 ∨ o = -1) (lev : A 1 = B 1) (AB : o * B 0 < o * A 0) (cU : OnCirc A B U) (cX : OnCirc A B X) (lU : U 1 < A 1) (lX : X 1 < A 1) (hl : 1 < l)
    (z0 : Z 0 = A 0 + l * (U 0 - A 0)) (z1 : Z 1 = A 1 + l * (U 1 - A 1)) (UA : o * U 0 < o * A 0) (sA : |X 0 - U 0| < |A 0 - U 0| / 3) (sZ : |X 0 - U 0| < |Z 0 - U 0| / 3) :
    ¬ 0 < (X 0 - Z 0) * (X 0 - midX A B) + (X 1 - Z 1) * (X 1 - A 1) := by
  rw [sixGoalInside_circIff lev] at cU cX
  have e : Z 0 - U 0 = (l - 1) * (U 0 - A 0) := by rw [z0]; ring
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < l - 1), ← abs_neg (U 0 - A 0), neg_sub] at sZ
  unfold midX
  push Not
  rcases ho with rfl | rfl
  · rw [abs_of_pos (by linarith : 0 < A 0 - U 0)] at sA sZ
    have k := sixGoalInsideView_leaveCoord (R := (A 0 - B 0) / 2) (l := l) (x := (A 0 + B 0) / 2 - U 0) (y := A 1 - U 1) (X := (A 0 + B 0) / 2 - X 0) (Y := A 1 - X 1) (by linarith) hl (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [show (A 0 + B 0) / 2 - X 0 - ((A 0 + B 0) / 2 - U 0) = -(X 0 - U 0) by ring, abs_neg]; linarith) (by rw [show (A 0 + B 0) / 2 - X 0 - ((A 0 + B 0) / 2 - U 0) = -(X 0 - U 0) by ring, abs_neg]; linarith)
    rw [z0, z1]; linarith
  · rw [abs_of_neg (by linarith : A 0 - U 0 < 0)] at sA sZ
    have k := sixGoalInsideView_leaveCoord (R := (B 0 - A 0) / 2) (l := l) (x := U 0 - (A 0 + B 0) / 2) (y := A 1 - U 1) (X := X 0 - (A 0 + B 0) / 2) (Y := A 1 - X 1) (by linarith) hl (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [show X 0 - (A 0 + B 0) / 2 - (U 0 - (A 0 + B 0) / 2) = X 0 - U 0 by ring]; linarith) (by rw [show X 0 - (A 0 + B 0) / 2 - (U 0 - (A 0 + B 0) / 2) = X 0 - U 0 by ring]; linarith)
    rw [z0, z1]; linarith

/-! ## One round -/

/-- Every robot of the disc sees an end or rests: no blind move. -/
def SixGoalInsideViewNb (p q : Config n) (e f z : Fin n) : Prop := ∀ j, SixGoalInsideOneIn e f z j → SeesOpaque p j e ∨ SeesOpaque p j f ∨ q j = p j

/-- **`j` is pinned**: at an irrational place of the circle, near `z`, and on no line through `z` and an end. -/
def SixGoalInsideViewPin (p : Config n) (e f z j : Fin n) : Prop :=
  SixGoalInsideOneIn e f z j ∧ SixGoalCircleIrr p e f j ∧ ¬ SixGoalInsideOneFar p e f z j ∧ turn (p e) (p z) (p j) ≠ 0 ∧ turn (p f) (p z) (p j) ≠ 0

/-- A robot gets pinned in the round. -/
def SixGoalInsideViewNew (p q : Config n) (e f z : Fin n) : Prop := ∃ j, SixGoalInsideViewPin q e f z j ∧ ¬ SixGoalInsideViewPin p e f z j

/-- A robot of the circle hides `z` from a robot of the disc. -/
def SixGoalInsideViewHid (p : Config n) (e f z : Fin n) : Prop := ∃ i h, SixGoalInsideOneIn e f z i ∧ SixGoalInsideOneIn e f z h ∧ OnCirc (p e) (p f) (p h) ∧ StageInside.Between p i h z

/-- A robot of the circle is on the segment from the end `g` to `z`. -/
def SixGoalInsideViewSit (p : Config n) (e f z g : Fin n) : Prop := ∃ h, SixGoalInsideOneIn e f z h ∧ OnCirc (p e) (p f) (p h) ∧ StageInside.Between p g h z

/-- `x` is the only robot of the disc strictly inside; no other can make a dive, and no robot of the circle hides `z` from another one. -/
def SixGoalInsideViewSolo (p : Config n) (e f z x : Fin n) : Prop := SixGoalInsideOneIn e f z x ∧ SixGoalReturnsLoose p e f x ∧ ∀ i, SixGoalInsideOneIn e f z i → i ≠ x →
  OnCirc (p e) (p f) (p i) ∧ ¬ SixGoalInsideOneDiver p e f z i ∧ ∀ h, SixGoalInsideOneIn e f z h → OnCirc (p e) (p f) (p h) → ¬ StageInside.Between p i h z

/-- At most one robot of the circle is far at a rational place. -/
def SixGoalInsideViewFew (p : Config n) (e f z : Fin n) : Prop := ∃ y, ∀ j, SixGoalInsideOneIn e f z j → j ≠ y → OnCirc (p e) (p f) (p j) → ¬ SixGoalInsideOneDiver p e f z j

/-- **States without full views that last until a robot gets pinned.** -/
def SixGoalInsideViewOver (p : Config n) (e f z : Fin n) : Prop :=
  (SixGoalInsideOneOn p e f z ∧ ¬ SixGoalInsideViewHid p e f z) ∨ ((∃ x, SixGoalInsideViewSolo p e f z x) ∧ ¬ SixGoalInsideViewHid p e f z) ∨ (SixGoalInsideViewSit p e f z e ∧ SixGoalInsideViewSit p e f z f)

/-- At most one far robot at a rational place, and all are on the circle or one is alone strictly inside. -/
def SixGoalInsideViewTidy (p : Config n) (e f z : Fin n) : Prop := SixGoalInsideViewFew p e f z ∧ (SixGoalInsideOneOn p e f z ∨ ∃ x, SixGoalInsideViewSolo p e f z x)

section Round

variable (C : SixGoalInsideOneRd χ col τ s o p q e f z)
include C

theorem sixGoalInsideView_farSwap : SixGoalInsideOneFar p f e z i ↔ SixGoalInsideOneFar p e f z i := by
  unfold SixGoalInsideOneFar; rw [show midX (p f) (p e) = midX (p e) (p f) by unfold midX; ring, C.R.old.lev]

theorem sixGoalInsideView_farRest (h : q i = p i) : SixGoalInsideOneFar q e f z i ↔ SixGoalInsideOneFar p e f z i := by
  unfold SixGoalInsideOneFar; rw [C.R.ee, C.R.ef, h, C.zz]

theorem sixGoalInsideView_nearSees (hj : SixGoalInsideOneIn e f z j) (cj : OnCirc (p e) (p f) (p j)) (nj : ¬ SixGoalInsideOneFar p e f z j) : SeesOpaque p j z := by
  by_contra ns
  obtain ⟨l, hl, -, B⟩ := C.blockZ hj ns
  exact nj (sixGoalInsideOne_far C.R.inj hj.2.2 cj (C.D l hl) B)

theorem sixGoalInsideView_outIs (h : ¬ InDisc (p e) (p f) (p j)) : j = z := by
  by_contra jz
  by_cases ue : j = e
  · exact h (ue ▸ C.de)
  by_cases uf : j = f
  · exact h (uf ▸ C.df)
  exact h (C.D j ⟨ue, uf, jz⟩)

theorem sixGoalInsideView_moveZ (nb : SixGoalInsideViewNb p q e f z) (hj : SixGoalInsideOneIn e f z j) (sz : SeesOpaque p j z) : q j = p j ∨ (SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (q j)) := by
  by_cases hm : q j = p j
  · exact Or.inl hm
  right
  have so : SeesOpaque p j e ∨ SeesOpaque p j f := by rcases nb j hj with h | h | h; exacts [Or.inl h, Or.inr h, absurd h hm]
  rw [C.R.at' j] at hm ⊢
  exact fiveQuiet_move (m := m) (col := col) (τ := τ) C.R.ch C.R.inj C.R.old C.R.sg hj.1 hj.2.1 so (fun _ => ⟨z, hj.2.2.symm, C.zi.1, C.zi.2, sz, C.zout⟩) hm

theorem sixGoalInsideView_circZ (hj : SixGoalInsideOneIn e f z j) (cj : OnCirc (p e) (p f) (p j)) (sz : SeesOpaque p j z) (M : FiveQuietMove p e f j (q j)) : OnCirc (p e) (p f) (q j) := by
  rcases M.kind with ⟨h, -⟩ | ⟨-, -, h1, -⟩
  · exact absurd cj h
  · exact h1.resolve_right fun h => C.out (h z hj.2.2.symm sz C.zi.1 C.zi.2)

/-- **A pinned robot rests.** -/
theorem sixGoalInsideView_pinRest (nb : SixGoalInsideViewNb p q e f z) (h : SixGoalInsideViewPin p e f z j) : q j = p j := by
  obtain ⟨hj, I, nj, t1, t2⟩ := h
  rcases sixGoalInsideView_moveZ C nb hj (sixGoalInsideView_nearSees C hj I.1 nj) with h | ⟨-, -, M⟩
  · exact h
  exfalso
  rcases M.kind with ⟨h, -⟩ | ⟨-, -, -, h | ⟨u, -, -, ou, h⟩⟩
  · exact h I.1
  · exact I.2 h
  · rw [sixGoalInsideView_outIs C ou] at h
    exact h.elim t1 t2

theorem sixGoalInsideView_pinNext (nb : SixGoalInsideViewNb p q e f z) (h : SixGoalInsideViewPin p e f z j) : SixGoalInsideViewPin q e f z j := by
  have r := sixGoalInsideView_pinRest C nb h
  obtain ⟨hj, I, nj, t1, t2⟩ := h
  refine ⟨hj, ?_, (sixGoalInsideView_farRest C r).not.2 nj, ?_, ?_⟩
  · unfold SixGoalCircleIrr; rw [C.R.ee, C.R.ef, r]; exact I
  · rwa [C.R.ee, C.zz, r]
  · rwa [C.R.ef, C.zz, r]

/-- Who sees `z`, moves and is near on the circle after the round gets pinned. -/
theorem sixGoalInsideView_newPin (nb : SixGoalInsideViewNb p q e f z) (hj : SixGoalInsideOneIn e f z j) (sz : SeesOpaque p j z) (hm : q j ≠ p j) (cq : OnCirc (p e) (p f) (q j)) (nj : ¬ SixGoalInsideOneFar q e f z j) : SixGoalInsideViewNew p q e f z := by
  obtain ⟨se, sf, M⟩ := (sixGoalInsideView_moveZ C nb hj sz).resolve_left hm
  refine ⟨j, ⟨hj, C.irrQ cq (M.rat cq), nj, ?_, ?_⟩, fun h => hm (sixGoalInsideView_pinRest C nb h)⟩
  · rw [C.R.ee, C.zz]; exact M.off e z hj.1.symm hj.2.2.symm C.zi.1.symm se sz
  · rw [C.R.ef, C.zz]; exact M.off f z hj.2.1.symm hj.2.2.symm C.zi.2.symm sf sz

/-- Who sees `z`, moves and hides `z` from a robot of the disc after the round gets pinned. -/
theorem sixGoalInsideView_hideNew (nb : SixGoalInsideViewNb p q e f z) (hi : SixGoalInsideOneIn e f z i) (hh : SixGoalInsideOneIn e f z h) (sz : SeesOpaque p h z) (hm : q h ≠ p h) (cq : OnCirc (q e) (q f) (q h)) (B : StageInside.Between q i h z) : SixGoalInsideViewNew p q e f z := by
  refine sixGoalInsideView_newPin C nb hh sz hm (by rwa [C.R.ee, C.R.ef] at cq) (sixGoalInsideOne_near cq ?_ B)
  rw [C.R.ee, C.R.ef]; exact C.Dq i hi

/-! ### Robots on the segments from the ends to `z` -/

/-- Who is on the circle and on the line through `e` and `z` is between them. -/
theorem sixGoalInsideView_line (hi : SixGoalInsideOneIn e f z i) (ht : turn (p e) (p z) (p i) = 0) : StageInside.Between p e i z := by
  have k1 := (C.R.old.strict hi.1 hi.2.1).2
  have k2 := (C.R.old.strict C.zi.1 C.zi.2).2
  have o2 : o * o = 1 := by rcases C.R.old.ho with h | h <;> rw [h] <;> norm_num
  have d : p z 0 - p e 0 ≠ 0 := fun h => by rw [show p z 0 = p e 0 by linarith] at k2; exact lt_irrefl _ k2
  have d' : p i 0 - p e 0 ≠ 0 := fun h => by rw [show p i 0 = p e 0 by linarith] at k1; exact lt_irrefl _ k1
  have pos : 0 < (p i 0 - p e 0) / (p z 0 - p e 0) := by
    rw [show (p i 0 - p e 0) / (p z 0 - p e 0) = (o * p e 0 - o * p i 0) / (o * p e 0 - o * p z 0) by
      rw [div_eq_div_iff d (by linarith)]; ring]
    exact div_pos (by linarith) (by linarith)
  unfold turn at ht
  have e0 : p i 0 = p e 0 + (p i 0 - p e 0) / (p z 0 - p e 0) * (p z 0 - p e 0) := by field_simp; ring
  have e1 : p i 1 = p e 1 + (p i 0 - p e 0) / (p z 0 - p e 0) * (p z 1 - p e 1) := by field_simp; linarith
  set r := (p i 0 - p e 0) / (p z 0 - p e 0)
  refine ⟨r, pos, ?_, e0, e1⟩
  by_contra h
  rcases (not_lt.1 h).eq_or_lt with h | h
  · rw [← h] at e0 e1
    exact hi.2.2 (C.R.inj (P_ext (by linarith) (by linarith)))
  · refine (C.inner C.de (C.D i hi) hi.1.symm ⟨1 / r, by positivity, (div_lt_one pos).2 h, ?_, ?_⟩ : SixGoalInsideOneIn e f z z ∧ _).1.2.2 rfl
    · rw [e0]; field_simp; ring
    · rw [e1]; field_simp; ring

theorem sixGoalInsideView_leaveE (hg : SixGoalInsideOneIn e f z g) (cg : OnCirc (p e) (p f) (p g)) (B : StageInside.Between p e g z) (low : q g 1 < p e 1) (short : ∀ r, p r 0 ≠ p g 0 → |q g 0 - p g 0| < |p r 0 - p g 0| / 3) (cq : OnCirc (p e) (p f) (q g)) :
    ¬ SixGoalInsideOneFar q e f z g := by
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  have k1 := (C.R.old.strict hg.1 hg.2.1).2
  have d : p e 0 ≠ p g 0 := fun h => by rw [h] at k1; exact lt_irrefl _ k1
  have d2 : p z 0 ≠ p g 0 := fun h => d (by
    have : (1 - t) * (p g 0 - p e 0) = 0 := by rw [h] at e0; linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith)
  unfold SixGoalInsideOneFar
  rw [C.R.ee, C.R.ef, C.zz]
  exact sixGoalInsideView_leave (l := 1 / t) C.R.old.ho C.R.old.lev.symm C.R.old.lt cg cq (C.low hg) low (by rw [lt_div_iff₀ t0]; linarith) (by rw [e0]; field_simp; ring) (by rw [e1]; field_simp; ring) k1 (short e d) (short z d2)

/-- **Who leaves its place on the segment from an end to `z` gets pinned.** -/
theorem sixGoalInsideView_sitNext (nb : SixGoalInsideViewNb p q e f z) (hg : g = e ∨ g = f) (S : SixGoalInsideViewSit p e f z g) : SixGoalInsideViewNew p q e f z ∨ SixGoalInsideViewSit q e f z g := by
  obtain ⟨h, hh, ch, B⟩ := S
  have Dg : InDisc (p e) (p f) (p g) := by rcases hg with h | h <;> rw [h]; exacts [C.de, C.df]
  have gg : q g = p g := by rcases hg with h | h <;> rw [h]; exacts [C.R.ee, C.R.ef]
  by_cases rh : q h = p h
  · refine Or.inr ⟨h, hh, by rwa [C.R.ee, C.R.ef, rh], ?_⟩
    unfold StageInside.Between; rwa [gg, rh, C.zz]
  left
  have sz := sixGoalInsideView_nearSees C hh ch (sixGoalInsideOne_near ch Dg B)
  obtain ⟨-, -, M⟩ := (sixGoalInsideView_moveZ C nb hh sz).resolve_left rh
  have cq := sixGoalInsideView_circZ C hh ch sz M
  refine sixGoalInsideView_newPin C nb hh sz rh cq ?_
  rcases hg with h' | h'
  · rw [h'] at B
    exact sixGoalInsideView_leaveE C hh ch B M.low M.short cq
  · rw [h'] at B
    have sw := fun y => fiveEndlessRun_circ_swap (Y := y) C.R.old.lev.symm
    have := sixGoalInsideView_leaveE C.swap (sixGoalInsideOne_inSwap hh) ((sw _).1 ch) B (by rw [C.R.old.lev]; exact M.low) M.short ((sw _).1 cq)
    intro F
    apply this
    unfold SixGoalInsideOneFar at F ⊢
    rwa [show midX (q f) (q e) = midX (q e) (q f) by unfold midX; ring, C.R.new.lev]

/-! ### One robot alone strictly inside -/

/-- The moves of the others. -/
theorem sixGoalInsideView_soloMove (nb : SixGoalInsideViewNb p q e f z) (S : SixGoalInsideViewSolo p e f z x) (hi : SixGoalInsideOneIn e f z i) (ix : i ≠ x) :
    q i = p i ∨ (SeesOpaque p i z ∧ FiveQuietMove p e f i (q i) ∧ ¬ SixGoalInsideOneFar p e f z i ∧ OnCirc (p e) (p f) (q i)) := by
  by_cases ri : q i = p i
  · exact Or.inl ri
  right
  obtain ⟨ci, di, -⟩ := S.2.2 i hi ix
  have so : SeesOpaque p i e ∨ SeesOpaque p i f := by rcases nb i hi with h | h | h; exacts [Or.inl h, Or.inr h, absurd h ri]
  obtain ⟨-, -, M⟩ := (C.R.quiet S.2.1 hi.1 hi.2.1 so).resolve_left ri
  have near : ¬ SixGoalInsideOneFar p e f z i := by
    rcases M.kind with ⟨h, -⟩ | ⟨-, -, -, h | ⟨u, -, -, ou, h⟩⟩
    · exact absurd ci h
    · exact fun h' => di ⟨h, h'⟩
    · rw [sixGoalInsideView_outIs C ou] at h
      rcases h with h | h
      · exact sixGoalInsideOne_near ci C.de (sixGoalInsideView_line C hi h)
      · exact sixGoalInsideOne_near ci C.df (sixGoalInsideView_line C.swap (sixGoalInsideOne_inSwap hi) h)
  have sz := sixGoalInsideView_nearSees C hi ci near
  exact ⟨sz, M, near, sixGoalInsideView_circZ C hi ci sz M⟩

theorem sixGoalInsideView_soloNoNew (nb : SixGoalInsideViewNb p q e f z) (N : ¬ SixGoalInsideViewNew p q e f z) (S : SixGoalInsideViewSolo p e f z x) (hi : SixGoalInsideOneIn e f z i) (ix : i ≠ x) (hh : SixGoalInsideOneIn e f z h) (hx : h ≠ x) :
    ¬ StageInside.Between q i h z := fun B => by
  obtain ⟨n1, -⟩ := sixGoalInsideOne_between_ne C.injq hi.2.2 B
  obtain ⟨ch, -, -⟩ := S.2.2 h hh hx
  obtain ⟨ci, -, no⟩ := S.2.2 i hi ix
  have rh : q h = p h := by
    by_contra rh
    obtain ⟨sz, -, -, cq⟩ := (sixGoalInsideView_soloMove C nb S hh hx).resolve_left rh
    exact N (sixGoalInsideView_hideNew C nb hi hh sz rh (by rwa [C.R.ee, C.R.ef]) B)
  rcases sixGoalInsideView_soloMove C nb S hi ix with ri | ⟨-, M, ni, cq⟩
  · exact no h hh ch (sixGoalInsideOne_between ri rh C.zz B)
  have nh : ¬ SixGoalInsideOneFar p e f z h := (sixGoalInsideView_farRest C rh).not.1 (sixGoalInsideOne_near (by rwa [C.R.ee, C.R.ef, rh]) (by rw [C.R.ee, C.R.ef]; exact C.Dq i hi) B)
  have fi : SixGoalInsideOneFar q e f z i := sixGoalInsideOne_far C.injq hi.2.2 (by rwa [C.R.ee, C.R.ef]) (by rw [C.R.ee, C.R.ef]; exact C.Dq h hh) B
  have ht := sixGoalInsideMoves_turnB B
  rw [C.zz, rh] at ht
  unfold SixGoalInsideOneFar at fi ni nh
  rw [C.R.ee, C.R.ef, C.zz] at fi
  obtain ⟨z2, z1⟩ := C.R.old.strict C.zi.1 C.zi.2
  obtain ⟨i2, i1⟩ := C.R.old.strict hi.1 hi.2.1
  exact sixGoalInsideView_behind C.R.old.ho C.R.old.lev.symm z1 z2 ci ch cq (C.low hi) (C.low hh) M.low ni nh fi ht (C.R.inj.ne n1) M.ne (M.short e fun h => by rw [h] at i1; exact lt_irrefl _ i1)
    (M.short f fun h => by rw [h] at i2; exact lt_irrefl _ i2) (M.short h)

theorem sixGoalInsideView_soloNext (nb : SixGoalInsideViewNb p q e f z) (N : ¬ SixGoalInsideViewNew p q e f z) (S : SixGoalInsideViewSolo p e f z x) :
    (SixGoalInsideViewSolo q e f z x ∨ SixGoalInsideOneOn q e f z) ∧ SixGoalInsideViewFew q e f z ∧ (¬ SixGoalInsideViewHid p e f z → ¬ SixGoalInsideViewHid q e f z) := by
  have key : ∀ i, SixGoalInsideOneIn e f z i → i ≠ x → OnCirc (q e) (q f) (q i) ∧ ¬ SixGoalInsideOneDiver q e f z i := fun i hi ix => by
    obtain ⟨ci, di, -⟩ := S.2.2 i hi ix
    rcases sixGoalInsideView_soloMove C nb S hi ix with ri | ⟨-, M, -, cq⟩
    · rw [C.diverRest ri, C.R.ee, C.R.ef, ri]; exact ⟨ci, di⟩
    · have I := C.irrQ cq (M.rat cq)
      exact ⟨I.1, SixGoalInsideOneRd.irrNoDiver I⟩
  refine ⟨?_, ⟨x, fun j hj jx _ => (key j hj jx).2⟩, fun H => ?_⟩
  · by_cases cx : OnCirc (p e) (p f) (q x)
    · refine Or.inr fun j hj => ?_
      by_cases jx : j = x
      · rw [jx, C.R.ee, C.R.ef]; exact cx
      · exact (key j hj jx).1
    · have lx := C.looseQ S.1 cx
      refine Or.inl ⟨S.1, lx, fun i hi ix => ⟨(key i hi ix).1, (key i hi ix).2, fun h hh ch => ?_⟩⟩
      exact sixGoalInsideView_soloNoNew C nb N S hi ix hh fun h' => lx.2.2 (h' ▸ ch)
  · have sx : SeesOpaque p x z := by
      by_contra ns
      obtain ⟨l, hl, lx, B⟩ := C.blockZ S.1 ns
      exact H ⟨x, l, S.1, hl, (S.2.2 l hl lx).1, B⟩
    rintro ⟨i, h, hi, hh, ch, B⟩
    by_cases hx : h = x
    · rw [hx] at B ch
      refine N (sixGoalInsideView_hideNew C nb hi S.1 sx (fun r => S.2.1.2.2 ?_) ch B)
      rwa [C.R.ee, C.R.ef, r] at ch
    by_cases ix : i = x
    · rw [ix] at B
      have rh : q h = p h := by
        by_contra rh
        obtain ⟨sz, -, -, -⟩ := (sixGoalInsideView_soloMove C nb S hh hx).resolve_left rh
        exact N (sixGoalInsideView_hideNew C nb S.1 hh sz rh ch B)
      by_cases rx : q x = p x
      · exact H ⟨x, h, S.1, hh, (S.2.2 h hh hx).1, sixGoalInsideOne_between rx rh C.zz B⟩
      obtain ⟨-, -, M⟩ := (sixGoalInsideView_moveZ C nb S.1 sx).resolve_left rx
      have sh : SeesOpaque p x h := by
        by_contra ns
        obtain ⟨l, hl, ll, lx, -, -⟩ := C.blocker (C.D x S.1) (C.D h hh) (Ne.symm hx) ns
        exact ll.2.2 (S.2.2 l hl lx).1
      have ht := sixGoalInsideMoves_turnB B
      rw [C.zz, rh] at ht
      exact M.off z h S.1.2.2.symm hx hh.2.2.symm sx sh ht
    · exact sixGoalInsideView_soloNoNew C nb N S hi ix hh hx B

/-! ### All robots of the disc on the circle -/

theorem sixGoalInsideView_onSeen (nb : SixGoalInsideViewNb p q e f z) (N : ¬ SixGoalInsideViewNew p q e f z) (O : SixGoalInsideOneOn p e f z) (H : ¬ SixGoalInsideViewHid p e f z) : SixGoalInsideOneOn q e f z ∧ ¬ SixGoalInsideViewHid q e f z := by
  have sz : ∀ j, SixGoalInsideOneIn e f z j → SeesOpaque p j z := fun j hj => by
    by_contra ns
    obtain ⟨l, hl, -, B⟩ := C.blockZ hj ns
    exact H ⟨j, l, hj, hl, O l hl, B⟩
  refine ⟨fun j hj => C.onQ hj O (C.onRest O hj (sz j hj)), ?_⟩
  rintro ⟨i, h, hi, hh, ch, B⟩
  exact N (sixGoalInsideView_hideNew C nb hi hh (sz h hh) (C.onNoNew O hi hh (sz i hi) (sz h hh) B).1 ch B)

/-- **A round that starts with all robots of the disc on the circle.** -/
theorem sixGoalInsideView_onNext (nb : SixGoalInsideViewNb p q e f z) (N : ¬ SixGoalInsideViewNew p q e f z) (O : SixGoalInsideOneOn p e f z) :
    (SixGoalInsideOneOn q e f z ∧ (SixGoalInsideViewFew p e f z → SixGoalInsideViewFew q e f z ∨ ¬ SixGoalInsideViewHid q e f z)) ∨ (SixGoalInsideViewFew q e f z ∧ (SixGoalInsideViewFew p e f z → ∃ x, SixGoalInsideViewSolo q e f z x)) := by
  by_cases H : SixGoalInsideViewHid p e f z
  swap
  · obtain ⟨h1, h2⟩ := sixGoalInsideView_onSeen C nb N O H
    exact Or.inl ⟨h1, fun _ => Or.inr h2⟩
  obtain ⟨j, h, hj, hh, ch, B⟩ := H
  obtain ⟨hj', -⟩ := sixGoalInsideOne_between_ne C.R.inj hj.2.2 B
  have ns := sixGoalInsideMoves_hides B hj' hh.2.2
  have fj := sixGoalInsideOne_far C.R.inj hj.2.2 (O j hj) (C.D h hh) B
  have nh := sixGoalInsideOne_near ch (C.D j hj) B
  have sees : ∀ k, SixGoalInsideOneIn e f z k → k ≠ j → SeesOpaque p k z := fun k hk kj => by
    by_contra ns'
    obtain ⟨l, hl, -, B'⟩ := C.blockZ hk ns'
    exact kj (C.onUnique O hj hh B hk hl B')
  have rest : ∀ k, SixGoalInsideOneIn e f z k → k ≠ j → q k = p k ∨ SixGoalCircleIrr q e f k := fun k hk kj => C.onRest O hk (sees k hk kj)
  have circ : ∀ k, SixGoalInsideOneIn e f z k → k ≠ j → OnCirc (q e) (q f) (q k) := fun k hk kj => C.onQ hk O (rest k hk kj)
  have hnd : ¬ SixGoalInsideOneDiver q e f z h := fun d => by
    rcases rest h hh hj' with r | I
    · exact nh ((C.diverRest r).1 d).2
    · exact SixGoalInsideOneRd.irrNoDiver I d
  by_cases cj : OnCirc (q e) (q f) (q j)
  · refine Or.inl ⟨fun k hk => ?_, ?_⟩
    · by_cases kj : k = j
      · rw [kj]; exact cj
      · exact circ k hk kj
    rintro ⟨y, hy⟩
    by_cases dj : SixGoalInsideOneDiver q e f z j
    swap
    · refine Or.inl ⟨y, fun k hk ky _ dk => ?_⟩
      by_cases kj : k = j
      · exact dj (kj ▸ dk)
      rcases rest k hk kj with r | I
      · exact hy k hk ky (O k hk) ((C.diverRest r).1 dk)
      · exact SixGoalInsideOneRd.irrNoDiver I dk
    by_cases dy : SixGoalInsideOneIn e f z y ∧ y ≠ j ∧ SixGoalInsideOneDiver q e f z y
    swap
    · refine Or.inl ⟨j, fun k hk kj _ dk => ?_⟩
      by_cases ky : k = y
      · exact dy ⟨ky ▸ hk, ky ▸ kj, ky ▸ dk⟩
      rcases rest k hk kj with r | I
      · exact hy k hk ky (O k hk) ((C.diverRest r).1 dk)
      · exact SixGoalInsideOneRd.irrNoDiver I dk
    obtain ⟨yi, yj, dy⟩ := dy
    right
    rintro ⟨i, k, hi, hk, ck, B'⟩
    obtain ⟨ki, -⟩ := sixGoalInsideOne_between_ne C.injq hi.2.2 B'
    have nk := sixGoalInsideOne_near ck (by rw [C.R.ee, C.R.ef]; exact C.Dq i hi) B'
    have hy' : h ≠ y := fun h' => hnd (h' ▸ dy)
    obtain rfl : k = h := by
      rcases C.third hj hh yi hj'.symm yj.symm hy' k hk with h' | h' | h'
      · exact absurd dj.2 (h' ▸ nk)
      · exact h'
      · exact absurd dy.2 (h' ▸ nk)
    have rh : q k = p k := by
      by_contra rh
      exact N (sixGoalInsideView_hideNew C nb hi hk (sees k hk hj') rh ck B')
    rcases C.third hj hh yi hj'.symm yj.symm hy' i hi with h' | h' | h'
    · rw [h'] at B'
      by_cases rj : q j = p j
      · exact hy j hj yj.symm (O j hj) ((C.diverRest rj).1 dj)
      have ht := sixGoalInsideMoves_turnB B'
      rw [C.zz, rh] at ht
      have cj' := cj
      rw [C.R.ee, C.R.ef] at cj'
      exact sixGoalInsideOne_circ3 C.R.old.lev.symm ch (O j hj) cj' (sixGoalInsideOne_lineTwo (C.R.inj.ne hh.2.2.symm) (sixGoalInsideMoves_turnB B) ht) (C.R.inj.ne hj') (by rw [← rh]; exact C.injq.ne hj') (Ne.symm rj)
    · exact ki h'.symm
    · rw [h'] at B'
      rcases rest y yi yj with r | I
      · exact sixGoalInsideMoves_hides (sixGoalInsideOne_between r rh C.zz B') hy' hh.2.2 (sees y yi yj)
      · exact SixGoalInsideOneRd.irrNoDiver I dy
  · have cj' := cj
    rw [C.R.ee, C.R.ef] at cj'
    have dj : SixGoalInsideOneDiver p e f z j := by
      rcases C.onMove O hj with r | ⟨h', -⟩ | ⟨-, h' | h'⟩
      · exact absurd (O j hj) (r ▸ cj')
      · exact absurd h' ns
      · exact absurd h' cj'
      · exact ⟨h', fj⟩
    right
    constructor
    · by_cases ex : ∃ k, SixGoalInsideOneIn e f z k ∧ k ≠ j ∧ SixGoalInsideOneDiver q e f z k
      · obtain ⟨k, hk, kj, dk⟩ := ex
        have hk' : h ≠ k := fun h' => hnd (h' ▸ dk)
        refine ⟨k, fun l hl lk cl => ?_⟩
        rcases C.third hj hh hk hj'.symm kj.symm hk' l hl with h' | h' | h'
        · exact absurd (h' ▸ cl) cj
        · rw [h']; exact hnd
        · exact absurd h' lk
      · exact ⟨j, fun k hk kj _ dk => ex ⟨k, hk, kj, dk⟩⟩
    · rintro ⟨y, hy⟩
      have yj : j = y := by
        by_contra yj
        exact hy j hj yj (O j hj) dj
      refine ⟨j, hj, C.looseQ hj cj', fun i hi ij => ⟨circ i hi ij, fun di => ?_, fun k hk ck B' => ?_⟩⟩
      · rcases rest i hi ij with r | I
        · exact hy i hi (yj ▸ ij) (O i hi) ((C.diverRest r).1 di)
        · exact SixGoalInsideOneRd.irrNoDiver I di
      · have kj : k ≠ j := fun h' => cj (h' ▸ ck)
        exact N (sixGoalInsideView_hideNew C nb hi hk (sees k hk kj) (C.onNoNew O hi hk (sees i hi ij) (sees k hk kj) B').1 ck B')

theorem sixGoalInsideView_fewNext (nb : SixGoalInsideViewNb p q e f z) (hv : SixGoalReturnsLoose p e f v) (F : SixGoalInsideViewFew p e f z) : SixGoalInsideViewFew q e f z := by
  obtain ⟨y, hy⟩ := F
  refine ⟨y, fun j hj jy cj dj => ?_⟩
  have rest : q j = p j → False := fun r => hy j hj jy (by rwa [C.R.ee, C.R.ef, r] at cj) ((C.diverRest r).1 dj)
  have so : SeesOpaque p j e ∨ SeesOpaque p j f := by rcases nb j hj with h | h | h; exacts [Or.inl h, Or.inr h, (rest h).elim]
  rcases C.R.quiet hv hj.1 hj.2.1 so with r | ⟨-, -, M⟩
  · exact rest r
  · rw [C.R.ee, C.R.ef] at cj
    exact SixGoalInsideOneRd.irrNoDiver (C.irrQ cj (M.rat cj)) dj

theorem sixGoalInsideView_overNext (nb : SixGoalInsideViewNb p q e f z) (N : ¬ SixGoalInsideViewNew p q e f z) (V : SixGoalInsideViewOver p e f z) : SixGoalInsideViewOver q e f z := by
  rcases V with ⟨O, H⟩ | ⟨⟨x, S⟩, H⟩ | ⟨S1, S2⟩
  · exact Or.inl (sixGoalInsideView_onSeen C nb N O H)
  · obtain ⟨h1, -, h2⟩ := sixGoalInsideView_soloNext C nb N S
    rcases h1 with h1 | h1
    · exact Or.inr (Or.inl ⟨⟨x, h1⟩, h2 H⟩)
    · exact Or.inl ⟨h1, h2 H⟩
  · exact Or.inr (Or.inr ⟨(sixGoalInsideView_sitNext C nb (Or.inl rfl) S1).resolve_left N, (sixGoalInsideView_sitNext C nb (Or.inr rfl) S2).resolve_left N⟩)

/-! ### Full views, and the ends -/

/-- **A full view needs a state that is not over.** -/
theorem sixGoalInsideView_viewNot (O : SixGoalInsideOneOn p e f z) (hj : SixGoalInsideOneIn e f z j) (ns : ¬ SeesOpaque p j z) : ¬ SixGoalInsideViewOver p e f z := by
  obtain ⟨l, hl, lj, B⟩ := C.blockZ hj ns
  have H : SixGoalInsideViewHid p e f z := ⟨j, l, hj, hl, O l hl, B⟩
  rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨⟨g, hg, cg, Bg⟩, ⟨h, hh, ch, Bh⟩⟩)
  · exact h H
  · exact h H
  have gj : j ≠ g := fun h' => ns (sixGoalInsideView_nearSees C hj (O j hj) (h' ▸ sixGoalInsideOne_near cg C.de Bg))
  have hj' : j ≠ h := fun h' => ns (sixGoalInsideView_nearSees C hj (O j hj) (h' ▸ sixGoalInsideOne_near ch C.df Bh))
  have ce := circ_ends C.R.old.lev.symm
  have off : ∀ k d, SixGoalInsideOneIn e f z k → StageInside.Between p d k z → OnCirc (p e) (p f) (p d) → j ≠ d → k ≠ d → l = k → False := fun k d hk Bk cd jd kd lk => by
    rw [lk] at B lj
    exact sixGoalInsideOne_circ3 C.R.old.lev.symm (O k hk) (O j hj) cd (sixGoalInsideOne_lineTwo (C.R.inj.ne hk.2.2.symm) (sixGoalInsideMoves_turnB B) (sixGoalInsideMoves_turnB Bk)) (C.R.inj.ne lj) (C.R.inj.ne kd) (C.R.inj.ne jd)
  have gh : g ≠ h := fun h' => by
    rw [← h'] at Bh
    have ht := sixGoalInsideOne_lineTwo (C.R.inj.ne hg.2.2.symm) (sixGoalInsideMoves_turnB Bg) (sixGoalInsideMoves_turnB Bh)
    unfold turn at ht
    rw [C.R.old.lev] at ht
    have h1 : (p e 1 - p g 1) * (p e 0 - p f 0) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h1 | h1
    · linarith [C.low hg]
    · have := C.R.old.lt
      rw [show p e 0 = p f 0 by linarith] at this; exact lt_irrefl _ this
  rcases C.third hj hg hh gj hj' gh l hl with h' | h' | h'
  · exact lj h'
  · exact off g e hg Bg ce.1 hj.1 hg.1 h'
  · exact off h f hh Bh ce.2 hj.2.1 hh.2.1 h'

/-- **An end that does not see `z`** has a robot of the circle on its segment to `z`, in a state that is not over, with all on the circle or one alone strictly inside. -/
theorem sixGoalInsideView_touch (V : ¬ SixGoalInsideViewOver p e f z) (h : SixGoalInsideOneOn p e f z ∨ ∃ x, SixGoalInsideViewSolo p e f z x) (hg : g = e ∨ g = f) (ns : ¬ SeesOpaque p g z) : SixGoalInsideViewSit p e f z g := by
  obtain ⟨l, -, l2, B, -⟩ := StageInside.nearest C.R.inj ns
  have g1 : p g 1 = p e 1 := by rcases hg with h | h <;> rw [h]; exact C.R.old.lev
  have hl : SixGoalInsideOneIn e f z l := by
    refine C.ofLow ?_ l2
    obtain ⟨t, t0, -, -, e1⟩ := B
    have := C.zlow
    rw [e1, g1]; nlinarith
  by_cases cl : OnCirc (p e) (p f) (p l)
  · exact ⟨l, hl, cl, B⟩
  rcases h with O | ⟨x, S⟩
  · exact absurd (O l hl) cl
  obtain rfl : l = x := by
    by_contra lx
    exact cl (S.2.2 l hl lx).1
  have H : SixGoalInsideViewHid p e f z := by
    by_contra H
    exact V (Or.inr (Or.inl ⟨⟨l, S⟩, H⟩))
  obtain ⟨i, k, hi, hk, ck, B'⟩ := H
  by_cases il : i = l
  swap
  · exact absurd B' ((S.2.2 i hi il).2.2 k hk ck)
  rw [il] at B'
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  obtain ⟨u, u0, u1, f0, f1⟩ := B'
  exact ⟨k, hk, ck, t + u * (1 - t), by nlinarith, by nlinarith, by rw [f0, e0]; ring, by rw [f1, e1]; ring⟩

end Round

/-! ## The weight -/

/-- The number of pinned robots. -/
def sixGoalInsideViewPins (p : Config n) (e f z : Fin n) : ℕ := (Finset.univ.filter fun j => SixGoalInsideViewPin p e f z j).card

/-- The rank of a state: `0` for the states that are over, `1` and `3` for the states that may have a full view. -/
def sixGoalInsideViewRank (p : Config n) (e f z : Fin n) : ℕ :=
  if SixGoalInsideViewOver p e f z then 0 else if SixGoalInsideViewTidy p e f z then 1 else if SixGoalInsideViewFew p e f z then 2 else if SixGoalInsideOneOn p e f z then 3 else 4

/-- **The weight**: five for every robot that is not pinned, and the rank. -/
def sixGoalInsideViewWeight (p : Config n) (e f z : Fin n) : ℕ := 5 * (3 - sixGoalInsideViewPins p e f z) + sixGoalInsideViewRank p e f z

theorem sixGoalInsideView_rankLe (p : Config n) (e f z : Fin n) : sixGoalInsideViewRank p e f z ≤ 4 := by unfold sixGoalInsideViewRank; split_ifs <;> omega

theorem sixGoalInsideView_weightLe (p : Config n) (e f z : Fin n) : sixGoalInsideViewWeight p e f z ≤ 19 := by
  have := sixGoalInsideView_rankLe p e f z
  unfold sixGoalInsideViewWeight; omega

theorem sixGoalInsideView_pinsLe (four : (fiveQuietInner e f).card = 4) (zi : z ≠ e ∧ z ≠ f) : sixGoalInsideViewPins p e f z ≤ 3 := by
  have h : (Finset.univ.filter fun j => SixGoalInsideViewPin p e f z j) ⊆ (fiveQuietInner e f).erase z := fun j hj => by
    have hj := (Finset.mem_filter.1 hj).2.1
    exact Finset.mem_erase.2 ⟨hj.2.2, fiveQuiet_inner.2 ⟨hj.1, hj.2.1⟩⟩
  have := Finset.card_le_card h
  rwa [Finset.card_erase_of_mem (fiveQuiet_inner.2 zi), four] at this

theorem sixGoalInsideView_rankOf (h : sixGoalInsideViewRank p e f z = 1 ∨ sixGoalInsideViewRank p e f z = 3) : ¬ SixGoalInsideViewOver p e f z ∧ (SixGoalInsideOneOn p e f z ∨ ∃ x, SixGoalInsideViewSolo p e f z x) := by
  unfold sixGoalInsideViewRank at h
  by_cases h1 : SixGoalInsideViewOver p e f z
  · rw [ite_eq_left h1] at h; omega
  rw [ite_eq_right h1] at h
  by_cases h2 : SixGoalInsideViewTidy p e f z
  · exact ⟨h1, h2.2⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : SixGoalInsideViewFew p e f z
  · rw [ite_eq_left h3] at h; omega
  rw [ite_eq_right h3] at h
  by_cases h4 : SixGoalInsideOneOn p e f z
  · exact ⟨h1, Or.inl h4⟩
  · rw [ite_eq_right h4] at h; omega

theorem sixGoalInsideView_rankOn (V : ¬ SixGoalInsideViewOver p e f z) (O : SixGoalInsideOneOn p e f z) : sixGoalInsideViewRank p e f z = 1 ∨ sixGoalInsideViewRank p e f z = 3 := by
  unfold sixGoalInsideViewRank
  rw [ite_eq_right V]
  by_cases F : SixGoalInsideViewFew p e f z
  · exact Or.inl (ite_eq_left ⟨F, Or.inl O⟩)
  · rw [ite_eq_right fun h => F h.1, ite_eq_right F, ite_eq_left O]; exact Or.inr rfl

section Round

variable (C : SixGoalInsideOneRd χ col τ s o p q e f z)
include C

theorem sixGoalInsideView_rankNext (nb : SixGoalInsideViewNb p q e f z) (N : ¬ SixGoalInsideViewNew p q e f z) : sixGoalInsideViewRank q e f z ≤ sixGoalInsideViewRank p e f z := by
  have r0 : SixGoalInsideViewOver q e f z → sixGoalInsideViewRank q e f z = 0 := fun h => ite_eq_left h
  have r1 : SixGoalInsideViewTidy q e f z → sixGoalInsideViewRank q e f z ≤ 1 := fun h => by unfold sixGoalInsideViewRank; split_ifs <;> omega
  have r2 : SixGoalInsideViewFew q e f z → sixGoalInsideViewRank q e f z ≤ 2 := fun h => by unfold sixGoalInsideViewRank; split_ifs <;> omega
  have r3 : SixGoalInsideOneOn q e f z → sixGoalInsideViewRank q e f z ≤ 3 := fun h => by unfold sixGoalInsideViewRank; split_ifs <;> omega
  have r4 := sixGoalInsideView_rankLe q e f z
  have loose : ¬ SixGoalInsideOneOn p e f z → ∃ v, SixGoalReturnsLoose p e f v := fun h => by
    unfold SixGoalInsideOneOn at h
    push Not at h
    obtain ⟨v, hv, cv⟩ := h
    exact ⟨v, ⟨hv.1, hv.2.1⟩, C.D v hv, cv⟩
  conv_rhs => unfold sixGoalInsideViewRank
  split_ifs with h1 h2 h3 h4
  · exact (r0 (sixGoalInsideView_overNext C nb N h1)).le
  · obtain ⟨F, O | ⟨x, S⟩⟩ := h2
    · rcases sixGoalInsideView_onNext C nb N O with ⟨O', h⟩ | ⟨F', h⟩
      · rcases h F with h | h
        · exact r1 ⟨h, Or.inl O'⟩
        · rw [r0 (Or.inl ⟨O', h⟩)]; omega
      · exact r1 ⟨F', Or.inr (h F)⟩
    · obtain ⟨h, F', -⟩ := sixGoalInsideView_soloNext C nb N S
      exact r1 ⟨F', h.symm.imp id fun h => ⟨x, h⟩⟩
  · obtain ⟨v, hv⟩ := loose fun O => h2 ⟨h3, Or.inl O⟩
    exact r2 (sixGoalInsideView_fewNext C nb hv h3)
  · rcases sixGoalInsideView_onNext C nb N h4 with ⟨O', -⟩ | ⟨F', -⟩
    · exact r3 O'
    · exact (r2 F').trans (by omega)
  · exact r4

/-- **The weight does not go up in a round without a blind move**, it goes down if a robot gets pinned, and if it stays the same, so does the rank. -/
theorem sixGoalInsideView_weightNext (nb : SixGoalInsideViewNb p q e f z) : sixGoalInsideViewWeight q e f z ≤ sixGoalInsideViewWeight p e f z ∧
    (sixGoalInsideViewWeight q e f z = sixGoalInsideViewWeight p e f z → sixGoalInsideViewRank q e f z = sixGoalInsideViewRank p e f z ∧ ¬ SixGoalInsideViewNew p q e f z) := by
  have sub : (Finset.univ.filter fun j => SixGoalInsideViewPin p e f z j) ⊆ Finset.univ.filter fun j => SixGoalInsideViewPin q e f z j := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, sixGoalInsideView_pinNext C nb (Finset.mem_filter.1 hj).2⟩
  have m1 : sixGoalInsideViewPins p e f z ≤ sixGoalInsideViewPins q e f z := Finset.card_le_card sub
  have a1 := sixGoalInsideView_pinsLe (p := q) C.four C.zi
  have a2 := sixGoalInsideView_rankLe q e f z
  unfold sixGoalInsideViewWeight
  by_cases N : SixGoalInsideViewNew p q e f z
  · obtain ⟨j, h1, h2⟩ := N
    have m2 : sixGoalInsideViewPins p e f z < sixGoalInsideViewPins q e f z :=
      Finset.card_lt_card ⟨sub, fun h => h2 (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩))).2⟩
    exact ⟨by omega, fun h => by omega⟩
  · have := sixGoalInsideView_rankNext C nb N
    exact ⟨by omega, fun h => ⟨by omega, N⟩⟩

end Round

/-! ## The run -/

section Rounds

variable {c : ℕ → Config n} {σ : RoundSchedule (Fin n)} {a b : Fin n} {r u T N : ℕ} {t : ℕ → ℕ}

/-- The rounds after which the weight may start again: the events (a move outside, a way into the disc or out of it) and the rounds with a blind move. -/
def sixGoalInsideViewResets (c : ℕ → Config n) (a b : Fin n) (u T : ℕ) : Finset ℕ := sixGoalInsideMovesEvents c a b u T ∪ sixGoalInsideOneBlindRounds c a b u T

theorem sixGoalInsideView_resetsLe (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c u) a b) (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (uT : u ≤ T) :
    (sixGoalInsideViewResets c a b u T).card ≤ 9814 := by
  have h1 := sixGoalInsideMoves_events hχ hr four H rest uT
  have h2 := sixGoalInsideOne_blindRounds hχ hr four H rest uT
  exact (Finset.card_union_le _ _).trans (by omega)

/-- The weight of a round: that of its state with the one robot outside, and `0` if there is not exactly one. -/
def sixGoalInsideViewOf (c : ℕ → Config n) (a b : Fin n) (r : ℕ) : ℕ :=
  if (sixGoalInsideMovesOutside (c r) a b).card = 1 then ∑ z ∈ sixGoalInsideMovesOutside (c r) a b, sixGoalInsideViewWeight (c r) a b z else 0

theorem sixGoalInsideView_ofEq (hz : sixGoalInsideMovesOutside (c r) a b = {z}) : sixGoalInsideViewOf c a b r = sixGoalInsideViewWeight (c r) a b z := by
  unfold sixGoalInsideViewOf; rw [hz, Finset.card_singleton, ite_eq_left rfl, Finset.sum_singleton]

theorem sixGoalInsideView_ofLe (c : ℕ → Config n) (a b : Fin n) (r : ℕ) : sixGoalInsideViewOf c a b r ≤ 19 := by
  by_cases h : (sixGoalInsideMovesOutside (c r) a b).card = 1
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h
    rw [sixGoalInsideView_ofEq hz]; exact sixGoalInsideView_weightLe _ _ _ _
  · unfold sixGoalInsideViewOf; rw [ite_eq_right h]; omega

/-- A round that is no reset: the robots outside stay the same, and with exactly one of them it is a `SixGoalInsideOneRd` without a blind move. -/
theorem sixGoalInsideView_calm (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (H : Pair (-1) (c r) a b) (H' : Pair (-1) (c (r + 1)) a b) (ra : c (r + 1) a = c r a) (rb : c (r + 1) b = c r b)
    (u1 : u ≤ r) (u2 : r < T) (nr : r ∉ sixGoalInsideViewResets c a b u T) : sixGoalInsideMovesOutside (c (r + 1)) a b = sixGoalInsideMovesOutside (c r) a b ∧
      ∀ z, sixGoalInsideMovesOutside (c r) a b = {z} → SixGoalInsideViewNb (c r) (c (r + 1)) a b z ∧ ∃ s, SixGoalInsideOneRd χ col (σ r) s (-1) (c r) (c (r + 1)) a b z := by
  have hI : r ∈ Finset.Ico u T := Finset.mem_Ico.2 ⟨u1, u2⟩
  have hE : ¬ ∃ j ∈ fiveQuietInner a b, (¬ InDisc (c r a) (c r b) (c r j) ∧ c (r + 1) j ≠ c r j) ∨ (InDisc (c r a) (c r b) (c r j) ∧ ¬ InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) j)) := fun h =>
    nr (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hI, h⟩))
  push Not at hE
  refine ⟨sixGoalInsideOne_outEq ra rb hE, fun z hz => ?_⟩
  obtain ⟨s, C⟩ := sixGoalInsideOne_rd hχ hr four H H' ra rb hE hz
  refine ⟨fun j hj => ?_, s, C⟩
  by_contra h
  push Not at h
  exact nr (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hI, by rw [hz, Finset.card_singleton], j, fiveQuiet_inner.2 ⟨hj.1, hj.2.1⟩, C.D j hj, h.2.2, h.1, h.2.1⟩))

/-- **An epoch without a reset: the weight does not go up, and it goes down if the epoch has a full view while exactly one robot is outside.** -/
theorem sixGoalInsideView_epoch (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) {x y : ℕ} (hE : RoundEpoch σ x y) (ux : u ≤ x) (yT : y ≤ T) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r ≤ T → c r a = c u a ∧ c r b = c u b) (nr : ∀ r, x ≤ r → r < y → r ∉ sixGoalInsideViewResets c a b u T) :
    sixGoalInsideViewOf c a b y ≤ sixGoalInsideViewOf c a b x ∧ ((∃ r ∈ sixGoalInsideOneViewRounds c a b u T, x ≤ r ∧ r < y) → sixGoalInsideViewOf c a b y < sixGoalInsideViewOf c a b x) := by
  obtain ⟨pr, rs⟩ := sixGoalComeBack_window hχ hr H rest
  have calm := fun r (h1 : x ≤ r) (h2 : r < y) => sixGoalInsideView_calm hχ hr four (pr r (by omega) (by omega)) (pr (r + 1) (by omega) (by omega)) (rs r (by omega) (by omega)).1 (rs r (by omega) (by omega)).2 (by omega) (by omega) (nr r h1 h2)
  have out : ∀ r, x ≤ r → r ≤ y → sixGoalInsideMovesOutside (c r) a b = sixGoalInsideMovesOutside (c x) a b := fun r h1 => by
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r h1 ih => exact fun h2 => (calm r h1 (by omega)).1.trans (ih (by omega))
  by_cases one : (sixGoalInsideMovesOutside (c x) a b).card = 1
  swap
  · have e : ∀ r, x ≤ r → r ≤ y → sixGoalInsideViewOf c a b r = 0 := fun r h1 h2 => by unfold sixGoalInsideViewOf; rw [out r h1 h2, ite_eq_right one]
    refine ⟨by rw [e y hE.1 le_rfl]; omega, ?_⟩
    rintro ⟨r, hr', r1, r2⟩
    exact absurd (out r r1 r2.le ▸ (Finset.mem_filter.1 hr').2.1) one
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 one
  have oz := fun r h1 h2 => (out r h1 h2).trans hz
  have st := fun r (h1 : x ≤ r) (h2 : r < y) => (calm r h1 h2).2 z (oz r h1 h2.le)
  rw [sixGoalInsideView_ofEq (oz x le_rfl hE.1), sixGoalInsideView_ofEq (oz y hE.1 le_rfl)]
  have mono : ∀ r r', x ≤ r → r ≤ r' → r' ≤ y → sixGoalInsideViewWeight (c r') a b z ≤ sixGoalInsideViewWeight (c r) a b z := fun r r' h1 h2 => by
    induction r', h2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r' h2 ih =>
      intro h3
      obtain ⟨nb, s, C⟩ := st r' (by omega) (by omega)
      exact (sixGoalInsideView_weightNext C nb).1.trans (ih (by omega))
  refine ⟨mono x y le_rfl hE.1 le_rfl, ?_⟩
  rintro ⟨r, hr', r1, r2⟩
  by_contra hw
  push Not at hw
  have eqw : ∀ r, x ≤ r → r < y → sixGoalInsideViewWeight (c (r + 1)) a b z = sixGoalInsideViewWeight (c r) a b z := fun r h1 h2 => by
    have k1 := mono x r le_rfl h1 h2.le
    have k2 := mono r (r + 1) h1 (by omega) h2
    have k3 := mono (r + 1) y (by omega) h2 le_rfl
    omega
  have stay : ∀ r, x ≤ r → r < y → sixGoalInsideViewRank (c (r + 1)) a b z = sixGoalInsideViewRank (c r) a b z ∧ ¬ SixGoalInsideViewNew (c r) (c (r + 1)) a b z := fun r h1 h2 => by
    obtain ⟨nb, s, C⟩ := st r h1 h2
    exact (sixGoalInsideView_weightNext C nb).2 (eqw r h1 h2)
  have rk : ∀ r, x ≤ r → r ≤ y → sixGoalInsideViewRank (c r) a b z = sixGoalInsideViewRank (c x) a b z := fun r h1 => by
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r h1 ih => exact fun h2 => (stay r h1 (by omega)).1.trans (ih (by omega))
  -- the round with the full view has the rank `1` or `3`
  have rk1 : sixGoalInsideViewRank (c x) a b z = 1 ∨ sixGoalInsideViewRank (c x) a b z = 3 := by
    obtain ⟨-, -, j, hj, hm, se, cj, all⟩ := Finset.mem_filter.1 hr'
    obtain ⟨nb, s, C⟩ := st r r1 r2
    have hj' := fiveQuiet_inner.1 hj
    have ji : SixGoalInsideOneIn a b z j := ⟨hj'.1, hj'.2, fun h => C.zout (h ▸ cj)⟩
    have ns : ¬ SeesOpaque (c r) j z := fun h => C.zout (all z (fiveQuiet_inner.2 C.zi) ji.2.2.symm h)
    have O : SixGoalInsideOneOn (c r) a b z := fun k hk => by
      by_contra ck
      by_cases kj : k = j
      · exact ck (kj ▸ cj)
      by_cases sk : SeesOpaque (c r) j k
      · exact ck (all k (fiveQuiet_inner.2 ⟨hk.1, hk.2.1⟩) kj sk)
      obtain ⟨l, l1, l2, B, sl⟩ := StageInside.nearest C.R.inj sk
      obtain ⟨hl, ll⟩ := C.inner (C.D j ji) (C.D k hk) (Ne.symm kj) B
      exact ll.2.2 (all l (fiveQuiet_inner.2 ⟨hl.1, hl.2.1⟩) l1 sl)
    have := sixGoalInsideView_rankOn (sixGoalInsideView_viewNot C O ji ns) O
    rwa [rk r r1 r2.le] at this
  have sit : ∀ g, g = a ∨ g = b → SixGoalInsideViewSit (c y) a b z g := fun g hg => by
    obtain ⟨w, w1, w2, w3⟩ := hE.2 g
    obtain ⟨nb, s, C⟩ := st w w1 w2
    have ns : ¬ SeesOpaque (c w) g z := by
      have k := fiveQuiet_end_sees (χ := χ) (col := col) (τ := σ w) C.R.inj C.R.old C.R.sg (fiveQuiet_inner.2 C.zi) C.out
      rw [← C.R.at' a, ← C.R.at' b] at k
      rcases hg with h | h
      · rw [h] at w3 ⊢; exact k.1 w3 C.R.ee
      · rw [h] at w3 ⊢; exact k.2 w3 C.R.ef
    have k := rk1
    rw [← rk w w1 w2.le] at k
    have S := sixGoalInsideView_touch C (sixGoalInsideView_rankOf k).1 (sixGoalInsideView_rankOf k).2 hg ns
    have go : ∀ r, w ≤ r → r ≤ y → SixGoalInsideViewSit (c r) a b z g := fun r h1 => by
      induction r, h1 using Nat.le_induction with
      | base => exact fun _ => S
      | succ r h1 ih =>
        intro h2
        obtain ⟨nb, s, C⟩ := st r (by omega) (by omega)
        exact (sixGoalInsideView_sitNext C nb hg (ih (by omega))).resolve_left (stay r (by omega) (by omega)).2
    exact go y w2.le le_rfl
  have k := rk1
  rw [← rk y hE.1 le_rfl] at k
  exact (sixGoalInsideView_rankOf k).1 (Or.inr (Or.inr ⟨sit a (Or.inl rfl), sit b (Or.inr rfl)⟩))

/-- **At most 196299 epochs have a full view while exactly one robot is outside**, from any start, for every choice and all colours, while the ends rest.  `Goal3` is not used. -/
theorem sixGoalInsideView_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (rest : ∀ r, t 0 ≤ r → r ≤ t N → c r a = c (t 0) a ∧ c r b = c (t 0) b) :
    ((Finset.range N).filter fun i => ∃ r ∈ sixGoalInsideOneViewRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)).card ≤ 196299 := by
  have mn : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := fun i j h1 => by
    induction j, h1 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j h1 ih => exact fun h2 => (ih (by omega)).trans (hE j (by omega)).1
  set R := sixGoalInsideViewResets c a b (t 0) (t N) with hR
  have key : ∀ k, k ≤ N → ((Finset.range k).filter fun i => ∃ r ∈ sixGoalInsideOneViewRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1)).card + sixGoalInsideViewOf c a b (t k) ≤ 19 + 20 * (R.filter fun r => r < t k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      have := sixGoalInsideView_ofLe c a b (t 0)
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]; omega
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have h0 := sixGoalInsideView_ofLe c a b (t (k + 1))
      have tk := mn k (k + 1) (by omega) hk
      have sub : (R.filter fun r => r < t k) ⊆ R.filter fun r => r < t (k + 1) := fun r h => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2.trans_le tk⟩
      have s1 := Finset.card_le_card sub
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases ex : ∃ r ∈ R, t k ≤ r ∧ r < t (k + 1)
      · obtain ⟨r, r0, r1, r2⟩ := ex
        have s2 := Finset.card_lt_card (⟨sub, fun h => absurd (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨r0, r2⟩))).2 (not_lt.2 r1)⟩ : (R.filter fun r => r < t k) ⊂ R.filter fun r => r < t (k + 1))
        have s3 := Finset.card_insert_le k ((Finset.range k).filter fun i => ∃ r ∈ sixGoalInsideOneViewRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1))
        split_ifs <;> omega
      · push Not at ex
        obtain ⟨w1, w2⟩ := sixGoalInsideView_epoch hχ hr four (hE k (by omega)) (mn 0 k (Nat.zero_le _) (by omega)) (mn (k + 1) N hk le_rfl) H rest fun r h1 h2 h3 => absurd (ex r h3 h1) (not_le.2 h2)
        split_ifs with hv
        · have := w2 hv
          have s3 := Finset.card_insert_le k ((Finset.range k).filter fun i => ∃ r ∈ sixGoalInsideOneViewRounds c a b (t 0) (t N), t i ≤ r ∧ r < t (i + 1))
          omega
        · omega
  have h1 := key N le_rfl
  have h2 := sixGoalInsideView_resetsLe hχ hr four H rest (mn 0 N (Nat.zero_le _) le_rfl)
  have h3 : (R.filter fun r => r < t N).card ≤ R.card := Finset.card_filter_le _ _
  rw [← hR] at h2
  omega

/-- **With the ends at rest there are at most 5681074148 epochs in a row without `Goal3`**, from any start, for every choice and all colours. -/
theorem sixGoalInsideView_all (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (rest : ∀ r, t 0 ≤ r → r ≤ t N → c r a = c (t 0) a ∧ c r b = c (t 0) b) (hG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) : N ≤ 5681074148 := by
  have h1 := sixGoalInsideOne_viewAccount hχ hr four hE H rest hG
  have h2 := sixGoalInsideView_epochs hχ hr four hE H rest
  omega

/-- **Within 5681074149 epochs from level ends above all others comes `Goal3` or an end is at another place.** -/
theorem sixGoalInsideView_goalOrMove (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hE : ∀ i, i < 5681074149 → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b) :
    ∃ r, t 0 ≤ r ∧ r ≤ t 5681074149 ∧ (Goal3 n m col (c r) ∨ c r a ≠ c (t 0) a ∨ c r b ≠ c (t 0) b) := by
  by_contra h
  push Not at h
  have := sixGoalInsideView_all hχ hr four hE H (fun r h1 h2 => (h r h1 h2).2) fun r h1 h2 => (h r h1 h2.le).1
  omega

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalInsideView
