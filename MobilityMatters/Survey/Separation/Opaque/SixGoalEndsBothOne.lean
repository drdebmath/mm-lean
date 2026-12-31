module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared

/-!
# Six robots with the same two ends: a late way out of both ends is the last one, also if all four robots between them are in one column after it

Hub task #8015 (continues #7992, `Opaque/SixGoalEndsBothShared.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out belong to Lemma 3, pp. 18-19).  No survey row is booked.

**SOLVED, for every choice**: BOTH ends move in a late way out, and right after it the four robots between them are all in ONE column (`SixGoalEndsBothSharedOne`).  Then nobody leaves the disc any more, the ends rest, and `Goal3` comes (`_one`).
With #7992 this gives `Goal3` after ONE late way out of both ends, wherever the four robots are after it (`_goal`).  So nothing is left of the late ways out of BOTH ends, as long as the `Pair` stays: in a run without `Goal3` only ONE end moves in each of them (`_left`).
**OPEN**: the residual `SixGoalEndsMovingSharedLeft` of one end, and whether the `Pair` can stay for ever at all.  The residual lies in the old one, `SixGoalEndsBothSharedLeft` (`_smaller`), and strictly (`_occurs`); what is taken out leads to `Goal3` (`_one`).

Two kinds of statements are kept apart.  `_one`, `_goal`, `_left`, `_three` ASSUME that the two ends are a `Pair` in all later rounds (a hypothesis on the whole run).  `_occurs` gives a run with a round as in `_one`; it is about that ONE round and does not claim that the `Pair` stays for ever.

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  "Near": `SixGoalEndsEpochsNear`.  "Low landing": `SixGoalEndsReturnLow`.
"Blind": sees neither end.  "Loose": strictly inside the disc (`SixGoalReturnsLoose`).  "Short step": `SixGoalInsideNear`; "long step": `SixGoalInsideMovesLong`.  `D` is the number of columns of the four robots, `C` the number of them on the circle.  `d` is the largest depth right after the way out, `w` a third of the distance of the ends after it.
"A round" is `SixGoalEveryStartRound`, "a clean round" `SixGoalInsideMovesClean`.  "The state" is `SixGoalEndsBothMoveAt (18/85 w) w w`: among others, all four are in the disc and in the middle third.

## Status

Every theorem about a run has the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous schedule); those about one round get the first from it.  They are not repeated.  "Four": four robots between the ends.  "A loose robot": some robot is loose.  `Short` and `Late` are `SixGoalEndsBothOneShort`, `SixGoalEndsBothOneLate`.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after ONE late way out of BOTH ends after which all four are in one column** | `sixGoalEndsBothOne_one` | PROVED for six robots.  Hypotheses: `Pair (-1)` with the same `a`, `b` in every round from `s` on; all four near before round `s`; both ends move in it; all four are in one column after it.  Nothing is asked about low landings |
| **`Goal3` after ONE late way out of BOTH ends** | `sixGoalEndsBothOne_goal` | PROVED for six robots.  Hypotheses: the same `Pair` in every round from `s` on; all four near before round `s`; no low landing in round `s`; both ends move in it |
| what every late way out looks like without `Goal3`: `SixGoalEndsMovingSharedLeft` | `sixGoalEndsBothOne_left` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; never `Goal3` from `T` on |
| `Goal3` from round `T` on | `sixGoalEndsBothOne_three` | PROVED for six robots.  Hypotheses: the same `Pair` from `T` on; always at least three of the four in the disc; from `T` on no round is in `SixGoalEndsMovingSharedLeft` |
| the new residual lies in the old one | `sixGoalEndsBothOne_smaller` | PROVED for six robots.  Hypothesis: `SixGoalEndsMovingSharedLeft` |
| it is strictly smaller | `sixGoalEndsBothOne_occurs` (with `_cfg`) | PROVED for every choice, an example: one colour, a fair run, the first round, in the old residual and not in the new one.  All hypotheses of `_one` and `_goal` on this round hold in it, and `Goal3` holds neither before nor after it.  That the `Pair` stays for ever is NOT claimed |
| **all in one column after a round: all were in one column before it** | `sixGoalEndsBothOne_before` | PROVED.  `Chooser χ`, distinct robots, `Pair (-1)` before the round, signs `1` or `-1`, at most four between the ends, one of them outside the disc before the round, one column after it |
| **and nobody between the ends moves** | `sixGoalEndsBothOne_rests` | PROVED.  `Chooser χ`, distinct robots, `Pair (-1)` before the round, signs, a robot between the ends outside the disc, one column before and after the round |
| both, for a way out in a run | `sixGoalEndsBothOne_still` | PROVED.  Four; `Pair (-1)` before and after the round; an end moves; one column after it |
| the state after the way out | `sixGoalEndsBothOne_begin` | PROVED.  Four; the hypotheses of `_one`, the `Pair` only before and after round `s` |
| **nobody leaves the disc, round after round** | `sixGoalEndsBothOne_stay`, `SixGoalEndsBothOneState.disc` | PROVED.  `_stay`: four; `SixGoalEndsBothOneState` in round `u`; `Pair (-1)` and not `Goal3` in all rounds from `u` on.  `.disc`: `SixGoalEndsBothOneState` |
| a robot that sees an end steps short, or it and all it sees between the ends are on the circle | `sixGoalEndsBothOne_kind` | PROVED.  `Chooser χ`, distinct robots, `Pair o`, signs; the robot is between the ends and sees one of them |
| the robot that hides an outside robot from an outermost one is strictly between them and steps short | `sixGoalEndsBothOne_half` | PROVED.  `Chooser χ`, distinct robots, `Pair o`, signs; the outermost robot is on the circle, and so is all it sees between the ends; a robot between the ends is outside the disc |
| in one column all see both ends | `sixGoalEndsBothOne_sees` | PROVED.  Distinct robots, `Pair (-1)`, one column |
| **how far an end goes out that sees all four** | `sixGoalEndsBothOne_reach` | PROVED.  Distinct robots, `Pair o` before the round, signs, four, the end sees all of them and goes out |
| the same for the rule | `sixGoalEndsBothOne_rule` | PROVED.  A colour exists, `Pair o`, distinct robots, the terminal test of the end on its side, four, the end sees all of them, the rule sends it out |
| in one column: the landings, the depths, the round is clean, the next state | `SixGoalEndsBothOneSingle.land`, `.deep`, `.clean`, `.next` | PROVED.  `SixGoalEndsBothOneSingle`, a round, a loose robot, four; `.clean`, `.next` also distinct robots after the round; `.land`: the robot moves; `.deep`: it is not on the circle after the round |
| from an outer third to the state of #7992 | `sixGoalEndsBothOne_shared` | PROVED.  `Pair (-1)`, `0 < W`, ends at least `9 W` apart, all in the disc, no robot of the circle on a blind place (`FiveSingleBlindRat`), all at least `3 W` from the column of each end, no two further apart than `W`, loose ones at depth at most `3/2 W`, not all in one column |
| in the middle third: one round | `SixGoalEndsBothOneMid.next` | PROVED.  `SixGoalEndsBothOneMid`, a round, distinct robots after it, a loose robot, four |
| no two robots further apart than `w`; the first columns of a leftmost and a rightmost robot differ; the largest bound | `sixGoalEndsBothOne_width`, `SixGoalEndsBothOneShort.spread`, `.top` | PROVED.  `_width`: the state, ends `3 w` apart.  `.spread`: `Short`.  `.top`: `Short`, `0 < w`, the robot is loose |
| two level robots on both sides of a third one are not deeper than at first | `SixGoalEndsBothOneShort.level` | PROVED.  `Short`, the state, four; one of the two is loose (if the third one is on the circle the bound is `w/3` larger) |
| before a long step: a blind robot; the landings; nobody leaves the disc | `SixGoalEndsBothOneShort.blind`, `.land`, `.stays` | PROVED.  `Short`, the state, a round, four; `.land`, `.stays` also a loose robot; `.blind`: the robot is blind and moves; `.land`: it moves |
| before a long step all four are loose | `SixGoalEndsBothOneShort.longLoose` | PROVED.  `Short`, the state, a clean round, a long step of a blind robot |
| the bounds go on for a round | `SixGoalEndsBothOneShort.next`, `.enter`, `SixGoalEndsBothOneLate.next` | PROVED.  The state, a clean round; `.next` of `Short`: `Short`, all steps short; `.enter`: `Short`, a step that is not short; `.next` of `Late`: `Late`, `SixGoalInsideMovesDead` |
| after a long step: the landings; nobody leaves the disc; the largest bound | `SixGoalEndsBothOneLate.land`, `.stays`, `.top` | PROVED.  `.land`, `.stays`: `Late`, the state, a round, a loose robot, four, `SixGoalInsideMovesDead`; `.land`: the robot moves and does not land on the circle.  `.top`: `Late`, `0 < w` |
| a ray through two robots of the circle; one robot of the circle in a column; who is between two low robots; numbers | `sixGoalEndsBothOne_beyondReal`, `_twice`, `_betweenLow`, `_eMono`, `_eTop`, `_eZero`, `_eNonneg`, `_eHalf`, `_eTwo`, `_eMate`, `_lMono`, `_lTop`, `_lHalf`, `_lMate` | PROVED.  Hypotheses as in the statements |
| the shapes | `SixGoalEndsBothOneSingle`, `Short`, `Late`, `Mid`, `State`, `sixGoalEndsBothOneE`, `L`, `Cfg` | DEFINED |

## The proof

* **One column before the way out.**  Before it some robot is outside the disc.  A short step keeps columns apart.  Leftmost and rightmost robots see an end, so such a robot steps short, or it and all that it sees are on the circle.  In the second case the robot that hides the outside robot from it is strictly between them and steps short.  So two columns do not become one.
  In one column each robot sees both ends, and with a robot outside nobody between the ends moves.
* **A wide disc.**  So each end saw all four.  It goes out by at least six times the old distance plus `6 d`, where `d` is the largest depth.  Being near gives `d ≤ 5/4` of the old distance.  So the ends are at least `20 d` apart now, and the column is at least `4 d` from each.
* **One column.**  As long as they are in one column no depth passes `d`, and `4/3 d` right after the round in which they part.
* **An outer third.**  If the column was in an outer third then, all steps go towards the middle and are at most a third of the distance `t` to the near end.  So the state of `SixGoalEndsBothShared.lean` holds with `W = t/3`, and that file does the rest.
* **The middle third.**  All stay in it for ever, so no two are further apart than `w`.  With `η = 4/3 d ≤ w/5` all depths are at most `η + w` before a long step, and at most `η + 7/6 w` after it.  Both are less than `7/5 w`, and a place of the circle over the middle third is at depth at least `√2 w`.  So nobody leaves the disc.
  The depths are counted by `D` and `C` as in `SixGoalEndsBothShared.lean`, with a constant width in place of the growing one.
* **The end.**  All in the disc: the ends rest.  But without `Goal3` an end moves again and again (`sixGoalEndsReturn_busy`).

Taken over with small changes, and candidates for a cleanup: `_rule`, `_reach` from `sixGoalEndsLate_rule`, `_five` (`SixGoalEndsLate.lean`; four robots in sight in place of two), and the proofs about `Short` and `Late` from those of `SixGoalEndsBothSharedShort`, `SixGoalEndsBothSharedLate`.

## What is not covered

* **The residual of one end**, `SixGoalEndsMovingSharedLeft` (`SixGoalEndsMovingShared.lean`): three or four robots in the outermost column next to the only end that moved, or a growth factor below 64/9.  Neither excluded nor shown to happen for ever.
* **Whether a run exists in which the `Pair` stays for ever** (the second item of the task).  Neither such a run nor a proof that there is none is given; it is a hypothesis of `_one`, `_goal`, `_left`, `_three`.
* Rounds with a low landing: `_goal` asks that the round of the way out has none (`_one` does not).  Whether low landings can come for ever is open.
* Runs in which less than three of the four are in the disc again and again (for `_left` and `_three`).
* A bound on the number of epochs until `Goal3`.
* Ways in, changing ends, and starts without a `Pair`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Other numbers of robots: `_one`, `_goal`, `_left`, `_three` are for six.
* The algorithm as printed.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothOne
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
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothShared

noncomputable section

open Classical

/-! ## One column after the round: one column before it, and nobody between the ends moves -/

section Before

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f i j u v w x y z : Fin n}

/-- `I` and `Z` are on the circle, `Z` between `I` and `U`: every place beyond `Z` on this ray is outside the disc. -/
theorem sixGoalEndsBothOne_beyondReal {A B I Z U X : P} {t r : ℝ} (lev : A 1 = B 1) (cI : OnCirc A B I) (cZ : OnCirc A B Z) (t0 : 0 < t) (t1 : t < 1) (r0 : 0 < r) (ne : U 0 ≠ I 0)
    (z0 : Z 0 = I 0 + t * (U 0 - I 0)) (z1 : Z 1 = I 1 + t * (U 1 - I 1)) (x0 : X 0 = Z 0 + r * (U 0 - Z 0)) (x1 : X 1 = Z 1 + r * (U 1 - Z 1)) : ¬ InDisc A B X := fun h => by
  rw [sixGoalInside_circIff lev] at cI cZ
  rw [sixGoalInside_discIff lev] at h
  have al : 0 < (U 0 - I 0) ^ 2 + (U 1 - I 1) ^ 2 := by have := sq_pos_of_ne_zero (sub_ne_zero.2 ne); positivity
  have be : (U 0 - I 0) * (2 * I 0 - A 0 - B 0) + 2 * (U 1 - I 1) * (I 1 - A 1) + ((U 0 - I 0) ^ 2 + (U 1 - I 1) ^ 2) * t = 0 := by
    rw [z0, z1] at cZ
    have : t * ((U 0 - I 0) * (2 * I 0 - A 0 - B 0) + 2 * (U 1 - I 1) * (I 1 - A 1) + ((U 0 - I 0) ^ 2 + (U 1 - I 1) ^ 2) * t) = 0 := by linear_combination cZ - cI
    exact (mul_eq_zero.1 this).resolve_left t0.ne'
  have e : (X 0 - A 0) * (X 0 - B 0) + (X 1 - A 1) ^ 2 = ((U 0 - I 0) ^ 2 + (U 1 - I 1) ^ 2) * ((t + r * (1 - t)) * (r * (1 - t))) := by
    rw [x0, x1, z0, z1]
    linear_combination cI + (t + r * (1 - t)) * be
  have g : 0 < r * (1 - t) := mul_pos r0 (by linarith)
  have := mul_pos al (mul_pos (show 0 < t + r * (1 - t) by linarith) g)
  linarith

/-- Two robots of the circle in one column are one robot. -/
theorem sixGoalEndsBothOne_twice (hp : Function.Injective p) (H : Pair o p e f) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (cv : OnCirc (p e) (p f) (p v)) (cw : OnCirc (p e) (p f) (p w)) (same : p v 0 = p w 0) : v = w := by
  rw [sixGoalInside_circIff H.lev.symm] at cv cw
  rw [same] at cv
  have : (p v 1 - p w 1) * ((p v 1 - p e 1) + (p w 1 - p e 1)) = 0 := by linear_combination cv - cw
  have l1 := H.low v hv.1 hv.2
  have l2 := H.low w hw.1 hw.2
  exact hp (P_ext same (by linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]))

/-- Who is on the way between two robots that are lower than the ends is between the ends. -/
theorem sixGoalEndsBothOne_betweenLow (H : Pair o p e f) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (B : StageInside.Between p v z w) : z ≠ e ∧ z ≠ f := by
  obtain ⟨t, t0, t1, -, e1⟩ := B
  have l1 := H.low v hv.1 hv.2
  have l2 := H.low w hw.1 hw.2
  have : p z 1 < p e 1 := by rw [e1]; nlinarith [mul_pos t0 (sub_pos.2 l2), mul_pos (sub_pos.2 t1) (sub_pos.2 l1)]
  exact ⟨fun h => by rw [h] at this; exact lt_irrefl _ this, fun h => by rw [h, H.lev] at this; exact lt_irrefl _ this⟩

/-- **A robot that sees an end** makes a short step, or it is on the circle and so is all that it sees between the ends. -/
theorem sixGoalEndsBothOne_kind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ≠ e ∧ j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f) :
    SixGoalInsideNear p j (step5 χ n m col τ s p j) ∨ (OnCirc (p e) (p f) (p j) ∧ ∀ k, k ≠ e → k ≠ f → k ≠ j → SeesOpaque p j k → OnCirc (p e) (p f) (p k)) := by
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl (Or.inl hm)
  rcases sixGoalUnseen_kind hχ hp H hs hj.1 hj.2 so hm with ⟨-, -, M⟩ | ⟨h1, h2, -⟩
  · exact Or.inl (Or.inr M.short)
  · exact Or.inr ⟨h1, h2⟩

/-- **An outermost robot `i` on the circle that sees only robots of the circle, with a robot `u` outside**: the robot that hides `u` from `i` is in a column strictly between theirs, and it makes a short step. -/
theorem sixGoalEndsBothOne_half (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (hi : i ≠ e ∧ i ≠ f) (top : ∀ v, v ≠ e → v ≠ f → o * p v 0 ≤ o * p i 0)
    (ci : OnCirc (p e) (p f) (p i)) (all : ∀ k, k ≠ e → k ≠ f → k ≠ i → SeesOpaque p i k → OnCirc (p e) (p f) (p k)) (hu : u ≠ e ∧ u ≠ f) (out : ¬ InDisc (p e) (p f) (p u)) :
    ∃ z, (z ≠ e ∧ z ≠ f) ∧ o * p u 0 < o * p z 0 ∧ o * p z 0 < o * p i 0 ∧ SixGoalInsideNear p z (step5 χ n m col τ s p z) := by
  have iu : i ≠ u := fun h => out (h ▸ le_of_eq ci)
  have ns : ¬ SeesOpaque p i u := fun h => out (le_of_eq (all u hu.1 hu.2 iu.symm h))
  obtain ⟨z, zi, zu, B, sz⟩ := StageInside.nearest hp ns
  have hz := sixGoalEndsBothOne_betweenLow H hi hu B
  have cz := all z hz.1 hz.2 zi sz
  obtain ⟨t, t0, t1, e0, e1⟩ := B
  have ne : p u 0 ≠ p i 0 := fun h => zi (sixGoalEndsBothOne_twice hp H hz hi cz ci (by rw [e0, h]; ring))
  have o0 : o * p u 0 < o * p i 0 := lt_of_le_of_ne (top u hu.1 hu.2) fun h => ne (mul_left_cancel₀ (by rcases H.ho with h | h <;> rw [h] <;> norm_num) h)
  have ez : o * p z 0 = o * p i 0 + t * (o * p u 0 - o * p i 0) := by rw [e0]; ring
  -- nobody is strictly inside
  have no : ∀ l, ¬ SixGoalReturnsLoose p e f l := fun l hl => by
    have il : i ≠ l := fun h => hl.2.2 (h ▸ ci)
    by_cases h : SeesOpaque p i l
    · exact hl.2.2 (all l hl.1.1 hl.1.2 il.symm h)
    obtain ⟨w, wi, -, B, sw⟩ := StageInside.nearest hp h
    have lw := sixGoalReturns_between hp H (le_of_eq ci) hl.2.1 il B
    exact lw.2.2 (all w lw.1.1 lw.1.2 wi sw)
  have se : SeesOpaque p z e := by
    by_contra h
    obtain ⟨w, -, -, B, -⟩ := StageInside.nearest hp h
    exact no w (sixGoalReturns_between hp H (le_of_eq cz) (le_of_eq (circ_ends H.lev.symm).1) hz.1 B)
  refine ⟨z, hz, by rw [ez]; nlinarith, by rw [ez]; nlinarith, ?_⟩
  refine (sixGoalEndsBothOne_kind hχ hp H hs hz (Or.inl se)).resolve_right fun ⟨_, h⟩ => ?_
  by_cases su : SeesOpaque p z u
  · exact out (le_of_eq (h u hu.1 hu.2 zu.symm su))
  obtain ⟨w, wz, -, B, sw⟩ := StageInside.nearest hp su
  have hw := sixGoalEndsBothOne_betweenLow H hz hu B
  obtain ⟨r, r0, -, w0, w1⟩ := B
  exact sixGoalEndsBothOne_beyondReal H.lev.symm ci cz t0 t1 r0 ne e0 e1 w0 w1 (le_of_eq (h w hw.1 hw.2 wz sw))

/-- **All in one column after a round, and somebody outside the disc before it: all were in one column before it.** -/
theorem sixGoalEndsBothOne_before (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (four : (fiveQuietInner a b).card ≤ 4) (hu : u ≠ a ∧ u ≠ b) (out : ¬ InDisc (p a) (p b) (p u))
    (I : SixGoalEndsBothSharedOne (step5 χ n m col τ s p) a b) : SixGoalEndsBothSharedOne p a b := by
  by_contra no
  have H' := fiveSettledRun_right H
  have iu := fiveQuiet_inner.2 hu
  obtain ⟨i, hi, oi⟩ := (fiveQuietInner a b).exists_min_image (fun v => p v 0) ⟨u, iu⟩
  obtain ⟨j, hj, oj⟩ := (fiveQuietInner a b).exists_max_image (fun v => p v 0) ⟨u, iu⟩
  simp only at oi oj
  have ij : p i 0 < p j 0 := by
    by_contra h
    exact no fun v hv w hw => by linarith [oi v hv, oi w hw, oj v hv, oj w hw]
  have ci := fiveQuiet_inner.1 hi
  have cj := fiveQuiet_inner.1 hj
  have ti : ∀ v, v ≠ a → v ≠ b → -1 * p v 0 ≤ -1 * p i 0 := fun v h1 h2 => by linarith [oi v (fiveQuiet_inner.2 ⟨h1, h2⟩)]
  have tj : ∀ v, v ≠ b → v ≠ a → 1 * p v 0 ≤ 1 * p j 0 := fun v h1 h2 => by linarith [oj v (fiveQuiet_inner.2 ⟨h2, h1⟩)]
  have out' : ¬ InDisc (p b) (p a) (p u) := fun h => out ((fiveQuiet_disc_swap H.lev.symm).2 h)
  have ap : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → SixGoalInsideNear p v (step5 χ n m col τ s p v) → SixGoalInsideNear p w (step5 χ n m col τ s p w) → p v 0 < p w 0 → False := fun {v w} hv hw nv nw h =>
    sixGoalEndsBothMove_apart nv nw h.ne (I v hv w hw)
  have ki := sixGoalEndsBothOne_kind (m := m) (col := col) (τ := τ) hχ hp H hs ci (Or.inl (sixGoalEndsShared_sees hp H ci ti))
  have kj := sixGoalEndsBothOne_kind (m := m) (col := col) (τ := τ) hχ hp H' hs cj.symm (Or.inl (sixGoalEndsShared_sees hp H' cj.symm tj))
  rcases ki with ni | ⟨c1, c2⟩ <;> rcases kj with nj | ⟨d1, d2⟩
  · exact ap hi hj ni nj ij
  · obtain ⟨z, hz, z1, z2, nz⟩ := sixGoalEndsBothOne_half (m := m) (col := col) (τ := τ) hχ hp H' hs cj.symm tj d1 d2 hu.symm out'
    exact ap hi (fiveQuiet_inner.2 hz.symm) ni nz (by linarith [oi u iu])
  · obtain ⟨z, hz, z1, z2, nz⟩ := sixGoalEndsBothOne_half (m := m) (col := col) (τ := τ) hχ hp H hs ci ti c1 c2 hu out
    exact ap (fiveQuiet_inner.2 hz) hj nz nj (by linarith [oj u iu])
  · obtain ⟨z, hz, z1, z2, -⟩ := sixGoalEndsBothOne_half (m := m) (col := col) (τ := τ) hχ hp H' hs cj.symm tj d1 d2 hu.symm out'
    obtain ⟨y, hy, y1, y2, -⟩ := sixGoalEndsBothOne_half (m := m) (col := col) (τ := τ) hχ hp H hs ci ti c1 c2 hu out
    have ne : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
    exact sixGoalCircle_five four hi (fiveQuiet_inner.2 hy) iu (fiveQuiet_inner.2 hz.symm) hj (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne ij) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith))

/-- In one column every robot between the ends sees both ends. -/
theorem sixGoalEndsBothOne_sees (hp : Function.Injective p) (H : Pair (-1) p a b) (I : SixGoalEndsBothSharedOne p a b) (hx : x ≠ a ∧ x ≠ b) : SeesOpaque p x a ∧ SeesOpaque p x b :=
  ⟨sixGoalEndsShared_sees hp H hx fun v h1 h2 => by rw [I v (fiveQuiet_inner.2 ⟨h1, h2⟩) x (fiveQuiet_inner.2 hx)],
    sixGoalEndsShared_sees hp (fiveSettledRun_right H) hx.symm fun v h1 h2 => by rw [I v (fiveQuiet_inner.2 ⟨h2, h1⟩) x (fiveQuiet_inner.2 hx)]⟩

/-- **One column before and after the round, somebody outside: nobody between the ends moves.** -/
theorem sixGoalEndsBothOne_rests (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hu : u ≠ a ∧ u ≠ b) (out : ¬ InDisc (p a) (p b) (p u))
    (I : SixGoalEndsBothSharedOne p a b) (I' : SixGoalEndsBothSharedOne (step5 χ n m col τ s p) a b) (hx : x ≠ a ∧ x ≠ b) : step5 χ n m col τ s p x = p x := by
  have iu := fiveQuiet_inner.2 hu
  have ru : step5 χ n m col τ s p u = p u := by
    by_contra hm
    rcases sixGoalUnseen_kind hχ hp H hs hu.1 hu.2 (Or.inl (sixGoalEndsBothOne_sees hp H I hu).1) hm with ⟨-, -, M⟩ | ⟨h, -⟩
    · exact out M.disc
    · exact out (le_of_eq h)
  by_contra hm
  have ix := fiveQuiet_inner.2 hx
  rcases sixGoalUnseen_kind hχ hp H hs hx.1 hx.2 (Or.inl (sixGoalEndsBothOne_sees hp H I hx).1) hm with ⟨-, -, M⟩ | ⟨h, all, -⟩
  · exact M.ne (by rw [I' x ix u iu, ru, I u iu x ix])
  have xu : x ≠ u := fun e => out (e ▸ le_of_eq h)
  by_cases su : SeesOpaque p x u
  · exact out (le_of_eq (all u hu.1 hu.2 xu.symm su))
  obtain ⟨w, wx, -, B, sw⟩ := StageInside.nearest hp su
  have hw := sixGoalEndsBothOne_betweenLow H hx hu B
  exact wx (sixGoalEndsBothOne_twice hp H hw hx (all w hw.1 hw.2 wx sw) h (I w (fiveQuiet_inner.2 hw) x ix))

end Before

/-! ## How far an end goes that sees all four -/

section Far

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {o : ℝ} {e f v : Fin n}

/-- **An end that goes out and sees all four robots between the ends** goes out by at least six times the width and the depth of what it sees.  In the frame of the end. -/
theorem sixGoalEndsBothOne_rule (hm : 0 < m) (H : Pair o q e f) (hq : Function.Injective q)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨ (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (four : (fiveQuietInner e f).card = 4) (all : ∀ v, v ≠ e → v ≠ f → SeesOpaque q e v) (hv : v ≠ e ∧ v ≠ f) (out : o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) :
    7 * (o * q e 0 - o * q f 0) + 6 * (q e 1 - q v 1) ≤ o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 - o * q f 0 := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have hvS : q v ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨v, hv.1, all v hv.1 hv.2, rfl⟩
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
  have big : (|q e 0 - q f 0| + (q e 1 - q v 1)) * 6 ≤ ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) := by
    have h1 := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
    have h2 := Finset.mem_insert_of_mem (b := q e) hfS
    have h3 : 6 ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by
      have sub : (insert e (insert f (fiveQuietInner e f))).image q ⊆ insert (q e) ((globalView col q e).image Prod.fst) := by
        intro y hy
        simp only [Finset.mem_image, Finset.mem_insert] at hy
        obtain ⟨j, rfl | rfl | hj, rfl⟩ := hy
        · exact h1
        · exact h2
        · obtain ⟨j1, j2⟩ := fiveQuiet_inner.1 hj
          exact Finset.mem_insert_of_mem (mem_vis.2 ⟨j, j1, all j j1 j2, rfl⟩)
      have := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ hq, Finset.card_insert_of_notMem (by simp [H.ne.symm, fiveQuiet_inner]), Finset.card_insert_of_notMem (by simp [fiveQuiet_inner]), four] at this
      omega
    have h3' : (6 : ℝ) ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by exact_mod_cast h3
    have l1 := Distinct.lowOf_le h1 fun y : P => y 0
    have l2 := Distinct.le_highOf h1 fun y : P => y 0
    have l3 := Distinct.lowOf_le h2 fun y : P => y 0
    have l4 := Distinct.le_highOf h2 fun y : P => y 0
    have l5 := Distinct.lowOf_le (Finset.mem_insert_of_mem (b := q e) hvS) fun y : P => y 1
    have l6 := Distinct.le_highOf h1 fun y : P => y 1
    have h4 : |q e 0 - q f 0| + (q e 1 - q v 1) ≤ span (insert (q e) ((globalView col q e).image Prod.fst)) := by
      unfold span; simp only at l1 l2 l3 l4 l5 l6; rcases abs_cases (q e 0 - q f 0) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    have := H.low v hv.1 hv.2
    nlinarith [abs_nonneg (q e 0 - q f 0)]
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
      have h7 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 ≤ q e 0 - 6 * (q f 0 - q e 0 + (q e 1 - q v 1)) := by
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
      have h7 : q e 0 + 6 * (q e 0 - q f 0 + (q e 1 - q v 1)) ≤ farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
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
/-- The same for a round. -/
theorem sixGoalEndsBothOne_reach {τ : Set (Fin n)} {s : Fin n → ℝ} (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (four : (fiveQuietInner e f).card = 4) (all : ∀ v, v ≠ e → v ≠ f → SeesOpaque p e v) (hv : v ≠ e ∧ v ≠ f)
    (out : o * p e 0 < o * step5 χ n m col τ s p e 0) : 7 * (o * p e 0 - o * p f 0) + 6 * (p e 1 - p v 1) ≤ o * step5 χ n m col τ s p e 0 - o * p f 0 := by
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
  have h2 := sixGoalEndsBothOne_rule (col := col) (col e).pos G hq hT four (fun v h1 h2 => (sees_flip (hs e) p e v).2 (all v h1 h2)) hv
  rw [e1, e3] at out ⊢
  simp only [flip_zero', flip_one', e2] at h2
  exact h2 out

end Far

/-! ## The column in the middle third: while no long step was made -/

section Short

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {w η : ℝ} {a b g k l u v x y z : Fin n} {D C : ℕ}

/-- How much deeper than at first a robot strictly inside can be with `D` columns and `C` robots on the circle, in units of a third of the distance of the ends, before a long step. -/
def sixGoalEndsBothOneE (D C : ℕ) : ℝ := if D ≤ 2 then 0 else if C = 0 then 1 / 2 else if D = 3 then 2 / 3 else 1

theorem sixGoalEndsBothOne_eMono {D' C' : ℕ} (h : D ≤ D') (h' : C ≤ C') : sixGoalEndsBothOneE D C ≤ sixGoalEndsBothOneE D' C' := by
  unfold sixGoalEndsBothOneE
  split_ifs <;> first | omega | norm_num

theorem sixGoalEndsBothOne_eTop : sixGoalEndsBothOneE D C ≤ 1 := by
  unfold sixGoalEndsBothOneE
  split_ifs <;> norm_num

theorem sixGoalEndsBothOne_eZero : sixGoalEndsBothOneE D 0 ≤ 1 / 2 := by
  unfold sixGoalEndsBothOneE
  split_ifs <;> first | omega | norm_num

theorem sixGoalEndsBothOne_eNonneg : 0 ≤ sixGoalEndsBothOneE D C := by
  unfold sixGoalEndsBothOneE
  split_ifs <;> norm_num

theorem sixGoalEndsBothOne_eHalf (h : 3 ≤ D) : 1 / 2 ≤ sixGoalEndsBothOneE D C := by
  unfold sixGoalEndsBothOneE
  split_ifs <;> first | omega | norm_num

theorem sixGoalEndsBothOne_eTwo (h : 3 ≤ D) (h' : 1 ≤ C) : 2 / 3 ≤ sixGoalEndsBothOneE D C := by
  unfold sixGoalEndsBothOneE
  split_ifs <;> first | omega | norm_num

theorem sixGoalEndsBothOne_eMate (h : 2 ≤ D) (h' : D ≤ 3) (hC : 1 ≤ C) : sixGoalEndsBothOneE D C + 1 / 3 ≤ sixGoalEndsBothOneE (D + 1) C := by
  unfold sixGoalEndsBothOneE
  split_ifs <;> first | omega | norm_num

/-- **The state of the four robots in the middle third before a long step**: `w` is a third of the distance of the ends, `η` bounds the first depths; different first columns keep their order, and they are not all one; a loose outermost robot is deeper than at first only by the robots of the circle of its first column;
and all loose robots are bounded by `sixGoalEndsBothOneE`. -/
structure SixGoalEndsBothOneShort (w η : ℝ) (p0 p : Config n) (a b : Fin n) : Prop where
  len : p b 0 - p a 0 = 3 * w
  small : 5 * η ≤ w
  ord : ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, p0 v 0 < p0 w 0 → p v 0 < p w 0
  two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, p0 v 0 < p0 w 0
  outer : ∀ v, SixGoalReturnsLoose p a b v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v → p a 1 - p v 1 ≤ η + sixGoalEndsBothSharedMates p0 p a b v * (w / 3)
  low : ∀ v, SixGoalReturnsLoose p a b v → p a 1 - p v 1 ≤ η + sixGoalEndsBothOneE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * w

/-- In the middle third no two robots are further apart than a third. -/
theorem sixGoalEndsBothOne_width (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (len : p b 0 - p a 0 = 3 * w) (hv : v ≠ a ∧ v ≠ b) (hu : u ≠ a ∧ u ≠ b) : p v 0 - p u 0 ≤ w := by
  linarith [(T.side v hv.1 hv.2).2, (T.side u hu.1 hu.2).1]

/-- The first column of a leftmost robot is not that of a rightmost one. -/
theorem SixGoalEndsBothOneShort.spread (K : SixGoalEndsBothOneShort w η p0 p a b) (hv : v ∈ fiveQuietInner a b) (hu : u ∈ fiveQuietInner a b) (h : ∀ x ∈ fiveQuietInner a b, p v 0 ≤ p x 0) (h' : ∀ x ∈ fiveQuietInner a b, p x 0 ≤ p u 0) : p0 v 0 ≠ p0 u 0 := fun e => by
  have mono : ∀ {u t}, u ∈ fiveQuietInner a b → t ∈ fiveQuietInner a b → p u 0 ≤ p t 0 → p0 u 0 ≤ p0 t 0 := fun {u t} hu ht h => by
    by_contra no; exact absurd h (not_le.2 (K.ord t ht u hu (not_le.1 no)))
  obtain ⟨x, hx, y, hy, lt⟩ := K.two
  linarith [mono hv hx (h x hx), mono hy hu (h' y hy)]

theorem SixGoalEndsBothOneShort.top (K : SixGoalEndsBothOneShort w η p0 p a b) (w0 : 0 < w) (hv : SixGoalReturnsLoose p a b v) : p a 1 - p v 1 ≤ η + w := by
  have := K.low v hv
  have := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_eTop (D := sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (C := sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b))) w0.le
  linarith

/-- **Two level robots on both sides of a third one, one of them loose**: both are loose, and not deeper than at first, if the third one is not on the circle. -/
theorem SixGoalEndsBothOneShort.level (K : SixGoalEndsBothOneShort w η p0 p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hk : k ≠ a ∧ k ≠ b) (hl : l ≠ a ∧ l ≠ b) (kx : p k 0 < p x 0) (xl : p x 0 < p l 0)
    (lev : p k 1 = p l 1) (one : SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b l) : (SixGoalReturnsLoose p a b k ∧ SixGoalReturnsLoose p a b l) ∧ p a 1 - p k 1 ≤ η + (if OnCirc (p a) (p b) (p x) then 1 else 0) * (w / 3) := by
  have w0 : 0 < w := T.r0
  have sm := K.small
  have lk : SixGoalReturnsLoose p a b k ∧ SixGoalReturnsLoose p a b l := by
    rcases one with h | h
    · refine ⟨h, T.loose hl fun hC => ?_⟩
      have := T.deep hl hC; have := K.top w0 h; linarith
    · refine ⟨T.loose hk fun hC => ?_, h⟩
      have := T.deep hk hC; have := K.top w0 h; linarith
  refine ⟨lk, ?_⟩
  obtain ⟨lk, ll⟩ := lk
  have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨r, hr, rx, rk, rl, all⟩ := sixGoalInsideMoves_fourth four hx hk hl (ne0 kx).symm (ne0 xl) (ne0 (kx.trans xl))
  have ix := fiveQuiet_inner.2 hx
  have ik := fiveQuiet_inner.2 hk
  have il := fiveQuiet_inner.2 hl
  have ir := fiveQuiet_inner.2 hr
  have fin : ∀ {v}, SixGoalReturnsLoose p a b v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v → (∀ g, (g ≠ a ∧ g ≠ b) → OnCirc (p a) (p b) (p g) → p0 g 0 = p0 v 0 → p g 0 ≠ p v 0 → g = x) →
      p a 1 - p v 1 ≤ η + (if OnCirc (p a) (p b) (p x) then 1 else 0) * (w / 3) := fun {v} lv ov h => by
    refine (K.outer v lv ov).trans ?_
    have : sixGoalEndsBothSharedMates p0 p a b v ≤ if OnCirc (p a) (p b) (p x) then 1 else 0 := by
      have sub : ((fiveQuietInner a b).filter fun g => OnCirc (p a) (p b) (p g) ∧ p0 g 0 = p0 v 0 ∧ p g 0 ≠ p v 0) ⊆ if OnCirc (p a) (p b) (p x) then {x} else ∅ := fun g hg => by
        obtain ⟨h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
        have e := h g (fiveQuiet_inner.1 h0) h1 h2 h3
        rw [e] at h1; rw [ite_eq_left h1, e]; exact Finset.mem_singleton_self x
      refine (Finset.card_le_card sub).trans ?_
      split_ifs <;> simp
    have : (sixGoalEndsBothSharedMates p0 p a b v : ℝ) ≤ if OnCirc (p a) (p b) (p x) then 1 else 0 := by
      have := (Nat.cast_le (α := ℝ)).2 this
      refine this.trans (le_of_eq ?_)
      split_ifs <;> simp
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ w / 3 by linarith)
    linarith
  rcases lt_or_ge (p r 0) (p k 0) with h | h
  · have o : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p l 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    have o' : ∀ u ∈ fiveQuietInner a b, p r 0 ≤ p u 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    rw [lev]
    refine fin ll (Or.inr o) fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (e ▸ g1) lk.2.2
    · exact absurd (by rw [e]) g3
    · exact absurd (e ▸ g2) (K.spread ir il o' o)
  rcases lt_or_ge (p l 0) (p r 0) with h' | h'
  · have o : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p r 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    have o' : ∀ u ∈ fiveQuietInner a b, p k 0 ≤ p u 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
    refine fin lk (Or.inl o') fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (by rw [e]) g3
    · exact absurd (e ▸ g1) ll.2.2
    · exact absurd (e ▸ g2).symm (K.spread ik ir o' o)
  have o : ∀ u ∈ fiveQuietInner a b, p u 0 ≤ p l 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
  have o' : ∀ u ∈ fiveQuietInner a b, p k 0 ≤ p u 0 := fun u hu => by rcases all u (fiveQuiet_inner.1 hu) with rfl | rfl | rfl | rfl <;> linarith
  have sp := K.spread ik il o' o
  by_cases e0 : p0 r 0 = p0 k 0
  · rw [lev]
    refine fin ll (Or.inr o) fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (e ▸ g1) lk.2.2
    · exact absurd (by rw [e]) g3
    · rw [e, e0] at g2; exact absurd g2 sp
  · refine fin lk (Or.inl o') fun g hg g1 g2 g3 => ?_
    rcases all g hg with e | e | e | e
    · exact e
    · exact absurd (by rw [e]) g3
    · exact absurd (e ▸ g1) ll.2.2
    · exact absurd (e ▸ g2) e0

/-- **A robot that sees neither end** and moves before a long step: it is loose, at least two others are loose, and it lands between two robots and not deep. -/
theorem SixGoalEndsBothOneShort.blind (K : SixGoalEndsBothOneShort w η p0 p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (na : ¬ SeesOpaque p x a) (nb : ¬ SeesOpaque p x b) (hm : q x ≠ p x) :
    SixGoalReturnsLoose p a b x ∧ p a 1 - q x 1 ≤ η + sixGoalEndsBothOneE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * w ∧ q x 1 < p a 1 ∧
      ∃ k l, (k ≠ a ∧ k ≠ b) ∧ (l ≠ a ∧ l ≠ b) ∧ p k 0 ≤ q x 0 ∧ q x 0 ≤ p l 0 := by
  have hp := R.inj
  have H := T.H
  have w0 : 0 < w := T.r0
  have sm := K.small
  have hm' : step5 χ n m col τ s p x ≠ p x := by rw [← R.at' x]; exact hm
  obtain ⟨g, g', lg, lg', gx, gx', gg, -, -, B, B'⟩ := sixGoalReturns_blind hp H hx.1 hx.2 na nb (T.D x hx.1 hx.2)
  have one : ∀ {k l : Fin n}, (k ≠ a ∧ k ≠ b) → (l ≠ a ∧ l ≠ b) → k ≠ x → l ≠ x → k ≠ l → SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b l := fun {k l} hk hl kx lx kl => by
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    exact sixGoalCircle_five four.le (fiveQuiet_inner.2 hx) (fiveQuiet_inner.2 hk) (fiveQuiet_inner.2 hl) (fiveQuiet_inner.2 lg.1) (fiveQuiet_inner.2 lg'.1) kx.symm lx.symm gx.symm gx'.symm kl (fun h => n1 (h ▸ lg)) (fun h => n1 (h ▸ lg')) (fun h => n2 (h ▸ lg)) (fun h => n2 (h ▸ lg')) gg
  have ne0 : ∀ {v w : Fin n}, p v 0 < p w 0 → v ≠ w := fun h e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨k, hk, l, hl, k0, l0, lev, up, dn, land⟩ := sixGoalEndsNever_blind (m := m) (col := col) (τ := τ) R.ch hp R.sg H four.le (fiveQuiet_inner.2 hx) na nb hm'
  have ck := fiveQuiet_inner.1 hk
  have cl := fiveQuiet_inner.1 hl
  have kl := H.low k ck.1 ck.2
  obtain ⟨k', r', h, h', Q⟩ := sixGoalInsideMoves_blind (m := m) (col := col) (τ := τ) R.ch hp H four.le R.sg (T.D x hx.1 hx.2) hx.1 hx.2 na nb hm' (dn.trans kl)
  have c1 : p k' 0 < p x 0 := by linarith [Q.T.ck]
  have c2 : p x 0 < p r' 0 := by linarith [Q.T.cr]
  have kd := (K.level T four hx ck cl k0 l0 lev (one ck cl (ne0 k0) (ne0 l0).symm (ne0 (k0.trans l0)))).2
  have kd' := (K.level T four hx Q.ki Q.ri c1 c2 Q.T.lev (one Q.ki Q.ri Q.T.nk Q.T.nr (ne0 (c1.trans c2)))).2
  obtain ⟨-, -, xd⟩ := sixGoalEndsBothMove_overReal Q.T.lev (c1.trans c2) Q.disc
  have w1 := sixGoalEndsBothOne_width T K.len cl ck
  have w2 := sixGoalEndsBothOne_width T K.len Q.ri Q.ki
  have c3 := sixGoalEndsBothShared_colsThree hk (fiveQuiet_inner.2 hx) hl k0 l0
  -- the robot is not on the circle
  have nc : ¬ OnCirc (p a) (p b) (p x) := fun hC => by
    have dp := T.deep hx hC
    rw [ite_eq_left hC] at kd'
    linarith
  have lx := T.loose hx nc
  rw [ite_eq_right nc] at kd kd'
  rw [← R.at' x] at dn land
  refine ⟨lx, ?_, dn.trans kl, k, l, ck, cl, ?_⟩
  · rcases land with D | ⟨⟨v, hv, v0, v1⟩, Z⟩
    · obtain ⟨-, -, d⟩ := sixGoalEndsBothMove_overReal lev (k0.trans l0) D
      have := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_eHalf (C := sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) c3) w0.le
      linarith
    · by_cases C0 : sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) = 0
      · have free : ∀ {u}, (u ≠ a ∧ u ≠ b) → SixGoalReturnsLoose p a b u := fun {u} hu => T.loose hu fun hC =>
          Finset.notMem_empty u (Finset.card_eq_zero.1 C0 ▸ Finset.mem_filter.2 ⟨fiveQuiet_inner.2 hu, hC⟩)
        have vx : v ≠ x := fun e => by rw [e] at v1; exact lt_irrefl _ v1
        obtain ⟨u, ux, hu, su, u0, u1⟩ : ∃ u, u ≠ x ∧ (u ≠ a ∧ u ≠ b) ∧ SeesOpaque p x u ∧ p u 0 = p x 0 ∧ p u 1 < p x 1 := by
          by_cases sv : SeesOpaque p x v
          · exact ⟨v, vx, fiveQuiet_inner.1 hv, sv, v0, v1⟩
          obtain ⟨u, ux, -, B, su⟩ := StageInside.nearest hp sv
          have hu := sixGoalEndsBothOne_betweenLow H hx (fiveQuiet_inner.1 hv) B
          obtain ⟨t, t0, t1, e0, e1⟩ := B
          exact ⟨u, ux, hu, su, by rw [e0, v0]; ring, by rw [e1]; nlinarith⟩
        have d := Z.near u ux su u0
        rw [abs_of_neg (by linarith)] at d
        have := K.low u (free hu)
        linarith
      · have d1 := Z.deep k (ne_of_lt k0)
        have d2 := Z.deep l (ne_of_gt l0)
        rw [abs_of_neg (by linarith)] at d1
        rw [abs_of_pos (by linarith)] at d2
        have := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_eTwo (C := sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) c3 (by omega)) w0.le
        linarith
  · rcases land with D | ⟨-, Z⟩
    · obtain ⟨d1, d2, -⟩ := sixGoalEndsBothMove_overReal lev (k0.trans l0) D
      exact ⟨d1, d2⟩
    · have w1 := Z.wide k (ne_of_lt k0)
      have w2 := Z.wide l (ne_of_gt l0)
      rw [abs_of_neg (show p k 0 - p x 0 < 0 by linarith)] at w1
      rw [abs_of_pos (show 0 < p l 0 - p x 0 by linarith)] at w2
      have := le_abs_self (q x 0 - p x 0)
      have := neg_le_abs (q x 0 - p x 0)
      constructor <;> linarith

/-- **The landings of one round** before a long step was made: on the circle; or not deeper than the bound; or a sink over a robot of the circle in the same column. -/
theorem SixGoalEndsBothOneShort.land (K : SixGoalEndsBothOneShort w η p0 p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ (w ≤ q x 0 - p a 0 ∧ w ≤ p b 0 - q x 0) ∧ q x 1 < p a 1 ∧ (OnCirc (p a) (p b) (q x) ∨
      p a 1 - q x 1 ≤ η + sixGoalEndsBothOneE (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * w ∨
      ∃ u, (u ≠ a ∧ u ≠ b) ∧ u ≠ x ∧ OnCirc (p a) (p b) (p u) ∧ p u 0 = p x 0 ∧ q x 0 ≠ p x 0 ∧ p x 1 - q x 1 ≤ w / 3 ∧
        p a 1 - q x 1 ≤ η + sixGoalEndsBothOneE (sixGoalEndsBothSharedCols p (fiveQuietInner a b) + 1) (sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) * w) := by
  have w0 : 0 < w := T.r0
  have sm := K.small
  have ix := fiveQuiet_inner.2 hx
  by_cases so : SeesOpaque p x a ∨ SeesOpaque p x b
  swap
  · obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨lx, h3, h4, k, l, hk, hl, h5, h6⟩ := K.blind T R four hx na nb hm
    exact ⟨lx.2.2, ⟨by linarith [(T.side k hk.1 hk.2).1], by linarith [(T.side l hl.1 hl.2).2]⟩, h4, Or.inr (Or.inl h3)⟩
  obtain ⟨nc, -, sd, dn, ne, h⟩ := sixGoalEndsBothShared_sight T R ins hx so hm
  refine ⟨nc, sd, dn, h.imp_right ?_⟩
  have lx := T.loose hx nc
  have dx := K.low x lx
  rintro ⟨dr, ⟨u, hu, ux, u0, u1, u2⟩ | ⟨k, l, hk, hl, k1, l1, k0, l0⟩⟩
  · by_cases uc : OnCirc (p a) (p b) (p u)
    · obtain ⟨v, hv, y, hy, vy⟩ := K.two
      have vy := K.ord v hv y hy vy
      have dw : p x 1 - q x 1 ≤ w / 3 := by
        have key : ∀ r ∈ fiveQuietInner a b, p r 0 ≠ p x 0 → p x 1 - q x 1 ≤ w / 3 := fun r hr h => by
          have h1 := dr r h
          have hr := fiveQuiet_inner.1 hr
          have h2 : |p r 0 - p x 0| ≤ w := abs_le.2 ⟨by linarith [sixGoalEndsBothOne_width T K.len hx hr], sixGoalEndsBothOne_width T K.len hr hx⟩
          linarith
        by_cases h : p v 0 = p x 0
        · exact key y hy (by rw [← h]; exact vy.ne')
        · exact key v hv h
      have c3 := sixGoalEndsBothShared_colsLt four hu hx ux u0
      have c2 := sixGoalEndsBothShared_colsTwo hv hy vy.ne
      have o1 : 1 ≤ sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨fiveQuiet_inner.2 hu, uc⟩⟩
      refine Or.inr ⟨u, hu, ux, uc, u0, ne, dw, ?_⟩
      have := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_eMate c2 c3 o1) w0.le
      linarith
    · have := K.low u (T.loose hu uc)
      exact Or.inl (by linarith)
  · left
    have lk : SixGoalReturnsLoose p a b k := T.loose hk fun h => by have := T.deep hk h; have := K.top w0 lx; linarith
    obtain ⟨-, d⟩ := K.level T four hx hk hl k0 l0 (k1.trans l1.symm) (Or.inl lk)
    rw [ite_eq_right nc] at d
    have := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_eHalf (C := sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b)) (sixGoalEndsBothShared_colsThree (fiveQuiet_inner.2 hk) ix (fiveQuiet_inner.2 hl) k0 l0)) w0.le
    have wd := sixGoalEndsBothOne_width T K.len hl hk
    have d1 := dr k (ne_of_lt k0)
    have d2 := dr l (ne_of_gt l0)
    rw [abs_of_neg (by linarith)] at d1
    rw [abs_of_pos (by linarith)] at d2
    linarith

/-- **Nobody leaves the disc in this round**, and all landings are in the middle third. -/
theorem SixGoalEndsBothOneShort.stays (K : SixGoalEndsBothOneShort w η p0 p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) :
    InDisc (p a) (p b) (q x) ∧ (w ≤ q x 0 - p a 0 ∧ w ≤ p b 0 - q x 0) := by
  have w0 : 0 < w := T.r0
  have sm := K.small
  by_cases hm : q x = p x
  · rw [hm]; exact ⟨T.D x hx.1 hx.2, T.side x hx.1 hx.2⟩
  obtain ⟨-, sd, dn, h⟩ := K.land T R ins four hx hm
  refine ⟨?_, sd⟩
  have key : ∀ {D C}, p a 1 - q x 1 ≤ η + sixGoalEndsBothOneE D C * w → InDisc (p a) (p b) (q x) := fun {D C} h => by
    have := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_eTop (D := D) (C := C)) w0.le
    exact (T.shallow sd.1 sd.2 dn (by linarith)).1
  rcases h with h | h | ⟨-, -, -, -, -, -, -, h⟩
  · exact le_of_eq h
  · exact key h
  · exact key h

/-- **One round with short steps.** -/
theorem SixGoalEndsBothOneShort.next (K : SixGoalEndsBothOneShort w η p0 p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear p v (q v)) : SixGoalEndsBothOneShort w η p0 q a b := by
  have w0 : 0 < w := T.r0
  have R := Cl.R
  have rs : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → q v = p v := fun v hv h => by
    by_contra hm; exact (K.land T R Cl.ins Cl.four (fiveQuiet_inner.1 hv) hm).1 h
  have rest : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → OnCirc (p a) (p b) (q v) := fun v hv h => by rw [rs v hv h]; exact h
  have ord : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 < p w 0 → q v 0 < q w 0 := fun {v w} hv hw h => by
    have := sixGoalInside_order (Or.inl rfl) (N v hv) (N w hw) (by linarith : (1 : ℝ) * p v 0 < 1 * p w 0)
    linarith
  have sep : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 ≠ p w 0 → q v 0 ≠ q w 0 := fun {v w} hv hw h => sixGoalEndsBothMove_apart (N v hv) (N w hw) h
  obtain ⟨m1, m2, m3⟩ := sixGoalEndsBothShared_mono N rest
  obtain ⟨v1, hv1, w1, hw1, two⟩ := K.two
  have two := K.ord v1 hv1 w1 hw1 two
  have back : ∀ {v}, v ∈ fiveQuietInner a b → SixGoalEndsBothSharedOuter q (fiveQuietInner a b) v → SixGoalEndsBothSharedOuter p (fiveQuietInner a b) v := fun {v} hv h =>
    h.imp (fun h w hw => by by_contra no; exact absurd (h w hw) (not_le.2 (ord hw hv (not_le.1 no)))) fun h w hw => by by_contra no; exact absurd (h w hw) (not_le.2 (ord hv hw (not_le.1 no)))
  have same : ∀ {v w}, v ∈ fiveQuietInner a b → w ∈ fiveQuietInner a b → p v 0 = p w 0 → p0 v 0 = p0 w 0 := fun {v w} hv hw h => by
    by_contra ne
    rcases lt_or_gt_of_ne ne with g | g
    · exact (K.ord v hv w hw g).ne h
    · exact (K.ord w hw v hv g).ne' h
  refine ⟨by rw [R.ee, R.ef]; exact K.len, K.small, fun v hv w hw h => ord hv hw (K.ord v hv w hw h), K.two, fun v lv ov => ?_, fun v lv => ?_⟩
  · obtain ⟨hv, nc⟩ := Cl.looseQ lv
    have iv := fiveQuiet_inner.2 hv
    have ov' := back iv ov
    rw [R.ee]
    -- the robots of the circle of the first column that have parted stay so
    have mates : ∀ u, u ∈ fiveQuietInner a b → p u 0 = p v 0 → sixGoalEndsBothSharedMates p0 p a b u ≤ sixGoalEndsBothSharedMates p0 q a b v := fun u hu e => Finset.card_le_card fun g hg => by
      obtain ⟨h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨h0, by rw [R.ee, R.ef]; exact rest g h0 h1, h2.trans (same hu iv e), sep h0 iv (by rw [← e]; exact h3)⟩
    have up : ∀ {k k' : ℕ}, k ≤ k' → (k : ℝ) * (w / 3) ≤ k' * (w / 3) := fun h => mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by linarith)
    by_cases hm : q v = p v
    · rw [hm] at nc ⊢
      have := K.outer v (T.loose hv nc) ov'
      linarith [up (mates v iv rfl)]
    obtain ⟨nc', -, -, -, ne, h⟩ := sixGoalEndsBothShared_sight T R Cl.ins hv (sixGoalEndsBothShared_sees R.inj T.H hv ov') hm
    have old := K.outer v (T.loose hv nc') ov'
    obtain ⟨dr, ⟨u, hu, uv, u0, u1, u2⟩ | ⟨k, l, hk, hl, -, -, k0, l0⟩⟩ := h.resolve_left nc
    swap
    · rcases ov' with o | o
      · exact absurd (o k (fiveQuiet_inner.2 hk)) (not_le.2 k0)
      · exact absurd (o l (fiveQuiet_inner.2 hl)) (not_le.2 l0)
    have iu := fiveQuiet_inner.2 hu
    by_cases uc : OnCirc (p a) (p b) (p u)
    · obtain ⟨r, hr, r0⟩ : ∃ r ∈ fiveQuietInner a b, p r 0 ≠ p v 0 := by
        by_cases h : p v1 0 = p v 0
        · exact ⟨w1, hw1, by rw [← h]; exact two.ne'⟩
        · exact ⟨v1, hv1, h⟩
      have h1 := dr r r0
      have hr := fiveQuiet_inner.1 hr
      have h2 : |p r 0 - p v 0| ≤ w := abs_le.2 ⟨by linarith [sixGoalEndsBothOne_width T K.len hv hr], sixGoalEndsBothOne_width T K.len hr hv⟩
      have more : sixGoalEndsBothSharedMates p0 p a b v + 1 ≤ sixGoalEndsBothSharedMates p0 q a b v := by
        refine Finset.card_lt_card ⟨fun g hg => ?_, fun h => ?_⟩
        · obtain ⟨h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
          exact Finset.mem_filter.2 ⟨h0, by rw [R.ee, R.ef]; exact rest g h0 h1, h2, sep h0 iv h3⟩
        · have := h (Finset.mem_filter.2 ⟨iu, by rw [R.ee, R.ef]; exact rest u iu uc, same iu iv u0, by rw [rs u iu uc, u0]; exact ne.symm⟩)
          exact (Finset.mem_filter.1 this).2.2.2 u0
      have := up more
      push_cast at this
      linarith
    · have ou : SixGoalEndsBothSharedOuter p (fiveQuietInner a b) u := by unfold SixGoalEndsBothSharedOuter at ov' ⊢; rw [u0]; exact ov'
      have := K.outer u (T.loose hu uc) ou
      linarith [up (mates u iu u0)]
  · obtain ⟨hv, nc⟩ := Cl.looseQ lv
    have iv := fiveQuiet_inner.2 hv
    rw [R.ee, R.ef]
    have mono : ∀ {D D' C C' : ℕ}, D ≤ D' → C ≤ C' → sixGoalEndsBothOneE D C * w ≤ sixGoalEndsBothOneE D' C' * w := fun h h' => mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_eMono h h') w0.le
    by_cases hm : q v = p v
    · rw [hm] at nc ⊢
      linarith [K.low v (T.loose hv nc), mono m1 m2]
    obtain ⟨-, -, -, h⟩ := K.land T R Cl.ins Cl.four hv hm
    rcases h.resolve_left nc with h | ⟨u, hu, ux, uc, u0, ne, -, h⟩
    · linarith [mono m1 m2]
    · have := m3 u (fiveQuiet_inner.2 hu) v iv u0 (by rw [rs u (fiveQuiet_inner.2 hu) uc, u0]; exact ne.symm)
      linarith [mono this m2]

end Short

/-! ## The column in the middle third: a long step, and after it -/

section Late

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {w η : ℝ} {a b g h h' k r l u v x y z : Fin n}

/-- How much deeper than at first a robot strictly inside can be with `D` columns after a long step, in units of a third of the distance of the ends. -/
def sixGoalEndsBothOneL (D : ℕ) : ℝ := if D ≤ 2 then 1 / 2 else if D = 3 then 5 / 6 else 7 / 6

theorem sixGoalEndsBothOne_lMono {D D' : ℕ} (h : D ≤ D') : sixGoalEndsBothOneL D ≤ sixGoalEndsBothOneL D' := by
  unfold sixGoalEndsBothOneL
  split_ifs <;> first | omega | norm_num

theorem sixGoalEndsBothOne_lTop {D : ℕ} : sixGoalEndsBothOneL D ≤ 7 / 6 := by
  unfold sixGoalEndsBothOneL
  split_ifs <;> norm_num

theorem sixGoalEndsBothOne_lHalf {D : ℕ} : 1 / 2 ≤ sixGoalEndsBothOneL D := by
  unfold sixGoalEndsBothOneL
  split_ifs <;> norm_num

theorem sixGoalEndsBothOne_lMate {D : ℕ} (h : 2 ≤ D) (h' : D ≤ 3) : sixGoalEndsBothOneL D + 1 / 3 ≤ sixGoalEndsBothOneL (D + 1) := by
  unfold sixGoalEndsBothOneL
  split_ifs <;> first | omega | norm_num

/-- **The state in the middle third after a long step**: not all robots are in one column, and a loose robot is bounded by `sixGoalEndsBothOneL`. -/
structure SixGoalEndsBothOneLate (w η : ℝ) (p : Config n) (a b : Fin n) : Prop where
  len : p b 0 - p a 0 = 3 * w
  small : 5 * η ≤ w
  two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, p v 0 ≠ p w 0
  low : ∀ v, SixGoalReturnsLoose p a b v → p a 1 - p v 1 ≤ η + sixGoalEndsBothOneL (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) * w

theorem SixGoalEndsBothOneLate.top (L : SixGoalEndsBothOneLate w η p a b) (w0 : 0 < w) : SixGoalEndsBothMoveLow (w + 17 / 9 * (18 / 85 * w)) p a b := fun v lv => by
  have := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_lTop (D := sixGoalEndsBothSharedCols p (fiveQuietInner a b))) w0.le
  linarith [L.low v lv, L.small]

/-- **The landings of one round after a long step**, strictly inside: over a loose robot of the same column, or over one of the circle, and then the bound for one column more holds. -/
theorem SixGoalEndsBothOneLate.land (L : SixGoalEndsBothOneLate w η p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (dead : SixGoalInsideMovesDead p a b)
    (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) (nq : ¬ OnCirc (p a) (p b) (q x)) : p a 1 - q x 1 ≤ η + sixGoalEndsBothOneL (sixGoalEndsBothSharedCols p (fiveQuietInner a b)) * w ∨
      ∃ u, (u ≠ a ∧ u ≠ b) ∧ p u 0 = p x 0 ∧ q x 0 ≠ p x 0 ∧ OnCirc (p a) (p b) (p u) ∧ p a 1 - q x 1 ≤ η + sixGoalEndsBothOneL (sixGoalEndsBothSharedCols p (fiveQuietInner a b) + 1) * w := by
  have w0 : 0 < w := T.r0
  obtain ⟨nc, Mv, -, h⟩ := T.deadLand R ins dead (L.top w0) hx hm
  obtain ⟨u, hu, ux, u0, u1, u2, dr⟩ := h.resolve_left nq
  by_cases uc : OnCirc (p a) (p b) (p u)
  swap
  · exact Or.inl (by linarith [L.low u (T.loose hu uc)])
  refine Or.inr ⟨u, hu, u0, Mv.ne, uc, ?_⟩
  obtain ⟨v, hv, y, hy, vy⟩ := L.two
  have c3 := sixGoalEndsBothShared_colsLt four hu hx ux u0
  have c2 := sixGoalEndsBothShared_colsTwo hv hy vy
  obtain ⟨r, hr, r0⟩ : ∃ r ∈ fiveQuietInner a b, p r 0 ≠ p x 0 := by
    by_cases h : p v 0 = p x 0
    · exact ⟨y, hy, by rw [← h]; exact vy.symm⟩
    · exact ⟨v, hv, h⟩
  have h1 := dr r r0
  have hr := fiveQuiet_inner.1 hr
  have h2 : |p r 0 - p x 0| ≤ w := abs_le.2 ⟨by linarith [sixGoalEndsBothOne_width T L.len hx hr], sixGoalEndsBothOne_width T L.len hr hx⟩
  have lx := L.low x (T.loose hx nc)
  have := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_lMate c2 c3) w0.le
  linarith

/-- **Nobody leaves the disc in a round after a long step**, and all landings are in the middle third. -/
theorem SixGoalEndsBothOneLate.stays (L : SixGoalEndsBothOneLate w η p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (dead : SixGoalInsideMovesDead p a b)
    (hx : x ≠ a ∧ x ≠ b) : InDisc (p a) (p b) (q x) ∧ (w ≤ q x 0 - p a 0 ∧ w ≤ p b 0 - q x 0) := by
  have w0 : 0 < w := T.r0
  by_cases hm : q x = p x
  · rw [hm]; exact ⟨T.D x hx.1 hx.2, T.side x hx.1 hx.2⟩
  obtain ⟨-, Mv, sd, -⟩ := T.deadLand R ins dead (L.top w0) hx hm
  refine ⟨?_, sd⟩
  by_cases nq : OnCirc (p a) (p b) (q x)
  · exact le_of_eq nq
  have key : ∀ {D}, p a 1 - q x 1 ≤ η + sixGoalEndsBothOneL D * w → InDisc (p a) (p b) (q x) := fun {D} h => by
    have := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_lTop (D := D)) w0.le
    exact (T.shallow sd.1 sd.2 Mv.low (by linarith [L.small])).1
  rcases L.land T R ins four dead hx hm nq with h | ⟨-, -, -, -, -, h⟩
  · exact key h
  · exact key h

/-- **One round after a long step.** -/
theorem SixGoalEndsBothOneLate.next (L : SixGoalEndsBothOneLate w η p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (dead : SixGoalInsideMovesDead p a b) : SixGoalEndsBothOneLate w η q a b := by
  have w0 : 0 < w := T.r0
  have R := Cl.R
  have N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear p v (q v) := fun v hv => Cl.near dead.1 (fiveQuiet_inner.1 hv)
  have rs : ∀ v ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p v) → q v = p v := fun v hv h => by
    by_contra hm; exact (T.deadLand R Cl.ins dead (L.top w0) (fiveQuiet_inner.1 hv) hm).1 h
  obtain ⟨m1, -, m3⟩ := sixGoalEndsBothShared_mono (A := p a) (B := p b) N fun v hv h => by rw [rs v hv h]; exact h
  obtain ⟨v1, hv1, w1, hw1, two⟩ := L.two
  have mono : ∀ {D D' : ℕ}, D ≤ D' → sixGoalEndsBothOneL D * w ≤ sixGoalEndsBothOneL D' * w := fun h => mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_lMono h) w0.le
  refine ⟨by rw [R.ee, R.ef]; exact L.len, L.small, ⟨v1, hv1, w1, hw1, sixGoalEndsBothMove_apart (N v1 hv1) (N w1 hw1) two⟩, fun v lv => ?_⟩
  obtain ⟨hv, nc⟩ := Cl.looseQ lv
  have iv := fiveQuiet_inner.2 hv
  rw [R.ee]
  by_cases hm : q v = p v
  · rw [hm] at nc ⊢
    linarith [L.low v (T.loose hv nc), mono m1]
  rcases L.land T R Cl.ins Cl.four dead hv hm nc with h | ⟨u, hu, u0, ne, uc, h⟩
  · linarith [mono m1]
  · have := m3 u (fiveQuiet_inner.2 hu) v iv u0 (by rw [rs u (fiveQuiet_inner.2 hu) uc, u0]; exact ne.symm)
    linarith [mono this]

/-- **Before a long step all four robots are strictly inside.** -/
theorem SixGoalEndsBothOneShort.longLoose (K : SixGoalEndsBothOneShort w η p0 p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (na : ¬ SeesOpaque p x a) (nb : ¬ SeesOpaque p x b) (Q : SixGoalInsideMovesLong (-1) p a b x k r h h' (q x)) (hv : v ≠ a ∧ v ≠ b) :
    ¬ OnCirc (p a) (p b) (p v) := fun vc => by
  have hp := Cl.R.inj
  have H := T.H
  have w0 : 0 < w := T.r0
  have sm := K.small
  obtain ⟨lx, -⟩ := K.blind T Cl.R Cl.four Q.xi na nb Q.ne
  have kx : p k 0 < p x 0 := by linarith [Q.ck]
  have xr : p x 0 < p r 0 := by linarith [Q.cr]
  have kr' : k ≠ r := fun h => by rw [h] at kx; linarith
  have vd := T.deep hv vc
  have one : SixGoalReturnsLoose p a b k ∨ SixGoalReturnsLoose p a b r := by
    obtain ⟨g, g', lg, lg', gx, gx', gg, -⟩ := sixGoalReturns_blind hp H Q.xi.1 Q.xi.2 na nb (T.D x Q.xi.1 Q.xi.2)
    by_contra no
    obtain ⟨n1, n2⟩ := not_or.1 no
    exact sixGoalCircle_five Cl.four.le (fiveQuiet_inner.2 Q.xi) (fiveQuiet_inner.2 Q.ki) (fiveQuiet_inner.2 Q.ri) (fiveQuiet_inner.2 lg.1) (fiveQuiet_inner.2 lg'.1) Q.kx.symm Q.rx.symm gx.symm gx'.symm kr' (fun h => n1 (h ▸ lg)) (fun h => n1 (h ▸ lg')) (fun h => n2 (h ▸ lg)) (fun h => n2 (h ▸ lg')) gg
  have kd := (K.level T Cl.four Q.xi Q.ki Q.ri kx xr Q.lev one).2
  rw [ite_eq_right lx.2.2] at kd
  have wd := sixGoalEndsBothOne_width T K.len Q.ri Q.ki
  have dep : ∀ {u : Fin n}, OnCirc (p k) (p r) (p u) → p a 1 - p u 1 ≤ w := fun h => by
    have := (sixGoalEndsBothMove_overReal Q.lev (kx.trans xr) (le_of_eq h)).2.2
    linarith
  have vx : v ≠ x := fun h => lx.2.2 (h ▸ vc)
  by_cases sv : SeesOpaque p x v
  · have := dep (Q.seen v vx sv); linarith
  have xd := dep Q.cx
  obtain ⟨u, u1, u2, ⟨t, t0, t1, -, e1⟩, -⟩ := StageInside.nearest hp sv
  have ux : p u 1 < p x 1 := by nlinarith
  have hu := sixGoalEndsBothMove_inner H (ux.trans (H.low x Q.xi.1 Q.xi.2))
  have up := Q.up
  have rl := Q.lev
  exact sixGoalCircle_five Cl.four.le (fiveQuiet_inner.2 Q.xi) (fiveQuiet_inner.2 Q.ki) (fiveQuiet_inner.2 Q.ri) (fiveQuiet_inner.2 hv) (fiveQuiet_inner.2 hu) Q.kx.symm Q.rx.symm vx.symm u1.symm kr' (fun h => by rw [h] at up; linarith) (fun h => by rw [h] at up; linarith)
    (fun h => by rw [rl, h] at up; linarith) (fun h => by rw [rl, h] at up; linarith) u2.symm

/-- **The round of the first long step.** -/
theorem SixGoalEndsBothOneShort.enter (K : SixGoalEndsBothOneShort w η p0 p a b) (T : SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b) (Cl : SixGoalInsideMovesClean χ col τ s (-1) p q a b) (hx : x ≠ a ∧ x ≠ b) (far : ¬ SixGoalInsideNear p x (q x)) : SixGoalInsideMovesDead q a b ∧ SixGoalEndsBothOneLate w η q a b := by
  have w0 : 0 < w := T.r0
  have R := Cl.R
  obtain ⟨na, nb, k, r, h, h', Q⟩ := (sixGoalEndsBothMove_step Cl hx).resolve_left far
  refine ⟨Cl.long Q, ?_⟩
  have all := fun {v} (hv : v ≠ a ∧ v ≠ b) => K.longLoose T Cl na nb Q hv
  have kx : p k 0 < p x 0 := by linarith [Q.ck]
  have xr : p x 0 < p r 0 := by linarith [Q.cr]
  have on0 : sixGoalEndsBothSharedOn (p a) (p b) p (fiveQuietInner a b) = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun {v} hv => all (fiveQuiet_inner.1 hv))
  have N : ∀ {v}, v ≠ x → (v ≠ a ∧ v ≠ b) → SixGoalInsideNear p v (q v) := fun {v} vx hv => (sixGoalEndsBothMove_step Cl hv).resolve_right fun ⟨va, vb, _⟩ => vx (sixGoalEndsBothShared_oneBlind T.H T.D R.inj Cl.four hv hx va vb na nb)
  have two := sixGoalEndsBothMove_apart (N Q.kx Q.ki) (N Q.rx Q.ri) (kx.trans xr).ne
  have bd := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_lHalf (D := sixGoalEndsBothSharedCols q (fiveQuietInner a b))) w0.le
  have be := mul_le_mul_of_nonneg_right (sixGoalEndsBothOne_eZero (D := sixGoalEndsBothSharedCols p (fiveQuietInner a b))) w0.le
  refine ⟨by rw [R.ee, R.ef]; exact K.len, K.small, ⟨k, fiveQuiet_inner.2 Q.ki, r, fiveQuiet_inner.2 Q.ri, two⟩, fun v lv => ?_⟩
  obtain ⟨hv, nc⟩ := Cl.looseQ lv
  rw [R.ee]
  by_cases e : v = x
  · rw [e]
    obtain ⟨lx, -⟩ := K.blind T R Cl.four hx na nb Q.ne
    have kd := (K.level T Cl.four hx Q.ki Q.ri kx xr Q.lev (Or.inl (T.loose Q.ki (all Q.ki)))).2
    rw [ite_eq_right lx.2.2] at kd
    obtain ⟨-, -, X3⟩ := sixGoalEndsBothMove_overReal Q.lev (kx.trans xr) (le_of_eq Q.cX)
    have := sixGoalEndsBothOne_width T K.len Q.ri Q.ki
    linarith
  · by_cases hm : q v = p v
    · rw [hm]
      have := K.low v (T.loose hv (all hv))
      rw [on0] at this
      linarith
    obtain ⟨-, -, -, h⟩ := K.land T R Cl.ins Cl.four hv hm
    rcases h.resolve_left nc with h | ⟨u, hu, -, uc, -⟩
    · rw [on0] at h; linarith
    · exact absurd uc (all hu)

end Late

/-! ## While all four are in one column -/

section Single

variable {n m : ℕ} {p q p0 : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {d w η : ℝ} {a b l u v x y z : Fin n}

/-- **All four robots are in one column, high in a wide disc**: a loose one is at depth at most `d`, the column is at least `4 d` from each end, and the ends are at least `20 d` apart. -/
structure SixGoalEndsBothOneSingle (d : ℝ) (p0 p : Config n) (a b : Fin n) : Prop where
  T : SixGoalEndsBothMoveAt d 0 (4 * d) p0 p a b
  len : 20 * d ≤ p b 0 - p a 0
  one : SixGoalEndsBothSharedOne p a b
  low : ∀ v, SixGoalReturnsLoose p a b v → p a 1 - p v 1 ≤ d

/-- **The landings of a round before which all four are in one column**: on the circle, or at depth at most `4/3 d`, and at most `d` if they are in one column after the round too. -/
theorem SixGoalEndsBothOneSingle.land (S : SixGoalEndsBothOneSingle d p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (hm : q x ≠ p x) :
    ¬ OnCirc (p a) (p b) (p x) ∧ FiveQuietMove p a b x (q x) ∧ (OnCirc (p a) (p b) (q x) ∨ (p a 1 - q x 1 ≤ 4 / 3 * d ∧ (SixGoalEndsBothSharedOne q a b → p a 1 - q x 1 ≤ d))) := by
  have d0 := S.T.W0
  have H := S.T.H
  have hp := R.inj
  have so := fun {v} (hv : v ≠ a ∧ v ≠ b) => Or.inl (b := SeesOpaque p v b) (sixGoalEndsBothOne_sees hp H S.one hv).1
  obtain ⟨nc, Mv, -, -⟩ := S.T.sight R ins hx (so hx) hm
  refine ⟨nc, Mv, or_iff_not_imp_left.2 fun nq => ?_⟩
  have hm' : step5 χ n m col τ s p x ≠ p x := by rw [← R.at' x]; exact hm
  have dr := fiveSettledRun_drop R.ch hp H R.sg hx.1 hx.2 (so hx) nc hm'
  rw [← R.at' x] at dr
  obtain ⟨re, dn, -⟩ := dr.resolve_left fun h => nq h.1
  have xlow := H.low x hx.1 hx.2
  have ix := fiveQuiet_inner.2 hx
  have dx := S.low x (S.T.loose hx nc)
  rcases re with ⟨v, vx, sv, v0, v1⟩ | ⟨k, l, -, -, k1, l1, k0, l0⟩
  swap
  · exact absurd (S.one k (fiveQuiet_inner.2 (sixGoalEndsBothMove_inner H (by rw [k1]; exact xlow))) x ix) k0.ne
  have hv := sixGoalEndsBothMove_inner H (v1.trans xlow)
  by_cases vc : OnCirc (p a) (p b) (p v)
  swap
  · have := S.low v (S.T.loose hv vc)
    have : p v 1 < q x 1 := by
      rcases Mv.kind with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact (h.resolve_left nq).2 v vx sv v0 v1
      · exact absurd h nc
    exact ⟨by linarith, fun _ => by linarith⟩
  constructor
  · obtain ⟨y, hy, ny⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x, v}) (t := fiveQuietInner a b) (by rw [Finset.card_pair vx.symm]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ny
    have cy := fiveQuiet_inner.1 hy
    have ly := S.T.loose cy fun h => ny.2 (sixGoalEndsBothOne_twice hp H cy hv h vc (S.one y hy v (fiveQuiet_inner.2 hv)))
    have dy := S.low y ly
    have yl := H.low y cy.1 cy.2
    have yx := S.one y hy x ix
    have ab : |p y 1 - p x 1| ≤ d := abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨u, ux, su, u0, u1⟩ : ∃ u, u ≠ x ∧ SeesOpaque p x u ∧ p u 0 = p x 0 ∧ |p u 1 - p x 1| ≤ d := by
      by_cases h : SeesOpaque p x y
      · exact ⟨y, ny.1, h, yx, ab⟩
      obtain ⟨u, ux, -, ⟨t, t0, t1, e0, e1⟩, su⟩ := StageInside.nearest hp h
      refine ⟨u, ux, su, by rw [e0, yx]; ring, ?_⟩
      rw [show p u 1 - p x 1 = t * (p y 1 - p x 1) by rw [e1]; ring, abs_mul, abs_of_pos t0]
      nlinarith [abs_nonneg (p y 1 - p x 1)]
    have := dn u ux su u0
    linarith
  · intro I
    have rv : q v = p v := by
      by_contra h; exact (S.T.sight R ins hv (so hv) h).1 vc
    exact absurd (by rw [I x ix v (fiveQuiet_inner.2 hv), rv, v0]) Mv.ne

/-- The depths after a round before which all four are in one column. -/
theorem SixGoalEndsBothOneSingle.deep (S : SixGoalEndsBothOneSingle d p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) (hx : x ≠ a ∧ x ≠ b) (nq : ¬ OnCirc (p a) (p b) (q x)) :
    p a 1 - q x 1 ≤ 4 / 3 * d ∧ (SixGoalEndsBothSharedOne q a b → p a 1 - q x 1 ≤ d) := by
  have d0 := S.T.W0
  by_cases hm : q x = p x
  · rw [hm] at nq ⊢
    have := S.low x (S.T.loose hx nq)
    exact ⟨by linarith, fun _ => this⟩
  · exact (S.land R ins four hx hm).2.2.resolve_left nq

/-- **Such a round is clean.** -/
theorem SixGoalEndsBothOneSingle.clean (S : SixGoalEndsBothOneSingle d p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (injq : Function.Injective q) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) :
    SixGoalInsideMovesClean χ col τ s (-1) p q a b ∧ SixGoalEndsBothMoveAt d 0 (4 * d) p0 q a b := by
  have d0 := S.T.W0
  have side : ∀ v, v ≠ a → v ≠ b → 4 * d ≤ q v 0 - p a 0 ∧ 4 * d ≤ p b 0 - q v 0 := fun v v1 v2 => by
    by_cases hm : q v = p v
    · rw [hm]; exact S.T.side v v1 v2
    · exact (S.T.sight R ins ⟨v1, v2⟩ (Or.inl (sixGoalEndsBothOne_sees R.inj S.T.H S.one ⟨v1, v2⟩).1) hm).2.2.1
  have Dq : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (q v) := fun v v1 v2 => by
    by_cases nq : OnCirc (p a) (p b) (q v)
    · exact le_of_eq nq
    have low := R.new.low v v1 v2
    rw [R.ee] at low
    exact (S.T.shallow (side v v1 v2).1 (side v v1 v2).2 low (by linarith [(S.deep R ins four ⟨v1, v2⟩ nq).1])).1
  have C : SixGoalInsideMovesClean χ col τ s (-1) p q a b := ⟨R, injq, four, S.T.D, Dq, ins, fun v v1 v2 v3 v4 => absurd v4 (S.T.irr v v1 v2 v3)⟩
  exact ⟨C, S.T.next C side⟩

/-- **From the first round after which the four are not in one column to the accepted state** of `SixGoalEndsBothShared.lean`, if the column was in an outer third. -/
theorem sixGoalEndsBothOne_shared {W : ℝ} (K : Pair (-1) q a b) (W0 : 0 < W) (len : 9 * W ≤ q b 0 - q a 0) (D : ∀ v, v ≠ a → v ≠ b → InDisc (q a) (q b) (q v)) (irr : ∀ v, v ≠ a → v ≠ b → OnCirc (q a) (q b) (q v) → ¬ FiveSingleBlindRat (q a) (q b) (q v))
    (side : ∀ v, v ≠ a → v ≠ b → 3 * W ≤ q v 0 - q a 0 ∧ 3 * W ≤ q b 0 - q v 0) (near : ∀ v ∈ fiveQuietInner a b, ∀ w ∈ fiveQuietInner a b, q v 0 - q w 0 ≤ W) (low : ∀ v, SixGoalReturnsLoose q a b v → q a 1 - q v 1 ≤ 3 / 2 * W)
    (two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, q v 0 < q w 0) : SixGoalEndsBothSharedState W (3 * W) q q a b := by
  refine ⟨⟨K, rfl, rfl, W0, by linarith, by linarith, by linarith, by nlinarith [sq_pos_of_pos W0], D, irr, side⟩, Or.inl ⟨fun _ _ _ _ h => h, two, fun v hv w hw => ?_, fun v lv _ => ?_, fun v lv => ?_⟩⟩
  · obtain ⟨v1, hv1, w1, hw1, lt⟩ := two
    have c2 := sixGoalEndsBothShared_colsTwo hv1 hw1 lt.ne
    have := sixGoalEndsBothShared_powLe W0 (show 2 ≤ sixGoalEndsBothSharedCnt q a b by unfold sixGoalEndsBothSharedCnt; omega)
    norm_num at this
    linarith [near v hv w hw]
  · have : 0 ≤ (sixGoalEndsBothSharedMates q q a b v : ℝ) * (256 / 243 * W) := by positivity
    linarith [low v lv]
  · have : 0 ≤ sixGoalEndsBothSharedE (sixGoalEndsBothSharedCols q (fiveQuietInner a b)) (sixGoalEndsBothSharedOn (q a) (q b) q (fiveQuietInner a b)) * W := by
      refine mul_nonneg ?_ W0.le
      unfold sixGoalEndsBothSharedE; split_ifs <;> norm_num
    linarith [low v lv]

/-- **The state in the middle third.** -/
def SixGoalEndsBothOneMid (w η : ℝ) (p0 p : Config n) (a b : Fin n) : Prop :=
  SixGoalEndsBothMoveAt (18 / 85 * w) w w p0 p a b ∧ (SixGoalEndsBothOneShort w η p0 p a b ∨ (SixGoalInsideMovesDead p a b ∧ SixGoalEndsBothOneLate w η p a b))

/-- **The state of the rounds after a way out of both ends after which all four are in one column**: they still are; or the column was in an outer third when they parted, and the state of `SixGoalEndsBothShared.lean` holds; or it was in the middle third. -/
def SixGoalEndsBothOneState (p : Config n) (a b : Fin n) : Prop :=
  (∃ d p0, SixGoalEndsBothOneSingle d p0 p a b) ∨ (∃ W ρ p0, SixGoalEndsBothSharedState W ρ p0 p a b) ∨ ∃ w η p0, SixGoalEndsBothOneMid w η p0 p a b

/-- In this state all are in the disc. -/
theorem SixGoalEndsBothOneState.disc (S : SixGoalEndsBothOneState p a b) : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (p v) := by
  rcases S with ⟨_, _, S⟩ | ⟨_, _, _, S⟩ | ⟨_, _, _, S⟩
  · exact S.T.D
  · exact S.1.D
  · exact S.1.D

/-- **One round before which all four are in one column.** -/
theorem SixGoalEndsBothOneSingle.next (S : SixGoalEndsBothOneSingle d p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (injq : Function.Injective q) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) : SixGoalEndsBothOneState q a b := by
  have d0 := S.T.W0
  have H := S.T.H
  obtain ⟨C, T'⟩ := S.clean R injq ins four
  have dq := fun {v} (lv : SixGoalReturnsLoose q a b v) => S.deep R ins four (C.looseQ lv).1 (C.looseQ lv).2
  by_cases I : SixGoalEndsBothSharedOne q a b
  · exact Or.inl ⟨d, p0, T', by rw [R.ee, R.ef]; exact S.len, I, fun v lv => by rw [R.ee]; exact (dq lv).2 I⟩
  have two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, q v 0 < q w 0 := by
    unfold SixGoalEndsBothSharedOne at I
    push Not at I
    obtain ⟨v, hv, w, hw, ne⟩ := I
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨v, hv, w, hw, h⟩
    · exact ⟨w, hw, v, hv, h⟩
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  have cg := fiveQuiet_inner.1 hg
  obtain ⟨gA, gB⟩ := S.T.side g cg.1 cg.2
  have len := S.len
  -- the steps: short against the ends, and to the middle
  have st : ∀ v ∈ fiveQuietInner a b, |q v 0 - p g 0| ≤ (p g 0 - p a 0) / 3 ∧ |q v 0 - p g 0| ≤ (p b 0 - p g 0) / 3 ∧ (2 * p g 0 < p a 0 + p b 0 → p g 0 ≤ q v 0) ∧ (p a 0 + p b 0 < 2 * p g 0 → q v 0 ≤ p g 0) := fun v hv => by
    have cv := fiveQuiet_inner.1 hv
    have e := S.one g hg v hv
    rw [e] at gA gB ⊢
    by_cases hm : q v = p v
    · rw [hm, sub_self, abs_zero]; exact ⟨by linarith, by linarith, fun _ => le_rfl, fun _ => le_rfl⟩
    obtain ⟨nc, Mv, -⟩ := S.land R ins four cv hm
    have m1 := Mv.short a (by linarith)
    have m2 := Mv.short b (by linarith)
    rw [abs_of_neg (show p a 0 - p v 0 < 0 by linarith)] at m1
    rw [abs_of_pos (show 0 < p b 0 - p v 0 by linarith)] at m2
    have hm' : step5 χ n m col τ s p v ≠ p v := by rw [← R.at' v]; exact hm
    have inw := FiveHidden.fiveHidden_inward R.ch R.inj H R.sg hv (sixGoalEndsBothOne_sees R.inj H S.one cv).1 nc hm'
    rw [← R.at' v] at inw
    exact ⟨by linarith, by linarith, fun h => (inw.1 h).le, fun h => (inw.2 h).le⟩
  have low : ∀ v, SixGoalReturnsLoose q a b v → q a 1 - q v 1 ≤ 4 / 3 * d := fun v lv => by rw [R.ee]; exact (dq lv).1
  by_cases tA : 3 * (p g 0 - p a 0) ≤ p b 0 - p a 0
  · refine Or.inr (Or.inl ⟨(p g 0 - p a 0) / 3, _, q, sixGoalEndsBothOne_shared R.new (by linarith) (by rw [R.ee, R.ef]; linarith) T'.D T'.irr (fun v v1 v2 => ?_) (fun v hv w hw => ?_) (fun v lv => by linarith [low v lv]) two⟩)
    · obtain ⟨h1, h2, h3, -⟩ := st v (fiveQuiet_inner.2 ⟨v1, v2⟩)
      have := h3 (by linarith)
      have := (abs_le.1 h1).2
      rw [R.ee, R.ef]; constructor <;> linarith
    · obtain ⟨h1, -⟩ := st v hv
      obtain ⟨-, -, h3, -⟩ := st w hw
      have := h3 (by linarith)
      have := (abs_le.1 h1).2
      linarith
  by_cases tB : 3 * (p b 0 - p g 0) ≤ p b 0 - p a 0
  · refine Or.inr (Or.inl ⟨(p b 0 - p g 0) / 3, _, q, sixGoalEndsBothOne_shared R.new (by linarith) (by rw [R.ee, R.ef]; linarith) T'.D T'.irr (fun v v1 v2 => ?_) (fun v hv w hw => ?_) (fun v lv => by linarith [low v lv]) two⟩)
    · obtain ⟨h1, h2, -, h3⟩ := st v (fiveQuiet_inner.2 ⟨v1, v2⟩)
      have := h3 (by linarith)
      have := (abs_le.1 h2).1
      rw [R.ee, R.ef]; constructor <;> linarith
    · obtain ⟨-, h1, -⟩ := st w hw
      obtain ⟨-, -, -, h3⟩ := st v hv
      have := h3 (by linarith)
      have := (abs_le.1 h1).1
      linarith
  -- the middle third
  obtain ⟨w, hw⟩ : ∃ w, w = (p b 0 - p a 0) / 3 := ⟨_, rfl⟩
  have w0 : 0 < w := by linarith
  have S2 : SixGoalEndsBothMoveAt d 0 w p0 p a b := ⟨H, S.T.ea, S.T.eb, d0, le_rfl, w0, by linarith, by nlinarith [mul_self_le_mul_self (show 0 ≤ 20 / 3 * d by linarith) (show 20 / 3 * d ≤ w by linarith), mul_pos d0 d0], S.T.D, S.T.irr, fun v v1 v2 => by
    rw [S.one v (fiveQuiet_inner.2 ⟨v1, v2⟩) g hg]; constructor <;> linarith⟩
  have side : ∀ v, v ≠ a → v ≠ b → w ≤ q v 0 - q a 0 ∧ w ≤ q b 0 - q v 0 := fun v v1 v2 => by
    rw [R.ee, R.ef]
    by_cases hm : q v = p v
    · rw [hm]; exact S2.side v v1 v2
    · exact (S2.sight R ins ⟨v1, v2⟩ (Or.inl (sixGoalEndsBothOne_sees R.inj H S.one ⟨v1, v2⟩).1) hm).2.2.1
  refine Or.inr (Or.inr ⟨w, 4 / 3 * d, q, ⟨R.new, rfl, rfl, by linarith, w0.le, w0, by rw [R.ee, R.ef]; linarith, by nlinarith [mul_pos w0 w0], T'.D, T'.irr, side⟩, Or.inl ⟨by rw [R.ee, R.ef]; linarith, by linarith, fun _ _ _ _ h => h, two, fun v lv _ => ?_, fun v lv => ?_⟩⟩)
  · have : 0 ≤ (sixGoalEndsBothSharedMates q q a b v : ℝ) * (w / 3) := by positivity
    linarith [low v lv]
  · have := mul_nonneg (sixGoalEndsBothOne_eNonneg (D := sixGoalEndsBothSharedCols q (fiveQuietInner a b)) (C := sixGoalEndsBothSharedOn (q a) (q b) q (fiveQuietInner a b))) w0.le
    linarith [low v lv]

/-- **One round in the middle third.** -/
theorem SixGoalEndsBothOneMid.next (S : SixGoalEndsBothOneMid w η p0 p a b) (R : SixGoalEveryStartRound χ col τ s (-1) p q a b) (injq : Function.Injective q) (ins : ∃ v, SixGoalReturnsLoose p a b v) (four : (fiveQuietInner a b).card = 4) : SixGoalEndsBothOneMid w η p0 q a b := by
  obtain ⟨T, S⟩ := S
  have st : ∀ v, v ≠ a → v ≠ b → InDisc (p a) (p b) (q v) ∧ (w ≤ q v 0 - p a 0 ∧ w ≤ p b 0 - q v 0) := fun v v1 v2 => by
    rcases S with K | ⟨dead, L⟩
    · exact K.stays T R ins four ⟨v1, v2⟩
    · exact L.stays T R ins four dead ⟨v1, v2⟩
  have C : SixGoalInsideMovesClean χ col τ s (-1) p q a b := ⟨R, injq, four, T.D, fun v v1 v2 => (st v v1 v2).1, ins, fun v v1 v2 v3 v4 => absurd v4 (T.irr v v1 v2 v3)⟩
  refine ⟨T.next C fun v v1 v2 => (st v v1 v2).2, ?_⟩
  rcases S with K | ⟨dead, L⟩
  · by_cases N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear p v (q v)
    · exact Or.inl (K.next T C N)
    · push Not at N
      obtain ⟨x, hx, far⟩ := N
      exact Or.inr (K.enter T C (fiveQuiet_inner.1 hx) far)
  · exact Or.inr ⟨C.dead dead, L.next T C dead⟩

end Single

/-! ## The way out, and round after round -/

section Out

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b v : Fin n} {s u : ℕ}

/-- **A way out of both ends after which all four are in one column**: they were in this column before it and none of them moved. -/
theorem sixGoalEndsBothOne_still (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (four : (fiveQuietInner a b).card = 4) (M : SixGoalEndsMoveRound (c s) (c (s + 1))) (I : SixGoalEndsBothSharedOne (c (s + 1)) a b) :
    SixGoalEndsBothSharedOne (c s) a b ∧ ∀ v ∈ fiveQuietInner a b, c (s + 1) v = c s v := by
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨u, hu, out⟩ := sixGoalEndsEpochs_needOut hχ hr H (sixGoalEndsNever_depart hχ hr H K hg) M
  obtain ⟨t, hs, es⟩ := hr.step s
  rw [es] at I
  have I0 := sixGoalEndsBothOne_before hχ (hr.inj s) H hs four.le (fiveQuiet_inner.1 hu) out I
  exact ⟨I0, fun v hv => by rw [es]; exact sixGoalEndsBothOne_rests hχ (hr.inj s) H hs (fiveQuiet_inner.1 hu) out I0 I (fiveQuiet_inner.1 hv)⟩

/-- **The state after a way out of both ends** before which all were near and after which all four are in one column. -/
theorem sixGoalEndsBothOne_begin (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (four : (fiveQuietInner a b).card = 4) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) (I : SixGoalEndsBothSharedOne (c (s + 1)) a b) : ∃ d, SixGoalEndsBothOneSingle d (c (s + 1)) (c (s + 1)) a b := by
  have hab := fiveQuiet_lt H
  obtain ⟨I0, rest⟩ := sixGoalEndsBothOne_still hχ hr H K four ((sixGoalEndsMove_who H).2 (Or.inl ma)) I
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨-, h1, h2, lev, -⟩ := sixGoalEndsEpochs_ends hχ hr H (sixGoalEndsNever_depart hχ hr H K hg)
  have H' := fiveSettledRun_right H
  have oa := ((FiveBills.fiveBills_end hχ hr H (by linarith)).resolve_left ma).2.1
  have ob := ((FiveBills.fiveBills_end hχ hr H' (by linarith)).resolve_left mb).2.1
  unfold FiveFar.fiveFarWidth at oa ob
  obtain ⟨l, hl, deep⟩ := (fiveQuietInner a b).exists_min_image (fun v => c s v 1) ⟨g, hg⟩
  simp only at deep
  have cl := fiveQuiet_inner.1 hl
  have ll := H.low l cl.1 cl.2
  obtain ⟨t, hs, es⟩ := hr.step s
  have fa := sixGoalEndsBothOne_reach (χ := χ) (col := col) (τ := σ s) (hr.inj s) H hs four (fun v h1 h2 => StageInside.sees_symm (sixGoalEndsBothOne_sees (hr.inj s) H I0 ⟨h1, h2⟩).1) cl (by rw [← es]; linarith)
  have fb := sixGoalEndsBothOne_reach (χ := χ) (col := col) (τ := σ s) (hr.inj s) H' hs (by rw [sixGoalInsideMoves_innerSwap]; exact four) (fun v h1 h2 => StageInside.sees_symm (sixGoalEndsBothOne_sees (hr.inj s) H I0 ⟨h2, h1⟩).2) cl.symm (by rw [← es]; linarith)
  rw [← es, H.lev] at fb
  rw [← es] at fa
  obtain ⟨W, hW⟩ : ∃ W, W = c s b 0 - c s a 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = c s a 1 - c s l 1 := ⟨_, rfl⟩
  have W0 : 0 < W := by linarith
  have d0 : 0 < d := by linarith
  -- near: the depth is at most `5/4 W`
  have dW : d ≤ 5 / 4 * W := by
    have n1 := (N l hl).toA
    have n2 := (N l hl).toB
    have e : 2 * d ^ 2 ≤ 3 * W ^ 2 := by rw [hd, hW]; nlinarith
    by_contra h
    nlinarith [mul_self_lt_mul_self (show 0 ≤ 5 / 4 * W by linarith) (not_le.1 h), mul_pos W0 W0]
  have side : ∀ v, v ≠ a → v ≠ b → 4 * d ≤ c (s + 1) v 0 - c (s + 1) a 0 ∧ 4 * d ≤ c (s + 1) b 0 - c (s + 1) v 0 := fun v v1 v2 => by
    have iv := fiveQuiet_inner.2 ⟨v1, v2⟩
    obtain ⟨g1, g2⟩ := fiveQuiet_strict H iv
    rw [rest v iv]; constructor <;> linarith
  have low : ∀ v, v ≠ a → v ≠ b → c (s + 1) a 1 - c (s + 1) v 1 ≤ d := fun v v1 v2 => by
    have iv := fiveQuiet_inner.2 ⟨v1, v2⟩
    rw [rest v iv, lev]; linarith [deep v iv]
  have off : ∀ v, v ≠ a → v ≠ b → InDisc (c (s + 1) a) (c (s + 1) b) (c (s + 1) v) ∧ ¬ OnCirc (c (s + 1) a) (c (s + 1) b) (c (s + 1) v) := fun v v1 v2 => by
    obtain ⟨s1, s2⟩ := side v v1 v2
    have l1 := low v v1 v2
    have l2 := K.low v v1 v2
    rw [sixGoalInside_discIff K.lev.symm, sixGoalInside_circIff K.lev.symm]
    have h3 : 4 * d * (4 * d) ≤ (c (s + 1) v 0 - c (s + 1) a 0) * (c (s + 1) b 0 - c (s + 1) v 0) := mul_le_mul s1 s2 (by linarith) (by linarith)
    have h4 : (c (s + 1) a 1 - c (s + 1) v 1) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by linarith) l1 2
    have h5 := mul_pos d0 d0
    constructor
    · nlinarith
    · intro h; nlinarith
  exact ⟨d, ⟨K, rfl, rfl, d0, le_rfl, by linarith, by linarith, by nlinarith [mul_pos d0 d0], fun v v1 v2 => (off v v1 v2).1, fun v v1 v2 h => absurd h (off v v1 v2).2, side⟩, by linarith, I, fun v lv => low v lv.1.1 lv.1.2⟩

/-- **Nobody leaves the disc, round after round, and the ends rest**, as long as `Goal3` does not come. -/
theorem sixGoalEndsBothOne_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (S : SixGoalEndsBothOneState (c u) a b) (P : ∀ r, u ≤ r → Pair (-1) (c r) a b) (never : ∀ r, u ≤ r → ¬ Goal3 n m col (c r)) :
    ∀ r, u ≤ r → SixGoalEndsBothOneState (c r) a b := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact S
  | succ r h ih =>
    have D := ih.disc
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
    obtain ⟨ea, eb⟩ := sixGoalEndsLate_endsRest hχ hr (P r h) (P (r + 1) (by omega)) D (fiveQuiet_inner.1 hy)
    obtain ⟨t, hs, es⟩ := hr.step r
    have R : SixGoalEveryStartRound χ col (σ r) t (-1) (c r) (c (r + 1)) a b := ⟨hχ, hr.inj r, hs, es, P r h, P (r + 1) (by omega), ea, eb⟩
    have ins := sixGoalEndsLate_loose (P r h) D (never r h)
    rcases ih with ⟨d, p0, S⟩ | ⟨W, ρ, p0, S⟩ | ⟨w, η, p0, S⟩
    · exact S.next R (hr.inj (r + 1)) ins four
    · exact Or.inr (Or.inl ⟨W, ρ, p0, sixGoalEndsBothShared_stay hχ hr four S (fun t h' => P t (by omega)) (fun t h' => never t (by omega)) (r + 1) (by omega)⟩)
    · exact Or.inr (Or.inr ⟨w, η, p0, S.next R (hr.inj (r + 1)) ins four⟩)

end Out

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {s T : ℕ}

/-- **`Goal3` after ONE late way out of BOTH ends after which all four robots between them are in one column**: all four were near before it, and the two ends stay a `Pair` for ever (a hypothesis on the whole run). -/
theorem sixGoalEndsBothOne_one (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) (I : SixGoalEndsBothSharedOne (c (s + 1)) a b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  have four := sixGoalEndsNever_card (P s le_rfl).ne.symm
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨d, S⟩ := sixGoalEndsBothOne_begin hχ hr (P s le_rfl) (P (s + 1) (by omega)) four N ma mb I
  obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never (s + 1) le_rfl
  rw [sixGoalEndsMove_who (P r (by omega))] at Mr
  have D := (sixGoalEndsBothOne_stay hχ hr four (Or.inl ⟨d, _, S⟩) (fun r h => P r (by omega)) never r hr1).disc
  obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr (P r (by omega)) (P (r + 1) (by omega)) D (fiveQuiet_inner.1 hg)
  exact Mr.elim (fun h => h h1) fun h => h h2

/-- **One late way out of BOTH ends is enough for `Goal3`**, wherever the four robots between them are after it: all four were near before it, no landing of this round is low, and the two ends stay a `Pair` for ever (a hypothesis on the whole run). -/
theorem sixGoalEndsBothOne_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, s ≤ r → Pair (-1) (c r) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) : ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) := by
  by_cases I : SixGoalEndsBothSharedOne (c (s + 1)) a b
  · exact sixGoalEndsBothOne_one hχ hr P N ma mb I
  · exact sixGoalEndsBothShared_goal hχ hr P N L ma mb I

/-- **Every late way out in a run without `Goal3`** with the same ends for ever and always at least three of the four in the disc is a way out of ONE end, in the residual of `SixGoalEndsMovingShared.lean`. -/
theorem sixGoalEndsBothOne_left (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsMovingSharedLeft (c r) (c (r + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  have four := sixGoalEndsNever_card ab
  have low : ∀ r, T ≤ r → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b := fun r h =>
    sixGoalEndsReturn_noLow hχ hr four.le (P r h) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r h)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega)))
  obtain ⟨S, TS, G⟩ := sixGoalEndsReturn_settle hχ hr four.le P (sixGoalEndsReturn_busy hχ hr never) low
  obtain ⟨S', TS', G'⟩ := sixGoalEndsBothShared_left hχ hr P three never
  refine ⟨max S S', TS.trans (le_max_left _ _), fun r h M => ?_⟩
  have h1 := (le_max_left S S').trans h
  rcases G' r ((le_max_right S S').trans h) M with g | ⟨ma, mb, I⟩
  · exact g
  · obtain ⟨t, t1, t2⟩ := sixGoalEndsBothOne_one hχ hr (fun t h => P t (by omega)) (G r h1).1 ma mb I
    exact absurd t2 (never t (by omega))

/-- **`Goal3`, if from `T` on no way out of one end is in the residual of `SixGoalEndsMovingShared.lean`.** -/
theorem sixGoalEndsBothOne_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (free : ∀ r, T ≤ r → ¬ SixGoalEndsMovingSharedLeft (c r) (c (r + 1)) a b) : ∃ r, T ≤ r ∧ Goal3 6 m col (c r) := by
  by_contra never
  push Not at never
  obtain ⟨S, TS, G⟩ := sixGoalEndsBothOne_left hχ hr P three never
  obtain ⟨r, hr1, M⟩ := sixGoalEndsReturn_busy hχ hr never S TS
  exact free r (by omega) (G r hr1 M)

/-- The new residual is contained in the old one, for the same round. -/
theorem sixGoalEndsBothOne_smaller {p q : Config 6} (h : SixGoalEndsMovingSharedLeft p q a b) : SixGoalEndsBothSharedLeft p q a b := Or.inl h

end Six

/-! ## Such a round occurs -/

section Occurs

/-- Six places: the ends `0`, `1` at the columns `0`, `100`, and all others in the column `50`; the lowest one, `4`, is outside the disc. -/
def sixGoalEndsBothOneCfg : Config 6 := ![!₂[0, 0], !₂[100, 0], !₂[50, -10], !₂[50, -20], !₂[50, -60], !₂[50, -30]]

theorem sixGoalEndsBothOne_cfg :
    (sixGoalEndsBothOneCfg 0 0 = 0 ∧ sixGoalEndsBothOneCfg 0 1 = 0) ∧ (sixGoalEndsBothOneCfg 1 0 = 100 ∧ sixGoalEndsBothOneCfg 1 1 = 0) ∧ (sixGoalEndsBothOneCfg 2 0 = 50 ∧ sixGoalEndsBothOneCfg 2 1 = -10) ∧
    (sixGoalEndsBothOneCfg 3 0 = 50 ∧ sixGoalEndsBothOneCfg 3 1 = -20) ∧ (sixGoalEndsBothOneCfg 4 0 = 50 ∧ sixGoalEndsBothOneCfg 4 1 = -60) ∧ (sixGoalEndsBothOneCfg 5 0 = 50 ∧ sixGoalEndsBothOneCfg 5 1 = -30) := by
  simp [sixGoalEndsBothOneCfg]

/-- **The hypotheses of `sixGoalEndsBothOne_one` on the ROUND can be met**, for every choice: a fair run of six robots of one colour whose first round is a way out of both ends, all four near before it, no low landing, all four in one column after it, and `Goal3` neither before nor after it.  The round is in the old residual `SixGoalEndsBothSharedLeft` and not in the new one.
It is a statement about ONE round: that the `Pair` stays for ever in this run is not claimed. -/
theorem sixGoalEndsBothOne_occurs {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ Pair (-1) (c 0) 0 1 ∧ Pair (-1) (c 1) 0 1 ∧
    (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ c 1 0 ≠ c 0 0 ∧ c 1 1 ≠ c 0 1 ∧ SixGoalEndsBothSharedOne (c 1) 0 1 ∧ SixGoalEndsBothSharedLeft (c 0) (c 1) 0 1 ∧ ¬ SixGoalEndsMovingSharedLeft (c 0) (c 1) 0 1 ∧
    ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsBothOne_cfg
  have inj : Function.Injective sixGoalEndsBothOneCfg := by
    intro i j hij
    have e0 := congrArg (fun y : P => y 0) hij
    have e1 := congrArg (fun y : P => y 1) hij
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [a0, b0, q0, l0, k0, y0] at e0; norm_num at e0; done)
      | (exfalso; simp only [q1, k1, l1, y1] at e1; norm_num at e1)
  have hr := fiveNextPair_isRun (col := fun _ : Fin 6 => (0 : Fin 1)) hχ SixGoalEndsThree.sixGoalEndsThree_twice sixGoalEndsBothMove_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) inj
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ (fun _ : Fin 6 => (0 : Fin 1)) sixGoalEndsBothMoveSched (fun _ _ => 1) sixGoalEndsBothOneCfg := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsBothOneCfg := by rw [hc]; rfl
  rw [← hc] at hr
  have rest : ∀ i, i ≠ 0 → i ≠ 1 → c 1 i = c 0 i := fun i h h1 => run_rounds_idle hr 0 i fun h' => h'.elim h h1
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
  have lb : (1 : ℝ) * c 0 1 0 < 1 * c 1 1 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0').2 ⟨Or.inr rfl, 4, by decide, by decide, ?_, ?_⟩
    · refine FiveLevel.sees_of_turn fun l h1 h2 => ?_
      unfold turn
      rw [b0, b1, k0, k1]
      rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a0, a1]; norm_num
      · exact absurd rfl h1
      · rw [q0, q1]; norm_num
      · rw [l0, l1]; norm_num
      · exact absurd rfl h2
      · rw [y0, y1]; norm_num
    · unfold Cap; rw [a0, b0, b1, k0, k1]; norm_num
  have la : (-1 : ℝ) * c 0 0 0 < -1 * c 1 0 0 := by
    refine (sixGoalEndsMove_outIff hχ hr P0).2 ⟨Or.inl rfl, 4, by decide, by decide, ?_, ?_⟩
    · refine FiveLevel.sees_of_turn fun l h1 h2 => ?_
      unfold turn
      rw [a0, a1, k0, k1]
      rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · rw [b0, b1]; norm_num
      · rw [q0, q1]; norm_num
      · rw [l0, l1]; norm_num
      · exact absurd rfl h2
      · rw [y0, y1]; norm_num
    · unfold Cap; rw [a0, a1, b0, k0, k1]; norm_num
  obtain ⟨P1, a1', -⟩ := sixGoalEndsMove_outTo hχ hr P0 la (by linarith)
  have P1 : Pair (-1) (c 1) 0 1 := P1
  have a1' : c 1 0 1 = 0 := a1'.trans a1
  have na : c 1 0 ≠ c 0 0 := fun h => by rw [h] at la; exact lt_irrefl _ la
  have nb : c 1 1 ≠ c 0 1 := fun h => by rw [h] at lb; exact lt_irrefl _ lb
  rw [a0] at la
  rw [b0] at lb
  have out : ¬ InDisc (c 0 0) (c 0 1) (c 0 4) := by rw [inDisc_iff (by rw [a0, b0]; norm_num), a0, a1, b0, k0, k1]; norm_num
  have i2 : (2 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have i4 : (4 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 (by decide)
  have col1 : ∀ v ∈ fiveQuietInner (0 : Fin 6) 1, c 1 v 0 = 50 := fun v hv => by
    obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    rw [rest v j0 j1]
    rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · exact q0
    · exact l0
    · exact k0
    · exact y0
  have one : SixGoalEndsBothSharedOne (c 1) 0 1 := fun v hv w hw => (col1 v hv).trans (col1 w hw).symm
  refine ⟨_, c, hr, P0, P1, fun v hv => ?_, ?_, na, nb, one, Or.inr ⟨na, nb, one⟩, ?_, FiveOutside.fiveOutside_goal P0 i4 out, ?_⟩
  · obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hv
    constructor <;> rcases sixGoalEndsMove_six v with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl j0
      | exact absurd rfl j1
      | (simp only [a0, a1, b0, q0, q1, l0, l1, k0, k1, y0, y1]; norm_num)
  · rintro ⟨z, hz, h, -⟩
    exact h (rest z (fiveQuiet_inner.1 hz).1 (fiveQuiet_inner.1 hz).2)
  · intro h
    rcases h.1.1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact na h
    · exact nb h
  · rintro (h | ⟨h, -⟩)
    · obtain ⟨a', b', D, hC⟩ := h
      have E : Ends (c 1) 0 1 := ⟨fiveQuiet_lt P1, fun i ia ib => fiveQuiet_strict P1 (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩
      obtain ⟨e1, e2⟩ := TwoGrid.ends_unique E (TwoGrid.diam_ends D)
      have := onCirc_of_onC D (hC 2)
      rw [e1, e2, onCirc_iff (fiveQuiet_lt P1)] at this
      rw [rest 2 (by decide) (by decide), a1', q0, q1] at this
      nlinarith
    · obtain ⟨i, j, h⟩ := h
      exact h rfl

end Occurs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothOne
