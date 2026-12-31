module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsBothOne
public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMovingFew

/-!
# Six robots: after a late way out `Goal3` comes before the `Pair` is lost

Hub task #8040 (continues #8015, `Opaque/SixGoalEndsBothOne.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.  It stays OPEN whether a `Pair` can stay for ever in a fair run without `Goal3`** (item (1) of the task), and item (3), low landings, is not treated.  Proved for every choice:

* **The hypothesis "the `Pair` stays for ever" is not needed any more.**  With all robots between the ends in the disc a `Pair` is not lost before `Goal3` (`_keep`).  So after ONE late way out of both ends `Goal3` comes, and the `Pair` stays until then (`_both`); all hypotheses are about that one round.
  The same for a late way out of one end, unless it is in `SixGoalEndsMovingFewLeft` (`_single`, `_out`).  In #8015 and before, the `Pair` was assumed in all later rounds.
* **The hypotheses of #8015 can hold together**: in one fair run the `Pair` stays in EVERY round, the first round is as in `sixGoalEndsBothOne_one`, and `Goal3` comes (`_meets`).  A team of one colour never loses a `Pair` (`_oneColour`).
* **What a run without `Goal3` does** (`_run`): an end goes in again and again; or one `Pair` stays for ever, and then low landings come again and again, or from some round on every way out is in `SixGoalEndsMovingFewLeft`.  It is no longer assumed that three of the four are always in the disc.  Whether any of the three cases occurs is OPEN.
* **The round in which a `Pair` is lost** (item (2)): who goes in, what it sees, and the next `Pair` within `2 n + 2` epochs (`_lost`).  How often this happens is OPEN.

"The disc" is the closed disc over the ends, "the circle" its boundary.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  "Way out": an end moves (`SixGoalEndsMoveRound`) while the `Pair` stays.  `Departure`: an end goes in.
"Near" (`SixGoalEndsEpochsNear`): the square of the depth is at most three times the distance of the ends times the distance to the column of each end.  A way out is called LATE if all four robots between the ends were near before it and no landing of this round is low (`SixGoalEndsReturnLow`).
`SixGoalEndsMovingFewLeft` (`SixGoalEndsMovingFew.lean`), a condition on the configurations before and after ONE round: exactly one end moves and three or four robots share the outermost column next to it after the round.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase.

## Status

Every theorem about a run has the hypothesis `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots) and, except `_colours`, `Chooser χ`.  They are not repeated.
"The round `s`" stands for: `Pair (-1)` of `a`, `b` before and after round `s`, all four near before it, no low landing in it.

| statement | theorem | status and hypotheses |
|---|---|---|
| **`Goal3` after one late way out of BOTH ends, and the `Pair` stays until then** | `sixGoalEndsPairStays_both` | PROVED for six robots.  The round `s`; both ends move in it.  Nothing about later rounds |
| the same if all four are in one column after it | `sixGoalEndsPairStays_one` | PROVED for six robots.  The round `s` without the condition on low landings; both ends move; one column after it |
| **the same after a late way out of ONE end, or the round is in `SixGoalEndsMovingFewLeft`** | `sixGoalEndsPairStays_single` | PROVED for six robots.  The round `s`; exactly one end moves |
| both together | `sixGoalEndsPairStays_out` | PROVED for six robots.  The round `s`; an end moves |
| `Goal3` comes and the `Pair` stays up to it | `SixGoalEndsPairStaysGoal` | DEFINED |
| **all in the disc: the `Pair` is there in the next round too** | `sixGoalEndsPairStays_keep` | PROVED for every `n`.  `Pair o`, all robots between the ends in the disc, not `Goal3` |
| **one colour: a `Pair` is never lost**, also after `Goal3` | `sixGoalEndsPairStays_oneColour` | PROVED for every `n`.  `Pair o` in round `r`, all robots of one colour |
| **an end that goes in sees two robots of different colours** | `sixGoalEndsPairStays_colours`, `_frame` | PROVED for every `n`.  `_colours`: `Pair o`, the end goes in.  `_frame`: in the frame of the end, one rule: the terminal test on its side, the rule sends it in |
| **the round in which the `Pair` is lost, and the next `Pair`** | `sixGoalEndsPairStays_lost` | PROVED for every `n`.  `Pair o` before the round, not the same `Pair` after it, no `Circle` before it.  The time to the next `Pair` is `FiveDepartureCount.fiveDepartureCount_next` |
| no end goes in: the same `Pair` | `sixGoalEndsPairStays_round` | PROVED for every `n`.  `Pair o`, no `Departure` in the round |
| **all hypotheses of `sixGoalEndsBothOne_one` in one run, the `Pair` in every round** | `sixGoalEndsPairStays_meets` | PROVED, an example for every choice (`Chooser χ`): one colour; `Goal3` not in rounds 0 and 1, and in a later one |
| **a run without `Goal3`, any start** | `sixGoalEndsPairStays_run` | PROVED for six robots.  Never `Goal3` from `T` on |
| a run without `Goal3` that keeps the `Pair` | `sixGoalEndsPairStays_fixed` | PROVED for six robots.  The same `Pair` from `T` on; never `Goal3` from `T` on |
| the same, always three in the disc: from some round on every way out is in `SixGoalEndsMovingFewLeft` | `sixGoalEndsPairStays_left` | PROVED for six robots.  The hypotheses of `_fixed`; at least three of the four in the disc in every round from `T` on |
| no end goes in from some round on: one `Pair` for ever | `sixGoalEndsPairStays_forever` | PROVED for six robots.  No `Departure` from `T` on |
| one colour, any start: one `Pair` for ever, and without `Goal3` the last two cases of `_run` | `sixGoalEndsPairStays_oneColourRun` | PROVED for six robots.  All robots of one colour |
| the residual lies in that of #8015 | `sixGoalEndsPairStays_smaller` | PROVED for six robots.  `SixGoalEndsMovingFewLeft` |
| it is strictly smaller, and `Goal3` comes in the example | `sixGoalEndsPairStays_strict` | PROVED, an example for every choice (`Chooser χ`): one colour, the first round.  What is taken out in general is settled by `_single`, for late ways out |
| one round of the states of `SixGoalEndsBothMove`, `BothShared`, `BothOne` | `sixGoalEndsPairStays_moveStep`, `_sharedStep`, `_oneStep` | PROVED.  Four robots between the ends; the state; not `Goal3`; `_oneStep` also `Pair (-1)` before the round |
| the rounds after a way out of one end, for any shape `At` | `sixGoalEndsPairStays_hist` | PROVED.  Four robots between the ends; `At` holds at the start, gives `Pair o`, all in the disc and no robot of the circle on a blind place, nobody leaves the disc in a round (`noExit`), and it passes to the next round (`next`) |
| `Goal3` if the `Pair` and "all in the disc" last as long as `Goal3` has not come | `sixGoalEndsPairStays_done` | PROVED for six robots.  That hypothesis (`A`), a robot between the ends |
| the ends named from the other side | `sixGoalEndsPairStays_swap` | PROVED |
| whether a `Pair` can stay for ever without `Goal3`; whether every fair run of six robots reaches `Goal3` | no name | OPEN |

## The proof

* **Who loses a `Pair`.**  An end goes in only if all that it sees is on the circle.  If nobody is outside the disc and it is not the full semicircle, somebody strictly inside is in its sight (`FiveDepartureCount.fiveDepartureCount_disc`).  So neither end goes in, and the same two are a `Pair` after the round.
* **So the `Pair` can be carried along.**  The files on late ways out show, round after round, that all four stay in the disc; for the round `r` they use the `Pair` only in the rounds `r` and `r + 1`.  The second now follows from the first.  The inductions are done again with "`Goal3` has not come yet" as their only condition on the run.
* **`Goal3` comes**, because without it an end moves again and again (`sixGoalEndsReturn_busy`), and ends with all others in the disc rest.  Up to the first such round the `Pair` is there.
* **Colours.**  The test by which an end goes in (`Leaves3`) asks for more than one colour in its sight, itself not counted.
* **A run without `Goal3`.**  If ends go in only finitely often, the next `Pair` (within 109 epochs, `sixGoalPair_all`) stays for ever.  If low landings end too, all four are near from some round on (`sixGoalEndsReturn_settle`), so each later way out is late, and `_out` applies.

Taken over with small changes: `_moveStep`, `_sharedStep`, `_oneStep`, `_hist` have the text of the theorems `_stay` of `SixGoalEndsBothMove`, `BothShared`, `BothOne`, `Shared`, whose hypothesis on all later rounds could not be met here; `_frame` begins as `fivePairRounds_leave`.  Candidates for a cleanup: those theorems `_stay` and `_goal` follow from the ones here.

## What is not covered

* **Item (1): whether a `Pair` can stay for ever in a fair run without `Goal3`.**  Neither such a run nor a proof that there is none.  In the run of `_meets` the `Pair` stays for ever and `Goal3` comes.
* **The residual of one end**, `SixGoalEndsMovingFewLeft`: three or four robots in the outermost column next to the only end that moved.  Neither excluded nor shown to happen for ever.
* **Low landings** (item (3)): whether they can come for ever.  `_both`, `_single`, `_out` ask that the round of the way out has none (`_one` does not).
* Ways out before which not all four are near: nothing is said about a single one of them.
* **Ends that go in again and again** (item (2)): no bound on their number, no run with infinitely many.  `_lost` says what the round looks like and when the next `Pair` comes, not where the four robots between the new ends are.  Only for one colour they are excluded.
* Losses of a `Pair` after the full semicircle (`_lost` asks for no `Circle`); so after `Goal3`, for two colours or more, nothing is said about how long the `Pair` stays.
* A bound on the number of epochs until `Goal3`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Other numbers of robots, except where "every `n`" is written.
* The algorithm as printed, and Theorem 1 of the paper.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairStays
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

noncomputable section

open Classical

/-! ## When a `Pair` is lost -/

section Loss

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {e f : Fin n} {r : ℕ}

/-- **An end that goes in sees two colours**, in its own frame: the colours count only the robots that it sees, not itself. -/
theorem sixGoalEndsPairStays_frame
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨ (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (h : o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 < o * q e 0) :
    ∃ i j, i ≠ e ∧ j ≠ e ∧ SeesOpaque q e i ∧ SeesOpaque q e j ∧ col i ≠ col j := by
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hsp := FiveInside.fiveInside_span hz
  have hL0 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 ≤ q e 0 := by
    have := Distinct.lowOf_le hz fun y : P => y 0
    show lowOf _ _ - _ * _ ≤ _
    simp only at this; linarith
  have hR0 : q e 0 ≤ farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
    have := Distinct.le_highOf hz fun y : P => y 0
    show _ ≤ highOf _ _ + _ * _
    simp only at this; linarith
  obtain ⟨A, B, d⟩ : ∃ A B, 1 < (viewAt A B (q e) (globalView col q e)).k := by
    unfold endRule5 at h
    rcases hT with ⟨rfl, hT⟩ | ⟨rfl, hT, hT'⟩
    · simp only [ite_eq_left hT] at h
      split_ifs at h with c2 c3
      · linarith
      · unfold endDest3 at h
        split_ifs at h with d
        · exact ⟨_, _, d.2.2.1⟩
        · exact absurd h (lt_irrefl _)
      · linarith
    · simp only [ite_eq_right hT'] at h
      split_ifs at h with c2 c3
      · linarith
      · unfold endDest3 at h
        split_ifs at h with d
        · exact ⟨_, _, d.2.2.1⟩
        · exact absurd h (lt_irrefl _)
      · linarith
  obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 d
  have key : ∀ x ∈ (viewAt A B (q e) (globalView col q e)).seen.image Prod.snd, ∃ i, i ≠ e ∧ SeesOpaque q e i ∧ col i = x := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw'
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
    exact ⟨i, h1, h2, rfl⟩
  obtain ⟨i, i1, i2, rfl⟩ := key x hx
  obtain ⟨j, j1, j2, rfl⟩ := key y hy
  exact ⟨i, j, i1, j1, i2, j2, xy⟩

/-- **An end of a `Pair` that goes in sees two robots of different colours**, for every number of robots. -/
theorem sixGoalEndsPairStays_colours (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (h : o * c (r + 1) e 0 < o * c r e 0) :
    ∃ i j, i ≠ e ∧ j ≠ e ∧ SeesOpaque (c r) e i ∧ SeesOpaque (c r) e j ∧ col i ≠ col j := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hσ : e ∈ σ r := by_contra fun k => by rw [run_rounds_idle hr r e k] at h; exact lt_irrefl _ h
  rw [es] at h
  obtain ⟨hv, e1⟩ := FiveInside.fiveInside_turn (χ := χ) (m := m) (col := col) (hr.inj r) (FiveInside.fiveInside_broad H) H.ho H.he hs hσ
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  rw [e1, e3] at h
  obtain ⟨i, j, i1, j1, i2, j2, ij⟩ := sixGoalEndsPairStays_frame hv (by rw [flip_zero', e2]; exact h)
  exact ⟨i, j, i1, j1, (sees_flip (hs e) (c r) e i).1 i2, (sees_flip (hs e) (c r) e j).1 j2, ij⟩

/-- Without an end that goes in the same two robots are a `Pair` after the round. -/
theorem sixGoalEndsPairStays_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (D : ¬ Departure (c r) (c (r + 1))) : Pair o (c (r + 1)) e f := by
  refine (FiveInside.fiveInside_pair hχ hr H (not_lt.1 fun h => D ⟨o, e, H.ho, H.he, h⟩) (not_lt.1 fun h => ?_)).1
  exact D ⟨-o, f, H.ho.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h], H.hf, by linarith⟩

/-- **With all robots between the ends in the disc a `Pair` is not lost before `Goal3`**, for every number of robots and of colours. -/
theorem sixGoalEndsPairStays_keep (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (D : ∀ v, v ≠ e → v ≠ f → InDisc (c r e) (c r f) (c r v)) (nG : ¬ Goal3 n m col (c r)) : Pair o (c (r + 1)) e f :=
  sixGoalEndsPairStays_round hχ hr H (FiveDepartureCount.fiveDepartureCount_disc hχ hr H (fun j h1 h2 => (sixGoalEndsMove_cap H.ho _).2 (FiveToSemicircle.fiveToSemicircle_disc.1 (D j h1 h2))) fun h => nG (Or.inl h))

/-- **The round in which a `Pair` is lost before the full semicircle, and what follows it.**  An end `g` of it goes in; all that `g` sees is on the circle; `g` sees two colours; a robot that `g` does not see is outside the disc; and a `Pair` comes again within `2 n + 2` epochs, with no end going in before it. -/
theorem sixGoalEndsPairStays_lost (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (L : ¬ Pair o (c (r + 1)) e f) (nC : ¬ Circle (c r)) :
    (∃ o' g h, ((o' = o ∧ g = e ∧ h = f) ∨ (o' = -o ∧ g = f ∧ h = e)) ∧ o' * c (r + 1) g 0 < o' * c r g 0 ∧ (∀ j, j ≠ g → SeesOpaque (c r) g j → FiveAfterBoth.fiveAfterBothIn o' (c r) g h (c r j) = 0) ∧
      (∃ i j, i ≠ g ∧ j ≠ g ∧ SeesOpaque (c r) g i ∧ SeesOpaque (c r) g j ∧ col i ≠ col j) ∧ ∃ z, z ≠ g ∧ z ≠ h ∧ ¬ SeesOpaque (c r) g z ∧ ¬ InDisc (c r g) (c r h) (c r z)) ∧
    ∃ v a b, r + 1 ≤ v ∧ Pair (-1) (c v) a b ∧ (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧ ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v ≤ T := by
  have D : Departure (c r) (c (r + 1)) := by_contra fun D => L (sixGoalEndsPairStays_round hχ hr H D)
  refine ⟨?_, FiveDepartureCount.fiveDepartureCount_next hχ hr H D⟩
  have key : ∀ {o' : ℝ} {g h : Fin n}, Pair o' (c r) g h → o' * c (r + 1) g 0 < o' * c r g 0 → (∀ j, j ≠ g → SeesOpaque (c r) g j → FiveAfterBoth.fiveAfterBothIn o' (c r) g h (c r j) = 0) ∧
      (∃ i j, i ≠ g ∧ j ≠ g ∧ SeesOpaque (c r) g i ∧ SeesOpaque (c r) g j ∧ col i ≠ col j) ∧ ∃ z, z ≠ g ∧ z ≠ h ∧ ¬ SeesOpaque (c r) g z ∧ ¬ InDisc (c r g) (c r h) (c r z) := fun {o' g h} H h1 => by
    obtain ⟨-, S, -, z, z1, z2, z3, z4⟩ := sixGoalEndsMove_inWhen hχ hr H h1 nC
    exact ⟨S, sixGoalEndsPairStays_colours hr H h1, z, z1, z2, z3, fun k => z4 (FiveToSemicircle.fiveToSemicircle_disc.1 k)⟩
  by_cases h1 : o * c (r + 1) e 0 < o * c r e 0
  · exact ⟨o, e, f, Or.inl ⟨rfl, rfl, rfl⟩, h1, key H h1⟩
  by_cases h2 : -o * c (r + 1) f 0 < -o * c r f 0
  · exact ⟨-o, f, e, Or.inr ⟨rfl, rfl, rfl⟩, h2, key (Pair.swap H) h2⟩
  · exact absurd (FiveInside.fiveInside_pair hχ hr H (not_lt.1 h1) (by linarith)).1 L

/-- **A team of one colour never loses a `Pair`**, for every number of robots, before and after `Goal3`. -/
theorem sixGoalEndsPairStays_oneColour (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (one : ∀ i j, col i = col j) (H : Pair o (c r) e f) : ∀ t, r ≤ t → Pair o (c t) e f := fun t h => by
  induction t, h using Nat.le_induction with
  | base => exact H
  | succ t h ih =>
    refine (FiveInside.fiveInside_pair hχ hr ih (not_lt.1 fun h1 => ?_) (not_lt.1 fun h1 => ?_)).1
    · obtain ⟨i, j, -, -, -, -, ij⟩ := sixGoalEndsPairStays_colours hr ih h1
      exact ij (one i j)
    · obtain ⟨i, j, -, -, -, -, ij⟩ := sixGoalEndsPairStays_colours hr (Pair.swap ih) (show -o * _ < -o * _ by linarith)
      exact ij (one i j)

end Loss

/-! ## One round of the states after a late way out, without the `Pair` after it as a hypothesis -/

section Steps

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {W δ ρ o : ℝ} {a b e f i j y : Fin n} {p0 : Config n} {r u : ℕ}

/-- One round of the state of `SixGoalEndsBothMove.lean`; the text is that of `sixGoalEndsBothMove_stay`. -/
theorem sixGoalEndsPairStays_moveStep (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (T : SixGoalEndsBothMoveState W δ ρ p0 (c r) a b i j) (nG : ¬ Goal3 n m col (c r)) :
    SixGoalEndsBothMoveState W δ ρ p0 (c (r + 1)) a b i j := by
  obtain ⟨S, T⟩ := T
  have K := sixGoalEndsPairStays_keep hχ hr S.H S.D nG
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨ea, eb⟩ := sixGoalEndsLate_endsRest hχ hr S.H K S.D (fiveQuiet_inner.1 hy)
  obtain ⟨s, hs, es⟩ := hr.step r
  have R : SixGoalEveryStartRound χ col (σ r) s (-1) (c r) (c (r + 1)) a b := ⟨hχ, hr.inj r, hs, es, S.H, K, ea, eb⟩
  have ins := sixGoalEndsLate_loose S.H S.D nG
  have st : ∀ v, v ≠ a → v ≠ b → InDisc (c r a) (c r b) (c (r + 1) v) ∧ (ρ ≤ c (r + 1) v 0 - c r a 0 ∧ ρ ≤ c r b 0 - c (r + 1) v 0) := fun v v1 v2 => by
    rcases T with ⟨F, L⟩ | ⟨dead, L⟩
    · exact F.stays S R ins four L ⟨v1, v2⟩
    · exact (S.deadStays R ins dead L ⟨v1, v2⟩).1
  have C : SixGoalInsideMovesClean χ col (σ r) s (-1) (c r) (c (r + 1)) a b := ⟨R, hr.inj (r + 1), four, S.D, fun v v1 v2 => (st v v1 v2).1, ins, fun v v1 v2 v3 v4 => absurd v4 (S.irr v v1 v2 v3)⟩
  refine ⟨S.next C fun v v1 v2 => (st v v1 v2).2, ?_⟩
  rcases T with ⟨F, L⟩ | ⟨dead, L⟩
  · by_cases N : ∀ v, v ≠ a → v ≠ b → SixGoalInsideNear (c r) v (c (r + 1) v)
    · exact Or.inl ⟨F.next S.W0 C N, F.flat S C N L⟩
    · push Not at N
      obtain ⟨x, x1, x2, far⟩ := N
      exact Or.inr (F.enter S C L ⟨x1, x2⟩ far)
  · exact Or.inr ⟨C.dead dead, L.next S C dead⟩

/-- One round of the state of `SixGoalEndsBothShared.lean`; the text is that of `sixGoalEndsBothShared_stay`. -/
theorem sixGoalEndsPairStays_sharedStep (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (T : SixGoalEndsBothSharedState W ρ p0 (c r) a b) (nG : ¬ Goal3 n m col (c r)) :
    SixGoalEndsBothSharedState W ρ p0 (c (r + 1)) a b := by
  obtain ⟨S, T⟩ := T
  have P := sixGoalEndsPairStays_keep hχ hr S.H S.D nG
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨ea, eb⟩ := sixGoalEndsLate_endsRest hχ hr S.H P S.D (fiveQuiet_inner.1 hy)
  obtain ⟨s, hs, es⟩ := hr.step r
  have R : SixGoalEveryStartRound χ col (σ r) s (-1) (c r) (c (r + 1)) a b := ⟨hχ, hr.inj r, hs, es, S.H, P, ea, eb⟩
  have ins := sixGoalEndsLate_loose S.H S.D nG
  have st : ∀ v, v ≠ a → v ≠ b → InDisc (c r a) (c r b) (c (r + 1) v) ∧ (ρ ≤ c (r + 1) v 0 - c r a 0 ∧ ρ ≤ c r b 0 - c (r + 1) v 0) := fun v v1 v2 => by
    rcases T with K | ⟨dead, L⟩
    · exact K.stays S R ins four ⟨v1, v2⟩
    · exact L.stays S R ins four dead ⟨v1, v2⟩
  have C : SixGoalInsideMovesClean χ col (σ r) s (-1) (c r) (c (r + 1)) a b := ⟨R, hr.inj (r + 1), four, S.D, fun v v1 v2 => (st v v1 v2).1, ins, fun v v1 v2 v3 v4 => absurd v4 (S.irr v v1 v2 v3)⟩
  refine ⟨S.next C fun v v1 v2 => (st v v1 v2).2, ?_⟩
  rcases T with K | ⟨dead, L⟩
  · by_cases N : ∀ v ∈ fiveQuietInner a b, SixGoalInsideNear (c r) v (c (r + 1) v)
    · exact Or.inl (K.next S C N)
    · push Not at N
      obtain ⟨x, hx, far⟩ := N
      exact Or.inr (K.enter S C (fiveQuiet_inner.1 hx) far)
  · exact Or.inr ⟨C.dead dead, L.next S C dead⟩

/-- One round of the state of `SixGoalEndsBothOne.lean`, with the `Pair` after it. -/
theorem sixGoalEndsPairStays_oneStep (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (S : SixGoalEndsBothOneState (c r) a b) (H : Pair (-1) (c r) a b) (nG : ¬ Goal3 n m col (c r)) :
    SixGoalEndsBothOneState (c (r + 1)) a b ∧ Pair (-1) (c (r + 1)) a b := by
  have D := S.disc
  have K := sixGoalEndsPairStays_keep hχ hr H D nG
  refine ⟨?_, K⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨ea, eb⟩ := sixGoalEndsLate_endsRest hχ hr H K D (fiveQuiet_inner.1 hy)
  obtain ⟨t, hs, es⟩ := hr.step r
  have R : SixGoalEveryStartRound χ col (σ r) t (-1) (c r) (c (r + 1)) a b := ⟨hχ, hr.inj r, hs, es, H, K, ea, eb⟩
  have ins := sixGoalEndsLate_loose H D nG
  rcases S with ⟨d, p0, S⟩ | ⟨W, ρ, p0, S⟩ | ⟨w, η, p0, S⟩
  · exact S.next R (hr.inj (r + 1)) ins four
  · exact Or.inr (Or.inl ⟨W, ρ, p0, sixGoalEndsPairStays_sharedStep hχ hr four S nG⟩)
  · exact Or.inr (Or.inr ⟨w, η, p0, S.next R (hr.inj (r + 1)) ins four⟩)

/-- **After a way out of one end**, for any shape `At` of the rounds that passes from round to round: it lasts, and with it the `Pair`, as long as `Goal3` does not come.  The text is that of `sixGoalEndsShared_stay`. -/
theorem sixGoalEndsPairStays_hist {At : Config n → Prop} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner e f).card = 4) (hy : y ≠ e ∧ y ≠ f) (base : At (c u))
    (get : ∀ p, At p → Pair o p e f ∧ (∀ v, v ≠ e → v ≠ f → InDisc (p e) (p f) (p v)) ∧ ∀ v, v ≠ e → v ≠ f → OnCirc (p e) (p f) (p v) → ¬ FiveSingleBlindRat (p e) (p f) (p v))
    (noExit : ∀ r, u ≤ r → (∀ t, u ≤ t → t ≤ r → At (c t)) → Pair o (c (r + 1)) e f → (SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) → c (r + 1) e = c r e → ∀ z, z ≠ e ∧ z ≠ f → InDisc (c r e) (c r f) (c (r + 1) z))
    (next : ∀ (τ : Set (Fin n)) (s : Fin n → ℝ) (p q : Config n), At p → SixGoalInsideMovesClean χ col τ s o p q e f → At q ∧ ((∀ v, v ≠ e → v ≠ f → SixGoalInsideNear p v (q v)) ∨ SixGoalInsideMovesDead q e f)) :
    ∀ r, u ≤ r → (∀ t, u ≤ t → t < r → ¬ Goal3 n m col (c t)) → (∀ t, u ≤ t → t ≤ r → At (c t)) ∧ (SixGoalEndsLateHist χ col σ o c e f u r ∨ SixGoalInsideMovesDead (c r) e f) := fun r h => by
  induction r, h using Nat.le_induction with
  | base => exact fun _ => ⟨fun t h1 h2 => by rw [le_antisymm h2 h1]; exact base, Or.inl fun t h1 h2 => by omega⟩
  | succ r h ih =>
    intro nG
    obtain ⟨R, Q⟩ := ih fun t h1 h2 => nG t h1 (by omega)
    have Rr := R r h le_rfl
    obtain ⟨H, D, irr⟩ := get _ Rr
    have nr := nG r h (by omega)
    have K := sixGoalEndsPairStays_keep hχ hr H D nr
    obtain ⟨ee, ef⟩ := sixGoalEndsLate_endsRest hχ hr H K D hy
    obtain ⟨s, hs, es⟩ := hr.step r
    have C : SixGoalInsideMovesClean χ col (σ r) s o (c r) (c (r + 1)) e f := ⟨⟨hχ, hr.inj r, hs, es, H, K, ee, ef⟩, hr.inj (r + 1), four, D,
      fun z z1 z2 => noExit r h R K Q ee z ⟨z1, z2⟩, sixGoalEndsLate_loose H D nr, fun v v1 v2 v3 v4 => absurd v4 (irr v v1 v2 v3)⟩
    obtain ⟨N, K⟩ := next _ _ _ _ Rr C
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

end Steps

/-! ## Six robots: `Goal3` comes before the `Pair` is lost -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b e f y : Fin 6} {o : ℝ} {s u T : ℕ}

/-- **`Goal3` comes at some round from `u` on, and `a`, `b` are a `Pair` in every round from `u` up to it.** -/
def SixGoalEndsPairStaysGoal (col : Fin 6 → Fin m) (c : ℕ → Config 6) (a b : Fin 6) (u : ℕ) : Prop :=
  ∃ r, u ≤ r ∧ Goal3 6 m col (c r) ∧ ∀ t, u ≤ t → t ≤ r → Pair (-1) (c t) a b

/-- If the ends are a `Pair` with all others in the disc as long as `Goal3` has not come, then `Goal3` comes. -/
theorem sixGoalEndsPairStays_done (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hy : y ≠ e ∧ y ≠ f)
    (A : ∀ r, u ≤ r → (∀ t, u ≤ t → t < r → ¬ Goal3 6 m col (c t)) → Pair o (c r) e f ∧ ∀ v, v ≠ e → v ≠ f → InDisc (c r e) (c r f) (c r v)) :
    ∃ r, u ≤ r ∧ Goal3 6 m col (c r) ∧ ∀ t, u ≤ t → t ≤ r → Pair o (c t) e f := by
  have ex : ∃ r, u ≤ r ∧ Goal3 6 m col (c r) := by
    by_contra never
    push Not at never
    obtain ⟨r, hr1, Mr⟩ := sixGoalEndsReturn_busy hχ hr never u le_rfl
    obtain ⟨H, D⟩ := A r hr1 fun t h _ => never t h
    rw [sixGoalEndsMove_who H] at Mr
    obtain ⟨h1, h2⟩ := sixGoalEndsLate_endsRest hχ hr H (sixGoalEndsPairStays_keep hχ hr H D (never r hr1)) D hy
    exact Mr.elim (fun h => h h1) fun h => h h2
  obtain ⟨h1, h2⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, h1, h2, fun t t1 t2 => (A t t1 fun x x1 x2 g => Nat.find_min ex (lt_of_lt_of_le x2 t2) ⟨x1, g⟩).1⟩

/-- The same with the ends named from the other side. -/
theorem sixGoalEndsPairStays_swap (h : ∃ r, u ≤ r ∧ Goal3 6 m col (c r) ∧ ∀ t, u ≤ t → t ≤ r → Pair 1 (c t) b a) : SixGoalEndsPairStaysGoal col c a b u := by
  obtain ⟨r, h1, h2, h3⟩ := h
  exact ⟨r, h1, h2, fun t t1 t2 => Pair.swap (h3 t t1 t2)⟩

/-- **A late way out of BOTH ends after which all four are in one column: `Goal3` comes, and the `Pair` stays until then.**  All hypotheses are about the one round `s`. -/
theorem sixGoalEndsPairStays_one (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v))
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) (I : SixGoalEndsBothSharedOne (c (s + 1)) a b) : SixGoalEndsPairStaysGoal col c a b (s + 1) := by
  have four := sixGoalEndsNever_card H.ne.symm
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  obtain ⟨d, S⟩ := sixGoalEndsBothOne_begin hχ hr H K four N ma mb I
  have A : ∀ r, s + 1 ≤ r → (∀ t, s + 1 ≤ t → t < r → ¬ Goal3 6 m col (c t)) → SixGoalEndsBothOneState (c r) a b ∧ Pair (-1) (c r) a b := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => ⟨Or.inl ⟨d, _, S⟩, K⟩
    | succ r h ih =>
      intro nG
      obtain ⟨S, P⟩ := ih fun t h1 h2 => nG t h1 (by omega)
      exact sixGoalEndsPairStays_oneStep hχ hr four S P (nG r h (by omega))
  exact sixGoalEndsPairStays_done hχ hr (fiveQuiet_inner.1 hg) fun r h nG => ⟨(A r h nG).2, (A r h nG).1.disc⟩

/-- **A late way out of BOTH ends: `Goal3` comes, and the `Pair` stays until then.**  All hypotheses are about the one round `s`: the two are a `Pair` before and after it, all four are near before it, none of its landings is low, both ends move. -/
theorem sixGoalEndsPairStays_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (ma : c (s + 1) a ≠ c s a) (mb : c (s + 1) b ≠ c s b) : SixGoalEndsPairStaysGoal col c a b (s + 1) := by
  by_cases I : SixGoalEndsBothSharedOne (c (s + 1)) a b
  · exact sixGoalEndsPairStays_one hχ hr H K N ma mb I
  have four := sixGoalEndsNever_card H.ne.symm
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (fiveQuietInner a b).card by omega)
  by_cases single : SixGoalEndsLateSingle (c (s + 1)) a b
  · obtain ⟨W, δ, ρ, i, j, S⟩ := sixGoalEndsBothMove_begin hχ hr four H K N L ma mb single
    have A : ∀ r, s + 1 ≤ r → (∀ t, s + 1 ≤ t → t < r → ¬ Goal3 6 m col (c t)) → SixGoalEndsBothMoveState W δ ρ (c (s + 1)) (c r) a b i j := fun r h => by
      induction r, h using Nat.le_induction with
      | base => exact fun _ => S
      | succ r h ih => exact fun nG => sixGoalEndsPairStays_moveStep hχ hr four (ih fun t h1 h2 => nG t h1 (by omega)) (nG r h (by omega))
    exact sixGoalEndsPairStays_done hχ hr (fiveQuiet_inner.1 hg) fun r h nG => ⟨(A r h nG).1.H, (A r h nG).1.D⟩
  obtain ⟨v, hv, w, hw, vw, same⟩ : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, v ≠ w ∧ c (s + 1) v 0 = c (s + 1) w 0 := by
    by_contra no
    push Not at no
    obtain ⟨i, hi, oi⟩ := (fiveQuietInner a b).exists_min_image (fun v => c (s + 1) v 0) ⟨g, hg⟩
    obtain ⟨j, hj, oj⟩ := (fiveQuietInner a b).exists_max_image (fun v => c (s + 1) v 0) ⟨g, hg⟩
    exact single ⟨⟨i, hi, fun v hv h => lt_of_le_of_ne (oi v hv) (no i hi v hv h.symm)⟩, j, hj, fun v hv h => lt_of_le_of_ne (oj v hv) (no v hv j hj h)⟩
  have two : ∃ v ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, c (s + 1) v 0 ≠ c (s + 1) w 0 := by
    unfold SixGoalEndsBothSharedOne at I; push Not at I; exact I
  obtain ⟨W, S⟩ := sixGoalEndsBothShared_begin hχ hr H K four N L ma mb (fiveQuiet_inner.1 hv) (fiveQuiet_inner.1 hw) vw same two
  have A : ∀ r, s + 1 ≤ r → (∀ t, s + 1 ≤ t → t < r → ¬ Goal3 6 m col (c t)) → SixGoalEndsBothSharedState W (3 * W) (c (s + 1)) (c r) a b := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => S
    | succ r h ih => exact fun nG => sixGoalEndsPairStays_sharedStep hχ hr four (ih fun t h1 h2 => nG t h1 (by omega)) (nG r h (by omega))
  exact sixGoalEndsPairStays_done hχ hr (fiveQuiet_inner.1 hg) fun r h nG => ⟨(A r h nG).1.H, (A r h nG).1.D⟩

/-- **A late way out of ONE end: `Goal3` comes, and the `Pair` stays until then, or the round is in `SixGoalEndsMovingFewLeft`** (three or four robots share the column next to the end that moved).  All hypotheses are about the one round `s`. -/
theorem sixGoalEndsPairStays_single (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsLateOneEnd (c s) (c (s + 1)) a b) : SixGoalEndsPairStaysGoal col c a b (s + 1) ∨ SixGoalEndsMovingFewLeft (c s) (c (s + 1)) a b := by
  have four := sixGoalEndsNever_card H.ne.symm
  have four' : (fiveQuietInner b a).card = 4 := by rw [sixGoalInsideMoves_innerSwap]; exact four
  have K' : Pair 1 (c (s + 1)) b a := by have := Pair.swap K; rwa [neg_neg] at this
  by_cases I : SixGoalEndsSharedFree (c s) (c (s + 1)) a b
  · left
    have key : ∀ {o κ W : ℝ} {e f j : Fin 6}, (fiveQuietInner e f).card = 4 → Pair o (c (s + 1)) e f → SixGoalEndsSharedStart κ W o (c (s + 1)) e f j → ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) ∧ ∀ t, s + 1 ≤ t → t ≤ r → Pair o (c t) e f := fun {o κ W e f j} four K S => by
      refine sixGoalEndsPairStays_done hχ hr S.ji fun r h nG => ?_
      have R := (sixGoalEndsPairStays_hist (At := fun p => SixGoalEndsLateAt W o (c (s + 1)) p e f j) hχ hr four S.ji (S.at K) (fun p R => ⟨R.H, R.D, R.irr⟩)
        (fun r h R P Q ee z hz => sixGoalEndsShared_noExit hχ hr four S h R P Q ee hz) (fun _ _ _ _ R C => S.next K R C) r h nG).1 r h le_rfl
      exact ⟨R.H, R.D⟩
    obtain ⟨κ, W, j, S | S⟩ := sixGoalEndsShared_begin hχ hr four H K N L M I
    · exact key four K S
    · exact sixGoalEndsPairStays_swap (key four' K' S)
  by_cases F : SixGoalEndsMovingThreeFar (c s) (c (s + 1)) a b
  · left
    have key : ∀ {o W : ℝ} {e f i j : Fin 6}, (fiveQuietInner e f).card = 4 → Pair o (c (s + 1)) e f → SixGoalEndsMovingThreeStart W o (c (s + 1)) e f i j → ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) ∧ ∀ t, s + 1 ≤ t → t ≤ r → Pair o (c t) e f := fun {o W e f i j} four K S => by
      refine sixGoalEndsPairStays_done hχ hr S.ai fun r h nG => ?_
      have R := (sixGoalEndsPairStays_hist (At := fun p => SixGoalEndsMovingThreeAt W o (c (s + 1)) p e f i j) hχ hr four S.ai (S.at K) (fun p R => ⟨R.H, R.D, R.irr⟩)
        (fun r h R P Q ee z hz => sixGoalEndsMovingThree_noExit hχ hr four S h R P Q ee hz) (fun _ _ _ _ R C => R.next S C) r h nG).1 r h le_rfl
      exact ⟨R.H, R.D⟩
    obtain ⟨W, i, j, S | S⟩ := sixGoalEndsMovingThree_begin hχ hr four H K N L M F
    · exact key four K S
    · exact sixGoalEndsPairStays_swap (key four' K' S)
  have left : SixGoalEndsMovingThreeLeft (c s) (c (s + 1)) a b := ⟨⟨⟨M, I⟩, fun h => F (sixGoalEndsMovingThree_wider H h)⟩, F⟩
  by_cases two : SixGoalEndsMovingThreeTwo (c s) (c (s + 1)) a b
  · left
    have key : ∀ {o W : ℝ} {e f i j : Fin 6}, (fiveQuietInner e f).card = 4 → Pair o (c (s + 1)) e f → SixGoalEndsMovingFewStart W o (c (s + 1)) e f i j → ∃ r, s + 1 ≤ r ∧ Goal3 6 m col (c r) ∧ ∀ t, s + 1 ≤ t → t ≤ r → Pair o (c t) e f := fun {o W e f i j} four K S => by
      refine sixGoalEndsPairStays_done hχ hr S.ai fun r h nG => ?_
      have R := (sixGoalEndsPairStays_hist (At := fun p => SixGoalEndsMovingFewAt W o (c (s + 1)) p e f i j) hχ hr four S.ai (S.at K) (fun p R => ⟨R.H, R.D, R.irr⟩)
        (fun r h R P Q ee z hz => sixGoalEndsMovingFew_noExit hχ hr four S h R P Q ee hz) (fun _ _ _ _ R C => R.next S C) r h nG).1 r h le_rfl
      exact ⟨R.H, R.D⟩
    obtain ⟨W, i, j, S | S⟩ := sixGoalEndsMovingFew_begin hχ hr four H K N L M two (sixGoalEndsMovingThree_few hχ hr H K left two)
    · exact key four K S
    · exact sixGoalEndsPairStays_swap (key four' K' S)
  · exact Or.inr ⟨left, two⟩

/-- **A late way out, of one end or of both**: `Goal3` comes, and the `Pair` stays until then, or the round is in `SixGoalEndsMovingFewLeft`.  Nothing is asked of later rounds. -/
theorem sixGoalEndsPairStays_out (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c s) a b) (K : Pair (-1) (c (s + 1)) a b) (N : ∀ v ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c s a) (c s b) (c s v)) (L : ¬ SixGoalEndsReturnLow (c s) (c (s + 1)) a b)
    (M : SixGoalEndsMoveRound (c s) (c (s + 1))) : SixGoalEndsPairStaysGoal col c a b (s + 1) ∨ SixGoalEndsMovingFewLeft (c s) (c (s + 1)) a b := by
  by_cases ma : c (s + 1) a = c s a <;> by_cases mb : c (s + 1) b = c s b
  · exact (((sixGoalEndsMove_who H).1 M).elim (fun h => h ma) fun h => h mb).elim
  · exact sixGoalEndsPairStays_single hχ hr H K N L (Or.inl ⟨ma, mb⟩)
  · exact sixGoalEndsPairStays_single hχ hr H K N L (Or.inr ⟨ma, mb⟩)
  · exact Or.inl (sixGoalEndsPairStays_both hχ hr H K N L ma mb)

/-! ## Runs without `Goal3` -/

/-- **A run that keeps the `Pair` for ever and never reaches `Goal3`**: low landings come again and again, or from some round on every way out is in `SixGoalEndsMovingFewLeft`.  How many robots are in the disc is not asked. -/
theorem sixGoalEndsPairStays_fixed (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ S, ∃ r, S ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b) ∨ ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsMovingFewLeft (c r) (c (r + 1)) a b := by
  by_cases h : ∀ S, ∃ r, S ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨S, hS⟩ := h
  have busy := sixGoalEndsReturn_busy hχ hr never
  obtain ⟨V, hV, G⟩ := sixGoalEndsReturn_settle (T := max S T) hχ hr (sixGoalEndsNever_card (P T le_rfl).ne.symm).le (fun r h => P r ((le_max_right _ _).trans h)) (fun U h => busy U ((le_max_right _ _).trans h)) fun r h => hS r ((le_max_left _ _).trans h)
  have TV : T ≤ V := (le_max_right _ _).trans hV
  refine ⟨V, TV, fun r h M => ?_⟩
  refine (sixGoalEndsPairStays_out hχ hr (P r (by omega)) (P (r + 1) (by omega)) (G r h).1 (hS r ((le_max_left _ _).trans (hV.trans h))) M).resolve_left ?_
  rintro ⟨t, t1, t2, -⟩
  exact never t (by omega) t2

/-- **The same with always at least three of the four in the disc**: from some round on every way out is in `SixGoalEndsMovingFewLeft`. -/
theorem sixGoalEndsPairStays_left (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (P : ∀ r, T ≤ r → Pair (-1) (c r) a b) (three : ∀ r, T ≤ r → 3 ≤ (sixGoalEndsExitIn (c r) a b).card) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    ∃ S, T ≤ S ∧ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsMovingFewLeft (c r) (c (r + 1)) a b := by
  have ab : a ≠ b := (P T le_rfl).ne.symm
  refine (sixGoalEndsPairStays_fixed hχ hr P never).resolve_left fun h => ?_
  obtain ⟨r, r1, r2⟩ := h T
  exact sixGoalEndsReturn_noLow hχ hr (sixGoalEndsNever_card ab).le (P r r1) (P (r + 1) (by omega)) (sixGoalEndsReturn_one ab (three r r1)) (sixGoalEndsReturn_one ab (three (r + 1) (by omega))) r2

/-- A run in which no end goes in from some round on has one `Pair` for ever. -/
theorem sixGoalEndsPairStays_forever (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (D : ∀ r, T ≤ r → ¬ Departure (c r) (c (r + 1))) : ∃ a b S, T ≤ S ∧ ∀ r, S ≤ r → Pair (-1) (c r) a b := by
  obtain ⟨V, hV⟩ := exists_epochsBetween hr.ssync.2 109 T
  obtain ⟨x, x1, -, o, e, f, P0⟩ := SixGoalPair.sixGoalPair_all hχ m col σ c hr T V trivial hV
  obtain ⟨a, b, P⟩ := FiveDepartureCount.fiveDepartureCount_left P0
  refine ⟨a, b, x, x1, fun r h => ?_⟩
  induction r, h using Nat.le_induction with
  | base => exact P
  | succ r h ih => exact sixGoalEndsPairStays_round hχ hr ih (D r (by omega))

/-- **What a fair run of six robots does that never reaches `Goal3`**, from every start: an end goes in again and again; or one `Pair` stays for ever, and then low landings come again and again or from some round on every way out is in `SixGoalEndsMovingFewLeft`. -/
theorem sixGoalEndsPairStays_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) ∨ ∃ a b S, T ≤ S ∧ (∀ r, S ≤ r → Pair (-1) (c r) a b) ∧
      ((∀ U, ∃ r, U ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b) ∨ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsMovingFewLeft (c r) (c (r + 1)) a b) := by
  by_cases h : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨S0, hS⟩ := h
  obtain ⟨a, b, S, h1, P⟩ := sixGoalEndsPairStays_forever (T := max S0 T) hχ hr fun r h => hS r ((le_max_left _ _).trans h)
  have TS : T ≤ S := (le_max_right _ _).trans h1
  rcases sixGoalEndsPairStays_fixed hχ hr P (fun r h => never r (by omega)) with g | ⟨S', g1, g⟩
  · exact ⟨a, b, S, TS, P, Or.inl g⟩
  · exact ⟨a, b, S', by omega, fun r h => P r (by omega), Or.inr g⟩

/-- **One colour**: from every start a `Pair` comes that stays for ever, so a run without `Goal3` has low landings again and again, or from some round on every way out is in `SixGoalEndsMovingFewLeft`. -/
theorem sixGoalEndsPairStays_oneColourRun (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (one : ∀ i j, col i = col j) :
    ∃ a b S, (∀ r, S ≤ r → Pair (-1) (c r) a b) ∧ ((∀ r, S ≤ r → ¬ Goal3 6 m col (c r)) →
      (∀ U, ∃ r, U ≤ r ∧ SixGoalEndsReturnLow (c r) (c (r + 1)) a b) ∨ ∃ S', S ≤ S' ∧ ∀ r, S' ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) → SixGoalEndsMovingFewLeft (c r) (c (r + 1)) a b) := by
  obtain ⟨V, hV⟩ := exists_epochsBetween hr.ssync.2 109 0
  obtain ⟨x, -, -, o, e, f, P0⟩ := SixGoalPair.sixGoalPair_all hχ m col σ c hr 0 V trivial hV
  obtain ⟨a, b, P⟩ := FiveDepartureCount.fiveDepartureCount_left P0
  have P := sixGoalEndsPairStays_oneColour hχ hr one P
  exact ⟨a, b, x, P, fun never => sixGoalEndsPairStays_fixed hχ hr P never⟩

/-- The residual used here lies in the one of #8015. -/
theorem sixGoalEndsPairStays_smaller {p q : Config 6} (h : SixGoalEndsMovingFewLeft p q a b) : SixGoalEndsMovingSharedLeft p q a b := h.1.1

end Six

/-! ## The hypotheses of #8015 hold together -/

section Occurs

/-- **All hypotheses of `sixGoalEndsBothOne_one` hold together in one fair run, the `Pair` in EVERY round**, for every choice: six robots of one colour, whose first round is a late way out of both ends after which all four are in one column.  `Goal3` holds neither before nor after this round, and it comes later. -/
theorem sixGoalEndsPairStays_meets {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ (∀ r, Pair (-1) (c r) 0 1) ∧
    (∀ v ∈ fiveQuietInner (0 : Fin 6) 1, SixGoalEndsEpochsNear (c 0 0) (c 0 1) (c 0 v)) ∧ ¬ SixGoalEndsReturnLow (c 0) (c 1) 0 1 ∧ c 1 0 ≠ c 0 0 ∧ c 1 1 ≠ c 0 1 ∧ SixGoalEndsBothSharedOne (c 1) 0 1 ∧
    ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) ∧ ∃ r, 1 ≤ r ∧ Goal3 6 1 (fun _ => 0) (c r) := by
  obtain ⟨σ, c, hr, P0, P1, N, L, na, nb, I, -, -, g0, g1⟩ := sixGoalEndsBothOne_occurs hχ
  have P := sixGoalEndsPairStays_oneColour hχ hr (fun _ _ => rfl) P0
  exact ⟨σ, c, hr, fun r => P r (Nat.zero_le r), N, L, na, nb, I, g0, g1, sixGoalEndsBothOne_one (s := 0) hχ hr P N na nb I⟩

/-- **The residual is strictly smaller than the one of #8015**, for every choice: a fair run whose first round is in `SixGoalEndsMovingSharedLeft` and not in `SixGoalEndsMovingFewLeft`; the hypotheses of `sixGoalEndsPairStays_out` hold in it, so `Goal3` comes, and the `Pair` stays until then. -/
theorem sixGoalEndsPairStays_strict {χ : Choice} (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) (fun _ => (0 : Fin 1)) σ c ∧ SixGoalEndsMovingSharedLeft (c 0) (c 1) 0 1 ∧ ¬ SixGoalEndsMovingFewLeft (c 0) (c 1) 0 1 ∧
    ¬ Goal3 6 1 (fun _ => 0) (c 0) ∧ ¬ Goal3 6 1 (fun _ => 0) (c 1) ∧ SixGoalEndsPairStaysGoal (fun _ => (0 : Fin 1)) c 0 1 1 := by
  obtain ⟨σ, c, hr, P0, P1, N, L, M, -, l, nl, g0, g1⟩ := sixGoalEndsMovingFew_occurs hχ
  exact ⟨σ, c, hr, l.1, nl, g0, g1, (sixGoalEndsPairStays_single (s := 0) hχ hr P0 P1 N L M).resolve_right nl⟩

end Occurs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairStays
