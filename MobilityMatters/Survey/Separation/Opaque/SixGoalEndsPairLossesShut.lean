module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCases

/-!
# Six robots: late losses of a `Pair` are losses of one end, and `x`, `f` have two colours

Hub task #8118 (continues #8097, `Opaque/SixGoalEndsPairLossesCases.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19).  No survey row is booked.

**PARTIAL.  It stays OPEN whether a `Pair` can be lost again and again without `Goal3`** (item (3) of the task): no bound on the number of losses and no such run is given.  Proved for every choice:

* **Case (1) of `SixGoalEndsPairLossesCasesLoss` does not come late.**  Let an end go in from a tame `Pair` in round `T`, with no full semicircle from `T` on.  **Then at every later way in not both ends go in** (`_later`).  So of all these ways in only the FIRST one, in round `T` itself, can be of both ends.
  The reason is a condition on one state, `One`: at most one robot is on a heir place.  It holds in every new `Pair` after both ends went in (`_new`), and it stays while the `Pair` stays (`_step`).
* **Case (2) is not excluded, but it needs more**: if one end `e` goes in and `x`, the next end on this side, has the colour of the other end `f`, this loss is the last one before the full semicircle (`_last`).
* **The new residual** `Loss` has only case (2), and every loss in it starts from `Call`, a condition on ONE state.  It is contained in the old one (`_smaller`), and it is all that is left for infinitely many losses (`_often`, `_run`).
  What it takes out is settled: a loss of both ends is not late, and a loss with `x` and `f` of one colour is the last one.

"The circle" is the one over the ends as diameter.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  `Pair o p e f`: the same with `e` on the side of `o`.  "Tame": `SixGoalEndsPairLossesCasesTame`, a bound for the depths.  `Departure`, "way in", "loss": an end goes in.
"Heir place": the place of the circle at the angle `brk m` on either side, `m` the number of colours of the palette.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase.

## Status

All names start with `sixGoalEndsPairLossesShut` or `SixGoalEndsPairLossesShut`; the table leaves this out.  All is for six robots, except `One`, `_in`, `_side`, `_heir`, `_restsSide`, `_rests` (any number) and `_chord` (reals).  "Run" stands for the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots).
"Both" stands for `FiveAfterBothRound col χ τ s o p e f u u'`: one round of `step5 χ` from the `Pair o` of `e`, `f`, distinct places, signs `1` or `-1`, both ends go in, and `u`, `u'` are the outermost of the others on the sides of `e` and `f`.  PROVED: axioms `propext`, `Classical.choice`, `Quot.sound` only.

| statement | name | status and hypotheses |
|---|---|---|
| **what a run without `Goal3` does, any start**: the conclusion of `_often`; or one `Pair` for ever, with the alternatives of `sixGoalEndsPairReturns_run` | `_run` | PROVED.  Run; never `Goal3` from `T` on |
| **ends that go in again and again: from some round on every `Pair` is tame, every way in is of one end only and from `Call`, and `Loss` after every round** | `_often` | PROVED.  Run; never `Circle` from `T` on; `Departure` again and again |
| two losses one after the other, each of one end, the first from `Call`; in between the `Pair` `x`, `f`, tame, with `One`, nobody on a heir place at its start, and a round with resting ends in `SixGoalEndsPairLossesLong` | `Loss` | DEFINED |
| **`Loss` is contained in `SixGoalEndsPairLossesCasesLoss`**, in its case (2) | `_smaller` | PROVED for every sequence of configurations.  `Loss` |
| **the state before a late loss**: `e`, `f` a `Pair` of two colours; `x` the outermost of the others on the side of `e`, not of the colour of `f`; exactly one robot on a heir place, that of `e`; a robot off the circle hidden from `e` by one of the circle | `Call` | DEFINED, a condition on one configuration |
| **at every later way in there is a tame `Pair` with `One`, and not both ends go in** | `_later` | PROVED.  Run; tame and `Departure` in round `T`; no `Circle` from `T` on; `T < t`, `Departure` in round `t` |
| **`x` has the colour of `f`: no `Departure` in round `t`** | `_last` | PROVED.  Run; tame and `One` in round `r`; `Pair o` of `e`, `f` in it, `e` goes in; `x` outermost of the others on the side of `e`; `col x = col f`; `r < t`; no `Circle` from `r + 1` to before `t` |
| from a loss with `One` to the next loss | `_chain` | PROVED.  Run; tame, `One`, `Departure` in round `r`; the next `Departure` in round `t`; no `Circle` from `r + 1` to before `t` |
| the state in the round of such a loss is in `Call` | `_call` | PROVED.  Run; no `Circle`, `Pair (-1)` of `a`, `b`, `One`, `col a ≠ col b` in round `r`; `e`, `f` are these ends, `e` goes in; `x` outermost of the others on its side, `col x ≠ col f` |
| from a tame `Pair` at a way in to the next way in: tame and `One` in all rounds of the new `Pair` | `_next` | PROVED.  Run; tame and `Departure` in round `r`; the next `Departure` in round `t`; no `Circle` from `r + 1` to before `t` |
| at most one robot is on a heir place | `One` | DEFINED, a condition on one configuration |
| with `One` not both ends go in; so one goes in, the other rests or goes out | `_notBoth`, `_oneEnd` | PROVED.  Run; `Pair (-1)` and `One` in round `r`; for `_oneEnd` a `Departure` in it |
| **`One` stays in a round without a way in** | `_step` | PROVED.  Run; `2 ≤ m`; no `Circle`, tame, `One`, no `Departure` in round `r` |
| what a robot sees that comes to a heir place | `_came` | PROVED.  Run; `Pair (-1)` in round `r`, both ends rest; the robot is no end, on a heir place after the round and not before |
| not two robots of the circle see only robots of the circle | `_blind` | PROVED.  Distinct places; `Pair (-1)`; no `Circle`; two different robots, no ends, on the circle, all inner robots that they see on it; conclusion `False` |
| **both ends go in and the new ends are a `Pair`: `One` after the round** | `_new` | PROVED.  Both, for `o = -1`; `Pair (-1)` of `u`, `u'` after the round |
| who is on the new circle was off the old one, and no end | `_was` | PROVED.  Both, for `o = -1`; `u`, `u'` level after the round; the robot is not `u`, `u'` and is on the new circle |
| **both ends go in: only one robot is off the circle** | `_single` | PROVED.  Both; two robots, no ends, off the circle; they are the same |
| two circles over level chords meet only at the ends of the lower chord | `_chord` | PROVED, on reals.  The hypotheses are those of the statement |
| a robot of the circle that sees both ends and nobody off the circle rests if a heir place is taken by it or by another | `_rests`; `_restsSide` for one side | PROVED.  Distinct places; signs `1` or `-1`; the `Pair`; the robot is no end; `_restsSide`: the robot of the heir place is seen or is itself |
| both ends go in, for the `Pair` `a`, `b` | `_both` | PROVED.  `Pair (-1)`; `SixGoalEndsPairLossesBothIn` |
| two ways to write the circle and the heir places | `_in`, `_side`, `_heir` | PROVED.  `Pair (-1)`; for the last two the robot on a heir place |
| the last round before `t` with a property | `_prev` | PROVED.  It holds in round `T`; `T < t` |
| whether a `Pair` can be lost again and again without `Goal3` | no name | OPEN |

## The proof

* **`_single`.**  Both ends see only robots of the circle, and both heir places are taken.  Two robots off the circle would, with the ends and these two, be all six.  So each of the two is hidden from both ends by the robots of the heir places.  These are level, so both rays have the same parameter, and it is fixed by the distance of the two heir places.  So the two have one place.
* **`_new`.**  In the round the old ends and all robots of the circle land on the old circle.  Two circles over level chords have no place in common below the lower chord.  So on the new circle, besides the ends, there is at most the one robot that was off the old circle.
* **`_step`.**  A way out from a tame `Pair` takes nobody to a heir place (`sixGoalEndsPairLossesCases_wayOut`).  If the ends rest, a robot that comes to a heir place is on the circle and sees only robots of the circle; so it sees a robot that is there already, and then it rests.
  If two come in one round, each of them has a robot of the circle that hides the robot `z` off it.  No line meets a circle three times, so these two are new and different: with the ends, the two that come and `z` they are seven robots.
* **`_chain`, `_last`.**  After a loss of one end nobody is on a heir place in the next `Pair`, which is `x`, `f`.  By `sixGoalEndsPairLossesCases_before` the next loss needs a round in `SixGoalEndsPairLossesLong`, and there the ends have two colours.

`_often` and `_run` take over the last steps of the proofs of `sixGoalEndsPairLossesCases_often` and `_run`.

## What is not covered

* **Whether a `Pair` can be lost again and again without `Goal3`** (item (3) of the task).  No bound on the number of losses, and no run with infinitely many.
* **Case (2)**: `SixGoalEndsPairLossesLong` from a tame `Pair`, ends of two colours (item (2) of the task).  Not excluded, and not shown to come in a run.
* **Whether `Call`, or `Loss`, comes in a run.**  No example is given, and so no run in which `Loss` is strictly smaller than `SixGoalEndsPairLossesCasesLoss`; proved are the containment and that what is taken out does not come again and again.
* **Case (1) in the first way in from a tame `Pair`** (item (1) of the task in this one round): not excluded, and not shown to come in a run.
* Losses before the first tame `Pair`.
* Losses after the full semicircle: `_step`, `_next`, `_later`, `_chain`, `_last`, `_often`, `_run` do not treat them.
* The low and far landings (`SixGoalEndsPairReturnsLow`), which belong to #8112; `_run` has the alternatives of #8059 for a `Pair` that stays, unchanged.  So also whether a `Pair` can stay for ever without `Goal3`, and the residual `SixGoalEndsMovingFewLeft`.
* A bound on the number of epochs until `Goal3`, or until the round of `_often`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* Any other number of robots, except for the lemmas on one configuration or one robot named above.
* The algorithm as printed, and Theorem 1 of the paper.

Everything marked PROVED is a proof in Lean; no computation is used, and no search or simulation was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesShut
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
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCases
open MobilityMatters.Survey.Separation.Opaque.FiveGoal (FiveGoalHull)

noncomputable section

open Classical

/-! ## Heir places and the circle, for a `Pair` -/

section Places

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b e f h j : Fin n}

/-- The circle over the two ends, in both ways to write it. -/
theorem sixGoalEndsPairLossesShut_in (H : Pair (-1) p a b) (x : P) : OnCirc (p a) (p b) x ↔ fiveAfterBothIn (-1) p a b x = 0 := by
  rw [onCirc_iff (fiveQuiet_lt H)]
  unfold fiveAfterBothIn
  constructor <;> intro h <;> linear_combination -h

/-- A robot on a heir place is on that of the left or on that of the right side. -/
theorem sixGoalEndsPairLossesShut_side (H : Pair (-1) p a b) (h : SixGoalEndsPairReturnsHeir m p a b j) : FivePairRoundsHeir m (-1) p a b j ∨ FivePairRoundsHeir m 1 p b a j := by
  have hab := fiveQuiet_lt H
  have hC := (onCirc_iff hab).1 h.1
  have h2 := h.2
  rw [fiveDepartureBound_radius hab] at h2
  rw [h2] at hC
  have sc := Real.sin_sq_add_cos_sq (brk m)
  have key : (p j 0 - (p a 0 + p b 0) / 2) ^ 2 = ((p b 0 - p a 0) / 2 * Real.cos (brk m)) ^ 2 := by
    linear_combination hC - ((p b 0 - p a 0) / 2) ^ 2 * sc
  unfold FivePairRoundsHeir fiveFarWidth
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 key with k | k
  · right; exact ⟨by linarith, by rw [h2, H.lev]; ring⟩
  · left; exact ⟨by linarith, by rw [h2]; ring⟩

/-- And both are heir places. -/
theorem sixGoalEndsPairLossesShut_heir (H : Pair (-1) p a b) (h : FivePairRoundsHeir m (-1) p a b j ∨ FivePairRoundsHeir m 1 p b a j) : SixGoalEndsPairReturnsHeir m p a b j := by
  have hab := fiveQuiet_lt H
  have sc := Real.sin_sq_add_cos_sq (brk m)
  unfold FivePairRoundsHeir fiveFarWidth at h
  unfold SixGoalEndsPairReturnsHeir
  rw [onCirc_iff hab, fiveDepartureBound_radius hab]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : p j 0 = (p a 0 + p b 0) / 2 - (p b 0 - p a 0) / 2 * Real.cos (brk m) := by linarith
    refine ⟨?_, by rw [h2]; ring⟩
    rw [h2, h3]; linear_combination ((p b 0 - p a 0) / 2) ^ 2 * sc
  · have h3 : p j 0 = (p a 0 + p b 0) / 2 + (p b 0 - p a 0) / 2 * Real.cos (brk m) := by linarith
    rw [H.lev] at h2
    refine ⟨?_, by rw [h2]; ring⟩
    rw [h2, h3]; linear_combination ((p b 0 - p a 0) / 2) ^ 2 * sc

/-- **With a robot on a heir place, itself or in sight, a robot of the circle that sees both ends and nobody off the circle rests**, for one side.  `sixGoalTops_arc` for a `Pair`. -/
theorem sixGoalEndsPairLossesShut_restsSide (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (hh : FivePairRoundsHeir m o p e f h) (sh : j = h ∨ SeesOpaque p j h) (sf : SeesOpaque p j f) (se : SeesOpaque p j e)
    (cj : fiveAfterBothIn o p e f (p j) = 0) (all : ∀ k, k ≠ e → k ≠ f → k ≠ j → SeesOpaque p j k → fiveAfterBothIn o p e f (p k) = 0) : step5 χ n m col τ s p j = p j := by
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  obtain ⟨x1, x2⟩ := H.strict je jf
  have eq : ∀ x : P, fiveAfterBothIn o p e f x = 0 → (p e 1 - x 1) ^ 2 = (o * x 0 - o * p f 0) * (o * p e 0 - o * x 0) := fun x h => by
    unfold fiveAfterBothIn at h; linear_combination -h
  have K : FiveGoalHull o p j f e := by
    refine ⟨jf.symm, je.symm, sf, se, fun k _ _ => ?_, fun k _ _ => ?_⟩
    · by_cases kf : k = f
      · right; rw [kf]; exact ⟨rfl, le_rfl⟩
      by_cases ke : k = e
      · left; rw [ke]; exact H.lt
      · exact Or.inl (H.strict ke kf).1
    · by_cases ke : k = e
      · right; rw [ke]; exact ⟨rfl, le_rfl⟩
      by_cases kf : k = f
      · left; rw [kf]; exact H.lt
      · exact Or.inl (H.strict ke kf).2
  refine SixGoalTops.sixGoalTops_arc hp hs n1 n2 H.ho K H.lev x1 x2 (H.low j je jf) (eq _ cj) hh sh fun k kj sk => ?_
  by_cases kf : k = f
  · exact Or.inl kf
  by_cases ke : k = e
  · exact Or.inr (Or.inl ke)
  · exact Or.inr (Or.inr (eq _ (all k ke kf kj sk)))

/-- The same for both sides. -/
theorem sixGoalEndsPairLossesShut_rests (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner a b) (hh : SixGoalEndsPairReturnsHeir m p a b h) (sa : SeesOpaque p j a) (sb : SeesOpaque p j b)
    (cj : OnCirc (p a) (p b) (p j)) (all : ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)) : step5 χ n m col τ s p j = p j := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨ca, cb⟩ := circ_ends (q := p) H.lev.symm
  have si : ∀ k, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k) := fun k kj sk => by
    by_cases ka : k = a
    · rw [ka]; exact ca
    by_cases kb : k = b
    · rw [kb]; exact cb
    · exact all k (fiveQuiet_inner.2 ⟨ka, kb⟩) kj sk
  have sh : j = h ∨ SeesOpaque p j h := by
    by_cases jh : j = h
    · exact Or.inl jh
    · exact Or.inr (long_sees_circ hp cj si hh.1 (Ne.symm jh))
  have c0 := (sixGoalEndsPairLossesShut_in H _).1 cj
  rcases sixGoalEndsPairLossesShut_side H hh with g | g
  · exact sixGoalEndsPairLossesShut_restsSide hp H hs ja jb g sh sb sa c0 fun k _ _ kj sk => (sixGoalEndsPairLossesShut_in H _).1 (si k kj sk)
  · have H' := Pair.swap H
    have sw : ∀ x, fiveAfterBothIn 1 p b a x = fiveAfterBothIn (-1) p a b x := fun x => by have := fiveAfterBoth_swap H x; rwa [neg_neg] at this
    rw [neg_neg] at H'
    exact sixGoalEndsPairLossesShut_restsSide hp H' hs jb ja g sh sa sb (by rw [sw]; exact c0) fun k _ _ kj sk => by rw [sw]; exact (sixGoalEndsPairLossesShut_in H _).1 (si k kj sk)

/-- **At most one robot is on a heir place**, a condition on ONE configuration. -/
def SixGoalEndsPairLossesShutOne (m : ℕ) (p : Config n) (a b : Fin n) : Prop := ∀ j ∈ fiveQuietInner a b, ∀ k ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m p a b j → SixGoalEndsPairReturnsHeir m p a b k → j = k

end Places

/-! ## Both ends go in: only one robot is off the circle, and only it can be on a new heir place -/

section Both

variable {m : ℕ} {p : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {o : ℝ} {a b e f j k u u' y z : Fin 6}

/-- **If both ends go in, only one robot is off the circle.**  Two of them would be hidden from both ends by the two robots of the heir places, and there is only one such place. -/
theorem sixGoalEndsPairLossesShut_single (T : FiveAfterBothRound col χ τ s o p e f u u') (ye : y ≠ e) (yf : y ≠ f) (ze : z ≠ e) (zf : z ≠ f) (yo : fiveAfterBothIn o p e f (p y) ≠ 0) (zo : fiveAfterBothIn o p e f (p z) ≠ 0) : y = z := by
  by_contra yz
  obtain ⟨h, h', h1, h2, h1', h2', hn, hh, hh'⟩ := sixGoalEndsPairLossesCases_heirs T
  obtain ⟨hχ, hp, H, hs, he, hf, -, -⟩ := id T
  have hm := Fin.pos (col e)
  have m1 := fiveAfterBoth_heir H hm hh
  have m2 := fiveAfterBoth_heir (Pair.swap H) hm hh'
  rw [fiveAfterBoth_swap H] at m2
  have d1 := hh.2
  have d2 := hh'.2
  rw [fiveBills_width_swap, H.lev] at d2
  have only : ∀ w, w ≠ e → w ≠ f → fiveAfterBothIn o p e f (p w) = 0 → w = h ∨ w = h' := fun w we wf hw => by
    by_contra hno
    obtain ⟨n1, n2⟩ := not_or.1 hno
    refine sixGoalEndsPairLossesCases_seven (a := e) (b := f) (h := h) (h' := h') (z := y) (u := z) (u' := w) ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨H.ne.symm, h1.symm, h1'.symm, ye.symm, ze.symm, we.symm⟩, ⟨h2.symm, h2'.symm, yf.symm, zf.symm, wf.symm⟩, ⟨hn, fun k => yo (k ▸ m1.1), fun k => zo (k ▸ m1.1), Ne.symm n1⟩,
      ⟨fun k => yo (k ▸ m2.1), fun k => zo (k ▸ m2.1), Ne.symm n2⟩, ⟨yz, fun k => yo (k ▸ hw)⟩, fun k => zo (k ▸ hw)⟩
  have S := fiveAfterBoth_sight (m := m) (col := col) hχ hp H hs he
  have S' := fiveAfterBoth_sight (m := m) (col := col) hχ hp (Pair.swap H) hs hf
  have key : ∀ x, x ≠ e → x ≠ f → fiveAfterBothIn o p e f (p x) ≠ 0 → ∃ t : ℝ, 0 < t ∧ o * p h 0 - o * p h' 0 = (1 - t) * (o * p e 0 - o * p f 0) ∧ p e 1 - p h 1 = t * (p e 1 - p x 1) ∧ o * p e 0 - o * p h 0 = t * (o * p e 0 - o * p x 0) := fun x xe xf xo => by
    obtain ⟨-, w, we, wf, hw, t, t0, t1, e0, e1⟩ := (fiveAfterBoth_shield hp H S xe xf).resolve_left xo
    obtain ⟨-, w', wf', we', hw', t', t0', t1', e0', e1'⟩ := (fiveAfterBoth_shield hp (Pair.swap H) S' xf xe).resolve_left (by rw [fiveAfterBoth_swap H]; exact xo)
    rw [fiveAfterBoth_swap H] at hw'
    rw [H.lev] at e1'
    have low := H.low x xe xf
    have lw : p w 1 = p h 1 := by rcases only w we wf hw with k | k <;> rw [k]; rw [d1, d2]
    have lw' : p w' 1 = p h 1 := by rcases only w' we' wf' hw' with k | k <;> rw [k]; rw [d1, d2]
    have tt : t = t' := mul_right_cancel₀ (sub_pos.2 low).ne' (by rw [← e1, ← e1', lw, lw'])
    rw [← tt] at e0'
    have wide : o * p w 0 - o * p w' 0 = (1 - t) * (o * p e 0 - o * p f 0) := by linear_combination -e0 - e0'
    have pos := mul_pos (sub_pos.2 t1) (sub_pos.2 H.lt)
    have m1' := m1.2
    have m2' := m2.2
    rcases only w we wf hw with rfl | rfl <;> rcases only w' we' wf' hw' with rfl | rfl
    · linarith
    · exact ⟨t, t0, wide, by rw [← e1], e0⟩
    · linarith
    · linarith
  obtain ⟨t, t0, k1, k2, k3⟩ := key y ye yf yo
  obtain ⟨t', t0', k1', k2', k3'⟩ := key z ze zf zo
  have tt : t = t' := by
    have := mul_right_cancel₀ (sub_pos.2 H.lt).ne' (k1.symm.trans k1')
    linarith
  rw [← tt] at k2' k3'
  have g1 := mul_left_cancel₀ t0.ne' (k2.symm.trans k2')
  have g2 := mul_left_cancel₀ t0.ne' (k3.symm.trans k3')
  refine yz (hp (P_ext ?_ (by linarith)))
  rcases H.ho with ho | ho <;> rw [ho] at g2 <;> linarith

/-- Below a chord the circle is strictly inside the circle over the chord.  Real form: `x` the columns, `v`, `y` the depths. -/
theorem sixGoalEndsPairLossesShut_chord {W x₁ x₂ x v y : ℝ} (v0 : 0 < v) (h1 : v ^ 2 = x₁ * (W - x₁)) (h2 : v ^ 2 = x₂ * (W - x₂)) (hx : y ^ 2 = x * (W - x)) (l : x₁ < x) (r : x < x₂) (hn : (y - v) ^ 2 = (x - x₁) * (x₂ - x)) : False := by
  have e : W - x₁ - x₂ = 0 := by
    have : (x₂ - x₁) * (W - x₁ - x₂) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have h3 : v * (v - y) = 0 := by
    have e2 : x₂ = W - x₁ := by linarith
    rw [e2] at hn
    linear_combination (1 / 2) * hn - (1 / 2) * hx + (1 / 2) * h1
  have h4 : v = y := by linarith [(mul_eq_zero.1 h3).resolve_left v0.ne']
  rw [← h4, sub_self] at hn
  have := mul_pos (sub_pos.2 l) (sub_pos.2 r)
  linarith

/-- **Both ends go in and the new ends are level: a robot on the circle over them was off the old circle**, and it is no old end. -/
theorem sixGoalEndsPairLossesShut_was (T : FiveAfterBothRound col χ τ s (-1) p a b u u') (lev : step5 χ 6 m col τ s p u 1 = step5 χ 6 m col τ s p u' 1) (ju : j ≠ u) (ju' : j ≠ u') (hj : OnCirc (step5 χ 6 m col τ s p u) (step5 χ 6 m col τ s p u') (step5 χ 6 m col τ s p j)) :
    j ≠ a ∧ j ≠ b ∧ fiveAfterBothIn (-1) p a b (p j) ≠ 0 := by
  obtain ⟨hχ, hp, H, hs, he, hf, U, U'⟩ := id T
  have H' := Pair.swap H
  have S := fiveAfterBoth_sight (m := m) (col := col) hχ hp H hs he
  have hall := fiveAfterBoth_outside hp H S
  obtain ⟨⟨a1, -, -, a4, -⟩, a6⟩ := fiveAfterBoth_outer (m := m) (col := col) hχ hp H hs he U
  obtain ⟨⟨b1, -, -, -, -⟩, b6⟩ := fiveAfterBoth_outer (m := m) (col := col) hχ hp H' hs hf U'
  rw [fiveAfterBoth_swap H] at b1
  have l := a6 j ju
  have r := b6 j ju'
  have no : fiveAfterBothIn (-1) p a b (step5 χ 6 m col τ s p j) = 0 → False := fun hx => by
    have uu : step5 χ 6 m col τ s p u 0 < step5 χ 6 m col τ s p u' 0 := by linarith
    have hn := (onCirc_iff uu).1 hj
    unfold fiveAfterBothIn at a1 b1 hx
    refine sixGoalEndsPairLossesShut_chord (W := p b 0 - p a 0) (x₁ := step5 χ 6 m col τ s p u 0 - p a 0) (x₂ := step5 χ 6 m col τ s p u' 0 - p a 0) (x := step5 χ 6 m col τ s p j 0 - p a 0) (v := p a 1 - step5 χ 6 m col τ s p u 1)
      (y := p a 1 - step5 χ 6 m col τ s p j 1) (by linarith) (by linear_combination -a1) ?_ (by linear_combination -hx) (by linarith) (by linarith) (by linear_combination hn)
    rw [lev]; linear_combination -b1
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · obtain ⟨-, -, g⟩ := fiveInside_lands hp H hs he
    exact no (by rw [k]; unfold fiveAfterBothIn; linear_combination -g)
  · obtain ⟨-, -, g⟩ := fiveInside_lands hp H' hs hf
    rw [H.lev] at g
    exact no (by rw [k]; unfold fiveAfterBothIn; linear_combination -g)
  by_cases ja : j = a
  · obtain ⟨-, -, g⟩ := fiveInside_lands hp H hs he
    exact no (by rw [ja]; unfold fiveAfterBothIn; linear_combination -g)
  by_cases jb : j = b
  · obtain ⟨-, -, g⟩ := fiveInside_lands hp H' hs hf
    rw [H.lev] at g
    exact no (by rw [jb]; unfold fiveAfterBothIn; linear_combination -g)
  obtain ⟨h, -, -, -, -, -, -, hh, -⟩ := sixGoalEndsPairLossesCases_heirs T
  rcases fiveAfterBoth_circle (m := m) (col := col) (τ := τ) hχ hp H hs ja jb hall k hh with g | g
  · exact no (by rw [g]; exact k)
  · exact no g.1

/-- **So at most one heir place is taken in the new `Pair`.** -/
theorem sixGoalEndsPairLossesShut_new (T : FiveAfterBothRound col χ τ s (-1) p a b u u') (P' : Pair (-1) (step5 χ 6 m col τ s p) u u') : SixGoalEndsPairLossesShutOne m (step5 χ 6 m col τ s p) u u' := fun j hj k hk gj gk => by
  obtain ⟨j1, j2⟩ := fiveQuiet_inner.1 hj
  obtain ⟨k1, k2⟩ := fiveQuiet_inner.1 hk
  obtain ⟨j3, j4, j5⟩ := sixGoalEndsPairLossesShut_was T P'.lev.symm j1 j2 gj.1
  obtain ⟨k3, k4, k5⟩ := sixGoalEndsPairLossesShut_was T P'.lev.symm k1 k2 gk.1
  exact sixGoalEndsPairLossesShut_single T j3 j4 k3 k4 j5 k5

end Both

/-! ## While the ends rest no second heir place is taken -/

section Rest

variable {m : ℕ} {p : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {o K : ℝ} {a b a' b' e f j k u y y' : Fin 6} {r t v w : ℕ}

/-- **Two robots of the circle do not both see only robots of the circle, before the full semicircle.**  Each has a robot of the circle that hides the robot `z` off it, and no line meets the circle three times: seven robots. -/
theorem sixGoalEndsPairLossesShut_blind (hp : Function.Injective p) (H : Pair (-1) p a b) (nC : ¬ Circle p) (hy : y ∈ fiveQuietInner a b) (hy' : y' ∈ fiveQuietInner a b) (yy : y ≠ y') (cy : OnCirc (p a) (p b) (p y)) (cy' : OnCirc (p a) (p b) (p y'))
    (all : ∀ k ∈ fiveQuietInner a b, k ≠ y → SeesOpaque p y k → OnCirc (p a) (p b) (p k)) (all' : ∀ k ∈ fiveQuietInner a b, k ≠ y' → SeesOpaque p y' k → OnCirc (p a) (p b) (p k)) : False := by
  have hab := fiveQuiet_lt H
  obtain ⟨z, hz, nz⟩ : ∃ z ∈ fiveQuietInner a b, ¬ OnCirc (p a) (p b) (p z) := by
    by_contra hno
    push Not at hno
    refine nC (FiveFourWhole.fiveFourWhole_circle H fun i ia ib => ?_)
    have := (onCirc_iff hab).1 (hno i (fiveQuiet_inner.2 ⟨ia, ib⟩))
    linarith
  have zy : z ≠ y := fun h => nz (h ▸ cy)
  have zy' : z ≠ y' := fun h => nz (h ▸ cy')
  obtain ⟨l, hl, ly, lz, ⟨t, t0, t1, e0, e1⟩, sl⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hy)) fun h => nz (all z hz zy h)
  obtain ⟨l', hl', ly', lz', ⟨t', t0', t1', e0', e1'⟩, sl'⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hy')) fun h => nz (all' z hz zy' h)
  have cl := all l hl ly sl
  have cl' := all' l' hl' ly' sl'
  -- three places of the circle on one line
  have three : ∀ i j k, OnCirc (p a) (p b) (p i) → OnCirc (p a) (p b) (p j) → OnCirc (p a) (p b) (p k) → i ≠ j → i ≠ k → j ≠ k → turn (p i) (p j) (p k) = 0 → False := fun i j k h1 h2 h3 h4 h5 h6 h7 =>
    fiveQuiet_three h1 h2 h3 (hp.ne h4) (hp.ne h5) (hp.ne h6) h7
  -- a hider that is itself the other robot is hidden from `z` by a third one
  have chain : ∀ {y y' l' : Fin 6} {t t' : ℝ}, 0 < t → t < 1 → 0 < t' → t' < 1 → z ≠ y → y ≠ y' → l' ≠ y' → OnCirc (p a) (p b) (p y) → OnCirc (p a) (p b) (p y') → OnCirc (p a) (p b) (p l') →
      p y' 0 = p y 0 + t * (p z 0 - p y 0) → p y' 1 = p y 1 + t * (p z 1 - p y 1) → p l' 0 = p y' 0 + t' * (p z 0 - p y' 0) → p l' 1 = p y' 1 + t' * (p z 1 - p y' 1) → False := fun {y y' l' t t'} t0 t1 t0' t1' zy yy ly' c1 c2 c3 e0 e1 e0' e1' => by
    refine three y y' l' c1 c2 c3 yy (fun h => zy (hp (P_ext ?_ ?_))) (Ne.symm ly') ?_
    · rw [← h, e0] at e0'
      have : (t + t' * (1 - t)) * (p z 0 - p y 0) = 0 := by linear_combination -e0'
      linarith [(mul_eq_zero.1 this).resolve_left (by nlinarith [mul_pos t0' (sub_pos.2 t1)])]
    · rw [← h, e1] at e1'
      have : (t + t' * (1 - t)) * (p z 1 - p y 1) = 0 := by linear_combination -e1'
      linarith [(mul_eq_zero.1 this).resolve_left (by nlinarith [mul_pos t0' (sub_pos.2 t1)])]
    · unfold turn; rw [e0', e1', e0, e1]; ring
  by_cases h1 : l = y'
  · subst h1
    exact chain t0 t1 t0' t1' zy yy ly' cy cy' cl' e0 e1 e0' e1'
  by_cases h2 : l' = y
  · subst h2
    exact chain t0' t1' t0 t1 zy' (Ne.symm yy) ly cy' cy cl e0' e1' e0 e1
  by_cases h3 : l = l'
  · subst h3
    refine three y l y' cy cl cy' (Ne.symm ly) yy ly' ?_
    have : (1 - t') * turn (p y) (p l) (p y') = 0 := by
      have g0 : (1 - t') * p y' 0 = p l 0 - t' * p z 0 := by linear_combination -e0'
      have g1 : (1 - t') * p y' 1 = p l 1 - t' * p z 1 := by linear_combination -e1'
      have : (1 - t') * turn (p y) (p l) (p y') = (p l 0 - p y 0) * ((1 - t') * p y' 1 - (1 - t') * p y 1) - (p l 1 - p y 1) * ((1 - t') * p y' 0 - (1 - t') * p y 0) := by unfold turn; ring
      rw [this, g0, g1, e0, e1]; ring
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 hy
  obtain ⟨ya', yb'⟩ := fiveQuiet_inner.1 hy'
  obtain ⟨la, lb⟩ := fiveQuiet_inner.1 hl
  obtain ⟨la', lb'⟩ := fiveQuiet_inner.1 hl'
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
  refine sixGoalEndsPairLossesCases_seven (a := a) (b := b) (h := y) (h' := y') (z := z) (u := l) (u' := l') ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨H.ne.symm, ya.symm, ya'.symm, za.symm, la.symm, la'.symm⟩, ⟨yb.symm, yb'.symm, zb.symm, lb.symm, lb'.symm⟩, ⟨yy, zy.symm, ly.symm, Ne.symm h2⟩, ⟨zy'.symm, Ne.symm h1, ly'.symm⟩, ⟨lz.symm, lz'.symm⟩, h3⟩

/-- What a robot sees that comes to a heir place while the ends rest. -/
theorem sixGoalEndsPairLossesShut_came (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (ea : c (r + 1) a = c r a) (eb : c (r + 1) b = c r b) (hj : j ∈ fiveQuietInner a b)
    (h : SixGoalEndsPairReturnsHeir m (c (r + 1)) a b j) (h' : ¬ SixGoalEndsPairReturnsHeir m (c r) a b j) :
    c (r + 1) j ≠ c r j ∧ SeesOpaque (c r) j a ∧ SeesOpaque (c r) j b ∧ OnCirc (c r a) (c r b) (c r j) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque (c r) j k → OnCirc (c r a) (c r b) (c r k) := by
  have hab := fiveQuiet_lt H
  have hm0 : 0 < m := Fin.pos (col a)
  have hm : c (r + 1) j ≠ c r j := fun e => h' (by unfold SixGoalEndsPairReturnsHeir at h ⊢; rwa [ea, eb, e] at h)
  refine ⟨hm, ?_⟩
  obtain ⟨hC, hh⟩ := h
  rw [ea, eb] at hC hh
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at hm hC hh
  have low : step5 χ 6 m col (σ r) s (c r) j 1 < c r a 1 := by
    have := fiveDepartureBound_sin hm0
    rw [hh, fiveDepartureBound_radius hab]
    nlinarith
  exact sixGoalEndsPairLosses_sees hχ (hr.inj r) hs H hj hm hC low (fiveDepartureBound_ratHeir hm0 hab hh)

/-- **In a round without a way in, from a tame `Pair` before the full semicircle, no second heir place is taken.** -/
theorem sixGoalEndsPairLossesShut_step (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (m2 : 2 ≤ m) (nC : ¬ Circle (c r)) (h : SixGoalEndsPairLossesCasesTame (c r) a b) (one : SixGoalEndsPairLossesShutOne m (c r) a b) (nd : ¬ Departure (c r) (c (r + 1))) :
    SixGoalEndsPairLossesShutOne m (c (r + 1)) a b := fun j hj k hk gj gk => by
  obtain ⟨K, K0, K1, D⟩ := id h
  have H := D.pair
  by_contra jk
  by_cases M : SixGoalEndsMoveRound (c r) (c (r + 1))
  · exact sixGoalEndsPairLossesCases_wayOut hχ hr m2 h nd M j hj gj
  rw [sixGoalEndsMove_who H] at M
  push Not at M
  obtain ⟨s, hs, es⟩ := hr.step r
  -- who comes finds no heir place taken
  have free : ∀ x ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c (r + 1)) a b x → ¬ SixGoalEndsPairReturnsHeir m (c r) a b x → ∀ i, ¬ SixGoalEndsPairReturnsHeir m (c r) a b i := fun x hx g g' i hi => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := sixGoalEndsPairLossesShut_came hχ hr H M.1 M.2 hx g g'
    rw [es] at g1
    exact g1 (sixGoalEndsPairLossesShut_rests (hr.inj r) H hs hx hi g2 g3 g4 g5)
  by_cases hj' : SixGoalEndsPairReturnsHeir m (c r) a b j
  · by_cases hk' : SixGoalEndsPairReturnsHeir m (c r) a b k
    · exact jk (one j hj k hk hj' hk')
    · exact free k hk gk hk' j hj'
  by_cases hk' : SixGoalEndsPairReturnsHeir m (c r) a b k
  · exact free j hj gj hj' k hk'
  obtain ⟨-, -, -, c1, d1⟩ := sixGoalEndsPairLossesShut_came hχ hr H M.1 M.2 hj gj hj'
  obtain ⟨-, -, -, c2, d2⟩ := sixGoalEndsPairLossesShut_came hχ hr H M.1 M.2 hk gk hk'
  exact sixGoalEndsPairLossesShut_blind (hr.inj r) H nC hj hk jk c1 c2 d1 d2

end Rest

/-! ## From one way in to the next -/

section Late

variable {m : ℕ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {o : ℝ} {a b e f x : Fin 6} {r t v T : ℕ}

/-- `SixGoalEndsPairLossesBothIn`, for the `Pair` `a`, `b`. -/
theorem sixGoalEndsPairLossesShut_both (H : Pair (-1) p a b) (h : SixGoalEndsPairLossesBothIn p q) : -1 * q a 0 < -1 * p a 0 ∧ - -1 * q b 0 < - -1 * p b 0 := by
  obtain ⟨o, e, f, P0, h1, h2⟩ := h
  have hf := H.hf
  rw [neg_neg] at hf
  rcases P0.ho with rfl | rfl
  · have k1 := outer_unique H.he P0.hf
    have k2 := outer_unique hf P0.he
    subst k1; subst k2
    constructor <;> linarith
  · have k1 := outer_unique H.he P0.he
    have k2 := outer_unique H.hf P0.hf
    subst k1; subst k2
    constructor <;> linarith

/-- **With at most one heir place taken, not both ends go in.** -/
theorem sixGoalEndsPairLossesShut_notBoth (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (one : SixGoalEndsPairLossesShutOne m (c r) a b) : ¬ SixGoalEndsPairLossesBothIn (c r) (c (r + 1)) := fun h => by
  obtain ⟨h1, h2⟩ := sixGoalEndsPairLossesShut_both H h
  obtain ⟨u, u', U, U', -⟩ := fiveAfterBoth_who hχ hr H h1 (by linarith)
  obtain ⟨s, es, R⟩ := fiveAfterBoth_run hχ hr H h1 (by linarith) U U'
  obtain ⟨g, g', g1, g2, g1', g2', hn, hh, hh'⟩ := sixGoalEndsPairLossesCases_heirs R
  rw [neg_neg] at hh'
  exact hn (one g (fiveQuiet_inner.2 ⟨g1, g2⟩) g' (fiveQuiet_inner.2 ⟨g1', g2'⟩) (sixGoalEndsPairLossesShut_heir H (Or.inl hh)) (sixGoalEndsPairLossesShut_heir H (Or.inr hh')))

/-- So one end goes in and the other rests or goes out. -/
theorem sixGoalEndsPairLossesShut_oneEnd (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (one : SixGoalEndsPairLossesShutOne m (c r) a b) (hd : Departure (c r) (c (r + 1))) :
    ∃ o e f, Pair o (c r) e f ∧ (e = a ∧ f = b ∧ o = -1 ∨ e = b ∧ f = a ∧ o = 1) ∧ o * c (r + 1) e 0 < o * c r e 0 ∧ o * c (r + 1) f 0 ≤ o * c r f 0 := by
  have nb := sixGoalEndsPairLossesShut_notBoth hχ hr H one
  have w := fiveDepartures_who H hd
  by_cases h1 : -1 * c (r + 1) a 0 < -1 * c r a 0
  · by_cases h2 : -1 * c r b 0 < -1 * c (r + 1) b 0
    · exact absurd ⟨-1, a, b, H, h1, h2⟩ nb
    · exact ⟨-1, a, b, H, Or.inl ⟨rfl, rfl, rfl⟩, h1, not_lt.1 h2⟩
  · have h2 := w.resolve_left h1
    have H' := Pair.swap H
    rw [neg_neg] at H'
    exact ⟨1, b, a, H', Or.inr ⟨rfl, rfl, rfl⟩, by linarith, by linarith⟩

/-- **From a tame `Pair` at a way in to the next way in**: from some round `v` on a `Pair` stays, it is tame, and in all its rounds at most one heir place is taken.  In round `v` none is taken, or both ends went in in round `r` and `v = r + 1`. -/
theorem sixGoalEndsPairLossesShut_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : SixGoalEndsPairLossesCasesTame (c r) a b) (hd : Departure (c r) (c (r + 1))) (rt : r < t) (nd : ∀ k, r + 1 ≤ k → k < t → ¬ Departure (c k) (c (k + 1)))
    (ht : Departure (c t) (c (t + 1))) (nC : ∀ k, r + 1 ≤ k → k < t → ¬ Circle (c k)) :
    ∃ v a' b', r + 1 ≤ v ∧ v ≤ t ∧ (∀ k, r + 1 ≤ k → k < v → ∀ x y, ¬ Pair (-1) (c k) x y) ∧ (∀ k, v ≤ k → k ≤ t → SixGoalEndsPairLossesCasesTame (c k) a' b' ∧ SixGoalEndsPairLossesShutOne m (c k) a' b') ∧
      ((∀ j ∈ fiveQuietInner a' b', ¬ SixGoalEndsPairReturnsHeir m (c v) a' b' j) ∨ v = r + 1 ∧ SixGoalEndsPairLossesBothIn (c r) (c (r + 1))) := by
  obtain ⟨K, -, -, D⟩ := id h
  have H := D.pair
  have m2 : 2 ≤ m := by
    rcases fiveDepartures_who H hd with g | g
    · exact sixGoalEndsPairLosses_colours hr H g
    · exact sixGoalEndsPairLosses_colours hr (Pair.swap H) (by linarith)
  obtain ⟨v, a', b', v1, nv, nP, Sv, hh⟩ := h.next hχ hr hd
  have vt : v ≤ t := by
    by_contra k
    exact nv t rt (not_le.1 k) ht
  have one : SixGoalEndsPairLossesShutOne m (c v) a' b' := by
    rcases hh with g | ⟨rfl, B⟩
    · exact fun j hj _ _ gj _ => absurd gj (g j hj)
    · obtain ⟨K₁, -, -, D'⟩ := Sv
      have P' := D'.pair
      obtain ⟨h1, h2⟩ := sixGoalEndsPairLossesShut_both H B
      obtain ⟨u, u', U, U', -, O, O'⟩ := fiveAfterBoth_who hχ hr H h1 (by linarith)
      obtain ⟨s, es, R⟩ := fiveAfterBoth_run hχ hr H h1 (by linarith) U U'
      obtain rfl := (O a').1 P'.he
      obtain rfl := (O' b').1 P'.hf
      rw [es] at P' ⊢
      exact sixGoalEndsPairLossesShut_new R P'
  refine ⟨v, a', b', v1, vt, nP, fun k k1 => ?_, hh⟩
  induction k, k1 using Nat.le_induction with
  | base => exact fun _ => ⟨Sv, one⟩
  | succ k k1 ih =>
    intro k2
    obtain ⟨S, O⟩ := ih (by omega)
    have n := nd k (by omega) (by omega)
    exact ⟨S.run hχ hr (Nat.le_succ k) fun i i1 i2 => by obtain rfl : i = k := by omega
                                                         exact n, sixGoalEndsPairLossesShut_step hχ hr m2 (nC k (by omega) (by omega)) S O n⟩

/-- **The state before a late loss**, a condition on ONE configuration.  `e`, `f` are a `Pair` of two colours, `e` the end that goes in; `x`, the outermost of the others on the side of `e`, has not the colour of `f`; exactly one robot is on a heir place, and it is that of `e`; and a robot off the circle is hidden from `e` by one of the circle. -/
def SixGoalEndsPairLossesShutCall (m : ℕ) (col : Fin 6 → Fin m) (p : Config 6) (o : ℝ) (e f x : Fin 6) : Prop := Pair o p e f ∧ col e ≠ col f ∧ FiveAfterBothNext o p e f x ∧ col x ≠ col f ∧
  (∃ h, h ≠ e ∧ h ≠ f ∧ FivePairRoundsHeir m o p e f h ∧ ∀ i, i ≠ e → i ≠ f → FivePairRoundsHeir m o p e f i ∨ FivePairRoundsHeir m (-o) p f e i → i = h) ∧ ∃ w z, FiveDepartureCountHides o p e f w z

/-- **From a loss with at most one heir place taken to the next loss.**  One end goes in; the next `Pair` is `x`, `f`, with nobody on a heir place; before the next loss somebody comes to a heir place while the ends rest, in a state of `SixGoalEndsPairLossesLong`; so `x` and `f` have two colours. -/
theorem sixGoalEndsPairLossesShut_chain (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : SixGoalEndsPairLossesCasesTame (c r) a b) (one : SixGoalEndsPairLossesShutOne m (c r) a b) (hd : Departure (c r) (c (r + 1))) (rt : r < t)
    (nd : ∀ k, r + 1 ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) (ht : Departure (c t) (c (t + 1))) (nC : ∀ k, r + 1 ≤ k → k < t → ¬ Circle (c k)) :
    ∃ v s a' b' o e f x, r + 1 ≤ v ∧ v ≤ s ∧ s < t ∧ Pair o (c r) e f ∧ (e = a ∧ f = b ∨ e = b ∧ f = a) ∧ o * c (r + 1) e 0 < o * c r e 0 ∧ o * c (r + 1) f 0 ≤ o * c r f 0 ∧ FiveAfterBothNext o (c r) e f x ∧ Pair o (c v) x f ∧ col x ≠ col f ∧
      (∀ k, v ≤ k → k ≤ t → SixGoalEndsPairLossesCasesTame (c k) a' b' ∧ SixGoalEndsPairLossesShutOne m (c k) a' b') ∧ (∀ j ∈ fiveQuietInner a' b', ¬ SixGoalEndsPairReturnsHeir m (c v) a' b' j) ∧
      c (s + 1) a' = c s a' ∧ c (s + 1) b' = c s b' ∧ SixGoalEndsPairLossesLong m col (c s) a' b' := by
  obtain ⟨K, -, -, D⟩ := id h
  have H := D.pair
  obtain ⟨o, e, f, P0, ef, h1, h2⟩ := sixGoalEndsPairLossesShut_oneEnd hχ hr H one hd
  obtain ⟨v, a', b', v1, vt, nP, St, hh⟩ := sixGoalEndsPairLossesShut_next hχ hr h hd rt nd ht nC
  have hh := hh.resolve_right fun g => sixGoalEndsPairLossesShut_notBoth hχ hr H one g.2
  have Sv := (St v le_rfl vt).1
  obtain ⟨s, s1, s2, ea, eb, L⟩ := sixGoalEndsPairLossesCases_before hχ hr Sv hh vt (fun k k1 k2 => nd k (by omega) k2) ht fun k k1 k2 => nC k (by omega) k2
  obtain ⟨x, w, X, w1, Pw, nw, -, -⟩ := sixGoalEndsPairLosses_oneIn hχ hr P0 h1 h2
  obtain ⟨y, z, Pyz⟩ := FiveDepartureCount.fiveDepartureCount_left Pw
  have vw : v ≤ w := by
    by_contra k
    exact nP w w1 (not_le.1 k) y z Pyz
  obtain ⟨K₁, -, -, Dw⟩ := Sv.run hχ hr vw fun i i1 i2 => nw i (by omega) i2
  obtain ⟨K₁, -, -, Dv⟩ := id Sv
  have Pw' := Dw.pair
  have Pv := Dv.pair
  have fin : Pair o (c v) x f ∧ col x ≠ col f := by
    rcases ef with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · have k1 := outer_unique Pw.he Pw'.he
      have k2 := outer_unique Pw.hf Pw'.hf
      rw [k1, k2]; exact ⟨Pv, L.1⟩
    · have S' := Pair.swap Pv
      have Sw := Pair.swap Pw'
      rw [neg_neg] at S' Sw
      have k1 := outer_unique Pw.he Sw.he
      have k2 := outer_unique Pw.hf Sw.hf
      rw [k1, k2]; exact ⟨S', L.1.symm⟩
  exact ⟨v, s, a', b', o, e, f, x, v1, s1, s2, P0, ef.imp (fun g => ⟨g.1, g.2.1⟩) fun g => ⟨g.1, g.2.1⟩, h1, h2, X, fin.1, fin.2, St, hh, ea, eb, L⟩

/-- **The state in the round of such a loss.** -/
theorem sixGoalEndsPairLossesShut_call (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (nC : ¬ Circle (c r)) (H : Pair (-1) (c r) a b) (one : SixGoalEndsPairLossesShutOne m (c r) a b) (ab : col a ≠ col b) (P0 : Pair o (c r) e f) (ef : e = a ∧ f = b ∨ e = b ∧ f = a)
    (he : o * c (r + 1) e 0 < o * c r e 0) (X : FiveAfterBothNext o (c r) e f x) (xf : col x ≠ col f) : SixGoalEndsPairLossesShutCall m col (c r) o e f x := by
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at he
  obtain ⟨h, h1, h2, -, hh, -⟩ := fivePairRounds_heirs (hr.inj r) P0 hs he
  have col' : col e ≠ col f := by
    rcases ef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ab
    · exact ab.symm
  have conv : ∀ i, FivePairRoundsHeir m o (c r) e f i ∨ FivePairRoundsHeir m (-o) (c r) f e i → SixGoalEndsPairReturnsHeir m (c r) a b i := fun i g => by
    refine sixGoalEndsPairLossesShut_heir H ?_
    have hf := H.hf
    rw [neg_neg] at hf
    rcases P0.ho with rfl | rfl
    · obtain rfl := outer_unique hf P0.he
      obtain rfl := outer_unique H.he P0.hf
      exact g.symm
    · obtain rfl := outer_unique H.he P0.he
      obtain rfl := outer_unique H.hf P0.hf
      rwa [neg_neg] at g
  have inn : ∀ i, i ≠ e → i ≠ f → i ∈ fiveQuietInner a b := fun i i1 i2 => fiveQuiet_inner.2 (by
    rcases ef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i1, i2⟩
    · exact ⟨i2, i1⟩)
  exact ⟨P0, col', X, xf, ⟨h, h1, h2, hh, fun i i1 i2 g => one i (inn i i1 i2) h (inn h h1 h2) (conv i g) (conv h (Or.inl hh))⟩, fiveDepartureCount_hidden hχ (hr.inj r) P0 hs he nC⟩

/-- **If `x` has the colour of `f`, the loss is the last one before the full semicircle.** -/
theorem sixGoalEndsPairLossesShut_last (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : SixGoalEndsPairLossesCasesTame (c r) a b) (one : SixGoalEndsPairLossesShutOne m (c r) a b) (P0 : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (X : FiveAfterBothNext o (c r) e f x) (xf : col x = col f) (rt : r < t) (nC : ∀ k, r + 1 ≤ k → k < t → ¬ Circle (c k)) : ¬ Departure (c t) (c (t + 1)) := fun ht => by
  have hex : ∃ k, r < k ∧ Departure (c k) (c (k + 1)) := ⟨t, rt, ht⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨rt, ht⟩
  have hmin : ∀ k, r + 1 ≤ k → k < Nat.find hex → ¬ Departure (c k) (c (k + 1)) := fun k a b h => Nat.find_min hex b ⟨a, h⟩
  obtain ⟨v, s, a', b', o', e', f', x', v1, s1, s2, P1, -, h1, h2, X', Pv, xf', -⟩ := sixGoalEndsPairLossesShut_chain hχ hr h one ⟨o, e, P0.ho, P0.he, he⟩ g1 hmin g2 fun k k1 k2 => nC k k1 (by omega)
  have same : o' = o := by
    by_contra no
    have k : o = -o' := by rcases P0.ho with rfl | rfl <;> rcases P1.ho with rfl | rfl <;> first | exact absurd rfl no | norm_num
    subst k
    obtain rfl := outer_unique P0.he P1.hf
    linarith
  subst same
  obtain rfl := outer_unique P0.he P1.he
  obtain rfl := outer_unique P0.hf P1.hf
  obtain ⟨S₁, hS₁, es⟩ := hr.step r
  have he' := he
  rw [es] at he'
  have x1 := (fiveAfterBoth_outer (m := m) (col := col) hχ (hr.inj r) P0 hS₁ he' X).2
  have x2 := (fiveAfterBoth_outer (m := m) (col := col) hχ (hr.inj r) P0 hS₁ he' X').2
  have xx : x' = x := by
    by_contra no
    exact lt_asymm (x1 x' no) (x2 x (Ne.symm no))
  exact xf' (xx ▸ xf)

/-- The last way in before a given one. -/
theorem sixGoalEndsPairLossesShut_prev {D : ℕ → Prop} (h : D T) (Tt : T < t) : ∃ r, T ≤ r ∧ r < t ∧ D r ∧ ∀ k, r + 1 ≤ k → k < t → ¬ D k := by
  induction t, Tt using Nat.le_induction with
  | base => exact ⟨T, le_rfl, Nat.lt_succ_self T, h, fun k k1 k2 => by omega⟩
  | succ t _ ih =>
    by_cases g : D t
    · exact ⟨t, by omega, Nat.lt_succ_self t, g, fun k k1 k2 => by omega⟩
    · obtain ⟨r, r1, r2, r3, r4⟩ := ih
      refine ⟨r, r1, by omega, r3, fun k k1 k2 => ?_⟩
      by_cases kt : k = t
      · rw [kt]; exact g
      · exact r4 k k1 (by omega)

/-- **From a tame `Pair` at a way in on, before the full semicircle: at every later way in there is a tame `Pair` with at most one heir place taken.**  So both ends go in at most in the FIRST of these ways in: case (1) of `SixGoalEndsPairLossesCasesLoss` does not come again. -/
theorem sixGoalEndsPairLossesShut_later (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (h : SixGoalEndsPairLossesCasesTame (c T) a b) (hd : Departure (c T) (c (T + 1))) (nC : ∀ k, T ≤ k → ¬ Circle (c k)) :
    ∀ t, T < t → Departure (c t) (c (t + 1)) → (∃ a' b', SixGoalEndsPairLossesCasesTame (c t) a' b' ∧ SixGoalEndsPairLossesShutOne m (c t) a' b') ∧ ¬ SixGoalEndsPairLossesBothIn (c t) (c (t + 1)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro Tt ht
    obtain ⟨r, r1, r2, r3, r4⟩ := sixGoalEndsPairLossesShut_prev (D := fun k => Departure (c k) (c (k + 1))) hd Tt
    obtain ⟨x, y, Sr⟩ : ∃ x y, SixGoalEndsPairLossesCasesTame (c r) x y := by
      by_cases k : r = T
      · rw [k]; exact ⟨a, b, h⟩
      · obtain ⟨⟨x, y, g, -⟩, -⟩ := ih r r2 (by omega) r3
        exact ⟨x, y, g⟩
    obtain ⟨v, a', b', -, vt, -, St, -⟩ := sixGoalEndsPairLossesShut_next hχ hr Sr r3 r2 r4 ht fun k k1 _ => nC k (by omega)
    obtain ⟨g1, g2⟩ := St t vt le_rfl
    obtain ⟨K₁, -, -, D⟩ := id g1
    exact ⟨⟨a', b', g1, g2⟩, sixGoalEndsPairLossesShut_notBoth hχ hr D.pair g2⟩

end Late

/-! ## Losses again and again -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {S T : ℕ}

/-- **Two losses, one after the other, from round `S` on: what is left.**  In round `u` ONE end `e` goes in, from a state in `SixGoalEndsPairLossesShutCall`; from round `v` on `x`, `f` are the `Pair`, called `a`, `b`, tame, nobody on a heir place in round `v` and at most one robot in each round to `t`;
in round `s` the ends rest and the configuration is in `SixGoalEndsPairLossesLong`; in round `t` an end goes in again, and not both. -/
def SixGoalEndsPairLossesShutLoss (m : ℕ) (col : Fin 6 → Fin m) (c : ℕ → Config 6) (S : ℕ) : Prop := ∃ u v s t a b o e f x, S ≤ u ∧ u < v ∧ v ≤ s ∧ s < t ∧ Departure (c u) (c (u + 1)) ∧ (∀ k, u + 1 ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) ∧ Departure (c t) (c (t + 1)) ∧
  SixGoalEndsPairLossesShutCall m col (c u) o e f x ∧ o * c (u + 1) e 0 < o * c u e 0 ∧ o * c (u + 1) f 0 ≤ o * c u f 0 ∧ Pair o (c v) x f ∧
  (∀ k, v ≤ k → k ≤ t → SixGoalEndsPairLossesCasesTame (c k) a b ∧ SixGoalEndsPairLossesShutOne m (c k) a b) ∧ (∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j) ∧
  c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesLong m col (c s) a b ∧ ¬ SixGoalEndsPairLossesBothIn (c u) (c (u + 1)) ∧ ¬ SixGoalEndsPairLossesBothIn (c t) (c (t + 1))

/-- **The new residual is in the old one**, `SixGoalEndsPairLossesCasesLoss`, and there only in its case (2). -/
theorem sixGoalEndsPairLossesShut_smaller (h : SixGoalEndsPairLossesShutLoss m col c S) : SixGoalEndsPairLossesCasesLoss m col c S := by
  obtain ⟨u, v, s, t, a, b, o, e, f, x, h1, h2, h3, h4, h5, h6, h7, -, -, -, -, h8, -, h9, h10, h11, -, -⟩ := h
  exact ⟨u, v, t, a, b, h1, h2, by omega, h5, h6, fun k k1 k2 => (h8 k k1 k2).1, h7, Or.inr ⟨s, h3, h4, h9, h10, h11⟩⟩

/-- **Ends that go in again and again, without the full semicircle: from some round on EVERY way in is of one end only, from a state in `SixGoalEndsPairLossesShutCall`**, and between two of them the run is as in `SixGoalEndsPairLossesShutLoss`. -/
theorem sixGoalEndsPairLossesShut_often (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (nC : ∀ r, T ≤ r → ¬ Circle (c r)) (I : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) :
    ∃ V, T ≤ V ∧ (∀ r, V ≤ r → ∀ a b, Pair (-1) (c r) a b → SixGoalEndsPairLossesCasesTame (c r) a b) ∧
      (∀ r, V ≤ r → Departure (c r) (c (r + 1)) → ¬ SixGoalEndsPairLossesBothIn (c r) (c (r + 1)) ∧ ∃ o e f x, SixGoalEndsPairLossesShutCall m col (c r) o e f x ∧ o * c (r + 1) e 0 < o * c r e 0) ∧ ∀ S, V ≤ S → SixGoalEndsPairLossesShutLoss m col c S := by
  obtain ⟨V₀, TV, tame, L⟩ := sixGoalEndsPairLossesCases_often hχ hr nC I
  obtain ⟨u₀, v₀, t₀, a₀, b₀, l1, l2, l3, -, -, l6, l7, -⟩ := L V₀ le_rfl
  have later := sixGoalEndsPairLossesShut_later hχ hr (l6 t₀ l3 le_rfl) l7 fun k _ => nC k (by omega)
  obtain ⟨t₁, t01, ht₁, -⟩ := sixGoalEndsPairReturns_first (x := t₀ + 1) I
  -- from the second way in on, with the colours
  have key : ∀ r, t₁ < r → Departure (c r) (c (r + 1)) → ∃ a b, SixGoalEndsPairLossesCasesTame (c r) a b ∧ SixGoalEndsPairLossesShutOne m (c r) a b ∧ col a ≠ col b := fun r tr hd => by
    obtain ⟨q, q1, q2, q3, q4⟩ := sixGoalEndsPairLossesShut_prev (D := fun k => Departure (c k) (c (k + 1))) ht₁ tr
    obtain ⟨⟨x, y, Sq, Oq⟩, -⟩ := later q (by omega) q3
    obtain ⟨v, s, a', b', o, e, f, z, v1, s1, s2, -, -, -, -, -, -, -, St, -, -, -, Lg⟩ := sixGoalEndsPairLossesShut_chain hχ hr Sq Oq q3 q2 q4 hd fun k k1 _ => nC k (by omega)
    obtain ⟨g1, g2⟩ := St r (by omega) le_rfl
    exact ⟨a', b', g1, g2, Lg.1⟩
  have main : ∀ u, t₁ < u → Departure (c u) (c (u + 1)) → ∃ v s t a b o e f x, u < v ∧ v ≤ s ∧ s < t ∧ (∀ k, u + 1 ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) ∧ Departure (c t) (c (t + 1)) ∧
      SixGoalEndsPairLossesShutCall m col (c u) o e f x ∧ o * c (u + 1) e 0 < o * c u e 0 ∧ o * c (u + 1) f 0 ≤ o * c u f 0 ∧ Pair o (c v) x f ∧
      (∀ k, v ≤ k → k ≤ t → SixGoalEndsPairLossesCasesTame (c k) a b ∧ SixGoalEndsPairLossesShutOne m (c k) a b) ∧ (∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j) ∧
      c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesLong m col (c s) a b := fun u tu hu => by
    obtain ⟨x, y, Su, Ou, xy⟩ := key u tu hu
    obtain ⟨K₁, -, -, D⟩ := id Su
    obtain ⟨t, t1, ht, nt⟩ := sixGoalEndsPairReturns_first (x := u + 1) I
    obtain ⟨v, s, a, b, o, e, f, w, v1, s1, s2, P0, ef, h1, h2, X, Pv, wf, St, hh, ea, eb, Lg⟩ := sixGoalEndsPairLossesShut_chain hχ hr Su Ou hu t1 nt ht fun k k1 _ => nC k (by omega)
    exact ⟨v, s, t, a, b, o, e, f, w, v1, s1, s2, nt, ht, sixGoalEndsPairLossesShut_call hχ hr (nC u (by omega)) D.pair Ou xy P0 ef h1 X wf, h1, h2, Pv, St, hh, ea, eb, Lg⟩
  refine ⟨t₁ + 1, by omega, fun r h => tame r (by omega), fun r h hd => ⟨(later r (by omega) hd).2, ?_⟩, fun S VS => ?_⟩
  · obtain ⟨v, s, t, a, b, o, e, f, x, -, -, -, -, -, C, h1, -⟩ := main r h hd
    exact ⟨o, e, f, x, C, h1⟩
  · obtain ⟨u, u1, hu, -⟩ := sixGoalEndsPairReturns_first (x := S) I
    obtain ⟨v, s, t, a, b, o, e, f, x, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := main u (by omega) hu
    exact ⟨u, v, s, t, a, b, o, e, f, x, u1, k1, k2, k3, hu, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, (later u (by omega) hu).2, (later t (by omega) k5).2⟩

/-- **What a fair run of six robots does that never reaches `Goal3`**, from every start: from some round on every way in is of one end, from a state in `SixGoalEndsPairLossesShutCall`, again and again; or one `Pair` stays for ever, with the alternatives of `sixGoalEndsPairReturns_run`. -/
theorem sixGoalEndsPairLossesShut_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (never : ∀ r, T ≤ r → ¬ Goal3 6 m col (c r)) :
    (∃ V, T ≤ V ∧ (∀ r, V ≤ r → ∀ a b, Pair (-1) (c r) a b → SixGoalEndsPairLossesCasesTame (c r) a b) ∧
      (∀ r, V ≤ r → Departure (c r) (c (r + 1)) → ¬ SixGoalEndsPairLossesBothIn (c r) (c (r + 1)) ∧ ∃ o e f x, SixGoalEndsPairLossesShutCall m col (c r) o e f x ∧ o * c (r + 1) e 0 < o * c r e 0) ∧ ∀ S, V ≤ S → SixGoalEndsPairLossesShutLoss m col c S) ∨
      ∃ a b S, T ≤ S ∧ (∀ r, S ≤ r → Pair (-1) (c r) a b) ∧
      ((∀ U, ∃ r, U ≤ r ∧ SixGoalEndsPairReturnsLow (c r) (c (r + 1)) a b) ∨ ∀ r, S ≤ r → SixGoalEndsMoveRound (c r) (c (r + 1)) →
        (∀ z ∈ fiveQuietInner a b, InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) z) ∨ SixGoalEndsPairReturnsUnder (c r) (c (r + 1)) a b z) ∧
        ((∀ z ∈ fiveQuietInner a b, SixGoalEndsEpochsNear (c r a) (c r b) (c r z)) → ¬ SixGoalEndsReturnLow (c r) (c (r + 1)) a b → SixGoalEndsMovingFewLeft (c r) (c (r + 1)) a b)) := by
  refine (sixGoalEndsPairLossesCases_run hχ hr never).imp_left fun ⟨V, TV, tame, L⟩ => ?_
  refine sixGoalEndsPairLossesShut_often hχ hr (fun r h C => never r h (Or.inl C)) fun U => ?_
  obtain ⟨u, -, -, -, -, h1, -, -, h4, -⟩ := L (max U V) (le_max_right _ _)
  exact ⟨u, (le_max_left _ _).trans h1, h4⟩

end Six

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesShut
