module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesShut
public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsFarLandings
public import MobilityMatters.Survey.Separation.Opaque.SevenEndsFourBest

/-!
# Six robots: `Goal3` once reached comes to stay, and what is left for a run that never reaches it

Hub task #8133 (continues #8118, `Opaque/SixGoalEndsPairLossesShut.lean`, and #8112, `Opaque/SixGoalEndsFarLandings.lean`), on **our revised program** (`step5`, sixth revision, B; `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19; the changes of the ends after the full semicircle to Lemma 4, p. 20).  No survey row is booked.

**PARTIAL.  Item (4) is settled; items (1), (2) and (3) stay OPEN.**  Proved for every choice:

* **Item (4), whether `Goal3` stays once reached.**  Not at once: from every full semicircle with ends of two colours every fair run has, within `2 n + 4` epochs, a round with `Goal3` before it and not after it (`_leaves`); an admitted run of six robots with `Goal3` at the start is given (`_lost`).
  **But it comes back, and then it stays for ever**: within `99 n + 8` epochs after `Goal3` the run is in the final state, where the colours are separated and nothing changes any more (`_final`).  From a full semicircle on an end goes in in at most two rounds, for ever (`_twice`).
* **What this gives for item (2).**  Every fair run of six robots, from every start, does exactly one of two things (`_run`): it comes to the final state and stays there; or `Goal3` holds in NO round, and `Loss` comes after every round from some round on.  `Goal3` comes if and only if ends go in in only finitely many rounds (`_iff`).
  Whether the second case comes at all is not known.
* **A smaller state for item (1).**  In the round in which somebody comes to a heir place while the ends rest, EVERY robot of the circle is on a sharp place (`_comes`).  So `SixGoalEndsPairLossesLong` in the residual of #8118 becomes `Long` here, a condition on ONE configuration.
  The new `Loss` is contained in the old one (`_smaller`).  What is taken out is settled: before the full semicircle every old loss is also a new one, perhaps with another round `s` (`_settled`).  So for a whole run without the full semicircle the two residuals say the same; what is smaller is the state in round `s`.

"The circle" is the one over the ends as diameter.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others lower.  `Pair o p e f`: the same with `e` on the side of `o`.  `Departure`, "way in", "loss": an end goes in.  "Tame": `SixGoalEndsPairLossesCasesTame`, a bound for the depths.
"Heir place": the place of the circle at the angle `brk m` on either side, `m` the number of colours of the palette.  "Sharp place" (`FiveDepartureBoundSharp`): a rational place of the circle, at least as deep as the heir places.  `Goal3`: the full semicircle (`Circle`), or two colours and the end phase (`Last3`).
"Final state": `Done (step5 χ)`, separated semicircles, and no round changes anything.

## Status

All names start with `sixGoalEndsPairLossesCall` or `SixGoalEndsPairLossesCall`; the table leaves this out.  "Run" stands for the hypotheses `Chooser χ` and `Run (step5 χ) col σ c` (a fair semi-synchronous run with distinct places, every colour on two robots).  PROVED: axioms `propext`, `Classical.choice`, `Quot.sound` only.

| statement | name | status and hypotheses |
|---|---|---|
| **exactly one of two: the final state, with `Goal3` from then on; or `Goal3` in no round, and `Loss` after every round from some `V` on** | `_run` | PROVED, six robots.  Run |
| **`Goal3` in some round if and only if from some round on no end goes in** | `_iff` | PROVED, six robots.  Run |
| **within `99 n + 8` epochs after `Goal3`: the final state, which stays, with `Goal3`** | `_final` | PROVED, `n` robots.  Run; `Goal3` in round `t`; `99 n + 8` epochs from `t` to `T` |
| the same without a number of epochs | `_forever` | PROVED, `n` robots.  Run; `Goal3` in round `t` |
| the final state stays, and it is `Goal3` | `_done` | PROVED, `n` robots.  Run; two different robots; `Done (step5 χ)` in round `u` |
| **from a full semicircle on: at most two rounds in which an end goes in** | `_twice` | PROVED, `n` robots.  Run; `Circle` in round `u` |
| **a round with `Goal3` (full semicircle) before it and not after it** | `_leaves` | PROVED, `n` robots.  Run; full semicircle with the ends `a`, `b` in round `u`; `col a ≠ col b`; `2 n + 4` epochs from `u` to `T` |
| **an admitted run in which `Goal3` holds at the start and is lost later** | `_lost` | PROVED, six robots, two colours.  `Chooser χ` |
| its start and its colours; the start has distinct places, every colour on two robots, and is a full semicircle | `Start`, `Col`; `_start` | DEFINED; PROVED, no hypothesis |
| if ends go in again and again, `Goal3` holds in no round | `_never` | PROVED, `n` robots.  Run; `Departure` again and again |
| from a full semicircle on `step5` does what `sevenEndsRuleStep` does | `_follows` | PROVED, `n` robots.  Run; `Circle` in round `u` |
| **ends that go in again and again: from some round on every `Pair` is tame, every way in is of one end only and from `SixGoalEndsPairLossesShutCall`, and `Loss` after every round** | `_often` | PROVED, six robots.  Run; `Departure` again and again (no hypothesis on `Circle`) |
| `SixGoalEndsPairLossesLong`, and every robot of the circle between the ends is on a sharp place | `Long` | DEFINED, a condition on one configuration, six robots |
| `SixGoalEndsPairLossesShutLoss` with this state in round `s` | `Loss` | DEFINED, six robots |
| **the new `Loss` is contained in the old one** | `_smaller` | PROVED for every sequence of configurations.  `Loss` |
| **what is taken out does not come** | `_settled` | PROVED, six robots.  Run; no `Circle` from `S` on; `SixGoalEndsPairLossesShutLoss` after `S` |
| a round with resting ends in `Long` before the next way in | `_before` | PROVED, six robots.  Run; tame in all rounds from `v` to `t`; nobody on a heir place in round `v`; `v ≤ t`; no `Departure` and no `Circle` from `v` to before `t`; `Departure` in round `t` |
| **who comes to a heir place while the ends rest: every robot of the circle is on a sharp place** | `_comes` | PROVED, six robots.  Run; `Pair (-1)` in round `v`; both ends rest in it; `j` is no end, on a heir place after it and not before it |
| the same for one round | `_heirMove` | PROVED, `n` robots.  Distinct places; `Pair (-1)`; signs `1` or `-1`; `FiveQuietFull` for `j` and its target; `j` is no end, moves, and lands on the circle at the height of a heir place |
| the same in the frame of the robot; in the chart | `_frame`; `_told` | PROVED, `n` robots.  For `_frame`: `0 < m`, distinct places, level ends `a` left of `b`, both in sight of `i`, `i` no end, below them and on the circle, all in sight on it, the target on the circle at the height of a heir place.  For `_told`: `Reads`, `0 < m`, all of `B` below the ends, `B.card < E.I`, a long move |

## The argument

**Item (4).**  On a full semicircle, and in all states that come from it, `step5` and the changed program of `SevenEndsRule.lean` do the same (`sevenEndsReturn_same`, `sevenEndsReturn_next`).  So the results of #7946 and #8016 about that program hold for `step5` from there on.  `Last3` leads to the final state by `lemma6R_step5`.  The final state does not change, so no end goes in any more.
Hence a run with infinitely many ways in has `Goal3` in no round, and `sixGoalEndsPairLossesShut_often` applies without its hypothesis on the full semicircle.  With `sixGoalEndsFarLandings_run` this is `_run`.

**The state in round `s`.**  Only the command of a leader leads to the height of a heir place, and it is obeyed only if the grid test holds and there is one leader.  So every robot of the circle is on a grid point, or is this leader, and shows a code.  All these places are sharp.  The proofs of `_frame` and `_heirMove` are those of `fiveDepartureBound_frame` and `_heirMove` with this stronger conclusion.

## What is not covered

* **Item (1): whether `SixGoalEndsPairLossesShutCall` comes in a run, and whether `Loss` follows it.**  Neither excluded nor shown to come.
* **Item (2): whether every fair run reaches `Goal3`, or some run has infinitely many losses.**  `_run` only says that nothing else is possible.  No bound on the number of losses before `Goal3`.
* **Item (3): the first way in, in round `T` itself, from the first tame `Pair`, with both ends going in.**  Not treated: not excluded, and not shown to come.
* Whether the outermost robot `x` is the robot on the heir place, and whether this robot has the colour of the other end.  By hand I found no proof: another robot of the circle may slide upwards, past the height of the heir place, in the round in which the heir comes.
* No configuration is given that is in `SixGoalEndsPairLossesLong` and not in `Long`; proved are the containment and that nothing is lost by it.
* Losses before the first tame `Pair`, except for what `_run`, `_iff` and `_never` say about every run.
* A bound on the number of epochs until `Goal3`, or until the round `V` of `_often` and `_run`; so also `FiveCircleFlagGoal χ 6 K`, for every `K`.  The bounds of `_final` and `_leaves` count from a round that has `Goal3`, or a full semicircle with ends of two colours.
* Whether the numbers `99 n + 8`, `2 n + 4` are best possible, and whether two rounds of `_twice` are attained by six robots.
* `_leaves` for a full semicircle with ends of one colour, and whether `Goal3` can be lost from the end phase `Last3`.
* Six robots only in `_run`, `_iff`, `_often` and all statements about losses.
* The algorithm as printed, and Theorem 1 of the paper.

Everything marked PROVED is a proof in Lean; no computation is used, and no search or simulation was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCall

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
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf flip_fst flip_snd)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_refl)
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH diam_ends ends_unique noH_of_gw Opened PTwo0 One two_round one_round none_round)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (Fall Hang Rises Lands Arc5 exists_fall first_round fresh5)
open MobilityMatters.Survey.Separation.Opaque.FiveLemma5 (Kp Lead kp_step led_round num_of lemma5R_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (keepsDistinct_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Phase last_phase)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl)
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
open MobilityMatters.Survey.Separation.Opaque.SevenEndsRule
open MobilityMatters.Survey.Separation.Opaque.SevenEndsLandings
open MobilityMatters.Survey.Separation.Opaque.SevenEndsWindow
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesShut
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsFarLandings (sixGoalEndsFarLandings_run sixGoalEndsFarLandings_finite)
open MobilityMatters.Survey.Separation.Opaque.SevenEndsReturn
open MobilityMatters.Survey.Separation.Opaque.SevenEndsFourBest (sevenEndsFourBest_twice)

noncomputable section

open Classical

/-! ## Who comes to a heir place: everybody on the circle is on a sharp place -/

section Told

variable {n m : ℕ} {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n} {u : ℝ × ℝ}

/-- **A long move ends at the height of a heir place only if every robot of the semicircle is on a grid point or is a leader with a code.**  `fiveDepartureBound_told` with the grid test and the only leader. -/
theorem sixGoalEndsPairLossesCall_told (H : Reads E w col B a b i) (hm : 0 < m) {g : Prop} (hN : ∀ j ∈ B, (w j).2 < 0) (hB : B.card < E.I) (hu : act3 E g = .go u) :
    u = w i ∨ u.2 < (heirPt E 1).2 ∨ ∀ j ∈ B, 0 < E.idx (w j) ∨ (E.Arc (w j) ∧ 0 < E.code (w j)) := by
  rcases fiveDepartureBound_told H hm hN hB hu with h | h | ⟨hx, l₀, hl₀, -, hA₀, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  have hnA : ¬ E.Arc (w i) := fun h => by rw [idx_of_arc h] at hx; exact lt_irrefl _ hx
  have grid : ∀ (e : ℝ) (f : ℕ), 1 ≤ f → f < E.I → (E.grid e f).2 < (heirPt E 1).2 := fun e f h1 h2 => TwoGrid.grid_below_heir hm e 1 h1 h2.le
  rcases H.act_prot hm hN hB hu with h | ⟨-, -, hP⟩
  · exact Or.inl h
  right
  rcases hP with ⟨h, -⟩ | ⟨hi, -, -, e, he, -, h2⟩ | ⟨-, -, -, hA, -⟩ | ⟨-, -, -, hA, -⟩ | ⟨-, -, hG, -, l, -, -, -, t, -, hc, h⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, f, h1, h2, h3, -⟩ | ⟨-, -, -, hn, -, -, -⟩
  · unfold act3 at hu
    split_ifs at hu <;> exact absurd (H.heir_of h) ‹_›
  · left
    rw [h2]
    refine TwoGrid.grid_below_heir hm e 1 (Nat.succ_pos _) (le_trans ?_ hB.le)
    unfold Rk
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, fun h => lt_irrefl _ h.2⟩)
  · exact absurd hA hnA
  · exact absurd hA hnA
  · rcases h with ⟨-, -, f, h1, h2, h3⟩ | ⟨h, -⟩
    · left; rw [h3]; exact grid _ _ h1 h2
    · right
      intro j hj
      rcases hG.2 j hj with k | k
      · refine Or.inr ⟨k, ?_⟩
        rw [h j hj k, hc]; unfold View.mv; omega
      · exact Or.inl k
  · left; rw [h3]; exact grid _ _ h1 h2
  · exact absurd hA₀ (hn l₀ hl₀)

end Told

section Frame

variable {n m : ℕ} {col : Fin n → Fin m} {i : Fin n} {χ : Choice}

/-- **Who goes along the circle to the height of a heir place** does so only if every robot of the circle is on a sharp place; in its frame.  The proof is that of `fiveDepartureBound_frame`, with the stronger lemma above. -/
theorem sixGoalEndsPairLossesCall_frame {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst))
    (hO : OnCirc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst))) (hh : (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) 1 = q a 1 - radius (q a) (q b) * Real.sin (brk m)) :
    midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = q i ∨ ∀ j, j ≠ a → j ≠ b → OnCirc (q a) (q b) (q j) → FiveDepartureBoundSharp m (q a) (q b) (q j) := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hA : ∀ y, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, h4⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact absurd h.2 (not_lt.2 h4)
  have hLo : ∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, _, h5⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact h5 h.1
  unfold midRule5By at hO hh ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC] at hO hh ⊢
  unfold circleRule5By at hO hh ⊢
  rw [ite_eq_left (Or.inl hLo)] at hO hh ⊢
  have nr : ∀ {T : Finset P} {x : P}, q a ∈ T → q b ∈ T → Good T (q i) x → OnCirc (q a) (q b) x → x 1 = q a 1 - radius (q a) (q b) * Real.sin (brk m) → False := fun {T x} h1 h2 h3 h4 h5 => by
    obtain ⟨r, hr⟩ := fiveDepartureBound_ratHeir hm hab h5
    refine FourRise.good_no_ratPt h1 h2 hl hab h3 (FourRise.ratPt_of hab h4 ?_ hr)
    have := mul_pos (radius_pos' hab) (lt_trans (by norm_num) (fiveDepartureBound_sin hm))
    rw [h5]; linarith
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => exact Or.inl rfl
  | project =>
    rw [h] at hO hh
    exact (nr ha hb (slide_good hab ha hb hz hC hlt) hO hh).elim
  | jump r =>
    rw [h] at hO hh
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    obtain ⟨r0, r1, r2⟩ := dive_strip hm hab _ hL' hU
    rw [← hr] at r0 r1 r2
    exact (nr (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) (dive_good hm hab ha hb hC hlt r0 r1 r2).1 hO hh).elim
  | go u =>
    rw [h] at hO hh
    obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
    have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
    have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
      rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
      · rw [h]; exact ca
      · rw [h]; exact cb
      · exact h.1
    have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
      by_cases e : j = i
      · rw [e]; exact hlt
      obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
      rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq hC si j3 e, rfl⟩) with h | h | h
      · exact absurd (hq h) j1
      · exact absurd (hq h) j2
      · exact h.2
    have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
    have H := reads_cv (col := col) hm hq hl hab hi si hlow
    have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
    have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
    have hT0 : u = cp (Num q m a b) (q a) (q b) (q i) ∨ Target u := (H.act_prot hm hN0 hB h).imp id fun h => h.1
    rcases hT0 with h' | hT
    · left
      replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨-, -, -, h4⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      have eN : (viewAt (q a) (q b) (q i) (globalView col q i)).n = (Num q m a b).n := view_num hm hq hl hab hC si
      have e1 : (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha := alpha_num (chart_n hm)
      have e2 : (cv q col a b i).alpha = (Num q m a b).alpha := alpha_num hN
      have hu := fiveDepartureBound_heirChart (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm hab hO hh
      have hmem : ∀ j ∈ Bod q a b, 0 < (cv q col a b i).idx (cp (Num q m a b) (q a) (q b) (q j)) ∨ ((cv q col a b i).Arc (cp (Num q m a b) (q a) (q b) (q j)) ∧
          0 < (cv q col a b i).code (cp (Num q m a b) (q a) (q b) (q j))) → FiveDepartureBoundSharp m (q a) (q b) (q j) := fun j hj hi => by
        have c1 := (mem_bod.1 hj).2.2
        have c2 := (cp_low (D := Num q m a b) hm hab c1 (hlow j hj)).1
        refine fiveDepartureBound_sharp (D := Num q m a b) hm hab c1 (hlow j hj) ?_ ?_
        · rcases hi with hi | ⟨-, hi⟩
          · exact FiveFresh.target_idx hm c2 hi
          · exact FiveFresh.target_codes hm c2 hi
        · have := TwoGrid.below_heir (D := cv q col a b i) hm 1 (u := cp (Num q m a b) (q a) (q b) (q j)) (hi.symm.imp (fun h => h.1) id)
          rwa [TwoGrid.heir_snd, e2] at this
      rw [h4] at hu
      rcases sixGoalEndsPairLossesCall_told H hm hN0 hB h with h' | h' | h'
      · left
        replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
        rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
        have hR := (radius_pos' hab).ne'
        have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
          rw [h']; exact bend_back hm _
        show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
          (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
        rw [h3]
        refine P_ext ?_ ?_
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · rw [TwoGrid.heir_snd, show (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha from e1, hu] at h'
        right
        exact absurd h' (lt_irrefl _)
      · exact Or.inr fun j j1 j2 j3 => hmem j (mem_bod.2 ⟨j1, j2, j3⟩) (h' j (mem_bod.2 ⟨j1, j2, j3⟩))

end Frame

section Plane

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b j : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **The same in the plane**, for every number of robots and every choice. -/
theorem sixGoalEndsPairLossesCall_heirMove (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (F : FiveQuietFull p a b j (step5 χ n m col τ s p j)) (hj : j ∈ fiveQuietInner a b)
    (hm : step5 χ n m col τ s p j ≠ p j) (hO : OnCirc (p a) (p b) (step5 χ n m col τ s p j))
    (hh : step5 χ n m col τ s p j 1 = p a 1 - radius (p a) (p b) * Real.sin (brk m)) :
    ∀ k ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p k) → FiveDepartureBoundSharp m (p a) (p b) (p k) := by
  have sa := F.sa
  have sb := F.sb
  have hC := F.circ
  have hall := F.all
  have hσ : j ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa' : SeesOpaque p j a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p j b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hr := (mid5_sees (col := col) (χ := χ) B ja jb ((sv a').2 sa') ((sv b').2 sb')).1
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have lev := H.lev.symm
  have cv : ∀ y, OnCirc (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ OnCirc (p a) (p b) y := fun y => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev.symm
  have a1 : p a' 1 = p a 1 := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exact lev.symm
  have sh : ∀ y, FiveDepartureBoundSharp m (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) → FiveDepartureBoundSharp m (p a) (p b) y := fun y h =>
    fiveDepartureBound_sharpFlip (hs j) (A := p a') (B := p b') (by rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']; exacts [lev.symm, lev])
      (by rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']; exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩]) h
  have hrad : radius (fl (s j) p a') (fl (s j) p b') = radius (p a) (p b) := by
    have h : radius (fl (s j) p a') (fl (s j) p b') = radius (p a') (p b') := by
      rw [k0, k0]; unfold radius; simp only [flip_zero']
      rw [← mul_sub, abs_mul]; rcases hs j with h | h <;> rw [h] <;> norm_num
    rw [h]; rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    unfold radius; rw [abs_sub_comm]
  have M := sixGoalEndsPairLossesCall_frame (χ := χ) (col := col) (Fin.pos (col j)) hq B.level B.lt ja jb ((sv a').2 sa') ((sv b').2 sb') (low j ja jb) ((cv _).2 hC) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a'
    · left; rw [ka]
    by_cases kb : k = b'
    · right; left; rw [kb]
    refine Or.inr (Or.inr ⟨(cv _).2 (hall k (fiveQuiet_inner.2 ?_) k1 ((sv k).1 k2)), low k ka kb⟩)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at ka <;> rw [h4] at kb
    · exact ⟨kb, ka⟩
    · exact ⟨ka, kb⟩) (by rw [← hr, ← hx]; exact (cv _).2 hO) (by
      rw [← hr, ← hx, hrad]; simp only [flip_one']; rw [hh, a1])
  rcases M with M | M
  · rw [← hr] at M
    exact absurd (by rw [e1, M]; exact Program.flip_flip (hs j) _) hm
  · intro k hk Ck
    obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
    exact sh _ (M k (by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption) (by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption) ((cv _).2 Ck))

end Plane

/-! ## The smaller residual -/

section Residual

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {a b : Fin 6} {S T t v : ℕ}

/-- **The state in the round in which somebody comes to a heir place**, a condition on ONE configuration: `SixGoalEndsPairLossesLong`, and EVERY robot on the circle between the ends is on a sharp place, that is at a rational place at least as deep as the heir places. -/
def SixGoalEndsPairLossesCallLong (m : ℕ) (col : Fin 6 → Fin m) (p : Config 6) (a b : Fin 6) : Prop :=
  SixGoalEndsPairLossesLong m col p a b ∧ ∀ k ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p k) → FiveDepartureBoundSharp m (p a) (p b) (p k)

/-- **If somebody comes to a heir place while the ends rest, then every robot on the circle between the ends was on a sharp place.**  This is the second half of `SixGoalEndsPairLossesCallLong`; `sixGoalEndsPairLossesCall_before` gives the whole state, before the full semicircle. -/
theorem sixGoalEndsPairLossesCall_comes (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c v) a b) (ea : c (v + 1) a = c v a) (eb : c (v + 1) b = c v b) {j : Fin 6} (hj : j ∈ fiveQuietInner a b)
    (h : SixGoalEndsPairReturnsHeir m (c (v + 1)) a b j) (h' : ¬ SixGoalEndsPairReturnsHeir m (c v) a b j) : ∀ k ∈ fiveQuietInner a b, OnCirc (c v a) (c v b) (c v k) → FiveDepartureBoundSharp m (c v a) (c v b) (c v k) := by
  obtain ⟨hm, sa, sb, hC, all⟩ := sixGoalEndsPairLossesShut_came hχ hr H ea eb hj h h'
  obtain ⟨hO, hh⟩ := h
  rw [ea, eb] at hO hh
  obtain ⟨s, hs, es⟩ := hr.step v
  rw [es] at hm hO hh
  exact sixGoalEndsPairLossesCall_heirMove (hr.inj v) H hs (fiveQuiet_circle (hr.inj v) H hs hj sa sb hC all hm) hj hm hO hh

/-- **Two losses, one after the other, from round `S` on: what is left.**  `SixGoalEndsPairLossesShutLoss` with `SixGoalEndsPairLossesCallLong` for `SixGoalEndsPairLossesLong` in round `s`. -/
def SixGoalEndsPairLossesCallLoss (m : ℕ) (col : Fin 6 → Fin m) (c : ℕ → Config 6) (S : ℕ) : Prop := ∃ u v s t a b o e f x, S ≤ u ∧ u < v ∧ v ≤ s ∧ s < t ∧ Departure (c u) (c (u + 1)) ∧ (∀ k, u + 1 ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) ∧ Departure (c t) (c (t + 1)) ∧
  SixGoalEndsPairLossesShutCall m col (c u) o e f x ∧ o * c (u + 1) e 0 < o * c u e 0 ∧ o * c (u + 1) f 0 ≤ o * c u f 0 ∧ Pair o (c v) x f ∧
  (∀ k, v ≤ k → k ≤ t → SixGoalEndsPairLossesCasesTame (c k) a b ∧ SixGoalEndsPairLossesShutOne m (c k) a b) ∧ (∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j) ∧
  c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesCallLong m col (c s) a b ∧ ¬ SixGoalEndsPairLossesBothIn (c u) (c (u + 1)) ∧ ¬ SixGoalEndsPairLossesBothIn (c t) (c (t + 1))

/-- **The new residual is in the old one.** -/
theorem sixGoalEndsPairLossesCall_smaller (h : SixGoalEndsPairLossesCallLoss m col c S) : SixGoalEndsPairLossesShutLoss m col c S := by
  obtain ⟨u, v, s, t, a, b, o, e, f, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact ⟨u, v, s, t, a, b, o, e, f, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16.1, h17, h18⟩

/-- **From a tame `Pair` with nobody on a heir place to a way in: somebody comes to a heir place in between, in a round `s` in which the ends rest, from `SixGoalEndsPairLossesCallLong`.** -/
theorem sixGoalEndsPairLossesCall_before (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (tame : ∀ k, v ≤ k → k ≤ t → SixGoalEndsPairLossesCasesTame (c k) a b) (hv : ∀ j ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c v) a b j) (vt : v ≤ t)
    (nd : ∀ k, v ≤ k → k < t → ¬ Departure (c k) (c (k + 1))) (ht : Departure (c t) (c (t + 1))) (nC : ∀ k, v ≤ k → k < t → ¬ Circle (c k)) :
    ∃ s, v ≤ s ∧ s < t ∧ c (s + 1) a = c s a ∧ c (s + 1) b = c s b ∧ SixGoalEndsPairLossesCallLong m col (c s) a b := by
  have P : ∀ k, v ≤ k → k ≤ t → Pair (-1) (c k) a b := fun k h1 h2 => by obtain ⟨K, -, -, D⟩ := tame k h1 h2; exact D.pair
  have m2 : 2 ≤ m := by
    rcases fiveDepartures_who (P t vt le_rfl) ht with g | g
    · exact sixGoalEndsPairLosses_colours hr (P t vt le_rfl) g
    · exact sixGoalEndsPairLosses_colours hr (Pair.swap (P t vt le_rfl)) (by linarith)
  -- the first round after which somebody is on a heir place
  have hex : ∃ k, v ≤ k ∧ ∃ j ∈ fiveQuietInner a b, SixGoalEndsPairReturnsHeir m (c k) a b j := ⟨t, vt, sixGoalEndsPairReturns_taken hr (P t vt le_rfl) ht⟩
  obtain ⟨g1, j, hj, gj⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨vt, sixGoalEndsPairReturns_taken hr (P t vt le_rfl) ht⟩
  have hmin : ∀ k, v ≤ k → k < Nat.find hex → ∀ i ∈ fiveQuietInner a b, ¬ SixGoalEndsPairReturnsHeir m (c k) a b i := fun k h1 h2 i hi h => Nat.find_min hex h2 ⟨h1, i, hi, h⟩
  generalize Nat.find hex = k at g1 gj hle hmin
  have vk : v ≠ k := fun h => hv j hj (h ▸ gj)
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have vs : v ≤ s := by omega
  have n0 := nd s vs (by omega)
  -- the ends rest: after a way out nobody is on a heir place
  have rest : ¬ SixGoalEndsMoveRound (c s) (c (s + 1)) := fun M => sixGoalEndsPairLossesCases_wayOut hχ hr m2 (tame s vs (by omega)) n0 M j hj gj
  have re := not_or.1 fun h => rest ((sixGoalEndsMove_who (P s vs (by omega))).2 h)
  have ea := not_not.1 re.1
  have eb := not_not.1 re.2
  have h0 := hmin s vs (Nat.lt_succ_self s) j hj
  refine ⟨s, vs, by omega, ea, eb, ?_, sixGoalEndsPairLossesCall_comes hχ hr (P s vs (by omega)) ea eb hj gj h0⟩
  exact sixGoalEndsPairLosses_comes hχ hr (P s vs (by omega)) (nC s vs (by omega)) ea eb hj gj h0

/-- What is taken out does not come between two losses: every `SixGoalEndsPairLossesShutLoss` before the full semicircle is a `SixGoalEndsPairLossesCallLoss`, perhaps with another round `s`. -/
theorem sixGoalEndsPairLossesCall_settled (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (nC : ∀ k, S ≤ k → ¬ Circle (c k)) (h : SixGoalEndsPairLossesShutLoss m col c S) : SixGoalEndsPairLossesCallLoss m col c S := by
  obtain ⟨u, v, s, t, a, b, o, e, f, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, -, -, h17, h18⟩ := h
  obtain ⟨s', s1, s2, ea, eb, L⟩ := sixGoalEndsPairLossesCall_before hχ hr (fun k k1 k2 => (h12 k k1 k2).1) h13 (by omega) (fun k k1 k2 => h6 k (by omega) k2) h7 fun k k1 _ => nC k (by omega)
  exact ⟨u, v, s', t, a, b, o, e, f, x, h1, h2, s1, s2, h5, h6, h7, h8, h9, h10, h11, h12, h13, ea, eb, L, h17, h18⟩

end Residual

/-! ## After `Goal3` -/

section After

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b : Fin n} {t T u : ℕ}

/-- **From a full semicircle on `step5` does what the changed program of `SevenEndsRule` does**, for every number of robots. -/
theorem sixGoalEndsPairLossesCall_follows (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hC : Circle (c u)) (T : ℕ) : SevenEndsRuleFollows χ col σ c u T := by
  obtain ⟨a, b, D, hon⟩ := id hC
  by_cases h2 : TwoColours col
  · have key : ∀ r, u ≤ r → SevenEndsReturnState col (c r) := fun r h => by
      induction r, h using Nat.le_induction with
      | base => exact .ring a b ⟨D, hon⟩
      | succ r _ ih =>
        obtain ⟨s, hs, e⟩ := hr.step r
        rw [e]; exact sevenEndsReturn_next hχ hr.twice h2 (hr.inj r) hs ih
    intro r h _
    obtain ⟨s, hs, e⟩ := hr.step r
    exact ⟨s, hs, e.trans (sevenEndsReturn_same (key r h) (hr.inj r) hs).symm⟩
  · have hD := oneColour_step5 χ n m col (c u) hr.twice h2 (hr.inj u) hC
    have key : ∀ r, u ≤ r → c r = c u := fun r h => by
      induction r, h using Nat.le_induction with
      | base => rfl
      | succ r _ ih =>
        obtain ⟨s, hs, e⟩ := hr.step r
        rw [e, ih]; exact hD.2 _ s hs
    intro r h _
    obtain ⟨s, hs, e⟩ := hr.step r
    exact ⟨s, hs, e.trans (sevenEndsReturn_under (hr.inj r) (by rw [key r h]; exact D) hs).symm⟩

/-- **From a full semicircle on an end goes in in at most two rounds**, for ever: `sevenEndsFourBest_twice` for `step5`. -/
theorem sixGoalEndsPairLossesCall_twice (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hC : Circle (c u)) (T : ℕ) : (departures c u T).card ≤ 2 :=
  sevenEndsFourBest_twice hχ hr.twice (hr.inj u) hC (sixGoalEndsPairLossesCall_follows hχ hr hC T)

/-- The final state is `Goal3`, and it stays. -/
theorem sixGoalEndsPairLossesCall_done (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ab : a ≠ b) (hD : Done (step5 χ) n m col (c u)) : ∀ r, u ≤ r → c r = c u ∧ Goal3 n m col (c r) := fun r h => by
  have e : c r = c u := by
    induction r, h using Nat.le_induction with
    | base => rfl
    | succ r _ ih =>
      obtain ⟨s, hs, e⟩ := hr.step r
      rw [e, ih]; exact hD.2 _ s hs
  refine ⟨e, ?_⟩
  rw [e]
  by_cases hC : Circle (c u)
  · exact Or.inl hC
  · exact Or.inr (FiveFourAfter.fiveFourAfter_last hχ (hr.inj u) hr.twice ⟨a, b, ab⟩ hD hC)

/-- **(4), once reached `Goal3` comes to stay**: within `99 n + 8` epochs the run is in the final state, in which the colours are separated; it does not change any more, and `Goal3` holds in it.  Every number `n` of robots, every choice, every fair schedule. -/
theorem sixGoalEndsPairLossesCall_final (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hG : Goal3 n m col (c t)) (E : EpochsBetween σ (99 * n + 8) t T) :
    ∃ u, t ≤ u ∧ u ≤ T ∧ Done (step5 χ) n m col (c u) ∧ ∀ r, u ≤ r → c r = c u ∧ Goal3 n m col (c r) := by
  have main : ∃ u, t ≤ u ∧ u ≤ T ∧ Done (step5 χ) n m col (c u) := by
    by_cases h2 : TwoColours col
    · rcases hG with hC | hL
      · exact sevenEndsReturn_circleDone hχ m col σ c hr t T ⟨h2, hC⟩ (E.mono (by omega))
      · exact lemma6R_step5 χ n m col σ c hr t T hL (E.mono (by omega))
    · exact ⟨t, le_rfl, E.le, oneColour_step5 χ n m col (c t) hr.twice h2 (hr.inj t) (hG.resolve_right fun h => h2 h.1)⟩
  obtain ⟨a, b, ab⟩ : ∃ a b : Fin n, a ≠ b := by
    obtain ⟨a, b, D, -⟩ | ⟨-, a, b, D, -⟩ := hG
    all_goals exact ⟨a, b, fun h => by have := D.left; rw [h] at this; exact lt_irrefl _ this⟩
  obtain ⟨u, u1, u2, hD⟩ := main
  exact ⟨u, u1, u2, hD, sixGoalEndsPairLossesCall_done hχ hr ab hD⟩

/-- The same without a number of epochs. -/
theorem sixGoalEndsPairLossesCall_forever (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hG : Goal3 n m col (c t)) : ∃ u, t ≤ u ∧ Done (step5 χ) n m col (c u) ∧ ∀ r, u ≤ r → c r = c u ∧ Goal3 n m col (c r) := by
  obtain ⟨T, E⟩ := exists_epochsBetween hr.ssync.2 (99 * n + 8) t
  obtain ⟨u, h1, -, h2⟩ := sixGoalEndsPairLossesCall_final hχ hr hG E
  exact ⟨u, h1, h2⟩

/-- **So with ends that go in again and again `Goal3` holds in NO round at all.** -/
theorem sixGoalEndsPairLossesCall_never (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (I : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) (t : ℕ) : ¬ Goal3 n m col (c t) := fun hG => by
  obtain ⟨u, -, -, h⟩ := sixGoalEndsPairLossesCall_forever hχ hr hG
  obtain ⟨r, h1, o, e, -, -, h2⟩ := I u
  rw [(h r h1).1, (h (r + 1) (by omega)).1] at h2
  exact lt_irrefl _ h2

/-- **(4), `Goal3` does not stay at once**: from every full semicircle with ends of two colours every fair run comes, within `2 n + 4` epochs, to a round `r` with `Goal3` before it and not after it. -/
theorem sixGoalEndsPairLossesCall_leaves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Ring (c u) a b) (ab : col a ≠ col b) (E : EpochsBetween σ (2 * n + 4) u T) :
    ∃ r, u ≤ r ∧ r < T ∧ Circle (c r) ∧ Goal3 n m col (c r) ∧ ¬ Goal3 n m col (c (r + 1)) := by
  obtain ⟨r, h1, h2, hC, D⟩ := sevenEndsReturn_occurs hχ hr.twice (hr.inj u) H ab (fun r _ _ => hr.ssync.1 r) (sixGoalEndsPairLossesCall_follows hχ hr H.circle T) E
  obtain ⟨x, y, hD, hon⟩ := id hC
  obtain ⟨s, hs, e⟩ := hr.step r
  obtain ⟨h3, hN, hO⟩ := sevenEndsReturn_departs χ hr.twice (hr.inj r) ⟨hD, hon⟩ hs e D
  obtain ⟨T', E'⟩ := exists_epochsBetween hr.ssync.2 n (r + 1)
  obtain ⟨w, h4, -, -, -, -, h5⟩ := sevenEndsReturn_rebuild hχ hr h3 hC hN hO le_rfl E'
  exact ⟨r, h1, h2, hC, Or.inl hC, fun h => h.elim hO fun h => (h5 (r + 1) (by omega) h4).2 h.2⟩

end After

/-! ## Six robots -/

section Six

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {T : ℕ}

/-- **Ends that go in again and again: the residual**, in every run in which they do, also without a hypothesis on the full semicircle. -/
theorem sixGoalEndsPairLossesCall_often (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (I : ∀ S, ∃ r, S ≤ r ∧ Departure (c r) (c (r + 1))) :
    ∃ V, (∀ r, V ≤ r → ∀ a b, Pair (-1) (c r) a b → SixGoalEndsPairLossesCasesTame (c r) a b) ∧
      (∀ r, V ≤ r → Departure (c r) (c (r + 1)) → ¬ SixGoalEndsPairLossesBothIn (c r) (c (r + 1)) ∧ ∃ o e f x, SixGoalEndsPairLossesShutCall m col (c r) o e f x ∧ o * c (r + 1) e 0 < o * c r e 0) ∧ ∀ S, V ≤ S → SixGoalEndsPairLossesCallLoss m col c S := by
  have nC : ∀ k, ¬ Circle (c k) := fun k h => sixGoalEndsPairLossesCall_never hχ hr I k (Or.inl h)
  obtain ⟨V, -, h1, h2, h3⟩ := sixGoalEndsPairLossesShut_often (T := 0) hχ hr (fun k _ => nC k) I
  exact ⟨V, h1, h2, fun S h => sixGoalEndsPairLossesCall_settled hχ hr (fun k _ => nC k) (h3 S h)⟩

/-- **Every fair run of six robots, from every start and for every choice, does exactly one of two things.**  It comes to the final state and stays there, with `Goal3` from then on; or `Goal3` holds in no round, and after every round from some round `V` on there are two losses as in `SixGoalEndsPairLossesCallLoss`. -/
theorem sixGoalEndsPairLossesCall_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) :
    Xor (∃ u, Done (step5 χ) 6 m col (c u) ∧ ∀ r, u ≤ r → c r = c u ∧ Goal3 6 m col (c r)) ((∀ t, ¬ Goal3 6 m col (c t)) ∧ ∃ V, ∀ S, V ≤ S → SixGoalEndsPairLossesCallLoss m col c S) := by
  by_cases h : ∃ t, Goal3 6 m col (c t)
  · obtain ⟨t, h⟩ := h
    obtain ⟨u, -, h1, h2⟩ := sixGoalEndsPairLossesCall_forever hχ hr h
    exact Or.inl ⟨⟨u, h1, h2⟩, fun g => g.1 t h⟩
  · push Not at h
    obtain ⟨V, -, -, h3⟩ := sixGoalEndsPairLossesCall_often hχ hr (sixGoalEndsFarLandings_run (T := 0) hχ hr fun r _ => h r)
    exact Or.inr ⟨⟨h, V, h3⟩, fun ⟨u, _, g⟩ => h u (g u le_rfl).2⟩

/-- **`Goal3` in some round, exactly if ends go in in only finitely many rounds.** -/
theorem sixGoalEndsPairLossesCall_iff (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) : (∃ t, Goal3 6 m col (c t)) ↔ ∃ V, ∀ r, V ≤ r → ¬ Departure (c r) (c (r + 1)) := by
  refine ⟨fun ⟨t, h⟩ => ?_, fun ⟨V, h⟩ => ?_⟩
  · by_contra k
    push Not at k
    exact sixGoalEndsPairLossesCall_never hχ hr k t h
  · obtain ⟨r, -, g⟩ := sixGoalEndsFarLandings_finite hχ hr h 0
    exact ⟨r, g⟩

/-- Six places of a full semicircle, with rational coordinates. -/
def sixGoalEndsPairLossesCallStart : Config 6 := ![!₂[-1, 0], !₂[1, 0], !₂[0, -1], !₂[3 / 5, -4 / 5], !₂[-3 / 5, -4 / 5], !₂[4 / 5, -3 / 5]]

/-- Two colours, three robots of each; the ends `0` and `1` have two colours. -/
def sixGoalEndsPairLossesCallCol : Fin 6 → Fin 2 := ![0, 1, 0, 1, 0, 1]

theorem sixGoalEndsPairLossesCall_start : Function.Injective sixGoalEndsPairLossesCallStart ∧ Twice sixGoalEndsPairLossesCallCol ∧ Ring sixGoalEndsPairLossesCallStart 0 1 := by
  have R : radius (sixGoalEndsPairLossesCallStart 0) (sixGoalEndsPairLossesCallStart 1) = 1 := by
    rw [fiveDepartureBound_radius (by simp [sixGoalEndsPairLossesCallStart])]; simp [sixGoalEndsPairLossesCallStart]
  have C : midX (sixGoalEndsPairLossesCallStart 0) (sixGoalEndsPairLossesCallStart 1) = 0 := by unfold midX; simp [sixGoalEndsPairLossesCallStart]
  refine ⟨fun i j h => ?_, fun i => ?_, ⟨by simp [sixGoalEndsPairLossesCallStart], by simp [sixGoalEndsPairLossesCallStart], fun i i0 i1 => ?_⟩, fun i => ?_⟩
  · have g0 := congrArg (fun q : P => q 0) h
    have g1 := congrArg (fun q : P => q 1) h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [sixGoalEndsPairLossesCallStart] at g0 g1; try linarith)
  · fin_cases i
    exacts [⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩, ⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩]
  · unfold InDisc
    rw [R, C]
    fin_cases i <;> first | exact absurd rfl i0 | exact absurd rfl i1 | (simp [sixGoalEndsPairLossesCallStart]; try norm_num)
  · unfold unitOf Program.unit OnC
    rw [R, C]
    fin_cases i <;> (simp [sixGoalEndsPairLossesCallStart]; try norm_num)

/-- **An admitted fair run of six robots in which `Goal3` holds at the start and is lost later**, for every choice. -/
theorem sixGoalEndsPairLossesCall_lost (hχ : Chooser χ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) sixGoalEndsPairLossesCallCol σ c ∧ Goal3 6 2 sixGoalEndsPairLossesCallCol (c 0) ∧
    ∃ r, Goal3 6 2 sixGoalEndsPairLossesCallCol (c r) ∧ ¬ Goal3 6 2 sixGoalEndsPairLossesCallCol (c (r + 1)) := by
  obtain ⟨hp, tw, H⟩ := sixGoalEndsPairLossesCall_start
  obtain ⟨σ, c, hr, c0, -⟩ := sevenEndsRule_asRun (τ := Set.univ) (s := fun _ => 1) hχ tw ⟨0, trivial⟩ hp fun _ => Or.inl rfl
  obtain ⟨T, E⟩ := exists_epochsBetween hr.ssync.2 (2 * 6 + 4) 0
  obtain ⟨r, -, -, -, h1, h2⟩ := sixGoalEndsPairLossesCall_leaves hχ hr (by rw [c0]; exact H) (by decide) E
  exact ⟨σ, c, hr, Or.inl (by rw [c0]; exact H.circle), r, h1, h2⟩

end Six

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsPairLossesCall
