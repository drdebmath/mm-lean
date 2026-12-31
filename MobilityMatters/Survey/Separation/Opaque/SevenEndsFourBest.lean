module

public import MobilityMatters.Survey.Separation.Opaque.SevenEndsSixBest

/-!
# The changed going-out rule: four epochs are best possible, and from every full circle an end goes in in at most two rounds

Row of [Pyati2026Separation] Theorem 1 (p. 23), separation/v-opaque; hub task #8016, continues `SevenEndsSixBest` (#7993) and `SevenEndsReturn` (#7946).  The program is OUR changed program `sevenEndsRuleStep` (`SevenEndsRule`), neither the program printed in the
paper nor `step5`.  No rule is edited.  No survey row is booked.

* **Item (1): the four epochs of `sevenEndsSixBest_reach` ARE best possible** (`sevenEndsFourBest_exact`): there is a start for which `K` epochs contain a full circle for every admitted choice, colouring, schedule and run exactly if `4 ≤ K`.  The run that needs four
  epochs exists for every start with one epoch in store and every admitted colouring (`sevenEndsFourBest_needs`), but for ONE admitted choice, which depends on the start.  Whether some other choice needs only three is OPEN.
* **Item (2): from EVERY full circle there are at most TWO rounds in which an end goes in** (`sevenEndsFourBest_twice`): any number of robots, any colours, any choice, any schedule, for ever.  Two is best possible (`sevenEndsFourBest_attained`, four robots).  In the runs from the
  starts of `SixGoalEndsThree` it is at most ONE round of the whole run (`sevenEndsFourBest_six`), and exactly one if the robots `0` and `1` have two colours (`sevenEndsFourBest_sixExact`).

"An end goes in" is `Departure`, a relation between the configurations before and after a round.  The counts are numbers of ROUNDS with a `Departure` (`departures`), not of ends that go in in such a round.

The starts `sixGoalEndsThreeA M Y W X`: the ends `0` at `(0,0)` and `1` at `(W,0)`; `2` at `(1,-M)`; `3` and `4` in the column `X`, `4` on the circle and `3` above it; `5` at `(Y,-MY)`, outside the disc.  `2` is on the line from `5` to `0`.

## Item (1): the run

The right end goes to `(W₁, 0)` with `W₁ = 7W + 6MY + M²Y` when it is active in round `0`; the last term is what the changed rule adds, and `5` attains it (`sevenEndsFourBest_goOne`).  In the same round `3` sinks.  Its place depends on two numbers of the choice.  For all but countably many
first numbers there is a second one such that the place is good and is on the line from `2` to `(W₁, 0)` (`sevenEndsFourBest_good`); an admitted choice may give these two.  Then `3` hides the right end from `2`.  A robot that does not see both ends rests here.  The schedule is

| Rounds | Active | Who rests although active |
|---|---|---|
| 0, 1 | `1`, `3`; then the others | `2` (`3` hides the right end), `5` (`2` hides the left end) |
| 2, 3 | `2`, `5`; then the others | `2` and `5`, for the same reasons |
| 4, 5 | `5`; then the others | `5`: `2` has not been active since round `2` |
| 6, … | everybody | |

So `5` is at `(Y, -MY)` up to time `6`, the end of the third epoch.  This place is on no circle over the ends of the run: before an end has moved it is outside, afterwards strictly inside (`SevenEndsOthersSnd.in5`).

## Item (2): the number of rounds left

A number falls whenever an end goes in, and never rises (`SevenEndsFourBestRank`).

* `0`, the calm states: an old half circle whose two extreme robots have one colour, and the states `SevenEndsSixBestSame` for ends of one colour and nobody on a heir place.  No end goes in any more.
* `1`: an old half circle with any colours; a full circle with ends of two colours, nobody on a heir place and no codes; and the signalling states on grid points (`SevenEndsFourBestSign`), in which no leader misleads.  If an end goes in, the new ends have ONE colour, and the state is calm.
* `2`: every full circle.  If an end goes in, an old half circle remains.

An old half circle becomes a full circle again only with nobody on a heir place and without codes (`sevenEndsFourBest_halfCircle`), so it does not lead back to `2`.  The first full circle of the runs from our starts is also of this kind, because nobody is at a rational place; so there the number is at most `1`.

## Status

All names start with `sevenEndsFourBest` or `SevenEndsFourBest`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.  No search and no simulation was run; nothing in this file is a computation.

Hypotheses in short: `X` = `Chooser χ`; `T2` = every colour on two robots (`Twice`); `2C` = two colours are used (`TwoColours`); `S` = every frame has sign `1` or `-1`; `I k` = `SixGoalEndsThreeInv M Y k W X`; `St` = `I k` for some `k`, and `c 0 = sixGoalEndsThreeA M Y W X`;
`F` = the run follows the changed program from the time named (else from `0`) until `T`; `NE` = no empty round before `T`; `inj` = distinct places; `R` = `Ring p a b`, a full circle with the ends `a`, `b`; `NH` = `NoHeir3`, nobody on a heir place; `Sil` = no robot on the arc shows a code;
`Fst`, `Snd` = `SevenEndsOthersFst`, `SevenEndsWindowSnd` (before and after an end has moved); `round` = `q` is the configuration after a round of the changed program, any set of active robots; `P1` = every frame of the round has sign `1`; `A2`, `A5` = `2` is at `(1,-M)`, `5` at `(Y,-MY)`.

| Statement | Name | Status, hypotheses |
|---|---|---|
| **item (1): four epochs are best possible** | `sevenEndsFourBest_exact` | PROVED; no hypotheses; one start; over all X, T2, fair schedules and runs |
| **a fair run with no full circle in its first three epochs** | `sevenEndsFourBest_needs` | PROVED; `I (k + 1)`; there is one choice with X, for all colourings with T2; the schedule `sevenEndsFourBestSched`, frames of sign `1` |
| **item (2): at most two rounds, from every full circle** | `sevenEndsFourBest_twice` | PROVED; X, T2, inj and a full circle at time `u`, F from `u` |
| **two is attained** | `sevenEndsFourBest_attained` | PROVED; X, the start `sevenEndsSixBestFour` with the colours `sevenEndsSixBestCol`, all robots active in round `0`, NE, F, 16 epochs from time `1` to `T` |
| at most one round from a full circle with NH and no codes | `sevenEndsFourBest_once` | PROVED; X, T2, inj, R, NH and Sil at time `u`, F from `u` |
| **the runs from our starts: at most one round** | `sevenEndsFourBest_six` | PROVED; X, T2, St, F |
| **exactly one, for two colours** | `sevenEndsFourBest_sixExact` | PROVED; X, T2, `col 0 ≠ col 1`, St, NE, F, 20 epochs before `T` |
| the count from a state with `k` rounds left | `sevenEndsFourBest_count` | PROVED; X, T2, 2C, inj and the state at time `u`, F from `u` |
| with one colour no end goes in | `sevenEndsFourBest_oneHue` | PROVED; T2, not 2C, inj and a full circle at time `u`, F from `u` |
| one round at the start of the window | `sevenEndsFourBest_split` | PROVED; no hypotheses |
| the states with a number; the calm states; the states with one round left; the signalling states | `SevenEndsFourBestRank`; `SevenEndsFourBestCalm`; `SevenEndsFourBestOnce`; `SevenEndsFourBestSign` | DEFINED |
| they are states of `SevenEndsReturn` | `SevenEndsFourBestRank.state`; `SevenEndsFourBestCalm.state`; `SevenEndsFourBestOnce.state` | PROVED; the state |
| one round from them | `SevenEndsFourBestRank.next`; `SevenEndsFourBestCalm.next`; `SevenEndsFourBestOnce.next` | PROVED; the state, X, T2, 2C, inj, S, round |
| one round from any full circle | `sevenEndsFourBest_circleNext` | PROVED; a full circle, X, T2, 2C, inj, S, round |
| grid points on which no leader misleads are a signalling state | `sevenEndsFourBest_enter` | PROVED; `SemiWorld`, `col a ≠ col b`, `GW`, no leader misleads (`Hon`) |
| without a code no leader misleads | `sevenEndsFourBest_silent` | PROVED; Sil, the robot is no end and on the arc |
| one round from a signalling state | `SevenEndsFourBestSign.next` | PROVED; the state, R, T2, `col a ≠ col b`, S, inj, a round of `revStep3` |
| a full circle that was an old half circle: R, NH, Sil | `sevenEndsFourBest_halfCircle` | PROVED; `FiveCircleFlagState`, a full circle, `0 < m` |
| on an old half circle no end goes in | `sevenEndsFourBest_halfRests` | PROVED; `FiveCircleFlagState`, X, inj, no full circle, S, a round of `step5` |
| an old half circle as such a state | `sevenEndsFourBest_half` | PROVED; `Fall`, no full circle |
| the example in the chart; its ends after round `0` | `sevenEndsFourBest_unit`; `sevenEndsFourBest_newEnds` | PROVED; none; S and a round of `revStep3` with all robots active |
| a rational point on the circle has a rational angle | `sevenEndsFourBest_rat` | PROVED; the ends in order, `OnCirc`, `RatPt` |
| the first full circle of the runs has no codes | `sevenEndsFourBest_firstSilent` | PROVED; Snd, `Ring p 0 1`, `0 < m` |
| the first place of the right end; its width; the second number of `3`; what `3` asks; the schedule | `sevenEndsFourBestW`; `sevenEndsFourBestV`; `sevenEndsFourBestAsk`; `sevenEndsFourBestSched` | DEFINED |
| the right end goes to `(W₁, 0)` | `sevenEndsFourBest_goOne` | PROVED; `I k`, P1, robot `1` active |
| `W₁ - 1` is more than `4/3` of the width for which `3` was prepared, and two other sizes | `sevenEndsFourBest_width` | PROVED; `I (k + 1)` |
| the second number is between `0` and `1` | `sevenEndsFourBest_unitV` | PROVED; `I (k + 1)`, `0 < s < 1` |
| all but countably many first numbers are good | `sevenEndsFourBest_good` | PROVED; `I (k + 1)` |
| an admitted choice with these two numbers | `sevenEndsFourBest_choice` | PROVED; `I (k + 1)` |
| `5` rests | `sevenEndsFourBest_restFive` | PROVED; X, Fst or Snd, A5, A2, P1 |
| `2` rests | `sevenEndsFourBest_restTwo` | PROVED; X, Snd, A2, `2` does not see the right end, P1 |
| no full circle while `5` is at its first place | `sevenEndsFourBest_noCircle` | PROVED; X, T2, Fst at time `0`, F, A5 at all times up to `t ≤ T` |
| the schedule is fair without empty rounds; its first six rounds are three epochs | `sevenEndsFourBest_ssync`; `sevenEndsFourBest_three` | PROVED; no hypotheses |

## What is not covered

* **Item (1)**: the run that needs four epochs is given for ONE admitted choice, which depends on the start.  Whether three epochs are enough for some other admitted choice is OPEN; so is the least number for starts with `SixGoalEndsThreeInv M Y 0 W X` only.
* **Item (2)**: the bounds count rounds with a `Departure`; how many of the two ends go in in one round is not counted.  Which full circles need two rounds is not characterised: `sevenEndsFourBest_attained` is one example, with ends of one colour, and whether two occur from ends of two colours is OPEN.
* `sevenEndsFourBest_attained` and `sevenEndsFourBest_sixExact` exclude empty rounds before `T`.  Their numbers of epochs, `16` after round `0` and `20`, are not claimed to be best possible.
* The bounds `606` of `sevenEndsSixBest_done`, and `n`, `99 n + 8`, `2 n + 4` of `SevenEndsReturn`, are not claimed to be best possible, and no better value is stated.
* Before the first full circle: other starts than those of `SixGoalEndsThree`, and other numbers of robots.  That the changed program reaches a full circle from every start is OPEN, so Theorem 1 for the changed program is OPEN.
* `FiveCircleFlagGoal` from every start for `step5` with `n ≥ 6`, and the other open points of `SevenEndsRule` (`Widenings5` for the changed program, the failure of the rule "wait", whether `4` in `sevenEndsRule_six` is best possible) are not touched.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23) and the stages of its proof (pp. 17-23): Lemma 3 (pp. 18-19), Lemma 4 (p. 20), Lemma 5 (p. 21), Lemma 6 (p. 22); p. 3 for the frames; arXiv 2510.22434.  The programs, the starts, the states, the run and the counts are ours.
Library: `SevenEndsSixBest` (`_reach`, `_refuted`, `_noHeir`, `SevenEndsSixBestSame`), `SevenEndsReturn` (`_same`, `_circle`, `_occurs`, `_departs`), `SevenEndsWindow` (`_states`, `_noDeparture`), `SevenEndsOthers` (`.blind`), `SevenEndsRule` (`_mid`, `_dest`, `_up`), `SixGoalEndsThree`
(the starts, `_goOne`, `_goThree`, `_line`, `_landReal`), `FiveQuiet` (`fiveQuiet_move`), `FiveCircleFlag` (`_state`, `_opened`), `RevisedFour` (`grid_run_of`), `FiveFresh` (`fresh5`, `target_codes`), `RevisedThree` (`exists_off`).
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SevenEndsFourBest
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
open MobilityMatters.Survey.Separation.Opaque.FiveInside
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
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.Opaque.SevenEndsRule
open MobilityMatters.Survey.Separation.Opaque.SevenEndsLandings
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind (FiveSingleBlindRat)
open MobilityMatters.Survey.Separation.Opaque.SevenEndsOthers
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound (fiveDepartureBound_ratHeir)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Loo Base bend_onC)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff)
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun (fiveEndlessRun_circ_flip fiveEndlessRun_circ_swap)
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf flip_fst flip_snd)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_refl)
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH diam_ends ends_unique noH_of_gw Opened PTwo0 One two_round one_round none_round)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (Fall Hang Rises Lands Arc5 exists_fall first_round fresh5)
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveLemma5 (Kp Lead kp_step led_round num_of lemma5R_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (keepsDistinct_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.ThreeInside (Fix Phase last_phase)
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl)
open MobilityMatters.Survey.Separation.Opaque.SevenEndsWindow
open MobilityMatters.Survey.Separation.Opaque.FiveHidden (fiveHidden_inward)
open MobilityMatters.Survey.Separation.Opaque.SevenEndsReturn

open MobilityMatters.Survey.Separation.Opaque.SevenEndsSixBest
open MobilityMatters.Survey.Separation.Opaque.FiveFlagFive (fiveFlagFive_step)
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (PHeir Sil below_heir val_round2 endI_one endI_neg grid_below_heir)

noncomputable section

open Classical

/-! ## The signalling states, one round at a time -/

section Sign

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b : Fin n} {w : Fin n → ℝ × ℝ}

/-- **The states of the signalling procedure on grid points with ends `a`, `b` of two colours, in which no leader misleads**, read in the chart: two leaders; one leader; none; one leader that
shows a right command; a robot on a heir place, with the colour of the end of the other side. -/
inductive SevenEndsFourBestSign (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b : Fin n) : Prop
  | two (l l' : Fin n) (h : PTwo0 (numV n m) w col a b l l') (hon : Hon (numV n m) w col a b l')
  | one (l : Fin n) (h : One True (numV n m) w col a b l)
  | none (l : Fin n) (h : PNone (numV n m) w col a b l)
  | val (l i : Fin n) (h : PVal (numV n m) w col a b l i)
  | heir (i : Fin n) (e : ℝ) (h : PHeir True (numV n m) w col a b i e)

/-- **Grid points with ends of two colours on which no leader misleads are such a state** (the cases of `RevisedFour.grid_run_of`). -/
theorem sevenEndsFourBest_enter (H : SemiWorld w col a b) (hab : col a ≠ col b) (hgw : GW (numV n m) w a b)
    (hX : ∀ l, l ≠ a → l ≠ b → (numV n m).Arc (w l) → Hon (numV n m) w col a b l) : SevenEndsFourBestSign w col a b := by
  by_cases h1 : ∃ l, l ≠ a ∧ l ≠ b ∧ (numV n m).Arc (w l)
  · obtain ⟨l, hla, hlb, hlA⟩ := h1
    by_cases h2 : ∃ l', l' ≠ a ∧ l' ≠ b ∧ (numV n m).Arc (w l') ∧ l ≠ l'
    · obtain ⟨l', hla', hlb', hlA', hne⟩ := h2
      have hpr : side (w l) * side (w l') = -1 := hgw.1 l l' hla hlb hla' hlb' hne hlA hlA'
      have hs1 : side (w l) = 1 ∨ side (w l) = -1 := by
        refine InnerPoint.side_pm fun h0 => ?_
        rw [side_zero.2 h0] at hpr; norm_num at hpr
      have hs2 : side (w l') = -side (w l) := by
        rcases hs1 with h | h <;> rw [h] at hpr ⊢ <;> linarith
      have hne' : col (endI a b (side (w l))) ≠ col (endI a b (-side (w l))) := by
        unfold endI
        rcases hs1 with h | h <;> rw [h] <;> norm_num
        · exact Ne.symm hab
        · exact hab
      by_cases h3 : SmallS col a b (side (w l))
      · refine .two l' l ⟨hgw, hla', hlb', hla, hlb, hne.symm, hlA', hlA, ?_, h3⟩ (hX l hla hlb hlA)
        rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]; exact lt_asymm h3
      · refine .two l l' ⟨hgw, hla, hlb, hla', hlb', hne, hlA, hlA', h3, ?_⟩ (hX l' hla' hlb' hlA')
        rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]
        exact lt_of_le_of_ne (not_lt.1 h3) hne'.symm
    · refine .one l ⟨hgw, ⟨hla, hlb, hlA, fun j h3 h4 h5 => ?_⟩, fun _ => hX l hla hlb hlA⟩
      by_contra h6
      exact h2 ⟨j, h3, h4, h5, Ne.symm h6⟩
  · have hno : ∀ j, j ≠ a → j ≠ b → ¬ (numV n m).Arc (w j) := fun j h2 h3 h4 => h1 ⟨j, h2, h3, h4⟩
    have hside : ∀ j, j ≠ a → j ≠ b → side (w j) = 1 ∨ side (w j) = -1 := fun j h2 h3 =>
      side_of_idx (H.onC j) (idx_pos_of hgw h2 h3 (hno j h2 h3))
    obtain ⟨x, -, hxa, hxb, -⟩ := exists_endCol H hab a
    obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image (body a b) (fun j => (w j).2) ⟨x, mem_body.2 ⟨hxa, hxb⟩⟩
    obtain ⟨hla, hlb⟩ := mem_body.1 hl0
    have hel : ∃ l, Elect w col a b l := by
      by_cases h2 : SmallS col a b (side (w l0))
      · exact ⟨l0, hla, hlb, fun j h3 h4 => hmin j (mem_body.2 ⟨h3, h4⟩), fun _ _ _ _ _ => h2⟩
      by_cases h3 : ∃ l1, l1 ≠ a ∧ l1 ≠ b ∧ l1 ≠ l0 ∧ (w l1).2 = (w l0).2
      · obtain ⟨l1, h4, h5, h6, h7⟩ := h3
        refine ⟨l1, h4, h5, fun j h8 h9 => by rw [h7]; exact hmin j (mem_body.2 ⟨h8, h9⟩), fun _ _ _ _ _ => ?_⟩
        have h8 : side (w l1) ≠ side (w l0) := fun h' => h6 (H.inj (place_eq (H.onC l1) (H.onC l0) h' h7))
        unfold SmallS endI at h2 ⊢
        rcases hside l0 hla hlb with h | h <;> rcases hside l1 h4 h5 with h' | h' <;> rw [h, h'] at h8 <;> rw [h] at h2 <;> rw [h'] <;>
          first | exact absurd rfl h8 | norm_num at h2 ⊢
        · exact lt_of_le_of_ne h2 hab
        · exact lt_of_le_of_ne h2 (Ne.symm hab)
      · exact ⟨l0, hla, hlb, fun j h4 h5 => hmin j (mem_body.2 ⟨h4, h5⟩), fun j h4 h5 h6 h7 => absurd ⟨j, h4, h5, h6, h7⟩ h3⟩
    obtain ⟨l, hel⟩ := hel
    exact .none l ⟨hgw, hno, hel⟩

/-- Without a code a leader does not mislead. -/
theorem sevenEndsFourBest_silent (hS : Sil (numV n m) w a b) (l : Fin n) (hla : l ≠ a) (hlb : l ≠ b) (hA : (numV n m).Arc (w l)) : Hon (numV n m) w col a b l := by
  intro i _ _ _ _ t _ _ h
  rw [hS l hla hlb hA] at h
  unfold View.mv at h; omega

/-- **One round from a signalling state**: such a state again, and the ends rest; or the circle is opened, and then the new ends have ONE colour. -/
theorem SevenEndsFourBestSign.next (h : SevenEndsFourBestSign (unitOf (hat m p a b) a b) col a b) (H : Ring p a b) (tw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (hq : q = revStep3 n m col τ s p) :
    (Ring q a b ∧ SevenEndsFourBestSign (unitOf (hat m q a b) a b) col a b ∧ q a = p a ∧ q b = p b) ∨ (SameExt3 col q ∧ ¬ Circle q ∧ ¬ NoHeir3 m p) := by
  have hm : 0 < m := (col a).pos
  have h2 : TwoColours col := ⟨a, b, hab⟩
  have hh := hat_ring hm H
  have hi := hat_inj hm H hp
  have go : GW (numV n m) (unitOf (hat m p a b) a b) a b → Ring (revStep2 n m col τ s (hat m p a b)) a b →
      SevenEndsFourBestSign (unitOf (revStep2 n m col τ s (hat m p a b)) a b) col a b →
      Ring q a b ∧ SevenEndsFourBestSign (unitOf (hat m q a b) a b) col a b ∧ q a = p a ∧ q b = p b := fun g h3 h4 => by
    obtain ⟨h5, h6⟩ := two_bridge tw hab hs hp H g hq h3
    exact ⟨h5, by rw [h6]; exact h4, ThreeGrid.ends_stay tw h2 hs hp H (noH_of_gw hm g) hq⟩
  cases h with
  | two l l' h hon =>
    obtain ⟨h3, h4, h5⟩ := two_round (X := True) (σ := τ) tw hab hs hi hh h (fun _ => hon) rfl
    refine Or.inl (go h.gw h3 ?_)
    by_cases hA : l ∈ τ
    · exact .one l' (h4 hA)
    · exact .two l l' (h5 hA).1 ((h5 hA).2 trivial)
  | one l h =>
    obtain ⟨h3, h4⟩ := one_round (σ := τ) tw hab hs hi hh h rfl
    refine Or.inl (go h.gw h3 ?_)
    rcases h4 with ⟨i, e, h4⟩ | ⟨h4, h5⟩
    · exact .heir i e h4
    · by_cases hA : l ∈ τ
      · obtain ⟨i, h6⟩ := h4 hA
        exact .val l i h6
      · rw [h5 hA]; exact .one l h
  | none l h =>
    obtain ⟨h3, h4, h5⟩ := none_round (σ := τ) tw hab hs hi hh h rfl
    refine Or.inl (go h.gw h3 ?_)
    by_cases hA : l ∈ τ
    · obtain ⟨i, h6⟩ := h4 hA
      exact .val l i h6
    · exact .none l (h5 hA)
  | val l i h =>
    have h4 := val_round2 (X := True) (σ := τ) tw hab hs hi hh h rfl
    by_cases hA : i ∈ τ
    · obtain ⟨h3, e, h5⟩ := h4.1 hA
      exact Or.inl (go h.gw h3 (.heir i e h5))
    · have h5 := h4.2 hA
      exact Or.inl (go h.gw (by rw [h5]; exact hh) (by rw [h5]; exact .val l i h))
  | heir i e h =>
    rcases ThreeGrid.leave_round3 tw h2 hs hp H h.pm h.ia h.ib h.place hq with h3 | ⟨-, h3⟩
    · refine Or.inr ⟨(h3.2 (fun k h9 h10 h11 => below_heir hm e (h.oth k h9 h10 h11)) (h.cl trivial)).1, h3.1.2, fun N => ?_⟩
      exact (ThreeGrid.noHeir3_iff hm H).1 N i h.ia h.ib e h.pm h.place
    · rw [h3]; exact Or.inl ⟨H, .heir i e h, rfl, rfl⟩

end Sign

/-! ## An old half circle, one round at a time -/

section Half

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : P} {ρ : ℝ} {a b L R : Fin n}

/-- **A full circle that comes from an old half circle**: its ends are `L` and `R`, nobody is on a heir place, and there are no codes (the last step of `FiveFresh.fresh5`, for one configuration). -/
theorem sevenEndsFourBest_halfCircle (hm : 0 < m) (h : FiveCircleFlagState o ρ p L R) (hC : Circle p) : Ring p L R ∧ NoHeir3 m p ∧ Sil (numV n m) (unitOf (hat m p L R) L R) L R := by
  obtain ⟨a, b, hD, hon⟩ := hC
  rcases h with ⟨F, hl⟩ | H
  · obtain ⟨h3, h4⟩ := ends_unique (p := p) (a := L) (b := R) ⟨F.lt, fun i iL iR => ⟨F.ext i iL, F.ext' i iR⟩⟩ (diam_ends hD)
    exact absurd (by rw [← h3, ← h4]; exact hD.level) hl
  obtain ⟨rfl, rfl⟩ := StageGrid.diam_unique H.diam hD
  have free : ∀ j, j ≠ a → j ≠ b → ¬ Target (unitOf (hat m p a b) a b j) := fun j ja jb hT => by
    rw [unit_hat H.diam] at hT
    exact ((H.kind j ja jb).resolve_right fun h => h.2.2 ((unit_onC H.base.lt).1 (hon j))).2 (FiveFresh.rat_of_cp hm H.base.lt hT)
  refine ⟨⟨H.diam, hon⟩, (ThreeGrid.noHeir3_iff hm ⟨H.diam, hon⟩).2 fun j ja jb e he h3 => free j ja jb (by rw [h3]; exact target_heir hm he), fun j ja jb hA => ?_⟩
  by_contra h3
  exact free j ja jb (FiveFresh.target_codes hm hA.1 (Nat.pos_of_ne_zero h3))

/-- **On an old half circle no end goes in**: the ends rest, or the lower one goes up and outwards. -/
theorem sevenEndsFourBest_halfRests (h : FiveCircleFlagState o ρ p L R) (hχ : Chooser χ) (hp : Function.Injective p) (hC : ¬ Circle p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = step5 χ n m col τ s p) :
    ¬ Departure p q := by
  have hin : ∀ i, i ∈ τ → q i = destOf (revisedFive χ) col (s i) p i := fun i hi => by rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ τ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  rcases h with ⟨F, hl⟩ | H
  · have h1 : ∀ i, q i = p i ∨ Rises p L R i (q i) := fun i => by
      by_cases hi : i ∈ τ
      · rw [hin i hi]; exact F.dest hp hl (hs i) i
      · exact Or.inl (hout i hi)
    have lt := F.lt
    rintro ⟨e, i, he, hO, hd⟩
    rcases h1 i with h | ⟨rfl, -, -, h⟩ | ⟨rfl, -, -, h⟩
    · rw [h] at hd; exact lt_irrefl _ hd
    · rcases he with rfl | rfl
      · rcases hO R F.ne.symm with k | k
        · linarith
        · linarith [k.1]
      · linarith
    · rcases he with rfl | rfl
      · linarith
      · rcases hO L F.ne with k | k
        · linarith
        · linarith [k.1]
  · have h1 : ∀ i, q i = p i ∨ Lands p L R i (q i) := fun i => by
      by_cases hi : i ∈ τ
      · rw [hin i hi]; exact H.dest hp hχ (H.not_all hC) (hs i) i
      · exact Or.inl (hout i hi)
    exact sevenEndsSixBest_noDeparture H.diam ⟨(h1 L).resolve_right fun h => h.1 rfl, (h1 R).resolve_right fun h => h.2.1 rfl⟩

/-- An old half circle that is no full circle, as a state of `FiveCircleFlag`. -/
theorem sevenEndsFourBest_half (F : Fall o ρ p L R) (hC : ¬ Circle p) : FiveCircleFlagState o ρ p L R := by
  by_cases hl : p L 1 = p R 1
  · exact Or.inr (F.level hl hC).1
  · exact Or.inl ⟨F, hl⟩

end Half

/-! ## How many times an end can still go in -/

section Rank

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b : Fin n}

/-- **No end goes in any more**: an old half circle whose two extreme robots have one colour; the states for ends of one colour. -/
inductive SevenEndsFourBestCalm (col : Fin n → Fin m) (p : Config n) : Prop
  | half (o : P) (ρ : ℝ) (L R : Fin n) (hc : col L = col R) (h : FiveCircleFlagState o ρ p L R)
  | same (a b : Fin n) (hc : col a = col b) (h : SevenEndsSixBestSame col a b p)

/-- **At most one more round**: an old half circle with any colours; a full circle with ends of two colours, nobody on a heir place and no codes; the signalling states. -/
inductive SevenEndsFourBestOnce (col : Fin n → Fin m) (p : Config n) : Prop
  | half (o : P) (ρ : ℝ) (L R : Fin n) (h : FiveCircleFlagState o ρ p L R)
  | wait (a b : Fin n) (hc : col a ≠ col b) (H : Ring p a b) (N : NoHeir3 m p) (S : Sil (numV n m) (unitOf (hat m p a b) a b) a b)
  | sign (a b : Fin n) (hc : col a ≠ col b) (H : Ring p a b) (h : SevenEndsFourBestSign (unitOf (hat m p a b) a b) col a b)

/-- **`k` more rounds at most** in which an end goes in: `0`, the calm states; `1`; `2`, every full circle. -/
def SevenEndsFourBestRank (col : Fin n → Fin m) (k : ℕ) (p : Config n) : Prop :=
  (k = 0 ∧ SevenEndsFourBestCalm col p) ∨ (k = 1 ∧ SevenEndsFourBestOnce col p) ∨ (k = 2 ∧ Circle p)

theorem SevenEndsFourBestCalm.state (h : SevenEndsFourBestCalm col p) : SevenEndsReturnState col p := by
  cases h with
  | half o ρ L R _ h => exact .half o ρ L R h
  | same a b _ h => exact h.state

theorem SevenEndsFourBestOnce.state (h : SevenEndsFourBestOnce col p) : SevenEndsReturnState col p := by
  cases h with
  | half o ρ L R h => exact .half o ρ L R h
  | wait a b _ H _ _ => exact .ring a b H
  | sign a b _ H _ => exact .ring a b H

theorem SevenEndsFourBestRank.state {k : ℕ} (h : SevenEndsFourBestRank col k p) : SevenEndsReturnState col p := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, a, b, D, h⟩
  · exact h.state
  · exact h.state
  · exact .ring a b ⟨D, h⟩

/-- **One round from a calm state**: calm, and no end goes in. -/
theorem SevenEndsFourBestCalm.next (h : SevenEndsFourBestCalm col p) (hχ : Chooser χ) (tw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = sevenEndsRuleStep χ n m col τ s p) : SevenEndsFourBestCalm col q ∧ ¬ Departure p q := by
  have hq5 : q = step5 χ n m col τ s p := hq.trans (sevenEndsReturn_same h.state hp hs)
  have same : ∀ a b, col a = col b → SevenEndsSixBestSame col a b p → SevenEndsFourBestCalm col q ∧ ¬ Departure p q := fun a b hc h => by
    obtain ⟨h1, -, -, h3⟩ := h.next hχ tw h2 hc hp hs hq
    exact ⟨.same a b hc h1, h3⟩
  cases h with
  | half o ρ L R hc h =>
    by_cases hC : Circle p
    · obtain ⟨H, N, -⟩ := sevenEndsFourBest_halfCircle (col L).pos h hC
      exact same L R hc (.wait H N)
    · exact ⟨.half o ρ L R hc (by rw [hq5]; exact fiveCircleFlag_next h hχ hp hC hs), sevenEndsFourBest_halfRests h hχ hp hC hs hq5⟩
  | same a b hc h => exact same a b hc h

/-- **One round from a state with one round left**: such a state, and no end goes in; or a calm state. -/
theorem SevenEndsFourBestOnce.next (h : SevenEndsFourBestOnce col p) (hχ : Chooser χ) (tw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = sevenEndsRuleStep χ n m col τ s p) : (SevenEndsFourBestOnce col q ∧ ¬ Departure p q) ∨ SevenEndsFourBestCalm col q := by
  have hq5 : q = step5 χ n m col τ s p := hq.trans (sevenEndsReturn_same h.state hp hs)
  have hqi : Function.Injective q := by rw [hq5]; exact keepsDistinct_step5 hχ n m col tw _ _ _ hs hp
  have sign : ∀ a b, col a ≠ col b → Ring p a b → SevenEndsFourBestSign (unitOf (hat m p a b) a b) col a b → (SevenEndsFourBestOnce col q ∧ ¬ Departure p q) ∨ SevenEndsFourBestCalm col q := fun a b hc H h => by
    have e : q = revStep3 n m col τ s p := by rw [hq5, onCircle_step5 χ n m col τ s p hp H.circle hs]
    rcases h.next H tw hc hs hp e with ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩
    · exact Or.inl ⟨.sign a b hc h1 h3, sevenEndsSixBest_noDeparture H.diam h4⟩
    · obtain ⟨o, ρ, hA, hl, hr, -⟩ := FiveFresh.first_round tw h2 hs hp H h4 e
      obtain ⟨L, R, F⟩ := exists_fall hqi hA hl hr
      obtain ⟨x, y, hxy, hcol, hE⟩ := h1.1
      obtain ⟨k1, k2⟩ := ends_unique (p := q) (a := L) (b := R) ⟨F.lt, fun i iL iR => ⟨F.ext i iL, F.ext' i iR⟩⟩ ⟨hxy, hE⟩
      exact Or.inr (.half o ρ L R (by rw [← k1, ← k2]; exact hcol) (sevenEndsFourBest_half F h3))
  have wait : ∀ a b, col a ≠ col b → Ring p a b → NoHeir3 m p → Sil (numV n m) (unitOf (hat m p a b) a b) a b → (SevenEndsFourBestOnce col q ∧ ¬ Departure p q) ∨ SevenEndsFourBestCalm col q := fun a b hc H N S => by
    have hm : 0 < m := (col a).pos
    have e : q = revStep3 n m col τ s p := by rw [hq5, onCircle_step5 χ n m col τ s p hp H.circle hs]
    by_cases hG : Grid3 col p
    · exact sign a b hc H (sevenEndsFourBest_enter (hat_world H hp tw) hc ((ThreeGrid.grid3_iff H hp tw).1 hG) (sevenEndsFourBest_silent S))
    · obtain ⟨H', N', S', -⟩ := ThreeGrid.pack_next3 tw h2 hs hp H ((ThreeGrid.noHeir3_iff hm H).1 N) hG e
      exact Or.inl ⟨.wait a b hc H' ((ThreeGrid.noHeir3_iff hm H').2 N') (S' S), sevenEndsSixBest_noDeparture H.diam (sevenEndsSixBest_ringEnds tw h2 hp hs H N hq5)⟩
  cases h with
  | half o ρ L R h =>
    by_cases hC : Circle p
    · obtain ⟨H, N, S⟩ := sevenEndsFourBest_halfCircle (col L).pos h hC
      by_cases hc : col L = col R
      · exact Or.inr (SevenEndsFourBestCalm.next (.same L R hc (.wait H N)) hχ tw h2 hp hs hq).1
      · exact wait L R hc H N S
    · exact Or.inl ⟨.half o ρ L R (by rw [hq5]; exact fiveCircleFlag_next h hχ hp hC hs), sevenEndsFourBest_halfRests h hχ hp hC hs hq5⟩
  | wait a b hc H N S => exact wait a b hc H N S
  | sign a b hc H h => exact sign a b hc H h

/-- **One round from any full circle**: a full circle, and no end goes in; or at most one round is left. -/
theorem sevenEndsFourBest_circleNext (hC : Circle p) (hχ : Chooser χ) (tw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = sevenEndsRuleStep χ n m col τ s p) : (Circle q ∧ ¬ Departure p q) ∨ SevenEndsFourBestOnce col q ∨ SevenEndsFourBestCalm col q := by
  obtain ⟨a, b, D, hon⟩ := id hC
  have H : Ring p a b := ⟨D, hon⟩
  have hm : 0 < m := (col a).pos
  have hq5 : q = step5 χ n m col τ s p := hq.trans (sevenEndsReturn_under hp D hs)
  have hqi : Function.Injective q := by rw [hq5]; exact keepsDistinct_step5 hχ n m col tw _ _ _ hs hp
  have e : q = revStep3 n m col τ s p := by rw [hq5, onCircle_step5 χ n m col τ s p hp hC hs]
  by_cases N : NoHeir3 m p
  · by_cases hc : col a = col b
    · exact Or.inr (Or.inr (SevenEndsFourBestCalm.next (.same a b hc (.wait H N)) hχ tw h2 hp hs hq).1)
    refine Or.inl ⟨?_, sevenEndsSixBest_noDeparture D (sevenEndsSixBest_ringEnds tw h2 hp hs H N hq5)⟩
    by_cases hG : Grid3 col p
    · exact (sevenEndsReturn_two tw hc hs hp H ((ThreeGrid.grid3_iff H hp tw).1 hG) e).circle
    · exact (ThreeGrid.pack_next3 tw h2 hs hp H ((ThreeGrid.noHeir3_iff hm H).1 N) hG e).1.circle
  · by_cases hO : Circle q
    · refine Or.inl ⟨hO, fun hd => ?_⟩
      exact (sevenEndsReturn_departs χ tw hp H hs hq5 hd).2.2 hO
    · obtain ⟨o, ρ, hA, hl, hr, -⟩ := FiveFresh.first_round tw h2 hs hp H N e
      obtain ⟨L, R, F⟩ := exists_fall hqi hA hl hr
      exact Or.inr (Or.inl (.half o ρ L R (sevenEndsFourBest_half F hO)))

/-- **One round of the changed program**: the number stays, and no end goes in; or it falls. -/
theorem SevenEndsFourBestRank.next {k : ℕ} (h : SevenEndsFourBestRank col k p) (hχ : Chooser χ) (tw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = sevenEndsRuleStep χ n m col τ s p) : Function.Injective q ∧ ((SevenEndsFourBestRank col k q ∧ ¬ Departure p q) ∨ ∃ j, j < k ∧ SevenEndsFourBestRank col j q) := by
  refine ⟨by rw [hq, sevenEndsReturn_same h.state hp hs]; exact keepsDistinct_step5 hχ n m col tw _ _ _ hs hp, ?_⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨h1, h3⟩ := h.next hχ tw h2 hp hs hq
    exact Or.inl ⟨Or.inl ⟨rfl, h1⟩, h3⟩
  · rcases h.next hχ tw h2 hp hs hq with ⟨h1, h3⟩ | h1
    · exact Or.inl ⟨Or.inr (Or.inl ⟨rfl, h1⟩), h3⟩
    · exact Or.inr ⟨0, by omega, Or.inl ⟨rfl, h1⟩⟩
  · rcases sevenEndsFourBest_circleNext h hχ tw h2 hp hs hq with ⟨h1, h3⟩ | h1 | h1
    · exact Or.inl ⟨Or.inr (Or.inr ⟨rfl, h1⟩), h3⟩
    · exact Or.inr ⟨1, by omega, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
    · exact Or.inr ⟨0, by omega, Or.inl ⟨rfl, h1⟩⟩

end Rank

/-! ## The count -/

section Count

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {a b : Fin n} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {u T : ℕ}

theorem sevenEndsFourBest_split (c : ℕ → Config n) (u T : ℕ) : departures c u T ⊆ insert u (departures c (u + 1) T) := fun r hr => by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
  have h1 := Finset.mem_Ico.1 h1
  by_cases h : r = u
  · rw [h]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h1.2⟩, h2⟩)

/-- **The count from a state with `k` rounds left**, for every number of robots, every choice, all frames and EVERY schedule (empty rounds are allowed, no fairness is used). -/
theorem sevenEndsFourBest_count (hχ : Chooser χ) (tw : Twice col) (h2 : TwoColours col) :
    ∀ d k u, Function.Injective (c u) → SevenEndsFourBestRank col k (c u) → SevenEndsRuleFollows χ col σ c u (u + d) → (departures c u (u + d)).card ≤ k := fun d => by
  induction d with
  | zero =>
    intro k u _ _ _
    unfold departures
    simp
  | succ d ih =>
    intro k u hp h F
    obtain ⟨s, hs, hq⟩ := F u le_rfl (by omega)
    obtain ⟨hi, h3⟩ := h.next hχ tw h2 hp hs hq
    have F' : SevenEndsRuleFollows χ col σ c (u + 1) (u + 1 + d) := fun r h4 h5 => F r (by omega) (by omega)
    have sub := sevenEndsFourBest_split c u (u + 1 + d)
    rw [show u + (d + 1) = u + 1 + d by omega]
    rcases h3 with ⟨h3, h4⟩ | ⟨j, hj, h3⟩
    · refine (Finset.card_le_card fun r hr => ?_).trans (ih k (u + 1) hi h3 F')
      rcases Finset.mem_insert.1 (sub hr) with h5 | h5
      · rw [h5] at hr
        exact absurd (Finset.mem_filter.1 hr).2 h4
      · exact h5
    · have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
      have := ih j (u + 1) hi h3 F'
      omega

/-- With one colour a full circle is final: no end goes in. -/
theorem sevenEndsFourBest_oneHue (tw : Twice col) (h2 : ¬ TwoColours col) (hp : Function.Injective (c u)) (hC : Circle (c u)) (F : SevenEndsRuleFollows χ col σ c u T) : departures c u T = ∅ := by
  obtain ⟨a, b, D, hon⟩ := id hC
  have key : ∀ r, u ≤ r → r ≤ T → c r = c u := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r h ih =>
      intro hr
      obtain ⟨s, hs, hq⟩ := F r h (by omega)
      rw [hq, ih (by omega), sevenEndsReturn_under hp D hs]
      exact (oneColour_step5 χ n m col (c u) tw h2 hp hC).2 _ s hs
  refine Finset.filter_eq_empty_iff.2 fun r hr => ?_
  obtain ⟨h1, h3⟩ := Finset.mem_Ico.1 hr
  rw [key (r + 1) (by omega) h3, key r h1 h3.le]
  exact sevenEndsSixBest_noDeparture D ⟨rfl, rfl⟩

/-- **Item (2), from EVERY full circle an end goes in in at most TWO rounds**: any number of robots, any colours, any schedule, every choice. -/
theorem sevenEndsFourBest_twice (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective (c u)) (hC : Circle (c u)) (F : SevenEndsRuleFollows χ col σ c u T) : (departures c u T).card ≤ 2 := by
  by_cases h2 : TwoColours col
  · by_cases h : u ≤ T
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact sevenEndsFourBest_count hχ tw h2 d 2 u hp (Or.inr (Or.inr ⟨rfl, hC⟩)) F
    · unfold departures
      rw [Finset.Ico_eq_empty (by omega)]; simp
  · rw [sevenEndsFourBest_oneHue tw h2 hp hC F]; simp

/-- **From a full circle with nobody on a heir place and no codes an end goes in in at most ONE round**, whatever the colours of the ends are. -/
theorem sevenEndsFourBest_once (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective (c u)) (H : Ring (c u) a b) (N : NoHeir3 m (c u)) (S : Sil (numV n m) (unitOf (hat m (c u) a b) a b) a b)
    (F : SevenEndsRuleFollows χ col σ c u T) : (departures c u T).card ≤ 1 := by
  by_cases h2 : TwoColours col
  · by_cases h : u ≤ T
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      by_cases hc : col a = col b
      · exact (sevenEndsFourBest_count hχ tw h2 d 0 u hp (Or.inl ⟨rfl, .same a b hc (.wait H N)⟩) F).trans (by omega)
      · exact sevenEndsFourBest_count hχ tw h2 d 1 u hp (Or.inr (Or.inl ⟨rfl, .wait a b hc H N S⟩)) F
    · unfold departures
      rw [Finset.Ico_eq_empty (by omega)]; simp
  · rw [sevenEndsFourBest_oneHue tw h2 hp H.circle F]; simp

end Count

/-! ## Two is attained -/

section Four

variable {χ : Choice} {σ : RoundSchedule (Fin 4)} {c : ℕ → Config 4} {T : ℕ}

theorem sevenEndsFourBest_unit (i : Fin 4) : unitOf sevenEndsSixBestFour 0 1 i = (sevenEndsSixBestFour i 0, sevenEndsSixBestFour i 1) := by
  refine Prod.ext ?_ ?_ <;> norm_num [unitOf, Program.unit, midX, radius, sevenEndsSixBestFour]

/-- **After the first round of the example the ends are the robots `2` and `1`**, which have two colours. -/
theorem sevenEndsFourBest_newEnds {q : Config 4} {s : Fin 4 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = revStep3 4 2 sevenEndsSixBestCol Set.univ s sevenEndsSixBestFour) : Ends q 2 1 := by
  obtain ⟨tw, hp, H, -, -⟩ := sevenEndsSixBest_refuted
  obtain ⟨c0, s0, cs⟩ := FourRise.brk_two
  have hm : 0 < 2 := by norm_num
  have h2 : TwoColours sevenEndsSixBestCol := ⟨0, 2, by decide⟩
  have HH := hat_world (m := 2) H hp tw
  have hR := numV_n (n := 4) (m := 2) (by norm_num) hm
  obtain ⟨br0, br1⟩ := brk_bounds hm
  have hin : ∀ i, q i = Revised.destOf revisedThree sevenEndsSixBestCol (s i) sevenEndsSixBestFour i := fun i => by rw [hq]; exact ite_eq_left (Set.mem_univ i)
  have heir : unitOf (hat 2 sevenEndsSixBestFour 0 1) 0 1 2 = heirPt (numV 4 2) (-1) := (ThreeGrid.heir_place hm H.diam (Or.inr rfl)).2 (by
    rw [sevenEndsFourBest_unit]; simp [polar, sevenEndsSixBestFour])
  have hmid : ∀ i, i ≠ 0 → i ≠ 1 → q i = sevenEndsSixBestFour i := fun i h0 h1 => by
    rw [hin i]
    have hI : HeirIn (rv (unitOf (hat 2 sevenEndsSixBestFour 0 1) 0 1) sevenEndsSixBestCol (s i) i) := (TwoGrid.heirIn_iff HH (hs i) hR h0 h1).2 fun hN => hN 2 (by decide) (by decide) (-1) (Or.inr rfl) heir
    refine (mid3_dest H hp tw (hs i) h0 h1 fun g => act3_eq g (Or.inl hI)).1 ?_
    unfold act2
    rw [ite_eq_right (not_le.2 (rv_k HH h2 (s i) i)), ite_eq_left hI]
  have q1 : q 1 = sevenEndsSixBestFour 1 := by
    have h := end3_dest H hp tw h2 (hs (endI (0 : Fin 4) 1 1)) (Or.inl rfl)
    rw [← hin, endI_one] at h
    refine h.2 ?_
    rintro ⟨j, h0, h1, h⟩
    have h := congrArg Prod.fst ((ThreeGrid.heir_place hm H.diam (Or.inl rfl)).1 h)
    rw [sevenEndsFourBest_unit] at h
    fin_cases j
    · exact h0 rfl
    · exact h1 rfl
    · simp [polar, sevenEndsSixBestFour] at h; linarith
    · simp [polar, sevenEndsSixBestFour] at h; linarith
  have q0 : -Real.cos (brk 2) < q 0 0 ∧ q 0 0 < Real.cos (brk 2) := by
    have h := end3_dest H hp tw h2 (hs (endI (0 : Fin 4) 1 (-1))) (Or.inr rfl)
    rw [← hin, endI_neg] at h
    obtain ⟨f, f1, f2, h⟩ := h.1 ⟨2, by decide, by decide, heir⟩
    have fI := f2.trans (I_gt (n := 4) (m := 2) (by norm_num) hm).le
    have lg : ThreeGrid.Low ((numV 4 2).grid (-1) f) := by
      refine ⟨grid_onC (Or.inr rfl) f, ?_⟩
      have := grid_lt (D := numV 4 2) hm (-1) (-1) (Nat.lt_of_lt_of_le Nat.zero_lt_one f1) fI
      rwa [grid_top] at this
    have l0 := low_of_cp (D := numV 4 2) hm H.diam.left H.diam.radius_pos.ne' (by rw [h]; exact lg)
    have lh : ThreeGrid.Low (polar (-1) (brk 2) 1) := ThreeDistinct.polar_low (Or.inr rfl) (by linarith [Real.pi_pos]) br1.le
    have hh := (ThreeGrid.heir_place hm H.diam (Or.inr rfl)).1 heir
    have lt := height_of_bend (D := numV 4 2) hm l0 lh (by
      show (cp (numV 4 2) (sevenEndsSixBestFour 0) (sevenEndsSixBestFour 1) (q 0)).2 < _
      rw [h, ← hh]
      have := grid_below_heir (D := numV 4 2) hm (-1) (-1) f1 fI
      rw [← heir, unit_hat H.diam] at this
      exact this)
    have hc := l0.1
    have eu : Program.unit (sevenEndsSixBestFour 0) (sevenEndsSixBestFour 1) (q 0) = (q 0 0, q 0 1) := by
      refine Prod.ext ?_ ?_ <;> norm_num [Program.unit, midX, radius, sevenEndsSixBestFour]
    rw [eu] at hc lt
    simp only [OnC, polar, one_mul] at hc lt
    constructor <;> nlinarith
  have x1 : q 1 0 = 1 := by rw [q1]; simp [sevenEndsSixBestFour]
  have x2 : q 2 0 = -Real.cos (brk 2) := by rw [hmid 2 (by decide) (by decide)]; simp [sevenEndsSixBestFour]
  have x3 : q 3 0 = 0 := by rw [hmid 3 (by decide) (by decide)]; simp [sevenEndsSixBestFour]
  have c1 : Real.cos (brk 2) < 1 := by nlinarith
  refine ⟨by rw [x1, x2]; linarith, fun i i2 i1 => ?_⟩
  fin_cases i
  · show q 2 0 < q 0 0 ∧ q 0 0 < q 1 0
    rw [x1, x2]; constructor <;> linarith [q0.1, q0.2]
  · exact absurd rfl i1
  · exact absurd rfl i2
  · show q 2 0 < q 3 0 ∧ q 3 0 < q 1 0
    rw [x1, x2, x3]; constructor <;> linarith

/-- **The bound two of `sevenEndsFourBest_twice` is attained**: four robots on a full circle, the ends of ONE colour and a robot of the other colour on a heir place; all robots are active in the first round.  Then in every run without empty rounds, `17` epochs or more,
an end goes in in EXACTLY two rounds, for every choice and all frames. -/
theorem sevenEndsFourBest_attained (hχ : Chooser χ) (c0 : c 0 = sevenEndsSixBestFour) (σ0 : σ 0 = Set.univ) (hσ : ∀ r, r < T → (σ r).Nonempty) (F : SevenEndsRuleFollows χ sevenEndsSixBestCol σ c 0 T)
    (E : EpochsBetween σ 16 1 T) : (departures c 0 T).card = 2 := by
  obtain ⟨tw, hp, H, -, dep⟩ := sevenEndsSixBest_refuted
  have hT := E.le
  have h2 : TwoColours sevenEndsSixBestCol := ⟨0, 2, by decide⟩
  have hp0 : Function.Injective (c 0) := by rw [c0]; exact hp
  have H0 : Ring (c 0) 0 1 := by rw [c0]; exact H
  obtain ⟨s, hs, e⟩ := F 0 le_rfl hT
  rw [σ0, c0] at e
  have D0 : Departure (c 0) (c (0 + 1)) := by rw [e, c0]; exact dep χ hχ s hs
  have e5 := e.trans (sevenEndsReturn_under hp H.diam hs)
  have E1 := sevenEndsFourBest_newEnds hs (e5.trans (onCircle_step5 χ 4 2 _ _ s _ hp H.circle hs))
  obtain ⟨-, hN, hO⟩ := sevenEndsReturn_departs χ tw hp H hs e5 (by rw [← c0]; exact D0)
  obtain ⟨v, E2, E3⟩ := epochsBetween_split (a := 4) (b := 2 * 4 + 4) E
  have hv := E3.le
  obtain ⟨r, h1, h3, hC, N, -, first⟩ := sevenEndsReturn_circle (T := v) hχ tw hp0 H0.circle D0 (fun r _ h => hσ r (by omega)) (fun r h h' => F r h (by omega)) E2
  obtain ⟨σ', d, hr, hd, -⟩ := sevenEndsReturn_run hχ tw h2 hp0 H0.circle (fun r _ h => hσ r h) F
  have d0 : ∀ r, r ≤ T → d r = c r := fun r h => by have := (hd r (by omega)).1; rwa [zero_add] at this
  obtain ⟨o, ρ, L, R, Fa⟩ := fiveCircleFlag_opened hr h2 (by rw [d0 0 (by omega)]; exact H0.circle) (by rw [d0 0 (by omega), c0]; exact hN)
  have Fa : Fall o ρ (d 1) L R := Fa
  rw [d0 1 hT] at Fa
  have E1 : Ends (c 1) 2 1 := E1
  obtain ⟨rfl, rfl⟩ := ends_unique (p := c 1) (a := L) (b := R) ⟨Fa.lt, fun i iL iR => ⟨Fa.ext i iL, Fa.ext' i iR⟩⟩ E1
  have st := fiveCircleFlag_state (t := 1) (u := r) hχ hr (by rw [d0 1 hT]; exact sevenEndsFourBest_half Fa (first 1 (by omega) (by omega)).1) (by omega)
    fun w h4 h5 => by rw [d0 w (by omega)]; exact (first w (by omega) h5).1
  rw [d0 r (by omega)] at st
  have Hr := (sevenEndsFourBest_halfCircle (m := 2) (by norm_num) st hC).1
  have ir : Function.Injective (c r) := by rw [← d0 r (by omega)]; exact hr.inj r
  obtain ⟨w, h4, h5, -, h6⟩ := sevenEndsReturn_occurs hχ tw ir Hr (by decide) (fun r _ h => hσ r h) (fun r' _ h => F r' (Nat.zero_le _) h) (epochsBetween_start h3 E3)
  refine le_antisymm (sevenEndsFourBest_twice hχ tw hp0 H0.circle F) ?_
  have sub : ({0, w} : Finset ℕ) ⊆ departures c 0 T := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hT⟩, D0⟩
    · rw [Finset.mem_singleton.1 hx]; exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, h5⟩, h6⟩
  have := Finset.card_le_card sub
  rwa [Finset.card_pair (by omega)] at this

end Four

/-! ## Six robots from the starts of `SixGoalEndsThree` -/

section Six

variable {m : ℕ} {M Y W X d : ℝ} {k : ℕ} {p : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {T : ℕ}

/-- A rational point ON the circle has a rational angle. -/
theorem sevenEndsFourBest_rat {a b y : P} (hab : a 0 < b 0) (hC : OnCirc a b y) (h : RatPt a b y) : FiveSingleBlindRat a b y := by
  obtain ⟨-, q, r, h0, h1⟩ := h
  have hr := radius_pos' hab
  have hr2 : (r : ℝ) ^ 2 = 1 := by
    unfold OnCirc at hC
    have h3 := Real.sin_sq_add_cos_sq ((q : ℝ) * Real.pi)
    have h4 : radius a b ^ 2 * ((r : ℝ) ^ 2 - 1) = 0 := by
      rw [h0, h1] at hC
      linear_combination hC - radius a b ^ 2 * (r : ℝ) ^ 2 * h3
    have := (mul_eq_zero.1 h4).resolve_left (by positivity)
    linarith
  have hu : (Program.unit a b y).2 = -(r * Real.sin (q * Real.pi)) := by
    unfold Program.unit; simp only; rw [h1]; field_simp; ring
  have hf : ((r : ℝ) - 1) * (r + 1) = 0 := by linear_combination hr2
  rcases (mul_eq_zero.1 hf).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left with h | h
  · exact ⟨q, by rw [hu, h]; ring⟩
  · refine ⟨-q, ?_⟩
    rw [hu, h]; push_cast; rw [neg_mul (q : ℝ) Real.pi, Real.sin_neg]; ring

/-- **The first full circle of these runs has no codes.** -/
theorem sevenEndsFourBest_firstSilent (S : SevenEndsWindowSnd M Y W X d p) (H : Ring p 0 1) (hm : 0 < m) : Sil (numV 6 m) (unitOf (hat m p 0 1) 0 1) 0 1 := by
  intro j j0 j1 hA
  by_contra h3
  have hT := FiveFresh.target_codes hm hA.1 (Nat.pos_of_ne_zero h3)
  rw [unit_hat H.diam] at hT
  have hC := (sevenEndsLandings_circle S.pair H.circle).2 j
  exact (S.irr j0 j1 hC).2 (sevenEndsFourBest_rat H.diam.left hC (FiveFresh.rat_of_cp hm H.diam.left hT))

/-- **Item (2) for the runs from the starts of `SixGoalEndsThree`: an end goes in in at most ONE round of the whole run**, whatever the colours of the robots `0` and `1` are, for ANY schedule, every choice and all frames. -/
theorem sevenEndsFourBest_six (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T) : (departures c 0 T).card ≤ 1 := by
  by_cases ex : ∃ v, v ≤ T ∧ Circle (c v)
  swap
  · push Not at ex
    have : departures c 0 T = ∅ := Finset.filter_eq_empty_iff.2 fun r hr =>
      sevenEndsWindow_noDeparture hχ tw I c0 F r (Finset.mem_Ico.1 hr).2 fun r' h => ex r' (by have := (Finset.mem_Ico.1 hr).2; omega)
    rw [this]; simp
  obtain ⟨hv, hC⟩ := Nat.find_spec ex
  have first : ∀ r', r' < Nat.find ex → ¬ Circle (c r') := fun r' h h' => Nat.find_min ex h ⟨by omega, h'⟩
  have S := (sevenEndsWindow_states hχ tw (by rw [c0]; exact sevenEndsOthers_start I) F _ hv first).resolve_left fun G => SevenEndsWindowFst.noCircle G hC
  obtain ⟨a, b, D, hon⟩ := id hC
  obtain ⟨rfl, rfl⟩ := StageGrid.diam_unique (sevenEndsLandings_circle S.pair hC).1 D
  have H : Ring (c (Nat.find ex)) 0 1 := ⟨D, hon⟩
  have hm : 0 < m := (col 0).pos
  refine (Finset.card_le_card fun r hr => ?_).trans (sevenEndsFourBest_once hχ tw S.inj H (sevenEndsSixBest_noHeir S H hm) (sevenEndsFourBest_firstSilent S H hm) fun r' _ h => F r' (Nat.zero_le _) h)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
  have h1 := (Finset.mem_Ico.1 h1).2
  refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨?_, h1⟩, h2⟩
  by_contra h3
  exact sevenEndsWindow_noDeparture hχ tw I c0 F r h1 (fun r' h => first r' (by omega)) h2

/-- **If the robots `0` and `1` have two colours it is EXACTLY one round**, and it comes within `20` epochs (`22` in `sevenEndsReturn_sixDeparts`). -/
theorem sevenEndsFourBest_sixExact (hχ : Chooser χ) (tw : Twice col) (hab : col 0 ≠ col 1) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (hσ : ∀ r, r < T → (σ r).Nonempty)
    (F : SevenEndsRuleFollows χ col σ c 0 T) (E : EpochsBetween σ 20 0 T) : (departures c 0 T).card = 1 := by
  refine le_antisymm (sevenEndsFourBest_six hχ tw I c0 F) ?_
  obtain ⟨v, E1, E2⟩ := epochsBetween_split (a := 4) (b := 2 * 6 + 4) E
  have hv := E2.le
  obtain ⟨r, h1, hC, -, S, -⟩ := sevenEndsSixBest_reach hχ tw I c0 (fun r h1 h2 => F r h1 (by omega)) E1
  obtain ⟨a, b, D, hon⟩ := id hC
  obtain ⟨rfl, rfl⟩ := StageGrid.diam_unique (sevenEndsLandings_circle S.pair hC).1 D
  obtain ⟨w, -, h3, -, h4⟩ := sevenEndsReturn_occurs hχ tw S.inj ⟨D, hon⟩ hab (fun r _ h => hσ r h) (fun r' _ h => F r' (Nat.zero_le r') h) (epochsBetween_start h1 E2)
  exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, h3⟩, h4⟩⟩

end Six

/-! ## Item (1): a run that needs four epochs -/

section Needs

variable {m : ℕ} {M Y W X s : ℝ} {k : ℕ} {p : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {T : ℕ} {τ : Set (Fin 6)}

/-- The distance of the ends after the first way out under the changed rule, from the starts of `SixGoalEndsThree`. -/
def sevenEndsFourBestW (M Y W : ℝ) : ℝ := sixGoalEndsThreeW M Y W + M ^ 2 * Y

/-- **The exact first place of the right end under the changed rule.**  The term `sevenEndsRuleReach` is `M² Y`, and robot `5` attains it. -/
theorem sevenEndsFourBest_goOne (I : SixGoalEndsThreeInv M Y k W X) (h1 : 1 ∈ τ) :
    sevenEndsRuleStep χ 6 m col τ (fun _ => 1) (sixGoalEndsThreeA M Y W X) 1 = !₂[sevenEndsFourBestW M Y W, 0] := by
  have N := I.numA
  have WY := I.WY
  have up := sevenEndsRule_up I
  have g := sixGoalEndsThree_goOne (χ := χ) (col := col) (τ := τ) N h1 up
  have hS := sixGoalEndsThree_view (col := col) (sixGoalEndsThree_seesOne N up)
  have out := (sixGoalEndsThree_disc N).2.2.2
  have dsq := I.depth.2.2
  rw [fiveFlagFive_step h1] at g
  have st : sevenEndsRuleStep χ 6 m col τ (fun _ => 1) (sixGoalEndsThreeA M Y W X) 1 = sevenEndsRuleBy χ (sixGoalEndsThreeA M Y W X 1) (globalView col (sixGoalEndsThreeA M Y W X) 1) := by
    have : sevenEndsRuleStep χ 6 m col τ (fun _ => 1) (sixGoalEndsThreeA M Y W X) 1 = destOf (sevenEndsRuleFn χ) col 1 (sixGoalEndsThreeA M Y W X) 1 := ite_eq_left h1
    rw [this, sevenEndsRule_dest (Or.inl rfl), fl_one, flip_one_eq]
  rw [st]
  unfold sixGoalEndsThreeA
  have e := sixGoalEndsThree_cfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  generalize sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X = h at *
  generalize √(X * (W - X)) = d at *
  generalize sixGoalEndsThreeCfg M Y W X h d = p at *
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  have MY : 0 < M * Y := by linarith
  have all : ∀ q ∈ sixGoalEndsThreeAll p 1, q 0 < W ∧ q 1 ≤ 0 ∧ 0 ≤ q 0 := fun q hq => by
    obtain ⟨j, j1, rfl⟩ := sixGoalEndsThree_mem.1 hq
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, a1]; exact ⟨by linarith, le_rfl, le_rfl⟩
    · exact absurd rfl j1
    · rw [q0, q1]; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [l0, l1]; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [k0, k1]; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [y0, y1]; exact ⟨by linarith, by linarith, by linarith⟩
  have m0 : p 0 ∈ sixGoalEndsThreeAll p 1 := sixGoalEndsThree_mem.2 ⟨0, by decide, rfl⟩
  have m5 : p 5 ∈ sixGoalEndsThreeAll p 1 := sixGoalEndsThree_mem.2 ⟨5, by decide, rfl⟩
  have hR : RightTerm (p 1) (sixGoalEndsThreeAll p 1) := fun q hq => Or.inl (by rw [b0]; exact (all q hq).1)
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
    · rw [q0, a0] at this; linarith
    · rw [l0, a0] at this; linarith
    · rw [k0, a0] at this; linarith
    · rw [y0, a0] at this; linarith
  have str : (∀ q ∈ sixGoalEndsThreeAll p 1, q 0 ≠ p 1 0) ∧ ∀ q ∈ sixGoalEndsThreeAll p 1, q 1 ≤ p 1 1 :=
    ⟨fun q hq => by rw [b0]; exact (all q hq).1.ne, fun q hq => by rw [b1]; exact (all q hq).2.1⟩
  have wide : Wide5 (p 0) (p 1) (sixGoalEndsThreeAll p 1) := ⟨by rw [a1, b1], _, m5, by rw [y1, a1]; linarith, out⟩
  have rch : sevenEndsRuleReach (p 0) (sixGoalEndsThreeAll p 1) = M ^ 2 * Y := by
    have Y0 : 0 < Y := by linarith
    have v5 : (p 5 1 - p 0 1) ^ 2 / |p 5 0 - p 0 0| = M ^ 2 * Y := by
      rw [y0, y1, a0, a1, sub_zero, sub_zero, abs_of_pos Y0]; field_simp
    have M2 : M ^ 2 ≤ M ^ 2 * Y := by nlinarith [sq_nonneg M]
    unfold sevenEndsRuleReach
    rw [FiveFresh.highOf_eq (f := fun q : P => (q 1 - p 0 1) ^ 2 / |q 0 - p 0 0|) m5 fun q hq => ?_]
    · exact v5
    show (q 1 - p 0 1) ^ 2 / |q 0 - p 0 0| ≤ (p 5 1 - p 0 1) ^ 2 / |p 5 0 - p 0 0|
    rw [v5]
    obtain ⟨j, j1, rfl⟩ := sixGoalEndsThree_mem.1 hq
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [sub_self, sub_self, abs_zero, div_zero]; positivity
    · exact absurd rfl j1
    · rw [q0, q1, a0, a1, sub_zero, sub_zero, abs_one, div_one, neg_sq]; exact M2
    · rw [l0, l1, a0, a1, sub_zero, sub_zero, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]; nlinarith
    · rw [k0, k1, a0, a1, sub_zero, sub_zero, abs_of_pos (by linarith), div_le_iff₀ (by linarith), neg_sq, dsq]; nlinarith
    · exact v5.le
  unfold rule5By endRule5 at g
  rw [hS, ite_eq_left (Or.inr hR), ite_eq_left str, ite_eq_right hL, eL, ite_eq_left wide] at g
  unfold sevenEndsRuleBy sevenEndsRuleEnd
  rw [hS, ite_eq_left (Or.inr hR), ite_eq_left str, ite_eq_right hL, eL, ite_eq_left wide]
  unfold sevenEndsRuleR
  rw [g, rch]
  exact P_ext (by simp [sevenEndsFourBestW, sixGoalEndsThreeW]) (by simp)

/-- The second number for `3`, if `s` is the first one: with these two `3` sinks from the start onto the line from `2` to the place of `sevenEndsFourBest_goOne`. -/
def sevenEndsFourBestV (M Y W s : ℝ) : ℝ := 3 * M * (1 / (sixGoalEndsThreeW M Y W - 1) - (1 + s / 3) / (sevenEndsFourBestW M Y W - 1))

/-- The new width is more than `4/3` of the one for which `3` was prepared, if the start has one epoch in store. -/
theorem sevenEndsFourBest_width (I : SixGoalEndsThreeInv M Y (k + 1) W X) : 490 < sixGoalEndsThreeW M Y W ∧ 4 / 3 * (sixGoalEndsThreeW M Y W - 1) < sevenEndsFourBestW M Y W - 1 ∧ M ^ 2 + 1 < sevenEndsFourBestW M Y W := by
  have B := I.big
  have nx := I.next
  have MY := mul_pos (by linarith [I.M7] : 0 < M) (by linarith [I.Y3] : 0 < Y)
  have h : (1 : ℝ) ≤ 7 ^ k := one_le_pow₀ (by norm_num)
  have f := I.far
  rw [pow_succ] at f
  have f' : 7 * (W + M * Y) ≤ M ^ 2 * Y := by nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 7 * (W + M * Y))]
  have W10 := I.W10
  unfold sevenEndsFourBestW
  refine ⟨by linarith, ?_, by nlinarith [sq_nonneg M]⟩
  unfold sixGoalEndsThreeW
  linarith

theorem sevenEndsFourBest_unitV (I : SixGoalEndsThreeInv M Y (k + 1) W X) (s0 : 0 < s) (s1 : s < 1) : 0 < sevenEndsFourBestV M Y W s ∧ sevenEndsFourBestV M Y W s < 1 := by
  obtain ⟨h1, h2, -⟩ := sevenEndsFourBest_width I
  have M0 : 0 < M := by linarith [I.M7]
  have f := I.unitF.2
  have fe : sixGoalEndsThreeF M Y W = 3 * M * (1 / (sixGoalEndsThreeW M Y W - 1)) := by unfold sixGoalEndsThreeF; ring
  have E3 : 0 < sevenEndsFourBestW M Y W - 1 := by linarith
  constructor
  · refine mul_pos (by linarith) (sub_pos.2 ?_)
    rw [div_lt_div_iff₀ E3 (by linarith)]; nlinarith
  · unfold sevenEndsFourBestV
    rw [mul_sub, ← fe]
    have := mul_pos (by linarith : 0 < 3 * M) (div_pos (by linarith : 0 < 1 + s / 3) E3)
    linarith

/-- What `3` asks of a pair of numbers at the start. -/
def sevenEndsFourBestAsk (M Y W X : ℝ) : ℝ × ℝ → Prop := sixGoalEndsThreeL (sixGoalEndsThreeA M Y W X) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X)

/-- **All but countably many first numbers give a good place on that line.** -/
theorem sevenEndsFourBest_good (I : SixGoalEndsThreeInv M Y (k + 1) W X) : {s | s ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ sevenEndsFourBestAsk M Y W X (s, sevenEndsFourBestV M Y W s)}.Countable := by
  obtain ⟨h1, h2, -⟩ := sevenEndsFourBest_width I
  have N := I.numA
  have X1 := I.X1
  have M0 : 0 < M := by linarith [I.M7]
  have E1 : 0 < sixGoalEndsThreeW M Y W - 1 := by linarith
  have E3 : 0 < sevenEndsFourBestW M Y W - 1 := by linarith
  have nx := I.next
  have B := I.big
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  have K := sixGoalEndsThree_line (S := sixGoalEndsThreeAll (sixGoalEndsThreeA M Y W X) 3) (z := sixGoalEndsThreeA M Y W X 3) (x := X) (k := (X - 1) / 3)
    (y := -(M * (1 - (X - 1) / (sevenEndsFourBestW M Y W - 1)))) (l := M * ((X - 1) / 3 / (sevenEndsFourBestW M Y W - 1))) (by linarith) l0 ?_ (Or.inl ?_) fun q hq q' hq' hne h h' => ?_
  · refine K.mono fun s hs => ?_
    refine ⟨hs.1, fun h => hs.2 ?_⟩
    unfold sevenEndsFourBestAsk sixGoalEndsThreeL
    convert h using 1
    refine P_ext rfl ?_
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, sixGoalEndsThreeH, sevenEndsFourBestV]
    rw [sixGoalEndsThree_landReal E1 E3]
    ring
  · intro h
    have h : -sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X = -(M * (1 - (X - 1) / (sevenEndsFourBestW M Y W - 1))) := l1.symm.trans h
    have h := mul_left_cancel₀ M0.ne' (neg_injective h)
    have : (X - 1) / (sevenEndsFourBestW M Y W - 1) < (X - 1) / (sixGoalEndsThreeW M Y W - 1) := div_lt_div_of_pos_left (by linarith) E1 (by linarith)
    linarith
  · exact (mul_pos M0 (div_pos (by linarith) E3)).ne'
  · have key : ∀ q ∈ sixGoalEndsThreeAll (sixGoalEndsThreeA M Y W X) 3, (X - 1) / 3 * (q 1 - -(M * (1 - (X - 1) / (sevenEndsFourBestW M Y W - 1)))) = M * ((X - 1) / 3 / (sevenEndsFourBestW M Y W - 1)) * (q 0 - X) → q = sixGoalEndsThreeA M Y W X 2 := fun q hq e => by
      obtain ⟨j, j3, rfl⟩ := sixGoalEndsThree_mem.1 hq
      have e' : -(sixGoalEndsThreeA M Y W X j 1) * (sevenEndsFourBestW M Y W - 1) = M * (sevenEndsFourBestW M Y W - sixGoalEndsThreeA M Y W X j 0) := by
        generalize sixGoalEndsThreeA M Y W X j 1 = y at *
        generalize sixGoalEndsThreeA M Y W X j 0 = x at *
        generalize hA : sevenEndsFourBestW M Y W - 1 = A at *
        have hA' : sevenEndsFourBestW M Y W = A + 1 := by linarith
        rw [hA']
        have X0 : X - 1 ≠ 0 := by linarith
        field_simp at e
        linarith
      obtain ⟨M7, -, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; unfold sixGoalEndsThreeA at e'; rw [a0, a1] at e'; nlinarith
      · exfalso; unfold sixGoalEndsThreeA at e'; rw [b0, b1] at e'; nlinarith
      · rfl
      · exact absurd rfl j3
      · exfalso; unfold sixGoalEndsThreeA at e'; rw [k0, k1, neg_neg] at e'
        have := mul_lt_mul_of_pos_right (by linarith : M < √(X * (W - X))) E3
        have := mul_pos M0 (by linarith : 0 < X - 1)
        linarith
      · exfalso; unfold sixGoalEndsThreeA at e'; rw [y0, y1, neg_neg] at e'
        have := mul_pos M0 E3
        nlinarith [mul_le_mul_of_nonneg_right Y3 this.le, mul_pos M0 (by linarith : 0 < Y)]
    exact hne ((key q hq h).trans (key q' hq' h').symm)

/-- **An admitted choice that hides the new right end from `2`.** -/
theorem sevenEndsFourBest_choice (I : SixGoalEndsThreeInv M Y (k + 1) W X) : ∃ χ, Chooser χ ∧ ∃ s, (0 < s ∧ s < 1) ∧ χ (sevenEndsFourBestAsk M Y W X) = (s, sevenEndsFourBestV M Y W s) := by
  obtain ⟨s, hs, g⟩ : ∃ s ∈ Set.Ioo (0 : ℝ) 1, sevenEndsFourBestAsk M Y W X (s, sevenEndsFourBestV M Y W s) := by
    obtain ⟨s, hs, h, -⟩ := exists_off (sevenEndsFourBest_good I) Set.countable_empty
    exact ⟨s, hs, by_contra fun g => h ⟨hs, g⟩⟩
  have U : Unit2 (s, sevenEndsFourBestV M Y W s) := ⟨hs, sevenEndsFourBest_unitV I hs.1 hs.2⟩
  refine ⟨fun C => if C = sevenEndsFourBestAsk M Y W X then (s, sevenEndsFourBestV M Y W s) else chooseTwo C, ⟨fun C => ?_, fun C hC => ?_⟩, s, hs, ite_eq_left rfl⟩
  · split_ifs
    · exact U
    · exact FourLevel.chooser_chooseTwo.unit C
  · split_ifs with h
    · rw [h]; exact g
    · exact FourLevel.chooser_chooseTwo.spec C hC

/-- **`5` rests as long as it and `2` are at their first places**, since `2` hides the left end from it. -/
theorem sevenEndsFourBest_restFive (hχ : Chooser χ) (G : SevenEndsOthersFst M Y W X s p ∨ SevenEndsWindowSnd M Y W X s p) (e5 : p 5 0 = Y ∧ p 5 1 = -(M * Y)) (e2 : p 2 0 = 1 ∧ p 2 1 = -M) :
    sevenEndsRuleStep χ 6 m col τ (fun _ => 1) p 5 = p 5 := by
  have hs : ∀ i : Fin 6, (fun _ => (1 : ℝ)) i = 1 ∨ (fun _ => (1 : ℝ)) i = -1 := fun _ => Or.inl rfl
  obtain ⟨N, H, hp, a0, a1⟩ : SevenEndsOthersNum M Y W X s ∧ Pair (-1) p 0 1 ∧ Function.Injective p ∧ p 0 0 = 0 ∧ p 0 1 = 0 := by
    rcases G with S | S
    · exact ⟨S.num, S.pair, S.inj, by rw [S.a0]; rfl, by rw [S.a0]; rfl⟩
    · exact ⟨S.num, S.pair, S.inj, S.left.resolve_right (not_not.2 e2), S.a1⟩
  have Y0 : 0 < Y := by linarith [N.Y10]
  have na : ¬ SeesOpaque p 5 0 := fun h => by
    refine h 2 (by decide) (by decide) ⟨1 / Y, 1 - 1 / Y, by positivity, ?_, by ring, P_ext ?_ ?_⟩
    · rw [sub_pos, div_lt_one Y0]; linarith [N.Y10]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a0, e5.1, e2.1]; field_simp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a1, e5.2, e2.2]; field_simp; ring
  obtain ⟨n1, n2⟩ := mid_not_outer H (j := 5) (by decide) (by decide)
  rw [sevenEndsRule_mid hp hs n1 n2]
  have key : SeesOpaque p 5 1 → step5 χ 6 m col τ (fun _ => 1) p 5 = p 5 := fun h => by
    by_contra mv
    refine na (fiveQuiet_move hχ hp H hs (by decide) (by decide) (Or.inr h) (fun hC => ?_) mv).1
    exfalso
    rcases G with S | S
    · exact S.out hC.le
    · rw [onCirc_iff (fiveQuiet_lt H), e5.1, e5.2, a1] at hC
      have := S.in5
      rw [a0] at this hC
      nlinarith
  rcases G with S | S
  · exact key (StageInside.sees_symm (SevenEndsWindowFst.sees S))
  · by_cases h : SeesOpaque p 5 1
    · exact key h
    · exact S.toSevenEndsOthersSnd.blind hs (fiveQuiet_inner.2 ⟨by decide, by decide⟩) na h

/-- **`2` rests at its first place if it does not see the right end.** -/
theorem sevenEndsFourBest_restTwo (hχ : Chooser χ) (S : SevenEndsWindowSnd M Y W X s p) (e2 : p 2 0 = 1 ∧ p 2 1 = -M) (nb : ¬ SeesOpaque p 2 1) : sevenEndsRuleStep χ 6 m col τ (fun _ => 1) p 2 = p 2 := by
  have hs : ∀ i : Fin 6, (fun _ => (1 : ℝ)) i = 1 ∨ (fun _ => (1 : ℝ)) i = -1 := fun _ => Or.inl rfl
  have H := S.pair
  have hp := S.inj
  have a0 := S.left.resolve_right (not_not.2 e2)
  have a1 := S.a1
  obtain ⟨n1, n2⟩ := mid_not_outer H (j := 2) (by decide) (by decide)
  rw [sevenEndsRule_mid hp hs n1 n2]
  by_cases h : SeesOpaque p 2 0
  swap
  · exact S.toSevenEndsOthersSnd.blind hs (fiveQuiet_inner.2 ⟨by decide, by decide⟩) h nb
  by_contra mv
  refine nb (fiveQuiet_move hχ hp H hs (by decide) (by decide) (Or.inl h) (fun hC => ?_) mv).2.1
  exfalso
  rw [onCirc_iff (fiveQuiet_lt H), e2.1, e2.2, a0, a1] at hC
  obtain ⟨B1, B2, B3, B4⟩ := S.num.big
  rcases S.ends with ⟨-, h⟩ | ⟨h, -⟩
  · rw [sub_zero, neg_sq, sub_zero, one_mul] at hC
    linarith [S.num.W10, S.num.Y10]
  · linarith

/-- **As long as `5` is at its first place there is no full circle.** -/
theorem sevenEndsFourBest_noCircle (hχ : Chooser χ) (tw : Twice col) (S : SevenEndsOthersFst M Y W X s (c 0)) (F : SevenEndsRuleFollows χ col σ c 0 T) (t : ℕ) (tT : t ≤ T)
    (e5 : ∀ r, r ≤ t → c r 5 0 = Y ∧ c r 5 1 = -(M * Y)) : ∀ r, r ≤ t → (SevenEndsOthersFst M Y W X s (c r) ∨ SevenEndsWindowSnd M Y W X s (c r)) ∧ ¬ Circle (c r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have G := sevenEndsWindow_states hχ tw S F r (by omega) fun r' h => (ih r' h (by omega)).2
    refine ⟨G, fun hC => ?_⟩
    rcases G with G | G
    · exact SevenEndsWindowFst.noCircle G hC
    · have h := (sevenEndsLandings_circle G.pair hC).2 5
      rw [onCirc_iff (fiveQuiet_lt G.pair), (e5 r hr).1, (e5 r hr).2, G.a1] at h
      have := G.in5
      nlinarith

/-- The schedule of the run: three epochs of two rounds, then everybody in every round. -/
def sevenEndsFourBestSched : RoundSchedule (Fin 6) := fun t =>
  if t = 0 then {1, 3} else if t = 1 then {1, 3}ᶜ else if t = 2 then {2, 5} else if t = 3 then {2, 5}ᶜ else if t = 4 then {5} else if t = 5 then {5}ᶜ else Set.univ

theorem sevenEndsFourBest_ssync : IsSSync sevenEndsFourBestSched := by
  have late : ∀ t, 6 ≤ t → sevenEndsFourBestSched t = Set.univ := fun t h => by
    unfold sevenEndsFourBestSched
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨fun t => ?_, fun a t => ⟨t + 6, by omega, by rw [late _ (by omega)]; trivial⟩⟩
  by_cases h : 6 ≤ t
  · rw [late t h]; exact ⟨0, trivial⟩
  · have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨0, show (0 : Fin 6) ∈ ({1, 3} : Set (Fin 6))ᶜ by simp⟩
    · exact ⟨2, Or.inl rfl⟩
    · exact ⟨0, show (0 : Fin 6) ∈ ({2, 5} : Set (Fin 6))ᶜ by simp⟩
    · exact ⟨5, rfl⟩
    · exact ⟨0, show (0 : Fin 6) ∈ ({5} : Set (Fin 6))ᶜ by simp⟩

/-- The first six rounds are three epochs. -/
theorem sevenEndsFourBest_three : EpochsBetween sevenEndsFourBestSched 3 0 6 := by
  have two : ∀ (A : Set (Fin 6)) (t : ℕ), sevenEndsFourBestSched t = A → sevenEndsFourBestSched (t + 1) = Aᶜ → RoundEpoch sevenEndsFourBestSched t (t + 2) := fun A t h h' => by
    refine ⟨by omega, fun i => ?_⟩
    by_cases hi : i ∈ A
    · exact ⟨t, le_rfl, by omega, by rw [h]; exact hi⟩
    · exact ⟨t + 1, by omega, by omega, by rw [h']; exact hi⟩
  exact ⟨2, two _ 0 rfl rfl, 4, two _ 2 rfl rfl, 6, two _ 4 rfl rfl, le_rfl⟩

/-- **A FAIR RUN THAT NEEDS FOUR EPOCHS**, from every start of `SixGoalEndsThree` with one epoch in store: for one admitted choice, every admitted colouring and the schedule `sevenEndsFourBestSched`, there is no full circle in the first three epochs. -/
theorem sevenEndsFourBest_needs (I : SixGoalEndsThreeInv M Y (k + 1) W X) : ∃ χ, Chooser χ ∧ ∀ (m : ℕ) (col : Fin 6 → Fin m), Twice col → ∃ c : ℕ → Config 6, c 0 = sixGoalEndsThreeA M Y W X ∧
    (∀ T, SevenEndsRuleFollows χ col sevenEndsFourBestSched c 0 T) ∧ ∀ r, r ≤ 6 → ¬ Circle (c r) := by
  obtain ⟨χ, hχ, s, ⟨s0, s1⟩, hc⟩ := sevenEndsFourBest_choice I
  refine ⟨χ, hχ, fun m col tw => ?_⟩
  obtain ⟨c, c0, cs⟩ : ∃ c : ℕ → Config 6, c 0 = sixGoalEndsThreeA M Y W X ∧ ∀ t, c (t + 1) = sevenEndsRuleStep χ 6 m col (sevenEndsFourBestSched t) (fun _ => 1) (c t) :=
    ⟨fun t => Nat.rec (sixGoalEndsThreeA M Y W X) (fun t p => sevenEndsRuleStep χ 6 m col (sevenEndsFourBestSched t) (fun _ => 1) p) t, rfl, fun _ => rfl⟩
  have F : ∀ T, SevenEndsRuleFollows χ col sevenEndsFourBestSched c 0 T := fun T r _ _ => ⟨fun _ => 1, fun _ => Or.inl rfl, cs r⟩
  refine ⟨c, c0, F, ?_⟩
  have S0 : SevenEndsOthersFst M Y W X √(X * (W - X)) (c 0) := by rw [c0]; exact sevenEndsOthers_start I
  have nc := fun t (ht : t ≤ 6) => sevenEndsFourBest_noCircle hχ tw S0 (F 6) t ht
  have rest : ∀ t i, i ∉ sevenEndsFourBestSched t → c (t + 1) i = c t i := fun t i h => by rw [cs]; exact ite_eq_right h
  obtain ⟨w1, w2, w3⟩ := sevenEndsFourBest_width I
  have N := I.numA
  have B := I.big
  have nx := I.next
  obtain ⟨-, -, ⟨q0, q1⟩, -, -, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  -- the first round
  have b1 : c 1 1 = !₂[sevenEndsFourBestW M Y W, 0] := by rw [cs 0, c0]; exact sevenEndsFourBest_goOne I (Or.inl rfl)
  have l1 : c 1 3 = !₂[X + s * ((X - 1) / 3), -(M * (1 - (X + s * ((X - 1) / 3) - 1) / (sevenEndsFourBestW M Y W - 1)))] := by
    obtain ⟨n1, n2⟩ := mid_not_outer (sixGoalEndsThree_pair N) (j := 3) (by decide) (by decide)
    rw [cs 0, c0]
    refine (sevenEndsRule_mid (sixGoalEndsThree_inj N) (fun _ => Or.inl rfl) n1 n2).trans ?_
    refine (sixGoalEndsThree_goThree N (Or.inr rfl)).trans ?_
    have hc' : χ (sixGoalEndsThreeL (sixGoalEndsThreeCfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X)) = (s, sevenEndsFourBestV M Y W s) := hc
    rw [hc']
    refine P_ext rfl ?_
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, sixGoalEndsThreeH, sevenEndsFourBestV]
    exact sixGoalEndsThree_landReal (by linarith) (by linarith)
  have a20 : c 0 2 0 = 1 ∧ c 0 2 1 = -M := by rw [c0]; exact ⟨q0, q1⟩
  have a50 : c 0 5 0 = Y ∧ c 0 5 1 = -(M * Y) := by rw [c0]; exact ⟨y0, y1⟩
  have a21 : c 1 2 0 = 1 ∧ c 1 2 1 = -M := by rw [rest 0 2 (show (2 : Fin 6) ∉ ({1, 3} : Set (Fin 6)) by simp)]; exact a20
  have a51 : c 1 5 0 = Y ∧ c 1 5 1 = -(M * Y) := by rw [rest 0 5 (show (5 : Fin 6) ∉ ({1, 3} : Set (Fin 6)) by simp)]; exact a50
  -- while `1` and `3` are at these places, `2` rests
  have hide : ∀ q : Config 6, q 1 = c 1 1 → q 3 = c 1 3 → (q 2 0 = 1 ∧ q 2 1 = -M) → (SevenEndsOthersFst M Y W X √(X * (W - X)) q ∨ SevenEndsWindowSnd M Y W X √(X * (W - X)) q) →
      ∀ τ, sevenEndsRuleStep χ 6 m col τ (fun _ => 1) q 2 = q 2 := fun q e1 e3 e2 G τ => by
    have S := G.resolve_left fun S => by
      have := congrArg (fun x : P => x 0) (S.b0.symm.trans (e1.trans b1))
      simp at this
      linarith
    refine sevenEndsFourBest_restTwo hχ S e2 fun h => ?_
    rw [b1] at e1
    rw [l1] at e3
    have E3 : 0 < sevenEndsFourBestW M Y W - 1 := by linarith
    have x1 : 0 < s * ((X - 1) / 3) := mul_pos s0 (by linarith [I.X1])
    have x2 : s * ((X - 1) / 3) < 1 := by nlinarith [I.X1, I.X2]
    have X1 := I.X1
    have X2 := I.X2
    refine h 3 (by decide) (by decide) ⟨1 - (X + s * ((X - 1) / 3) - 1) / (sevenEndsFourBestW M Y W - 1), (X + s * ((X - 1) / 3) - 1) / (sevenEndsFourBestW M Y W - 1), ?_, div_pos (by linarith) E3, by ring, P_ext ?_ ?_⟩
    · rw [sub_pos, div_lt_one E3]; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1, e3, e2.1, Matrix.cons_val_zero]; field_simp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1, e3, e2.2, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have upto1 : ∀ r, r ≤ 1 → c r 5 0 = Y ∧ c r 5 1 = -(M * Y) := fun r h => by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> assumption
  have G1 := (nc 1 (by omega) upto1 1 le_rfl).1
  have a22 : c 2 2 0 = 1 ∧ c 2 2 1 = -M := by rw [cs 1, hide (c 1) rfl rfl a21 G1]; exact a21
  have a52 : c 2 5 0 = Y ∧ c 2 5 1 = -(M * Y) := by rw [cs 1, sevenEndsFourBest_restFive hχ G1 a51 a21]; exact a51
  have b2 : c 2 1 = c 1 1 := rest 1 1 (show (1 : Fin 6) ∉ ({1, 3} : Set (Fin 6))ᶜ by simp)
  have l2 : c 2 3 = c 1 3 := rest 1 3 (show (3 : Fin 6) ∉ ({1, 3} : Set (Fin 6))ᶜ by simp)
  have upto2 : ∀ r, r ≤ 2 → c r 5 0 = Y ∧ c r 5 1 = -(M * Y) := fun r h => by
    rcases (by omega : r ≤ 1 ∨ r = 2) with h | rfl
    · exact upto1 r h
    · exact a52
  have G2 := (nc 2 (by omega) upto2 2 le_rfl).1
  have a23 : c 3 2 0 = 1 ∧ c 3 2 1 = -M := by rw [cs 2, hide (c 2) b2 l2 a22 G2]; exact a22
  have a53 : c 3 5 0 = Y ∧ c 3 5 1 = -(M * Y) := by rw [cs 2, sevenEndsFourBest_restFive hχ G2 a52 a22]; exact a52
  have a24 : c 4 2 0 = 1 ∧ c 4 2 1 = -M := by rw [rest 3 2 (show (2 : Fin 6) ∉ ({2, 5} : Set (Fin 6))ᶜ by simp)]; exact a23
  have a54 : c 4 5 0 = Y ∧ c 4 5 1 = -(M * Y) := by rw [rest 3 5 (show (5 : Fin 6) ∉ ({2, 5} : Set (Fin 6))ᶜ by simp)]; exact a53
  have upto4 : ∀ r, r ≤ 4 → c r 5 0 = Y ∧ c r 5 1 = -(M * Y) := fun r h => by
    rcases (by omega : r ≤ 2 ∨ r = 3 ∨ r = 4) with h | rfl | rfl
    · exact upto2 r h
    · exact a53
    · exact a54
  have G4 := (nc 4 (by omega) upto4 4 le_rfl).1
  have a55 : c 5 5 0 = Y ∧ c 5 5 1 = -(M * Y) := by rw [cs 4, sevenEndsFourBest_restFive hχ G4 a54 a24]; exact a54
  have a56 : c 6 5 0 = Y ∧ c 6 5 1 = -(M * Y) := by rw [rest 5 5 (show (5 : Fin 6) ∉ ({5} : Set (Fin 6))ᶜ by simp)]; exact a55
  refine fun r hr => (nc 6 le_rfl (fun r h => ?_) r hr).2
  rcases (by omega : r ≤ 4 ∨ r = 5 ∨ r = 6) with h | rfl | rfl
  · exact upto4 r h
  · exact a55
  · exact a56

/-- **ITEM (1): FOUR EPOCHS ARE BEST POSSIBLE** in `sevenEndsSixBest_reach`.  There is a start for which `K` epochs always contain a full circle, for all admitted choices, colourings, schedules and runs, exactly if `4 ≤ K`. -/
theorem sevenEndsFourBest_exact : ∃ (M Y W X : ℝ), SixGoalEndsThreeInv M Y 1 W X ∧ ∀ K : ℕ,
    (∀ χ, Chooser χ → ∀ (m : ℕ) (col : Fin 6 → Fin m), Twice col → ∀ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6) (T : ℕ), IsSSync σ → c 0 = sixGoalEndsThreeA M Y W X → (∀ T', SevenEndsRuleFollows χ col σ c 0 T') →
      EpochsBetween σ K 0 T → ∃ r, r ≤ T ∧ Circle (c r)) ↔ 4 ≤ K := by
  obtain ⟨M, Y, W, X, -, I, -⟩ := sixGoalEndsThree_start 1 (A := ∅) Set.countable_empty (by simp)
  refine ⟨M, Y, W, X, I, fun K => ⟨fun h => ?_, fun hK χ hχ m col tw σ c T _ c0 F E => ?_⟩⟩
  · by_contra hK
    obtain ⟨χ, hχ, R⟩ := sevenEndsFourBest_needs (k := 0) I
    obtain ⟨c, c0, F, no⟩ := R 1 _ sixGoalEndsThree_twice
    obtain ⟨i, hi⟩ : ∃ i, 3 = K + i := ⟨3 - K, by omega⟩
    obtain ⟨u, E1, E2⟩ := epochsBetween_split (a := K) (b := i) (by rw [← hi]; exact sevenEndsFourBest_three)
    obtain ⟨r, hr, hC⟩ := h χ hχ 1 _ sixGoalEndsThree_twice _ c u sevenEndsFourBest_ssync c0 F E1
    exact no r (hr.trans E2.le) hC
  · obtain ⟨i, rfl⟩ : ∃ i, K = 4 + i := ⟨K - 4, by omega⟩
    obtain ⟨u, E1, E2⟩ := epochsBetween_split (a := 4) (b := i) E
    obtain ⟨r, hr, hC, -⟩ := sevenEndsSixBest_reach hχ tw I c0 (F u) E1
    exact ⟨r, hr.trans E2.le, hC⟩

end Needs

end

end MobilityMatters.Survey.Separation.Opaque.SevenEndsFourBest
