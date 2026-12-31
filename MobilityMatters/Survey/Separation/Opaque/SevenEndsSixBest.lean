module

public import MobilityMatters.Survey.Separation.Opaque.SevenEndsReturn

/-!
# The changed going-out rule: a full circle within four epochs, not six, and no end goes in if the ends have one colour and no robot is on a heir place

Row of [Pyati2026Separation] Theorem 1 (p. 23), separation/v-opaque; hub task #7993, continues `SevenEndsWindow` (#7929) and `SevenEndsReturn` (#7946).  The program is OUR changed program `sevenEndsRuleStep` (`SevenEndsRule`), neither the program printed in the
paper nor `step5`.  No rule is edited.  No survey row is booked.

* **Item (1): the six epochs of `sevenEndsWindow_reach` are NOT best possible.**  Four are enough, under the same hypotheses (`sevenEndsSixBest_reach`).  Whether four are best possible is OPEN.
* **Item (3)**: for ALL full circles it is FALSE (`sevenEndsSixBest_refuted`): a robot on a heir place makes an end go in, whatever the colours of the ends are.  It is TRUE from every full circle with nobody on a heir place (`sevenEndsSixBest_oneColour`), and so
  in every run from the starts of `SixGoalEndsThree` (`sevenEndsSixBest_never`).
* **Item (2)**: settled only for ends of one colour and no robot on a heir place: then no end goes in at all.  For ends of two colours no bound on the number of times is proved here.

The starts `sixGoalEndsThreeA M Y W X`: the ends `0` at `(0,0)` and `1` at `(W,0)`; `2` at `(1,-M)`, its FIRST PLACE; `3` and `4` in the column `X`, `4` on the circle; `5` at `(Y,-MY)`, outside.  "The first circle" is the one over these ends, "the circle" the one over the ends
at the time.

## Why four epochs are enough

`SevenEndsWindow` counts what is left (at most `5` moves after the first epoch) and shows that one move is made in every epoch.  Here every robot is followed.  Two facts are added to the states (`SevenEndsSixBestClear`): while `2` is at its first place, `3` is not
on the line `y = -M x`, on which `0`, `2` and the first place of `5` are; and `3` is to the right of column `1` while the left end is at column `0`.  They stay because a robot that moves avoids every line through two robots in sight, and goes towards the middle.

* **Epoch 1**: the right end is active, so an end has moved (`SevenEndsWindowFst.next`).
* **Epoch 2**: `4` lands on the circle.  `2` lands too, or it is at its first place; then the left end has not moved, `3` moves when it is active, and afterwards it does not hide the right end from `2`.
* **Epoch 3**: `2` lands.  `3` moves: it lands, or it leaves the column of `4` for good, and is not on the line through `5` and the left end.
* **Epoch 4**: `3` and `5` land.

A robot strictly inside that is active and sees both ends rests only with a legal view, and only if the left end has moved.  `2` and `4` have none: they are on the first circle, one of them sees the other or `3`, and on the first circle equal rooms are impossible
(`sevenEndsWindow_arcs`).  `3` has none once it sees `4` on the circle.

## Ends of one colour

From a full circle with nobody on a heir place the states are (`SevenEndsSixBestSame`): such a circle, the states `Kp` of `FiveLemma5`, and the end phase `Phase`.  In all of them both ends rest.  The first full circle of the runs has nobody at a rational place, so
nobody on a heir place.

## Status

All names start with `sevenEndsSixBest` or `SevenEndsSixBest`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.  No search and no simulation was run; nothing in this file is a computation.

Hypotheses in short: `X` = `Chooser χ`; `T2` = every colour on two robots (`Twice`); `S` = every frame has sign `1` or `-1`; `St` = `SixGoalEndsThreeInv M Y k W X` and `c 0 = sixGoalEndsThreeA M Y W X`; `F` = the run follows the changed program from its start until `T`;
`NE` = no empty round before `T`; `E k` = `k` epochs before `T`; `Snd` = `SevenEndsWindowSnd M Y W X d p` (an end has moved); `C` = `SevenEndsSixBestClear M p`; `Inv` = `Snd` and `C`; `nC` = `p` is no full circle; `q` = the configuration after a round of the changed program;
`inj` = distinct places; `2C` = two colours; `R` = `Ring p a b`, a full circle with the ends `a`, `b`; `NH` = `NoHeir3`, nobody on a heir place; `ab` = `a` and `b` have one colour.

| Statement | Name | Status, hypotheses |
|---|---|---|
| **item (1): a full circle within four epochs; no `Departure` before it, and the state at its first time** | `sevenEndsSixBest_reach` | PROVED; X, T2, St, F, E 4 |
| final (separated, at rest) within `606 = 4 + 602` epochs | `sevenEndsSixBest_done` | PROVED; X, T2, St, NE, F, E 606 |
| a full circle within three epochs after an end has moved | `sevenEndsSixBest_three_epochs` | PROVED; X, T2, F, Inv at time `t`, three epochs from `t` to `T` |
| **item (3) as asked, for all full circles, is false**: four robots | `sevenEndsSixBest_refuted` | PROVED (refutation); no hypotheses; the rule with every `χ` with X, all S, all robots active |
| with a robot on a heir place an end goes in when all are active | `sevenEndsSixBest_heirDeparts` | PROVED; X, T2, 2C, inj, R, not NH, S, all robots active |
| **item (3), any number of robots, any schedule: the ends never move** | `sevenEndsSixBest_oneColour` | PROVED; X, T2, inj, R and NH at time `u`, ab, F from `u` |
| **item (3), the runs from our starts: no end ever goes in** | `sevenEndsSixBest_never` | PROVED; X, T2, `col 0 = col 1`, St, F; any schedule |
| item (2) for ends of one colour: an end moves in at most one round | `sevenEndsSixBest_busy` | PROVED; the same |
| the first full circle has nobody on a heir place | `sevenEndsSixBest_noHeir` | PROVED; Snd, `Ring p 0 1`, `0 < m` |
| the states for ends of one colour | `SevenEndsSixBestSame` | DEFINED |
| they are states of `SevenEndsReturn`; `a`, `b` are the ends | `SevenEndsSixBestSame.state`; `.diam` | PROVED; the state; `.diam`: inj |
| the ends rest | `SevenEndsSixBestSame.ends` | PROVED; the state, X, T2, 2C, ab, inj, S, a round of `step5` |
| the state stays, the ends rest, no `Departure` | `SevenEndsSixBestSame.next` | PROVED; the state, X, T2, 2C, ab, inj, S, a round of the changed program |
| the ends rest on a full circle | `sevenEndsSixBest_ringEnds` | PROVED; T2, 2C, inj, S, R, NH, a round of `step5` |
| grid points with ends of one colour: NH | `sevenEndsSixBest_gridHeir` | PROVED; T2, inj, ab, R, `Grid3` |
| ends that rest: no `Departure` | `sevenEndsSixBest_noDeparture` | PROVED; `Diam p a b`, both ends rest |
| the example, its colours | `sevenEndsSixBestFour`, `sevenEndsSixBestCol` | DEFINED |
| the two facts; the state with them; on the circle; `2` at its first place; after epoch 2; after epoch 3 | `SevenEndsSixBestClear`; `SevenEndsSixBestInv`; `SevenEndsSixBestOn`; `SevenEndsSixBestFirst`; `SevenEndsSixBestTwo`; `SevenEndsSixBestThree` | DEFINED |
| C stays in one round | `sevenEndsSixBest_clear` | PROVED; the numbers, X, inj, a `Pair`, S, C, `3` did a round of `step5`, and the facts on places and moves written in the statement |
| the starts have C; a round before an end has moved keeps C; C up to the first full circle | `sevenEndsSixBest_start`; `_fst`; `_states` | PROVED; `SixGoalEndsThreeInv`; `SevenEndsOthersFst`, C, X, T2, S, a round; X, T2, St, F, no full circle before |
| `4` moves when active | `sevenEndsSixBest_four` | PROVED; Snd, C, X, S, `4` active and not on the circle |
| `2` moves when active | `sevenEndsSixBest_two` | PROVED; Snd, C, X, S, `2` active and not on the circle; if at its first place, `3` is not between it and the right end |
| `3` moves when active | `sevenEndsSixBest_three` | PROVED; Snd, C, X, S, `3` active and not on the circle; the left end at column `0` or `4` on the circle |
| `5` moves when active | `sevenEndsSixBest_five` | PROVED; Snd, X, S, `5` active and not on the circle, `2` and `4` on it, `3` not between `5` and the left end |
| who rests has a legal view, and the left end has moved | `sevenEndsSixBest_rest` | PROVED; Snd, X, S, one of `2`, `3`, `4`, active, not on the circle, sees both ends, rests |
| `2` and `4` have no legal view; different rooms on the first circle | `sevenEndsSixBest_noLegal`; `_rooms` | PROVED; Snd, the left end at most at `-3W`, places on the first circle (`_noLegal`: not on the circle, deeper than `2M`; `_rooms`: different columns, a legal view) |
| nobody of the first circle, and not `3` high up, hides an end from a robot of the first circle | `sevenEndsSixBest_noArc`; `_noHigh` | PROVED; Snd, the robots not on the circle, their places as written; `_noHigh`: C |
| places and columns | `sevenEndsSixBest_in`, `_on`, `_cols`, `_arc`, `_kinds` | PROVED; Snd and the place written in the statement |
| what a round does, and what a move of `3` avoids | `sevenEndsSixBest_round` | PROVED; Inv, X, T2, S, nC, a round |
| who is on the circle rests; who moves lands | `sevenEndsSixBest_keep`; `_land` | PROVED; Inv, X, T2, S, nC, a round, no end; `_land`: it moves, and is not `3` in the column of `4` |
| the goals of the epochs, one robot each, and that they stay | `sevenEndsSixBest_goal4`, `_goalHide`, `_goalFirst`, `_goal2`, `_goal3`, `_last3`, `_last5`; `_keepTwo`, `_keepThree` | PROVED; Inv, X, T2, S, nC, a round, and: the goal holds before or the robot is active (`_goal2`: also `SevenEndsSixBestTwo`; `_goal3`: also `4` on the circle; `_last3`, `_last5`: also `SevenEndsSixBestThree`) |
| an epoch gives a robot its goal | `sevenEndsSixBest_epoch` | PROVED; the invariant at the start of the epoch, and one round keeps it and gives or keeps the goal |

## What is not covered

* **Item (1)**: that four epochs are best possible, or that three or fewer are not enough: OPEN.  No run is given that needs any number of epochs.
* **Item (2)**: how often an end goes in if the robots `0` and `1` have two colours: OPEN; `sevenEndsReturn_occurs` shows that it happens.  For ends of one colour and a start with a robot on a heir place no bound on the number is proved either.
* **Item (3)**: ends of one colour and a robot on a heir place: only the round in which all robots are active is treated.
* The bounds `606`, and `n`, `99 n + 8`, `2 n + 4`, `22` of `SevenEndsReturn`, are not claimed to be best possible.  The better value for `22` that follows is not stated.
* Before the first full circle: other starts than those of `SixGoalEndsThree`, and other numbers of robots.  That the changed program reaches a full circle from every start is OPEN, so Theorem 1 for the changed program is OPEN.
* `sevenEndsSixBest_done` for schedules with an empty round before `T` (NE excludes them).
* `FiveCircleFlagGoal` from every start for `step5` with `n ≥ 6`, and the other open points of `SevenEndsRule` (`Widenings5` for the changed program, the failure of the rule "wait", whether `4` in `sevenEndsRule_six` is best possible) are not touched.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23) and the stages of its proof (pp. 17-23): Lemma 3 (pp. 18-19), Lemma 4 (p. 20), Lemma 5 (p. 21), Lemma 6 (p. 22); p. 3 for the frames; arXiv 2510.22434.  The programs, the starts, the states and the counts are ours.
Library: `SevenEndsWindow` (`_states`, `_noDeparture`, `SevenEndsWindowSnd`, `_arcs`, `_line`), `SevenEndsOthers` (`.does`, `.kinds`, `.blind`, `_slope`, `_ray`), `SevenEndsReturn` (`_separated`, `_opens`, `_same`, and the pattern of `_next`), `FiveQuiet` (`fiveQuiet_move`), `FiveHidden`
(`fiveHidden_inward`), `SixGoalEndsExit` (`sixGoalEndsExit_legal`), `FiveLemma5` (`kp_step`, `led_round`), `ThreeGrid` (`ends_stay`, `pack_next3`, `leave_round3`), `ThreeInside` (`Phase.step`), `FiveUnled` (`Base.next`).
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SevenEndsSixBest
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

noncomputable section

open Classical

variable {m : ℕ} {M Y W X d : ℝ} {p q : Config 6} {col : Fin 6 → Fin m} {χ : Choice} {τ : Set (Fin 6)} {s : Fin 6 → ℝ} {j u l e z : Fin 6}

/-! ## Two more facts on the place of `3` -/

/-- **What is added to the states**: while `2` is at its first place `(1, -M)`, robot `3` is not on the line through `(0, 0)`, `2` and the first place of `5`; and `3` is to the right of column `1` while the left end is at column `0`. -/
structure SevenEndsSixBestClear (M : ℝ) (p : Config 6) : Prop where
  line : p 2 0 = 1 → p 2 1 = -M → p 3 1 ≠ -(M * p 3 0)
  col : p 0 0 = 0 → 1 < p 3 0

/-- One round keeps this, before and after an end has moved. -/
theorem sevenEndsSixBest_clear (N : SevenEndsOthersNum M Y W X d) (hχ : Chooser χ) (inj : Function.Injective p) (H : Pair (-1) p 0 1) (hs : ∀ i, s i = 1 ∨ s i = -1) (a1 : p 0 1 = 0)
    (ha : p 0 0 = 0 ∨ ¬ (p 2 0 = 1 ∧ p 2 1 = -M)) (hb : W ≤ p 1 0) (o23 : p 2 0 < p 3 0) (o35 : p 3 0 < p 5 0) (x3 : p 3 0 < 13 / 2) (C : SevenEndsSixBestClear M p) (hq : q 3 = step5 χ 6 m col τ s p 3)
    (h3 : q 3 ≠ p 3 → ¬ OnCirc (p 0) (p 1) (p 3) ∧ (SeesOpaque p 3 0 ∨ SeesOpaque p 3 1) ∧ (p 0 0 = 0 → (∃ v, W ≤ v ∧ q 3 1 ^ 2 = q 3 0 * (v - q 3 0) ∧ q 3 0 < 13 / 2) ∨ p 4 0 = p 3 0))
    (h2 : q 2 0 = 1 → q 2 1 = -M → p 2 0 = 1 ∧ p 2 1 = -M) (e0 : q 0 0 = 0 → p 0 0 = 0) : SevenEndsSixBestClear M q := by
  obtain ⟨B, -, -, -⟩ := N.big
  by_cases hm : q 3 = p 3
  · exact ⟨fun h h' => by rw [hm]; exact C.line (h2 h h').1 (h2 h h').2, fun h => by rw [hm]; exact C.col (e0 h)⟩
  obtain ⟨hC, so, land⟩ := h3 hm
  have hm' : step5 χ 6 m col τ s p 3 ≠ p 3 := by rw [← hq]; exact hm
  obtain ⟨sa, sb, F⟩ := fiveQuiet_move hχ inj H hs (j := 3) (by decide) (by decide) so (fun h => absurd h hC) hm'
  have right : p 0 0 = 0 → 1 < q 3 0 := fun a0 => by
    have := (fiveHidden_inward hχ inj H hs (y := 3) (by decide) sa hC hm').1 (by rw [a0]; linarith)
    rw [← hq] at this
    linarith [C.col a0]
  refine ⟨fun h h' k => ?_, fun h => right (e0 h)⟩
  obtain ⟨c0, c1⟩ := h2 h h'
  have a0 := ha.resolve_right (not_not.2 ⟨c0, c1⟩)
  have r := right a0
  rcases land a0 with ⟨v, hv, hy, x6⟩ | c4
  · exact sevenEndsOthers_slope N (by linarith) x6 hv hy k
  have s2 : SeesOpaque p 3 2 := by
    by_contra hn
    obtain ⟨l, hl, l3, l2, ⟨t, t0, t1, g0, -⟩, -⟩ := fiveQuiet_hider inj H (Or.inl (fiveQuiet_low H (j := 3) (by decide))) hn
    obtain ⟨l0, l1⟩ := fiveQuiet_inner.1 hl
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · exact l0 rfl
    · exact l1 rfl
    · exact l2 rfl
    · exact l3 rfl
    · nlinarith
    · nlinarith
  have := F.off 0 2 (by decide) (by decide) (by decide) sa s2
  rw [← hq] at this
  refine this ?_
  unfold turn
  rw [a0, a1, c0, c1, k]; ring

/-! ## Who moves, after an end has moved -/

/-- Robot `j` is on the circle over the ends `0` and `1`. -/
def SevenEndsSixBestOn (p : Config 6) (j : Fin 6) : Prop := OnCirc (p 0) (p 1) (p j)

/-- The state after an end has moved, with the two facts. -/
def SevenEndsSixBestInv (M Y W X d : ℝ) (p : Config 6) : Prop := SevenEndsWindowSnd M Y W X d p ∧ SevenEndsSixBestClear M p

section Moves

variable (S : SevenEndsWindowSnd M Y W X d p)
include S

theorem sevenEndsSixBest_in (h : ¬ SevenEndsSixBestOn p j) : 0 < fiveAfterBothIn (-1) p 0 1 (p j) := lt_of_le_of_ne (S.pos j) fun k => h ((S.on j).2 k.symm)

theorem sevenEndsSixBest_on (h : 0 < fiveAfterBothIn (-1) p 0 1 (p j)) : ¬ SevenEndsSixBestOn p j := fun k => h.ne' ((S.on j).1 k)

/-- The columns lie between the ends. -/
theorem sevenEndsSixBest_cols (h0 : j ≠ 0) (h1 : j ≠ 1) : p 0 0 < p j 0 ∧ p j 0 < p 1 0 := by
  have h := S.pair.strict h0 h1
  constructor <;> linarith [h.1, h.2]

/-- `2`, `3` or `4` on the first circle, strictly inside the new one: its column. -/
theorem sevenEndsSixBest_arc (hj : SevenEndsWindowThree j) (h : ¬ SevenEndsSixBestOn p j) (a : SevenEndsOthersArc W (p j)) (y : p j 1 < -(2 * M)) : 0 < p j 0 ∧ p j 0 < 10 / 3 := by
  have M7 := S.num.M7
  rcases hj with rfl | rfl | rfl
  · rcases S.two with k | k
    · constructor <;> linarith [k.1, k.2.1]
    · exact absurd k.1 h
  · rcases S.three with ⟨-, k | k⟩ | ⟨-, k | k | k⟩
    · linarith [k.2.2]
    · linarith [k.2]
    · linarith [k.2]
    · constructor <;> linarith [k.2.1, k.2.2]
    · exact absurd k.1.1 h
  · rcases S.four with k | k
    · constructor <;> linarith [k.2.1, k.2.2]
    · exact absurd k.1.1 h

/-- The places strictly inside of `2`, `3`, `4`. -/
theorem sevenEndsSixBest_kinds (hj : SevenEndsWindowThree j) (h : ¬ SevenEndsSixBestOn p j) :
    (SevenEndsOthersArc W (p j) ∧ p j 1 < -(2 * M)) ∨ (((j = 2 ∧ p 2 0 = 1 ∧ p 2 1 = -M) ∨ j = 3) ∧ -(M + 13 / 5) < p j 1) := by
  rcases S.kinds hj.ne.1 hj.ne.2.1 hj.ne.2.2 with k | k
  · exact absurd k.1.1 h
  · exact k.2.2.2

/-- Two robots of the first circle are not in line with an end. -/
theorem sevenEndsSixBest_noArc (hu : SevenEndsWindowThree u) (hl : SevenEndsWindowThree l) (iu : ¬ SevenEndsSixBestOn p u) (il : ¬ SevenEndsSixBestOn p l) (au : SevenEndsOthersArc W (p u)) (al : SevenEndsOthersArc W (p l))
    (yu : p u 1 < -(2 * M)) (yl : p l 1 < -(2 * M)) (he : e = 0 ∨ e = 1) (Bt : StageInside.Between p u l e) : False := by
  obtain ⟨B, -, -, -⟩ := S.num.big
  obtain ⟨u0, u1⟩ := sevenEndsSixBest_arc S hu iu au yu
  obtain ⟨l0, l1⟩ := sevenEndsSixBest_arc S hl il al yl
  obtain ⟨t, t0, t1, g0, g1⟩ := Bt
  have e1 : p e 1 = 0 := by rcases he with rfl | rfl; exacts [S.a1, S.b1]
  rw [e1] at g1
  obtain ⟨w1, w2, w3⟩ := S.wide
  have key : p e 0 ≤ -(3 * W) ∨ W ≤ p e 0 → False := fun hE => by
    refine sevenEndsWindow_line B hE (x := p u 0) (x' := p l 0) ?_ u0 u1 l0 l1 au al ?_
    · intro h
      have : t * (p e 0 - p u 0) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left t0.ne'
      rcases hE with h | h <;> linarith
    · rw [g0, g1]; ring
  rcases he with rfl | rfl
  · rcases w3 with a0 | a0
    · rw [a0] at g0
      have := sevenEndsOthers_ray u0 t1 au al g0 g1
      have := mul_right_cancel₀ (by linarith : W ≠ 0) this
      nlinarith
    · exact key (Or.inl a0)
  · exact key (Or.inr w2)

/-- `3` high up does not hide an end from a robot of the first circle. -/
theorem sevenEndsSixBest_noHigh (C : SevenEndsSixBestClear M p) (hu : SevenEndsWindowThree u) (iu : ¬ SevenEndsSixBestOn p u) (au : SevenEndsOthersArc W (p u))
    (yu : p u 1 < -(2 * M)) (yl : -(M + 13 / 5) < p 3 1) (he : e = 0 ∨ e = 1) (Bt : StageInside.Between p u 3 e) : False := by
  obtain ⟨B, B2, -, -⟩ := S.num.big
  have M7 := S.num.M7
  have W10 := S.num.W10
  obtain ⟨u0, u1⟩ := sevenEndsSixBest_arc S hu iu au yu
  obtain ⟨c1, c2, -⟩ := S.small (j := 3) (by decide) (by decide) (by decide)
  obtain ⟨t, t0, t1, g0, g1⟩ := Bt
  have e1 : p e 1 = 0 := by rcases he with rfl | rfl; exacts [S.a1, S.b1]
  rw [e1] at g1
  obtain ⟨w1, w2, w3⟩ := S.wide
  have key : p e 0 ≤ -(3 * W) ∨ W ≤ p e 0 → False := fun hE => by
    have ht : t < 1 / 40 := by
      by_contra h
      push Not at h
      rcases hE with h' | h' <;> nlinarith
    nlinarith
  rcases he with rfl | rfl
  · rcases w3 with a0 | a0
    · rw [a0] at g0
      have x3 := C.col a0
      unfold SevenEndsOthersArc at au
      have h1 : p u 0 * p 3 1 = p 3 0 * p u 1 := by rw [g0, g1]; ring
      have h2 : p u 0 * (p u 0 * p 3 1 ^ 2) = p u 0 * (p 3 0 ^ 2 * (W - p u 0)) := by
        linear_combination (p u 0 * p 3 1 + p 3 0 * p u 1) * h1 + p 3 0 ^ 2 * au
      have h3 := mul_left_cancel₀ u0.ne' h2
      have h4 : p 3 1 ^ 2 < (M + 13 / 5) ^ 2 := by
        have := S.low (j := 3) (by decide) (by decide)
        nlinarith
      have h5 : W - p u 0 ≤ p 3 0 ^ 2 * (W - p u 0) := le_mul_of_one_le_left (by linarith) (by nlinarith)
      have h6 : p u 0 * p 3 1 ^ 2 ≤ 10 / 3 * p 3 1 ^ 2 := mul_le_mul_of_nonneg_right u1.le (sq_nonneg _)
      nlinarith
    · exact key (Or.inl a0)
  · exact key (Or.inr w2)

/-- A robot strictly inside that is active, sees both ends and rests: the left end has moved, and the view is legal. -/
theorem sevenEndsSixBest_rest (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : z ∈ τ) (hz : SevenEndsWindowThree z) (iz : ¬ SevenEndsSixBestOn p z) (sa : SeesOpaque p z 0) (sb : SeesOpaque p z 1)
    (hr : step5 χ 6 m col τ s p z = p z) : p 0 0 ≤ -(3 * W) ∧ SevenEndsWindowSnd.Legal p z := by
  refine ⟨S.wide.2.2.resolve_left fun a0 => ?_, S.legal hχ hs hσ hz.mem (sevenEndsSixBest_in S iz) sa sb hr⟩
  have h := (sixGoalEndsExit_legal hχ S.inj S.pair hs hσ hz.mem sa sb (S.disc z hz.mem) iz hr).1
  obtain ⟨-, x2, -⟩ := S.small hz.ne.1 hz.ne.2.1 hz.ne.2.2
  obtain ⟨B, -, -, -⟩ := S.num.big
  rw [a0] at h
  push_cast at h
  linarith [S.wide.2.1]

/-- Robots of the first circle have different rooms in the new disc, if one of them has a legal view and the left end has moved. -/
theorem sevenEndsSixBest_rooms (ha : p 0 0 ≤ -(3 * W)) (L : SevenEndsWindowSnd.Legal p u) (ne : p u 0 ≠ p l 0) (au : SevenEndsOthersArc W (p u)) (al : SevenEndsOthersArc W (p l))
    (eq : fiveAfterBothIn (-1) p 0 1 (p l) = fiveAfterBothIn (-1) p 0 1 (p u)) : False := by
  obtain ⟨B, -, -, -⟩ := S.num.big
  have r := L.small
  rw [S.room, S.room, show p u 1 ^ 2 = _ from au, show p l 1 ^ 2 = _ from al] at eq
  rw [S.room, show p u 1 ^ 2 = _ from au] at r
  exact sevenEndsWindow_arcs B ha ne eq.symm r

/-- **`2` and `4` on the first circle have no legal view**, if the left end has moved. -/
theorem sevenEndsSixBest_noLegal (ha : p 0 0 ≤ -(3 * W)) (h : (u = 2 ∧ l = 4) ∨ (u = 4 ∧ l = 2)) (iu : ¬ SevenEndsSixBestOn p u) (au : SevenEndsOthersArc W (p u)) (yu : p u 1 < -(2 * M)) :
    ¬ SevenEndsWindowSnd.Legal p u := fun L => by
  obtain ⟨B, -, -, -⟩ := S.num.big
  have M7 := S.num.M7
  have hu : SevenEndsWindowThree u := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [Or.inl rfl, Or.inr (Or.inr rfl)]
  have hl : SevenEndsWindowThree l := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [Or.inr (Or.inr rfl), Or.inl rfl]
  have l3 : l ≠ 3 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have ul : u ≠ l := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have ne : p u 0 ≠ p l 0 := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [S.o24.ne, S.o24.ne']
  have nf : ¬ (p 2 0 = 1 ∧ p 2 1 = -M) := S.left.resolve_left (by linarith)
  have Fu := sevenEndsSixBest_in S iu
  have ar : ¬ SevenEndsSixBestOn p l → SevenEndsOthersArc W (p l) ∧ p l 1 < -(2 * M) := fun il => (sevenEndsSixBest_kinds S hl il).resolve_right fun k => k.1.elim (fun k => nf k.2) l3
  by_cases sl : SeesOpaque p u l
  · have Fl : 0 < fiveAfterBothIn (-1) p 0 1 (p l) := by
      obtain ⟨k, -, -, h'⟩ := L
      exact (h' l hl.mem ul.symm sl).1
    exact sevenEndsSixBest_rooms S ha L ne au (ar (sevenEndsSixBest_on S Fl)).1 (S.equal L Fu hu hl ul.symm sl)
  obtain ⟨w, hw, wu, wl, Fw, Bt, sw⟩ := S.hide hu hl ul sl
  obtain rfl : w = 3 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with rfl | rfl | rfl <;> first | rfl | exact absurd rfl wu | exact absurd rfl wl
  have yl : p l 1 < -(2 * M) := by
    rcases S.kinds hl.ne.1 hl.ne.2.1 hl.ne.2.2 with k | k
    · exact k.2
    · exact (ar k.1).2
  obtain ⟨t, t0, t1, g0, g1⟩ := Bt
  rcases sevenEndsSixBest_kinds S hw (sevenEndsSixBest_on S Fw) with k | k
  · refine sevenEndsSixBest_rooms S ha L (fun h => ?_) au k.1 (S.equal L Fu hu hw wu sw)
    have : t * (p l 0 - p u 0) = 0 := by linarith
    exact ne (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left t0.ne')).symm
  · nlinarith [k.2]

/-- **`4` strictly inside moves whenever it is active.** -/
theorem sevenEndsSixBest_four (C : SevenEndsSixBestClear M p) (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : (4 : Fin 6) ∈ τ) (i4 : ¬ SevenEndsSixBestOn p 4) : step5 χ 6 m col τ s p 4 ≠ p 4 := fun hr => by
  have T4 : SevenEndsWindowThree (4 : Fin 6) := Or.inr (Or.inr rfl)
  have F := sevenEndsSixBest_in S i4
  obtain ⟨a4, y4⟩ := (sevenEndsSixBest_kinds S T4 i4).resolve_right fun k => by rcases k.1 with h | h; exacts [absurd h.1 (by decide), absurd h (by decide)]
  obtain ⟨c1, c2⟩ := sevenEndsSixBest_arc S T4 i4 a4 y4
  have see : ∀ e : Fin 6, (e = 0 ∨ e = 1) → SeesOpaque p 4 e := fun e he => by
    by_contra h
    obtain ⟨l, hl, l4, Fl, up, Bt⟩ := S.hideEnd he T4 F h
    have il := sevenEndsSixBest_on S Fl
    rcases sevenEndsSixBest_kinds S hl il with k | ⟨⟨rfl, k0, k1⟩ | rfl, k⟩
    · exact sevenEndsSixBest_noArc S T4 hl i4 il a4 k.1 y4 k.2 he Bt
    · obtain ⟨t, t0, t1, g0, g1⟩ := Bt
      rcases he with rfl | rfl
      · have a0 := S.left.resolve_right (not_not.2 ⟨k0, k1⟩)
        rw [k0, a0] at g0
        rw [k1, S.a1] at g1
        refine sevenEndsOthers_slope S.num c1 (by linarith) le_rfl a4 ?_
        have : (1 - t) * (p 4 1 + M * p 4 0) = 0 := by linear_combination -g1 - M * g0
        linarith [(mul_eq_zero.1 this).resolve_left (sub_pos.2 t1).ne']
      · have := (sevenEndsSixBest_cols S (j := 4) (by decide) (by decide)).2
        have := S.o24
        nlinarith
    · exact sevenEndsSixBest_noHigh S C T4 i4 a4 y4 k he Bt
  obtain ⟨ha, L⟩ := sevenEndsSixBest_rest S hχ hs hσ T4 i4 (see 0 (Or.inl rfl)) (see 1 (Or.inr rfl)) hr
  exact sevenEndsSixBest_noLegal S ha (Or.inr ⟨rfl, rfl⟩) i4 a4 y4 L

/-- **`2` strictly inside moves whenever it is active**, unless it is at its first place and `3` hides the right end from it. -/
theorem sevenEndsSixBest_two (C : SevenEndsSixBestClear M p) (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : (2 : Fin 6) ∈ τ) (i2 : ¬ SevenEndsSixBestOn p 2) (nb : p 2 0 = 1 → p 2 1 = -M → ¬ StageInside.Between p 2 3 1) :
    step5 χ 6 m col τ s p 2 ≠ p 2 := fun hr => by
  have T2 : SevenEndsWindowThree (2 : Fin 6) := Or.inl rfl
  have M7 := S.num.M7
  have F := sevenEndsSixBest_in S i2
  have K := (sevenEndsSixBest_kinds S T2 i2).imp id fun k => k.1.resolve_right (by decide)
  have sa : SeesOpaque p 2 0 := by
    by_contra h
    obtain ⟨l, hl, l2, -, -, t, t0, t1, g0, -⟩ := S.hideEnd (Or.inl rfl) T2 F h
    have := (sevenEndsSixBest_cols S (j := 2) (by decide) (by decide)).1
    have o1 := S.o23
    have o2 := S.o24
    rcases hl with rfl | rfl | rfl
    · exact l2 rfl
    · nlinarith
    · nlinarith
  have sb : SeesOpaque p 2 1 := by
    by_contra h
    obtain ⟨l, hl, l2, Fl, up, Bt⟩ := S.hideEnd (Or.inr rfl) T2 F h
    have il := sevenEndsSixBest_on S Fl
    rcases K with K | K
    · rcases sevenEndsSixBest_kinds S hl il with k | ⟨k | rfl, k'⟩
      · exact sevenEndsSixBest_noArc S T2 hl i2 il K.1 k.1 K.2 k.2 (Or.inr rfl) Bt
      · exact l2 k.1
      · exact sevenEndsSixBest_noHigh S C T2 i2 K.1 K.2 k' (Or.inr rfl) Bt
    · rcases sevenEndsSixBest_kinds S hl il with k | ⟨k | rfl, -⟩
      · linarith [k.2, K.2.2]
      · exact l2 k.1
      · exact nb K.2.1 K.2.2 Bt
  obtain ⟨ha, L⟩ := sevenEndsSixBest_rest S hχ hs hσ T2 i2 sa sb hr
  have a2 := K.resolve_right fun k => S.left.resolve_left (by have := S.num.big.1; linarith) k.2
  exact sevenEndsSixBest_noLegal S ha (Or.inl ⟨rfl, rfl⟩) i2 a2.1 a2.2 L

/-- **`3` strictly inside moves whenever it is active**, if the left end has not moved or `4` is on the circle. -/
theorem sevenEndsSixBest_three (C : SevenEndsSixBestClear M p) (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : (3 : Fin 6) ∈ τ) (i3 : ¬ SevenEndsSixBestOn p 3) (h4 : p 0 0 = 0 ∨ SevenEndsSixBestOn p 4) :
    step5 χ 6 m col τ s p 3 ≠ p 3 := fun hr => by
  have T3 : SevenEndsWindowThree (3 : Fin 6) := Or.inr (Or.inl rfl)
  have M7 := S.num.M7
  have F := sevenEndsSixBest_in S i3
  have arc : ∀ e l : Fin 6, (e = 0 ∨ e = 1) → SevenEndsWindowThree l → ¬ SevenEndsSixBestOn p l → SevenEndsOthersArc W (p l) → p l 1 < -(2 * M) → p 3 1 < p l 1 → StageInside.Between p 3 l e → False := fun e l he hl il al yl up Bt => by
    rcases sevenEndsSixBest_kinds S T3 i3 with k | ⟨-, k⟩
    · exact sevenEndsSixBest_noArc S T3 hl i3 il k.1 al k.2 yl he Bt
    · linarith
  have sa : SeesOpaque p 3 0 := by
    by_contra h
    obtain ⟨l, hl, l3, Fl, up, Bt⟩ := S.hideEnd (Or.inl rfl) T3 F h
    have il := sevenEndsSixBest_on S Fl
    rcases sevenEndsSixBest_kinds S hl il with k | ⟨⟨rfl, k0, k1⟩ | k, -⟩
    · exact arc 0 l (Or.inl rfl) hl il k.1 k.2 up Bt
    · obtain ⟨t, t0, t1, g0, g1⟩ := Bt
      rw [k0, S.left.resolve_right (not_not.2 ⟨k0, k1⟩)] at g0
      rw [k1, S.a1] at g1
      refine C.line k0 k1 ?_
      have : (1 - t) * (p 3 1 + M * p 3 0) = 0 := by linear_combination -g1 - M * g0
      linarith [(mul_eq_zero.1 this).resolve_left (sub_pos.2 t1).ne']
    · exact l3 k
  have sb : SeesOpaque p 3 1 := by
    by_contra h
    obtain ⟨l, hl, l3, Fl, up, Bt⟩ := S.hideEnd (Or.inr rfl) T3 F h
    have il := sevenEndsSixBest_on S Fl
    rcases sevenEndsSixBest_kinds S hl il with k | ⟨⟨rfl, -⟩ | k, -⟩
    · exact arc 1 l (Or.inr rfl) hl il k.1 k.2 up Bt
    · obtain ⟨t, t0, t1, g0, -⟩ := Bt
      have := (sevenEndsSixBest_cols S (j := 3) (by decide) (by decide)).2
      have := S.o23
      nlinarith
    · exact l3 k
  obtain ⟨ha, L⟩ := sevenEndsSixBest_rest S hχ hs hσ T3 i3 sa sb hr
  have o4 := h4.resolve_left (by have := S.num.big.1; linarith)
  have T4 : SevenEndsWindowThree (4 : Fin 6) := Or.inr (Or.inr rfl)
  by_cases s4 : SeesOpaque p 3 4
  · obtain ⟨k, -, -, h'⟩ := L
    exact sevenEndsSixBest_on S (h' 4 T4.mem (by decide) s4).1 o4
  · obtain ⟨l, hl, l3, l4, -, ⟨t, t0, t1, g0, -⟩, -⟩ := S.hide T3 T4 (by decide) s4
    have o1 := S.o23
    have o2 := S.o24
    rcases hl with rfl | rfl | rfl
    · nlinarith
    · exact l3 rfl
    · exact l4 rfl

/-- **`5` strictly inside moves whenever it is active**, if `2` and `4` are on the circle and `3` does not hide the left end from it. -/
theorem sevenEndsSixBest_five (hχ : Chooser χ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : (5 : Fin 6) ∈ τ) (i5 : ¬ SevenEndsSixBestOn p 5) (o2 : SevenEndsSixBestOn p 2) (o4 : SevenEndsSixBestOn p 4) (nb : ¬ StageInside.Between p 5 3 0) :
    step5 χ 6 m col τ s p 5 ≠ p 5 := fun hr => by
  have x3 := S.o35
  have x4 := S.o45
  have x24 := S.o24
  have hid : ∀ k, k ≠ 5 → ¬ SeesOpaque p 5 k → StageInside.Between p 5 3 k := fun k k5 h => by
    obtain ⟨l, hl, l5, lk, Bt, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair (j := 5) (by decide))) h
    have Fl := S.between k5.symm Bt
    obtain ⟨l0, l1⟩ := fiveQuiet_inner.1 hl
    rcases sevenEndsWindow_three l0 l1 l5 with rfl | rfl | rfl
    · exact absurd o2 (sevenEndsSixBest_on S Fl)
    · exact Bt
    · exact absurd o4 (sevenEndsSixBest_on S Fl)
  have sa : SeesOpaque p 5 0 := by
    by_contra h
    exact nb (hid 0 (by decide) h)
  have sb : SeesOpaque p 5 1 := by
    by_contra h
    obtain ⟨t, t0, t1, g0, -⟩ := hid 1 (by decide) h
    have := (sevenEndsSixBest_cols S (j := 5) (by decide) (by decide)).2
    nlinarith
  obtain ⟨k, -, -, L⟩ := S.legal hχ hs hσ (z := 5) (by decide) (sevenEndsSixBest_in S i5) sa sb hr
  have n2 : ¬ SeesOpaque p 5 2 := fun h => sevenEndsSixBest_on S (L 2 (by decide) (by decide) h).1 o2
  have n4 : ¬ SeesOpaque p 5 4 := fun h => sevenEndsSixBest_on S (L 4 (by decide) (by decide) h).1 o4
  obtain ⟨r, r0, r1, g0, g1⟩ := hid 2 (by decide) n2
  obtain ⟨t, t0, t1, h0, h1⟩ := hid 4 (by decide) n4
  have rt : r < t := by
    by_contra h
    push Not at h
    have e : r * (p 5 0 - p 2 0) = t * (p 5 0 - p 4 0) := by linarith
    have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ p 5 0 - p 4 0)
    have := mul_lt_mul_of_pos_left (by linarith : p 5 0 - p 4 0 < p 5 0 - p 2 0) r0
    linarith
  refine sevenEndsSixBest_on S (S.between (z := 5) (u := 2) (l := 4) (by decide) ⟨r / t, by positivity, (div_lt_one t0).2 rt, ?_, ?_⟩) o4
  · field_simp; linarith
  · field_simp; linarith

end Moves

/-! ## One round -/

/-- `2` is at its first place. -/
def SevenEndsSixBestFirst (M : ℝ) (p : Config 6) : Prop := p 2 0 = 1 ∧ p 2 1 = -M

/-- **One round before the first full circle**: the state and the two facts stay, the ends rest, a robot that moves goes from inside to the circle, or is `3` and leaves the column of `4`; then `3` hides neither the right end from `2` at its first place, nor the left end from `5`,
if `4` is on the circle. -/
theorem sevenEndsSixBest_round (I : SevenEndsSixBestInv M Y W X d p) (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (nC : ¬ Circle p) (hq : q = sevenEndsRuleStep χ 6 m col τ s p) :
    SevenEndsSixBestInv M Y W X d q ∧ q 0 = p 0 ∧ q 1 = p 1 ∧ q = step5 χ 6 m col τ s p ∧
      (∀ j ∈ fiveQuietInner (0 : Fin 6) 1, q j ≠ p j → ¬ SevenEndsSixBestOn p j ∧ (SevenEndsSixBestOn q j ∨ (j = 3 ∧ p 4 0 = p 3 0 ∧ q 3 0 ≠ p 3 0))) ∧
      (q 3 ≠ p 3 → ¬ SevenEndsSixBestOn q 3 → (SevenEndsSixBestFirst M q → ¬ StageInside.Between q 2 3 1) ∧ (SevenEndsSixBestOn p 4 → q 5 = p 5 → ¬ StageInside.Between q 5 3 0)) := by
  obtain ⟨S, C⟩ := I
  obtain ⟨S', D, e, -, -⟩ := S.next hχ tw hs nC hq
  obtain ⟨-, -, e0, e1, -⟩ := sevenEndsLandings_same hχ tw S.inj hs S.pair hq D S.disc
  have dd := fun j hj => (S.toSevenEndsOthersSnd.does (j := j) hχ hs nC hj (congrFun e j) e0 e1).2
  have moves : ∀ j ∈ fiveQuietInner (0 : Fin 6) 1, q j ≠ p j → ¬ SevenEndsSixBestOn p j ∧ (SevenEndsSixBestOn q j ∨ (j = 3 ∧ p 4 0 = p 3 0 ∧ q 3 0 ≠ p 3 0)) := fun j hj h => by
    rcases dd j hj with k | k | ⟨rfl, k1, k2, k3, -⟩
    · exact absurd k h
    · exact ⟨k.1, Or.inl k.2.2.2.1⟩
    · exact ⟨k2, Or.inr ⟨rfl, k1, k3⟩⟩
  have so : q 3 ≠ p 3 → SeesOpaque p 3 0 ∨ SeesOpaque p 3 1 := fun h => by
    by_contra h'
    exact h ((congrFun e 3).trans (S.blind hs (j := 3) (by decide) (not_or.1 h').1 (not_or.1 h').2))
  have stay2 : SevenEndsSixBestFirst M q → q 2 = p 2 := fun h => by
    by_contra h2
    have k := S'.onc.1 ((moves 2 (by decide) h2).2.resolve_right fun k => absurd k.1 (by decide))
    have := (S'.more (j := 2) (by decide) (by decide) (by decide)).2
    rw [h.2] at k
    nlinarith [S.num.M7]
  have C' : SevenEndsSixBestClear M q := by
    refine sevenEndsSixBest_clear S.num hχ S.inj S.pair hs S.a1 S.left S.wide.2.1 S.o23 S.o35 S.cols.1 C (congrFun e 3) (fun h => ⟨(moves 3 (by decide) h).1, so h, fun a0 => ?_⟩) (fun h h' => ?_) (fun h => by rw [← e0]; exact h)
    · rcases (moves 3 (by decide) h).2 with k | k
      · left
        have k := S'.onc.1 k
        rw [e0, a0, sub_zero] at k
        exact ⟨q 1 0, S'.wide.2.1, k, S'.cols.1⟩
      · exact Or.inr k.2.1
    · rw [← stay2 ⟨h, h'⟩]; exact ⟨h, h'⟩
  refine ⟨⟨S', C'⟩, e0, e1, e, moves, fun h n3 => ?_⟩
  obtain ⟨hC, k⟩ := moves 3 (by decide) h
  have c4 := (k.resolve_left n3).2.1
  have hm : step5 χ 6 m col τ s p 3 ≠ p 3 := by rw [← congrFun e 3]; exact h
  obtain ⟨sa, sb, G⟩ := fiveQuiet_move hχ S.inj S.pair hs (j := 3) (by decide) (by decide) (so h) (fun k => absurd k hC) hm
  have off := G.off
  rw [← congrFun e 3] at off
  have see : ∀ k : Fin 6, (k = 2 ∨ (k = 5 ∧ SevenEndsSixBestOn p 4)) → SeesOpaque p 3 k := fun k hk => by
    by_contra hn
    obtain ⟨l, hl, l3, lk, Bt, -⟩ := fiveQuiet_hider S.inj S.pair (Or.inl (fiveQuiet_low S.pair (j := 3) (by decide))) hn
    obtain ⟨l0, l1⟩ := fiveQuiet_inner.1 hl
    have k3 : (3 : Fin 6) ≠ k := by rcases hk with rfl | ⟨rfl, -⟩ <;> decide
    have Fl := S.between k3 Bt
    obtain ⟨t, t0, t1, g0, -⟩ := Bt
    have o1 := S.o23
    have o2 := S.o35
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl
    · exact l0 rfl
    · exact l1 rfl
    · rcases hk with rfl | ⟨rfl, -⟩
      · exact lk rfl
      · nlinarith
    · exact l3 rfl
    · rcases hk with rfl | ⟨rfl, k⟩
      · nlinarith
      · exact sevenEndsSixBest_on S Fl k
    · rcases hk with rfl | ⟨rfl, -⟩
      · nlinarith
      · exact lk rfl
  refine ⟨fun f => ?_, fun o4 e5 => ?_⟩
  · rintro ⟨t, -, -, g0, g1⟩
    have e2 := stay2 f
    refine off 2 1 (by decide) (by decide) (by decide) (see 2 (Or.inl rfl)) sb ?_
    rw [e2, e1] at g0 g1
    unfold turn
    rw [g0, g1]; ring
  · rintro ⟨t, -, -, g0, g1⟩
    refine off 5 0 (by decide) (by decide) (by decide) (see 5 (Or.inr ⟨rfl, o4⟩)) sa ?_
    rw [e5, e0] at g0 g1
    unfold turn
    rw [g0, g1]; ring

/-! ## The three epochs after the first one -/

/-- After the second epoch: `4` is on the circle; `2` too, or it is at its first place and `3` does not hide the right end from it. -/
def SevenEndsSixBestTwo (M : ℝ) (p : Config 6) : Prop :=
  SevenEndsSixBestOn p 4 ∧ (SevenEndsSixBestOn p 2 ∨ SevenEndsSixBestFirst M p) ∧ (SevenEndsSixBestFirst M p → ¬ StageInside.Between p 2 3 1)

/-- After the third epoch: `4` and `2` are on the circle; `3` too, or it is not in the column of `4` and does not hide the left end from `5`. -/
def SevenEndsSixBestThree (p : Config 6) : Prop :=
  SevenEndsSixBestOn p 4 ∧ SevenEndsSixBestOn p 2 ∧ (SevenEndsSixBestOn p 3 ∨ (p 3 0 ≠ p 4 0 ∧ (SevenEndsSixBestOn p 5 ∨ ¬ StageInside.Between p 5 3 0)))

/-- **An epoch gives a robot its goal**: if the goal `Q` stays, and a round in which robot `j` is active gives it, it holds after an epoch. -/
theorem sevenEndsSixBest_epoch {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {t u : ℕ} {Inv Q : Config 6 → Prop} (j : Fin 6) (h0 : Inv (c t)) (E : RoundEpoch σ t u)
    (step : ∀ r, t ≤ r → r < u → Inv (c r) → Inv (c (r + 1)) ∧ (Q (c r) ∨ j ∈ σ r → Q (c (r + 1)))) : Inv (c u) ∧ Q (c u) := by
  have inv : ∀ r, t ≤ r → r ≤ u → Inv (c r) := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => h0
    | succ r h ih => exact fun h' => (step r h (by omega) (ih (by omega))).1
  obtain ⟨r, tr, ru, hj⟩ := E.2 j
  have keep : ∀ r', r + 1 ≤ r' → r' ≤ u → Q (c r') := fun r' h => by
    induction r', h using Nat.le_induction with
    | base => exact fun _ => (step r tr ru (inv r tr ru.le)).2 (Or.inr hj)
    | succ r' h ih => exact fun h' => (step r' (by omega) (by omega) (inv r' (by omega) (by omega))).2 (Or.inl (ih (by omega)))
  exact ⟨inv u E.1 le_rfl, keep u (by omega) le_rfl⟩

section Goals

variable (I : SevenEndsSixBestInv M Y W X d p) (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (nC : ¬ Circle p) (hq : q = sevenEndsRuleStep χ 6 m col τ s p)
include I hχ tw hs nC hq

/-- Who is on the circle rests, and stays on it. -/
theorem sevenEndsSixBest_keep (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) (h : SevenEndsSixBestOn p j) : q j = p j ∧ SevenEndsSixBestOn q j := by
  obtain ⟨-, e0, e1, -, mv, -⟩ := sevenEndsSixBest_round I hχ tw hs nC hq
  have e : q j = p j := by_contra fun k => (mv j hj k).1 h
  refine ⟨e, ?_⟩
  unfold SevenEndsSixBestOn
  rw [e, e0, e1]; exact h

/-- Who moves and is not `3` in the column of `4` lands on the circle. -/
theorem sevenEndsSixBest_land (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) (h : step5 χ 6 m col τ s p j ≠ p j) (h3 : j = 3 → p 3 0 ≠ p 4 0) : SevenEndsSixBestOn q j := by
  obtain ⟨-, -, -, e, mv, -⟩ := sevenEndsSixBest_round I hχ tw hs nC hq
  exact (mv j hj (by rw [e]; exact h)).2.resolve_right fun k => h3 k.1 k.2.1.symm

/-- Goal of `4`. -/
theorem sevenEndsSixBest_goal4 (h : SevenEndsSixBestOn p 4 ∨ (4 : Fin 6) ∈ τ) : SevenEndsSixBestOn q 4 := by
  by_cases o : SevenEndsSixBestOn p 4
  · exact (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) o).2
  · exact sevenEndsSixBest_land I hχ tw hs nC hq (by decide) (sevenEndsSixBest_four I.1 I.2 hχ hs (h.resolve_left o) o) fun h => absurd h (by decide)

/-- Goal of `3` in the second epoch. -/
theorem sevenEndsSixBest_goalHide (h : (SevenEndsSixBestFirst M p → ¬ StageInside.Between p 2 3 1) ∨ (3 : Fin 6) ∈ τ) : SevenEndsSixBestFirst M q → ¬ StageInside.Between q 2 3 1 := fun f B => by
  obtain ⟨I', e0, e1, e, mv, av⟩ := sevenEndsSixBest_round I hχ tw hs nC hq
  have n3 : ¬ SevenEndsSixBestOn q 3 := sevenEndsSixBest_on I'.1 (I'.1.between (by decide) B)
  by_cases e3 : q 3 = p 3
  swap
  · exact (av e3 n3).1 f B
  have e2 : q 2 = p 2 := by
    by_contra h2
    have k := I'.1.onc.1 ((mv 2 (by decide) h2).2.resolve_right fun k => absurd k.1 (by decide))
    have := (I'.1.more (j := 2) (by decide) (by decide) (by decide)).2
    rw [f.2] at k
    nlinarith [I.1.num.M7]
  have fp : SevenEndsSixBestFirst M p := by unfold SevenEndsSixBestFirst at f ⊢; rwa [e2] at f
  rcases h with h | h
  · refine h fp ?_
    unfold StageInside.Between at B ⊢
    rwa [e1, e2, e3] at B
  · have o3 : ¬ SevenEndsSixBestOn p 3 := fun o => n3 (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) o).2
    refine sevenEndsSixBest_three (col := col) I.1 I.2 hχ hs h o3 (Or.inl (I.1.left.resolve_right (not_not.2 fp))) ?_
    rw [← e, e3]

/-- Goal of `2` in the second epoch: it is on the circle or at its first place. -/
theorem sevenEndsSixBest_goalFirst (h : (SevenEndsSixBestOn p 2 ∨ SevenEndsSixBestFirst M p) ∨ (2 : Fin 6) ∈ τ) : SevenEndsSixBestOn q 2 ∨ SevenEndsSixBestFirst M q := by
  obtain ⟨-, -, -, e, mv, -⟩ := sevenEndsSixBest_round I hχ tw hs nC hq
  by_cases o : SevenEndsSixBestOn p 2
  · exact Or.inl (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) o).2
  by_cases e2 : q 2 = p 2
  swap
  · exact Or.inl ((mv 2 (by decide) e2).2.resolve_right fun k => absurd k.1 (by decide))
  by_cases f : SevenEndsSixBestFirst M p
  · right; unfold SevenEndsSixBestFirst; rwa [e2]
  · exact absurd ((congrFun e 2).symm.trans e2) (sevenEndsSixBest_two I.1 I.2 hχ hs (h.resolve_left (not_or.2 ⟨o, f⟩)) o fun h h' => absurd ⟨h, h'⟩ f)

/-- `SevenEndsSixBestTwo` stays. -/
theorem sevenEndsSixBest_keepTwo (h : SevenEndsSixBestTwo M p) : SevenEndsSixBestTwo M q :=
  ⟨sevenEndsSixBest_goal4 I hχ tw hs nC hq (Or.inl h.1), sevenEndsSixBest_goalFirst I hχ tw hs nC hq (Or.inl h.2.1), sevenEndsSixBest_goalHide I hχ tw hs nC hq (Or.inl h.2.2)⟩

/-- Goal of `2` in the third epoch. -/
theorem sevenEndsSixBest_goal2 (h2 : SevenEndsSixBestTwo M p) (h : SevenEndsSixBestOn p 2 ∨ (2 : Fin 6) ∈ τ) : SevenEndsSixBestOn q 2 := by
  by_cases o : SevenEndsSixBestOn p 2
  · exact (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) o).2
  · exact sevenEndsSixBest_land I hχ tw hs nC hq (by decide) (sevenEndsSixBest_two I.1 I.2 hχ hs (h.resolve_left o) o fun h h' => h2.2.2 ⟨h, h'⟩) fun h => absurd h (by decide)

/-- Goal of `3` in the third epoch. -/
theorem sevenEndsSixBest_goal3 (o4 : SevenEndsSixBestOn p 4) (h : (SevenEndsSixBestOn p 3 ∨ (p 3 0 ≠ p 4 0 ∧ (SevenEndsSixBestOn p 5 ∨ ¬ StageInside.Between p 5 3 0))) ∨ (3 : Fin 6) ∈ τ) :
    SevenEndsSixBestOn q 3 ∨ (q 3 0 ≠ q 4 0 ∧ (SevenEndsSixBestOn q 5 ∨ ¬ StageInside.Between q 5 3 0)) := by
  obtain ⟨-, e0, -, e, mv, av⟩ := sevenEndsSixBest_round I hχ tw hs nC hq
  by_cases o : SevenEndsSixBestOn p 3
  · exact Or.inl (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) o).2
  by_cases n3 : SevenEndsSixBestOn q 3
  · exact Or.inl n3
  right
  have e4 := (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) o4).1
  have five : q 5 = p 5 ∨ SevenEndsSixBestOn q 5 := by
    by_cases e5 : q 5 = p 5
    · exact Or.inl e5
    · exact Or.inr ((mv 5 (by decide) e5).2.resolve_right fun k => absurd k.1 (by decide))
  by_cases e3 : q 3 = p 3
  · obtain ⟨h1, h2⟩ := (h.resolve_right fun k => sevenEndsSixBest_three I.1 I.2 hχ hs k o (Or.inr o4) (by rw [← e, e3])).resolve_left o
    refine ⟨by rw [e3, e4]; exact h1, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) h2).2
    · refine five.symm.imp id fun e5 => ?_
      unfold StageInside.Between at h2 ⊢
      rwa [e0, e3, e5]
  · have k := (mv 3 (by decide) e3).2.resolve_left n3
    exact ⟨by rw [e4, k.2.1]; exact k.2.2, five.symm.imp id fun e5 => (av e3 n3).2 o4 e5⟩

/-- `SevenEndsSixBestThree` stays. -/
theorem sevenEndsSixBest_keepThree (h : SevenEndsSixBestThree p) : SevenEndsSixBestThree q :=
  ⟨(sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) h.1).2, (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) h.2.1).2, sevenEndsSixBest_goal3 I hχ tw hs nC hq h.1 (Or.inl h.2.2)⟩

/-- Goal of `3` in the fourth epoch. -/
theorem sevenEndsSixBest_last3 (h3 : SevenEndsSixBestThree p) (h : SevenEndsSixBestOn p 3 ∨ (3 : Fin 6) ∈ τ) : SevenEndsSixBestOn q 3 := by
  by_cases o : SevenEndsSixBestOn p 3
  · exact (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) o).2
  · exact sevenEndsSixBest_land I hχ tw hs nC hq (by decide) (sevenEndsSixBest_three I.1 I.2 hχ hs (h.resolve_left o) o (Or.inr h3.1)) fun _ => (h3.2.2.resolve_left o).1

/-- Goal of `5` in the fourth epoch. -/
theorem sevenEndsSixBest_last5 (h3 : SevenEndsSixBestThree p) (h : SevenEndsSixBestOn p 5 ∨ (5 : Fin 6) ∈ τ) : SevenEndsSixBestOn q 5 := by
  by_cases o : SevenEndsSixBestOn p 5
  · exact (sevenEndsSixBest_keep I hχ tw hs nC hq (by decide) o).2
  refine sevenEndsSixBest_land I hχ tw hs nC hq (by decide) (sevenEndsSixBest_five I.1 hχ hs (h.resolve_left o) o h3.2.1 h3.1 fun B => ?_) fun h => absurd h (by decide)
  rcases h3.2.2 with k | ⟨-, k⟩
  · exact sevenEndsSixBest_on I.1 (I.1.between (by decide) B) k
  · exact k.resolve_left o B

end Goals

/-! ## Runs -/

section Run

variable {X : ℝ} {k : ℕ} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {T : ℕ}

/-- The starts have the two facts. -/
theorem sevenEndsSixBest_start (I : SixGoalEndsThreeInv M Y k W X) : SevenEndsSixBestClear M (sixGoalEndsThreeA M Y W X) := by
  obtain ⟨-, h2, -⟩ := sixGoalEndsThree_depthThree I.M7 I.X1 I.X2 (by linarith [I.next, I.big] : 4 < sixGoalEndsThreeW M Y W)
  obtain ⟨-, -, -, ⟨l0, l1⟩, -, -⟩ := sixGoalEndsThree_cfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  have X1 := I.X1
  have M7 := I.M7
  unfold sixGoalEndsThreeA
  refine ⟨fun _ _ => ?_, fun _ => by rw [l0]; exact X1⟩
  rw [l0, l1]
  intro h
  nlinarith

/-- One round before an end has moved keeps the two facts. -/
theorem sevenEndsSixBest_fst (S : SevenEndsOthersFst M Y W X d p) (C : SevenEndsSixBestClear M p) (hχ : Chooser χ) (tw : Twice col) (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = sevenEndsRuleStep χ 6 m col τ s p) :
    SevenEndsSixBestClear M q := by
  have D := SevenEndsWindowFst.stays S hχ hs hq
  obtain ⟨-, -, -, -, -, inner, -⟩ := sevenEndsRule_round hχ tw S.inj hs S.pair hq D
  obtain ⟨a0, a1, b0, b1⟩ := S.ab
  have M7 := S.num.M7
  have d3 := S.does (j := 3) hχ hs (by decide) (inner 3 (by decide))
  have d2 := (S.does (j := 2) hχ hs (by decide) (inner 2 (by decide))).2
  have x3 := (S.toSevenEndsOthersMid.cols S.num).2.1
  have x3' := (S.toSevenEndsOthersMid.small S.num (j := 3) (by decide) (by decide) (by decide)).1
  refine sevenEndsSixBest_clear S.num hχ S.inj S.pair hs a1 (Or.inl a0) b0.ge S.o23 (by rw [S.e5.1]; linarith [S.num.Y10]) (by linarith) C (inner 3 (by decide)) (fun h => ?_) (fun h h' => ?_) fun _ => a0
  · rcases d3.2 with k | k | k
    · exact absurd k h
    · refine ⟨fun o => absurd (k.2.2.2.2.1 ((S.onc _).1 o)).1 (by decide), S.sees (by decide), fun _ => Or.inl ⟨W, le_rfl, k.2.2.1, ?_⟩⟩
      have h0 := d3.1 0 (by rw [a0]; linarith)
      rw [a0, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < p 3 0)] at h0
      linarith [le_abs_self (q 3 0 - p 3 0)]
    · exact ⟨fun o => k.2.2.1 ((S.onc _).1 o), S.sees (by decide), fun _ => Or.inr k.2.1⟩
  · rcases d2 with k | k | k
    · rw [← k]; exact ⟨h, h'⟩
    · exfalso
      have := k.2.2.1
      unfold SevenEndsOthersArc at this
      rw [h, h'] at this
      nlinarith [S.num.W10]
    · exact absurd k.1 (by decide)

/-- The states of a run up to its first full circle, with the two facts. -/
theorem sevenEndsSixBest_states (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T) :
    ∀ r, r ≤ T → (∀ r', r' < r → ¬ Circle (c r')) → SevenEndsSixBestClear M (c r) := by
  intro r
  induction r with
  | zero => exact fun _ _ => by rw [c0]; exact sevenEndsSixBest_start I
  | succ r ih =>
    intro hT nC
    have C := ih (by omega) fun r' h => nC r' (by omega)
    obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
    rcases sevenEndsWindow_states hχ tw (by rw [c0]; exact sevenEndsOthers_start I) F r (by omega) fun r' h => nC r' (by omega) with G | G
    · exact sevenEndsSixBest_fst G C hχ tw hs e
    · exact (sevenEndsSixBest_round ⟨G, C⟩ hχ tw hs (nC r (by omega)) e).1.2

/-- **Three epochs after an end has moved there has been a full circle.** -/
theorem sevenEndsSixBest_three_epochs {t : ℕ} (hχ : Chooser χ) (tw : Twice col) (F : SevenEndsRuleFollows χ col σ c 0 T) (I : SevenEndsSixBestInv M Y W X d (c t)) (E : EpochsBetween σ 3 t T) : ∃ r, r ≤ T ∧ Circle (c r) := by
  by_contra no
  push Not at no
  obtain ⟨u, E1, v, E2, w, E3, wT⟩ := E
  have wT : w ≤ T := wT
  have uv := E2.1
  have vw := E3.1
  obtain ⟨I1, -, h4, h2, h3⟩ : SevenEndsSixBestInv M Y W X d (c u) ∧ True ∧ SevenEndsSixBestTwo M (c u) := by
    have go := fun (j : Fin 6) (Q : Config 6 → Prop) (hQ : ∀ {p q : Config 6} {τ : Set (Fin 6)} {s : Fin 6 → ℝ}, SevenEndsSixBestInv M Y W X d p → (∀ i, s i = 1 ∨ s i = -1) → ¬ Circle p → q = sevenEndsRuleStep χ 6 m col τ s p → (Q p ∨ j ∈ τ) → Q q) =>
      sevenEndsSixBest_epoch (Inv := SevenEndsSixBestInv M Y W X d) (Q := Q) j I E1 fun r _ ru I => by
        obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
        have nC := no r (by omega)
        exact ⟨(sevenEndsSixBest_round I hχ tw hs nC e).1, hQ I hs nC e⟩
    exact ⟨(go 4 _ fun I hs nC e => sevenEndsSixBest_goal4 I hχ tw hs nC e).1, trivial, (go 4 _ fun I hs nC e => sevenEndsSixBest_goal4 I hχ tw hs nC e).2,
      (go 2 (fun p => SevenEndsSixBestOn p 2 ∨ SevenEndsSixBestFirst M p) fun I hs nC e => sevenEndsSixBest_goalFirst I hχ tw hs nC e).2,
      (go 3 (fun p => SevenEndsSixBestFirst M p → ¬ StageInside.Between p 2 3 1) fun I hs nC e => sevenEndsSixBest_goalHide I hχ tw hs nC e).2⟩
  obtain ⟨I2, h3⟩ : SevenEndsSixBestInv M Y W X d (c v) ∧ SevenEndsSixBestThree (c v) := by
    have go := fun (j : Fin 6) (Q : Config 6 → Prop) (hQ : ∀ {p q : Config 6} {τ : Set (Fin 6)} {s : Fin 6 → ℝ}, SevenEndsSixBestInv M Y W X d p → SevenEndsSixBestTwo M p → (∀ i, s i = 1 ∨ s i = -1) → ¬ Circle p →
        q = sevenEndsRuleStep χ 6 m col τ s p → (Q p ∨ j ∈ τ) → Q q) =>
      sevenEndsSixBest_epoch (Inv := fun p => SevenEndsSixBestInv M Y W X d p ∧ SevenEndsSixBestTwo M p) (Q := Q) j ⟨I1, h4, h2, h3⟩ E2 fun r _ ru I => by
        obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
        have nC := no r (by omega)
        exact ⟨⟨(sevenEndsSixBest_round I.1 hχ tw hs nC e).1, sevenEndsSixBest_keepTwo I.1 hχ tw hs nC e I.2⟩, hQ I.1 I.2 hs nC e⟩
    have g2 := go 2 (fun p => SevenEndsSixBestOn p 2) fun I J hs nC e => sevenEndsSixBest_goal2 I hχ tw hs nC e J
    exact ⟨g2.1.1, g2.1.2.1, g2.2, (go 3 (fun p => SevenEndsSixBestOn p 3 ∨ (p 3 0 ≠ p 4 0 ∧ (SevenEndsSixBestOn p 5 ∨ ¬ StageInside.Between p 5 3 0))) fun I J hs nC e => sevenEndsSixBest_goal3 I hχ tw hs nC e J.1).2⟩
  have go := fun (j : Fin 6) (Q : Config 6 → Prop) (hQ : ∀ {p q : Config 6} {τ : Set (Fin 6)} {s : Fin 6 → ℝ}, SevenEndsSixBestInv M Y W X d p → SevenEndsSixBestThree p → (∀ i, s i = 1 ∨ s i = -1) → ¬ Circle p →
      q = sevenEndsRuleStep χ 6 m col τ s p → (Q p ∨ j ∈ τ) → Q q) =>
    sevenEndsSixBest_epoch (Inv := fun p => SevenEndsSixBestInv M Y W X d p ∧ SevenEndsSixBestThree p) (Q := Q) j ⟨I2, h3⟩ E3 fun r _ ru I => by
      obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
      have nC := no r (by omega)
      exact ⟨⟨(sevenEndsSixBest_round I.1 hχ tw hs nC e).1, sevenEndsSixBest_keepThree I.1 hχ tw hs nC e I.2⟩, hQ I.1 I.2 hs nC e⟩
  have g3 := go 3 (fun p => SevenEndsSixBestOn p 3) fun I J hs nC e => sevenEndsSixBest_last3 I hχ tw hs nC e J
  have g5 := go 5 (fun p => SevenEndsSixBestOn p 5) fun I J hs nC e => sevenEndsSixBest_last5 I hχ tw hs nC e J
  have S := g3.1.1.1
  refine no w wT (fiveDepartureCount_circle S.pair fun j h0 h1 => (S.on j).1 ?_)
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [absurd rfl h0, absurd rfl h1, g3.1.2.2.1, g3.2, g3.1.2.1, g5.2]

/-- **Item (1): a full circle within FOUR epochs**, so the six of `sevenEndsWindow_reach` are not best possible: the same hypotheses with four epochs, the same conclusions. -/
theorem sevenEndsSixBest_reach (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T) (E : EpochsBetween σ 4 0 T) :
    ∃ r, r ≤ T ∧ Circle (c r) ∧ (∀ r', r' < r → ¬ Circle (c r')) ∧ SevenEndsWindowSnd M Y W X √(X * (W - X)) (c r) ∧ ∀ r', r' < r → ¬ Departure (c r') (c (r' + 1)) := by
  have S0 : SevenEndsOthersFst M Y W X √(X * (W - X)) (c 0) := by rw [c0]; exact sevenEndsOthers_start I
  have ex : ∃ r, r ≤ T ∧ Circle (c r) := by
    by_contra no
    push Not at no
    obtain ⟨u, E1, E⟩ := E
    have uT := E.le
    obtain ⟨r, -, ru, h1⟩ := E1.2 1
    have st := fun r (h : r ≤ T) => sevenEndsWindow_states hχ tw S0 F r h fun r' h' => no r' (by omega)
    have keep : ∀ r', r + 1 ≤ r' → r' ≤ u → SevenEndsWindowSnd M Y W X √(X * (W - X)) (c r') := fun r' h' => by
      induction r', h' using Nat.le_induction with
      | base =>
        intro _
        obtain ⟨s, hs, e⟩ := F r (Nat.zero_le _) (by omega)
        rcases st r (by omega) with G | G
        · exact (SevenEndsWindowFst.next G hχ tw hs e).2 h1
        · exact (G.next hχ tw hs (no r (by omega)) e).1
      | succ r' h' ih =>
        intro hr
        obtain ⟨s, hs, e⟩ := F r' (Nat.zero_le _) (by omega)
        exact ((ih (by omega)).next hχ tw hs (no r' (by omega)) e).1
    obtain ⟨r, rT, h⟩ := sevenEndsSixBest_three_epochs hχ tw F ⟨keep u (by omega) le_rfl, sevenEndsSixBest_states hχ tw I c0 F u uT fun r' h' => no r' (by omega)⟩ E
    exact no r rT h
  have hC := Nat.find_spec ex
  have hm : ∀ r', r' < Nat.find ex → ¬ Circle (c r') := fun r' h h' => Nat.find_min ex h ⟨by omega, h'⟩
  refine ⟨Nat.find ex, hC.1, hC.2, hm, ?_, fun r' h => sevenEndsWindow_noDeparture hχ tw I c0 F r' (by omega) fun r'' h' => hm r'' (by omega)⟩
  exact (sevenEndsWindow_states hχ tw S0 F _ hC.1 hm).resolve_left fun G => SevenEndsWindowFst.noCircle G hC.2

/-- **The changed program separates from these starts within `606 = 4 + 602` epochs** (`608` in `sevenEndsReturn_six`). -/
theorem sevenEndsSixBest_done (hχ : Chooser χ) (tw : Twice col) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (hσ : ∀ r, r < T → (σ r).Nonempty)
    (F : SevenEndsRuleFollows χ col σ c 0 T) (E : EpochsBetween σ 606 0 T) : ∃ r, r ≤ T ∧ Done (sevenEndsRuleStep χ) 6 m col (c r) ∧ ∀ w, r ≤ w → w ≤ T → c w = c r := by
  obtain ⟨v, E1, E2⟩ := epochsBetween_split (a := 4) (b := 99 * 6 + 8) E
  have hv := E2.le
  obtain ⟨r, h1, hC, -, S, -⟩ := sevenEndsSixBest_reach hχ tw I c0 (fun r h1 h2 => F r h1 (by omega)) E1
  obtain ⟨w, h2, h3, h4⟩ := sevenEndsReturn_separated hχ tw S.inj hC (fun r _ h => hσ r h) (fun r' _ h => F r' (Nat.zero_le r') h) (epochsBetween_start h1 E2)
  exact ⟨w, h3, h4, sevenEndsReturn_rests F (Nat.zero_le w) h4⟩

end Run

/-! ## Ends of one colour, no robot on a heir place: no end goes in -/

section OneColour

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b : Fin n} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {u T : ℕ}

/-- **The states of a run from a full circle whose ends `a`, `b` have one colour and with nobody on a heir place**: such a circle; the states `Kp` of Lemma 5 without a leader; the end phase. -/
inductive SevenEndsSixBestSame (col : Fin n → Fin m) (a b : Fin n) (p : Config n) : Prop
  | wait (H : Ring p a b) (N : NoHeir3 m p)
  | five (V : View m) (M : FiveLed.Nums V col a b) (h : Kp V col a b p)
  | last (V : View m) (F : Fix V col a b) (I : Phase V col a b p)

theorem SevenEndsSixBestSame.state (h : SevenEndsSixBestSame col a b p) : SevenEndsReturnState col p := by
  cases h with
  | wait H N => exact .ring a b H
  | five V M h => exact .five a b V M h
  | last V F I => exact .last a b V F I

theorem SevenEndsSixBestSame.diam (h : SevenEndsSixBestSame col a b p) (hp : Function.Injective p) : InnerPoint.Diam p a b := by
  cases h with
  | wait H N => exact H.diam
  | five V M h =>
    cases h with
    | none H _ _ => exact H.diam
    | dive β r C I _ => exact (C.sit_of I hp).diam
    | stage S _ => exact S.ring.diam
    | lead L _ => exact L.ring.diam
  | last V F I => exact I.diam

/-- On a full circle with nobody on a heir place the ends rest. -/
theorem sevenEndsSixBest_ringEnds (tw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : Ring p a b) (N : NoHeir3 m p) (hq : q = step5 χ n m col τ s p) : q a = p a ∧ q b = p b :=
  ThreeGrid.ends_stay tw h2 hs hp H ((ThreeGrid.noHeir3_iff (col a).pos H).1 N) (by rw [hq, onCircle_step5 χ n m col τ s p hp H.circle hs])

/-- On grid points with ends of one colour nobody is on a heir place. -/
theorem sevenEndsSixBest_gridHeir (tw : Twice col) (hp : Function.Injective p) (hab : col a = col b) (H : Ring p a b) (hG : Grid3 col p) : NoHeir3 m p :=
  (ThreeGrid.gw_sameExt3 H ((ThreeGrid.grid3_iff H hp tw).1 hG) hab).1.2

/-- **In these states the ends rest**, for every choice, all frames and every set of active robots. -/
theorem SevenEndsSixBestSame.ends (h : SevenEndsSixBestSame col a b p) (hχ : Chooser χ) (tw : Twice col) (h2 : TwoColours col) (hab : col a = col b) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = step5 χ n m col τ s p) : q a = p a ∧ q b = p b := by
  cases h with
  | wait H N => exact sevenEndsSixBest_ringEnds tw h2 hp hs H N hq
  | five V M h =>
    cases h with
    | none H hG _ => exact sevenEndsSixBest_ringEnds tw h2 hp hs H (sevenEndsSixBest_gridHeir tw hp hab H hG) hq
    | dive β r C I _ =>
      have he := (C.next (FiveLemma5.num_of M).fix hχ I hp hs hq).1
      exact ⟨he.1.trans I.ends.1.symm, he.2.trans I.ends.2.1.symm⟩
    | stage S _ =>
      exact sevenEndsSixBest_ringEnds tw h2 hp hs S.ring ((ThreeGrid.noHeir3_iff (col a).pos S.ring).2 (by rw [FiveUnled.pl_hat S.ring.diam]; exact S.heir)) hq
    | lead L _ => exact sevenEndsSixBest_ringEnds tw h2 hp hs L.ring (sevenEndsSixBest_gridHeir tw hp hab L.ring (((FiveLemma5.num_of M).gridB L.ring hp).2 L.grid)) hq
  | last V F I =>
    have e : q = revStep3 n m col τ s p := by rw [hq, phase_step5 χ F I τ hs]
    rw [I.step_eq F τ hs] at e
    exact ⟨by rw [e]; exact ite_eq_right fun h => (mem_body.1 h.2.1).1 rfl, by rw [e]; exact ite_eq_right fun h => (mem_body.1 h.2.1).2 rfl⟩

/-- If the ends rest, no end goes in. -/
theorem sevenEndsSixBest_noDeparture (D : InnerPoint.Diam p a b) (h : q a = p a ∧ q b = p b) : ¬ Departure p q := fun hd => by
  rcases fiveDepartures_who (sevenEndsReturn_pair D) hd with k | k
  · rw [h.1] at k; exact lt_irrefl _ k
  · rw [h.2] at k; exact lt_irrefl _ k

/-- **One round of the changed program keeps these states, and the ends rest.** -/
theorem SevenEndsSixBestSame.next (h : SevenEndsSixBestSame col a b p) (hχ : Chooser χ) (tw : Twice col) (h2 : TwoColours col) (hab : col a = col b) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = sevenEndsRuleStep χ n m col τ s p) : SevenEndsSixBestSame col a b q ∧ Function.Injective q ∧ (q a = p a ∧ q b = p b) ∧ ¬ Departure p q := by
  have hq5 : q = step5 χ n m col τ s p := hq.trans (sevenEndsReturn_same h.state hp hs)
  have E := h.ends hχ tw h2 hab hp hs hq5
  have nD := sevenEndsSixBest_noDeparture (h.diam hp) E
  obtain ⟨Q, hqi, -⟩ := sevenEndsRule_round hχ tw hp hs (sevenEndsReturn_pair (h.diam hp)) hq nD
  refine ⟨?_, hqi, E, nD⟩
  have lastQ : Last3 col q → SevenEndsSixBestSame col a b q := fun h => by
    obtain ⟨a', b', V, F, I⟩ := last_phase tw h2 hqi h
    have Q' := sevenEndsReturn_pair I.diam
    obtain rfl : a' = a := outer_unique Q'.he Q.he
    obtain rfl : b' = b := outer_unique (fiveSettledRun_right Q').he (fiveSettledRun_right Q).he
    exact .last V F I
  have five : ∀ V, FiveLed.Nums V col a b → Kp V col a b p → SevenEndsSixBestSame col a b q := fun V M k => by
    rcases kp_step M hχ k hp hqi hs hq5 with k | k | k
    · obtain ⟨a', b', V', F, I⟩ := last_phase tw h2 hp k
      obtain ⟨rfl, rfl⟩ := StageGrid.diam_unique (h.diam hp) I.diam
      exact .last V' F (by rw [hq5, phase_step5 χ F I τ hs]; exact (I.step F τ hs).1)
    · exact lastQ k
    · exact .five V M k
  cases h with
  | wait H N =>
    have hm : 0 < m := (col a).pos
    have e : q = revStep3 n m col τ s p := by rw [hq5, onCircle_step5 χ n m col τ s p hp H.circle hs]
    by_cases hG : Grid3 col p
    swap
    · obtain ⟨H', N', -⟩ := ThreeGrid.pack_next3 tw h2 hs hp H ((ThreeGrid.noHeir3_iff hm H).1 N) hG e
      exact .wait H' ((ThreeGrid.noHeir3_iff hm H').2 N')
    obtain ⟨V, W⟩ := FiveUnled.exists_num H hp tw h2 hab
    have M : FiveLed.Nums V col a b := ⟨tw, h2, W.fix.ends, W.fix.n_eq, W.fix.k_eq, W.rk⟩
    by_cases hL : ∃ l ∈ body a b, V.Arc (pl m p a b l)
    · obtain ⟨H', G', -⟩ := led_round M ⟨H, ((num_of M).gridB H hp).1 hG, hL⟩ hp hs e
      exact .wait H' (sevenEndsSixBest_gridHeir tw hqi hab H' (((num_of M).gridB H' hqi).2 G'))
    · push Not at hL
      exact five V M (.none H hG hL)
  | five V M h => exact five V M h
  | last V F I => exact .last V F (by rw [hq5, phase_step5 χ F I τ hs]; exact (I.step F τ hs).1)

/-- **From a full circle whose ends have one colour, and with nobody on a heir place, no end ever moves**, so none goes in: every number of robots, every choice, every schedule (empty rounds are allowed). -/
theorem sevenEndsSixBest_oneColour (hχ : Chooser χ) (tw : Twice col) (hp : Function.Injective (c u)) (H : Ring (c u) a b) (N : NoHeir3 m (c u)) (hab : col a = col b) (F : SevenEndsRuleFollows χ col σ c u T) :
    ∀ r, u ≤ r → r < T → (c (r + 1) a = c u a ∧ c (r + 1) b = c u b) ∧ ¬ Departure (c r) (c (r + 1)) := by
  by_cases h2 : TwoColours col
  · have key : ∀ r, u ≤ r → r ≤ T → SevenEndsSixBestSame col a b (c r) ∧ Function.Injective (c r) ∧ (c r a = c u a ∧ c r b = c u b) := fun r h => by
      induction r, h using Nat.le_induction with
      | base => exact fun _ => ⟨.wait H N, hp, rfl, rfl⟩
      | succ r h ih =>
        intro hr
        obtain ⟨S, J, e⟩ := ih (by omega)
        obtain ⟨s, hs, hq⟩ := F r h (by omega)
        obtain ⟨S', J', e', -⟩ := S.next hχ tw h2 hab J hs hq
        exact ⟨S', J', e'.1.trans e.1, e'.2.trans e.2⟩
    intro r h hr
    obtain ⟨S, J, -⟩ := key r h hr.le
    obtain ⟨s, hs, hq⟩ := F r h hr
    exact ⟨(key (r + 1) (by omega) hr).2.2, (S.next hχ tw h2 hab J hs hq).2.2.2⟩
  · have key : ∀ r, u ≤ r → r ≤ T → c r = c u := fun r h => by
      induction r, h using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ r h ih =>
        intro hr
        obtain ⟨s, hs, hq⟩ := F r h (by omega)
        rw [hq, ih (by omega), sevenEndsReturn_under hp H.diam hs]
        exact (oneColour_step5 χ n m col (c u) tw h2 hp H.circle).2 _ s hs
    intro r h hr
    have e := key (r + 1) (by omega) hr
    refine ⟨by rw [e]; exact ⟨rfl, rfl⟩, ?_⟩
    rw [e, key r h hr.le]
    exact sevenEndsSixBest_noDeparture H.diam ⟨rfl, rfl⟩

/-- **The place of the hypothesis `NoHeir3`**: from a full circle with a robot on a heir place, two colours, an end goes in in the round in which all robots are active, WHATEVER the colours of the ends are. -/
theorem sevenEndsSixBest_heirDeparts (hχ : Chooser χ) (tw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (H : Ring p a b) (N : ¬ NoHeir3 m p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = sevenEndsRuleStep χ n m col Set.univ s p) : Departure p q := by
  have hq5 := hq.trans (sevenEndsReturn_under hp H.diam hs)
  refine sevenEndsReturn_opens hχ tw h2 hp H hs hq5 N ?_
  have N' := N
  rw [ThreeGrid.noHeir3_iff (col a).pos H] at N'
  unfold TwoGrid.NoH at N'
  push Not at N'
  obtain ⟨j, ja, jb, e, he, hj⟩ := N'
  exact ((ThreeGrid.leave_round3 tw h2 hs hp H he ja jb hj (by rw [hq5, onCircle_step5 χ n m col _ s p hp H.circle hs])).resolve_right fun h => h.1 (Set.mem_univ _)).1.2

/-- Four robots on a full circle: the ends, robot `2` on the heir place of robot `0`, and robot `3`. -/
def sevenEndsSixBestFour : Config 4 := ![!₂[-1, 0], !₂[1, 0], !₂[-Real.cos (brk 2), -Real.sin (brk 2)], !₂[0, -1]]

/-- Their colours: the ends have one, the other two the second one. -/
def sevenEndsSixBestCol : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- **Item (3) is false for ALL full circles**: there are four robots on a full circle whose ends have one colour, with every colour on two robots, and an end goes in in the round in which all are active, for every choice and all frames. -/
theorem sevenEndsSixBest_refuted : Twice sevenEndsSixBestCol ∧ Function.Injective sevenEndsSixBestFour ∧ Ring sevenEndsSixBestFour 0 1 ∧ sevenEndsSixBestCol 0 = sevenEndsSixBestCol 1 ∧
    ∀ χ, Chooser χ → ∀ s : Fin 4 → ℝ, (∀ i, s i = 1 ∨ s i = -1) → Departure sevenEndsSixBestFour (sevenEndsRuleStep χ 4 2 sevenEndsSixBestCol Set.univ s sevenEndsSixBestFour) := by
  obtain ⟨h1, h2, h3⟩ := FourRise.brk_two
  have h4 : Real.cos (brk 2) < 1 := by nlinarith
  have tw : Twice sevenEndsSixBestCol := by unfold Twice; decide
  have un : ∀ i, unitOf sevenEndsSixBestFour 0 1 i = (sevenEndsSixBestFour i 0, sevenEndsSixBestFour i 1) := fun i => by
    refine Prod.ext ?_ ?_ <;> norm_num [unitOf, Program.unit, midX, radius, sevenEndsSixBestFour]
  have inj : Function.Injective sevenEndsSixBestFour := by
    intro i j h
    have h0 := congrArg (fun q : P => q 0) h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [sevenEndsSixBestFour] at h0; done) | (exfalso; norm_num [sevenEndsSixBestFour] at h0; linarith)
  have R : Ring sevenEndsSixBestFour 0 1 := by
    refine ⟨⟨by simp [sevenEndsSixBestFour], by norm_num [sevenEndsSixBestFour], fun i h0 h1' => ?_⟩, fun i => ?_⟩
    · fin_cases i
      · exact absurd rfl h0
      · exact absurd rfl h1'
      · refine ⟨by simpa [sevenEndsSixBestFour] using h2, ?_⟩
        norm_num [InDisc, midX, radius, sevenEndsSixBestFour]
      · refine ⟨by norm_num [sevenEndsSixBestFour], ?_⟩
        norm_num [InDisc, midX, radius, sevenEndsSixBestFour]
    · rw [un]
      fin_cases i <;> norm_num [OnC, sevenEndsSixBestFour]
  refine ⟨tw, inj, R, rfl, fun χ hχ s hs => sevenEndsSixBest_heirDeparts hχ tw ⟨0, 2, by decide⟩ inj R (fun N => ?_) hs rfl⟩
  rw [ThreeGrid.noHeir3_iff (by norm_num) R] at N
  refine N 2 (by decide) (by decide) (-1) (Or.inr rfl) ((ThreeGrid.heir_place (by norm_num) R.diam (Or.inr rfl)).2 ?_)
  rw [un]
  simp [polar, sevenEndsSixBestFour]

end OneColour

/-! ## Six robots with ends of one colour -/

section SixOne

variable {X : ℝ} {k : ℕ} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {T : ℕ}

/-- The first full circle of these runs has nobody on a heir place. -/
theorem sevenEndsSixBest_noHeir (S : SevenEndsWindowSnd M Y W X d p) (H : Ring p 0 1) (hm : 0 < m) : NoHeir3 m p := by
  rw [ThreeGrid.noHeir3_iff hm H]
  intro j j0 j1 e he h
  have h := (ThreeGrid.heir_place hm H.diam he).1 h
  have lt := fiveQuiet_lt S.pair
  have R : radius (p 0) (p 1) = (p 1 0 - p 0 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have R0 : 0 < radius (p 0) (p 1) := by rw [R]; linarith
  have h := congrArg Prod.snd h
  refine (S.irr j0 j1 ((sevenEndsLandings_circle S.pair H.circle).2 j)).2 (fiveDepartureBound_ratHeir hm lt ?_)
  simp only [unitOf, Program.unit, polar] at h
  field_simp at h
  linarith

/-- **Item (3) for the runs from the starts of `SixGoalEndsThree`: if the robots `0` and `1` have one colour, no end ever goes in**, before the first full circle or after it, for ANY schedule, every choice and all frames. -/
theorem sevenEndsSixBest_never (hχ : Chooser χ) (tw : Twice col) (hab : col 0 = col 1) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T) :
    ∀ r, r < T → ¬ Departure (c r) (c (r + 1)) := fun r hr => by
  by_cases ex : ∃ v, v ≤ r ∧ Circle (c v)
  swap
  · push Not at ex
    exact sevenEndsWindow_noDeparture hχ tw I c0 F r hr fun r' h => ex r' (by omega)
  obtain ⟨hv, hC⟩ := Nat.find_spec ex
  have first : ∀ r', r' < Nat.find ex → ¬ Circle (c r') := fun r' h h' => Nat.find_min ex h ⟨by omega, h'⟩
  have S := (sevenEndsWindow_states hχ tw (by rw [c0]; exact sevenEndsOthers_start I) F _ (by omega) first).resolve_left fun G => SevenEndsWindowFst.noCircle G hC
  obtain ⟨a, b, D, hon⟩ := id hC
  obtain ⟨rfl, rfl⟩ := StageGrid.diam_unique (sevenEndsLandings_circle S.pair hC).1 D
  have H : Ring (c (Nat.find ex)) 0 1 := ⟨D, hon⟩
  exact (sevenEndsSixBest_oneColour hχ tw S.inj H (sevenEndsSixBest_noHeir S H (col 0).pos) hab (fun r' _ h => F r' (Nat.zero_le _) h) r hv hr).2

/-- **Item (2) for ends of one colour**: in the same runs an end moves in at most one round at all. -/
theorem sevenEndsSixBest_busy (hχ : Chooser χ) (tw : Twice col) (hab : col 0 = col 1) (I : SixGoalEndsThreeInv M Y k W X) (c0 : c 0 = sixGoalEndsThreeA M Y W X) (F : SevenEndsRuleFollows χ col σ c 0 T) :
    (sevenEndsRuleBusy c 0 T).card ≤ 1 := sevenEndsOthers_busy hχ tw I c0 F (sevenEndsSixBest_never hχ tw hab I c0 F)

end SixOne

end

end MobilityMatters.Survey.Separation.Opaque.SevenEndsSixBest
