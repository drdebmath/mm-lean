module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit

/-!
# Six robots, three of them in the disc: no bound on the epochs in which an end moves

Task (separation/v-opaque, sixth revision, B), a row of [Pyati2026Separation] Theorem 1.  The bound that was asked for is FALSE, and this file proves the counterexample.

`SixGoalEndsExit.sixGoalEndsExit_twoIn` says: while no end goes in, no robot between the ends lands outside the disc, and at most TWO robots between the ends are in the disc, an end moves in at most 146 epochs.
Here: with THREE robots in the disc there is no such number.  There is one admitted choice `χ` such that for EVERY `K` there is a fair run of six robots, from a `Pair`, in whose first `K` epochs, of two rounds each, the right end goes out,
no end goes in, nobody lands outside, exactly three robots are in the disc in every round, and `Goal3` does not hold up to the end of these epochs (`_run`).  So for this `χ` no `SixGoalEndsMoveFew χ M` and no `FiveCircleFlagGoal χ 6 K` holds (`_goal`), and `RevisedFive.Widenings5 c` is
false for every `c` (`_widenings`).  The START depends on `K`: this is no single run with infinitely many such epochs, and it does not say that a run never reaches `Goal3`.

It is about OUR program `step5` (the fifth revised form), never about the algorithm as printed.  No survey row is booked.

`Chooser χ`: the numbers chosen are in `(0, 1)` and have the wanted property if some such numbers have it.  A row that says **one `χ`** (`_run`, `_goal`, `_choice`) asserts only the existence of a witness chooser with `Chooser χ`; it is not a statement for all choices.  Rows about the places (`_sees…`, `_disc`, `_go…`, `_rest…`) hold for an arbitrary `χ` (with the hypotheses listed); `_widenings` refutes `Widenings5 k`, a statement quantified over choices, by that one witness.  `Run`: a fair SSYNC run with distinct positions, every colour on two robots.  `Pair (-1) p a b`: `a` (left) and `b` (right) are the ends, level, all others
strictly lower.  "The disc" is the closed disc over the segment of the ends.  `RoundEpoch σ s t`: every robot is active in some round `r` with `s ≤ r < t`.  `Departure`: an end goes inside.  `m` is the number of colours.

## Status

All names start with `sixGoalEndsThree` or `SixGoalEndsThree`.  PROVED means: a complete Lean proof with the axioms `propext`, `Classical.choice`, `Quot.sound` only.

| Statement | Name | Status, hypotheses |
|---|---|---|
| **three in the disc: for every `K` a run with `K` epochs in a row in which the right end goes out, no end goes in, nobody lands outside, exactly three in the disc, `Goal3` at no time up to round `2K`** | `sixGoalEndsThree_run` | PROVED; one `χ` with `Chooser χ` for all `K`; for every colouring with `Twice col`; no other hypothesis |
| **for that choice `SixGoalEndsMoveFew χ M` and `FiveCircleFlagGoal χ 6 K` fail for all `M`, `K`** | `sixGoalEndsThree_goal` | PROVED, no hypothesis |
| **`Widenings5 k` is false for every `k`** | `sixGoalEndsThree_widenings` | PROVED, no hypothesis |
| one choice for all `K`, with the shape of the first `K` epochs | `sixGoalEndsThree_choice` | PROVED, no hypothesis |
| off a countable set there is a number in every open interval | `sixGoalEndsThree_off` | PROVED, hypotheses: `A` countable, `x < y` |
| a start for `K` epochs that needs no question of the set `A` | `sixGoalEndsThree_start` | PROVED, hypotheses: `A` countable, each question in `A` excludes countably many second numbers |
| the numbers for `k` epochs exist | `sixGoalEndsThree_table` | PROVED, hypotheses: `A` countable, `SixGoalEndsThreeInv M Y k W X`, the first question of `4` is not in `A`, no question in `A` excludes the levels of `2` in the `k` epochs |
| round one: only the right end is active, and it goes from `W` to `7W + 6MY` | `SixGoalEndsThreeInv.roundA` | PROVED, hypothesis `SixGoalEndsThreeInv M Y k W X`; every `χ` |
| round two: all others are active; `0`, `2`, `5` rest, `3` and `4` go to one new column | `SixGoalEndsThreeInv.roundG` | PROVED, hypotheses: `SixGoalEndsThreeInv M Y (k + 1) W X`, `Chooser χ`, the values of `χ` on the two questions |
| `SixGoalEndsThreeInv` with one epoch less after the epoch | `SixGoalEndsThreeInv.step` | PROVED, hypotheses: the same with `k + 1`, `0 < s < 1` |
| who sees whom, which robots are in the disc, the single moves | `_seesZero`, `_seesOne`, `_seesThree`, `_seesFour`, `_blind`, `_disc`, `_goOne`, `_restZero`, `_restTwo`, `_goThree`, `_goFour` | PROVED, hypothesis `SixGoalEndsThreeNum M Y E X h d`; `_seesOne` and `_goOne` also `M (E - X) < h (E - 1)`; `_blind` and `_restTwo` also `h (E - 1) = M (E - X)`, `_restTwo` also `Chooser χ`; `_goFour` also `d² ≤ X (E / 7 - X)`; the robot is active in `_go…` |
| the places that `3` sees, against a line that starts in its column: all but countably many numbers are good | `SixGoalEndsThreeInv.lineL` | PROVED, hypotheses: `SixGoalEndsThreeInv M Y (k + 1) W X`, `hy`: `sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X ≠ -y`; `lev`: `l ≠ 0` or no place in sight has the height `y`; `one`: only the place of `2` in sight can be on the line |
| all but countably many first numbers are good for `3` and `4` | `SixGoalEndsThreeInv.goodL`, `.goodB` | PROVED, hypothesis `SixGoalEndsThreeInv M Y (k + 1) W X` |
| `3` excludes exactly one second number, the level of `2` | `SixGoalEndsThreeInv.flatL`, `.onlyF` | PROVED, the same hypothesis (`flatL`: any `k`); `.onlyF` is for second numbers in `(0, 1)` |
| the question of `4` is new for all but countably many `X` | `sixGoalEndsThree_freshB` | PROVED, hypothesis: `A` countable |
| the configuration, its numbers and its places | `sixGoalEndsThreeCfg`, `sixGoalEndsThree_cfg`, `SixGoalEndsThreeNum`, `SixGoalEndsThreeInv`, `sixGoalEndsThreeW`, `sixGoalEndsThreeH`, `sixGoalEndsThreeA`, `sixGoalEndsThreeG`, `sixGoalEndsThreeV`, `sixGoalEndsThreeF` | DEFINED; `SixGoalEndsThreeInv.X2`, `.WY`, `.depth`, `.next`, `.big` PROVED from the invariant; `sixGoalEndsThree_depthThree` PROVED from `7 ≤ M`, `1 < X`, `X ≤ 2`, `4 < E` |
| the invariant gives the numbers of the two configurations of an epoch | `SixGoalEndsThreeInv.numA`, `SixGoalEndsThreeInv.numG` | PROVED.  Hypotheses: `SixGoalEndsThreeInv M Y k W X` (resp. with `k + 1`) |
| the two numbers robots `3` and `4` ask for; what they share | `sixGoalEndsThreeL`, `sixGoalEndsThreeB`, `sixGoalEndsThree_mid`, `sixGoalEndsThree_same` | DEFINED / PROVED.  `_mid`: for `i = 3 ∨ i = 4`; `_same`: the places of robots other than `3`, `4` do not depend on `X`, `h`, `d` |
| seeing and the places of all but one robot | `sixGoalEndsThree_sees`, `sixGoalEndsThreeAll`, `sixGoalEndsThree_mem`, `sixGoalEndsThree_view`, `sixGoalEndsThree_inj`, `sixGoalEndsThree_pair` | PROVED.  `_sees`: the third-robot hypothesis as stated; `_inj`, `_pair` from `SixGoalEndsThreeNum` |
| countability of bad places on an arc, a line, and for a general curve | `sixGoalEndsThree_lin`, `sixGoalEndsThree_good`, `sixGoalEndsThree_arc`, `sixGoalEndsThree_line` | PROVED.  Hypotheses: as in the statements (for `_arc`: `Bent g`; for `_line`: the stated column, level and at-most-one hypotheses) |
| the table of needed numbers and its questions | `SixGoalEndsThreePred`, `SixGoalEndsThreeFlat`, `sixGoalEndsThreeFlats`, `SixGoalEndsThreeTab`, `sixGoalEndsThreePL`, `sixGoalEndsThreePB`, `sixGoalEndsThree_oneNumber`, `sixGoalEndsThreeRat`, `sixGoalEndsThree_dense` | DEFINED / PROVED.  `_oneNumber`: `sixGoalEndsThreePB` does not depend on the second number; `_dense` from `0 < x < x' < E` |
| units of the distinguished second numbers; the landing identity; `4` rejects rational circle places | `SixGoalEndsThreeInv.unitF`, `.unitV`, `sixGoalEndsThree_landReal`, `SixGoalEndsThreeInv.ratB` | PROVED.  Hypotheses: the invariant (resp. `0 < E - 1`, `0 < E' - 1` for `_landReal`; `0 ≤ Real.sin (q * Real.pi)` and the rational-place equation for `_ratB`) |
| monotonicity of the width, anti-monotonicity of `F`, and the schedule of the epochs | `sixGoalEndsThree_iter`, `sixGoalEndsThree_antiF`, `SixGoalEndsThreeRounds`, `SixGoalEndsThreeShape`, `sixGoalEndsThreeSched`, `sixGoalEndsThree_even`, `sixGoalEndsThree_odd`, `sixGoalEndsThree_active`, `sixGoalEndsThree_ssync`, `sixGoalEndsThree_epoch` | PROVED / DEFINED.  Hypotheses: `0 < W`, `0 < M * Y` for `_iter`; `0 < M`, `0 < M * Y`, `1 ≤ W < W'` for `_antiF` |
| in the configurations exactly `2`, `3`, `4` are in the disc; a round between them has no departure and nobody lands outside; a two-colour example | `sixGoalEndsThree_in`, `sixGoalEndsThree_notGoal`, `sixGoalEndsThree_round`, `sixGoalEndsThree_twice` | PROVED.  Hypotheses: `SixGoalEndsThreeNum` (for `_round` also the primed numbers and `E ≤ E'`); `_twice` has no hypothesis |
| one run with infinitely many such epochs; the same for every choice, or for the choice `chooseTwo` | no name | OPEN |

## The argument

*The configuration.*  The left end `0` is at `(0, 0)`, the right end `1` at `(W, 0)`, and `2` at `(1, -M)`.  In one column `X` a little to the right of `2` are `3`, a little higher than `2`, and `4` on the circle over the ends.
Robot `5` is at `(Y, -MY)`, on the line from `0` through `2`, far below the disc.

*Round one*, only `1` is active.  It sees everybody, also `5`.  Because of `5` outside it goes out by six times the sum of width and height, to `W' = 7W + 6MY`.

*Round two*, all others are active.  `2` hides `5` from `0`: the left end sees nobody outside and rests.  `3` stands on the line from `2` to the NEW place of `1`: robot `2` does not see the right end and rests, and so does `5`.
`3` has `4` below it in its column and goes down a little to the right, at most a third of the way `X - 1`; `4` goes to the circle over the new ends.  With one first number for both they are again in one column `X'`, and with the right second number
`3` is on the line from `2` to `(W'', 0)`, `W'' = 7W' + 6MY`, the place to which `1` goes in the next epoch.  So the epoch repeats.  Of the places the robots `0`, `2`, `5` have, none ever changes; so `5` stays outside and `2` hides it.

*How often.*  It works while the disc does not contain `5`, for which `W + MY ≤ M² Y` is enough.  `W + MY` is multiplied by `7` in each epoch, so with `M = 7^(K+1)`, `Y = 20 · 7^K` and `W` about `10 M²` there are `K` epochs.

*The choice.*  `3` and `4` choose their numbers by `χ`, a function of the set of good pairs (the "question").  One `χ` has to give all these numbers, so no question may come twice with different answers.  A question of `3` excludes exactly one second number, that of
the level of `2`, and this one gets smaller from epoch to epoch; a question of `4` excludes none.  A question of `4` is new for all but countably many columns, because the circle has a dense set of rational places which are not good, and all but countably many places are good.
There are only countably many questions before, so in every epoch a first number can be found for which both places are good and the next question of `4` is new.  In the same way the starts for `K = 0, 1, 2, …` are chosen one after the other, which gives one `χ` for all `K`.

## Computation, not part of the proof

Before the proof the run was simulated with 1500 bits, with one and with two colours, for 12 and for 17 epochs, with prescribed places that were tested against the rule: the right end went out in every epoch and the others moved as above (24 of 24 and 34 of 34 prescribed
places were accepted).  Nothing in the proofs uses it.

## What is not covered

* A single run with infinitely many epochs in which an end moves: `K` is finite and the start depends on it.  Whether every run of six robots reaches `Goal3` at some time is OPEN; neither side is proved.  After the first `K` epochs nothing is said about the runs here.
* Every choice: the choice is constructed (with `Classical.choice`), and for other choices, `chooseTwo` or a random one, no bound is refuted or proved.  Statements for all choices, such as `Widenings5`, are refuted by one choice.
* A bound that depends on the start: no theorem here refutes or proves one.  Read from the proof of `_start`, not stated by a theorem: the width of the start divided by the depth of its lowest robot (`5`, at depth `140 * 49^K`) stays between `3.5` and `3.85` for every `K`,
  so the construction speaks against a bound by a function of this ratio that is bounded on that interval.  What grows with `K` is the width divided by the depth of the robots in the disc.
* `RevisedFive.Lifts5`, `FromLifts5` and `FromWidenings5`: nothing is said.  A theorem that has `Widenings5 c`, or `FiveCircleFlagGoal χ 6 K` for all choices `χ`, as a hypothesis stays correct, but the hypothesis can not be met.
* Four robots in the disc; fewer or more than six robots in `_run` and `_goal` (`Widenings5` is refuted with six).  Schedules other than the one here: in FSYNC, or if `1` moves together with the others, the runs are not examined.
* That `146` for two robots in the disc is best possible.
* The items (1) and (2) that `SixGoalEndsExit` leaves open: blind exits and sinks, in epochs.
* Whether another program, or a change of `step5`, for instance of the rule by which an end goes out, avoids these runs.
* Theorem 1 of the paper itself, the algorithm as printed, and its number of epochs or colours.

## Sources

[Pyati2026Separation] Theorem 1 (p. 23), the stages of its proof (pp. 17-23) and Lemma 3 (pp. 18-19): that the ends go out and the robots reach the semicircle in `O(n)` epochs; arXiv 2510.22434.  The program, the choice and the runs here are ours.
Library: `SixGoalEndsExit` (`_twoIn`, `SixGoalEndsExitNoExit`), `SixGoalEndsMove` (`SixGoalEndsMoveFew`, `_few`, `_who`), `FiveCircleFlag` (`FiveCircleFlagGoal`), `RevisedFive` (`Widenings5`, `Goal3`), `FiveNextPair` (`fiveNextPair_isRun`), `RevisedThree` (`exists_off`).
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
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
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideView
open MobilityMatters.Survey.Separation.Opaque.SixGoalPair (sixGoalPair_all)
open MobilityMatters.Survey.Separation.Opaque.FiveFlagFive (fiveFlagFive_step)

open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsEpochs
open MobilityMatters.Survey.Separation.Opaque.SixGoalEndsExit

noncomputable section

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b j z : Fin n} {r u T : ℕ}


open Classical

variable {n m : ℕ} {χ : Choice} {M Y E W X h d : ℝ}

/-! ## The six places -/

/-- Six robots: the ends `0` at `(0, 0)` and `1` at `(E, 0)`; `2` at `(1, -M)`; `3` at `(X, -h)` and `4` at `(X, -d)` in one column; `5` at `(Y, -M Y)`, on the line through `0` and `2`. -/
def sixGoalEndsThreeCfg (M Y E X h d : ℝ) : Config 6 := ![!₂[0, 0], !₂[E, 0], !₂[1, -M], !₂[X, -h], !₂[X, -d], !₂[Y, -(M * Y)]]

theorem sixGoalEndsThree_cfg (M Y E X h d : ℝ) :
    (sixGoalEndsThreeCfg M Y E X h d 0 0 = 0 ∧ sixGoalEndsThreeCfg M Y E X h d 0 1 = 0) ∧ (sixGoalEndsThreeCfg M Y E X h d 1 0 = E ∧ sixGoalEndsThreeCfg M Y E X h d 1 1 = 0) ∧
    (sixGoalEndsThreeCfg M Y E X h d 2 0 = 1 ∧ sixGoalEndsThreeCfg M Y E X h d 2 1 = -M) ∧ (sixGoalEndsThreeCfg M Y E X h d 3 0 = X ∧ sixGoalEndsThreeCfg M Y E X h d 3 1 = -h) ∧
    (sixGoalEndsThreeCfg M Y E X h d 4 0 = X ∧ sixGoalEndsThreeCfg M Y E X h d 4 1 = -d) ∧ (sixGoalEndsThreeCfg M Y E X h d 5 0 = Y ∧ sixGoalEndsThreeCfg M Y E X h d 5 1 = -(M * Y)) := by
  simp [sixGoalEndsThreeCfg]

/-- The inequalities between the numbers of a configuration: `2`, `3`, `4` are in the disc over the ends, `5` is outside, `3` is a little higher than `2`, `4` more than twice as deep. -/
structure SixGoalEndsThreeNum (M Y E X h d : ℝ) : Prop where
  M7 : 7 ≤ M
  X1 : 1 < X
  X2 : X ≤ 2
  Y3 : 3 ≤ Y
  YE : Y < E
  h0 : 0 < h
  hM : h < M
  dM : 2 * M < d
  dY : d < M * Y
  dis : d ^ 2 ≤ X * (E - X)
  din : M ^ 2 < E - 1
  out : Y * (E - Y) < (M * Y) ^ 2

/-- A robot sees another one if every third robot is off their line, or on another side. -/
theorem sixGoalEndsThree_sees {p : Config n} {i j : Fin n} (h : ∀ l, l ≠ i → l ≠ j → (p l 0 - p i 0) * (p j 1 - p i 1) ≠ (p l 1 - p i 1) * (p j 0 - p i 0) ∨
    (p l 0 - p i 0) * (p j 0 - p i 0) < 0 ∨ (p l 1 - p i 1) * (p j 1 - p i 1) < 0) : SeesOpaque p i j := Distinct.sees_of fun l li lj b b0 _ e0 e1 => by
  have e0' : p l 0 - p i 0 = b * (p j 0 - p i 0) := by linarith
  have e1' : p l 1 - p i 1 = b * (p j 1 - p i 1) := by linarith
  rcases h l li lj with h | h | h
  · exact h (by rw [e0', e1']; ring)
  · rw [e0'] at h; nlinarith [mul_nonneg b0.le (mul_self_nonneg (p j 0 - p i 0))]
  · rw [e1'] at h; nlinarith [mul_nonneg b0.le (mul_self_nonneg (p j 1 - p i 1))]

/-- The places of all robots but `i`. -/
def sixGoalEndsThreeAll (p : Config n) (i : Fin n) : Finset P := (Finset.univ.erase i).image p

theorem sixGoalEndsThree_mem {p : Config n} {i : Fin n} {y : P} : y ∈ sixGoalEndsThreeAll p i ↔ ∃ j, j ≠ i ∧ p j = y := by simp [sixGoalEndsThreeAll]

/-- The view of a robot that sees everybody. -/
theorem sixGoalEndsThree_view {p : Config n} {i : Fin n} {col : Fin n → Fin m} (h : ∀ j, j ≠ i → SeesOpaque p i j) : (globalView col p i).image Prod.fst = sixGoalEndsThreeAll p i := by
  ext y
  rw [mem_vis, sixGoalEndsThree_mem]
  exact ⟨fun ⟨j, a, _, b⟩ => ⟨j, a, b⟩, fun ⟨j, a, b⟩ => ⟨j, a, h j a, b⟩⟩

section Places

variable (N : SixGoalEndsThreeNum M Y E X h d)

include N

theorem sixGoalEndsThree_inj : Function.Injective (sixGoalEndsThreeCfg M Y E X h d) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  intro i j hij
  have e0 := congrArg (fun y : P => y 0) hij
  have e1 := congrArg (fun y : P => y 1) hij
  rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp only [a0, a1, b0, b1, q0, q1, l0, l1, k0, k1, y0, y1] at e0 e1; linarith)

theorem sixGoalEndsThree_pair : Pair (-1) (sixGoalEndsThreeCfg M Y E X h d) 0 1 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  refine fiveSettledRun_pair (by rw [a0, b0]; linarith) (by rw [a1, b1]) fun j hj => ?_
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  rw [a0, a1, b0]
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl j0
  · exact absurd rfl j1
  · rw [q0, q1]; exact ⟨by linarith, by linarith, by linarith⟩
  · rw [l0, l1]; exact ⟨by linarith, by linarith, by linarith⟩
  · rw [k0, k1]; exact ⟨by linarith, by linarith, by linarith⟩
  · rw [y0, y1]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Robot `2` is strictly in the disc, `3` and `4` are in it, `5` is not. -/
theorem sixGoalEndsThree_disc : (InDisc (sixGoalEndsThreeCfg M Y E X h d 0) (sixGoalEndsThreeCfg M Y E X h d 1) (sixGoalEndsThreeCfg M Y E X h d 2) ∧
    ¬ OnCirc (sixGoalEndsThreeCfg M Y E X h d 0) (sixGoalEndsThreeCfg M Y E X h d 1) (sixGoalEndsThreeCfg M Y E X h d 2)) ∧
    (InDisc (sixGoalEndsThreeCfg M Y E X h d 0) (sixGoalEndsThreeCfg M Y E X h d 1) (sixGoalEndsThreeCfg M Y E X h d 3) ∧
    ¬ OnCirc (sixGoalEndsThreeCfg M Y E X h d 0) (sixGoalEndsThreeCfg M Y E X h d 1) (sixGoalEndsThreeCfg M Y E X h d 3)) ∧
    InDisc (sixGoalEndsThreeCfg M Y E X h d 0) (sixGoalEndsThreeCfg M Y E X h d 1) (sixGoalEndsThreeCfg M Y E X h d 4) ∧
    ¬ InDisc (sixGoalEndsThreeCfg M Y E X h d 0) (sixGoalEndsThreeCfg M Y E X h d 1) (sixGoalEndsThreeCfg M Y E X h d 5) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, dis, din, out⟩ := N
  have lt : sixGoalEndsThreeCfg M Y E X h d 0 0 < sixGoalEndsThreeCfg M Y E X h d 1 0 := by rw [a0, b0]; linarith
  have hh : h ^ 2 < X * (E - X) := by nlinarith [mul_pos (sub_pos.2 hM) (by linarith : 0 < M + h), mul_nonneg (sub_pos.2 X1).le (by linarith : 0 ≤ E - X - 1)]
  simp only [inDisc_iff lt, onCirc_iff lt, a0, a1, b0, q0, q1, l0, l1, k0, k1, y0, y1, not_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [show (-M - 0) ^ 2 = M ^ 2 by ring]
  · intro e; linarith [show (-M - 0) ^ 2 = M ^ 2 by ring]
  · linarith [show (-h - 0) ^ 2 = h ^ 2 by ring, show (X - 0) * (E - X) = X * (E - X) by ring]
  · intro e; linarith [show (-h - 0) ^ 2 = h ^ 2 by ring, show (X - 0) * (E - X) = X * (E - X) by ring]
  · linarith [show (-d - 0) ^ 2 = d ^ 2 by ring, show (X - 0) * (E - X) = X * (E - X) by ring]
  · linarith [show (-(M * Y) - 0) ^ 2 = (M * Y) ^ 2 by ring, show (Y - 0) * (E - Y) = Y * (E - Y) by ring]

/-- Robot `3` sees everybody. -/
theorem sixGoalEndsThree_seesThree : ∀ j, j ≠ 3 → SeesOpaque (sixGoalEndsThreeCfg M Y E X h d) 3 j := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  intro j hj
  refine sixGoalEndsThree_sees fun l l3 lj => ?_
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hj
    | exact absurd rfl l3
    | exact absurd rfl lj
    | (simp only [a0, a1, b0, b1, q0, q1, l0, l1, k0, k1, y0, y1]
       first
       | exact Or.inr (Or.inl (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
       | exact Or.inr (Or.inl (mul_neg_of_pos_of_neg (by linarith) (by linarith)))
       | exact Or.inr (Or.inr (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
       | exact Or.inr (Or.inr (mul_neg_of_pos_of_neg (by linarith) (by linarith)))
       | (refine Or.inl fun hh => ?_
          rw [sub_self] at hh
          first
          | (rw [mul_zero] at hh; rcases mul_eq_zero.1 hh with c | c <;> linarith)
          | (rw [zero_mul] at hh; rcases mul_eq_zero.1 hh.symm with c | c <;> linarith)))

/-- Robot `4` sees everybody. -/
theorem sixGoalEndsThree_seesFour : ∀ j, j ≠ 4 → SeesOpaque (sixGoalEndsThreeCfg M Y E X h d) 4 j := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  have key : X * M ≤ 2 * M := mul_le_mul_of_nonneg_right X2 (by linarith)
  intro j hj
  refine sixGoalEndsThree_sees fun l l3 lj => ?_
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hj
    | exact absurd rfl l3
    | exact absurd rfl lj
    | (simp only [a0, a1, b0, b1, q0, q1, l0, l1, k0, k1, y0, y1]
       first
       | exact Or.inr (Or.inl (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
       | exact Or.inr (Or.inl (mul_neg_of_pos_of_neg (by linarith) (by linarith)))
       | exact Or.inr (Or.inr (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
       | exact Or.inr (Or.inr (mul_neg_of_pos_of_neg (by linarith) (by linarith)))
       | (refine Or.inl fun hh => ?_
          rw [sub_self] at hh
          first
          | (rw [mul_zero] at hh; rcases mul_eq_zero.1 hh with c | c <;> linarith)
          | (rw [zero_mul] at hh; rcases mul_eq_zero.1 hh.symm with c | c <;> linarith))
       | exact Or.inl fun hh => by linarith)

/-- The right end sees everybody, if `3` is below the line from it to `2`. -/
theorem sixGoalEndsThree_seesOne (up : M * (E - X) < h * (E - 1)) : ∀ j, j ≠ 1 → SeesOpaque (sixGoalEndsThreeCfg M Y E X h d) 1 j := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  have E0 : 0 < E := by linarith
  have f1 : h * (E - X) < d * (E - X) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
  have f2 : d * (E - Y) < M * Y * (E - X) := mul_lt_mul'' dY (by linarith) (by linarith) (by linarith)
  have f3 : M * (E - X) < d * (E - 1) := mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  have f4 : M * (E - Y) < M * Y * (E - 1) := mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  have f5 : h * (E - Y) < M * Y * (E - X) := mul_lt_mul'' (by linarith) (by linarith) h0.le (by linarith)
  have g1 : 0 < E * M := mul_pos E0 (by linarith)
  have g2 : 0 < E * h := mul_pos E0 h0
  have g3 : 0 < E * d := mul_pos E0 (by linarith)
  have g4 : 0 < E * (M * Y) := mul_pos E0 (by linarith)
  intro j hj
  refine sixGoalEndsThree_sees fun l l3 lj => Or.inl ?_
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hj
    | exact absurd rfl l3
    | exact absurd rfl lj
    | (simp only [a0, a1, b0, b1, q0, q1, l0, l1, k0, k1, y0, y1]; intro hh; linarith)

/-- The left end sees `2`, but not `5`; `2` sees the left end; `5` sees the right end. -/
theorem sixGoalEndsThree_seesZero : SeesOpaque (sixGoalEndsThreeCfg M Y E X h d) 0 2 ∧ ¬ SeesOpaque (sixGoalEndsThreeCfg M Y E X h d) 0 5 ∧
    SeesOpaque (sixGoalEndsThreeCfg M Y E X h d) 2 0 ∧ SeesOpaque (sixGoalEndsThreeCfg M Y E X h d) 5 1 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  have Y0 : 0 < Y := by linarith
  refine ⟨Distinct.sees_of fun l l1' l2 b b0' b1' e0 _ => ?_, fun s => ?_, Distinct.sees_of fun l l1' l2 b b0' b1' e0 _ => ?_, Distinct.sees_of fun l l1' l2 b b0' b1' e0 _ => ?_⟩
  · rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl l1'
      | exact absurd rfl l2
      | (simp only [a0, b0, q0, l0, k0, y0] at e0; linarith)
  · refine s 2 (by decide) (by decide) ⟨1 - 1 / Y, 1 / Y, ?_, by positivity, by ring, P_ext ?_ ?_⟩
    · rw [sub_pos, div_lt_one Y0]; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a0, y0, q0]; field_simp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a1, y1, q1]; field_simp; ring
  · rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl l1'
      | exact absurd rfl l2
      | (simp only [a0, b0, q0, l0, k0, y0] at e0; linarith)
  · have : 0 < b * (E - Y) := mul_pos b0' (by linarith)
    rcases sixGoalEndsMove_six l with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl l1'
      | exact absurd rfl l2
      | (simp only [a0, b0, q0, l0, k0, y0] at e0; linarith)

/-- Robot `3` hides the right end from `2`, if it is on the line between them. -/
theorem sixGoalEndsThree_blind (on : h * (E - 1) = M * (E - X)) : ¬ SeesOpaque (sixGoalEndsThreeCfg M Y E X h d) 2 1 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  have E1 : 0 < E - 1 := by linarith
  intro s
  refine s 3 (by decide) (by decide) ⟨1 - (X - 1) / (E - 1), (X - 1) / (E - 1), ?_, div_pos (by linarith) E1, by ring, P_ext ?_ ?_⟩
  · rw [sub_pos, div_lt_one E1]; linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b0, l0, q0]; field_simp; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b1, l1, q1]; field_simp; linarith

/-! ## One round -/

/-- **The right end goes out**, to a place that does not depend on `X`, `h`, `d`. -/
theorem sixGoalEndsThree_goOne {col : Fin 6 → Fin m} {τ : Set (Fin 6)} (h1 : 1 ∈ τ) (up : M * (E - X) < h * (E - 1)) :
    step5 χ 6 m col τ (fun _ => 1) (sixGoalEndsThreeCfg M Y E X h d) 1 = !₂[7 * E + 6 * (M * Y), 0] := by
  have hp := sixGoalEndsThree_inj N
  have hS := sixGoalEndsThree_view (col := col) (sixGoalEndsThree_seesOne N up)
  have out := (sixGoalEndsThree_disc N).2.2.2
  rw [fiveFlagFive_step h1]
  have e := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  generalize sixGoalEndsThreeCfg M Y E X h d = p at *
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  have MY : 0 < M * Y := by linarith
  have all : ∀ q ∈ sixGoalEndsThreeAll p 1, 0 ≤ q 0 ∧ q 0 < E ∧ q 1 ≤ 0 := fun q hq => by
    obtain ⟨j, j1, rfl⟩ := sixGoalEndsThree_mem.1 hq
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, a1]; exact ⟨le_rfl, by linarith, le_rfl⟩
    · exact absurd rfl j1
    · rw [q0, q1]; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [l0, l1]; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [k0, k1]; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [y0, y1]; exact ⟨by linarith, by linarith, by linarith⟩
  have m0 : p 0 ∈ sixGoalEndsThreeAll p 1 := sixGoalEndsThree_mem.2 ⟨0, by decide, rfl⟩
  have m5 : p 5 ∈ sixGoalEndsThreeAll p 1 := sixGoalEndsThree_mem.2 ⟨5, by decide, rfl⟩
  have hR : RightTerm (p 1) (sixGoalEndsThreeAll p 1) := fun q hq => Or.inl (by rw [b0]; exact (all q hq).2.1)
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
  have eA : insert (p 1) (sixGoalEndsThreeAll p 1) = Finset.univ.image p := by
    unfold sixGoalEndsThreeAll
    rw [← Finset.image_insert, Finset.insert_erase (Finset.mem_univ _)]
  have allA : ∀ q ∈ insert (p 1) (sixGoalEndsThreeAll p 1), 0 ≤ q 0 ∧ q 0 ≤ E ∧ q 1 ≤ 0 ∧ -(M * Y) ≤ q 1 := fun q hq => by
    rw [eA] at hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, a1]; exact ⟨le_rfl, by linarith, le_rfl, by linarith⟩
    · rw [b0, b1]; exact ⟨by linarith, le_rfl, le_rfl, by linarith⟩
    · rw [q0, q1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [l0, l1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [k0, k1]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [y0, y1]; exact ⟨by linarith, by linarith, by linarith, le_rfl⟩
  have hx : highOf (insert (p 1) (sixGoalEndsThreeAll p 1)) (fun q => q 0) = E := by
    rw [FiveFresh.highOf_eq (Finset.mem_insert_self _ _) fun q hq => by rw [b0]; exact (allA q hq).2.1, b0]
  have lx : lowOf (insert (p 1) (sixGoalEndsThreeAll p 1)) (fun q => q 0) = 0 := by
    rw [InnerPoint.lowOf_eq (Finset.mem_insert_of_mem m0) fun q hq => by rw [a0]; exact (allA q hq).1, a0]
  have hy : highOf (insert (p 1) (sixGoalEndsThreeAll p 1)) (fun q => q 1) = 0 := by
    rw [FiveFresh.highOf_eq (Finset.mem_insert_self _ _) fun q hq => by rw [b1]; exact (allA q hq).2.2.1, b1]
  have ly : lowOf (insert (p 1) (sixGoalEndsThreeAll p 1)) (fun q => q 1) = -(M * Y) := by
    rw [InnerPoint.lowOf_eq (Finset.mem_insert_of_mem m5) fun q hq => by rw [y1]; exact (allA q hq).2.2.2, y1]
  have card : (insert (p 1) (sixGoalEndsThreeAll p 1)).card = 6 := by rw [eA, Finset.card_image_of_injective _ hp]; simp
  unfold rule5By
  rw [hS, ite_eq_left (Or.inr hR)]
  unfold endRule5
  rw [ite_eq_left ⟨fun q hq => by rw [b0]; exact (all q hq).2.1.ne, fun q hq => by rw [b1]; exact (all q hq).2.2⟩, ite_eq_right hL, eL, ite_eq_left ⟨by rw [a1, b1], _, m5, by rw [y1, a1]; linarith, out⟩]
  unfold farR span
  rw [hx, lx, hy, ly, card]
  exact P_ext (by simp; ring) (by simp)

/-- **The left end rests**: it sees nobody outside the disc, and not all others are on the circle. -/
theorem sixGoalEndsThree_restZero {col : Fin 6 → Fin m} {τ : Set (Fin 6)} : step5 χ 6 m col τ (fun _ => 1) (sixGoalEndsThreeCfg M Y E X h d) 0 = sixGoalEndsThreeCfg M Y E X h d 0 := by
  by_cases h1 : (0 : Fin 6) ∈ τ
  swap
  · exact ite_eq_right h1
  have H := sixGoalEndsThree_pair N
  obtain ⟨⟨d2, c2⟩, ⟨d3, -⟩, d4, -⟩ := sixGoalEndsThree_disc N
  obtain ⟨s2, s5, -⟩ := sixGoalEndsThree_seesZero N
  have s1 : SeesOpaque (sixGoalEndsThreeCfg M Y E X h d) 0 1 := H.sees
  rw [fiveFlagFive_step h1]
  have e := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  generalize sixGoalEndsThreeCfg M Y E X h d = p at *
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  have all : ∀ q ∈ (globalView col p 0).image Prod.fst, 0 < q 0 ∧ q 1 ≤ 0 ∧ q 0 ≤ E ∧ (q 1 < 0 → InDisc (p 0) (p 1) q) ∧ (E ≤ q 0 → q = p 1) := fun q hq => by
    obtain ⟨j, j1, sj, rfl⟩ := mem_vis.1 hq
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl j1
    · rw [b0, b1]; exact ⟨by linarith, le_rfl, le_rfl, fun h => absurd h (lt_irrefl _), fun _ => rfl⟩
    · rw [q0, q1]; exact ⟨by linarith, by linarith, by linarith, fun _ => d2, fun h => by linarith⟩
    · rw [l0, l1]; exact ⟨by linarith, by linarith, by linarith, fun _ => d3, fun h => by linarith⟩
    · rw [k0, k1]; exact ⟨by linarith, by linarith, by linarith, fun _ => d4, fun h => by linarith⟩
    · exact absurd sj s5
  have m1 : p 1 ∈ (globalView col p 0).image Prod.fst := mem_vis.2 ⟨1, by decide, s1, rfl⟩
  have m2 : p 2 ∈ (globalView col p 0).image Prod.fst := mem_vis.2 ⟨2, by decide, s2, rfl⟩
  have hL : LeftTerm (p 0) ((globalView col p 0).image Prod.fst) := fun q hq => Or.inl (by rw [a0]; exact (all q hq).1)
  have eR : rightEnd ((globalView col p 0).image Prod.fst) = p 1 := by
    obtain ⟨l1', l2'⟩ := right_mem (S := (globalView col p 0).image Prod.fst) ⟨_, m1⟩
    exact (all _ l1').2.2.2.2 (by rw [← b0]; exact l2' _ m1)
  unfold rule5By
  rw [ite_eq_left (Or.inl hL)]
  unfold endRule5
  rw [ite_eq_left ⟨fun q hq => by rw [a0]; exact (all q hq).1.ne', fun q hq => by rw [a1]; exact (all q hq).2.1⟩, ite_eq_left hL, eR, ite_eq_right]
  swap
  · rintro ⟨-, q, hq, q1', o⟩
    exact o ((all q hq).2.2.2.1 (by rw [a1] at q1'; exact q1'))
  unfold endDest3
  refine ite_eq_right fun L => c2 (L.2.1 _ m2 (fun e => ?_) fun e => ?_).2
  · have := congrArg (fun x : P => x 0) e; simp only [q0, a0] at this; linarith
  · have := congrArg (fun x : P => x 0) e; simp only [q0, b0] at this; linarith

/-- **Robots `2` and `5` rest**, since each of them sees exactly one end. -/
theorem sixGoalEndsThree_restTwo {col : Fin 6 → Fin m} {τ : Set (Fin 6)} (hχ : Chooser χ) (on : h * (E - 1) = M * (E - X)) :
    step5 χ 6 m col τ (fun _ => 1) (sixGoalEndsThreeCfg M Y E X h d) 2 = sixGoalEndsThreeCfg M Y E X h d 2 ∧
      step5 χ 6 m col τ (fun _ => 1) (sixGoalEndsThreeCfg M Y E X h d) 5 = sixGoalEndsThreeCfg M Y E X h d 5 := by
  have H := sixGoalEndsThree_pair N
  have hp := sixGoalEndsThree_inj N
  obtain ⟨-, -, s2, s5⟩ := sixGoalEndsThree_seesZero N
  have out := (sixGoalEndsThree_disc N).2.2.2
  constructor
  · exact (pair_mid hχ hp H (fun _ => Or.inl rfl) (by decide) (by decide) (Or.inl s2)).resolve_right fun h => sixGoalEndsThree_blind N on h.2.1
  · refine (pair_mid hχ hp H (fun _ => Or.inl rfl) (by decide) (by decide) (Or.inr s5)).resolve_right fun h => out ?_
    rw [inDisc_iff (fiveQuiet_lt H)]; exact h.2.2.1

/-- What robot `3` asks of a pair of numbers: the place to which it would sink is good. -/
def sixGoalEndsThreeL (p : Config 6) (X h : ℝ) (w : ℝ × ℝ) : Prop := Good5 (sixGoalEndsThreeAll p 3) (p 3) !₂[X + w.1 * ((X - 1) / 3), -h - w.2 * ((X - 1) / 3)]

/-- What robot `4` asks of a pair of numbers: the place of the circle on which it would land is good. -/
def sixGoalEndsThreeB (p : Config 6) (X : ℝ) (w : ℝ × ℝ) : Prop := Good5 (sixGoalEndsThreeAll p 4) (p 4) (lower (p 0) (p 1) (X + w.1 * ((X - 1) / 3)))

/-- What `3` and `4` have in common. -/
theorem sixGoalEndsThree_mid {i : Fin 6} (hi : i = 3 ∨ i = 4) : leftEnd (sixGoalEndsThreeAll (sixGoalEndsThreeCfg M Y E X h d) i) = sixGoalEndsThreeCfg M Y E X h d 0 ∧
    rightEnd (sixGoalEndsThreeAll (sixGoalEndsThreeCfg M Y E X h d) i) = sixGoalEndsThreeCfg M Y E X h d 1 ∧
    horiz (sixGoalEndsThreeCfg M Y E X h d i) (sixGoalEndsThreeAll (sixGoalEndsThreeCfg M Y E X h d) i) = X - 1 ∧
    inward (sixGoalEndsThreeCfg M Y E X h d 0) (sixGoalEndsThreeCfg M Y E X h d 1) (sixGoalEndsThreeCfg M Y E X h d i) = 1 ∧ sixGoalEndsThreeCfg M Y E X h d i 0 = X := by
  have e := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, dis, din, -⟩ := N
  have big : 48 < E := by nlinarith
  generalize sixGoalEndsThreeCfg M Y E X h d = p at *
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  have i0 : p i 0 = X := by rcases hi with rfl | rfl <;> assumption
  have n0 : (0 : Fin 6) ≠ i := by rcases hi with rfl | rfl <;> decide
  have n1 : (1 : Fin 6) ≠ i := by rcases hi with rfl | rfl <;> decide
  have n2 : (2 : Fin 6) ≠ i := by rcases hi with rfl | rfl <;> decide
  have m0 := sixGoalEndsThree_mem.2 ⟨0, n0, (rfl : p 0 = p 0)⟩
  have m1 := sixGoalEndsThree_mem.2 ⟨1, n1, (rfl : p 1 = p 1)⟩
  have m2 := sixGoalEndsThree_mem.2 ⟨2, n2, (rfl : p 2 = p 2)⟩
  refine ⟨?_, ?_, ?_, ?_, i0⟩
  · obtain ⟨l1', l2'⟩ := left_mem (S := sixGoalEndsThreeAll p i) ⟨_, m0⟩
    have := l2' _ m0
    obtain ⟨j, -, e⟩ := sixGoalEndsThree_mem.1 l1'
    rw [← e, a0] at this
    rw [← e]
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals (exfalso; simp only [b0, q0, l0, k0, y0] at this; linarith)
  · obtain ⟨l1', l2'⟩ := right_mem (S := sixGoalEndsThreeAll p i) ⟨_, m1⟩
    have := l2' _ m1
    obtain ⟨j, -, e⟩ := sixGoalEndsThree_mem.1 l1'
    rw [← e, b0] at this
    rw [← e]
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; rw [a0] at this; linarith
    · rfl
    all_goals (exfalso; simp only [q0, l0, k0, y0] at this; linarith)
  · have a : |p 2 0 - p i 0| = X - 1 := by rw [q0, i0, abs_of_neg (by linarith)]; ring
    rw [Distinct.horiz_eq m2 (by rw [q0, i0]; exact X1.ne), a]
    intro r hr r0
    rw [a]
    obtain ⟨j, -, rfl⟩ := sixGoalEndsThree_mem.1 hr
    rw [i0] at r0 ⊢
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, abs_of_neg (by linarith)]; linarith
    · rw [b0, abs_of_pos (by linarith)]; linarith
    · rw [q0, abs_of_neg (by linarith)]; linarith
    · exact absurd l0 r0
    · exact absurd k0 r0
    · rw [y0, abs_of_pos (by linarith)]; linarith
  · unfold inward midX
    rw [ite_eq_right (by rw [a0, b0, i0]; linarith)]

/-- **Robot `3` sinks**: `4` is below it in its column. -/
theorem sixGoalEndsThree_goThree {col : Fin 6 → Fin m} {τ : Set (Fin 6)} (h1 : 3 ∈ τ) : step5 χ 6 m col τ (fun _ => 1) (sixGoalEndsThreeCfg M Y E X h d) 3 =
    !₂[X + (χ (sixGoalEndsThreeL (sixGoalEndsThreeCfg M Y E X h d) X h)).1 * ((X - 1) / 3), -h - (χ (sixGoalEndsThreeL (sixGoalEndsThreeCfg M Y E X h d) X h)).2 * ((X - 1) / 3)] := by
  have H := sixGoalEndsThree_pair N
  have hp := sixGoalEndsThree_inj N
  have hS := sixGoalEndsThree_view (col := col) (sixGoalEndsThree_seesThree N)
  obtain ⟨eL, eR, eh, ei, e0⟩ := sixGoalEndsThree_mid N (i := 3) (Or.inl rfl)
  obtain ⟨-, ⟨d3, c3⟩, -, d5⟩ := sixGoalEndsThree_disc N
  obtain ⟨n1, n2⟩ := mid_not_outer H (j := 3) (by decide) (by decide)
  have hT := fivePairRounds_mid (col := col) (t := 1) (Or.inl rfl) hp n1 n2
  rw [fl_one, hS] at hT
  rw [fiveFlagFive_step h1]
  have e := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
  unfold sixGoalEndsThreeL
  generalize sixGoalEndsThreeCfg M Y E X h d = p at *
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  have m4 : p 4 ∈ sixGoalEndsThreeAll p 3 := sixGoalEndsThree_mem.2 ⟨4, by decide, rfl⟩
  have m5 : p 5 ∈ sixGoalEndsThreeAll p 3 := sixGoalEndsThree_mem.2 ⟨5, by decide, rfl⟩
  have nc : ¬ Clean (p 0) (p 1) (sixGoalEndsThreeAll p 3) := fun h => by
    have n0 : p 5 ≠ p 0 := fun e => by have := congrArg (fun x : P => x 0) e; simp only [y0, a0] at this; linarith
    have n1 : p 5 ≠ p 1 := fun e => by have := congrArg (fun x : P => x 0) e; simp only [y0, b0] at this; linarith
    refine d5 (h.2 _ ⟨m5, n0, n1, by rw [y1, a1]; linarith, fun h => d5 ?_⟩)
    unfold OnCirc at h; unfold InDisc; exact h.le
  have ne : X - 1 ≤ near (p 3) (sixGoalEndsThreeAll p 3) := by
    obtain ⟨r, hr, e⟩ := lowOf_mem ⟨_, m4⟩ (fun q : P => dist q (p 3))
    unfold near; rw [← e]
    obtain ⟨j, j3, rfl⟩ := sixGoalEndsThree_mem.1 hr
    have c0 : |p j 0 - p 3 0| ≤ dist (p j) (p 3) := by
      rw [← Real.dist_eq]; exact (EuclideanSpace.dist_eq (p j) (p 3)) ▸ Real.le_sqrt_of_sq_le (by rw [Fin.sum_univ_two]; nlinarith [sq_nonneg (dist (p j 1) (p 3 1))])
    have c1 : |p j 1 - p 3 1| ≤ dist (p j) (p 3) := by
      rw [← Real.dist_eq]; exact (EuclideanSpace.dist_eq (p j) (p 3)) ▸ Real.le_sqrt_of_sq_le (by rw [Fin.sum_univ_two]; nlinarith [sq_nonneg (dist (p j 0) (p 3 0))])
    rw [l0] at c0
    rw [l1] at c1
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a0, abs_of_neg (by linarith)] at c0; linarith
    · rw [b0, abs_of_pos (by linarith)] at c0; linarith
    · rw [q0, abs_of_neg (by linarith)] at c0; linarith
    · exact absurd rfl j3
    · rw [k1, abs_of_neg (by linarith)] at c1; linarith
    · rw [y0, abs_of_pos (by linarith)] at c0; linarith
  unfold rule5By
  rw [hS, ite_eq_right hT, eL, eR]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨by rw [a1, b1], by rw [a0, b0]; linarith⟩), ite_eq_right (by rw [l1, a1]; linarith), ite_eq_right, ite_eq_right c3]
  swap
  · rintro (h | ⟨q, hq, q2, q5, h⟩)
    · rw [a1, l1] at h; linarith
    · obtain ⟨j, j3, rfl⟩ := sixGoalEndsThree_mem.1 hq
      rw [a1] at h
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact q2 rfl
      · exact q5 rfl
      · rw [q1] at h; linarith
      · rw [l1] at h; linarith
      · rw [k1] at h; linarith
      · rw [y1] at h; linarith
  unfold looseRule5By
  rw [ite_eq_right (not_not.2 d3), ite_eq_right fun h => nc h.1, ite_eq_left (Or.inl ⟨_, m4, by rw [k0, l0], by rw [k1, l1]; linarith⟩)]
  unfold sinkBy aim5
  have ef : (fun w : ℝ × ℝ => (!₂[p 3 0 + w.1 * (inward (p 0) (p 1) (p 3) * (horiz (p 3) (sixGoalEndsThreeAll p 3) / 3)), p 3 1 - w.2 * (min (near (p 3) (sixGoalEndsThreeAll p 3)) (horiz (p 3) (sixGoalEndsThreeAll p 3)) / 3)] : P)) =
      fun w => !₂[X + w.1 * ((X - 1) / 3), -h - w.2 * ((X - 1) / 3)] := by
    funext w; rw [ei, eh, min_eq_right ne, one_mul, l0, l1]
  exact congrArg (fun f : ℝ × ℝ → P => f (χ fun w => Good5 (sixGoalEndsThreeAll p 3) (p 3) (f w))) ef

/-- **Robot `4` goes down onto the circle**, in a column that it chooses as `3` does. -/
theorem sixGoalEndsThree_goFour {col : Fin 6 → Fin m} {τ : Set (Fin 6)} (h1 : 4 ∈ τ) (deep : d ^ 2 ≤ X * (E / 7 - X)) : step5 χ 6 m col τ (fun _ => 1) (sixGoalEndsThreeCfg M Y E X h d) 4 =
    lower (sixGoalEndsThreeCfg M Y E X h d 0) (sixGoalEndsThreeCfg M Y E X h d 1) (X + (χ (sixGoalEndsThreeB (sixGoalEndsThreeCfg M Y E X h d) X)).1 * ((X - 1) / 3)) := by
  have H := sixGoalEndsThree_pair N
  have hp := sixGoalEndsThree_inj N
  have hS := sixGoalEndsThree_view (col := col) (sixGoalEndsThree_seesFour N)
  obtain ⟨eL, eR, eh, ei, e0⟩ := sixGoalEndsThree_mid N (i := 4) (Or.inr rfl)
  obtain ⟨-, -, d4, d5⟩ := sixGoalEndsThree_disc N
  obtain ⟨n1, n2⟩ := mid_not_outer H (j := 4) (by decide) (by decide)
  have hT := fivePairRounds_mid (col := col) (t := 1) (Or.inl rfl) hp n1 n2
  rw [fl_one, hS] at hT
  rw [fiveFlagFive_step h1]
  have e := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨M7, X1, X2, Y3, YE, h0, hM, dM, dY, -, din, -⟩ := N
  have big : 48 < E := by nlinarith
  unfold sixGoalEndsThreeB
  generalize sixGoalEndsThreeCfg M Y E X h d = p at *
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, ⟨l0, l1⟩, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := e
  have lt : p 0 0 < p 1 0 := by rw [a0, b0]; linarith
  have c4 : ¬ OnCirc (p 0) (p 1) (p 4) := fun h => by
    rw [onCirc_iff lt, a0, a1, b0, k0, k1] at h
    nlinarith [mul_pos (by linarith : 0 < X) (by linarith : 0 < E)]
  have m5 : p 5 ∈ sixGoalEndsThreeAll p 4 := sixGoalEndsThree_mem.2 ⟨5, by decide, rfl⟩
  have nc : ¬ Clean (p 0) (p 1) (sixGoalEndsThreeAll p 4) := fun h => by
    have n0 : p 5 ≠ p 0 := fun e => by have := congrArg (fun x : P => x 0) e; simp only [y0, a0] at this; linarith
    have n1 : p 5 ≠ p 1 := fun e => by have := congrArg (fun x : P => x 0) e; simp only [y0, b0] at this; linarith
    refine d5 (h.2 _ ⟨m5, n0, n1, by rw [y1, a1]; linarith, fun h => d5 ?_⟩)
    unfold OnCirc at h; unfold InDisc; exact h.le
  have ne : (X - 1) / 3 ≤ gap (p 0) (p 1) (p 4) := by
    unfold gap radius midX
    rw [a0, a1, b0, k0, k1, abs_of_pos (by linarith), le_sub_comm]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [mul_pos (by linarith : 0 < X) (by linarith : 0 < E), mul_nonneg (sub_pos.2 X1).le (by linarith : 0 ≤ E), sq_nonneg (X - 1)]
  unfold rule5By
  rw [hS, ite_eq_right hT, eL, eR]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨by rw [a1, b1], lt⟩), ite_eq_right (by rw [k1, a1]; linarith), ite_eq_right, ite_eq_right c4]
  swap
  · rintro (h | ⟨q, hq, q2, q5, h⟩)
    · rw [a1, k1] at h; linarith
    · obtain ⟨j, j3, rfl⟩ := sixGoalEndsThree_mem.1 hq
      rw [a1] at h
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact q2 rfl
      · exact q5 rfl
      · rw [q1] at h; linarith
      · rw [l1] at h; linarith
      · rw [k1] at h; linarith
      · rw [y1] at h; linarith
  unfold looseRule5By
  rw [ite_eq_right (not_not.2 d4), ite_eq_right fun h => nc h.1, ite_eq_right]
  swap
  · rintro (⟨q, hq, h, h'⟩ | ⟨⟨q, hq, h, -⟩, -⟩)
    · obtain ⟨j, j3, rfl⟩ := sixGoalEndsThree_mem.1 hq
      rw [k0] at h
      rw [k1] at h'
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a0] at h; linarith
      · rw [b0] at h; linarith
      · rw [q0] at h; linarith
      · rw [l1] at h'; linarith
      · exact absurd rfl j3
      · rw [y0] at h; linarith
    · obtain ⟨j, j3, rfl⟩ := sixGoalEndsThree_mem.1 hq
      rw [k1] at h
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a1] at h; linarith
      · rw [b1] at h; linarith
      · rw [q1] at h; linarith
      · rw [l1] at h; linarith
      · exact absurd rfl j3
      · rw [y1] at h; linarith
  unfold downBy aim5
  have ef : (fun w : ℝ × ℝ => lower (p 0) (p 1) (p 4 0 + w.1 * (inward (p 0) (p 1) (p 4) * min (horiz (p 4) (sixGoalEndsThreeAll p 4) / 3) (gap (p 0) (p 1) (p 4))))) =
      fun w => lower (p 0) (p 1) (X + w.1 * ((X - 1) / 3)) := by
    funext w; rw [ei, eh, min_eq_left ne, one_mul, k0]
  exact congrArg (fun f : ℝ × ℝ → P => f (χ fun w => Good5 (sixGoalEndsThreeAll p 4) (p 4) (f w))) ef

end Places

/-! ## Almost every place on a line or on an arc is good -/

section Countable

variable {S : Finset P} {z : P} {g : ℝ → P}

/-- A linear equation that is not trivial has at most one solution. -/
theorem sixGoalEndsThree_lin {k l : ℝ} (h : k ≠ 0 ∨ l ≠ 0) : {t : ℝ | k * t + l = 0}.Countable := by
  by_cases k0 : k = 0
  · refine Set.countable_empty.mono fun t ht => ?_
    have ht : k * t + l = 0 := ht
    rw [k0, zero_mul, zero_add] at ht
    exact absurd ht (h.resolve_left fun h => h k0)
  · refine (Set.countable_singleton (-l / k)).mono fun t ht => ?_
    have ht : k * t + l = 0 := ht
    rw [Set.mem_singleton_iff, eq_div_iff k0]; linarith

/-- The three reasons for which a place is not good, each for countably many places of `g`. -/
theorem sixGoalEndsThree_good (hz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t 0 ≠ z 0)
    (h1 : ∀ e : ℝ × ℝ, e ≠ (0, 0) → {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ e.2 * (g t 0 - z 0) - e.1 * (g t 1 - z 1) = 0}.Countable)
    (h2 : ∀ q ∈ S, {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ q 1 = g t 1}.Countable)
    (h3 : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ turn q q' (g t) = 0}.Countable) : {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Good5 S z (g t)}.Countable := by
  have c1 : (⋃ e ∈ dirSet S z, {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ e.2 * (g t 0 - z 0) - e.1 * (g t 1 - z 1) = 0}).Countable := (dirSet_countable S z).biUnion fun e he => h1 e he.1
  have c2 : (⋃ q ∈ (S : Set P), {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ q 1 = g t 1}).Countable := S.countable_toSet.biUnion h2
  have c3 : (⋃ x ∈ {x : P × P | x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2}, {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ turn x.1 x.2 (g t) = 0}).Countable := by
    refine Set.Countable.biUnion ?_ fun x hx => h3 _ hx.1 _ hx.2.1 hx.2.2
    exact ((S ×ˢ S).countable_toSet).mono fun x hx => by simpa using (⟨hx.1, hx.2.1⟩ : x.1 ∈ S ∧ x.2 ∈ S)
  refine (c1.union (c2.union c3)).mono fun t ht' => ?_
  obtain ⟨ht, bad⟩ := ht'
  by_contra no
  simp only [Set.mem_union, not_or] at no
  obtain ⟨n1, n2, n3⟩ := no
  refine bad ⟨free5_of_dirs (hz t ht) fun e he h => n1 ?_, fun q hq h => n2 ?_, fun q hq q' hq' hne h => n3 ?_⟩
  · exact Set.mem_iUnion₂.2 ⟨e, he, ht, h⟩
  · exact Set.mem_iUnion₂.2 ⟨q, hq, ht, h⟩
  · exact Set.mem_iUnion₂.2 ⟨(q, q'), ⟨hq, hq', hne⟩, ht, h⟩

/-- **On an arc.** -/
theorem sixGoalEndsThree_arc (hg : Bent g) (hz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t 0 ≠ z 0) : {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Good5 S z (g t)}.Countable := by
  refine sixGoalEndsThree_good hz (fun e he => ?_) (fun q _ => ?_) fun q _ q' _ hne => ?_
  · refine (hg e.2 (-e.1) (e.2 * z 0 - e.1 * z 1) ?_).mono fun t ht => ?_
    swap
    · exact ⟨ht.1, by linarith [ht.2]⟩
    by_contra h; push Not at h
    exact he (Prod.ext (neg_eq_zero.1 h.2) h.1)
  · refine (hg 0 1 (q 1) (Or.inr one_ne_zero)).mono fun t ht => ?_
    exact ⟨ht.1, by linarith [ht.2]⟩
  · refine (hg (-(q' 1 - q 1)) (q' 0 - q 0) ((q' 0 - q 0) * q 1 - (q' 1 - q 1) * q 0) ?_).mono fun t ht => ?_
    · by_contra h; push Not at h
      exact hne (P_ext (by linarith [h.2]) (by linarith [h.1]))
    · have := ht.2; unfold turn at this; exact ⟨ht.1, by linarith⟩

/-- **On a line** `(x + t k, y + t l)` that starts in the column of `z`, not at `z`, that holds at most one robot in sight, and that is not a level with a robot in sight. -/
theorem sixGoalEndsThree_line {x y k l : ℝ} (k0 : k ≠ 0) (zx : z 0 = x) (zy : z 1 ≠ y) (lev : l ≠ 0 ∨ ∀ q ∈ S, q 1 ≠ y)
    (one : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → k * (q 1 - y) = l * (q 0 - x) → k * (q' 1 - y) = l * (q' 0 - x) → False) :
    {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Good5 S z !₂[x + t * k, y + t * l]}.Countable := by
  refine sixGoalEndsThree_good (g := fun t => !₂[x + t * k, y + t * l]) (fun t ht => ?_) (fun e he => ?_) (fun q hq => ?_) fun q hq q' hq' hne => ?_
  · simp only [Matrix.cons_val_zero]
    rw [zx]; intro h
    have : t * k = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact ht.1.ne' h
    · exact k0 h
  · refine (sixGoalEndsThree_lin (k := e.2 * k - e.1 * l) (l := e.1 * (z 1 - y)) ?_).mono fun t ht => ?_
    · by_contra h; push Not at h
      have e1 : e.1 = 0 := (mul_eq_zero.1 h.2).resolve_right (sub_ne_zero.2 zy)
      have e2 := h.1
      rw [e1, zero_mul, sub_zero] at e2
      exact he (Prod.ext e1 ((mul_eq_zero.1 e2).resolve_right k0))
    · have := ht.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zx] at this
      show (e.2 * k - e.1 * l) * t + e.1 * (z 1 - y) = 0
      linarith
  · refine (sixGoalEndsThree_lin (k := l) (l := y - q 1) ?_).mono fun t ht => ?_
    · exact lev.imp id fun h => sub_ne_zero.2 (h q hq).symm
    · have := ht.2
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      show l * t + (y - q 1) = 0
      linarith
  · refine (sixGoalEndsThree_lin (k := (q' 0 - q 0) * l - (q' 1 - q 1) * k) (l := (q' 0 - q 0) * (y - q 1) - (q' 1 - q 1) * (x - q 0)) ?_).mono fun t ht => ?_
    · by_contra h; push Not at h
      obtain ⟨h1, h2⟩ := h
      have h3 : (q' 0 - q 0) * (k * (q 1 - y) - l * (q 0 - x)) = 0 := by linear_combination -k * h2 + (x - q 0) * h1
      rcases mul_eq_zero.1 h3 with h | h
      · rw [h, zero_mul, zero_sub, neg_eq_zero] at h1
        exact hne (P_ext (by linarith) (by linarith [(mul_eq_zero.1 h1).resolve_right k0]))
      · exact one q hq q' hq' hne (by linarith) (by linarith)
    · have := ht.2
      unfold turn at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      show ((q' 0 - q 0) * l - (q' 1 - q 1) * k) * t + ((q' 0 - q 0) * (y - q 1) - (q' 1 - q 1) * (x - q 0)) = 0
      linarith

end Countable

/-! ## The numbers of a run -/

/-- The distance of the ends after the next way out. -/
def sixGoalEndsThreeW (M Y W : ℝ) : ℝ := 7 * W + 6 * (M * Y)

/-- The depth at which `3` hides the end at distance `E` from `2`. -/
def sixGoalEndsThreeH (M E X : ℝ) : ℝ := M * (1 - (X - 1) / (E - 1))

/-- **The configuration at the start of an epoch**: `4` is on the circle, and `3` waits on the line from `2` to the next place of the right end. -/
def sixGoalEndsThreeA (M Y W X : ℝ) : Config 6 := sixGoalEndsThreeCfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))

/-- **The same after the right end has gone out.** -/
def sixGoalEndsThreeG (M Y W X : ℝ) : Config 6 := sixGoalEndsThreeCfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))

/-- What holds at the start of an epoch if `k` more epochs are to come. -/
structure SixGoalEndsThreeInv (M Y : ℝ) (k : ℕ) (W X : ℝ) : Prop where
  M7 : 7 ≤ M
  Y3 : 3 ≤ Y
  YW : Y < W
  W10 : 10 * M ^ 2 ≤ W
  far : 7 ^ k * (W + M * Y) ≤ M ^ 2 * Y
  X1 : 1 < X
  Xk : (X - 1) * (4 / 3) ^ k ≤ 1

section Inv

variable {k : ℕ}

theorem SixGoalEndsThreeInv.X2 (I : SixGoalEndsThreeInv M Y k W X) : X ≤ 2 := by
  have h : (1 : ℝ) ≤ (4 / 3) ^ k := one_le_pow₀ (by norm_num)
  nlinarith [I.Xk, I.X1]

theorem SixGoalEndsThreeInv.WY (I : SixGoalEndsThreeInv M Y k W X) : W + M * Y ≤ M ^ 2 * Y := by
  have h : (1 : ℝ) ≤ 7 ^ k := one_le_pow₀ (by norm_num)
  have := I.far
  have : 0 < W + M * Y := by have := mul_pos (by linarith [I.M7] : 0 < M) (by linarith [I.Y3] : 0 < Y); linarith [I.YW, I.Y3]
  nlinarith [I.far]

/-- The depth of `4`. -/
theorem SixGoalEndsThreeInv.depth (I : SixGoalEndsThreeInv M Y k W X) : 2 * M < √(X * (W - X)) ∧ √(X * (W - X)) < M * Y ∧ √(X * (W - X)) ^ 2 = X * (W - X) := by
  have X2 := I.X2
  have WY := I.WY
  obtain ⟨M7, Y3, YW, W10, -, X1, -⟩ := I
  have M49 : 49 ≤ M ^ 2 := by nlinarith
  have MY : 0 < M * Y := mul_pos (by linarith) (by linarith)
  have p0 : 0 ≤ X * (W - X) := mul_nonneg (by linarith) (by linarith)
  refine ⟨Real.lt_sqrt_of_sq_lt ?_, (Real.sqrt_lt' MY).2 ?_, Real.sq_sqrt p0⟩
  · nlinarith [mul_nonneg (sub_pos.2 X1).le (by linarith : 0 ≤ W - X - 1)]
  · nlinarith [mul_le_mul_of_nonneg_right WY (by linarith : 0 ≤ Y), mul_nonneg (by linarith : 0 ≤ 2 - X) (by linarith : 0 ≤ W), mul_pos (by linarith : 0 < W) (by linarith : 0 < Y - 2)]

/-- The next distance of the ends. -/
theorem SixGoalEndsThreeInv.next (I : SixGoalEndsThreeInv M Y k W X) : 7 * W < sixGoalEndsThreeW M Y W := by
  unfold sixGoalEndsThreeW
  linarith [mul_pos (by linarith [I.M7] : 0 < M) (by linarith [I.Y3] : 0 < Y)]

/-- Robot `3` between the levels of `2` and of the ends. -/
theorem sixGoalEndsThree_depthThree (M7 : 7 ≤ M) (X1 : 1 < X) (X2 : X ≤ 2) (hE : 4 < E) : 0 < sixGoalEndsThreeH M E X ∧ sixGoalEndsThreeH M E X < M ∧ sixGoalEndsThreeH M E X * (E - 1) = M * (E - X) := by
  have E1 : 0 < E - 1 := by linarith
  have q0 : 0 < (X - 1) / (E - 1) := div_pos (by linarith) E1
  have q1 : (X - 1) / (E - 1) < 1 := (div_lt_one E1).2 (by linarith)
  unfold sixGoalEndsThreeH
  exact ⟨mul_pos (by linarith) (by linarith), by nlinarith, by field_simp; ring⟩

theorem SixGoalEndsThreeInv.big (I : SixGoalEndsThreeInv M Y k W X) : 490 ≤ W := by nlinarith [I.W10, I.M7]

theorem SixGoalEndsThreeInv.numA (I : SixGoalEndsThreeInv M Y k W X) : SixGoalEndsThreeNum M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X)) := by
  have B := I.big
  have N := I.next
  obtain ⟨d1, d2, d3⟩ := I.depth
  obtain ⟨h1, h2, -⟩ := sixGoalEndsThree_depthThree I.M7 I.X1 I.X2 (by linarith : 4 < sixGoalEndsThreeW M Y W)
  have WY := I.WY
  have MY := mul_pos (by linarith [I.M7] : 0 < M) (by linarith [I.Y3] : 0 < Y)
  exact ⟨I.M7, I.X1, I.X2, I.Y3, I.YW, h1, h2, d1, d2, d3.le, by nlinarith [I.W10, I.M7], by nlinarith [I.Y3, mul_le_mul_of_nonneg_left WY (by linarith [I.Y3] : 0 ≤ Y)]⟩

theorem SixGoalEndsThreeInv.numG (I : SixGoalEndsThreeInv M Y (k + 1) W X) : SixGoalEndsThreeNum M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X)) := by
  have B := I.big
  have N := I.next
  obtain ⟨d1, d2, d3⟩ := I.depth
  obtain ⟨h1, h2, -⟩ := sixGoalEndsThree_depthThree I.M7 I.X1 I.X2 (by linarith : 4 < sixGoalEndsThreeW M Y W)
  have MY := mul_pos (by linarith [I.M7] : 0 < M) (by linarith [I.Y3] : 0 < Y)
  have WY : sixGoalEndsThreeW M Y W ≤ M ^ 2 * Y := by
    have h : (1 : ℝ) ≤ 7 ^ k := one_le_pow₀ (by norm_num)
    have f := I.far
    rw [pow_succ] at f
    unfold sixGoalEndsThreeW
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith [I.YW, I.Y3] : 0 ≤ 7 * (W + M * Y))]
  refine ⟨I.M7, I.X1, I.X2, I.Y3, by linarith [I.YW], h1, h2, d1, d2, ?_, by nlinarith [I.W10, I.M7], by nlinarith [I.Y3, mul_le_mul_of_nonneg_left WY (by linarith [I.Y3] : 0 ≤ Y)]⟩
  rw [d3]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [I.X1])

/-- **Round one of an epoch**: only the right end is active. -/
theorem SixGoalEndsThreeInv.roundA (I : SixGoalEndsThreeInv M Y k W X) {col : Fin 6 → Fin m} : step5 χ 6 m col {1} (fun _ => 1) (sixGoalEndsThreeA M Y W X) = sixGoalEndsThreeG M Y W X := by
  have B := I.big
  have N := I.next
  have E1 : 0 < sixGoalEndsThreeW M Y W - 1 := by linarith
  have up : M * (W - X) < sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X * (W - 1) := by
    have e := (sixGoalEndsThree_depthThree I.M7 I.X1 I.X2 (by linarith : 4 < sixGoalEndsThreeW M Y W)).2.2
    refine lt_of_mul_lt_mul_right ?_ E1.le
    rw [show sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X * (W - 1) * (sixGoalEndsThreeW M Y W - 1) = sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X * (sixGoalEndsThreeW M Y W - 1) * (W - 1) by ring, e]
    have : 0 < M * ((sixGoalEndsThreeW M Y W - W) * (X - 1)) := mul_pos (by linarith [I.M7]) (mul_pos (by linarith) (by linarith [I.X1]))
    linarith
  have g := sixGoalEndsThree_goOne (χ := χ) (col := col) (τ := {1}) I.numA rfl up
  funext i
  have rest : ∀ i : Fin 6, i ≠ 1 → step5 χ 6 m col {1} (fun _ => 1) (sixGoalEndsThreeA M Y W X) i = sixGoalEndsThreeA M Y W X i := fun i hi => ite_eq_right (by simpa using hi)
  rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [rest 0 (by decide)]; rfl
  · exact g
  · rw [rest 2 (by decide)]; rfl
  · rw [rest 3 (by decide)]; rfl
  · rw [rest 4 (by decide)]; rfl
  · rw [rest 5 (by decide)]; rfl

/-- The second number for `3`, if `s` is the first one. -/
def sixGoalEndsThreeV (M Y W s : ℝ) : ℝ := 3 * M * (1 / (sixGoalEndsThreeW M Y W - 1) - (1 + s / 3) / (sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1))

/-- The second number that would bring `3` to the level of `2`. -/
def sixGoalEndsThreeF (M Y W : ℝ) : ℝ := 3 * M / (sixGoalEndsThreeW M Y W - 1)

/-- With these two numbers `3` comes onto the line from `2` to the next place `(E', 0)` of the right end. -/
theorem sixGoalEndsThree_landReal {E E' s : ℝ} (h1 : 0 < E - 1) (h2 : 0 < E' - 1) :
    -(M * (1 - (X - 1) / (E - 1))) - 3 * M * (1 / (E - 1) - (1 + s / 3) / (E' - 1)) * ((X - 1) / 3) = -(M * (1 - (X + s * ((X - 1) / 3) - 1) / (E' - 1))) := by
  generalize E - 1 = A at *
  generalize E' - 1 = B at *
  field_simp
  ring

theorem SixGoalEndsThreeInv.unitF (I : SixGoalEndsThreeInv M Y k W X) : 0 < sixGoalEndsThreeF M Y W ∧ sixGoalEndsThreeF M Y W < 1 := by
  have := I.next
  have B := I.big
  have : 0 < sixGoalEndsThreeW M Y W - 1 := by linarith
  exact ⟨div_pos (by linarith [I.M7]) this, (div_lt_one this).2 (by nlinarith [I.M7, I.W10])⟩

theorem SixGoalEndsThreeInv.unitV (I : SixGoalEndsThreeInv M Y k W X) {s : ℝ} (s0 : 0 < s) (s1 : s < 1) : 0 < sixGoalEndsThreeV M Y W s ∧ sixGoalEndsThreeV M Y W s < 1 := by
  have N := I.next
  have B := I.big
  have M0 : 0 < M := by linarith [I.M7]
  have MY := mul_pos M0 (by linarith [I.Y3] : 0 < Y)
  have E1 : 0 < sixGoalEndsThreeW M Y W - 1 := by linarith
  have E2 : 7 * (sixGoalEndsThreeW M Y W - 1) < sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1 := by
    rw [show sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) = 7 * sixGoalEndsThreeW M Y W + 6 * (M * Y) from rfl]; linarith
  have E3 : 0 < sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1 := by linarith
  have f := I.unitF.2
  have fe : sixGoalEndsThreeF M Y W = 3 * M * (1 / (sixGoalEndsThreeW M Y W - 1)) := by unfold sixGoalEndsThreeF; ring
  have q0 : 0 < (1 + s / 3) / (sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1) := div_pos (by linarith) E3
  constructor
  · refine mul_pos (by linarith) (sub_pos.2 ?_)
    rw [div_lt_div_iff₀ E3 E1]; nlinarith
  · unfold sixGoalEndsThreeV
    rw [mul_sub, ← fe]
    have := mul_pos (by linarith : 0 < 3 * M) q0
    linarith

/-- The four resting robots have the same places in two configurations with the same `M`, `Y`, `E`. -/
theorem sixGoalEndsThree_same (M Y E X h d X' h' d' : ℝ) : ∀ i : Fin 6, i ≠ 3 → i ≠ 4 → sixGoalEndsThreeCfg M Y E X h d i = sixGoalEndsThreeCfg M Y E X' h' d' i := by
  intro i i3 i4
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, -, -, ⟨y0, y1⟩⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨⟨a0', a1'⟩, ⟨b0', b1'⟩, ⟨q0', q1'⟩, -, -, ⟨y0', y1'⟩⟩ := sixGoalEndsThree_cfg M Y E X' h' d'
  rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_ext (a0.trans a0'.symm) (a1.trans a1'.symm)
  · exact P_ext (b0.trans b0'.symm) (b1.trans b1'.symm)
  · exact P_ext (q0.trans q0'.symm) (q1.trans q1'.symm)
  · exact absurd rfl i3
  · exact absurd rfl i4
  · exact P_ext (y0.trans y0'.symm) (y1.trans y1'.symm)

/-- **Round two of an epoch**: everybody else is active, `3` and `4` choose the same first number `s`, and `3` the second number `sixGoalEndsThreeV`. -/
theorem SixGoalEndsThreeInv.roundG (I : SixGoalEndsThreeInv M Y (k + 1) W X) (hχ : Chooser χ) {col : Fin 6 → Fin m} {s : ℝ}
    (c3 : χ (sixGoalEndsThreeL (sixGoalEndsThreeG M Y W X) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X)) = (s, sixGoalEndsThreeV M Y W s)) (c4 : (χ (sixGoalEndsThreeB (sixGoalEndsThreeG M Y W X) X)).1 = s) :
    step5 χ 6 m col {1}ᶜ (fun _ => 1) (sixGoalEndsThreeG M Y W X) = sixGoalEndsThreeA M Y (sixGoalEndsThreeW M Y W) (X + s * ((X - 1) / 3)) := by
  have N := I.numG
  have B := I.big
  have nx := I.next
  have E1 : 0 < sixGoalEndsThreeW M Y W - 1 := by linarith
  have MY := mul_pos (by linarith [I.M7] : 0 < M) (by linarith [I.Y3] : 0 < Y)
  have E3 : 0 < sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1 := by
    rw [show sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) = 7 * sixGoalEndsThreeW M Y W + 6 * (M * Y) from rfl]; linarith
  have on := (sixGoalEndsThree_depthThree I.M7 I.X1 I.X2 (by linarith : 4 < sixGoalEndsThreeW M Y W)).2.2
  obtain ⟨r2, r5⟩ := sixGoalEndsThree_restTwo (col := col) (τ := {1}ᶜ) N hχ on
  have r0 := sixGoalEndsThree_restZero (χ := χ) (col := col) (τ := {1}ᶜ) N
  have g3 := sixGoalEndsThree_goThree (χ := χ) (col := col) (τ := {1}ᶜ) N (by decide)
  have g4 := sixGoalEndsThree_goFour (χ := χ) (col := col) (τ := {1}ᶜ) N (by decide) (by rw [I.depth.2.2]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [I.X1]))
  have r1 : step5 χ 6 m col {1}ᶜ (fun _ => 1) (sixGoalEndsThreeG M Y W X) 1 = sixGoalEndsThreeG M Y W X 1 := ite_eq_right (by simp)
  funext i
  rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact r0.trans (sixGoalEndsThree_same _ _ _ _ _ _ _ _ _ 0 (by decide) (by decide))
  · exact r1.trans (sixGoalEndsThree_same _ _ _ _ _ _ _ _ _ 1 (by decide) (by decide))
  · exact r2.trans (sixGoalEndsThree_same _ _ _ _ _ _ _ _ _ 2 (by decide) (by decide))
  · refine g3.trans ?_
    rw [show sixGoalEndsThreeCfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X)) = sixGoalEndsThreeG M Y W X from rfl, c3]
    refine P_ext (by simp [sixGoalEndsThreeA, sixGoalEndsThreeCfg]) ?_
    simp only [sixGoalEndsThreeA, (sixGoalEndsThree_cfg _ _ _ _ _ _).2.2.2.1.2, Matrix.cons_val_one, Matrix.cons_val_fin_one, sixGoalEndsThreeH, sixGoalEndsThreeV]
    exact sixGoalEndsThree_landReal E1 E3
  · refine g4.trans ?_
    rw [show sixGoalEndsThreeCfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X)) = sixGoalEndsThreeG M Y W X from rfl, c4]
    obtain ⟨⟨a0, a1⟩, ⟨b0, -⟩, -⟩ := sixGoalEndsThree_cfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
    refine P_ext (by simp [sixGoalEndsThreeA, sixGoalEndsThreeCfg, lower]) ?_
    simp only [sixGoalEndsThreeA, (sixGoalEndsThree_cfg _ _ _ _ _ _).2.2.2.2.1.2, lower, Matrix.cons_val_one, Matrix.cons_val_fin_one, sixGoalEndsThreeG, radius, midX, a0, a1, b0]
    rw [zero_sub, abs_of_pos (by linarith)]
    congr 2; ring
  · exact r5.trans (sixGoalEndsThree_same _ _ _ _ _ _ _ _ _ 5 (by decide) (by decide))

/-- What holds after the epoch. -/
theorem SixGoalEndsThreeInv.step (I : SixGoalEndsThreeInv M Y (k + 1) W X) {s : ℝ} (s0 : 0 < s) (s1 : s < 1) : SixGoalEndsThreeInv M Y k (sixGoalEndsThreeW M Y W) (X + s * ((X - 1) / 3)) := by
  have nx := I.next
  have B := I.big
  have X1 := I.X1
  refine ⟨I.M7, I.Y3, by linarith [I.YW], by nlinarith [I.W10], ?_, by nlinarith, ?_⟩
  · have f := I.far
    rw [pow_succ] at f
    unfold sixGoalEndsThreeW; linarith
  · have f := I.Xk
    rw [pow_succ] at f
    have p0 : (0 : ℝ) < (4 / 3) ^ k := by positivity
    have : (X + s * ((X - 1) / 3) - 1) ≤ (X - 1) * (4 / 3) := by nlinarith
    calc _ ≤ (X - 1) * (4 / 3) * (4 / 3) ^ k := mul_le_mul_of_nonneg_right this p0.le
      _ ≤ 1 := by linarith

end Inv

/-! ## One choice for all rounds -/

section Table

/-- What a robot asks of the two numbers of the choice. -/
abbrev SixGoalEndsThreePred : Type := ℝ × ℝ → Prop

/-- No pair with the second number `x` is admitted. -/
def SixGoalEndsThreeFlat (Q : SixGoalEndsThreePred) (x : ℝ) : Prop := ∀ s, 0 < s → s < 1 → ¬ Q (s, x)

/-- The second numbers that `Q` excludes. -/
def sixGoalEndsThreeFlats (Q : SixGoalEndsThreePred) : Set ℝ := {x | (0 < x ∧ x < 1) ∧ SixGoalEndsThreeFlat Q x}

/-- **The numbers of the choice that a run needs**, `F`, and what they do not touch, `A`. -/
structure SixGoalEndsThreeTab (F : Set (SixGoalEndsThreePred × (ℝ × ℝ))) (A : Set SixGoalEndsThreePred) : Prop where
  count : F.Countable
  fn : ∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x.2 = y.2
  ok : ∀ x ∈ F, Unit2 x.2 ∧ x.1 x.2
  new : ∀ x ∈ F, x.1 ∉ A
  flat : ∀ x ∈ F, (sixGoalEndsThreeFlats x.1).Countable

variable {k : ℕ}

/-- What `3` asks in the second round of the epoch that starts with `W`, `X`. -/
def sixGoalEndsThreePL (M Y W X : ℝ) : SixGoalEndsThreePred := sixGoalEndsThreeL (sixGoalEndsThreeG M Y W X) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X)

/-- What `4` asks there. -/
def sixGoalEndsThreePB (M Y W X : ℝ) : SixGoalEndsThreePred := sixGoalEndsThreeB (sixGoalEndsThreeG M Y W X) X

/-- `4` does not use the second number. -/
theorem sixGoalEndsThree_oneNumber {s x x' : ℝ} : sixGoalEndsThreePB M Y W X (s, x) ↔ sixGoalEndsThreePB M Y W X (s, x') := Iff.rfl

/-- **All but countably many first numbers are good for `4`.** -/
theorem SixGoalEndsThreeInv.goodB (I : SixGoalEndsThreeInv M Y (k + 1) W X) (x : ℝ) : {s | s ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ sixGoalEndsThreePB M Y W X (s, x)}.Countable := by
  have N := I.numG
  have B := I.big
  have nx := I.next
  have X1 := I.X1
  have X2 := I.X2
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -, -, ⟨k0, k1⟩, -⟩ := sixGoalEndsThree_cfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  refine sixGoalEndsThree_arc (g := fun s => lower (sixGoalEndsThreeG M Y W X 0) (sixGoalEndsThreeG M Y W X 1) (X + s * ((X - 1) / 3))) (bent_lower (by linarith) fun s hs => ?_) fun s hs => ?_
  · unfold sixGoalEndsThreeG radius midX
    rw [a0, b0, sub_zero, div_pow, sq_abs]
    have : 0 ≤ s * ((X - 1) / 3) := mul_nonneg hs.1.le (by linarith)
    have : s * ((X - 1) / 3) ≤ 1 := by nlinarith [hs.2]
    nlinarith [mul_nonneg (by linarith : 0 ≤ X + s * ((X - 1) / 3)) (by linarith : 0 ≤ sixGoalEndsThreeW M Y W - (X + s * ((X - 1) / 3)))]
  · show X + s * ((X - 1) / 3) ≠ sixGoalEndsThreeG M Y W X 4 0
    unfold sixGoalEndsThreeG
    rw [k0]
    have := mul_pos hs.1 (by linarith : 0 < (X - 1) / 3)
    intro h; linarith

/-- The places that `3` sees, against a line that starts in its column. -/
theorem SixGoalEndsThreeInv.lineL (I : SixGoalEndsThreeInv M Y (k + 1) W X) {y l : ℝ} (hy : sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X ≠ -y)
    (lev : l ≠ 0 ∨ ∀ q ∈ sixGoalEndsThreeAll (sixGoalEndsThreeG M Y W X) 3, q 1 ≠ y)
    (one : ∀ q ∈ sixGoalEndsThreeAll (sixGoalEndsThreeG M Y W X) 3, (X - 1) / 3 * (q 1 - y) = l * (q 0 - X) → q = sixGoalEndsThreeG M Y W X 2) :
    {s | s ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Good5 (sixGoalEndsThreeAll (sixGoalEndsThreeG M Y W X) 3) (sixGoalEndsThreeG M Y W X 3) !₂[X + s * ((X - 1) / 3), y + s * l]}.Countable := by
  obtain ⟨-, -, -, ⟨l0, l1⟩, -⟩ := sixGoalEndsThree_cfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  refine sixGoalEndsThree_line (by linarith [I.X1]) l0 (fun h => hy ?_) lev fun q hq q' hq' hne h h' => hne ((one q hq h).trans (one q' hq' h').symm)
  have h : sixGoalEndsThreeG M Y W X 3 1 = y := h
  unfold sixGoalEndsThreeG at h
  rw [l1] at h; linarith

/-- **All but countably many first numbers `s` are good for `3`**, with the second number that brings it onto its next line. -/
theorem SixGoalEndsThreeInv.goodL (I : SixGoalEndsThreeInv M Y (k + 1) W X) : {s | s ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ sixGoalEndsThreePL M Y W X (s, sixGoalEndsThreeV M Y W s)}.Countable := by
  have N := I.numG
  have B := I.big
  have nx := I.next
  have X1 := I.X1
  have M0 : 0 < M := by linarith [I.M7]
  have MY := mul_pos M0 (by linarith [I.Y3] : 0 < Y)
  have E1 : 0 < sixGoalEndsThreeW M Y W - 1 := by linarith
  have E2 : sixGoalEndsThreeW M Y W < sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) := by
    rw [show sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) = 7 * sixGoalEndsThreeW M Y W + 6 * (M * Y) from rfl]; linarith
  have E3 : 0 < sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1 := by linarith
  have cf := sixGoalEndsThree_cfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  have K := I.lineL (y := -(M * (1 - (X - 1) / (sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1)))) (l := M * ((X - 1) / 3 / (sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1))) ?_ (Or.inl ?_) fun q hq e => ?_
  · refine K.mono fun s hs => ?_
    refine ⟨hs.1, fun h => hs.2 ?_⟩
    unfold sixGoalEndsThreePL sixGoalEndsThreeL
    convert h using 1
    refine P_ext rfl ?_
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, sixGoalEndsThreeH, sixGoalEndsThreeV]
    rw [sixGoalEndsThree_landReal E1 E3]
    ring
  · unfold sixGoalEndsThreeH
    rw [neg_neg]
    intro h
    have h := mul_left_cancel₀ M0.ne' h
    have : (X - 1) / (sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1) < (X - 1) / (sixGoalEndsThreeW M Y W - 1) := div_lt_div_of_pos_left (by linarith) E1 (by linarith)
    linarith
  · exact (mul_pos M0 (div_pos (by linarith) E3)).ne'
  · obtain ⟨j, j3, rfl⟩ := sixGoalEndsThree_mem.1 hq
    -- on the line the depth is `M (E' - x) / (E' - 1)`
    have e' : -(sixGoalEndsThreeG M Y W X j 1) * (sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1) = M * (sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - sixGoalEndsThreeG M Y W X j 0) := by
      generalize sixGoalEndsThreeG M Y W X j 1 = y at *
      generalize sixGoalEndsThreeG M Y W X j 0 = x at *
      generalize hA : sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) - 1 = A at *
      have hA' : sixGoalEndsThreeW M Y (sixGoalEndsThreeW M Y W) = A + 1 := by linarith
      rw [hA']
      have X0 : X - 1 ≠ 0 := by linarith
      field_simp at e
      linarith
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -, -, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := cf
    obtain ⟨M7, -, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
    rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; unfold sixGoalEndsThreeG at e'; rw [a0, a1] at e'; nlinarith
    · exfalso; unfold sixGoalEndsThreeG at e'; rw [b0, b1] at e'; nlinarith
    · rfl
    · exact absurd rfl j3
    · exfalso; unfold sixGoalEndsThreeG at e'; rw [k0, k1, neg_neg] at e'
      have := mul_lt_mul_of_pos_right (by linarith : M < √(X * (W - X))) E3
      have := mul_pos M0 (by linarith : 0 < X - 1)
      linarith
    · exfalso; unfold sixGoalEndsThreeG at e'; rw [y0, y1, neg_neg] at e'
      have := mul_lt_mul_of_pos_right (by linarith : M < M * Y) E3
      have := mul_pos M0 (by linarith : 0 < Y - 1)
      linarith

/-- **`3` accepts no pair that brings it to the level of `2`.** -/
theorem SixGoalEndsThreeInv.flatL (I : SixGoalEndsThreeInv M Y k W X) : SixGoalEndsThreeFlat (sixGoalEndsThreePL M Y W X) (sixGoalEndsThreeF M Y W) := by
  intro s _ _ h
  obtain ⟨-, -, ⟨-, q1⟩, -⟩ := sixGoalEndsThree_cfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  refine h.2.1 (sixGoalEndsThreeG M Y W X 2) (sixGoalEndsThree_mem.2 ⟨2, by decide, rfl⟩) ?_
  unfold sixGoalEndsThreeG
  rw [q1]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, sixGoalEndsThreeH, sixGoalEndsThreeF]
  have E1 : 0 < sixGoalEndsThreeW M Y W - 1 := by linarith [I.next, I.big]
  generalize sixGoalEndsThreeW M Y W - 1 = A at *
  field_simp
  ring

/-- **That is the only such second number**: any other one goes with almost every first number. -/
theorem SixGoalEndsThreeInv.onlyF (I : SixGoalEndsThreeInv M Y (k + 1) W X) {x : ℝ} (x0 : 0 < x) (x1 : x < 1) (h : SixGoalEndsThreeFlat (sixGoalEndsThreePL M Y W X) x) : x = sixGoalEndsThreeF M Y W := by
  by_contra ne
  have N := I.numG
  have X1 := I.X1
  have M0 : 0 < M := by linarith [I.M7]
  have E1 : 0 < sixGoalEndsThreeW M Y W - 1 := by linarith [I.next, I.big]
  have cf := sixGoalEndsThree_cfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  have st := mul_pos x0 (by linarith : 0 < (X - 1) / 3)
  have lvl : sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X + x * ((X - 1) / 3) ≠ M := by
    intro e
    refine ne ?_
    unfold sixGoalEndsThreeH at e
    unfold sixGoalEndsThreeF
    rw [eq_div_iff E1.ne']
    generalize sixGoalEndsThreeW M Y W - 1 = A at *
    field_simp at e
    have e : (X - 1) * (x * A) = (X - 1) * (3 * M) := by linarith
    exact mul_left_cancel₀ (by linarith) e
  have K := I.lineL (y := -sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X - x * ((X - 1) / 3)) (l := 0) (fun e => by linarith) (Or.inr fun q hq => ?_) fun q hq e => ?_
  · obtain ⟨s, hs, n1, -⟩ := RevisedThree.exists_off K Set.countable_empty
    refine h s hs.1 hs.2 ?_
    by_contra bad
    refine n1 ⟨hs, fun g => bad ?_⟩
    unfold sixGoalEndsThreePL sixGoalEndsThreeL
    rwa [mul_zero, add_zero] at g
  all_goals
    obtain ⟨j, j3, rfl⟩ := sixGoalEndsThree_mem.1 hq
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨q0, q1⟩, -, ⟨k0, k1⟩, ⟨y0, y1⟩⟩ := cf
    obtain ⟨M7, -, X2, Y3, YE, h0, hM, dM, dY, -, -, -⟩ := N
    have st' : x * ((X - 1) / 3) < 1 := by nlinarith
    have lv : sixGoalEndsThreeG M Y W X j 1 ≠ -sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X - x * ((X - 1) / 3) := by
      unfold sixGoalEndsThreeG
      rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a1]; intro e; linarith
      · rw [b1]; intro e; linarith
      · rw [q1]; intro e; exact lvl (by linarith)
      · exact absurd rfl j3
      · rw [k1]; intro e; linarith
      · rw [y1]; intro e; linarith
  · exact lv
  · rw [zero_mul] at e
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · exact absurd (by linarith) lv

/-- A rational place of the circle over the ends at distance `E`. -/
def sixGoalEndsThreeRat (E : ℝ) (q : ℚ) : ℝ := E / 2 * (1 + Real.cos (q * Real.pi))

/-- They are dense. -/
theorem sixGoalEndsThree_dense {E x x' : ℝ} (x0 : 0 < x) (h : x < x') (h' : x' < E) : ∃ q : ℚ, 0 ≤ Real.sin (q * Real.pi) ∧ x < sixGoalEndsThreeRat E q ∧ sixGoalEndsThreeRat E q < x' := by
  have E0 : 0 < E := by linarith
  have e : ∀ y : ℝ, E / 2 * (1 + (2 * y / E - 1)) = y := fun y => by field_simp; ring
  have r1 : -1 ≤ 2 * x / E - 1 := by have : 0 ≤ 2 * x / E := by positivity
                                     linarith
  have r3 : 2 * x / E - 1 < 2 * x' / E - 1 := by have := div_lt_div_of_pos_right (by linarith : 2 * x < 2 * x') E0; linarith
  have r2 : 2 * x' / E - 1 ≤ 1 := by have := (div_lt_iff₀ E0).2 (by linarith : 2 * x' < 2 * E); linarith
  have lt := Real.strictAntiOn_arccos (⟨r1, by linarith⟩ : 2 * x / E - 1 ∈ Set.Icc (-1 : ℝ) 1) ⟨by linarith, r2⟩ r3
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (div_lt_div_of_pos_right lt Real.pi_pos)
  rw [div_lt_iff₀ Real.pi_pos] at q1
  rw [lt_div_iff₀ Real.pi_pos] at q2
  have p0 : 0 ≤ (q : ℝ) * Real.pi := (Real.arccos_nonneg _).trans q1.le
  have p1 : (q : ℝ) * Real.pi ≤ Real.pi := q2.le.trans (Real.arccos_le_pi _)
  have c1 := Real.strictAntiOn_cos (⟨p0, p1⟩ : (q : ℝ) * Real.pi ∈ Set.Icc 0 Real.pi) ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ q2
  have c2 := Real.strictAntiOn_cos (⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ : Real.arccos (2 * x' / E - 1) ∈ Set.Icc 0 Real.pi) ⟨p0, p1⟩ q1
  rw [Real.cos_arccos r1 (by linarith)] at c1
  rw [Real.cos_arccos (by linarith) r2] at c2
  refine ⟨q, Real.sin_nonneg_of_nonneg_of_le_pi p0 p1, ?_, ?_⟩
  · rw [← e x]; exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
  · rw [← e x']; exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

/-- **`4` does not accept a rational place of the circle over the ends.** -/
theorem SixGoalEndsThreeInv.ratB (I : SixGoalEndsThreeInv M Y (k + 1) W X) {q : ℚ} (s0 : 0 ≤ Real.sin (q * Real.pi)) {s x : ℝ} (e : X + s * ((X - 1) / 3) = sixGoalEndsThreeRat (sixGoalEndsThreeW M Y W) q) :
    ¬ sixGoalEndsThreePB M Y W X (s, x) := by
  have N := I.numG
  have B := I.big
  have nx := I.next
  have E0 : 0 < sixGoalEndsThreeW M Y W := by linarith
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -, -, ⟨k0, k1⟩, -⟩ := sixGoalEndsThree_cfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))
  have o : ∀ z v : P, out z v 1 = v := fun z v => P_ext (by simp [out]) (by simp [out])
  intro g
  have g := g.1 (sixGoalEndsThreeG M Y W X 0) (sixGoalEndsThree_mem.2 ⟨0, by decide, rfl⟩) (sixGoalEndsThreeG M Y W X 1) (sixGoalEndsThree_mem.2 ⟨1, by decide, rfl⟩) 1 1 le_rfl le_rfl
  simp only [o] at g
  have low : √((|sixGoalEndsThreeW M Y W - 0| / 2) ^ 2 - (sixGoalEndsThreeRat (sixGoalEndsThreeW M Y W) q - (0 + sixGoalEndsThreeW M Y W) / 2) ^ 2) = sixGoalEndsThreeW M Y W / 2 * Real.sin (q * Real.pi) := by
    rw [sub_zero, abs_of_pos E0, zero_add, ← Real.sqrt_sq (mul_nonneg (by linarith : 0 ≤ sixGoalEndsThreeW M Y W / 2) s0)]
    congr 1
    unfold sixGoalEndsThreeRat
    linear_combination (sixGoalEndsThreeW M Y W / 2) ^ 2 * (Real.sin_sq_add_cos_sq (q * Real.pi)).symm
  have c1 := Real.neg_one_le_cos (q * Real.pi)
  have c2 := Real.cos_le_one (q * Real.pi)
  refine g ?_ ?_ ?_ ⟨⟨?_, ?_, ?_⟩, q, 1, ?_, ?_⟩
  all_goals simp only [sixGoalEndsThreeG, a0, a1, b0, b1, k1, lower, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, radius, midX, e]
  · intro h; linarith [N.dM, N.M7]
  · exact E0
  · unfold sixGoalEndsThreeRat; exact mul_nonneg (by linarith) (by linarith)
  · unfold sixGoalEndsThreeRat; nlinarith
  · rw [low]; have := mul_nonneg (by linarith : 0 ≤ sixGoalEndsThreeW M Y W / 2) s0; linarith
  · rw [sub_zero, abs_of_pos E0]; unfold sixGoalEndsThreeRat; push_cast; ring
  · rw [low, sub_zero, abs_of_pos E0]; push_cast; ring

/-- **What `4` asks differs from countably many given questions for all but countably many `X`.** -/
theorem sixGoalEndsThree_freshB {A : Set SixGoalEndsThreePred} (hA : A.Countable) : {X | SixGoalEndsThreeInv M Y (k + 1) W X ∧ sixGoalEndsThreePB M Y W X ∈ A}.Countable := by
  have one : ∀ Q ∈ A, {X | SixGoalEndsThreeInv M Y (k + 1) W X ∧ sixGoalEndsThreePB M Y W X = Q}.Countable := fun Q _ => by
    by_cases ex : ∃ X, SixGoalEndsThreeInv M Y (k + 1) W X ∧ sixGoalEndsThreePB M Y W X = Q
    swap
    · refine Set.countable_empty.mono fun X hX => ex ⟨X, hX⟩
    obtain ⟨X₀, I₀, h₀⟩ := ex
    have bad := I₀.goodB (1 / 2)
    rw [h₀] at bad
    have : ∀ q : ℚ, {X | (1 < X ∧ X < sixGoalEndsThreeRat (sixGoalEndsThreeW M Y W) q) ∧ 3 * ((sixGoalEndsThreeRat (sixGoalEndsThreeW M Y W) q - X) / (X - 1)) ∈ {s | s ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Q (s, 1 / 2)}}.Countable := fun q => by
      refine Set.MapsTo.countable_of_injOn (f := fun X => 3 * ((sixGoalEndsThreeRat (sixGoalEndsThreeW M Y W) q - X) / (X - 1))) (fun X hX => hX.2) (fun X hX X' hX' e => ?_) bad
      obtain ⟨⟨x1, x2⟩, -⟩ := hX
      obtain ⟨⟨x1', x2'⟩, -⟩ := hX'
      have e : 3 * ((sixGoalEndsThreeRat (sixGoalEndsThreeW M Y W) q - X) / (X - 1)) = 3 * ((sixGoalEndsThreeRat (sixGoalEndsThreeW M Y W) q - X') / (X' - 1)) := e
      have e := mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) e
      rw [div_eq_div_iff (by linarith) (by linarith)] at e
      have : (sixGoalEndsThreeRat (sixGoalEndsThreeW M Y W) q - 1) * (X' - X) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    refine (Set.countable_iUnion this).mono fun X hX => ?_
    obtain ⟨I, hQ⟩ := hX
    have X1 := I.X1
    obtain ⟨q, s0, q1, q2⟩ := sixGoalEndsThree_dense (E := sixGoalEndsThreeW M Y W) (x := X) (x' := X + (X - 1) / 3) (by linarith) (by linarith) (by linarith [I.X2, I.next, I.big])
    refine Set.mem_iUnion.2 ⟨q, ⟨X1, q1⟩, ⟨mul_pos (by norm_num) (div_pos (by linarith) (by linarith)), ?_⟩, ?_⟩
    · have : (sixGoalEndsThreeRat (sixGoalEndsThreeW M Y W) q - X) / (X - 1) < 1 / 3 := by rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    · rw [← hQ]
      refine I.ratB s0 ?_
      have : X - 1 ≠ 0 := by linarith
      field_simp; ring
  refine (hA.biUnion one).mono fun X hX => ?_
  exact Set.mem_iUnion₂.2 ⟨_, hX.2, hX.1, rfl⟩

end Table

/-! ## The numbers for all rounds of `K` epochs -/

section Plan

variable {k : ℕ}

theorem sixGoalEndsThree_iter {W : ℝ} (W0 : 0 < W) (MY : 0 < M * Y) (j : ℕ) : W ≤ (sixGoalEndsThreeW M Y)^[j] W := by
  induction j generalizing W with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have : W ≤ sixGoalEndsThreeW M Y W := by unfold sixGoalEndsThreeW; linarith
    exact this.trans (ih (by linarith))

theorem sixGoalEndsThree_antiF {W W' : ℝ} (M0 : 0 < M) (MY : 0 < M * Y) (h : 1 ≤ W) (h' : W < W') : 0 < sixGoalEndsThreeF M Y W' ∧ sixGoalEndsThreeF M Y W' < sixGoalEndsThreeF M Y W := by
  unfold sixGoalEndsThreeF sixGoalEndsThreeW
  exact ⟨div_pos (by linarith) (by linarith), div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)⟩

/-- The rounds of `k` epochs that start in `c 0`: first the right end alone, then all others. -/
def SixGoalEndsThreeRounds (χ : Choice) (col : Fin 6 → Fin m) (c : ℕ → Config 6) (k : ℕ) : Prop :=
  ∀ i, i < k → c (2 * i + 1) = step5 χ 6 m col {1} (fun _ => 1) (c (2 * i)) ∧ c (2 * i + 2) = step5 χ 6 m col {1}ᶜ (fun _ => 1) (c (2 * i + 1))

/-- The shape of the epoch `i`. -/
def SixGoalEndsThreeShape (M Y : ℝ) (c : ℕ → Config 6) (i : ℕ) : Prop :=
  ∃ j W X X', SixGoalEndsThreeInv M Y (j + 1) W X ∧ SixGoalEndsThreeInv M Y j (sixGoalEndsThreeW M Y W) X' ∧ c (2 * i) = sixGoalEndsThreeA M Y W X ∧ c (2 * i + 1) = sixGoalEndsThreeG M Y W X ∧
    c (2 * i + 2) = sixGoalEndsThreeA M Y (sixGoalEndsThreeW M Y W) X'

/-- **The numbers for `k` epochs exist**, and they need no question of a given countable set `A`. -/
theorem sixGoalEndsThree_table : ∀ (k : ℕ) {W X : ℝ} {A : Set SixGoalEndsThreePred}, A.Countable → SixGoalEndsThreeInv M Y k W X → (0 < k → sixGoalEndsThreePB M Y W X ∉ A) →
    (∀ j, j < k → ∀ Q ∈ A, ¬ SixGoalEndsThreeFlat Q (sixGoalEndsThreeF M Y ((sixGoalEndsThreeW M Y)^[j] W))) →
    ∃ F, SixGoalEndsThreeTab F A ∧ ∀ χ, Chooser χ → (∀ x ∈ F, χ x.1 = x.2) → ∀ (m : ℕ) (col : Fin 6 → Fin m) (c : ℕ → Config 6), c 0 = sixGoalEndsThreeA M Y W X → SixGoalEndsThreeRounds χ col c k →
      ∀ i, i < k → SixGoalEndsThreeShape M Y c i := by
  intro k
  induction k with
  | zero =>
    intro W X A _ _ _ _
    exact ⟨∅, ⟨Set.countable_empty, fun x hx => hx.elim, fun x hx => hx.elim, fun x hx => hx.elim, fun x hx => hx.elim⟩, fun _ _ _ _ _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro W X A hA I hB hF
    have M0 : 0 < M := by linarith [I.M7]
    have MY := mul_pos M0 (by linarith [I.Y3] : 0 < Y)
    have B := I.big
    have nx := I.next
    have X1 := I.X1
    set L := sixGoalEndsThreePL M Y W X with hL
    set Q := sixGoalEndsThreePB M Y W X with hQ
    have hA' : (insert L (insert Q A)).Countable := (hA.insert Q).insert L
    -- `4` excludes no second number, `3` just one
    have noB : ∀ x, ¬ SixGoalEndsThreeFlat Q x := fun x h => by
      obtain ⟨s, hs, n1, -⟩ := RevisedThree.exists_off (I.goodB x) Set.countable_empty
      exact n1 ⟨hs, h s hs.1 hs.2⟩
    have LA : L ∉ A := fun h => hF 0 (Nat.succ_pos k) L h I.flatL
    have LQ : L ≠ Q := fun h => noB (sixGoalEndsThreeF M Y W) (by rw [← h]; exact I.flatL)
    have QA : Q ∉ A := hB (Nat.succ_pos k)
    have bad : {X' | 0 < k ∧ SixGoalEndsThreeInv M Y k (sixGoalEndsThreeW M Y W) X' ∧ sixGoalEndsThreePB M Y (sixGoalEndsThreeW M Y W) X' ∈ insert L (insert Q A)}.Countable := by
      rcases k with - | k
      · exact Set.countable_empty.mono fun X' h => absurd h.1 (lt_irrefl 0)
      · exact (sixGoalEndsThree_freshB hA').mono fun X' h => h.2
    have bad' : {s : ℝ | X + s * ((X - 1) / 3) ∈ {X' | 0 < k ∧ SixGoalEndsThreeInv M Y k (sixGoalEndsThreeW M Y W) X' ∧ sixGoalEndsThreePB M Y (sixGoalEndsThreeW M Y W) X' ∈ insert L (insert Q A)}}.Countable :=
      bad.preimage fun s s' h => mul_right_cancel₀ (by linarith : (X - 1) / 3 ≠ 0) (add_left_cancel (h : X + s * ((X - 1) / 3) = X + s' * ((X - 1) / 3)))
    obtain ⟨s, hs, n1, n2⟩ := RevisedThree.exists_off (I.goodL.union (I.goodB (1 / 2))) bad'
    have gL : L (s, sixGoalEndsThreeV M Y W s) := by
      by_contra h; exact n1 (Or.inl ⟨hs, h⟩)
    have gQ : Q (s, 1 / 2) := by
      by_contra h; exact n1 (Or.inr ⟨hs, h⟩)
    have I' := I.step hs.1 hs.2
    obtain ⟨F, T, R⟩ := ih hA' I' (fun h0 h => n2 ⟨h0, I', h⟩) fun j hj P hP => by
      have lt : W < (sixGoalEndsThreeW M Y)^[j] (sixGoalEndsThreeW M Y W) := by
        have := sixGoalEndsThree_iter (M := M) (Y := Y) (by linarith : 0 < sixGoalEndsThreeW M Y W) MY j
        linarith
      rcases hP with rfl | rfl | hP
      · intro h
        obtain ⟨f0, f1⟩ := sixGoalEndsThree_antiF M0 MY (by linarith) lt
        exact f1.ne (I.onlyF f0 (f1.trans I.unitF.2) h)
      · exact noB _
      · have := hF (j + 1) (by omega) P hP
        rwa [Function.iterate_succ_apply] at this
    have nL : ∀ x ∈ F, x.1 ≠ L := fun x hx h => T.new x hx (Or.inl h)
    have nQ : ∀ x ∈ F, x.1 ≠ Q := fun x hx h => T.new x hx (Or.inr (Or.inl h))
    refine ⟨insert (L, (s, sixGoalEndsThreeV M Y W s)) (insert (Q, (s, 1 / 2)) F), ⟨(T.count.insert _).insert _, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro x (rfl | rfl | hx) y (rfl | rfl | hy) h
      · rfl
      · exact absurd h LQ
      · exact absurd h.symm (nL y hy)
      · exact absurd h.symm LQ
      · rfl
      · exact absurd h.symm (nQ y hy)
      · exact absurd h (nL x hx)
      · exact absurd h (nQ x hx)
      · exact T.fn x hx y hy h
    · rintro x (rfl | rfl | hx)
      · exact ⟨⟨hs, I.unitV hs.1 hs.2⟩, gL⟩
      · exact ⟨⟨hs, by norm_num, by norm_num⟩, gQ⟩
      · exact T.ok x hx
    · rintro x (rfl | rfl | hx)
      · exact LA
      · exact QA
      · exact fun h => T.new x hx (Or.inr (Or.inr h))
    · rintro x (rfl | rfl | hx)
      · exact (Set.countable_singleton (sixGoalEndsThreeF M Y W)).mono fun x h => I.onlyF h.1.1 h.1.2 h.2
      · exact Set.countable_empty.mono fun x h => noB x h.2
      · exact T.flat x hx
    · intro χ hχ ag m col c c0 hc i hi
      have a3 : χ L = (s, sixGoalEndsThreeV M Y W s) := ag _ (Or.inl rfl)
      have a4 : χ Q = (s, 1 / 2) := ag _ (Or.inr (Or.inl rfl))
      obtain ⟨h1, h2⟩ := hc 0 (Nat.succ_pos k)
      have c1 : c 1 = sixGoalEndsThreeG M Y W X := h1.trans (by rw [Nat.mul_zero, c0]; exact I.roundA)
      have c2 : c 2 = sixGoalEndsThreeA M Y (sixGoalEndsThreeW M Y W) (X + s * ((X - 1) / 3)) := h2.trans (by
        rw [Nat.mul_zero, Nat.zero_add, c1]
        exact I.roundG hχ a3 (by rw [show sixGoalEndsThreeB (sixGoalEndsThreeG M Y W X) X = Q from rfl, a4]))
      rcases i with - | i
      · exact ⟨k, W, X, _, I, I', c0, c1, c2⟩
      · obtain ⟨j, W₁, X₁, X₂, J, J', e0, e1, e2⟩ := R χ hχ (fun x hx => ag x (Or.inr (Or.inr hx))) m col (fun r => c (r + 2)) c2 (fun i hi => hc (i + 1) (by omega)) i (by omega)
        exact ⟨j, W₁, X₁, X₂, J, J', e0, e1, e2⟩

/-- Off a countable set there is a number in every open interval. -/
theorem sixGoalEndsThree_off {A : Set ℝ} (hA : A.Countable) {x y : ℝ} (h : x < y) : ∃ z, x < z ∧ z < y ∧ z ∉ A := by
  obtain ⟨t, ht, n1, -⟩ := RevisedThree.exists_off (B := {t | x + t * (y - x) ∈ A}) (hA.preimage fun s s' h' => mul_right_cancel₀ (by linarith : y - x ≠ 0) (add_left_cancel (h' : x + s * (y - x) = x + s' * (y - x)))) Set.countable_empty
  exact ⟨x + t * (y - x), by linarith [mul_pos ht.1 (sub_pos.2 h)], by nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 h)], n1⟩

/-- **A start for `K` epochs**, with numbers for questions that are not in a given countable set `A`. -/
theorem sixGoalEndsThree_start (K : ℕ) {A : Set SixGoalEndsThreePred} (hA : A.Countable) (hf : ∀ Q ∈ A, (sixGoalEndsThreeFlats Q).Countable) :
    ∃ (M Y W X : ℝ) (F : Set (SixGoalEndsThreePred × (ℝ × ℝ))), SixGoalEndsThreeInv M Y K W X ∧ SixGoalEndsThreeTab F A ∧ ∀ χ, Chooser χ → (∀ x ∈ F, χ x.1 = x.2) → ∀ (m : ℕ) (col : Fin 6 → Fin m) (c : ℕ → Config 6),
      c 0 = sixGoalEndsThreeA M Y W X → SixGoalEndsThreeRounds χ col c K → ∀ i, i < K → SixGoalEndsThreeShape M Y c i := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 7 ^ K := ⟨_, rfl⟩
  have a1 : 1 ≤ a := by rw [ha]; exact one_le_pow₀ (by norm_num)
  have aa : a ≤ a ^ 2 := by nlinarith
  have M0 : 0 < 7 * a := by linarith
  have MY : 0 < 7 * a * (20 * a) := by positivity
  have injW : Function.Injective (sixGoalEndsThreeW (7 * a) (20 * a)) := fun x y h => by unfold sixGoalEndsThreeW at h; linarith
  -- the right end starts where no level of `2` in the run is excluded by a question of `A`
  have c1 : {W | 1 < W ∧ ∃ j : ℕ, ∃ Q ∈ A, sixGoalEndsThreeF (7 * a) (20 * a) ((sixGoalEndsThreeW (7 * a) (20 * a))^[j] W) ∈ sixGoalEndsThreeFlats Q}.Countable := by
    have one : ∀ j : ℕ, ∀ Q ∈ A, {W | 1 < W ∧ sixGoalEndsThreeF (7 * a) (20 * a) ((sixGoalEndsThreeW (7 * a) (20 * a))^[j] W) ∈ sixGoalEndsThreeFlats Q}.Countable := fun j Q hQ => by
      refine Set.MapsTo.countable_of_injOn (f := fun W => sixGoalEndsThreeF (7 * a) (20 * a) ((sixGoalEndsThreeW (7 * a) (20 * a))^[j] W)) (fun W hW => hW.2) (fun W hW W' hW' e => ?_) (hf Q hQ)
      refine injW.iterate j ?_
      have g1 := sixGoalEndsThree_iter (M := 7 * a) (Y := 20 * a) (by linarith [hW.1] : 0 < W) MY j
      have g2 := sixGoalEndsThree_iter (M := 7 * a) (Y := 20 * a) (by linarith [hW'.1] : 0 < W') MY j
      rcases lt_trichotomy ((sixGoalEndsThreeW (7 * a) (20 * a))^[j] W) ((sixGoalEndsThreeW (7 * a) (20 * a))^[j] W') with l | l | l
      · exact absurd e (sixGoalEndsThree_antiF M0 MY (by linarith [hW.1]) l).2.ne'
      · exact l
      · exact absurd e (sixGoalEndsThree_antiF M0 MY (by linarith [hW'.1]) l).2.ne
    refine (Set.countable_iUnion fun j => hA.biUnion (one j)).mono fun W hW => ?_
    obtain ⟨h1, j, Q, hQ, h⟩ := hW
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨Q, hQ, h1, h⟩⟩
  obtain ⟨W, W1, W2, nW⟩ := sixGoalEndsThree_off c1 (x := 490 * a ^ 2) (y := 539 * a ^ 2) (by nlinarith)
  have W3 : 490 ≤ W := by nlinarith
  have p0 : (0 : ℝ) < (4 / 3) ^ K := by positivity
  have inv : ∀ X, 1 < X → X < 1 + 1 / (4 / 3) ^ K → SixGoalEndsThreeInv (7 * a) (20 * a) K W X := fun X x1 x2 =>
    ⟨by linarith, by linarith, by nlinarith, by nlinarith, by
      rw [← ha]
      have : a * W ≤ a * (539 * a ^ 2) := mul_le_mul_of_nonneg_left W2.le (by linarith)
      have a3 : 0 < a ^ 3 := by positivity
      nlinarith, x1, by
      have := (lt_div_iff₀ p0).1 (by linarith : X - 1 < 1 / (4 / 3) ^ K)
      exact this.le⟩
  have c2 : {X | 0 < K ∧ SixGoalEndsThreeInv (7 * a) (20 * a) K W X ∧ sixGoalEndsThreePB (7 * a) (20 * a) W X ∈ A}.Countable := by
    rcases K with - | K
    · exact Set.countable_empty.mono fun X' h => absurd h.1 (lt_irrefl 0)
    · exact (sixGoalEndsThree_freshB hA).mono fun X' h => h.2
  obtain ⟨X, x1, x2, nX⟩ := sixGoalEndsThree_off c2 (x := 1) (y := 1 + 1 / (4 / 3) ^ K) (by linarith [one_div_pos.2 p0])
  have I := inv X x1 x2
  obtain ⟨F, T, R⟩ := sixGoalEndsThree_table K hA I (fun h0 h => nX ⟨h0, I, h⟩) fun j _ Q hQ h => by
    have g := sixGoalEndsThree_iter (M := 7 * a) (Y := 20 * a) (by linarith : 0 < W) MY j
    refine nW ⟨by linarith, j, Q, hQ, ⟨?_, ?_⟩, h⟩
    · exact (sixGoalEndsThree_antiF M0 MY (by linarith : 1 ≤ (sixGoalEndsThreeW (7 * a) (20 * a))^[j] W - 1) (sub_one_lt _)).1
    · rcases g.eq_or_lt with g | g
      · rw [← g]; exact I.unitF.2
      · exact (sixGoalEndsThree_antiF M0 MY (by linarith) g).2.trans I.unitF.2
  exact ⟨_, _, W, X, F, I, T, R⟩

/-- **One choice for all `K`**: with it there is for each `K` a start from which `K` epochs have the shape above. -/
theorem sixGoalEndsThree_choice : ∃ χ, Chooser χ ∧ ∀ K : ℕ, ∃ M Y W X : ℝ, SixGoalEndsThreeInv M Y K W X ∧ ∀ (m : ℕ) (col : Fin 6 → Fin m) (c : ℕ → Config 6),
    c 0 = sixGoalEndsThreeA M Y W X → SixGoalEndsThreeRounds χ col c K → ∀ i, i < K → SixGoalEndsThreeShape M Y c i := by
  let S := {A : Set SixGoalEndsThreePred // A.Countable ∧ ∀ Q ∈ A, (sixGoalEndsThreeFlats Q).Countable}
  have st : ∀ (K : ℕ) (A : S), _ := fun K A => sixGoalEndsThree_start K A.2.1 A.2.2
  choose M Y W X F hI hT hR using st
  let D : ℕ → S := fun K => Nat.rec ⟨∅, Set.countable_empty, fun Q hQ => hQ.elim⟩ (fun K A => ⟨A.1 ∪ Prod.fst '' F K A, A.2.1.union ((hT K A).count.image _), by
    rintro Q (hQ | ⟨x, hx, rfl⟩)
    · exact A.2.2 Q hQ
    · exact (hT K A).flat x hx⟩) K
  have Ds : ∀ K, (D (K + 1)).1 = (D K).1 ∪ Prod.fst '' F K (D K) := fun K => rfl
  have Dm : ∀ {K K'}, K ≤ K' → (D K).1 ⊆ (D K').1 := fun {K K'} h => by
    induction K', h using Nat.le_induction with
    | base => exact subset_rfl
    | succ K' _ ih => rw [Ds]; exact ih.trans Set.subset_union_left
  have sep : ∀ {K K'}, K < K' → ∀ x ∈ F K (D K), ∀ y ∈ F K' (D K'), x.1 ≠ y.1 := fun {K K'} h x hx y hy e =>
    (hT K' (D K')).new y hy (Dm h (by rw [Ds, ← e]; exact Or.inr ⟨x, hx, rfl⟩))
  have fn : ∀ {K K'}, ∀ x ∈ F K (D K), ∀ y ∈ F K' (D K'), x.1 = y.1 → x.2 = y.2 := fun {K K'} x hx y hy e => by
    rcases lt_trichotomy K K' with h | rfl | h
    · exact absurd e (sep h x hx y hy)
    · exact (hT K (D K)).fn x hx y hy e
    · exact absurd e.symm (sep h y hy x hx)
  let χ : Choice := fun Q => if h : ∃ w, ∃ K, (Q, w) ∈ F K (D K) then h.choose else chooseTwo Q
  have hχ : Chooser χ := by
    constructor
    · intro Q
      by_cases h : ∃ w, ∃ K, (Q, w) ∈ F K (D K)
      · rw [show χ Q = h.choose from dite_eq_left h]
        obtain ⟨K, hK⟩ := h.choose_spec
        exact ((hT K (D K)).ok _ hK).1
      · rw [show χ Q = chooseTwo Q from dite_eq_right h]; exact chooseTwo_unit Q
    · intro Q ex
      by_cases h : ∃ w, ∃ K, (Q, w) ∈ F K (D K)
      · rw [show χ Q = h.choose from dite_eq_left h]
        obtain ⟨K, hK⟩ := h.choose_spec
        exact ((hT K (D K)).ok _ hK).2
      · rw [show χ Q = chooseTwo Q from dite_eq_right h]; exact chooseTwo_spec ex
  refine ⟨χ, hχ, fun K => ⟨_, _, _, _, hI K (D K), hR K (D K) χ hχ fun x hx => ?_⟩⟩
  have h : ∃ w, ∃ K, (x.1, w) ∈ F K (D K) := ⟨x.2, K, hx⟩
  rw [show χ x.1 = h.choose from dite_eq_left h]
  obtain ⟨K', hK⟩ := h.choose_spec
  exact fn _ hK x hx rfl

end Plan

/-! ## The runs, and what they refute -/

section Runs

variable {k K : ℕ}

/-- In these configurations exactly `2`, `3`, `4` are in the disc over the ends. -/
theorem sixGoalEndsThree_in (N : SixGoalEndsThreeNum M Y E X h d) : sixGoalEndsExitIn (sixGoalEndsThreeCfg M Y E X h d) 0 1 = {2, 3, 4} := by
  obtain ⟨⟨d2, -⟩, ⟨d3, -⟩, d4, d5⟩ := sixGoalEndsThree_disc N
  ext i
  unfold sixGoalEndsExitIn
  rw [Finset.mem_filter, fiveQuiet_inner]
  rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => absurd rfl h.1.1, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd rfl h.1.2, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨by decide, d2⟩⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨by decide, d3⟩⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨by decide, d4⟩⟩
  · exact ⟨fun h => absurd h.2 d5, fun h => absurd h (by decide)⟩

/-- **They are not `Goal3`**, whatever the colours are: `5` is outside the disc. -/
theorem sixGoalEndsThree_notGoal {col : Fin 6 → Fin m} (N : SixGoalEndsThreeNum M Y E X h d) : ¬ Goal3 6 m col (sixGoalEndsThreeCfg M Y E X h d) := by
  have H := sixGoalEndsThree_pair N
  have d5 := (sixGoalEndsThree_disc N).2.2.2
  have no : ∀ a b, ¬ InnerPoint.Diam (sixGoalEndsThreeCfg M Y E X h d) a b := fun a b D => by
    have E0 : 0 < E := by linarith [N.YE, N.Y3]
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, -⟩ := sixGoalEndsThree_cfg M Y E X h d
    generalize sixGoalEndsThreeCfg M Y E X h d = p at *
    have le : ∀ i, p i 1 ≤ 0 := fun i => by
      by_cases i0 : i = 0
      · rw [i0, a1]
      by_cases i1 : i = 1
      · rw [i1, b1]
      have := H.low i i0 i1
      linarith
    have in0 : 0 = a ∨ 0 = b := by
      by_contra h; push Not at h
      linarith [(D.below 0 h.1 h.2).1, le a]
    have in1 : 1 = a ∨ 1 = b := by
      by_contra h; push Not at h
      linarith [(D.below 1 h.1 h.2).1, le a]
    have lt := D.left
    rcases in0 with rfl | rfl <;> rcases in1 with h1 | h1
    · exact absurd h1 (by decide)
    · subst h1; exact d5 (D.below 5 (by decide) (by decide)).2
    · rw [← h1, a0, b0] at lt; linarith
    · exact absurd h1 (by decide)
  rintro (⟨a, b, D, -⟩ | ⟨-, a, b, D, -⟩) <;> exact no a b D

/-- What a round does between two such configurations: no end goes in, and nobody lands outside. -/
theorem sixGoalEndsThree_round {E' X' h' d' : ℝ} (N : SixGoalEndsThreeNum M Y E X h d) (N' : SixGoalEndsThreeNum M Y E' X' h' d') (le : E ≤ E') :
    ¬ Departure (sixGoalEndsThreeCfg M Y E X h d) (sixGoalEndsThreeCfg M Y E' X' h' d') ∧
      ∀ z ∈ fiveQuietInner (0 : Fin 6) 1, sixGoalEndsThreeCfg M Y E' X' h' d' z ≠ sixGoalEndsThreeCfg M Y E X h d z → InDisc (sixGoalEndsThreeCfg M Y E' X' h' d' 0) (sixGoalEndsThreeCfg M Y E' X' h' d' 1) (sixGoalEndsThreeCfg M Y E' X' h' d' z) := by
  have H := sixGoalEndsThree_pair N
  obtain ⟨⟨a0, -⟩, ⟨b0, -⟩, -, -, -, y0, y1⟩ := sixGoalEndsThree_cfg M Y E X h d
  obtain ⟨⟨a0', -⟩, ⟨b0', -⟩, -, -, -, y0', y1'⟩ := sixGoalEndsThree_cfg M Y E' X' h' d'
  constructor
  · rintro ⟨o, e, rfl | rfl, he, lt⟩
    · have f := H.hf
      rw [neg_neg] at f
      rw [outer_unique he f, b0, b0'] at lt; linarith
    · rw [outer_unique he H.he, a0, a0'] at lt; linarith
  · intro z hz mv
    obtain ⟨⟨d2, -⟩, ⟨d3, -⟩, d4, -⟩ := sixGoalEndsThree_disc N'
    obtain ⟨z0, z1⟩ := fiveQuiet_inner.1 hz
    rcases sixGoalEndsMove_six z with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl z0
    · exact absurd rfl z1
    · exact d2
    · exact d3
    · exact d4
    · exact absurd (P_ext (y0'.trans y0.symm) (y1'.trans y1.symm)) mv

/-- The schedule: the right end alone in the even rounds, all others in the odd ones. -/
def sixGoalEndsThreeSched : RoundSchedule (Fin 6) := fun t => if t % 2 = 0 then {1} else {1}ᶜ

theorem sixGoalEndsThree_even (i : ℕ) : sixGoalEndsThreeSched (2 * i) = {1} := ite_eq_left (by omega)

theorem sixGoalEndsThree_odd (i : ℕ) : sixGoalEndsThreeSched (2 * i + 1) = {1}ᶜ := ite_eq_right (by omega)

/-- In two rounds everybody is active. -/
theorem sixGoalEndsThree_active (j : Fin 6) (i : ℕ) : ∃ r, 2 * i ≤ r ∧ r < 2 * (i + 1) ∧ j ∈ sixGoalEndsThreeSched r := by
  by_cases h : j = 1
  · exact ⟨2 * i, le_rfl, by omega, by rw [sixGoalEndsThree_even]; exact h⟩
  · exact ⟨2 * i + 1, by omega, by omega, by rw [sixGoalEndsThree_odd]; exact h⟩

theorem sixGoalEndsThree_ssync : IsSSync sixGoalEndsThreeSched := by
  refine ⟨fun t => ?_, fun a t => ?_⟩
  · rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
    · rw [sixGoalEndsThree_even]; exact ⟨1, rfl⟩
    · rw [sixGoalEndsThree_odd]; exact ⟨0, by decide⟩
  · obtain ⟨r, r1, -, hr⟩ := sixGoalEndsThree_active a t
    exact ⟨r, by omega, hr⟩

theorem sixGoalEndsThree_epoch (i : ℕ) : RoundEpoch sixGoalEndsThreeSched (2 * i) (2 * (i + 1)) :=
  ⟨by omega, fun j => sixGoalEndsThree_active j i⟩

/-- **Three robots in the disc: no bound on the epochs in which an end moves.**  There is one admitted choice such that for every number `K` and every admitted colouring of six robots there is a fair run from a `Pair` in whose first `K` epochs, of two rounds each,
the right end goes out, while no end goes in, nobody lands outside the disc, exactly three robots between the ends are in the disc in every round, and `Goal3` does not hold. -/
theorem sixGoalEndsThree_run : ∃ χ, Chooser χ ∧ ∀ (K m : ℕ) (col : Fin 6 → Fin m), Twice col → ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) col σ c ∧ (∀ i, RoundEpoch σ (2 * i) (2 * (i + 1))) ∧ Pair (-1) (c 0) 0 1 ∧
    (∀ r, r < 2 * K → ¬ Departure (c r) (c (r + 1))) ∧ SixGoalEndsExitNoExit c 0 1 0 (2 * K) ∧ (∀ r, r ≤ 2 * K → sixGoalEndsExitIn (c r) 0 1 = {2, 3, 4}) ∧ (∀ r, r ≤ 2 * K → ¬ Goal3 6 m col (c r)) ∧
    ∀ i, i < K → c (2 * i) 1 0 < c (2 * i + 1) 1 0 ∧ SixGoalEndsMoveRound (c (2 * i)) (c (2 * i + 1)) := by
  obtain ⟨χ, hχ, h⟩ := sixGoalEndsThree_choice
  refine ⟨χ, hχ, fun K m col tw => ?_⟩
  obtain ⟨M, Y, W, X, I, R⟩ := h K
  have hr := fiveNextPair_isRun (col := col) hχ tw sixGoalEndsThree_ssync (s := fun _ _ => 1) (fun _ _ => Or.inl rfl) (sixGoalEndsThree_inj I.numA)
  obtain ⟨c, hc⟩ : ∃ c, c = fiveNextPairRun χ col sixGoalEndsThreeSched (fun _ _ => 1) (sixGoalEndsThreeA M Y W X) := ⟨_, rfl⟩
  have c0 : c 0 = sixGoalEndsThreeA M Y W X := by rw [hc]; rfl
  have cs : ∀ t, c (t + 1) = step5 χ 6 m col (sixGoalEndsThreeSched t) (fun _ => 1) (c t) := fun t => by rw [hc]; rfl
  have hr : Run (step5 χ) col sixGoalEndsThreeSched c := by rw [hc]; exact hr
  have Sh := R m col c c0 fun i _ => ⟨by rw [cs, sixGoalEndsThree_even], by rw [cs (2 * i + 1), sixGoalEndsThree_odd]⟩
  have state : ∀ r, r ≤ 2 * K → ∃ E X h d, SixGoalEndsThreeNum M Y E X h d ∧ c r = sixGoalEndsThreeCfg M Y E X h d := fun r hK => by
    rcases r with - | r
    · exact ⟨_, _, _, _, I.numA, c0⟩
    rcases Nat.even_or_odd' r with ⟨i, rfl | rfl⟩
    · obtain ⟨j, W, X, X', J, -, -, e, -⟩ := Sh i (by omega)
      exact ⟨_, _, _, _, J.numG, e⟩
    · obtain ⟨j, W, X, X', -, J, -, -, e⟩ := Sh i (by omega)
      exact ⟨_, _, _, _, J.numA, e⟩
  have round : ∀ r, r < 2 * K → ¬ Departure (c r) (c (r + 1)) ∧ ∀ z ∈ fiveQuietInner (0 : Fin 6) 1, c (r + 1) z ≠ c r z → InDisc (c (r + 1) 0) (c (r + 1) 1) (c (r + 1) z) := fun r hK => by
    rcases Nat.even_or_odd' r with ⟨i, rfl | rfl⟩
    · obtain ⟨j, W, X, X', J, -, e, e', -⟩ := Sh i (by omega)
      rw [e, e']
      exact sixGoalEndsThree_round J.numA J.numG (by linarith [J.next, J.big])
    · obtain ⟨j, W, X, X', J, J', -, e, e'⟩ := Sh i (by omega)
      rw [e, e']
      exact sixGoalEndsThree_round J.numG J'.numA le_rfl
  refine ⟨_, c, hr, sixGoalEndsThree_epoch, ?_, fun r h => (round r h).1, fun r _ h => (round r h).2, fun r h => ?_, fun r h => ?_, fun i hi => ?_⟩
  · rw [c0]; exact sixGoalEndsThree_pair I.numA
  · obtain ⟨E, X, h, d, N, e⟩ := state r h
    rw [e]; exact sixGoalEndsThree_in N
  · obtain ⟨E, X, h, d, N, e⟩ := state r h
    rw [e]; exact sixGoalEndsThree_notGoal N
  · obtain ⟨j, W, X, X', J, -, e, e', -⟩ := Sh i hi
    have lt : c (2 * i) 1 0 < c (2 * i + 1) 1 0 := by
      have q := (sixGoalEndsThree_cfg M Y W X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))).2.1.1
      have q' := (sixGoalEndsThree_cfg M Y (sixGoalEndsThreeW M Y W) X (sixGoalEndsThreeH M (sixGoalEndsThreeW M Y W) X) √(X * (W - X))).2.1.1
      rw [e, e']
      exact (q.trans_lt (by linarith [J.next, J.big])).trans_eq q'.symm
    refine ⟨lt, (sixGoalEndsMove_who (by rw [e]; exact sixGoalEndsThree_pair J.numA)).2 (Or.inr fun h => ?_)⟩
    rw [h] at lt; exact lt_irrefl _ lt

/-- A colouring of six robots with every colour on two of them. -/
theorem sixGoalEndsThree_twice : Twice (fun _ : Fin 6 => (0 : Fin 1)) := fun i => by
  by_cases h : i = 0
  · exact ⟨1, by rw [h]; decide, rfl⟩
  · exact ⟨0, fun e => h e.symm, rfl⟩

/-- **For this choice `SixGoalEndsMoveFew` fails for every number**, and so does `Goal3` in a bounded number of epochs from every start of six robots. -/
theorem sixGoalEndsThree_goal : ∃ χ, Chooser χ ∧ (∀ M, ¬ SixGoalEndsMoveFew χ M) ∧ ∀ K, ¬ FiveCircleFlagGoal χ 6 K := by
  obtain ⟨χ, hχ, h⟩ := sixGoalEndsThree_run
  have few : ∀ M, ¬ SixGoalEndsMoveFew χ M := fun M f => by
    obtain ⟨σ, c, hr, hE, -, -, -, -, nG, mv⟩ := h (M + 1) 1 _ sixGoalEndsThree_twice
    have f := f 1 _ σ c hr (M + 1) (fun i => 2 * i) (fun i _ => hE i) fun r _ hr => nG r hr
    rw [Finset.filter_true_of_mem fun i hi => ⟨2 * i, le_rfl, by show 2 * i < 2 * (i + 1); omega, (mv i (Finset.mem_range.1 hi)).2⟩, Finset.card_range] at f
    omega
  exact ⟨χ, hχ, few, fun K g => few K (sixGoalEndsMove_few g)⟩

/-- **The bound `Widenings5 c` is false for every `c`**: from level ends to `Goal3` the epochs in which an end moves are not bounded by a multiple of the number of robots, for every choice. -/
theorem sixGoalEndsThree_widenings (k : ℕ) : ¬ Widenings5 k := fun w => by
  obtain ⟨χ, hχ, h⟩ := sixGoalEndsThree_run
  obtain ⟨σ, c, hr, hE, H, -, -, -, nG, mv⟩ := h (k * 6 + 1) 1 _ sixGoalEndsThree_twice
  have lt : c 0 0 0 < c 0 1 0 := by linarith [H.lt]
  have lv : Level (c 0) := by
    refine ⟨0, 1, ⟨lt, fun i i0 i1 => ⟨?_, ?_⟩⟩, H.lev.symm⟩
    · rcases H.he i i0 with g | ⟨-, g⟩
      · linarith
      · linarith [H.low i i0 i1]
    · rcases H.hf i i1 with g | ⟨-, g⟩
      · linarith
      · linarith [H.low i i0 i1, H.lev]
  have := w χ hχ 6 1 _ σ c hr (k * 6 + 1) (fun i => 2 * i) (fun i => 2 * (i + 1)) lv (fun i hi => ⟨hE i, le_rfl, 2 * i, le_rfl, by show 2 * i < 2 * (i + 1); omega, ?_⟩) fun r _ hr => nG r hr.le
  · omega
  · obtain ⟨o, e, ho, he, ne⟩ := (mv i hi).2
    refine ⟨e, ?_, ne⟩
    rcases ho with rfl | rfl
    · refine Or.inr fun j hj => ?_
      rcases he j hj with g | g
      · exact Or.inl (by linarith)
      · exact Or.inr g
    · refine Or.inl fun j hj => ?_
      rcases he j hj with g | g
      · exact Or.inl (by linarith)
      · exact Or.inr g

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsThree
