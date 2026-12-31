module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpLook
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `2 ^ min(j, n - j)`, a rule that decides by the weights

Hub task #7885 (continues `EstimatesFanAboveHumpLook`, #7869), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are about a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task** (values for short ladders) is a computation, see below.
**Item (2) is proved for `1 ≤ ϑ ≤ 14/5` if both side links of each gap have the full size**: one rule with ratio at most `199/100` for every length.  It is not proved for `14/5 < ϑ < 941/251`, nor for much shorter second links.
**Item (3)** (a lower bound for every rule) is not proved.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.

1. `fanAboveHumpTwo_ratio`.  Let `n ≥ 1`, `ϑ ≥ 1`, `κ ϑ ≤ 14/5`.  The lower end of each rung and of **both** side links of each gap lies between its size and `κ` times its size; upper ends are `ϑ` times the lower ends; `s`, `t` are any two different nodes.
   Then the rule `fanAboveLastRule (199/100)`, which follows an online plan with ratio `199/100` if there is one, explores the graph and has ratio at most `199/100` for all weights; such a plan is the one below.  The bound does not depend on the length.
2. `fanAboveHumpTwo_below`: with all lower ends equal to the sizes (`κ = 1`) this holds for all `2 < ϑ ≤ 14/5`, and `199/100 = min(ϑ, 2) - 1/100`.  In particular for `ϑ = 51/20`.

## The rule

Let `s = (b, x)`, `t = (b', y)`, `x < y`; if `x > y` the ladder is read from its other end (`RungsLadder.turn`).  A column is **finished** if both its nodes and all columns before it are visited.  Then the robot knows all weights there, both links of the next gap, and the shortest way back `D` between the two nodes of the column over the columns up to it (`rungsLeft`).

* **Start**: a round trip from `s` over column `0` to the other node of column `x` (`fanAboveHumpTwoBefore`).
* **A gap before column `y`** (`fanAboveHumpTwoGo`): the robot takes the link at its side, or goes back to the other node and takes the link there, whichever is cheaper.  Then it visits the other node of the new column on the cheaper of its rung and the way over the gap.
* **The gap before column `y`** (`fanAboveHumpTwoStop`): the robot wants to reach the node **opposite** `t`, from which the round trip over column `n` ends at `t`.  It goes there, unless this costs more than `3` sizes of the column more than the way to `t`.  In that case it goes to `t` first and then to the other node.
* **End**: the round trip over column `n` (`fanAboveHumpTwoBehind`), ending at `t`.
* **`x = y`** (`fanAboveHumpTwoLoop`): the round trip before `s`, back to `s`, the round trip behind; one trip only if `x` is the first or the last column.

## Proof

*Potentials.*  Let the robot stand in the finished column `i`.  By backward induction over the columns (`fanAboveHumpTwo_rest`) all it still pays is at most `199/100` times what a tour pays behind column `i`, plus a potential.  The potential is linear in the size of the column, in `D`, and in `max (D - 2 size) 0`.
It depends on the state of the tour (parity and use of its passages at the two nodes, and whether they are joined so far) and on one of six zones of the ladder.  Outside the columns between `s` and `t` the potential is a multiple of the size (`fanAboveHumpTwo_tail`, `fanAboveHumpTwo_trips`).
*The finite check.*  A gap has one of three types (sizes growing, equal, shrinking).  For each type, zone, state and move of the tour the inequality is linear in the five weights, which lie in a box.  Integer multipliers of the conditions (choice of the robot, `D ≤` rung, `D ≤` way over the gap) reduce it to one number, checked by the kernel (`decide +kernel`; the theorems `…_ok`).
The potentials and multipliers were found by a linear program outside Lean; the proof does not rest on it.
*The plan.*  `fanAboveHumpTwo_plan` builds the walk with `fanAboveEnd_after`: each part depends only on weights seen before.

## By computation (no theorem rests on this)

Local C++ and Python, about 25 CPU-minutes for all searches of this task (an estimate).

* **Values for rules that see the weights** (item (1)), `q = 2`: exact backward induction where each weight is only at one of its two ends, so these are lower estimates of the value of the full game.  Shorter links are `0.001`, `1/2` or `1` times the longer ones.  Worst found over `s`, `t` and changes:
  `n ≤ 2`: `1.451` at `ϑ = 51/20`, `1.501` at `3`, `1.566` at `3.7`.  `n = 3`: `1.447` (without the factor `1/2`), `1.529`, `1.576`.  `n = 4`: `1.440` at `51/20` and `1.477` at `3`, only with the factor `0.001`; equal links `1.414` and `1.429`.  `n = 5`, only four pairs `s`, `t`: at most `1.369` at `51/20` and `1.444` at `3`.
  So these ladders give no hint of a lower bound `2`.
* **The rule above**, by a recursion for `n ≤ 7`, equal lower ends: at `ϑ = 3` it has ratio above `2` for ladders read from the other end (`x > y`), first at `n = 4`.  With shorter links of factor `1/2` or `0.001` it has ratio above `2` already at `ϑ = 51/20`.

## Status

"Ladder" means `RungsLadder`; "near" means `FanAboveHumpTwoNear`: all rungs and side links between `1` and `14/5` times their sizes; "numbers" means `FanAboveHumpTwoWeights`, the same for real numbers together with the recursion of the way back; "passages" means `FanAboveHumpTwoTours`.

| source | Lean | status |
|---|---|---|
| (none) linear forms, boxes | `FanAboveHumpTwoLin`, `FanAboveHumpTwoLin.ev`, `FanAboveHumpTwoLin.plus`, `FanAboveHumpTwoLin.top`, `FanAboveHumpTwoBox`; `FanAboveHumpTwoLin.ev_plus`, `fanAboveHumpTwo_one`, `FanAboveHumpTwoLin.ev_le` | DEFINED; PROVED (hypotheses: `u ≥ 0` and bounds of one variable; sizes `≥ 0` and the box) |
| (none) tables | `fanAboveHumpTwoMults`, `fanAboveHumpTwoPots`, `fanAboveHumpTwoTails`, `fanAboveHumpTwoLefts`, `fanAboveHumpTwoPot`, `fanAboveHumpTwoTail`, `fanAboveHumpTwoLeft`, `fanAboveHumpTwoType`, `fanAboveHumpTwoSteps`, `fanAboveHumpTwoLasts`, `fanAboveHumpTwoRounds`, `fanAboveHumpTwoFirsts` | DEFINED |
| (none) one check | `fanAboveHumpTwoHolds`; `fanAboveHumpTwo_holds` | DEFINED; PROVED (hypotheses: the check, sizes `≥ 0`, the box, three conditions with value `≥ 0`) |
| (none) states and moves of a tour | `fanAboveHumpTwoState`, `fanAboveHumpTwoSame`, `fanAboveHumpTwoMoves`, `fanAboveHumpTwoOuter`, `fanAboveHumpTwoJoin` | DEFINED |
| (none) the forms that are checked | `fanAboveHumpTwoVal`, `fanAboveHumpTwoO` and the forms `…D`, `…R`, `…S`, `fanAboveHumpTwoBack`, `fanAboveHumpTwoSign`, `fanAboveHumpTwoCross`, `fanAboveHumpTwoTour`, `fanAboveHumpTwoStep`, `fanAboveHumpTwoLast`, `fanAboveHumpTwoRound`, `fanAboveHumpTwoTrip`, `fanAboveHumpTwoStart`, `fanAboveHumpTwoZero`, `fanAboveHumpTwoPair` | DEFINED |
| (none) **the finite checks** | `fanAboveHumpTwo_step_ok`, `fanAboveHumpTwo_last_ok`, `fanAboveHumpTwo_round_ok`, `fanAboveHumpTwo_trip_ok`, `fanAboveHumpTwo_start_ok`, `fanAboveHumpTwo_zero_ok`, `fanAboveHumpTwo_pair_ok`, `fanAboveHumpTwo_first_ok`, `fanAboveHumpTwo_first_left` | PROVED (finite, by the kernel; at most two passages of each link) |
| (none) sizes, zones, types of gaps | `fanAboveHumpTwoSize`, `fanAboveHumpTwoGap`, `fanAboveHumpTwoZone`, `fanAboveHumpTwoHalf`, `fanAboveHumpTwoReal`, `FanAboveHumpTwoAt`; `fanAboveHumpTwo_type`, `fanAboveHumpTwo_type_pos` | DEFINED; PROVED (hypothesis of the first: `i < K`) |
| (none) values of the forms | `fanAboveHumpTwo_val`, `fanAboveHumpTwo_sign`, `fanAboveHumpTwo_ev`, `fanAboveHumpTwo_back`, `FanAboveHumpTwoAt.box`, `FanAboveHumpTwoAt.flat` | PROVED (hypotheses: `D` on the right side of the kink; for the last two `FanAboveHumpTwoAt`) |
| (none) one gap, for real weights | `fanAboveHumpTwo_step`, `fanAboveHumpTwo_last`, `fanAboveHumpTwo_round`, `fanAboveHumpTwo_trip`, `fanAboveHumpTwo_start`, `fanAboveHumpTwo_pair`, `fanAboveHumpTwo_zero` | PROVED (hypotheses: gap in the list of its kind, at most two passages, an allowed move, `FanAboveHumpTwoAt`; for the first two the choice of the robot; at the last column joined and right parity; for start and pair `D` at most the rung and at most the way over the gap) |
| (none) weights of a ladder, what the robot pays | `FanAboveHumpTwoWeights`, `fanAboveHumpTwoPay`, `fanAboveHumpTwoGo`, `fanAboveHumpTwoStop`, `fanAboveHumpTwoBehind`, `fanAboveHumpTwoBefore`, `fanAboveHumpTwoRest`, `fanAboveHumpTwoLoop` | DEFINED |
| (none) bounds of the way back, one gap, first column | `FanAboveHumpTwoWeights.back`, `FanAboveHumpTwoWeights.next`, `FanAboveHumpTwoWeights.gap`, `FanAboveHumpTwoWeights.start` | PROVED (hypotheses: numbers; column `≤ K` or gap `< K`) |
| (none) states and moves in words | `fanAboveHumpTwo_state`, `fanAboveHumpTwo_same`, `fanAboveHumpTwo_same_swap`, `fanAboveHumpTwo_join_side`, `fanAboveHumpTwo_join_pos`, `fanAboveHumpTwo_moves`, `fanAboveHumpTwo_outer` | PROVED (hypotheses: joined nodes are visited; parities as stated there) |
| (none) the rest of a tour, its price | `FanAboveHumpTwoAhead`, `fanAboveHumpTwoAfter`, `fanAboveHumpTwoDeg`, `fanAboveHumpTwoTied`, `fanAboveHumpTwoUpto`, `FanAboveHumpTwoTours`; `FanAboveHumpTwoAhead.next`, `FanAboveHumpTwoAhead.last`, `FanAboveHumpTwoAhead.both`, `fanAboveHumpTwo_after`, `fanAboveHumpTwo_after_last`, `fanAboveHumpTwo_behind`, `fanAboveHumpTwo_ahead`, `fanAboveHumpTwo_tied`, `fanAboveHumpTwo_cut` | DEFINED; PROVED (hypotheses: the tour is joined from there on; gap `< K`) |
| (none) **potentials along the ladder** | `fanAboveHumpTwo_tail`, `fanAboveHumpTwo_rest`, `fanAboveHumpTwo_trips_zero`, `fanAboveHumpTwo_trips` | PROVED (hypotheses: numbers, at most two passages, the tour joined and of right parity from there on, or up to there) |
| (none) **the price of the rule against a tour** | `fanAboveHumpTwo_total`, `fanAboveHumpTwo_loop` | PROVED (hypotheses: numbers, passages; `x < y ≤ K`; or `x = y ≤ K`, `K > 0`, direction `true`) |
| (none) known weights | `FanAboveHumpTwoSeen`, `fanAboveHumpTwoMerge`, `FanAboveHumpTwoFrom`, `fanAboveHumpTwoPrice`; `FanAboveHumpTwoSeen.rung`, `FanAboveHumpTwoSeen.side`, `fanAboveHumpTwo_left_congr`, `fanAboveHumpTwo_merge`, `fanAboveHumpTwo_known` | DEFINED; PROVED (hypotheses: weights agree on the links seen) |
| (none) walks | `fanAboveHumpTwo_way`, `fanAboveHumpTwo_ends`, `fanAboveHumpTwo_cross`, `fanAboveHumpTwo_round_walk`, `fanAboveHumpTwo_around` | PROVED (hypotheses: ladder, column `≤ K` or gap `< K`; for the second a walk) |
| (none) **the plan** (item (2)) | `fanAboveHumpTwo_plan`, `fanAboveHumpTwo_ahead_plan`, `fanAboveHumpTwo_loop_plan` | PROVED (hypotheses: ladder, `y ≤ K`; for the last `x ≤ K`, `K > 0`) |
| (none) near ladders, passages of a tour | `FanAboveHumpTwoNear`; `FanAboveHumpTwoNear.weights`, `FanAboveHumpTwoNear.turn`, `fanAboveHumpTwo_tours` | DEFINED; PROVED (hypotheses: near; for the last `FanAboveHumpUse`, `K > 0`, at most two passages) |
| (none) **the plan has ratio `199/100`** | `fanAboveHumpTwo_before`, `fanAboveHumpTwo_beside`, `fanAboveHumpTwo_any` | PROVED (hypotheses: ladder, weights `≥ 0`, near; `x < y ≤ K`; or one column, `K > 0`; or any two different nodes, `K > 0`) |
| (none) **the ratio for every length** | `fanAboveHumpTwo_ratio` | PROVED (hypotheses: `n ≥ 1`, `θ ≥ 1`, `κ θ ≤ 14/5`, lower ends of all rungs and of both side links in `[1, κ]` times their sizes, `x, y ≤ n`, two different nodes) |
| (none) **`2 < ϑ ≤ 14/5`, lower ends equal to the sizes** | `fanAboveHumpTwo_below` | PROVED (hypotheses: `n ≥ 1`, `2 < θ ≤ 14/5`, `x, y ≤ n`, two different nodes) |
| (none) the same for `14/5 < ϑ < 941/251`, or with much shorter second links (rest of item (2)) | none | NOT STATED: no rule proved |
| (none) a lower bound for every rule at some `ϑ < 941/251` (item (3)) | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **`14/5 < ϑ < 941/251` for these ladders**, also with equal side links: no rule with ratio below `2` for all lengths, and no lower bound.  The rule here fails at `ϑ = 3` by the computation above.
2. **A second side link that is shorter than its size** (a lower end below `2 ^ min(j, n - j)`, for instance in `(0, 2 ^ min(j, n - j)]` as in `EstimatesFanAboveHumpWide`), for `56/25 < ϑ < 941/251`: nothing is proved, and the rule here fails for the factor `1/2` at `ϑ = 51/20` by the computation above.
   Fixed walks fail there for `ϑ ≥ 51/20` (`fanAboveHumpLook_three_blind`).
3. **Lower ends more than `14/(5 ϑ)` times their sizes**, on rungs or side links.
4. **A lower bound for every rule** at some `ϑ < 941/251` (item (3)); the values above are computations, with weights at the two ends only.
5. **Whether a fixed walk is enough** for equal side links and `56/25 < ϑ ≤ 14/5`: not known here.  So it is not shown that a rule has to look at the weights on these ladders.
6. **Factors other than `2`**: for `q ≠ 2` nothing new is proved (see `EstimatesFanAboveHumpLook` for large `q`).
7. The case `s = t`, and the ladder with one column (`n = 0`).
8. The constant `199/100` is not optimised.
9. The growing ladder (task #7871); graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesOpposite
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLongRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanChange
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanWays
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanApart
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanEnds
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMany
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanShared
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLight
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSizes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMiddle
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanVary
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanBell
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook

/-! ## Linear forms, and the finite check -/

section Numbers

/-- A linear form in the unit, the way back `D`, the two links `F`, `G` of a gap and the next rung `R`. -/
structure FanAboveHumpTwoLin where
  k : ℤ
  d : ℤ
  f : ℤ
  g : ℤ
  r : ℤ

/-- Its value. -/
def FanAboveHumpTwoLin.ev (x : FanAboveHumpTwoLin) (u D F G R : ℝ) : ℝ := x.k * u + x.d * D + x.f * F + x.g * G + x.r * R

/-- `x + a y`. -/
def FanAboveHumpTwoLin.plus (x : FanAboveHumpTwoLin) (a : ℤ) (y : FanAboveHumpTwoLin) : FanAboveHumpTwoLin := ⟨x.k + a * y.k, x.d + a * y.d, x.f + a * y.f, x.g + a * y.g, x.r + a * y.r⟩

/-- The value of a sum. -/
theorem FanAboveHumpTwoLin.ev_plus (x y : FanAboveHumpTwoLin) (a : ℤ) (u D F G R : ℝ) : (x.plus a y).ev u D F G R = x.ev u D F G R + a * y.ev u D F G R := by
  simp only [ev, plus]; push_cast; ring

/-- The largest value if `D`, `F`, `G`, `R` lie between `d₁`, `d₂`; `5 g`, `14 g`; `5 g`, `14 g`; `5 s`, `14 s` units. -/
def FanAboveHumpTwoLin.top (x : FanAboveHumpTwoLin) (d₁ d₂ g s : ℤ) : ℤ :=
  x.k + max (x.d * d₁) (x.d * d₂) + (max (x.f * 5) (x.f * 14) + max (x.g * 5) (x.g * 14)) * g + max (x.r * 5) (x.r * 14) * s

/-- One variable. -/
theorem fanAboveHumpTwo_one {a p q : ℤ} {u X : ℝ} (h1 : p * u ≤ X) (h2 : X ≤ q * u) (u0 : 0 ≤ u) : (a : ℝ) * X ≤ ((max (a * p) (a * q) : ℤ) : ℝ) * u := by
  rcases le_total 0 a with h | h
  · have h' : (0 : ℝ) ≤ a := by exact_mod_cast h
    have : ((a * q : ℤ) : ℝ) ≤ ((max (a * p) (a * q) : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
    have := mul_le_mul_of_nonneg_right this u0
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left h2 h']
  · have h' : (a : ℝ) ≤ 0 := by exact_mod_cast h
    have : ((a * p : ℤ) : ℝ) ≤ ((max (a * p) (a * q) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
    have := mul_le_mul_of_nonneg_right this u0
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonpos_left h1 h']

/-- **The box of a cell**: where the variables lie. -/
structure FanAboveHumpTwoBox (d₁ d₂ g s : ℤ) (u D F G R : ℝ) : Prop where
  u0 : 0 ≤ u
  d1 : d₁ * u ≤ D
  d2 : D ≤ d₂ * u
  f1 : 5 * g * u ≤ F
  f2 : F ≤ 14 * g * u
  g1 : 5 * g * u ≤ G
  g2 : G ≤ 14 * g * u
  r1 : 5 * s * u ≤ R
  r2 : R ≤ 14 * s * u

/-- A linear form is at most its largest value. -/
theorem FanAboveHumpTwoLin.ev_le (x : FanAboveHumpTwoLin) {d₁ d₂ g s : ℤ} {u D F G R : ℝ} (g0 : 0 ≤ g) (s0 : 0 ≤ s) (b : FanAboveHumpTwoBox d₁ d₂ g s u D F G R) : x.ev u D F G R ≤ x.top d₁ d₂ g s * u := by
  have gu : 0 ≤ (g : ℝ) * u := mul_nonneg (by exact_mod_cast g0) b.u0
  have su : 0 ≤ (s : ℝ) * u := mul_nonneg (by exact_mod_cast s0) b.u0
  have a1 := fanAboveHumpTwo_one (a := x.d) b.d1 b.d2 b.u0
  have a2 := fanAboveHumpTwo_one (a := x.f) (p := 5) (q := 14) (X := F) (by push_cast; linarith [b.f1]) (by push_cast; linarith [b.f2]) gu
  have a3 := fanAboveHumpTwo_one (a := x.g) (p := 5) (q := 14) (X := G) (by push_cast; linarith [b.g1]) (by push_cast; linarith [b.g2]) gu
  have a4 := fanAboveHumpTwo_one (a := x.r) (p := 5) (q := 14) (X := R) (by push_cast; linarith [b.r1]) (by push_cast; linarith [b.r2]) su
  unfold ev top
  push_cast at a1 a2 a3 a4 ⊢
  linarith

/-- The multipliers that are tried, in units of `1/1000`. -/
def fanAboveHumpTwoMults : List (ℤ × ℤ × ℤ) := [(0, 0, 0), (0, 2000, 0), (3000, 0, 0), (0, 3000, 0), (1000, 0, 0), (2000, 1500, 0), (0, 4000, 0), (1500, 0, 0), (0, 0, 3650), (0, 1000, 0), (100000, 0, 3000), (0, 0, 1000), (3000, 7000, 0), (0, 2000, 2400), (0, 0, 2500), (0, 1900, 600), (1350, 0, 3650), (6000, 1000, 0), (0, 500, 0), (0, 6000, 0), (0, 1000, 1800), (1000, 1000, 0), (6000, 0, 4000), (4000, 2500, 0), (0, 750, 1000), (1000, 0, 500), (750, 0, 1250), (0, 1000, 1000), (2000, 0, 0), (0, 0, 1800), (1000, 1000, 2100), (2000, 0, 3000), (0, 750, 0), (0, 0, 4000), (0, 1250, 0), (1250, 0, 1000), (0, 1800, 0), (2000, 250, 0), (500, 1500, 400), (0, 900, 0), (0, 0, 1500), (750, 0, 2750), (750, 0, 1000), (0, 7000, 0), (96000, 100000, 0), (0, 0, 450), (0, 4650, 0), (750, 0, 0), (0, 2400, 0), (0, 3300, 0), (0, 200, 0), (0, 1500, 0)]

/-- **The potentials**, in units of `1/1000`: for each zone (rows) and state (columns, `3 * odd + even`) the numbers `a`, `b`, `c` of `a s + b D + c max(D - 2 s, 0)`, for the two directions.  The entry `(40000, 0, 0)` belongs to states that do not occur at the first column. -/
def fanAboveHumpTwoPots : Bool → List (ℤ × ℤ × ℤ)
  | false => [(724, -1800, 1800), (40000, 0, 0), (-76, 2980, -5705), (40000, 0, 0), (40000, 0, 0), (-76, 990, 0),
    (914, -1000, 0), (3406, -4150, 10828), (-2202, 1801, -1811), (6200, -5791, 10779), (991, -991, -9), (-2746, 2073, -2083),
    (-7544, 2650, -4642), (2406, -3650, 6953), (1094, -386, 386), (2817, -4099, 6973), (-8763, 3382, -3060), (1633, -887, 1759),
    (-5820, 1431, -3834), (1905, -3392, 5383), (-1840, 1431, -970), (1464, -3421, 5448), (3379, -4379, 7603), (629, -1014, 2282),
    (-37, -2338, 3010), (1737, -3225, 5006), (-1375, 990, -912), (-6901, 1763, -3967), (0, -1000, 0), (233, -618, 1391),
    (144, -2519, 3418), (1919, -3406, 5414), (-1114, 729, -778), (388, -2763, 3967), (3138, -4138, 7060), (15, -400, 900)]
  | true => [(1829, -2872, 4213), (40000, 0, 0), (1936, 1000, 4455), (40000, 0, 0), (40000, 0, 0), (-44, 990, 0),
    (5134, -4693, 8309), (6890, -5571, 12535), (3062, -136, 296), (6244, -5308, 9692), (8016, -6194, 11896), (2597, -166, 373),
    (3281, -3254, 5071), (1876, -557, -443), (1554, 464, 536), (3281, -3254, 5071), (6871, -5049, 9110), (1603, 414, -414),
    (3310, -2868, 4204), (1537, -1982, 2210), (2275, -611, 2941), (4799, -3862, 6440), (2275, -2601, 3602), (2731, -1186, 3777),
    (1827, -1800, 1800), (3172, -2472, 3313), (2618, -600, 2930), (2218, -2191, 2191), (3563, -2863, 4193), (3519, -1501, 3896),
    (2009, -1800, 1800), (2991, -2291, 2905), (3344, -1146, 3930), (1209, -1000, 0), (2991, -2291, 2291), (3798, -1599, 3889)]

/-- The same for the round trip behind `t`, in units of the size of the column: growing half, last inner column, the rest; five states each. -/
def fanAboveHumpTwoTails : Bool → List ℤ
  | false => [-1565, -1244, 990, -1000, 425, -7412, -7412, -447, -2437, -570, -2542, -3288, -1413, -3160, -552]
  | true => [-866, -960, -351, -1463, 1124, -866, -4448, -1558, -1463, -1463, -858, -1100, -351, -1463, 1132]

/-- The same for the round trip before `s`. -/
def fanAboveHumpTwoLefts : Bool → List ℤ
  | false => [7372, 7372, -1990, 1904, -894, 6917, 6917, 1137, 1942, 1942, 6666, 6666, 886, 2442, 2134]
  | true => [4614, 4614, -2323, 272, -946, 3953, 3953, 1063, 968, 968, 2307, 2307, -583, 136, -248]

/-- **The test of a cell**: is `x ≤ 0` where `h₁, h₂, h₃ ≥ 0`?  One of the multipliers must show it. -/
def fanAboveHumpTwoHolds (x h₁ h₂ h₃ : FanAboveHumpTwoLin) (d₁ d₂ g s : ℤ) : Bool :=
  fanAboveHumpTwoMults.any fun l => decide ((((x.plus l.1 h₁).plus l.2.1 h₂).plus l.2.2 h₃).top d₁ d₂ g s ≤ 0) && (decide (0 ≤ l.1) && decide (0 ≤ l.2.1) && decide (0 ≤ l.2.2))

/-- The test is right. -/
theorem fanAboveHumpTwo_holds {x h₁ h₂ h₃ : FanAboveHumpTwoLin} {d₁ d₂ g s : ℤ} (h : fanAboveHumpTwoHolds x h₁ h₂ h₃ d₁ d₂ g s = true) {u D F G R : ℝ} (g0 : 0 ≤ g) (s0 : 0 ≤ s) (b : FanAboveHumpTwoBox d₁ d₂ g s u D F G R)
    (e1 : 0 ≤ h₁.ev u D F G R) (e2 : 0 ≤ h₂.ev u D F G R) (e3 : 0 ≤ h₃.ev u D F G R) : x.ev u D F G R ≤ 0 := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨t, ⟨l1, l2⟩, l3⟩ := hl
  have k := FanAboveHumpTwoLin.ev_le (((x.plus l.1 h₁).plus l.2.1 h₂).plus l.2.2 h₃) g0 s0 b
  have t' : ((((x.plus l.1 h₁).plus l.2.1 h₂).plus l.2.2 h₃).top d₁ d₂ g s : ℝ) * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast t) b.u0
  simp only [FanAboveHumpTwoLin.ev_plus] at k
  have k1 := mul_nonneg (show (0 : ℝ) ≤ l.1 by exact_mod_cast l1) e1
  have k2 := mul_nonneg (show (0 : ℝ) ≤ l.2.1 by exact_mod_cast l2) e2
  have k3 := mul_nonneg (show (0 : ℝ) ≤ l.2.2 by exact_mod_cast l3) e3
  linarith

/-! ### The cells -/

/-- **The state of a tour at a column** as the robot sees it: is the number of passages at its node odd, and what about the node with an even number (`0`: not visited, `1`: visited, not joined to the other node, `2`: joined).  `p`, `q` are the passages at the node of the robot and at the other one. -/
def fanAboveHumpTwoState (p q : ℕ) (J : Bool) : ℕ := (if p % 2 = 1 then 3 else 0) + if (if p % 2 = 1 then q else p) = 0 then 0 else if J then 2 else 1

/-- **The state of a tour outside the part between `s` and `t`**, where the two numbers have the same parity: even (`0`: a node not visited, `1`: not joined, `2`: joined) or odd (`3`: not joined, `4`: joined). -/
def fanAboveHumpTwoSame (p q : ℕ) (J : Bool) : ℕ := if p % 2 = 1 then (if J then 4 else 3) else if p = 0 ∨ q = 0 then 0 else if J then 2 else 1

/-- The numbers of a zone and a state. -/
def fanAboveHumpTwoPot (t : Bool) (z e : ℕ) : ℤ × ℤ × ℤ := (fanAboveHumpTwoPots t).getD (6 * z + e) (0, 0, 0)

/-- The number for the round trip. -/
def fanAboveHumpTwoTail (t : Bool) (z e : ℕ) : ℤ := (fanAboveHumpTwoTails t).getD (5 * z + e) 0

/-- The number for the round trip before `s`. -/
def fanAboveHumpTwoLeft (t : Bool) (z e : ℕ) : ℤ := (fanAboveHumpTwoLefts t).getD (5 * z + e) 0

/-- The potential as a linear form: `X` is the way back, `s` the size of the column (five units each), `k` says whether `X ≥ 2 s`. -/
def fanAboveHumpTwoVal (P : ℤ × ℤ × ℤ) (X : FanAboveHumpTwoLin) (s : ℤ) (k : Bool) : FanAboveHumpTwoLin :=
  ((⟨5 * s * P.1, 0, 0, 0, 0⟩ : FanAboveHumpTwoLin).plus P.2.1 X).plus (if k then P.2.2 else 0) (X.plus (-10 * s) ⟨1, 0, 0, 0, 0⟩)

/-- The linear forms `0`, `D`, `R`, `D + F + G`. -/
def fanAboveHumpTwoO : FanAboveHumpTwoLin := ⟨0, 0, 0, 0, 0⟩
@[inherit_doc fanAboveHumpTwoO] def fanAboveHumpTwoD : FanAboveHumpTwoLin := ⟨0, 1, 0, 0, 0⟩
@[inherit_doc fanAboveHumpTwoO] def fanAboveHumpTwoR : FanAboveHumpTwoLin := ⟨0, 0, 0, 0, 1⟩
@[inherit_doc fanAboveHumpTwoO] def fanAboveHumpTwoS : FanAboveHumpTwoLin := ⟨0, 1, 1, 1, 0⟩

/-- The way back at the next column: the rung, or around. -/
def fanAboveHumpTwoBack (v : Bool) : FanAboveHumpTwoLin := if v then fanAboveHumpTwoS else fanAboveHumpTwoR

/-- `x` with the sign: `x ≥ 0` if `v`, else `-x ≥ 0`. -/
def fanAboveHumpTwoSign (v : Bool) (x : FanAboveHumpTwoLin) : FanAboveHumpTwoLin := if v then x else fanAboveHumpTwoO.plus (-1) x

/-- The price of crossing on the side of the robot (`c = false`), or on the other side. -/
def fanAboveHumpTwoCross (c : Bool) : FanAboveHumpTwoLin := if c then ⟨0, 1, 0, 1, 0⟩ else ⟨0, 0, 1, 0, 0⟩

/-- The passages of a tour at one gap and the next rung, `1990` times. -/
def fanAboveHumpTwoTour (x y n : ℕ) : FanAboveHumpTwoLin := ⟨0, 0, 1990 * x, 1990 * y, 1990 * n⟩

/-- The passages that are possible from a state: right parities, and both sides if the two nodes are not joined. -/
def fanAboveHumpTwoMoves (e x y : ℕ) : Bool := (decide (x % 2 = 1) == decide (3 ≤ e)) && (decide (y % 2 = 1) == !decide (3 ≤ e)) && (e % 3 == 2 || (x != 0 && y != 0))

/-- The same outside the part between `s` and `t`. -/
def fanAboveHumpTwoOuter (e x y : ℕ) : Bool := (decide (x % 2 = 1) == decide (3 ≤ e)) && (decide (y % 2 = 1) == decide (3 ≤ e)) && (x != 0 || y != 0) && ((e == 2 || e == 4) || (x != 0 && y != 0))

/-- Are the two nodes of the next column joined? -/
def fanAboveHumpTwoJoin (J : Bool) (x y n : ℕ) : Bool := (J && (x != 0 && y != 0)) || n != 0

/-- The sizes of a column, the gap behind it and the next column: growing, flat, shrinking; for the two directions. -/
def fanAboveHumpTwoType : Bool → ℕ → ℤ × ℤ × ℤ
  | false, 0 => (1, 1, 2)
  | true, 0 => (1, 2, 2)
  | _, 1 => (1, 1, 1)
  | false, _ => (2, 2, 1)
  | true, _ => (2, 1, 1)

/-- One step: is the price of the step and the next potential at most the potential? -/
def fanAboveHumpTwoStep (t : Bool) (T z z' e x y n : ℕ) (c v k' k : Bool) : Bool :=
  let S := fanAboveHumpTwoType t T
  let X := fanAboveHumpTwoBack v
  let J := fanAboveHumpTwoJoin (e % 3 == 2) x y n
  let e' := if c then fanAboveHumpTwoState (x + n) (y + n) J else fanAboveHumpTwoState (y + n) (x + n) J
  fanAboveHumpTwoHolds ((((((fanAboveHumpTwoO.plus 1000 (fanAboveHumpTwoCross c)).plus 1000 X).plus 1 (fanAboveHumpTwoVal (fanAboveHumpTwoPot t z' e') X S.2.2 k')).plus (-1) (fanAboveHumpTwoVal (fanAboveHumpTwoPot t z e) fanAboveHumpTwoD S.1 k))).plus (-1) (fanAboveHumpTwoTour x y n))
    ((fanAboveHumpTwoCross (!c)).plus (-1) (fanAboveHumpTwoCross c)) (fanAboveHumpTwoSign (!v) (fanAboveHumpTwoS.plus (-1) fanAboveHumpTwoR)) (fanAboveHumpTwoSign k' (X.plus (-10 * S.2.2) ⟨1, 0, 0, 0, 0⟩))
    (if k then 10 * S.1 else 5 * S.1) (if k then 14 * S.1 else 10 * S.1) S.2.1 S.2.2

/-- The steps that occur: type, zone, next zone. -/
def fanAboveHumpTwoSteps : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 1, 2), (0, 2, 2), (0, 0, 3), (0, 1, 4), (0, 2, 5), (1, 1, 3), (1, 2, 4), (1, 2, 5), (2, 4, 3), (2, 5, 4), (2, 5, 5)]

/-- The last steps that occur: type, zone, and the part in which the column of `t` lies (`3`: it is the last column). -/
def fanAboveHumpTwoLasts : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 2, 2), (2, 4, 1), (2, 5, 2), (1, 0, 3), (2, 3, 3)]

/-- **All steps are right.** -/
theorem fanAboveHumpTwo_step_ok : ∀ t : Bool, ∀ E ∈ fanAboveHumpTwoSteps, ∀ (e : Fin 6) (x y n : Fin 3), fanAboveHumpTwoMoves e x y = true → ∀ c v k' k : Bool, fanAboveHumpTwoStep t E.1 E.2.1 E.2.2 e x y n c v k' k = true := by decide +kernel

/-- The last gap before `t`; `a` says that `t` lies on the other side, `c = a` that the robot arrives at `t`.  Then it pays the way back once more. -/
def fanAboveHumpTwoLast (t : Bool) (T z q e x y n : ℕ) (a c v k : Bool) : Bool :=
  let S := fanAboveHumpTwoType t T
  let J := fanAboveHumpTwoJoin (e % 3 == 2) x y n
  let Q := if q = 3 then fanAboveHumpTwoO.plus 1000 fanAboveHumpTwoR else ⟨5 * S.2.2 * fanAboveHumpTwoTail t q (fanAboveHumpTwoSame (x + n + if a then 0 else 1) (y + n + if a then 1 else 0) J), 0, 0, 0, 0⟩
  fanAboveHumpTwoHolds (((((fanAboveHumpTwoO.plus 1000 (fanAboveHumpTwoCross c)).plus (if c == a then 1000 else 0) (fanAboveHumpTwoBack v)).plus 1 Q).plus (-1) (fanAboveHumpTwoVal (fanAboveHumpTwoPot t z e) fanAboveHumpTwoD S.1 k)).plus (-1) (fanAboveHumpTwoTour x y n))
    (((fanAboveHumpTwoCross (!c)).plus (-1) (fanAboveHumpTwoCross c)).plus (if c == a then -15 * S.2.2 else 15 * S.2.2) ⟨1, 0, 0, 0, 0⟩) (fanAboveHumpTwoSign (!v) (fanAboveHumpTwoS.plus (-1) fanAboveHumpTwoR)) fanAboveHumpTwoO
    (if k then 10 * S.1 else 5 * S.1) (if k then 14 * S.1 else 10 * S.1) S.2.1 S.2.2

/-- **All last steps are right.** -/
theorem fanAboveHumpTwo_last_ok : ∀ t : Bool, ∀ E ∈ fanAboveHumpTwoLasts, ∀ (e : Fin 6) (x y n : Fin 3), fanAboveHumpTwoMoves e x y = true → ∀ a : Bool, (x.1 + n + if a then 0 else 1) % 2 = (y.1 + n + if a then 1 else 0) % 2 →
    (E.2.2 = 3 → fanAboveHumpTwoJoin (e.1 % 3 == 2) x y n = true ∧ (x.1 + n + if a then 0 else 1) % 2 = 0) → ∀ c v k : Bool, fanAboveHumpTwoLast t E.1 E.2.1 E.2.2 e x y n a c v k = true := by decide +kernel

/-- One gap of the round trip behind `t` (`q' = 3`: the last gap, with the last rung). -/
def fanAboveHumpTwoRound (t : Bool) (T q q' e x y n : ℕ) : Bool :=
  let S := fanAboveHumpTwoType t T
  let Q := if q' = 3 then fanAboveHumpTwoO.plus 1000 fanAboveHumpTwoR else ⟨5 * S.2.2 * fanAboveHumpTwoTail t q' (fanAboveHumpTwoSame (x + n) (y + n) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)), 0, 0, 0, 0⟩
  fanAboveHumpTwoHolds ((((⟨0, 0, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).plus 1 Q).plus (-1) ⟨5 * S.1 * fanAboveHumpTwoTail t q e, 0, 0, 0, 0⟩).plus (-1) (fanAboveHumpTwoTour x y n)) fanAboveHumpTwoO fanAboveHumpTwoO fanAboveHumpTwoO 5 14 S.2.1 S.2.2

/-- The gaps that occur: type, part, next part. -/
def fanAboveHumpTwoRounds : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (1, 0, 1), (1, 0, 2), (2, 2, 1), (2, 2, 2), (1, 0, 3), (2, 1, 3)]

/-- **All gaps of the round trip behind `t` are right.** -/
theorem fanAboveHumpTwo_round_ok : ∀ t : Bool, ∀ E ∈ fanAboveHumpTwoRounds, ∀ (e : Fin 5) (x y n : Fin 3), fanAboveHumpTwoOuter e x y = true → (E.2.2 = 3 → fanAboveHumpTwoJoin (e.1 == 2 || e.1 == 4) x y n = true ∧ (x.1 + n) % 2 = 0) →
    fanAboveHumpTwoRound t E.1 E.2.1 E.2.2 e x y n = true := by decide +kernel

/-- One gap of the round trip before `s` (`q' = 3`: the last gap, if `s` and `t` lie in the last column). -/
def fanAboveHumpTwoTrip (t : Bool) (T q q' e x y n : ℕ) : Bool :=
  let S := fanAboveHumpTwoType t T
  fanAboveHumpTwoHolds ((⟨5 * S.1 * fanAboveHumpTwoLeft t q e - (if q' = 3 then 0 else 5 * S.2.2 * fanAboveHumpTwoLeft t q' (fanAboveHumpTwoSame (x + n) (y + n) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n))), 0, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).plus (-1) (fanAboveHumpTwoTour x y n)) fanAboveHumpTwoO fanAboveHumpTwoO fanAboveHumpTwoO 5 14 S.2.1 S.2.2

/-- **All gaps of the round trip before `s` are right.** -/
theorem fanAboveHumpTwo_trip_ok : ∀ t : Bool, ∀ E ∈ fanAboveHumpTwoRounds, ∀ (e : Fin 5) (x y n : Fin 3), fanAboveHumpTwoOuter e x y = true → (E.2.2 = 3 → (x.1 + n) % 2 = 1) →
    fanAboveHumpTwoTrip t E.1 E.2.1 E.2.2 e x y n = true := by decide +kernel

/-- **The start at a column behind the first one**, after the round trip before it.  `F`, `G` are the links of the last gap of the trip on the side of the robot and on the side of `s`, `z` is the zone of the column of `s`. -/
def fanAboveHumpTwoStart (t : Bool) (T q z e x y n : ℕ) (k : Bool) : Bool :=
  let S := fanAboveHumpTwoType t T
  fanAboveHumpTwoHolds (((⟨5 * S.1 * fanAboveHumpTwoLeft t q e, 0, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).plus 1 (fanAboveHumpTwoVal (fanAboveHumpTwoPot t z (fanAboveHumpTwoState (x + n) (y + n + 1) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n))) fanAboveHumpTwoD S.2.2 k)).plus (-1) (fanAboveHumpTwoTour x y n))
    (fanAboveHumpTwoR.plus (-1) fanAboveHumpTwoD) ⟨14 * S.1, -1, 1, 1, 0⟩ fanAboveHumpTwoO (if k then 10 * S.2.2 else 5 * S.2.2) (if k then 14 * S.2.2 else 10 * S.2.2) S.2.1 S.2.2

/-- The starts that occur: type, part of the column before, zone of the column of `s`. -/
def fanAboveHumpTwoFirsts : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (1, 0, 3), (1, 0, 4), (1, 0, 5), (2, 2, 3), (2, 2, 4), (2, 2, 5)]

/-- **All starts are right.** -/
theorem fanAboveHumpTwo_start_ok : ∀ t : Bool, ∀ E ∈ fanAboveHumpTwoFirsts, ∀ (e : Fin 5) (x y n : Fin 3) (k : Bool), fanAboveHumpTwoOuter e x y = true → fanAboveHumpTwoStart t E.1 E.2.1 E.2.2 e x y n k = true := by decide +kernel

/-- The start at column `0`: the robot pays the rung `D`, the tour uses it `n` times. -/
def fanAboveHumpTwoZero (t : Bool) (n : ℕ) (k : Bool) : Bool :=
  fanAboveHumpTwoHolds ((⟨0, 1000 - 1990 * n, 0, 0, 0⟩ : FanAboveHumpTwoLin).plus 1 (fanAboveHumpTwoVal (fanAboveHumpTwoPot t 0 (fanAboveHumpTwoState n (n + 1) (n != 0))) fanAboveHumpTwoD 1 k)) fanAboveHumpTwoO fanAboveHumpTwoO fanAboveHumpTwoO (if k then 10 else 5) (if k then 14 else 10) 1 1

/-- **It is right.** -/
theorem fanAboveHumpTwo_zero_ok : ∀ (t : Bool) (n : Fin 3) (k : Bool), fanAboveHumpTwoZero t n k = true := by decide +kernel

/-- **`s` and `t` in one column**, second direction: the round trip before it, the way back, the round trip behind it. -/
def fanAboveHumpTwoPair (T q q' e x y n : ℕ) : Bool :=
  let S := fanAboveHumpTwoType true T
  fanAboveHumpTwoHolds ((⟨5 * S.1 * fanAboveHumpTwoLeft true q e + 5 * S.2.2 * fanAboveHumpTwoTail true q' (fanAboveHumpTwoSame (x + n + 1) (y + n + 1) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)), 1000, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).plus (-1) (fanAboveHumpTwoTour x y n))
    (fanAboveHumpTwoR.plus (-1) fanAboveHumpTwoD) ⟨14 * S.1, -1, 1, 1, 0⟩ fanAboveHumpTwoO (5 * S.2.2) (14 * S.2.2) S.2.1 S.2.2

/-- **It is right.** -/
theorem fanAboveHumpTwo_pair_ok : ∀ E ∈ fanAboveHumpTwoRounds, E.2.2 ≠ 3 → ∀ (e : Fin 5) (x y n : Fin 3), fanAboveHumpTwoOuter e x y = true → fanAboveHumpTwoPair E.1 E.2.1 E.2.2 e x y n = true := by decide +kernel

/-- **The first column**: the numbers of the two tables cover the first rung, used `n` times. -/
theorem fanAboveHumpTwo_first_ok : ∀ n : Fin 3, 1000 * fanAboveHumpTwoTail true 0 (fanAboveHumpTwoSame (n + 1) (n + 1) (n.1 != 0)) ≤ 1990000 * n ∧ ∀ t : Bool, ∀ D ∈ [(5 : ℤ), 14], 1000 * D - 1990 * n * D ≤ 5 * fanAboveHumpTwoLeft t 0 (fanAboveHumpTwoSame n n (n.1 != 0)) := by decide +kernel

end Numbers

/-! ## The same for real weights -/

section Reals

/-- The size of column `i` of `K + 1` columns. -/
noncomputable def fanAboveHumpTwoSize (K i : ℕ) : ℝ := 2 ^ min i (K - i)

/-- The size of the gap `j`: that of the column before it, or, read from the other end, of the column behind it. -/
noncomputable def fanAboveHumpTwoGap (t : Bool) (K j : ℕ) : ℝ := fanAboveHumpTwoSize K (if t then j + 1 else j)

/-- The zone of a column: the first two columns, the rest of the growing half; the last two inner columns, the rest of the shrinking half. -/
def fanAboveHumpTwoZone (K i : ℕ) : ℕ := if 2 * i < K then min i 2 else min (K - i) 3 + 2

/-- The part of a column: the growing half, the last inner column, the rest. -/
def fanAboveHumpTwoHalf (K i : ℕ) : ℕ := if 2 * i < K then 0 else if K - i = 1 then 1 else 2

/-- The potential for real numbers. -/
noncomputable def fanAboveHumpTwoReal (P : ℤ × ℤ × ℤ) (s D : ℝ) : ℝ := (P.1 * s + P.2.1 * D + P.2.2 * max (D - 2 * s) 0) / 1000

/-- **Each gap has one of the three types.** -/
theorem fanAboveHumpTwo_type (t : Bool) {K i : ℕ} (hi : i < K) : ∃ T : ℕ, ∃ u : ℝ, 1 / 5 ≤ u ∧ fanAboveHumpTwoSize K i = 5 * (fanAboveHumpTwoType t T).1 * u ∧ fanAboveHumpTwoGap t K i = 5 * (fanAboveHumpTwoType t T).2.1 * u ∧ fanAboveHumpTwoSize K (i + 1) = 5 * (fanAboveHumpTwoType t T).2.2 * u ∧
    (i + 1 < K → (T, fanAboveHumpTwoZone K i, fanAboveHumpTwoZone K (i + 1)) ∈ fanAboveHumpTwoSteps ∧ (T, fanAboveHumpTwoZone K i, fanAboveHumpTwoHalf K (i + 1)) ∈ fanAboveHumpTwoLasts ∧ (T, fanAboveHumpTwoHalf K i, fanAboveHumpTwoHalf K (i + 1)) ∈ fanAboveHumpTwoRounds ∧ fanAboveHumpTwoHalf K (i + 1) ≠ 3 ∧ (T, fanAboveHumpTwoHalf K i, fanAboveHumpTwoZone K (i + 1)) ∈ fanAboveHumpTwoFirsts) ∧
    (i + 1 = K → (T, fanAboveHumpTwoZone K i, 3) ∈ fanAboveHumpTwoLasts ∧ (T, fanAboveHumpTwoHalf K i, 3) ∈ fanAboveHumpTwoRounds) := by
  have one : ∀ e : ℕ, (1 : ℝ) ≤ 2 ^ e := fun e => one_le_pow₀ (by norm_num)
  by_cases h1 : 2 * (i + 1) ≤ K
  · have s1 : fanAboveHumpTwoSize K i = 2 ^ i := by unfold fanAboveHumpTwoSize; congr 1; omega
    have s2 : fanAboveHumpTwoSize K (i + 1) = 2 * 2 ^ i := by rw [← pow_succ']; unfold fanAboveHumpTwoSize; congr 1; omega
    refine ⟨0, 2 ^ i / 5, by linarith [one i], ?_, ?_, ?_, fun h => ?_, fun h => by omega⟩
    · rw [s1]; cases t <;> simp [fanAboveHumpTwoType] <;> ring
    · cases t <;> simp [fanAboveHumpTwoGap, fanAboveHumpTwoType, s1, s2] <;> ring
    · rw [s2]; cases t <;> simp [fanAboveHumpTwoType] <;> ring
    · have z1 : fanAboveHumpTwoZone K i = min i 2 := by unfold fanAboveHumpTwoZone; rw [ite_eq_left (by omega)]
      have z2 : fanAboveHumpTwoHalf K i = 0 := by unfold fanAboveHumpTwoHalf; rw [ite_eq_left (by omega)]
      rw [z1, z2]
      unfold fanAboveHumpTwoZone fanAboveHumpTwoHalf
      by_cases h4 : 2 * (i + 1) < K
      · simp only [h4, ite_true]
        rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h3
        · simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
        · simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
        · rw [min_eq_right h3, min_eq_right (show 2 ≤ i + 1 by omega)]
          simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
      · obtain rfl : K = 2 * (i + 1) := by omega
        simp only [h4, ite_false, show 2 * (i + 1) - (i + 1) = i + 1 by omega]
        rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h3
        · simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
        · simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
        · rw [min_eq_right h3, min_eq_right (show 3 ≤ i + 1 by omega), ite_eq_right (show ¬ i + 1 = 1 by omega)]
          simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
  · by_cases h2 : 2 * i < K
    · obtain rfl : K = 2 * i + 1 := by omega
      have s1 : fanAboveHumpTwoSize (2 * i + 1) i = 2 ^ i := by unfold fanAboveHumpTwoSize; congr 1; omega
      have s2 : fanAboveHumpTwoSize (2 * i + 1) (i + 1) = 2 ^ i := by unfold fanAboveHumpTwoSize; congr 1; omega
      have ty : fanAboveHumpTwoType t 1 = (1, 1, 1) := by cases t <;> rfl
      refine ⟨1, 2 ^ i / 5, by linarith [one i], ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
      · rw [s1, ty]; simp; ring
      · rw [ty]; cases t <;> simp [fanAboveHumpTwoGap, s1, s2] <;> ring
      · rw [s2, ty]; simp; ring
      · have h4 : ¬ 2 * (i + 1) < 2 * i + 1 := by omega
        unfold fanAboveHumpTwoZone fanAboveHumpTwoHalf
        simp only [h2, h4, ite_true, ite_false, show 2 * i + 1 - (i + 1) = i by omega]
        rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | h3
        · simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
        · simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
        · rw [min_eq_right (show 2 ≤ i by omega), min_eq_right h3, ite_eq_right (show ¬ i = 1 by omega)]
          simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
      · obtain rfl : i = 0 := by omega
        simp [fanAboveHumpTwoZone, fanAboveHumpTwoHalf, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds]
    · obtain ⟨e, rfl⟩ : ∃ e, K = i + e + 1 := ⟨K - i - 1, by omega⟩
      have s1 : fanAboveHumpTwoSize (i + e + 1) i = 2 * 2 ^ e := by rw [← pow_succ']; unfold fanAboveHumpTwoSize; congr 1; omega
      have s2 : fanAboveHumpTwoSize (i + e + 1) (i + 1) = 2 ^ e := by unfold fanAboveHumpTwoSize; congr 1; omega
      have h4 : ¬ 2 * (i + 1) < i + e + 1 := by omega
      refine ⟨2, 2 ^ e / 5, by linarith [one e], ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
      · rw [s1]; cases t <;> simp [fanAboveHumpTwoType] <;> ring
      · cases t <;> simp [fanAboveHumpTwoGap, fanAboveHumpTwoType, s1, s2] <;> ring
      · rw [s2]; cases t <;> simp [fanAboveHumpTwoType] <;> ring
      · unfold fanAboveHumpTwoZone fanAboveHumpTwoHalf
        simp only [h2, h4, ite_false, show i + e + 1 - i = e + 1 by omega, show i + e + 1 - (i + 1) = e by omega]
        rcases (by omega : e = 1 ∨ e = 2 ∨ 3 ≤ e) with rfl | rfl | h3
        · simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
        · simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
        · rw [min_eq_right (show 3 ≤ e + 1 by omega), min_eq_right h3, ite_eq_right (show ¬ e + 1 = 1 by omega), ite_eq_right (show ¬ e = 1 by omega)]
          simp [fanAboveHumpTwoSteps, fanAboveHumpTwoLasts, fanAboveHumpTwoRounds, fanAboveHumpTwoFirsts]
      · obtain rfl : e = 0 := by omega
        unfold fanAboveHumpTwoZone fanAboveHumpTwoHalf
        simp only [h2, ite_false, show i + 0 + 1 - i = 1 by omega]
        simp [fanAboveHumpTwoLasts, fanAboveHumpTwoRounds]

variable {u D F G R : ℝ}

/-- The potential as a linear form has the right value. -/
theorem fanAboveHumpTwo_val (P : ℤ × ℤ × ℤ) (X : FanAboveHumpTwoLin) (s : ℤ) {k : Bool} (hk : if k then 10 * s * u ≤ X.ev u D F G R else X.ev u D F G R ≤ 10 * s * u) : (fanAboveHumpTwoVal P X s k).ev u D F G R = 1000 * fanAboveHumpTwoReal P (5 * s * u) (X.ev u D F G R) := by
  unfold fanAboveHumpTwoVal fanAboveHumpTwoReal
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus]
  cases k
  · simp only [Bool.false_eq_true, ite_false] at hk ⊢
    rw [max_eq_right (by linarith)]
    simp only [FanAboveHumpTwoLin.ev]; push_cast; ring
  · simp only [ite_true] at hk ⊢
    rw [max_eq_left (by linarith)]
    simp only [FanAboveHumpTwoLin.ev]; push_cast; ring

/-- The sign. -/
theorem fanAboveHumpTwo_sign (v : Bool) (x : FanAboveHumpTwoLin) : (fanAboveHumpTwoSign v x).ev u D F G R = if v then x.ev u D F G R else - x.ev u D F G R := by
  cases v
  · show (fanAboveHumpTwoO.plus (-1) x).ev u D F G R = - x.ev u D F G R
    rw [FanAboveHumpTwoLin.ev_plus]
    simp [fanAboveHumpTwoO, FanAboveHumpTwoLin.ev]
  · rfl

/-- The values of the small forms. -/
theorem fanAboveHumpTwo_ev : fanAboveHumpTwoO.ev u D F G R = 0 ∧ fanAboveHumpTwoD.ev u D F G R = D ∧ fanAboveHumpTwoR.ev u D F G R = R ∧ fanAboveHumpTwoS.ev u D F G R = F + G + D ∧ (∀ c, (fanAboveHumpTwoCross c).ev u D F G R = if c then D + G else F) ∧
    (∀ x y n : ℕ, (fanAboveHumpTwoTour x y n).ev u D F G R = 1990 * (x * F + y * G + n * R)) ∧ ∀ a : ℤ, (⟨a, 0, 0, 0, 0⟩ : FanAboveHumpTwoLin).ev u D F G R = a * u := by
  refine ⟨?_, ?_, ?_, ?_, fun c => ?_, fun x y n => ?_, fun a => ?_⟩
  · simp [fanAboveHumpTwoO, FanAboveHumpTwoLin.ev]
  · simp [fanAboveHumpTwoD, FanAboveHumpTwoLin.ev]
  · simp [fanAboveHumpTwoR, FanAboveHumpTwoLin.ev]
  · simp [fanAboveHumpTwoS, FanAboveHumpTwoLin.ev]; ring
  · cases c <;> simp [fanAboveHumpTwoCross, FanAboveHumpTwoLin.ev]
  · simp only [fanAboveHumpTwoTour, FanAboveHumpTwoLin.ev]; push_cast; ring
  · simp [FanAboveHumpTwoLin.ev]

/-- **The weights at one gap**: `a`, `g`, `s` are the sizes of the column, the gap and the next column in units of `5 u`. -/
structure FanAboveHumpTwoAt (a g s : ℤ) (u D F G R : ℝ) : Prop where
  a0 : 0 ≤ a
  g0 : 0 ≤ g
  s0 : 0 ≤ s
  u0 : 0 ≤ u
  d1 : 5 * a * u ≤ D
  d2 : D ≤ 14 * a * u
  f1 : 5 * g * u ≤ F
  f2 : F ≤ 14 * g * u
  g1 : 5 * g * u ≤ G
  g2 : G ≤ 14 * g * u
  r1 : 5 * s * u ≤ R
  r2 : R ≤ 14 * s * u

variable {a g s : ℤ}

/-- The two halves of the box. -/
theorem FanAboveHumpTwoAt.box (h : FanAboveHumpTwoAt a g s u D F G R) : ∃ k : Bool, FanAboveHumpTwoBox (if k then 10 * a else 5 * a) (if k then 14 * a else 10 * a) g s u D F G R ∧ if k then 10 * a * u ≤ fanAboveHumpTwoD.ev u D F G R else fanAboveHumpTwoD.ev u D F G R ≤ 10 * a * u := by
  rw [fanAboveHumpTwo_ev.2.1]
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases le_total (10 * a * u) D with h | h
  · exact ⟨true, ⟨h1, by push_cast; simpa using h, by push_cast; simpa using h3, h4, h5, h6, h7, h8, h9⟩, by simpa using h⟩
  · exact ⟨false, ⟨h1, by push_cast; simpa using h2, by push_cast; simpa using h, h4, h5, h6, h7, h8, h9⟩, by simpa using h⟩

/-- The way back at the next column is one of two forms. -/
theorem fanAboveHumpTwo_back (u D F G R : ℝ) : ∃ v, (fanAboveHumpTwoBack v).ev u D F G R = min R (F + G + D) ∧ 0 ≤ (fanAboveHumpTwoSign (!v) (fanAboveHumpTwoS.plus (-1) fanAboveHumpTwoR)).ev u D F G R := by
  obtain ⟨-, -, e1, e2, -⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := F) (G := G) (R := R)
  rcases le_total R (F + G + D) with h | h
  · exact ⟨false, by rw [min_eq_left h]; exact e1, by rw [fanAboveHumpTwo_sign, FanAboveHumpTwoLin.ev_plus, e1, e2]; simpa using h⟩
  · exact ⟨true, by rw [min_eq_right h]; exact e2, by rw [fanAboveHumpTwo_sign, FanAboveHumpTwoLin.ev_plus, e1, e2]; simp; linarith⟩

/-- **One step**, for real weights. -/
theorem fanAboveHumpTwo_step {t : Bool} {T z z' : ℕ} (hE : (T, z, z') ∈ fanAboveHumpTwoSteps) {e x y n : ℕ} (he : e < 6) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (hm : fanAboveHumpTwoMoves e x y = true)
    (h : FanAboveHumpTwoAt (fanAboveHumpTwoType t T).1 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) {c : Bool} (hc : (if c then D + G else F) ≤ if c then F else D + G) {e' : ℕ}
    (he' : e' = if c then fanAboveHumpTwoState (x + n) (y + n) (fanAboveHumpTwoJoin (e % 3 == 2) x y n) else fanAboveHumpTwoState (y + n) (x + n) (fanAboveHumpTwoJoin (e % 3 == 2) x y n)) :
    (if c then D + G else F) + min R (F + G + D) + fanAboveHumpTwoReal (fanAboveHumpTwoPot t z' e') (5 * (fanAboveHumpTwoType t T).2.2 * u) (min R (F + G + D)) ≤ 199 / 100 * (x * F + y * G + n * R) + fanAboveHumpTwoReal (fanAboveHumpTwoPot t z e) (5 * (fanAboveHumpTwoType t T).1 * u) D := by
  obtain ⟨k, hb, hk⟩ := h.box
  obtain ⟨v, v1, v2⟩ := fanAboveHumpTwo_back u D F G R
  obtain ⟨k', hk'⟩ : ∃ k' : Bool, if k' then 10 * (fanAboveHumpTwoType t T).2.2 * u ≤ (fanAboveHumpTwoBack v).ev u D F G R else (fanAboveHumpTwoBack v).ev u D F G R ≤ 10 * (fanAboveHumpTwoType t T).2.2 * u := by
    rcases le_total (10 * (fanAboveHumpTwoType t T).2.2 * u) ((fanAboveHumpTwoBack v).ev u D F G R) with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := F) (G := G) (R := R)
  have key := fanAboveHumpTwo_step_ok t _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ hm c v k' k
  unfold fanAboveHumpTwoStep at key
  dsimp only at key
  rw [← he'] at key
  have := fanAboveHumpTwo_holds key h.g0 h.s0 hb (by
    rw [FanAboveHumpTwoLin.ev_plus, o5, o5]
    cases c <;> simp at hc ⊢ <;> linarith) v2 (by
    rw [fanAboveHumpTwo_sign, FanAboveHumpTwoLin.ev_plus]
    have := o7 1
    cases k' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hk' ⊢ <;> push_cast at this ⊢ <;> rw [this] <;> linarith)
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, fanAboveHumpTwo_val _ _ _ hk, fanAboveHumpTwo_val _ _ _ hk', o1, o2, o5, o6, v1] at this
  push_cast at this
  linarith

/-- **The last step**, for real weights: `q = 3` if `t` lies in the last column. -/
theorem fanAboveHumpTwo_last {t : Bool} {T z q : ℕ} (hE : (T, z, q) ∈ fanAboveHumpTwoLasts) {e x y n : ℕ} (he : e < 6) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (hm : fanAboveHumpTwoMoves e x y = true)
    (h : FanAboveHumpTwoAt (fanAboveHumpTwoType t T).1 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) {a c : Bool} (p1 : (x + n + if a then 0 else 1) % 2 = (y + n + if a then 1 else 0) % 2) (hq : q = 3 → fanAboveHumpTwoJoin (e % 3 == 2) x y n = true ∧ (x + n + if a then 0 else 1) % 2 = 0)
    (hc : if c = a then (if c then D + G else F) + 3 * (5 * (fanAboveHumpTwoType t T).2.2 * u) ≤ if c then F else D + G else (if c then D + G else F) ≤ (if c then F else D + G) + 3 * (5 * (fanAboveHumpTwoType t T).2.2 * u)) :
    (if c then D + G else F) + (if c = a then min R (F + G + D) else 0) + (if q = 3 then R else fanAboveHumpTwoTail t q (fanAboveHumpTwoSame (x + n + if a then 0 else 1) (y + n + if a then 1 else 0) (fanAboveHumpTwoJoin (e % 3 == 2) x y n)) / 1000 * (5 * (fanAboveHumpTwoType t T).2.2 * u)) ≤
      199 / 100 * (x * F + y * G + n * R) + fanAboveHumpTwoReal (fanAboveHumpTwoPot t z e) (5 * (fanAboveHumpTwoType t T).1 * u) D := by
  obtain ⟨k, hb, hk⟩ := h.box
  obtain ⟨v, v1, v2⟩ := fanAboveHumpTwo_back u D F G R
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := F) (G := G) (R := R)
  have key := fanAboveHumpTwo_last_ok t _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ hm a p1 hq c v k
  unfold fanAboveHumpTwoLast at key
  dsimp only at key
  have := fanAboveHumpTwo_holds key h.g0 h.s0 hb (by
    rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, o5, o5]
    have := o7 1
    push_cast at this
    rw [this]
    cases c <;> cases a <;> simp at hc ⊢ <;> linarith) v2 o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, fanAboveHumpTwo_val _ _ _ hk, o1, o2, o5, o6, v1] at this
  by_cases q2 : q = 3
  · rw [ite_eq_left q2, FanAboveHumpTwoLin.ev_plus, o1, o3] at this
    rw [ite_eq_left q2]
    by_cases ca : c = a
    · simp only [ca, beq_self_eq_true, ite_true] at this ⊢; push_cast at this; linarith
    · simp only [beq_eq_false_iff_ne.2 ca, ca, Bool.false_eq_true, ite_false] at this ⊢; push_cast at this; linarith
  · rw [ite_eq_right q2, o7] at this
    rw [ite_eq_right q2]
    by_cases ca : c = a
    · simp only [ca, beq_self_eq_true, ite_true] at this ⊢; push_cast at this; linarith
    · simp only [beq_eq_false_iff_ne.2 ca, ca, Bool.false_eq_true, ite_false] at this ⊢; push_cast at this; linarith

/-- A box without the way back. -/
theorem FanAboveHumpTwoAt.flat (h : FanAboveHumpTwoAt a g s u D F G R) : FanAboveHumpTwoBox 5 14 g s u (5 * u) F G R :=
  ⟨h.u0, by push_cast; exact le_rfl, by push_cast; linarith [h.u0], h.f1, h.f2, h.g1, h.g2, h.r1, h.r2⟩

/-- **One gap of the round trip behind `t`**, for real weights. -/
theorem fanAboveHumpTwo_round {t : Bool} {T q q' : ℕ} (hE : (T, q, q') ∈ fanAboveHumpTwoRounds) {e x y n : ℕ} (he : e < 5) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (p : fanAboveHumpTwoOuter e x y = true) (hq : q' = 3 → fanAboveHumpTwoJoin (e == 2 || e == 4) x y n = true ∧ (x + n) % 2 = 0)
    (h : FanAboveHumpTwoAt (fanAboveHumpTwoType t T).1 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) :
    F + G + (if q' = 3 then R else fanAboveHumpTwoTail t q' (fanAboveHumpTwoSame (x + n) (y + n) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)) / 1000 * (5 * (fanAboveHumpTwoType t T).2.2 * u)) ≤ 199 / 100 * (x * F + y * G + n * R) + fanAboveHumpTwoTail t q e / 1000 * (5 * (fanAboveHumpTwoType t T).1 * u) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := 5 * u) (F := F) (G := G) (R := R)
  have key := fanAboveHumpTwo_round_ok t _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ p hq
  unfold fanAboveHumpTwoRound at key
  dsimp only at key
  have := fanAboveHumpTwo_holds key h.g0 h.s0 h.flat o1.ge o1.ge o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, o6, o7, show (⟨0, 0, 1000, 1000, 0⟩ : FanAboveHumpTwoLin).ev u (5 * u) F G R = 1000 * (F + G) by simp [FanAboveHumpTwoLin.ev]; ring] at this
  by_cases q2 : q' = 3
  · rw [ite_eq_left q2, FanAboveHumpTwoLin.ev_plus, o1, o3] at this
    rw [ite_eq_left q2]; push_cast at this; linarith
  · rw [ite_eq_right q2, o7] at this
    rw [ite_eq_right q2]; push_cast at this; linarith

/-- **One gap of the round trip before `s`**, for real weights. -/
theorem fanAboveHumpTwo_trip {t : Bool} {T q q' : ℕ} (hE : (T, q, q') ∈ fanAboveHumpTwoRounds) {e x y n : ℕ} (he : e < 5) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (p : fanAboveHumpTwoOuter e x y = true) (hq : q' = 3 → (x + n) % 2 = 1)
    (h : FanAboveHumpTwoAt (fanAboveHumpTwoType t T).1 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) :
    fanAboveHumpTwoLeft t q e / 1000 * (5 * (fanAboveHumpTwoType t T).1 * u) + F + G ≤ 199 / 100 * (x * F + y * G + n * R) + if q' = 3 then 0 else fanAboveHumpTwoLeft t q' (fanAboveHumpTwoSame (x + n) (y + n) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)) / 1000 * (5 * (fanAboveHumpTwoType t T).2.2 * u) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := 5 * u) (F := F) (G := G) (R := R)
  have key := fanAboveHumpTwo_trip_ok t _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ p hq
  unfold fanAboveHumpTwoTrip at key
  dsimp only at key
  have := fanAboveHumpTwo_holds key h.g0 h.s0 h.flat o1.ge o1.ge o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, o6] at this
  by_cases q2 : q' = 3
  · simp only [q2, ite_true, FanAboveHumpTwoLin.ev] at this ⊢; push_cast at this; linarith
  · simp only [q2, ite_false, FanAboveHumpTwoLin.ev] at this ⊢; push_cast at this; linarith

/-- **The start behind the first column**, for real weights. -/
theorem fanAboveHumpTwo_start {t : Bool} {T q z : ℕ} (hE : (T, q, z) ∈ fanAboveHumpTwoFirsts) {e x y n : ℕ} (he : e < 5) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (p : fanAboveHumpTwoOuter e x y = true)
    (h : FanAboveHumpTwoAt (fanAboveHumpTwoType t T).2.2 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u D F G R) (hD : D ≤ R) (hD' : D ≤ F + G + 14 * (fanAboveHumpTwoType t T).1 * u) :
    fanAboveHumpTwoLeft t q e / 1000 * (5 * (fanAboveHumpTwoType t T).1 * u) + F + G + fanAboveHumpTwoReal (fanAboveHumpTwoPot t z (fanAboveHumpTwoState (x + n) (y + n + 1) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n))) (5 * (fanAboveHumpTwoType t T).2.2 * u) D ≤ 199 / 100 * (x * F + y * G + n * R) := by
  obtain ⟨k, hb, hk⟩ := h.box
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := F) (G := G) (R := R)
  have key := fanAboveHumpTwo_start_ok t _ hE ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ k p
  unfold fanAboveHumpTwoStart at key
  dsimp only at key
  have := fanAboveHumpTwo_holds key h.g0 h.s0 hb (by rw [FanAboveHumpTwoLin.ev_plus, o2, o3]; push_cast; linarith) (by simp only [FanAboveHumpTwoLin.ev]; push_cast; linarith) o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, FanAboveHumpTwoLin.ev_plus, fanAboveHumpTwo_val _ _ _ hk, o2, o6] at this
  simp only [FanAboveHumpTwoLin.ev] at this
  push_cast at this
  linarith

/-- **`s` and `t` in one column**, for real weights, second direction. -/
theorem fanAboveHumpTwo_pair {T q q' : ℕ} (hE : (T, q, q') ∈ fanAboveHumpTwoRounds) (h3 : q' ≠ 3) {e x y n : ℕ} (he : e < 5) (hx : x ≤ 2) (hy : y ≤ 2) (hn : n ≤ 2) (p : fanAboveHumpTwoOuter e x y = true)
    (h : FanAboveHumpTwoAt (fanAboveHumpTwoType true T).2.2 (fanAboveHumpTwoType true T).2.1 (fanAboveHumpTwoType true T).2.2 u D F G R) (hD : D ≤ R) (hD' : D ≤ F + G + 14 * (fanAboveHumpTwoType true T).1 * u) :
    fanAboveHumpTwoLeft true q e / 1000 * (5 * (fanAboveHumpTwoType true T).1 * u) + F + G + D + fanAboveHumpTwoTail true q' (fanAboveHumpTwoSame (x + n + 1) (y + n + 1) (fanAboveHumpTwoJoin (e == 2 || e == 4) x y n)) / 1000 * (5 * (fanAboveHumpTwoType true T).2.2 * u) ≤ 199 / 100 * (x * F + y * G + n * R) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := F) (G := G) (R := R)
  have key := fanAboveHumpTwo_pair_ok _ hE h3 ⟨e, he⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨n, by omega⟩ p
  unfold fanAboveHumpTwoPair at key
  dsimp only at key
  have hb : FanAboveHumpTwoBox (5 * (fanAboveHumpTwoType true T).2.2) (14 * (fanAboveHumpTwoType true T).2.2) (fanAboveHumpTwoType true T).2.1 (fanAboveHumpTwoType true T).2.2 u D F G R := ⟨h.u0, by push_cast; exact h.d1, by push_cast; exact h.d2, h.f1, h.f2, h.g1, h.g2, h.r1, h.r2⟩
  have := fanAboveHumpTwo_holds key h.g0 h.s0 hb (by rw [FanAboveHumpTwoLin.ev_plus, o2, o3]; push_cast; linarith) (by simp only [FanAboveHumpTwoLin.ev]; push_cast; linarith) o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, o6] at this
  simp only [FanAboveHumpTwoLin.ev] at this
  push_cast at this
  linarith

/-- **The start at column `0`**, for real weights. -/
theorem fanAboveHumpTwo_zero (t : Bool) {n : ℕ} (hn : n ≤ 2) (u0 : 0 ≤ u) (d1 : 5 * u ≤ D) (d2 : D ≤ 14 * u) : D + fanAboveHumpTwoReal (fanAboveHumpTwoPot t 0 (fanAboveHumpTwoState n (n + 1) (n != 0))) (5 * u) D ≤ 199 / 100 * (n * D) := by
  have h : FanAboveHumpTwoAt 1 1 1 u D D D D := ⟨by norm_num, by norm_num, by norm_num, u0, by simpa using d1, by simpa using d2, by simpa using d1, by simpa using d2, by simpa using d1, by simpa using d2, by simpa using d1, by simpa using d2⟩
  obtain ⟨k, hb, hk⟩ := h.box
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := fanAboveHumpTwo_ev (u := u) (D := D) (F := D) (G := D) (R := D)
  have key := fanAboveHumpTwo_zero_ok t ⟨n, by omega⟩ k
  unfold fanAboveHumpTwoZero at key
  have := fanAboveHumpTwo_holds key (by norm_num) (by norm_num) (by simpa using hb) o1.ge o1.ge o1.ge
  rw [FanAboveHumpTwoLin.ev_plus, fanAboveHumpTwo_val _ _ _ hk, o2] at this
  simp only [FanAboveHumpTwoLin.ev] at this
  push_cast at this
  rw [show 5 * (1 : ℝ) * u = 5 * u by ring] at this
  linarith

end Reals

/-! ## The whole ladder, as numbers -/

section Whole

/-- **The weights of a ladder** with `K` gaps, up to `14/5` times their sizes, and the way back `D i` between the two nodes of column `i` over the columns up to `i`. -/
structure FanAboveHumpTwoWeights (t : Bool) (K : ℕ) (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) : Prop where
  rung : ∀ i ≤ K, fanAboveHumpTwoSize K i ≤ ρ i ∧ ρ i ≤ 14 / 5 * fanAboveHumpTwoSize K i
  side : ∀ a, ∀ j < K, fanAboveHumpTwoGap t K j ≤ σ a j ∧ σ a j ≤ 14 / 5 * fanAboveHumpTwoGap t K j
  zero : D 0 = ρ 0
  succ : ∀ i < K, D (i + 1) = min (ρ (i + 1)) (σ false i + σ true i + D i)

/-- The price of crossing gap `i` from the side `f`: over the link there (`c = false`), or first back to the other node. -/
def fanAboveHumpTwoPay (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) (i : ℕ) (f c : Bool) : ℝ := if c then D i + σ (!f) i else σ f i

/-- **The choice at a gap**: the cheaper way. -/
noncomputable def fanAboveHumpTwoGo (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) (i : ℕ) (f : Bool) : Bool := decide (D i + σ (!f) i < σ f i)

/-- **The choice at the last gap before `t`** (`a`: `t` lies on the other side): the way to the other node of this column, unless it costs more than three sizes of the column more. -/
noncomputable def fanAboveHumpTwoStop (K : ℕ) (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) (i : ℕ) (f a : Bool) : Bool := if fanAboveHumpTwoPay σ D i f (!a) ≤ fanAboveHumpTwoPay σ D i f a + 3 * fanAboveHumpTwoSize K (i + 1) then !a else a

/-- The round trip from column `y` over the last column. -/
noncomputable def fanAboveHumpTwoBehind (K : ℕ) (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (y : ℕ) : ℝ := ∑ j ∈ Finset.Ico y K, (σ false j + σ true j) + ρ K

/-- The round trip from column `x` over the first column. -/
noncomputable def fanAboveHumpTwoBefore (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (x : ℕ) : ℝ := ∑ j ∈ Finset.range x, (σ false j + σ true j) + ρ 0

/-- **What the robot pays** from the side `f` of column `i`, all columns up to `i` finished, to `t` on the side `b'` of column `i + k + 1`. -/
noncomputable def fanAboveHumpTwoRest (K : ℕ) (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) (b' : Bool) : ℕ → ℕ → Bool → ℝ
  | 0, i, f => fanAboveHumpTwoPay σ D i f (fanAboveHumpTwoStop K σ D i f (b' != f)) + (if fanAboveHumpTwoStop K σ D i f (b' != f) = (b' != f) then D (i + 1) else 0) + fanAboveHumpTwoBehind K ρ σ (i + 1)
  | k + 1, i, f => fanAboveHumpTwoPay σ D i f (fanAboveHumpTwoGo σ D i f) + D (i + 1) + fanAboveHumpTwoRest K ρ σ D b' k (i + 1) (if fanAboveHumpTwoGo σ D i f then f else !f)

variable {t : Bool} {K : ℕ} {ρ : ℕ → ℝ} {σ : Bool → ℕ → ℝ} {D : ℕ → ℝ}

/-- The three sizes fit together. -/
theorem fanAboveHumpTwo_type_pos (t : Bool) (T : ℕ) : 0 ≤ (fanAboveHumpTwoType t T).1 ∧ 0 ≤ (fanAboveHumpTwoType t T).2.1 ∧ 0 ≤ (fanAboveHumpTwoType t T).2.2 ∧ (fanAboveHumpTwoType t T).2.2 ≤ 2 * (fanAboveHumpTwoType t T).2.1 + (fanAboveHumpTwoType t T).1 := by
  rcases T with _ | _ | T <;> cases t <;> simp [fanAboveHumpTwoType]

/-- The way back lies between the size of the column and its rung. -/
theorem FanAboveHumpTwoWeights.back (h : FanAboveHumpTwoWeights t K ρ σ D) : ∀ i ≤ K, fanAboveHumpTwoSize K i ≤ D i ∧ D i ≤ ρ i
  | 0, hi => by rw [h.zero]; exact ⟨(h.rung 0 hi).1, le_rfl⟩
  | i + 1, hi => by
    rw [h.succ i (by omega)]
    refine ⟨le_min (h.rung _ hi).1 ?_, min_le_left _ _⟩
    obtain ⟨T, u, u0, e1, e2, e3, -⟩ := fanAboveHumpTwo_type t (show i < K by omega)
    obtain ⟨-, -, -, p⟩ := fanAboveHumpTwo_type_pos t T
    have p' : ((fanAboveHumpTwoType t T).2.2 : ℝ) ≤ 2 * (fanAboveHumpTwoType t T).2.1 + (fanAboveHumpTwoType t T).1 := by exact_mod_cast p
    have := mul_le_mul_of_nonneg_right p' (show 0 ≤ 5 * u by linarith)
    have a1 := (h.side false i (by omega)).1
    have a2 := (h.side true i (by omega)).1
    have a3 := (h.back i (by omega)).1
    rw [e2] at a1 a2
    rw [e1] at a3
    rw [e3]
    linarith

/-- The way back at the next column, from either side. -/
theorem FanAboveHumpTwoWeights.next (h : FanAboveHumpTwoWeights t K ρ σ D) {i : ℕ} (hi : i < K) (f : Bool) : D (i + 1) = min (ρ (i + 1)) (σ f i + σ (!f) i + D i) := by
  rw [h.succ i hi, fanAboveHump_sides f fun a => σ a i]

/-- **All that is known at one gap.** -/
theorem FanAboveHumpTwoWeights.gap (h : FanAboveHumpTwoWeights t K ρ σ D) {i : ℕ} (hi : i < K) : ∃ T : ℕ, ∃ u : ℝ, 0 ≤ u ∧ fanAboveHumpTwoSize K i = 5 * (fanAboveHumpTwoType t T).1 * u ∧ fanAboveHumpTwoSize K (i + 1) = 5 * (fanAboveHumpTwoType t T).2.2 * u ∧
    (∀ f, FanAboveHumpTwoAt (fanAboveHumpTwoType t T).1 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u (D i) (σ f i) (σ (!f) i) (ρ (i + 1))) ∧
    (∀ f, FanAboveHumpTwoAt (fanAboveHumpTwoType t T).2.2 (fanAboveHumpTwoType t T).2.1 (fanAboveHumpTwoType t T).2.2 u (D (i + 1)) (σ f i) (σ (!f) i) (ρ (i + 1))) ∧ (∀ f, D (i + 1) ≤ σ f i + σ (!f) i + 14 * (fanAboveHumpTwoType t T).1 * u) ∧
    (i + 1 < K → (T, fanAboveHumpTwoZone K i, fanAboveHumpTwoZone K (i + 1)) ∈ fanAboveHumpTwoSteps ∧ (T, fanAboveHumpTwoZone K i, fanAboveHumpTwoHalf K (i + 1)) ∈ fanAboveHumpTwoLasts ∧ (T, fanAboveHumpTwoHalf K i, fanAboveHumpTwoHalf K (i + 1)) ∈ fanAboveHumpTwoRounds ∧ fanAboveHumpTwoHalf K (i + 1) ≠ 3 ∧ (T, fanAboveHumpTwoHalf K i, fanAboveHumpTwoZone K (i + 1)) ∈ fanAboveHumpTwoFirsts) ∧
    (i + 1 = K → (T, fanAboveHumpTwoZone K i, 3) ∈ fanAboveHumpTwoLasts ∧ (T, fanAboveHumpTwoHalf K i, 3) ∈ fanAboveHumpTwoRounds) := by
  obtain ⟨T, u, u0, e1, e2, e3, l1, l2⟩ := fanAboveHumpTwo_type t hi
  obtain ⟨p1, p2, p3, -⟩ := fanAboveHumpTwo_type_pos t T
  have u0' : 0 ≤ u := by linarith
  have r := h.rung (i + 1) hi
  have s := fun a => h.side a i hi
  have r0 := h.rung i hi.le
  have d := h.back i hi.le
  have d' := h.back (i + 1) hi
  rw [e1] at r0 d
  rw [e2] at s
  rw [e3] at r d'
  refine ⟨T, u, u0', e1, e3, fun f => ?_, fun f => ?_, fun f => ?_, l1, l2⟩
  · exact ⟨p1, p2, p3, u0', d.1, by linarith [d.2, r0.2], (s f).1, by linarith [(s f).2], (s _).1, by linarith [(s (!f)).2], r.1, by linarith [r.2]⟩
  · exact ⟨p3, p2, p3, u0', d'.1, by linarith [d'.2, r.2], (s f).1, by linarith [(s f).2], (s _).1, by linarith [(s (!f)).2], r.1, by linarith [r.2]⟩
  · have := min_le_right (ρ (i + 1)) (σ f i + σ (!f) i + D i)
    rw [← h.next hi f] at this
    linarith [d.2, r0.2]

/-! ### States -/

/-- What a state says. -/
theorem fanAboveHumpTwo_state {p q : ℕ} {J : Bool} (h : J = true → p ≠ 0 ∧ q ≠ 0) : fanAboveHumpTwoState p q J < 6 ∧ (3 ≤ fanAboveHumpTwoState p q J ↔ p % 2 = 1) ∧ (fanAboveHumpTwoState p q J % 3 == 2) = J := by
  unfold fanAboveHumpTwoState
  cases J
  · by_cases h1 : p % 2 = 1
    · by_cases h2 : q = 0 <;> simp [h1, h2]
    · by_cases h2 : p = 0 <;> simp [h1, h2]
  · obtain ⟨h2, h3⟩ := h rfl
    by_cases h1 : p % 2 = 1 <;> simp [h1, h2, h3]

/-- What a state outside says. -/
theorem fanAboveHumpTwo_same {p q : ℕ} {J : Bool} (h : J = true → p ≠ 0 ∧ q ≠ 0) : fanAboveHumpTwoSame p q J < 5 ∧ (3 ≤ fanAboveHumpTwoSame p q J ↔ p % 2 = 1) ∧ (fanAboveHumpTwoSame p q J == 2 || fanAboveHumpTwoSame p q J == 4) = J := by
  unfold fanAboveHumpTwoSame
  cases J
  · by_cases h1 : p % 2 = 1
    · simp [h1]
    · by_cases h2 : p = 0 ∨ q = 0 <;> simp [h1, h2]
  · obtain ⟨h2, h3⟩ := h rfl
    by_cases h1 : p % 2 = 1 <;> simp [h1, h2, h3]

/-- The order of the nodes does not matter there. -/
theorem fanAboveHumpTwo_same_swap {p q : ℕ} (J : Bool) (h : p % 2 = q % 2) : fanAboveHumpTwoSame p q J = fanAboveHumpTwoSame q p J := by
  unfold fanAboveHumpTwoSame
  rw [h]
  simp only [or_comm]

/-- Nor for the connection. -/
theorem fanAboveHumpTwo_join_side (J : Bool) (g : Bool → ℕ) (n : ℕ) (f : Bool) : fanAboveHumpTwoJoin J (g f) (g (!f)) n = fanAboveHumpTwoJoin J (g false) (g true) n := by
  cases f
  · rfl
  · simp only [fanAboveHumpTwoJoin, Bool.not_true, Bool.and_comm (g true != 0)]

/-- Joined nodes are visited. -/
theorem fanAboveHumpTwo_join_pos {J : Bool} {g : Bool → ℕ} {n : ℕ} (h : fanAboveHumpTwoJoin J (g false) (g true) n = true) : n ≠ 0 ∨ ∀ a, g a ≠ 0 := by
  simp only [fanAboveHumpTwoJoin, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨-, h1, h2⟩ | h
  · right; intro a; cases a; exacts [h1, h2]
  · exact Or.inl h

/-- The moves inside. -/
theorem fanAboveHumpTwo_moves {p q x y : ℕ} {J : Bool} (h : J = true → p ≠ 0 ∧ q ≠ 0) (h1 : (p + x) % 2 = 0) (h2 : (q + y) % 2 = 0) (h3 : (p + q) % 2 = 1) (h4 : J = true ∨ (x ≠ 0 ∧ y ≠ 0)) : fanAboveHumpTwoMoves (fanAboveHumpTwoState p q J) x y = true := by
  obtain ⟨-, e1, e2⟩ := fanAboveHumpTwo_state h
  unfold fanAboveHumpTwoMoves
  rw [e2]
  have a1 : decide (x % 2 = 1) = decide (3 ≤ fanAboveHumpTwoState p q J) := decide_eq_decide.2 (by rw [e1]; omega)
  have a2 : decide (y % 2 = 1) = !decide (3 ≤ fanAboveHumpTwoState p q J) := by rw [← decide_not]; exact decide_eq_decide.2 (by rw [e1]; omega)
  rw [a1, a2]
  simpa using h4

/-- The moves outside. -/
theorem fanAboveHumpTwo_outer {p q x y : ℕ} {J : Bool} (h : J = true → p ≠ 0 ∧ q ≠ 0) (h1 : (p + x) % 2 = 0) (h2 : (q + y) % 2 = 0) (h3 : p % 2 = q % 2) (h4 : J = true ∨ (x ≠ 0 ∧ y ≠ 0)) (h5 : x ≠ 0 ∨ y ≠ 0) : fanAboveHumpTwoOuter (fanAboveHumpTwoSame p q J) x y = true := by
  obtain ⟨-, e1, e2⟩ := fanAboveHumpTwo_same h
  unfold fanAboveHumpTwoOuter
  rw [e2]
  have a1 : decide (x % 2 = 1) = decide (3 ≤ fanAboveHumpTwoSame p q J) := decide_eq_decide.2 (by rw [e1]; omega)
  have a2 : decide (y % 2 = 1) = decide (3 ≤ fanAboveHumpTwoSame p q J) := decide_eq_decide.2 (by rw [e1]; omega)
  rw [a1, a2]
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
  exact ⟨h5, h4⟩

variable {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- **What is left of a tour** at column `i`, with `r` gaps behind the next column; `J` says whether the two nodes of column `i` are joined so far. -/
def FanAboveHumpTwoAhead (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) (r i : ℕ) (J : Bool) : Prop :=
  (J = true ∨ (m false i ≠ 0 ∧ m true i ≠ 0)) ∧ (m false i ≠ 0 ∨ m true i ≠ 0) ∧ fanAboveHumpJoin n m r (i + 1) (fanAboveHumpNext J (m false i) (m true i))

/-- One column further. -/
theorem FanAboveHumpTwoAhead.next {r i : ℕ} {J : Bool} (h : FanAboveHumpTwoAhead n m (r + 1) i J) : FanAboveHumpTwoAhead n m r (i + 1) (fanAboveHumpTwoJoin J (m false i) (m true i) (n (i + 1))) := h.2.2

/-- At the end all is joined. -/
theorem FanAboveHumpTwoAhead.last {i : ℕ} {J : Bool} (h : FanAboveHumpTwoAhead n m 0 i J) : fanAboveHumpTwoJoin J (m false i) (m true i) (n (i + 1)) = true := h.2.2

/-- The same from the side `f`. -/
theorem FanAboveHumpTwoAhead.both {r i : ℕ} {J : Bool} (h : FanAboveHumpTwoAhead n m r i J) (f : Bool) : (J = true ∨ (m f i ≠ 0 ∧ m (!f) i ≠ 0)) ∧ (m f i ≠ 0 ∨ m (!f) i ≠ 0) := by
  cases f
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.1.imp id And.symm, h.2.1.symm⟩

/-- The price of the passages from gap `i` on. -/
noncomputable def fanAboveHumpTwoAfter (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) (r i : ℕ) : ℝ := (m false i * σ false i + m true i * σ true i) + fanAboveHumpCost ρ σ n m r (i + 1)

/-- One gap less. -/
theorem fanAboveHumpTwo_after (r i : ℕ) (f : Bool) : fanAboveHumpTwoAfter ρ σ n m (r + 1) i = (m f i * σ f i + m (!f) i * σ (!f) i + n (i + 1) * ρ (i + 1)) + fanAboveHumpTwoAfter ρ σ n m r (i + 1) := by
  unfold fanAboveHumpTwoAfter
  rw [fanAboveHumpCost, fanAboveHump_sides f fun a => (m a i : ℝ) * σ a i]
  ring

/-- The last gap. -/
theorem fanAboveHumpTwo_after_last (i : ℕ) (f : Bool) : fanAboveHumpTwoAfter ρ σ n m 0 i = m f i * σ f i + m (!f) i * σ (!f) i + n (i + 1) * ρ (i + 1) := by
  unfold fanAboveHumpTwoAfter
  rw [fanAboveHumpCost, fanAboveHump_sides f fun a => (m a i : ℝ) * σ a i]

/-- The round trip, one gap less. -/
theorem fanAboveHumpTwo_behind {i : ℕ} (hi : i < K) : fanAboveHumpTwoBehind K ρ σ i = σ false i + σ true i + fanAboveHumpTwoBehind K ρ σ (i + 1) := by
  unfold fanAboveHumpTwoBehind
  rw [Finset.sum_eq_sum_Ico_succ_bot hi, add_assoc]

/-- **The round trip behind `t`** against the rest of a tour. -/
theorem fanAboveHumpTwo_tail (h : FanAboveHumpTwoWeights t K ρ σ D) (m2 : ∀ a j, m a j ≤ 2) (n2 : ∀ i, n i ≤ 2) (mK : ∀ a, m a K = 0) : ∀ (r i : ℕ) (J : Bool) (d : Bool → ℕ), i + r + 1 = K → FanAboveHumpTwoAhead n m r i J → (∀ a, (d a + m a i) % 2 = 0) → d false % 2 = d true % 2 → (J = true → ∀ a, d a ≠ 0) →
    (∀ a j, i ≤ j → j < K → (m a j + n (j + 1) + m a (j + 1)) % 2 = 0) → fanAboveHumpTwoBehind K ρ σ i ≤ 199 / 100 * fanAboveHumpTwoAfter ρ σ n m r i + fanAboveHumpTwoTail t (fanAboveHumpTwoHalf K i) (fanAboveHumpTwoSame (d false) (d true) J) / 1000 * fanAboveHumpTwoSize K i
  | 0, i, J, d, hr, hA, hd, hp, hJ, hE => by
    obtain ⟨T, u, u0, e1, e2, w1, -, -, -, l2⟩ := h.gap (show i < K by omega)
    have hJ' : J = true → d false ≠ 0 ∧ d true ≠ 0 := fun j => ⟨hJ j _, hJ j _⟩
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have key := fanAboveHumpTwo_round (l2 (by omega)).2 s1 (m2 false i) (m2 true i) (n2 (i + 1)) (fanAboveHumpTwo_outer hJ' (hd _) (hd _) hp hA.1 hA.2.1) (fun _ => ⟨by rw [s3]; exact hA.last, by
      have := hE false i le_rfl (by omega)
      rw [show i + 1 = K by omega, mK] at this
      rw [show i + 1 = K by omega]; omega⟩) (w1 false)
    rw [ite_eq_left rfl, ← e1] at key
    rw [fanAboveHumpTwo_behind (by omega), fanAboveHumpTwo_after_last i false]
    unfold fanAboveHumpTwoBehind
    rw [show i + 1 = K by omega] at key ⊢
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Bool.not_false] at key ⊢
    linarith
  | r + 1, i, J, d, hr, hA, hd, hp, hJ, hE => by
    obtain ⟨T, u, u0, e1, e2, w1, -, -, l1, -⟩ := h.gap (show i < K by omega)
    obtain ⟨-, -, l1, l3, -⟩ := l1 (by omega)
    have hJ' : J = true → d false ≠ 0 ∧ d true ≠ 0 := fun j => ⟨hJ j _, hJ j _⟩
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have key := fanAboveHumpTwo_round l1 s1 (m2 false i) (m2 true i) (n2 (i + 1)) (fanAboveHumpTwo_outer hJ' (hd _) (hd _) hp hA.1 hA.2.1) (fun e => absurd e l3) (w1 false)
    rw [ite_eq_right l3, ← e1, ← e2, s3] at key
    have ih := fanAboveHumpTwo_tail h m2 n2 mK r (i + 1) _ (fun a => m a i + n (i + 1)) (by omega) hA.next (fun a => hE a i le_rfl (by omega)) (by have := hd false; have := hd true; show (m false i + n (i + 1)) % 2 = (m true i + n (i + 1)) % 2; omega) (fun j a => by
      rcases fanAboveHumpTwo_join_pos (g := fun a => m a i) j with h | h
      · show m a i + n (i + 1) ≠ 0; omega
      · have := h a; show m a i + n (i + 1) ≠ 0; omega) (fun a j h1 h2 => hE a j (by omega) h2)
    rw [fanAboveHumpTwo_behind (by omega), fanAboveHumpTwo_after r i false]
    simp only [Bool.not_false] at key ih ⊢
    linarith

/-- **The columns between `s` and `t`** against the rest of a tour. -/
theorem fanAboveHumpTwo_rest (h : FanAboveHumpTwoWeights t K ρ σ D) (m2 : ∀ a j, m a j ≤ 2) (n2 : ∀ i, n i ≤ 2) (mK : ∀ a, m a K = 0) {y : ℕ} {b' : Bool} : ∀ (k i r : ℕ) (f J : Bool) (d : Bool → ℕ), i + k + 1 = y → y ≤ K → i + r + 1 = K → FanAboveHumpTwoAhead n m r i J → (∀ a, (d a + m a i) % 2 = 0) → (d f + d (!f)) % 2 = 1 → (J = true → ∀ a, d a ≠ 0) →
    (∀ a j, i ≤ j → j < K → (m a j + n (j + 1) + m a (j + 1) + if a = b' ∧ j + 1 = y then 1 else 0) % 2 = 0) → fanAboveHumpTwoRest K ρ σ D b' k i f ≤ 199 / 100 * fanAboveHumpTwoAfter ρ σ n m r i + fanAboveHumpTwoReal (fanAboveHumpTwoPot t (fanAboveHumpTwoZone K i) (fanAboveHumpTwoState (d f) (d (!f)) J)) (fanAboveHumpTwoSize K i) (D i)
  | 0, i, r, f, J, d, hy, hK, hr, hA, hd, hp, hJ, hE => by
    have hJ' : J = true → d f ≠ 0 ∧ d (!f) ≠ 0 := fun j => ⟨hJ j _, hJ j _⟩
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_state hJ'
    obtain ⟨T, u, u0, e1, e2, w1, -, -, l1, l2⟩ := h.gap (show i < K by omega)
    have hm := fanAboveHumpTwo_moves hJ' (hd _) (hd _) hp (hA.both f).1
    obtain ⟨a, ha⟩ : ∃ a, a = (b' != f) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = fanAboveHumpTwoStop K σ D i f a := ⟨_, rfl⟩
    have side : ∀ x : ℕ, (x + if a then 0 else 1) = x + (if f = b' then 1 else 0) ∧ (x + if a then 1 else 0) = x + if (!f) = b' then 1 else 0 := by
      intro x; subst ha; cases b' <;> cases f <;> simp
    have q1 := hE f i le_rfl (by omega)
    have q2 := hE (!f) i le_rfl (by omega)
    have q3 := hd f
    have q4 := hd (!f)
    simp only [show i + 1 = y by omega, and_true] at q1 q2
    have p1 : (m f i + n (i + 1) + if a then 0 else 1) % 2 = (m (!f) i + n (i + 1) + if a then 1 else 0) % 2 := by
      cases a <;> simp <;> omega
    have choice : if c = a then (if c then D i + σ (!f) i else σ f i) + 3 * (5 * (fanAboveHumpTwoType t T).2.2 * u) ≤ if c then σ f i else D i + σ (!f) i else (if c then D i + σ (!f) i else σ f i) ≤ (if c then σ f i else D i + σ (!f) i) + 3 * (5 * (fanAboveHumpTwoType t T).2.2 * u) := by
      rw [← e2]
      unfold fanAboveHumpTwoStop at hc
      by_cases h1 : fanAboveHumpTwoPay σ D i f (!a) ≤ fanAboveHumpTwoPay σ D i f a + 3 * fanAboveHumpTwoSize K (i + 1)
      · rw [ite_eq_left h1] at hc
        subst hc
        rw [ite_eq_right (by cases a <;> simp)]
        unfold fanAboveHumpTwoPay at h1
        cases a <;> simpa using h1
      · rw [ite_eq_right h1] at hc
        subst hc
        rw [ite_eq_left rfl]
        unfold fanAboveHumpTwoPay at h1
        cases c <;> simp at h1 ⊢ <;> linarith
    have rest : fanAboveHumpTwoRest K ρ σ D b' 0 i f = (if c then D i + σ (!f) i else σ f i) + (if c = a then D (i + 1) else 0) + fanAboveHumpTwoBehind K ρ σ (i + 1) := by
      rw [fanAboveHumpTwoRest, ← ha, ← hc]; rfl
    rw [rest, h.next (by omega) f]
    rcases r with _ | r
    · have key := fanAboveHumpTwo_last (l2 (by omega)).1 s1 (m2 f i) (m2 (!f) i) (n2 (i + 1)) hm (w1 f) p1 (fun _ => ⟨by rw [s3, fanAboveHumpTwo_join_side J fun a => m a i]; exact hA.last, by
        rw [show y = K by omega, mK] at q1
        rw [(side _).1, show i + 1 = K by omega]; exact (by simpa using q1)⟩) choice
      rw [ite_eq_left rfl, ← e1] at key
      rw [fanAboveHumpTwo_after_last i f]
      unfold fanAboveHumpTwoBehind
      rw [show Finset.Ico (i + 1) K = ∅ from by rw [show i + 1 = K by omega]; exact Finset.Ico_self _, Finset.sum_empty, zero_add]
      rw [show ρ K = ρ (i + 1) by rw [show i + 1 = K by omega]]
      linarith
    · obtain ⟨-, l1, -, l3, -⟩ := l1 (by omega)
      have key := fanAboveHumpTwo_last l1 s1 (m2 f i) (m2 (!f) i) (n2 (i + 1)) hm (w1 f) p1 (fun e => absurd e l3) choice
      rw [ite_eq_right l3, ← e1, ← e2, s3, fanAboveHumpTwo_join_side J fun a => m a i] at key
      have ih := fanAboveHumpTwo_tail h m2 n2 mK r (i + 1) _ (fun a => m a i + n (i + 1) + if a = b' then 1 else 0) (by omega) hA.next (fun a => by
          have := hE a i le_rfl (by omega)
          simp only [show i + 1 = y by omega, and_true] at this ⊢
          omega) (by
          rw [(side _).1, (side _).2] at p1
          cases f
          · exact p1
          · exact p1.symm) (fun j a => by
          rcases fanAboveHumpTwo_join_pos (g := fun a => m a i) j with h | h
          · show m a i + n (i + 1) + _ ≠ 0; omega
          · have := h a; show m a i + n (i + 1) + _ ≠ 0; omega) (fun a j h1 h2 => by
          have := hE a j (by omega) h2
          rwa [ite_eq_right (by omega), add_zero] at this)
      have e : fanAboveHumpTwoSame (m false i + n (i + 1) + if false = b' then 1 else 0) (m true i + n (i + 1) + if true = b' then 1 else 0) (fanAboveHumpTwoJoin J (m false i) (m true i) (n (i + 1))) = fanAboveHumpTwoSame (m f i + n (i + 1) + if a then 0 else 1) (m (!f) i + n (i + 1) + if a then 1 else 0) (fanAboveHumpTwoJoin J (m false i) (m true i) (n (i + 1))) := by
        have p1' := p1
        rw [(side _).1, (side _).2] at p1' ⊢
        cases f
        · rfl
        · exact fanAboveHumpTwo_same_swap _ p1'.symm
      simp only [e] at ih
      rw [fanAboveHumpTwo_after r i f]
      linarith
  | k + 1, i, r, f, J, d, hy, hK, hr, hA, hd, hp, hJ, hE => by
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hJ' : J = true → d f ≠ 0 ∧ d (!f) ≠ 0 := fun j => ⟨hJ j _, hJ j _⟩
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_state hJ'
    obtain ⟨T, u, u0, e1, e2, w1, -, -, l1, -⟩ := h.gap (show i < K by omega)
    obtain ⟨l1, -⟩ := l1 (by omega)
    have hm := fanAboveHumpTwo_moves hJ' (hd _) (hd _) hp (hA.both f).1
    obtain ⟨c, hc⟩ : ∃ c, c = fanAboveHumpTwoGo σ D i f := ⟨_, rfl⟩
    have choice : (if c then D i + σ (!f) i else σ f i) ≤ if c then σ f i else D i + σ (!f) i := by
      unfold fanAboveHumpTwoGo at hc
      cases c
      · simpa using (decide_eq_false_iff_not.1 hc.symm)
      · simpa using (decide_eq_true_iff.1 hc.symm).le
    have key := fanAboveHumpTwo_step l1 s1 (m2 f i) (m2 (!f) i) (n2 (i + 1)) hm (w1 f) choice rfl
    rw [← e1, ← e2, s3, fanAboveHumpTwo_join_side J fun a => m a i, ← h.next (by omega) f] at key
    have q3 := hd f
    have q4 := hd (!f)
    have ih := fanAboveHumpTwo_rest h m2 n2 mK (y := y) (b' := b') k (i + 1) r (if c then f else !f) _ (fun a => m a i + n (i + 1)) (by omega) hK (by omega) hA.next (fun a => by
        have := hE a i le_rfl (by omega)
        rwa [ite_eq_right (by omega), add_zero] at this) (by
        cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_not] <;> omega) (fun j a => by
        rcases fanAboveHumpTwo_join_pos (g := fun a => m a i) j with h | h
        · show m a i + n (i + 1) ≠ 0; omega
        · have := h a; show m a i + n (i + 1) ≠ 0; omega) (fun a j h1 h2 => hE a j (by omega) h2)
    rw [fanAboveHumpTwoRest, ← hc, fanAboveHumpTwo_after r i f]
    unfold fanAboveHumpTwoPay
    cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_not] at key ih ⊢ <;> linarith

end Whole

section Total

variable {t : Bool} {K : ℕ} {ρ : ℕ → ℝ} {σ : Bool → ℕ → ℝ} {D : ℕ → ℝ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- The passages at a node from before: over its rung and over the side link before it. -/
def fanAboveHumpTwoDeg (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) (a : Bool) : ℕ → ℕ
  | 0 => n 0
  | i + 1 => m a i + n (i + 1)

/-- Are the two nodes of column `i` joined over the columns up to `i`? -/
def fanAboveHumpTwoTied (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℕ → Bool
  | 0 => n 0 != 0
  | i + 1 => fanAboveHumpTwoJoin (fanAboveHumpTwoTied n m i) (m false i) (m true i) (n (i + 1))

/-- The price of the passages up to the rung of column `i`. -/
noncomputable def fanAboveHumpTwoUpto (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℕ → ℝ
  | 0 => n 0 * ρ 0
  | i + 1 => fanAboveHumpTwoUpto ρ σ n m i + (m false i * σ false i + m true i * σ true i) + n (i + 1) * ρ (i + 1)

/-- **A tour as passages**, from the node `(b, x)` to `(b', y)`. -/
structure FanAboveHumpTwoTours (K : ℕ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : Prop where
  side : ∀ a j, m a j ≤ 2
  rung : ∀ i, n i ≤ 2
  last : ∀ a, m a K = 0
  join : FanAboveHumpTwoAhead n m (K - 1) 0 (n 0 != 0)
  even : ∀ a, ∀ j ≤ K, (fanAboveHumpTwoDeg n m a j + m a j + (if a = b ∧ j = x then 1 else 0) + if a = b' ∧ j = y then 1 else 0) % 2 = 0

/-- The tour is joined at each column. -/
theorem fanAboveHumpTwo_ahead (h : FanAboveHumpTwoAhead n m (K - 1) 0 (n 0 != 0)) : ∀ i r, i + r + 1 = K → FanAboveHumpTwoAhead n m r i (fanAboveHumpTwoTied n m i)
  | 0, r, hr => by rw [show r = K - 1 by omega]; exact h
  | i + 1, r, hr => (fanAboveHumpTwo_ahead h i (r + 1) (by omega)).next

/-- Joined nodes are visited. -/
theorem fanAboveHumpTwo_tied : ∀ {i : ℕ}, fanAboveHumpTwoTied n m i = true → ∀ a, fanAboveHumpTwoDeg n m a i ≠ 0
  | 0, h, a => by show n 0 ≠ 0; simpa [fanAboveHumpTwoTied] using h
  | i + 1, h, a => by
    rcases fanAboveHumpTwo_join_pos (g := fun a => m a i) h with h | h
    · show m a i + n (i + 1) ≠ 0; omega
    · have := h a; show m a i + n (i + 1) ≠ 0; omega

/-- The price of a tour, cut behind a rung. -/
theorem fanAboveHumpTwo_cut : ∀ i r, i + r + 1 = K → fanAboveHumpCost ρ σ n m K 0 = fanAboveHumpTwoUpto ρ σ n m i + fanAboveHumpTwoAfter ρ σ n m r i
  | 0, r, hr => by
    obtain rfl : K = r + 1 := by omega
    rw [fanAboveHumpCost, fanAboveHumpTwoUpto, fanAboveHumpTwoAfter]; ring
  | i + 1, r, hr => by
    rw [fanAboveHumpTwo_cut i (r + 1) (by omega), fanAboveHumpTwo_after r i false, fanAboveHumpTwoUpto]
    simp only [Bool.not_false]; ring

/-- The first column. -/
theorem FanAboveHumpTwoWeights.start (h : FanAboveHumpTwoWeights t K ρ σ D) : 1 ≤ ρ 0 ∧ ρ 0 ≤ 14 / 5 ∧ fanAboveHumpTwoSize K 0 = 1 := by
  have := h.rung 0 (Nat.zero_le _)
  have e : fanAboveHumpTwoSize K 0 = 1 := by simp [fanAboveHumpTwoSize]
  rw [e] at this
  exact ⟨this.1, by linarith [this.2], e⟩

/-- The numbers of the first column. -/
theorem fanAboveHumpTwo_first_left (n : ℕ) (hn : n ≤ 2) (t : Bool) : 1000 - 1990 * (n : ℤ) ≤ fanAboveHumpTwoLeft t 0 (fanAboveHumpTwoSame n n (n != 0)) ∧ 14 * (1000 - 1990 * (n : ℤ)) ≤ 5 * fanAboveHumpTwoLeft t 0 (fanAboveHumpTwoSame n n (n != 0)) := by
  interval_cases n <;> revert t <;> decide

/-- The same at the first column. -/
theorem fanAboveHumpTwo_trips_zero (h : FanAboveHumpTwoWeights t K ρ σ D) (n2 : ∀ i, n i ≤ 2) (hi : 0 < K) :
    fanAboveHumpTwoBefore ρ σ 0 ≤ 199 / 100 * fanAboveHumpTwoUpto ρ σ n m 0 + fanAboveHumpTwoLeft t (fanAboveHumpTwoHalf K 0) (fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m false 0) (fanAboveHumpTwoDeg n m true 0) (fanAboveHumpTwoTied n m 0)) / 1000 * fanAboveHumpTwoSize K 0 := by
  obtain ⟨r1, r2, r3⟩ := h.start
  obtain ⟨k1, k2⟩ := fanAboveHumpTwo_first_left (n 0) (n2 0) t
  rw [show fanAboveHumpTwoHalf K 0 = 0 by simp [fanAboveHumpTwoHalf]; omega, r3]
  simp only [fanAboveHumpTwoBefore, Finset.range_zero, Finset.sum_empty, zero_add, fanAboveHumpTwoUpto, fanAboveHumpTwoDeg, fanAboveHumpTwoTied]
  generalize fanAboveHumpTwoLeft t 0 (fanAboveHumpTwoSame (n 0) (n 0) (n 0 != 0)) = L at k1 k2 ⊢
  have c1 : 1000 - 1990 * (n 0 : ℝ) ≤ L := by exact_mod_cast k1
  have c2 : 14 * (1000 - 1990 * (n 0 : ℝ)) ≤ 5 * L := by exact_mod_cast k2
  have a1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 14 / 5 - ρ 0 by linarith)
  have a2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ ρ 0 - 1 by linarith)
  linarith

/-- **The round trip before `s`** against the first part of a tour. -/
theorem fanAboveHumpTwo_trips (h : FanAboveHumpTwoWeights t K ρ σ D) (m2 : ∀ a j, m a j ≤ 2) (n2 : ∀ i, n i ≤ 2) (hA : FanAboveHumpTwoAhead n m (K - 1) 0 (n 0 != 0)) :
    ∀ i < K, (∀ a, ∀ j < i, (fanAboveHumpTwoDeg n m a j + m a j) % 2 = 0) → fanAboveHumpTwoDeg n m false i % 2 = fanAboveHumpTwoDeg n m true i % 2 ∧
      fanAboveHumpTwoBefore ρ σ i ≤ 199 / 100 * fanAboveHumpTwoUpto ρ σ n m i + fanAboveHumpTwoLeft t (fanAboveHumpTwoHalf K i) (fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m false i) (fanAboveHumpTwoDeg n m true i) (fanAboveHumpTwoTied n m i)) / 1000 * fanAboveHumpTwoSize K i
  | 0, hi, _ => ⟨rfl, fanAboveHumpTwo_trips_zero h n2 hi⟩
  | i + 1, hi, hE => by
    obtain ⟨p, ih⟩ := fanAboveHumpTwo_trips h m2 n2 hA i (by omega) fun a j hj => hE a j (by omega)
    have q1 := hE false i (by omega)
    have q2 := hE true i (by omega)
    refine ⟨by show (m false i + n (i + 1)) % 2 = (m true i + n (i + 1)) % 2; omega, ?_⟩
    obtain ⟨T, u, u0, e1, e2, w1, -, -, l1, -⟩ := h.gap (show i < K by omega)
    obtain ⟨-, -, l1, l3, -⟩ := l1 (by omega)
    have A := fanAboveHumpTwo_ahead hA i (K - 1 - i) (by omega)
    have hJ' : fanAboveHumpTwoTied n m i = true → _ := fun j => And.intro (fanAboveHumpTwo_tied j false) (fanAboveHumpTwo_tied j true)
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have key := fanAboveHumpTwo_trip l1 s1 (m2 false i) (m2 true i) (n2 (i + 1)) (fanAboveHumpTwo_outer hJ' q1 q2 p A.1 A.2.1) (fun e => absurd e l3) (w1 false)
    rw [ite_eq_right l3, ← e1, ← e2, s3] at key
    unfold fanAboveHumpTwoBefore at ih ⊢
    rw [Finset.sum_range_succ, fanAboveHumpTwoUpto]
    simp only [Bool.not_false] at key
    show _ ≤ _ + (fanAboveHumpTwoLeft t (fanAboveHumpTwoHalf K (i + 1)) (fanAboveHumpTwoSame (m false i + n (i + 1)) (m true i + n (i + 1)) (fanAboveHumpTwoJoin (fanAboveHumpTwoTied n m i) (m false i) (m true i) (n (i + 1)))) : ℝ) / 1000 * _
    linarith

/-- **From `s` to `t`**, `s` in the earlier column. -/
theorem fanAboveHumpTwo_total (h : FanAboveHumpTwoWeights t K ρ σ D) {b b' : Bool} {x k : ℕ} (hy : x + k + 1 ≤ K) (H : FanAboveHumpTwoTours K b x b' (x + k + 1) m n) :
    fanAboveHumpTwoBefore ρ σ x + fanAboveHumpTwoRest K ρ σ D b' k x (!b) ≤ 199 / 100 * fanAboveHumpCost ρ σ n m K 0 := by
  have A := fanAboveHumpTwo_ahead H.join x (K - 1 - x) (by omega)
  have ev := fun a => H.even a x (by omega)
  simp only [show ¬ x = x + k + 1 by omega, and_false, ite_false, add_zero, and_true] at ev
  have par : fanAboveHumpTwoDeg n m false x % 2 = fanAboveHumpTwoDeg n m true x % 2 := by
    rcases x with _ | x
    · rfl
    · exact (fanAboveHumpTwo_trips h H.side H.rung H.join (x + 1) (by omega) fun a j hj => by
        have := H.even a j (by omega)
        rwa [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at this).1
  have par' : fanAboveHumpTwoDeg n m b x % 2 = fanAboveHumpTwoDeg n m (!b) x % 2 := by cases b; exacts [par, par.symm]
  have rest := fanAboveHumpTwo_rest h H.side H.rung H.last (y := x + k + 1) (b' := b') k x (K - 1 - x) (!b) _ (fun a => fanAboveHumpTwoDeg n m a x + if a = b then 1 else 0) rfl hy (by omega) A
    (fun a => by have := ev a; show (fanAboveHumpTwoDeg n m a x + (if a = b then 1 else 0) + m a x) % 2 = 0; omega)
    (by simp only [Bool.not_not, ite_true, show ¬ (!b) = b by cases b <;> simp, ite_false]; omega) (fun j a => by have := fanAboveHumpTwo_tied j a; show fanAboveHumpTwoDeg n m a x + _ ≠ 0; omega)
    (fun a j h1 h2 => by
      have := H.even a (j + 1) (by omega)
      rw [ite_eq_right (by omega), add_zero] at this
      have e : fanAboveHumpTwoDeg n m a (j + 1) = m a j + n (j + 1) := rfl
      rw [e] at this; exact this)
  simp only [Bool.not_not, ite_true, show ¬ (!b) = b by cases b <;> simp, ite_false, add_zero] at rest
  rw [fanAboveHumpTwo_cut x (K - 1 - x) (by omega)]
  rcases x with _ | x
  · obtain ⟨r1, r2, r3⟩ := h.start
    have key := fanAboveHumpTwo_zero t (H.rung 0) (u := 1 / 5) (D := D 0) (by norm_num) (by rw [h.zero]; linarith) (by rw [h.zero]; linarith)
    rw [show fanAboveHumpTwoZone K 0 = 0 by simp [fanAboveHumpTwoZone]; omega, r3] at rest
    simp only [fanAboveHumpTwoBefore, Finset.range_zero, Finset.sum_empty, zero_add, fanAboveHumpTwoUpto, fanAboveHumpTwoDeg, fanAboveHumpTwoTied] at rest key ⊢
    rw [show 5 * (1 / 5 : ℝ) = 1 by norm_num] at key
    rw [h.zero] at rest key
    linarith
  · obtain ⟨p, tr⟩ := fanAboveHumpTwo_trips h H.side H.rung H.join x (by omega) fun a j hj => by
      have := H.even a j (by omega)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at this
    have ev' := fun a => H.even a x (by omega)
    simp only [show ¬ x = x + 1 by omega, show ¬ x = x + 1 + k + 1 by omega, and_false, ite_false, add_zero] at ev'
    obtain ⟨T, u, u0, e1, e2, -, w1, w2, l1, -⟩ := h.gap (show x < K by omega)
    obtain ⟨-, -, -, -, l1⟩ := l1 (by omega)
    have A' := fanAboveHumpTwo_ahead H.join x (K - 1 - x) (by omega)
    have hJ' : fanAboveHumpTwoTied n m x = true → _ := fun j => And.intro (fanAboveHumpTwo_tied j (!b)) (fanAboveHumpTwo_tied j b)
    have p' : fanAboveHumpTwoDeg n m (!b) x % 2 = fanAboveHumpTwoDeg n m b x % 2 := by cases b; exacts [p.symm, p]
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have both := A'.both (!b)
    rw [Bool.not_not] at both
    have w1' := w1 (!b)
    have w2' := w2 (!b)
    rw [Bool.not_not] at w1' w2'
    have key := fanAboveHumpTwo_start l1 s1 (H.side (!b) x) (H.side b x) (H.rung (x + 1)) (fanAboveHumpTwo_outer hJ' (ev' _) (ev' _) p' both.1 both.2) w1' (h.back (x + 1) (by omega)).2 w2'
    have join := fanAboveHumpTwo_join_side (fanAboveHumpTwoTied n m x) (fun a => m a x) (n (x + 1)) (!b)
    simp only [Bool.not_not] at join
    have same : fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m (!b) x) (fanAboveHumpTwoDeg n m b x) (fanAboveHumpTwoTied n m x) = fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m false x) (fanAboveHumpTwoDeg n m true x) (fanAboveHumpTwoTied n m x) := by
      cases b
      · exact fanAboveHumpTwo_same_swap _ p'
      · rfl
    rw [← e1, ← e2, s3, join, same] at key
    have both1 := fanAboveHump_sides (!b) fun a => σ a x
    have both2 := fanAboveHump_sides (!b) fun a => (m a x : ℝ) * σ a x
    rw [Bool.not_not] at both1 both2
    unfold fanAboveHumpTwoBefore at tr ⊢
    rw [Finset.sum_range_succ, fanAboveHumpTwoUpto, both1, both2]
    simp only [fanAboveHumpTwoDeg, fanAboveHumpTwoTied] at rest
    linarith

/-- The round trip from `s` to the other node of its column. -/
noncomputable def fanAboveHumpTwoLoop (K : ℕ) (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (D : ℕ → ℝ) (x : ℕ) : ℝ := (if x = 0 then 0 else fanAboveHumpTwoBefore ρ σ x) + (if x = 0 ∨ x = K then 0 else D x) + if x = K then 0 else fanAboveHumpTwoBehind K ρ σ x

/-- **`s` and `t` in one column.** -/
theorem fanAboveHumpTwo_loop (h : FanAboveHumpTwoWeights true K ρ σ D) (hK : 0 < K) {b : Bool} {x : ℕ} (hx : x ≤ K) (H : FanAboveHumpTwoTours K b x (!b) x m n) : fanAboveHumpTwoLoop K ρ σ D x ≤ 199 / 100 * fanAboveHumpCost ρ σ n m K 0 := by
  have ev : ∀ a, (fanAboveHumpTwoDeg n m a x + m a x + 1) % 2 = 0 := fun a => by
    have := H.even a x hx
    cases a <;> cases b <;> simp at this ⊢ <;> omega
  have behind : x < K → fanAboveHumpTwoDeg n m false x % 2 = fanAboveHumpTwoDeg n m true x % 2 → fanAboveHumpTwoBehind K ρ σ x ≤ 199 / 100 * fanAboveHumpTwoAfter ρ σ n m (K - 1 - x) x + fanAboveHumpTwoTail true (fanAboveHumpTwoHalf K x) (fanAboveHumpTwoSame (fanAboveHumpTwoDeg n m false x + 1) (fanAboveHumpTwoDeg n m true x + 1) (fanAboveHumpTwoTied n m x)) / 1000 * fanAboveHumpTwoSize K x := fun hx' p =>
    fanAboveHumpTwo_tail h H.side H.rung H.last (K - 1 - x) x _ (fun a => fanAboveHumpTwoDeg n m a x + 1) (by omega) (fanAboveHumpTwo_ahead H.join x _ (by omega)) (fun a => by have := ev a; show (fanAboveHumpTwoDeg n m a x + 1 + m a x) % 2 = 0; omega)
      (by show (fanAboveHumpTwoDeg n m false x + 1) % 2 = (fanAboveHumpTwoDeg n m true x + 1) % 2; omega) (fun _ a => Nat.succ_ne_zero _) fun a j h1 h2 => by
        have := H.even a (j + 1) (by omega)
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at this
        exact this
  unfold fanAboveHumpTwoLoop
  rcases x with _ | x
  · have key := behind hK rfl
    obtain ⟨r1, r2, r3⟩ := h.start
    have k1 := (fanAboveHumpTwo_first_ok ⟨n 0, by have := H.rung 0; omega⟩).1
    have c1 : 1000 * (fanAboveHumpTwoTail true 0 (fanAboveHumpTwoSame (n 0 + 1) (n 0 + 1) (n 0 != 0)) : ℝ) ≤ 1990000 * (n 0 : ℝ) := by exact_mod_cast k1
    rw [show fanAboveHumpTwoHalf K 0 = 0 by simp [fanAboveHumpTwoHalf]; omega, r3] at key
    rw [ite_eq_left rfl, ite_eq_left (Or.inl rfl), ite_eq_right hK.ne, fanAboveHumpTwo_cut 0 (K - 1 - 0) (by omega)]
    simp only [fanAboveHumpTwoUpto, fanAboveHumpTwoDeg, fanAboveHumpTwoTied] at key ⊢
    have : (n 0 : ℝ) * 1 ≤ n 0 * ρ 0 := mul_le_mul_of_nonneg_left r1 (Nat.cast_nonneg _)
    linarith
  · obtain ⟨p, tr⟩ := fanAboveHumpTwo_trips h H.side H.rung H.join x (by omega) fun a j hj => by
      have := H.even a j (by omega)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at this
    have ev' := fun a => H.even a x (by omega)
    simp only [show ¬ x = x + 1 by omega, and_false, ite_false, add_zero] at ev'
    obtain ⟨T, u, u0, e1, e2, w0, w1, w2, l1, l2⟩ := h.gap (show x < K by omega)
    have A' := fanAboveHumpTwo_ahead H.join x (K - 1 - x) (by omega)
    have hJ' : fanAboveHumpTwoTied n m x = true → _ := fun j => And.intro (fanAboveHumpTwo_tied j false) (fanAboveHumpTwo_tied j true)
    obtain ⟨s1, s2, s3⟩ := fanAboveHumpTwo_same hJ'
    have out := fanAboveHumpTwo_outer hJ' (ev' _) (ev' _) p A'.1 A'.2.1
    rw [ite_eq_right (Nat.succ_ne_zero x)]
    unfold fanAboveHumpTwoBefore at tr ⊢
    rw [Finset.sum_range_succ]
    by_cases hK' : x + 1 = K
    · have key := fanAboveHumpTwo_trip (l2 hK').2 s1 (H.side false x) (H.side true x) (H.rung (x + 1)) out (fun _ => by
        have := ev false
        rw [show m false (x + 1) = 0 by rw [hK']; exact H.last _] at this
        simp only [fanAboveHumpTwoDeg] at this; omega) (w0 false)
      rw [ite_eq_left rfl, ← e1] at key
      rw [ite_eq_left (Or.inr hK'), ite_eq_left hK', fanAboveHumpTwo_cut x (K - 1 - x) (by omega), show K - 1 - x = 0 by omega, fanAboveHumpTwo_after_last x false]
      simp only [Bool.not_false] at key ⊢
      linarith
    · obtain ⟨-, -, l1, l3, -⟩ := l1 (by omega)
      have key := fanAboveHumpTwo_pair l1 l3 s1 (H.side false x) (H.side true x) (H.rung (x + 1)) out (w1 false) (h.back (x + 1) (by omega)).2 (w2 false)
      rw [← e1, ← e2, s3] at key
      have b1 := behind (by omega) (by have := ev' false; have := ev' true; show (m false x + n (x + 1)) % 2 = (m true x + n (x + 1)) % 2; omega)
      rw [ite_eq_right (by omega), ite_eq_right hK', fanAboveHumpTwo_cut (x + 1) (K - 1 - (x + 1)) (by omega), fanAboveHumpTwoUpto]
      have d1 : ∀ a, fanAboveHumpTwoDeg n m a (x + 1) = m a x + n (x + 1) := fun a => rfl
      simp only [d1, fanAboveHumpTwoTied, Bool.not_false] at key b1 ⊢
      linarith

end Total

/-! ## The rule as a plan -/

section Plan

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K i j : ℕ} {c : Bool → ℕ → V} {b b' f : Bool} {ν w : Sym2 V → ℝ}

/-- The weights `w` and `ν` agree on all links at the columns up to `i`. -/
def FanAboveHumpTwoSeen (c : Bool → ℕ → V) (ν : Sym2 V → ℝ) (i : ℕ) (w : Sym2 V → ℝ) : Prop := ∀ a, ∀ j ≤ i, ∀ e, c a j ∈ e → w e = ν e

/-- Then rungs agree. -/
theorem FanAboveHumpTwoSeen.rung (h : FanAboveHumpTwoSeen c ν i w) (hj : j ≤ i) : rungsRung c w j = rungsRung c ν j := h false j hj _ (Sym2.mem_mk_left _ _)

/-- And side links, also those behind column `i`. -/
theorem FanAboveHumpTwoSeen.side (h : FanAboveHumpTwoSeen c ν i w) (a : Bool) (hj : j ≤ i) : rungsSide c w a j = rungsSide c ν a j := h a j hj _ (Sym2.mem_mk_left _ _)

/-- The way back depends on the rungs up to its column and the side links before it. -/
theorem fanAboveHumpTwo_left_congr : ∀ j, (∀ k ≤ j, rungsRung c w k = rungsRung c ν k) → (∀ a, ∀ k < j, rungsSide c w a k = rungsSide c ν a k) → rungsLeft c w j = rungsLeft c ν j
  | 0, h1, _ => h1 0 le_rfl
  | j + 1, h1, h2 => by
    rw [rungsLeft, rungsLeft, h1 _ le_rfl, rungsBoth, rungsBoth, h2 _ j (by omega), h2 _ j (by omega), fanAboveHumpTwo_left_congr j (fun k hk => h1 k (by omega)) fun a k hk => h2 a k (by omega)]

/-- **The way back as a walk**, chosen by the known weights `ν`; its price is right for all weights that agree with `ν` so far. -/
theorem fanAboveHumpTwo_way (H : RungsLadder G B K c) (ν : Sym2 V → ℝ) : ∀ j ≤ K, ∀ a, ∃ l, LooksWay G B (c a j) (c (!a) j) l ∧ ∀ w, (∀ k ≤ j, rungsRung c w k = rungsRung c ν k) → (∀ a, ∀ k < j, rungsSide c w a k = rungsSide c ν a k) → walkWeight w l = rungsLeft c w j
  | 0, h, a => ⟨_, rungs_pair (H.rung a h), fun w _ _ => by rw [rungs_pair_weight, rungs_rung w a]; rfl⟩
  | j + 1, h, a => by
    rcases le_total (rungsRung c ν (j + 1)) (rungsBoth c ν j + rungsLeft c ν j) with h1 | h1
    · refine ⟨_, rungs_pair (H.rung a h), fun w r s => ?_⟩
      rw [rungs_pair_weight, rungs_rung w a, fanAboveHumpTwo_left_congr (j + 1) r s, r _ le_rfl, rungsLeft, min_eq_left h1]
    · obtain ⟨l, l1, l2⟩ := fanAboveHumpTwo_way H ν j (by omega) a
      have hj : j < K := by omega
      obtain ⟨M, m1, m2, -⟩ := longRungs_glue (rungs_pair (looks_symm (H.side a hj))) l1
      obtain ⟨N, n1, n2, -⟩ := longRungs_glue m1 (rungs_pair (H.side (!a) hj))
      refine ⟨N, n1, fun w r s => ?_⟩
      have r' : ∀ k ≤ j, rungsRung c w k = rungsRung c ν k := fun k hk => r k (by omega)
      have s' : ∀ a, ∀ k < j, rungsSide c w a k = rungsSide c ν a k := fun a k hk => s a k (by omega)
      have e : rungsLeft c w (j + 1) = rungsBoth c w j + rungsLeft c w j := by
        rw [fanAboveHumpTwo_left_congr (j + 1) r s, rungsLeft, min_eq_right h1, fanAboveHumpTwo_left_congr j r' s', rungsBoth, rungsBoth, s _ j (by omega), s _ j (by omega)]
      have e1 : w s(c a (j + 1), c a j) = rungsSide c w a j := congrArg w Sym2.eq_swap
      rw [n2, m2, l2 w r' s', rungs_pair_weight, rungs_pair_weight, e1, e, rungs_both w a]
      show _ + _ + rungsSide c w (!a) j = _
      ring

/-- The ends of a way are on it. -/
theorem fanAboveHumpTwo_ends {p q : V} {l : List V} (h : LooksWay G B p q l) : p ∈ l ∧ q ∈ l := ⟨List.mem_of_mem_head? h.head, List.mem_of_mem_getLast? h.last⟩

/-- **Crossing a gap as a walk**, straight or after the way back. -/
theorem fanAboveHumpTwo_cross (H : RungsLadder G B K c) (ν : Sym2 V → ℝ) (hi : i < K) (f g : Bool) : ∃ l, LooksWay G B (c f i) (c (if g then !f else f) (i + 1)) l ∧ ∀ w, FanAboveHumpTwoSeen c ν i w → walkWeight w l = fanAboveHumpTwoPay (rungsSide c w) (rungsLeft c w) i f g := by
  cases g
  · exact ⟨_, rungs_pair (H.side f hi), fun w _ => by rw [rungs_pair_weight]; rfl⟩
  · obtain ⟨l, l1, l2⟩ := fanAboveHumpTwo_way H ν i hi.le f
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue l1 (rungs_pair (H.side (!f) hi))
    exact ⟨M, m1, fun w hw => by rw [m2, l2 w (fun k hk => hw.rung hk) (fun a k hk => hw.side a hk.le), rungs_pair_weight]; rfl⟩

/-- **The round trip behind `t` as a walk.** -/
theorem fanAboveHumpTwo_round_walk (H : RungsLadder G B K c) (hj : j ≤ K) (a : Bool) : ∃ l, LooksWay G B (c a j) (c (!a) j) l ∧ (∀ w, walkWeight w l = fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) j) ∧ ∀ e, ∀ k, j ≤ k → k ≤ K → c e k ∈ l := by
  obtain ⟨l1, a1, a2, a3⟩ := fanAbove_up H a hj le_rfl
  obtain ⟨l2, b1, b2, b3⟩ := fanAbove_up H (!a) hj le_rfl
  obtain ⟨M1, m1, m2, m3⟩ := longRungs_glue a1 (rungs_pair (H.rung a le_rfl))
  obtain ⟨M2, n1, n2, n3⟩ := longRungs_glue m1 (ladders_reverse b1)
  refine ⟨M2, n1, fun w => ?_, fun e k h1 h2 => ?_⟩
  · rw [n2, m2, looks_reverse, a2, b2, rungs_pair_weight, rungs_rung (c := c) w a K, fanAboveHumpTwoBehind, Finset.sum_congr rfl fun j _ => fanAboveHump_sides a fun a => rungsSide c w a j, Finset.sum_add_distrib]
    ring
  · by_cases ha : e = a
    · subst ha
      exact (n3 _).2 (Or.inl ((m3 _).2 (Or.inl (a3 k h1 h2))))
    · obtain rfl : e = !a := by revert ha; cases a <;> cases e <;> simp
      exact (n3 _).2 (Or.inr (List.mem_reverse.2 (b3 k h1 h2)))

open Classical in
/-- What the robot knows after a further walk with the weights `μ`. -/
noncomputable def fanAboveHumpTwoMerge (c : Bool → ℕ → V) (i : ℕ) (ν μ : Sym2 V → ℝ) (e : Sym2 V) : ℝ := if ∃ a, ∃ j ≤ i, c a j ∈ e then ν e else μ e

/-- It is right for all links seen. -/
theorem fanAboveHumpTwo_merge {μ : Sym2 V → ℝ} {L : List V} (h1 : FanAboveHumpTwoSeen c ν i w) (h2 : ∀ e, (∃ x ∈ L, x ∈ e) → w e = μ e) {e : Sym2 V} (h : (∃ a, ∃ j ≤ i, c a j ∈ e) ∨ ∃ x ∈ L, x ∈ e) : w e = fanAboveHumpTwoMerge c i ν μ e := by
  unfold fanAboveHumpTwoMerge
  split_ifs with h3
  · obtain ⟨a, j, hj, he⟩ := h3; exact h1 a j hj e he
  · exact h2 e (h.resolve_left h3)

/-- At a node of the next column the way back is known. -/
theorem fanAboveHumpTwo_known {μ : Sym2 V → ℝ} {L : List V} (h1 : FanAboveHumpTwoSeen c ν i w) (h2 : ∀ e, (∃ x ∈ L, x ∈ e) → w e = μ e) {a : Bool} (ha : c a (i + 1) ∈ L) :
    (∀ k ≤ i + 1, rungsRung c w k = rungsRung c (fanAboveHumpTwoMerge c i ν μ) k) ∧ ∀ a, ∀ k < i + 1, rungsSide c w a k = rungsSide c (fanAboveHumpTwoMerge c i ν μ) a k := by
  refine ⟨fun k hk => fanAboveHumpTwo_merge h1 h2 ?_, fun a k hk => fanAboveHumpTwo_merge h1 h2 (Or.inl ⟨a, k, by omega, Sym2.mem_mk_left _ _⟩)⟩
  rcases Nat.lt_or_ge i k with h | h
  · obtain rfl : k = i + 1 := by omega
    exact Or.inr ⟨_, ha, by cases a <;> simp⟩
  · exact Or.inl ⟨false, k, h, Sym2.mem_mk_left _ _⟩

/-- The nodes from column `i` on. -/
def FanAboveHumpTwoFrom (c : Bool → ℕ → V) (K i : ℕ) (v : V) : Prop := ∃ a j, i ≤ j ∧ j ≤ K ∧ v = c a j

/-- What the robot pays, on a ladder. -/
noncomputable def fanAboveHumpTwoPrice (c : Bool → ℕ → V) (K : ℕ) (b' : Bool) (k i : ℕ) (f : Bool) (w : Sym2 V → ℝ) : ℝ := fanAboveHumpTwoRest K (rungsRung c w) (rungsSide c w) (rungsLeft c w) b' k i f

/-- **The rule from a finished column on.** -/
theorem fanAboveHumpTwo_plan (H : RungsLadder G B K c) (b' : Bool) : ∀ (k i : ℕ) (f : Bool) (ν : Sym2 V → ℝ), i + k + 1 ≤ K →
    FanAboveEndPlan G B (FanAboveHumpTwoSeen c ν i) (c f i) (c b' (i + k + 1)) (FanAboveHumpTwoFrom c K (i + 1)) (fanAboveHumpTwoPrice c K b' k i f)
  | 0, i, f, ν, hi => by
    have left : ∀ w, FanAboveHumpTwoSeen c ν i w → rungsLeft c w i = rungsLeft c ν i := fun w hw => fanAboveHumpTwo_left_congr i (fun k hk => hw.rung hk) fun a k hk => hw.side a hk.le
    obtain ⟨a, ha⟩ : ∃ a, a = (b' != f) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = fanAboveHumpTwoStop K (rungsSide c ν) (rungsLeft c ν) i f a := ⟨_, rfl⟩
    have stop : ∀ w, FanAboveHumpTwoSeen c ν i w → fanAboveHumpTwoStop K (rungsSide c w) (rungsLeft c w) i f a = g := fun w hw => by
      have e : ∀ g, fanAboveHumpTwoPay (rungsSide c w) (rungsLeft c w) i f g = fanAboveHumpTwoPay (rungsSide c ν) (rungsLeft c ν) i f g := fun g => by
        unfold fanAboveHumpTwoPay; rw [left w hw, hw.side _ le_rfl, hw.side _ le_rfl]
      rw [hg]; unfold fanAboveHumpTwoStop; rw [e, e]
    have price : ∀ w, FanAboveHumpTwoSeen c ν i w → fanAboveHumpTwoPrice c K b' 0 i f w = fanAboveHumpTwoPay (rungsSide c w) (rungsLeft c w) i f g + (if g = a then rungsLeft c w (i + 1) else 0) + fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (i + 1) := fun w hw => by
      unfold fanAboveHumpTwoPrice fanAboveHumpTwoRest; rw [← ha, stop w hw]
    obtain ⟨L, l1, l2⟩ := fanAboveHumpTwo_cross H ν (show i < K by omega) f g
    refine fanAboveEnd_after l1 (U₁ := FanAboveHumpTwoFrom c K (i + 1)) (fun μ => ?_) fun v hv => Or.inr hv
    obtain ⟨T, t1, t2, t3⟩ := fanAboveHumpTwo_round_walk H (show i + 1 ≤ K by omega) (!b')
    rw [Bool.not_not] at t1
    by_cases h : g = a
    · have side : (if g then !f else f) = b' := by subst h; rw [ha]; cases b' <;> cases f <;> rfl
      rw [side] at l1 ⊢
      obtain ⟨M, m1, m2⟩ := fanAboveHumpTwo_way H (fanAboveHumpTwoMerge c i ν μ) (i + 1) (by omega) b'
      obtain ⟨N, n1, n2, n3⟩ := longRungs_glue m1 t1
      refine fanAboveEnd_fixed n1 (fun v hv => ?_) fun w hw => ?_
      · obtain ⟨a, j, j1, j2, rfl⟩ := hv
        exact (n3 _).2 (Or.inr (t3 a j j1 j2))
      · obtain ⟨hw, hμ⟩ := hw
        obtain ⟨r, s⟩ := fanAboveHumpTwo_known hw hμ (fanAboveHumpTwo_ends l1).2
        rw [price w hw, l2 w hw, n2, t2, m2 w r s, ite_eq_left h]; linarith
    · have side : (if g then !f else f) = !b' := by
        have : g = !a := by revert h; cases g <;> cases a <;> simp
        rw [this, ha]; cases b' <;> cases f <;> rfl
      rw [side] at l1 ⊢
      refine fanAboveEnd_fixed t1 (fun v hv => ?_) fun w hw => ?_
      · obtain ⟨a, j, j1, j2, rfl⟩ := hv
        exact t3 a j j1 j2
      · rw [price w hw.1, l2 w hw.1, t2, ite_eq_right h]; linarith
  | k + 1, i, f, ν, hi => by
    have left : ∀ w, FanAboveHumpTwoSeen c ν i w → rungsLeft c w i = rungsLeft c ν i := fun w hw => fanAboveHumpTwo_left_congr i (fun k hk => hw.rung hk) fun a k hk => hw.side a hk.le
    obtain ⟨g, hg⟩ : ∃ g, g = fanAboveHumpTwoGo (rungsSide c ν) (rungsLeft c ν) i f := ⟨_, rfl⟩
    have price : ∀ w, FanAboveHumpTwoSeen c ν i w → fanAboveHumpTwoPrice c K b' (k + 1) i f w = fanAboveHumpTwoPay (rungsSide c w) (rungsLeft c w) i f g + rungsLeft c w (i + 1) + fanAboveHumpTwoPrice c K b' k (i + 1) (if g then f else !f) w := fun w hw => by
      have go : fanAboveHumpTwoGo (rungsSide c w) (rungsLeft c w) i f = g := by
        rw [hg]; unfold fanAboveHumpTwoGo; rw [left w hw, hw.side _ le_rfl, hw.side _ le_rfl]
      unfold fanAboveHumpTwoPrice; rw [fanAboveHumpTwoRest, go]
    obtain ⟨L, l1, l2⟩ := fanAboveHumpTwo_cross H ν (show i < K by omega) f g
    obtain ⟨e, he⟩ : ∃ e, e = if g then !f else f := ⟨_, rfl⟩
    have he' : (if g then f else !f) = !e := by rw [he]; cases g <;> simp
    rw [← he] at l1
    simp only [he'] at price
    refine fanAboveEnd_after l1 (U₁ := FanAboveHumpTwoFrom c K (i + 1)) (fun μ => ?_) fun v hv => Or.inr hv
    obtain ⟨M, m1, m2⟩ := fanAboveHumpTwo_way H (fanAboveHumpTwoMerge c i ν μ) (i + 1) (by omega) e
    refine fanAboveEnd_after m1 (U₁ := FanAboveHumpTwoFrom c K (i + 1 + 1)) (fun μ' => ?_) fun v hv => ?_
    · have ih := fanAboveHumpTwo_plan H b' k (i + 1) (!e) (fanAboveHumpTwoMerge c i ν μ') (by omega)
      rw [show i + 1 + k + 1 = i + (k + 1) + 1 by omega] at ih
      refine ih.mono (fun w hw a j hj E hE => ?_) (fun v hv => hv) fun w hw => ?_
      · obtain ⟨⟨hw, -⟩, hμ⟩ := hw
        refine fanAboveHumpTwo_merge hw hμ ?_
        rcases Nat.lt_or_ge i j with h | h
        · obtain rfl : j = i + 1 := by omega
          refine Or.inr ⟨_, ?_, hE⟩
          by_cases ha : a = e
          · rw [ha]; exact (fanAboveHumpTwo_ends m1).1
          · rw [show a = !e by revert ha; cases a <;> cases e <;> simp]; exact (fanAboveHumpTwo_ends m1).2
        · exact Or.inl ⟨a, j, h, hE⟩
      · obtain ⟨⟨hw, hμ⟩, -⟩ := hw
        obtain ⟨r, s⟩ := fanAboveHumpTwo_known hw hμ (fanAboveHumpTwo_ends l1).2
        rw [price w hw, l2 w hw, m2 w r s]; linarith
    · obtain ⟨a, j, j1, j2, rfl⟩ := hv
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact Or.inr ⟨a, j, h, j2, rfl⟩
      · obtain rfl : j = i + 1 := by omega
        left
        by_cases ha : a = e
        · rw [ha]; exact (fanAboveHumpTwo_ends m1).1
        · rw [show a = !e by revert ha; cases a <;> cases e <;> simp]; exact (fanAboveHumpTwo_ends m1).2

/-- The first round trip, on a ladder. -/
theorem fanAboveHumpTwo_around (H : RungsLadder G B K c) {x : ℕ} (hx : x ≤ K) (b : Bool) : ∃ l, LooksWay G B (c b x) (c (!b) x) l ∧ (∀ w, walkWeight w l = fanAboveHumpTwoBefore (rungsRung c w) (rungsSide c w) x) ∧ ∀ e, ∀ j ≤ x, c e j ∈ l := by
  obtain ⟨l, l1, l2, l3⟩ := fanAboveHumpLook_around H hx b
  exact ⟨l, l1, fun w => l2 w, l3⟩

/-- **The rule, `s` in the earlier column.** -/
theorem fanAboveHumpTwo_ahead_plan (H : RungsLadder G B K c) (b b' : Bool) {x k : ℕ} (hy : x + k + 1 ≤ K) :
    FanAboveEndPlan G B (fun _ => True) (c b x) (c b' (x + k + 1)) (· ∈ B) fun w => fanAboveHumpTwoBefore (rungsRung c w) (rungsSide c w) x + fanAboveHumpTwoPrice c K b' k x (!b) w := by
  obtain ⟨L, l1, l2, l3⟩ := fanAboveHumpTwo_around H (show x ≤ K by omega) b
  refine fanAboveEnd_after l1 (U₁ := FanAboveHumpTwoFrom c K (x + 1)) (fun ν => ?_) fun v hv => ?_
  · exact (fanAboveHumpTwo_plan H b' k x (!b) ν hy).mono (fun w hw a j hj e he => hw.2 e ⟨_, l3 a j hj, he⟩) (fun v hv => hv) fun w _ => by rw [l2 w]; linarith
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Nat.lt_or_ge x j with h | h
    · exact Or.inr ⟨a, j, h, hj, rfl⟩
    · exact Or.inl (l3 a j h)

/-- **The rule, `s` and `t` in one column.** -/
theorem fanAboveHumpTwo_loop_plan (H : RungsLadder G B K c) (hK : 0 < K) (b : Bool) {x : ℕ} (hx : x ≤ K) :
    FanAboveEndPlan G B (fun _ => True) (c b x) (c (!b) x) (· ∈ B) fun w => fanAboveHumpTwoLoop K (rungsRung c w) (rungsSide c w) (rungsLeft c w) x := by
  obtain ⟨L, l1, l2, l3⟩ := fanAboveHumpTwo_around H hx b
  obtain ⟨T, t1, t2, t3⟩ := fanAboveHumpTwo_round_walk H hx b
  unfold fanAboveHumpTwoLoop
  by_cases h0 : x = 0
  · refine fanAboveEnd_fixed t1 (fun v hv => ?_) fun w _ => ?_
    · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
      exact t3 a j (by omega) hj
    · rw [ite_eq_left h0, ite_eq_left (Or.inl h0), ite_eq_right (by omega), t2]; linarith
  · by_cases h1 : x = K
    · refine fanAboveEnd_fixed l1 (fun v hv => ?_) fun w _ => ?_
      · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
        exact l3 a j (by omega)
      · rw [ite_eq_right h0, ite_eq_left (Or.inr h1), ite_eq_left h1, l2]; linarith
    · refine fanAboveEnd_after l1 (U₁ := FanAboveHumpTwoFrom c K x) (fun ν => ?_) fun v hv => ?_
      · obtain ⟨M, m1, m2⟩ := fanAboveHumpTwo_way H ν x hx (!b)
        rw [Bool.not_not] at m1
        obtain ⟨N, n1, n2, n3⟩ := longRungs_glue m1 t1
        refine fanAboveEnd_fixed n1 (fun v hv => ?_) fun w hw => ?_
        · obtain ⟨a, j, j1, j2, rfl⟩ := hv
          exact (n3 _).2 (Or.inr (t3 a j j1 j2))
        · have hw := hw.2
          rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right h1, n2, t2, l2, m2 w (fun k hk => hw _ ⟨_, l3 false k hk, Sym2.mem_mk_left _ _⟩) fun a k hk => hw _ ⟨_, l3 a k hk.le, Sym2.mem_mk_left _ _⟩]
          linarith
      · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
        rcases Nat.lt_or_ge x j with h | h
        · exact Or.inr ⟨a, j, h.le, hj, rfl⟩
        · exact Or.inl (l3 a j h)

end Plan

/-! ## The ratio of the plan -/

section Ratio

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K x y : ℕ} {c : Bool → ℕ → V} {b b' : Bool} {w : Sym2 V → ℝ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {Ok : (Sym2 V → ℝ) → Prop}

/-- The passages of a tour are as the numbers need them. -/
theorem fanAboveHumpTwo_tours (hK : 0 < K) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) : FanAboveHumpTwoTours K b x b' y m n := by
  refine ⟨m2, n2, fun a => ?_, ?_, fun a j _ => ?_⟩
  · by_contra h
    exact absurd (u.inside.1 a K h) (lt_irrefl _)
  · have J : fanAboveHumpJoin n m K 0 false := by
      by_contra h
      obtain ⟨U, hU, -, a, i, a', i', hi, hi', h1, h2⟩ := fanAboveHump_join_not K 0 false h
      refine h2 ((u.all U ⟨fun a j hj => ?_, fun i hi => ?_⟩ a i a' i' (by omega) (by omega)).1 h1)
      · exact hU.side a j (Nat.zero_le _) (by have := u.inside.1 a j hj; omega) hj
      · exact hU.rung i (Nat.zero_le _) (by have := u.inside.2 i hi; omega) hi
    obtain ⟨r, rfl⟩ : ∃ r, K = r + 1 := ⟨K - 1, by omega⟩
    exact J
  · have := Nat.even_iff.1 (u.even (a, j))
    simp only [fanStatesDeg, Prod.mk.injEq] at this
    rcases j with _ | j
    · simpa [fanAboveHumpTwoDeg] using this
    · rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel] at this
      show (m a j + n (j + 1) + m a (j + 1) + _ + _) % 2 = 0
      rw [add_comm (m a j)]; exact this

/-- **A ladder whose weights are at most `14/5` times the sizes.** -/
def FanAboveHumpTwoNear (t : Bool) (K : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : Prop :=
  (∀ i ≤ K, fanAboveHumpTwoSize K i ≤ rungsRung c w i ∧ rungsRung c w i ≤ 14 / 5 * fanAboveHumpTwoSize K i) ∧ ∀ a, ∀ j < K, fanAboveHumpTwoGap t K j ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ 14 / 5 * fanAboveHumpTwoGap t K j

omit [DecidableEq V] in
/-- These are weights as above. -/
theorem FanAboveHumpTwoNear.weights {t : Bool} (h : FanAboveHumpTwoNear t K c w) : FanAboveHumpTwoWeights t K (rungsRung c w) (rungsSide c w) (rungsLeft c w) := ⟨h.1, h.2, rfl, fun _ _ => rfl⟩

omit [DecidableEq V] in
/-- The same ladder, read from its other end. -/
theorem FanAboveHumpTwoNear.turn (h : FanAboveHumpTwoNear false K c w) : FanAboveHumpTwoNear true K (fun a j => c a (K - j)) w := by
  refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
  · have e : fanAboveHumpTwoSize K i = fanAboveHumpTwoSize K (K - i) := by unfold fanAboveHumpTwoSize; rw [show K - (K - i) = i by omega, min_comm]
    rw [e]; exact h.1 (K - i) (by omega)
  · have e : fanAboveHumpTwoGap true K j = fanAboveHumpTwoGap false K (K - (j + 1)) := by
      show fanAboveHumpTwoSize K (j + 1) = fanAboveHumpTwoSize K (K - (j + 1))
      unfold fanAboveHumpTwoSize; rw [show K - (K - (j + 1)) = j + 1 by omega, min_comm]
    have e' : rungsSide (fun a j => c a (K - j)) w a j = rungsSide c w a (K - (j + 1)) := by
      show w s(c a (K - j), c a (K - (j + 1))) = w s(c a (K - (j + 1)), c a (K - (j + 1) + 1))
      rw [show K - (j + 1) + 1 = K - j by omega, Sym2.eq_swap]
    rw [e, e']; exact h.2 a _ (by omega)

/-- **The plan has ratio `199/100`**, `s` in the earlier column. -/
theorem fanAboveHumpTwo_before {t : Bool} (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpTwoNear t K c w) (hxy : x < y) (hy : y ≤ K) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (199 / 100) W := by
  obtain ⟨k, rfl⟩ : ∃ k, y = x + k + 1 := ⟨y - x - 1, by omega⟩
  obtain ⟨W, w1, w2⟩ := fanAboveHumpTwo_ahead_plan H b b' hy
  refine ⟨W, w1, fun w => (w2 w).1.tour (w2 w).2.1, fun w hw Q hQ => ((w2 w).2.2 trivial).trans ?_⟩
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H (by omega) hy hQ
  have key := fanAboveHumpTwo_total (h w hw).weights hy (fanAboveHumpTwo_tours (by omega) u n2 m2)
  have cost := hc w (nn w hw)
  rw [fanAboveHump_cost_sum] at key
  simp only [zero_add] at key
  unfold fanStatesCost at cost
  unfold fanAboveHumpTwoPrice
  linarith

/-- **The same, `s` and `t` in one column.** -/
theorem fanAboveHumpTwo_beside (H : RungsLadder G B K c) (hK : 0 < K) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpTwoNear true K c w) (hx : x ≤ K) :
    ∃ W, ModesPlan G Ok B (c b x) (c (!b) x) (199 / 100) W := by
  obtain ⟨W, w1, w2⟩ := fanAboveHumpTwo_loop_plan H hK b hx
  refine ⟨W, w1, fun w => (w2 w).1.tour (w2 w).2.1, fun w hw Q hQ => ((w2 w).2.2 trivial).trans ?_⟩
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H hx hx hQ
  have key := fanAboveHumpTwo_loop (h w hw).weights hK hx (fanAboveHumpTwo_tours hK u n2 m2)
  have cost := hc w (nn w hw)
  rw [fanAboveHump_cost_sum] at key
  simp only [zero_add] at key
  unfold fanStatesCost at cost
  linarith

/-- **The plan for any two different nodes.** -/
theorem fanAboveHumpTwo_any (H : RungsLadder G B K c) (hK : 0 < K) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpTwoNear false K c w) (hx : x ≤ K) (hy : y ≤ K) (hne : (b, x) ≠ (b', y)) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (199 / 100) W := by
  rcases Nat.lt_trichotomy x y with hxy | rfl | hxy
  · exact fanAboveHumpTwo_before H nn h hxy hy
  · obtain rfl : b' = !b := by revert hne; cases b <;> cases b' <;> simp
    have := fanAboveHumpTwo_beside (b := b) H.turn hK nn (fun w hw => (h w hw).turn) (show K - x ≤ K by omega)
    simpa only [Nat.sub_sub_self hx] using this
  · have := fanAboveHumpTwo_before (b := b) (b' := b') H.turn nn (fun w hw => (h w hw).turn) (show K - x < K - y by omega) (by omega)
    simpa only [Nat.sub_sub_self hx, Nat.sub_sub_self hy] using this

/-- **The ratio, for every length**: rungs `r i` and side links `α j`, `β j` with lower ends between `2 ^ min(i, n - i)` and `κ` times this number, `κ θ ≤ 14/5`, `n ≥ 1` gaps, `s` and `t` any two different nodes.  One rule, which depends on the weights it has seen, has ratio at most `199/100` on all weights. -/
theorem fanAboveHumpTwo_ratio {n : ℕ} (hn : 0 < n) {κ θ : ℝ} (h1 : 1 ≤ θ) (h2 : κ * θ ≤ 14 / 5) {r α β : ℕ → ℝ} (hr : ∀ i, 2 ^ min i (n - i) ≤ r i ∧ r i ≤ κ * 2 ^ min i (n - i)) (hα : ∀ j, 2 ^ min j (n - j) ≤ α j ∧ α j ≤ κ * 2 ^ min j (n - j))
    (hβ : ∀ j, 2 ^ min j (n - j) ≤ β j ∧ β j ≤ κ * 2 ^ min j (n - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ 199 / 100 := by
  have pp : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) (fun i => (pp i).trans_le (hr i).1) (fun i => (pp i).trans_le (hα i).1) (fun i => (pp i).trans_le (hβ i).1) h1 hx hy hne
  refine ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have up : ∀ {l v : ℝ} (j : ℕ), 2 ^ min j (n - j) ≤ l ∧ l ≤ κ * 2 ^ min j (n - j) → l ≤ v ∧ v ≤ θ * l → 2 ^ min j (n - j) ≤ v ∧ v ≤ 14 / 5 * 2 ^ min j (n - j) := fun j hl hv => by
    have a1 := mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ θ by linarith)
    have a2 := mul_le_mul_of_nonneg_right h2 (pp j).le
    exact ⟨hl.1.trans hv.1, by nlinarith [hv.2]⟩
  have near : ∀ w : Sym2 (Fin I'.n) → ℝ, (∀ e ∈ I'.G.edgeSet, I'.lo e ≤ w e ∧ w e ≤ I'.hi e) → FanAboveHumpTwoNear false n c w := fun w hw => by
    refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
    · have := hw s(c false i, c true i) (H.rung false hi).1
      rw [hhi] at this
      exact up i (hr i) (by rw [← e1 i hi]; exact this)
    · have := hw s(c a j, c a (j + 1)) (H.side a hj).1
      rw [hhi] at this
      cases a
      · exact up j (hα j) (by rw [← e3 j hj]; exact this)
      · exact up j (hβ j) (by rw [← e2 j hj]; exact this)
  obtain ⟨W, hW⟩ := fanAboveHumpTwo_any (b := b) (b' := b') H hn (fun w hw u v huv => (I'.lo_pos _ huv.1).le.trans (hw _ huv.1).1) near hx hy hne
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw => hw⟩

/-- **The ladder of the task**, all links and rungs with the lower end `2 ^ min(j, n - j)`, every `2 < θ ≤ 14/5`: ratio at most `min θ 2 - 1/100`. -/
theorem fanAboveHumpTwo_below {n : ℕ} (hn : 0 < n) {θ : ℝ} (h1 : 2 < θ) (h2 : θ ≤ 14 / 5) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ min θ 2 - 1 / 100 := by
  have p : ∀ j : ℕ, (2 : ℝ) ^ min j (n - j) ≤ 2 ^ min j (n - j) ∧ (2 : ℝ) ^ min j (n - j) ≤ 1 * 2 ^ min j (n - j) := fun j => ⟨le_rfl, by rw [one_mul]⟩
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2, h⟩ := fanAboveHumpTwo_ratio hn (by linarith) (by linarith) p p p b b' hx hy hne
  refine ⟨I, c, H, hv, hhi, e1, fun a j hj => ?_, g1, g2, fun J hJ => ⟨(h J hJ).1, (h J hJ).2.trans ?_⟩⟩
  · cases a; exacts [e3 j hj, e2 j hj]
  · rw [min_eq_right h1.le]; norm_num

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo
