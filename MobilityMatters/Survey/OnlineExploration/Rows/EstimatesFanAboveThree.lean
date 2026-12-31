module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveRungs
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `2 ^ i`, `s` and `t` any two nodes, `ϑ ≤ 17/5`

Hub task #7832 (continues `EstimatesFanAboveRungs`, #7821), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (2) of the task is proved, with the value `17/5`** (before: `25/8`): for `2 < ϑ ≤ 17/5` a rule that looks at the weights of the last three gaps has ratio at most `1999/1000`, for every length, `t` in any column and `s` anywhere.
**Item (1) is not proved**: for `17/5 < ϑ < 941/251` and `t` in one of the last columns there is neither a rule nor a lower bound here.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  One side link of gap `j` is `2 ^ j`, the other one anything in `(0, 2 ^ j]`, on either side; rung `i` is `2 ^ i`.

1. `fanAboveThree_ratio`: for `1 ≤ ϑ ≤ 17/5` and any two different nodes `s`, `t`, the rule `fanAboveLastRule (1999 / 1000)` has ratio at most `1999/1000`.
2. `fanAboveThree_two_ratio`: for `2 < ϑ ≤ 17/5` this is `min(ϑ, 2) - 1/1000`.  The gain depends neither on `ϑ` nor on the length.  (For `ϑ ≤ 25/8` the bound `199/100` of `fanAboveRungs_two` is better.)

## Proof

*The rule for at least three gaps.*  Let `K = h + 3` be the last column and `e` the side of the end that lies in it.  `P₀, P₁, P₂` are the side links of the last three gaps on the side `e`, `Q₀, Q₁, Q₂` those on the other side, `N₁, N₂, N₃` the rungs behind the gaps; numbers are in units of `2 ^ h`.  "Home" means the cheapest of the ways that the robot has seen.  "The fixed walk" is the one of `EstimatesFanAboveLast`.
* `s` in the columns up to `h`, `t = (e, K)`, the long link of gap `h + 1` and that of gap `h` or `h + 2` on the side `!e` (`fanAboveThree_plan_own`): climb the side `e` to column `h + 1`, and if `P₁ ≤ 11/5` to column `h + 2`; then back, around column `0`, out on the other side, home.
* The same ends, all other patterns of the long links (`fanAboveThree_plan_far`): climb the side `!e` to column `h + 1`.  If `Q₁ - N₁/4` is small (at most `37/10` or `4`, depending on the pattern), the fixed walk.  Otherwise back, around column `0`, and out on the side `e` to column `h + 1`; from there on along this side, or (if the long link of gap `h + 1` is on the side `e` and `P₁ - N₁ ≥ 1`) over the rung.
* `s = (e, h + 1)`, `(e, h + 2)`, `(!e, h + 1)`: `fanAboveThree_plan_one`, `_two`, `_cross`, with the thresholds `P₁ ≤ 13/10` and `Q₁ ≤ 26/5`.
* `s = (e, K)`, `t` before it (`fanAboveThree_plan_low_back`, `_one_back`, `_two_back`, `_cross_back`): over the last rung if `P₂ - N₃/2 ≥ 4`, otherwise along the side `e`.
* Both ends before the last column, or on different sides in the last two columns: the fixed walk (`fanAboveThree_fixed`).

Two gaps have six plans of their own (`fanAboveThree_plan_near`, `_over`, `_next` and the same three backwards); one gap has the fixed walk (`fanAboveThree_plan_short`).

*The gaps before column `h`* (`FanAboveThreeAt`, `fanAboveThree_step`, `fanAboveThree_below`).  As in `EstimatesFanAboveRungs` the bound behind a gap keeps a reserve in proportion to its size.  With `β = 1999/1000` and `ϑ ≤ 17/5` the four numbers are `55/100`, `680/100`, `168/100`, `340/100`.
New is a second set, `0, 0, 0, 340/100`, for walks that pass every side link of these gaps once (both ends in the last three gaps).

*The last three gaps.*  The passages of a tour are reduced to `0`, `1`, `2`.  A test in whole numbers (`fanAboveThreeTest`, `fanAboveThree_test`) shows that `38` to `48` patterns of passages imply all others, for each of five places of `s` and `t`.  So the eleven copied case lemmas of the file before are here one theorem (`fanAboveThree_enough`) for the five places (`FanAboveThreeCase`), and each walk is checked against a list of linear inequalities (`fanAboveThree_leaf_…`).

*The plans* are put together from legs (`FanAboveThreeLeg`) by three rules: go one leg (`fanAboveThree_go`), take the cheaper of two legs whose prices are known (`FanAboveThreeLeg.min`), finish (`fanAboveThree_done`).  A decision may use only links at nodes already visited (`FanAboveThreeDet`, `FanAboveThreeSure`).

## By computation (no theorem rests on this)

Local Python, by estimate 10 to 15 CPU-minutes in total; the walks, thresholds, reserves and lists of patterns above were found this way, and are then proved in Lean.
* The closest case of the rule at `ϑ = 17/5` is the fixed walk with the threshold `37/10`: it leaves `0.021` (in units of gap `h`); all others leave `0.18` or more.
* Item (1) seems to be true.  On grids with a few values per weight a robot that looks at the last three gaps stays below twice the tour up to `ϑ = 15/4` for every place of `s` but one: `s` before the last three gaps and the long links of the gaps `h`, `h + 1` on the side that is climbed.  There four gaps were enough on the grid, with a menu of five to seven walks.  This is evidence on grids, not a proof.

## Status

"Ladder" means `RungsLadder`, "weights" means `FanAboveThreeWeights`, "sizes" means `FanAboveThreeSizes`, "passages" means `FanAboveThreeTop`, "rows" means the bound `FanAboveThreeRows` for the list of patterns, "goal" means `FanAboveThreeGoal`.  No source has any of these; they are our own.

| Lean | content | status |
|---|---|---|
| `fanAboveThreeReserve`, `FanAboveThreeAt` | the bound behind a gap | DEFINED |
| `FanAboveThreeAt.congr`, `.mono`, `.nonpos`, `fanAboveThree_values`, `fanAboveThree_at_apart`, `fanAboveThree_at_all` | its simple properties | PROVED (hypotheses: about numbers only) |
| `fanAboveThree_gap`, `fanAboveThree_rung`, `fanAboveThree_test` | **the test in whole numbers** | PROVED (hypotheses: weights between their ends; for the last one sizes, rows, a passed test) |
| `FanAboveThreeCase`, `fanAboveThree_enough` | **a few patterns imply all**, three gaps | PROVED (hypotheses: one of the five places, sizes, rows, passages at most `2` with these ends) |
| `fanAboveThree_leaf_…` (three gaps) | **each walk against the rows** | PROVED (hypotheses: sizes, the threshold and the long links named there, the cheaper way home) |
| `fanAboveThree_step`, `fanAboveThree_end` | **one gap and its rung**; column `0` | PROVED (hypotheses: about numbers only) |
| `fanAboveThree_below` | **the gaps before column `h`** | PROVED (hypotheses: weights, the passages of a tour, the bound at column `h`, the same ends up to column `h`; for the second set both ends behind column `h`, on different sides) |
| `fanAboveThree_use`, `fanAboveThree_long`, `fanAboveThree_sizes`, `fanAboveThree_compare` | price against a tour, three gaps | PROVED (hypotheses: ladder, weights, the ends in range, the bound for the last three gaps, a tour) |
| `FanAboveThreePair`, `fanAboveThree_pair`, `fanAboveThree_pair_…`, `fanAboveThree_fixed` | **the fixed walk** | PROVED (hypotheses: ladder, weights, two different nodes, both before the last column, or on different sides in the last two columns, a tour) |
| `fanAboveThreeAround`, `fanAboveThree_around`, `fanAboveThree_price_…`, `fanAboveThree_flip` | the prices for each place of `s` and `t`; a tour backwards | PROVED (hypotheses: ladder, weights, the place, rows, a tour) |
| `FanAboveThreeLeg`, `fanAboveThree_here`, `_over`, `_up`, `_turn`, `_climb`, `FanAboveThreeLegs`, `FanAboveThreeShort` | legs of walks | PROVED (hypotheses: ladder, the columns in range) |
| `FanAboveThreeGo`, `fanAboveThree_start`, `_know`, `_go`, `_done`, `fanAboveThree_cover`, `fanAboveThree_cover_short`, `FanAboveThreeSure.split`, `FanAboveThreeLeg.min` | **plans, step by step** | PROVED (hypotheses: as stated there) |
| `fanAboveThree_plan_own`, `_far`, `_one`, `_two`, `_cross`, `_low_back`, `_one_back`, `_two_back`, `_cross_back` | **the plans for three gaps or more** | PROVED (hypotheses: ladder, weights, goal; for `_own` and `_far` the sides of the long links; for these and `_low_back` one end in the columns up to `h`) |
| `FanAboveThreeWhole`, `FanAboveThreeWholeCase`, `fanAboveThree_whole`, `fanAboveThree_whole_…`, `fanAboveThree_plan_near`, `_over`, `_next`, and `…_back` | **two gaps** | PROVED (hypotheses: ladder with two gaps, weights, goal) |
| `fanAboveThree_finish`, `fanAboveThree_goal` | from a plan with a price to a ratio | PROVED (hypotheses: an online plan with small price; for the second one ladder, weights, a plan for every goal) |
| `fanAboveThree_plan`, `fanAboveThree_plan_short` | **the plan** for two gaps or more, and for one | PROVED (hypotheses: ladder, weights, two different nodes; for one gap any two) |
| `fanAboveThree_ratio` | **links and rungs `2 ^ i`, `1 ≤ ϑ ≤ 17/5`, any `s`, `t`** | PROVED (hypotheses: shorter links in `(0, 2 ^ j]`, rungs exactly `2 ^ i`, two different nodes) |
| `fanAboveThree_two_ratio` | **the same as `min(ϑ, 2) - 1/1000`** (item (2)) | PROVED (hypotheses: the same, `2 < ϑ ≤ 17/5`) |
| none | `17/5 < ϑ < 941/251`, `t` in one of the last columns (item (1)) | NOT STATED: no rule proved, and no lower bound |
| none | [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Rungs `2 ^ i` with `17/5 < ϑ < 941/251` and `t` in the columns `n - 11, …, n + 1`** (item (1) but for `ϑ ≤ 17/5`).  For `t` before them see `fanAboveEnd_two`.
2. Rungs that are not exactly `2 ^ i`: for longer rungs see `fanAboveLast_rungs`; shorter rungs are open.
3. Gaps in which both side links are below `2 ^ j` (for `ϑ < 3` see `fanAboveLast_ratio`).
4. Growing links with a factor other than `2`; graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveThree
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast

open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveRungs

/-! ## Numbers: the bound behind a gap -/

section Numbers

/-- **The reserves**, in hundredths of the size of a gap.  The first argument says whether the robot passes each side of the light gaps once (`true`), or one of them twice (`false`).
The second one: `0` the passages of a side by robot and tour together are even, `1` the same and the tour joins the two sides behind the gap, `2` odd, `3` odd and joined. -/
def fanAboveThreeReserve : Bool → ℕ → ℕ
  | false, 0 => 55
  | false, 1 => 680
  | false, 2 => 168
  | false, _ => 340
  | true, 3 => 340
  | true, _ => 0

/-- **The bound behind a gap of size `l`**, for the ratio `1999/1000` and weights up to `17/5` times their lower ends.  `X` is what the robot pays behind the column, less `1999/1000` of what the tour pays there; `m` is the number of passages of one side of the gap by both together; `Z` says that the tour uses both sides of the gap and joins them behind it. -/
structure FanAboveThreeAt (κ : Bool) (l X : ℝ) (m : ℕ) (Z : Prop) : Prop where
  even : m % 2 = 0 → X ≤ -(fanAboveThreeReserve κ 0 / 100 * l)
  even_joined : m % 2 = 0 → Z → X ≤ -(fanAboveThreeReserve κ 1 / 100 * l)
  odd : m % 2 = 1 → X ≤ -(fanAboveThreeReserve κ 2 / 100 * l)
  odd_joined : m % 2 = 1 → Z → X ≤ -(fanAboveThreeReserve κ 3 / 100 * l)

variable {κ : Bool} {l X x y : ℝ} {m m' : ℕ} {Z : Prop}

/-- Only the parity of the passages matters. -/
theorem FanAboveThreeAt.congr (h : FanAboveThreeAt κ l X m Z) (e : m % 2 = m' % 2) : FanAboveThreeAt κ l X m' Z :=
  ⟨fun a => h.even (e.trans a), fun a => h.even_joined (e.trans a), fun a => h.odd (e.trans a), fun a => h.odd_joined (e.trans a)⟩

/-- If the sides are not joined, one bound is enough. -/
theorem fanAboveThree_at_apart (i : ℕ) (h : m % 2 = i / 2 ∧ i % 2 = 0) (z : ¬ Z) (hx : X ≤ -(fanAboveThreeReserve κ i / 100 * l)) : FanAboveThreeAt κ l X m Z := by
  rcases Nat.mod_two_eq_zero_or_one m with e | e
  · obtain rfl : i = 0 := by omega
    exact ⟨fun _ => hx, fun _ y => absurd y z, fun e => by omega, fun e => by omega⟩
  · obtain rfl : i = 2 := by omega
    exact ⟨fun e => by omega, fun e => by omega, fun _ => hx, fun _ y => absurd y z⟩

/-- In any case the bound for joined sides is enough. -/
theorem fanAboveThree_at_all (l0 : 0 ≤ l) (i : ℕ) (h : m % 2 = i / 2 ∧ i % 2 = 1 ∧ i < 4) (hx : X ≤ -(fanAboveThreeReserve κ i / 100 * l)) : FanAboveThreeAt κ l X m Z := by
  rcases Nat.mod_two_eq_zero_or_one m with e | e
  · obtain rfl : i = 1 := by omega
    refine ⟨fun _ => ?_, fun _ _ => hx, fun e => by omega, fun e => by omega⟩
    cases κ <;> norm_num [fanAboveThreeReserve] at hx ⊢ <;> linarith
  · obtain rfl : i = 3 := by omega
    refine ⟨fun e => by omega, fun e => by omega, fun _ => ?_, fun _ _ => hx⟩
    cases κ <;> norm_num [fanAboveThreeReserve] at hx ⊢ <;> linarith

/-- The least value of `d x + d' y` for the weights `x`, `y` of the two side links of a gap of size `1`, times `5`. -/
def fanAboveThreeGap (d d' : ℤ) : ℤ := if 0 ≤ d ∧ 0 ≤ d' then 5 * min d d' else 17 * (min d 0 + min d' 0)

/-- The least value of `d x` for the weight `x` of a rung of size `1`, times `5`. -/
def fanAboveThreeRung (d : ℤ) : ℤ := if 0 ≤ d then 5 * d else 17 * d

theorem fanAboveThree_gap (d d' : ℤ) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (x1 : x ≤ 17 / 5 * l) (y1 : y ≤ 17 / 5 * l) (xy : l ≤ x + y) : (fanAboveThreeGap d d' : ℝ) / 5 * l ≤ d * x + d' * y := by
  unfold fanAboveThreeGap
  split_ifs with h
  · have h1 : ((min d d' : ℤ) : ℝ) ≤ d := by exact_mod_cast min_le_left d d'
    have h2 : ((min d d' : ℤ) : ℝ) ≤ d' := by exact_mod_cast min_le_right d d'
    have h3 : (0 : ℝ) ≤ ((min d d' : ℤ) : ℝ) := by exact_mod_cast le_min h.1 h.2
    push_cast at h1 h2 h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 x0, mul_le_mul_of_nonneg_right h2 y0, mul_le_mul_of_nonneg_left xy h3]
  · have h1 : ((min d 0 : ℤ) : ℝ) ≤ d := by exact_mod_cast min_le_left d 0
    have h2 : ((min d' 0 : ℤ) : ℝ) ≤ d' := by exact_mod_cast min_le_left d' 0
    have h3 : ((min d 0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast min_le_right d 0
    have h4 : ((min d' 0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast min_le_right d' 0
    push_cast at h1 h2 h3 h4 ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 x0, mul_le_mul_of_nonneg_right h2 y0, mul_le_mul_of_nonpos_left x1 h3, mul_le_mul_of_nonpos_left y1 h4]

theorem fanAboveThree_rung (d : ℤ) (x0 : l ≤ x) (x1 : x ≤ 17 / 5 * l) : (fanAboveThreeRung d : ℝ) / 5 * l ≤ d * x := by
  unfold fanAboveThreeRung
  split_ifs with h
  · have : (0 : ℝ) ≤ d := by exact_mod_cast h
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left x0 this]
  · have : (d : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    push_cast
    nlinarith [mul_le_mul_of_nonpos_left x1 this]

end Numbers

/-! ## The last three gaps -/

section Three

/-- **The weights of the last three gaps**, `l` is the size of the first: `P₀`, `P₁`, `P₂` the links of one side, `Q₀`, `Q₁`, `Q₂` those of the other one, `N₁`, `N₂`, `N₃` the rungs behind the gaps. -/
structure FanAboveThreeSizes (l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ : ℝ) : Prop where
  pos : 0 < l
  p₀ : 0 ≤ P₀ ∧ P₀ ≤ 17 / 5 * l
  p₁ : 0 ≤ P₁ ∧ P₁ ≤ 17 / 5 * (2 * l)
  p₂ : 0 ≤ P₂ ∧ P₂ ≤ 17 / 5 * (4 * l)
  q₀ : 0 ≤ Q₀ ∧ Q₀ ≤ 17 / 5 * l
  q₁ : 0 ≤ Q₁ ∧ Q₁ ≤ 17 / 5 * (2 * l)
  q₂ : 0 ≤ Q₂ ∧ Q₂ ≤ 17 / 5 * (4 * l)
  b₀ : l ≤ P₀ + Q₀
  b₁ : 2 * l ≤ P₁ + Q₁
  b₂ : 4 * l ≤ P₂ + Q₂
  n₁ : 2 * l ≤ N₁ ∧ N₁ ≤ 17 / 5 * (2 * l)
  n₂ : 4 * l ≤ N₂ ∧ N₂ ≤ 17 / 5 * (4 * l)
  n₃ : 8 * l ≤ N₃ ∧ N₃ ≤ 17 / 5 * (8 * l)

/-- **What a tour does in the last three gaps**: `p₀`, …, `n₃` are its passages of the nine links, `σᵢ`, `τᵢ` count its ends at the two nodes behind gap `i`. -/
structure FanAboveThreeTop (p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : ℕ) (Z : Prop) : Prop where
  e1 : (n₁ + p₀ + p₁ + σ₁) % 2 = 0
  o1 : (n₁ + q₀ + q₁ + τ₁) % 2 = 0
  e2 : (n₂ + p₁ + p₂ + σ₂) % 2 = 0
  o2 : (n₂ + q₁ + q₂ + τ₂) % 2 = 0
  e3 : (n₃ + p₂ + σ₃) % 2 = 0
  o3 : (n₃ + q₂ + τ₃) % 2 = 0
  used₀ : ¬ (p₀ = 0 ∧ q₀ = 0)
  used₁ : ¬ (p₁ = 0 ∧ q₁ = 0)
  used₂ : ¬ (p₂ = 0 ∧ q₂ = 0)
  join₂ : p₂ = 0 ∨ q₂ = 0 → n₃ ≠ 0
  join₁ : p₁ = 0 ∨ q₁ = 0 → n₂ ≠ 0 ∨ (p₂ ≠ 0 ∧ q₂ ≠ 0 ∧ n₃ ≠ 0)
  join₀ : p₀ = 0 ∨ q₀ = 0 → n₁ ≠ 0 ∨ (p₁ ≠ 0 ∧ q₁ ≠ 0 ∧ (n₂ ≠ 0 ∨ (p₂ ≠ 0 ∧ q₂ ≠ 0 ∧ n₃ ≠ 0)))
  behind : Z → p₀ ≠ 0 ∧ q₀ ≠ 0 ∧ (n₁ ≠ 0 ∨ (p₁ ≠ 0 ∧ q₁ ≠ 0 ∧ (n₂ ≠ 0 ∨ (p₂ ≠ 0 ∧ q₂ ≠ 0 ∧ n₃ ≠ 0))))

/-- The price of the passages `[p₀, p₁, p₂, q₀, q₁, q₂, n₁, n₂, n₃]`. -/
def fanAboveThreePrice (P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ : ℝ) : List ℕ → ℝ
  | [p₀, p₁, p₂, q₀, q₁, q₂, n₁, n₂, n₃] => p₀ * P₀ + p₁ * P₁ + p₂ * P₂ + q₀ * Q₀ + q₁ * Q₁ + q₂ * Q₂ + n₁ * N₁ + n₂ * N₂ + n₃ * N₃
  | _ => 0

/-- **A test in whole numbers**: the bound for the passages `r` with the reserve `i` gives the one for the passages `t` with the reserve `j`, whatever the weights are. -/
def fanAboveThreeTest (t : List ℕ) (j : ℕ) (r : List ℕ × ℕ) : Bool :=
  match r.1, t with
  | [a₀, a₁, a₂, b₀, b₁, b₂, m₁, m₂, m₃], [p₀, p₁, p₂, q₀, q₁, q₂, n₁, n₂, n₃] =>
    decide (50 * ((j : ℤ) - r.2) ≤ 1999 * (fanAboveThreeGap ((p₀ : ℤ) - a₀) ((q₀ : ℤ) - b₀) + 2 * fanAboveThreeGap ((p₁ : ℤ) - a₁) ((q₁ : ℤ) - b₁) + 4 * fanAboveThreeGap ((p₂ : ℤ) - a₂) ((q₂ : ℤ) - b₂) +
      2 * fanAboveThreeRung ((n₁ : ℤ) - m₁) + 4 * fanAboveThreeRung ((n₂ : ℤ) - m₂) + 8 * fanAboveThreeRung ((n₃ : ℤ) - m₃)))
  | _, _ => false

variable {κ : Bool} {l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ X : ℝ} {Z : Prop}

/-- The bounds for a list of passages with their reserves. -/
def FanAboveThreeRows (l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ X : ℝ) (rows : List (List ℕ × ℕ)) : Prop :=
  ∀ r ∈ rows, X ≤ 1999 / 1000 * fanAboveThreePrice P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ r.1 - r.2 / 100 * l

theorem fanAboveThree_test (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) {rows : List (List ℕ × ℕ)} (h : FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ X rows) (t : List ℕ) (j : ℕ)
    (d : rows.any (fanAboveThreeTest t j) = true) : X - 1999 / 1000 * fanAboveThreePrice P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ t ≤ -(j / 100 * l) := by
  obtain ⟨⟨r, i⟩, hr, d⟩ := List.any_eq_true.1 d
  have hr := h _ hr
  unfold fanAboveThreeTest at d
  split at d
  · rename_i a₀ a₁ a₂ b₀ b₁ b₂ m₁ m₂ m₃ p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ e _
    dsimp only at e hr d
    subst e
    have d := of_decide_eq_true d
    have d' : (50 : ℝ) * (j - i) ≤ 1999 * ((fanAboveThreeGap ((p₀ : ℤ) - a₀) ((q₀ : ℤ) - b₀) : ℝ) + 2 * fanAboveThreeGap ((p₁ : ℤ) - a₁) ((q₁ : ℤ) - b₁) + 4 * fanAboveThreeGap ((p₂ : ℤ) - a₂) ((q₂ : ℤ) - b₂) +
      2 * fanAboveThreeRung ((n₁ : ℤ) - m₁) + 4 * fanAboveThreeRung ((n₂ : ℤ) - m₂) + 8 * fanAboveThreeRung ((n₃ : ℤ) - m₃)) := by exact_mod_cast d
    have g₀ := fanAboveThree_gap ((p₀ : ℤ) - a₀) ((q₀ : ℤ) - b₀) s.p₀.1 s.q₀.1 s.p₀.2 s.q₀.2 s.b₀
    have g₁ := fanAboveThree_gap ((p₁ : ℤ) - a₁) ((q₁ : ℤ) - b₁) s.p₁.1 s.q₁.1 s.p₁.2 s.q₁.2 s.b₁
    have g₂ := fanAboveThree_gap ((p₂ : ℤ) - a₂) ((q₂ : ℤ) - b₂) s.p₂.1 s.q₂.1 s.p₂.2 s.q₂.2 s.b₂
    have r₁ := fanAboveThree_rung ((n₁ : ℤ) - m₁) s.n₁.1 s.n₁.2
    have r₂ := fanAboveThree_rung ((n₂ : ℤ) - m₂) s.n₂.1 s.n₂.2
    have r₃ := fanAboveThree_rung ((n₃ : ℤ) - m₃) s.n₃.1 s.n₃.2
    have k := mul_le_mul_of_nonneg_right d' s.pos.le
    simp only [fanAboveThreePrice] at hr ⊢
    push_cast at g₀ g₁ g₂ r₁ r₂ r₃
    linarith
  · exact absurd d (by simp)

/-- `t` in the last column, `s` before the last three gaps; the robot climbs the other side first: the 48 passages that matter, with their reserves. -/
def fanAboveThreeRowsFar : List (List ℕ × ℕ) :=
  [([0, 0, 0, 1, 1, 1, 2, 2, 1], 168), ([0, 0, 1, 1, 1, 0, 2, 1, 2], 168), ([0, 0, 1, 1, 1, 2, 2, 1, 0], 168), ([0, 0, 2, 1, 1, 1, 2, 0, 1], 168), ([0, 1, 0, 1, 0, 1, 1, 1, 1], 168), ([0, 1, 1, 1, 0, 0, 1, 2, 2], 168), ([0, 1, 1, 1, 0, 2, 1, 2, 0], 168), ([0, 1, 1, 1, 2, 0, 1, 0, 2], 168), ([0, 1, 1, 1, 2, 2, 1, 0, 0], 168), ([0, 2, 0, 1, 1, 1, 2, 0, 1], 168), ([0, 2, 1, 1, 1, 0, 0, 1, 2], 168), ([0, 2, 1, 1, 1, 2, 0, 1, 0], 168), ([0, 2, 2, 1, 1, 1, 0, 0, 1], 168), ([1, 0, 0, 0, 1, 1, 1, 2, 1], 55), ([1, 0, 0, 2, 1, 1, 1, 2, 1], 680), ([1, 0, 1, 0, 1, 0, 1, 1, 2], 55), ([1, 0, 1, 0, 1, 2, 1, 1, 0], 55), ([1, 0, 1, 2, 1, 0, 1, 1, 2], 680), ([1, 0, 1, 2, 1, 2, 1, 1, 0], 680), ([1, 0, 2, 0, 1, 1, 1, 0, 1], 55), ([1, 0, 2, 2, 1, 1, 1, 0, 1], 680), ([1, 1, 0, 0, 0, 1, 2, 1, 1], 55), ([1, 1, 0, 0, 2, 1, 0, 1, 1], 55), ([1, 1, 0, 2, 0, 1, 0, 1, 1], 55), ([1, 1, 0, 2, 2, 1, 0, 1, 1], 680), ([1, 1, 1, 0, 0, 0, 2, 2, 2], 55), ([1, 1, 1, 0, 0, 2, 2, 2, 0], 55), ([1, 1, 1, 0, 2, 0, 2, 0, 2], 55), ([1, 1, 1, 0, 2, 2, 2, 0, 0], 55), ([1, 1, 1, 2, 0, 0, 0, 2, 2], 55), ([1, 1, 1, 2, 0, 2, 0, 2, 0], 55), ([1, 1, 1, 2, 2, 0, 0, 0, 2], 55), ([1, 1, 1, 2, 2, 2, 0, 0, 0], 55), ([1, 2, 0, 0, 1, 1, 1, 0, 1], 55), ([1, 2, 0, 2, 1, 1, 1, 0, 1], 680), ([2, 0, 0, 1, 1, 1, 0, 2, 1], 168), ([2, 0, 1, 1, 1, 0, 0, 1, 2], 168), ([2, 0, 1, 1, 1, 2, 0, 1, 0], 168), ([2, 0, 2, 1, 1, 1, 0, 0, 1], 168), ([2, 1, 0, 1, 0, 1, 1, 1, 1], 340), ([2, 1, 1, 1, 0, 0, 1, 2, 2], 340), ([2, 1, 1, 1, 0, 2, 1, 2, 0], 340), ([2, 1, 1, 1, 2, 0, 1, 0, 2], 340), ([2, 1, 1, 1, 2, 2, 1, 0, 0], 340), ([2, 2, 0, 1, 1, 1, 0, 0, 1], 168), ([2, 2, 1, 1, 1, 0, 0, 1, 2], 340), ([2, 2, 1, 1, 1, 2, 0, 1, 0], 340), ([2, 2, 2, 1, 1, 1, 0, 0, 1], 340)]

/-- The same ends; the robot climbs the side of `t` first: the 48 passages that matter, with their reserves. -/
def fanAboveThreeRowsOwn : List (List ℕ × ℕ) :=
  [([0, 0, 0, 1, 1, 1, 2, 2, 1], 55), ([0, 0, 1, 1, 1, 0, 2, 1, 2], 55), ([0, 0, 1, 1, 1, 2, 2, 1, 0], 55), ([0, 0, 2, 1, 1, 1, 2, 0, 1], 55), ([0, 1, 0, 1, 0, 1, 1, 1, 1], 55), ([0, 1, 1, 1, 0, 0, 1, 2, 2], 55), ([0, 1, 1, 1, 0, 2, 1, 2, 0], 55), ([0, 1, 1, 1, 2, 0, 1, 0, 2], 55), ([0, 1, 1, 1, 2, 2, 1, 0, 0], 55), ([0, 2, 0, 1, 1, 1, 2, 0, 1], 55), ([0, 2, 1, 1, 1, 0, 0, 1, 2], 55), ([0, 2, 1, 1, 1, 2, 0, 1, 0], 55), ([0, 2, 2, 1, 1, 1, 0, 0, 1], 55), ([1, 0, 0, 0, 1, 1, 1, 2, 1], 168), ([1, 0, 0, 2, 1, 1, 1, 2, 1], 340), ([1, 0, 1, 0, 1, 0, 1, 1, 2], 168), ([1, 0, 1, 0, 1, 2, 1, 1, 0], 168), ([1, 0, 1, 2, 1, 0, 1, 1, 2], 340), ([1, 0, 1, 2, 1, 2, 1, 1, 0], 340), ([1, 0, 2, 0, 1, 1, 1, 0, 1], 168), ([1, 0, 2, 2, 1, 1, 1, 0, 1], 340), ([1, 1, 0, 0, 0, 1, 2, 1, 1], 168), ([1, 1, 0, 0, 2, 1, 0, 1, 1], 168), ([1, 1, 0, 2, 0, 1, 0, 1, 1], 168), ([1, 1, 0, 2, 2, 1, 0, 1, 1], 340), ([1, 1, 1, 0, 0, 0, 2, 2, 2], 168), ([1, 1, 1, 0, 0, 2, 2, 2, 0], 168), ([1, 1, 1, 0, 2, 0, 2, 0, 2], 168), ([1, 1, 1, 0, 2, 2, 2, 0, 0], 168), ([1, 1, 1, 2, 0, 0, 0, 2, 2], 168), ([1, 1, 1, 2, 0, 2, 0, 2, 0], 168), ([1, 1, 1, 2, 2, 0, 0, 0, 2], 168), ([1, 1, 1, 2, 2, 2, 0, 0, 0], 168), ([1, 2, 0, 0, 1, 1, 1, 0, 1], 168), ([1, 2, 0, 2, 1, 1, 1, 0, 1], 340), ([2, 0, 0, 1, 1, 1, 0, 2, 1], 55), ([2, 0, 1, 1, 1, 0, 0, 1, 2], 55), ([2, 0, 1, 1, 1, 2, 0, 1, 0], 55), ([2, 0, 2, 1, 1, 1, 0, 0, 1], 55), ([2, 1, 0, 1, 0, 1, 1, 1, 1], 680), ([2, 1, 1, 1, 0, 0, 1, 2, 2], 680), ([2, 1, 1, 1, 0, 2, 1, 2, 0], 680), ([2, 1, 1, 1, 2, 0, 1, 0, 2], 680), ([2, 1, 1, 1, 2, 2, 1, 0, 0], 680), ([2, 2, 0, 1, 1, 1, 0, 0, 1], 55), ([2, 2, 1, 1, 1, 0, 0, 1, 2], 680), ([2, 2, 1, 1, 1, 2, 0, 1, 0], 680), ([2, 2, 2, 1, 1, 1, 0, 0, 1], 680)]

/-- `s` and `t` on one side, with two gaps between them: the 38 passages that matter, with their reserves. -/
def fanAboveThreeRowsOne : List (List ℕ × ℕ) :=
  [([0, 0, 0, 2, 1, 1, 1, 2, 1], 0), ([0, 0, 1, 2, 1, 0, 1, 1, 2], 0), ([0, 0, 1, 2, 1, 2, 1, 1, 0], 0), ([0, 0, 2, 2, 1, 1, 1, 0, 1], 0), ([0, 1, 0, 2, 0, 1, 2, 1, 1], 0), ([0, 1, 0, 2, 2, 1, 0, 1, 1], 0), ([0, 1, 1, 2, 0, 0, 2, 2, 2], 0), ([0, 1, 1, 2, 0, 2, 2, 2, 0], 0), ([0, 1, 1, 2, 2, 0, 2, 0, 2], 0), ([0, 1, 1, 2, 2, 2, 2, 0, 0], 0), ([0, 2, 0, 2, 1, 1, 1, 0, 1], 0), ([1, 0, 0, 1, 1, 1, 0, 2, 1], 0), ([1, 0, 1, 1, 1, 0, 0, 1, 2], 0), ([1, 0, 1, 1, 1, 2, 0, 1, 0], 0), ([1, 0, 2, 1, 1, 1, 0, 0, 1], 0), ([1, 1, 0, 1, 0, 1, 1, 1, 1], 0), ([1, 1, 1, 1, 0, 0, 1, 2, 2], 0), ([1, 1, 1, 1, 0, 2, 1, 2, 0], 0), ([1, 1, 1, 1, 2, 0, 1, 0, 2], 0), ([1, 1, 1, 1, 2, 2, 1, 0, 0], 0), ([1, 2, 0, 1, 1, 1, 0, 0, 1], 0), ([2, 0, 0, 0, 1, 1, 1, 2, 1], 0), ([2, 0, 1, 0, 1, 0, 1, 1, 2], 0), ([2, 0, 1, 0, 1, 2, 1, 1, 0], 0), ([2, 0, 2, 0, 1, 1, 1, 0, 1], 0), ([2, 1, 0, 0, 0, 1, 2, 1, 1], 0), ([2, 1, 0, 0, 2, 1, 0, 1, 1], 0), ([2, 1, 0, 2, 0, 1, 0, 1, 1], 0), ([2, 1, 0, 2, 2, 1, 0, 1, 1], 340), ([2, 1, 1, 0, 0, 0, 2, 2, 2], 0), ([2, 1, 1, 0, 0, 2, 2, 2, 0], 0), ([2, 1, 1, 0, 2, 0, 2, 0, 2], 0), ([2, 1, 1, 0, 2, 2, 2, 0, 0], 0), ([2, 1, 1, 2, 0, 0, 0, 2, 2], 0), ([2, 1, 1, 2, 0, 2, 0, 2, 0], 0), ([2, 1, 1, 2, 2, 0, 0, 0, 2], 0), ([2, 1, 1, 2, 2, 2, 0, 0, 0], 0), ([2, 2, 0, 0, 1, 1, 1, 0, 1], 0)]

/-- `s` and `t` on one side, with one gap between them: the 41 passages that matter, with their reserves. -/
def fanAboveThreeRowsTwo : List (List ℕ × ℕ) :=
  [([0, 0, 0, 2, 2, 1, 2, 1, 1], 0), ([0, 0, 1, 2, 2, 0, 2, 2, 2], 0), ([0, 0, 1, 2, 2, 2, 2, 2, 0], 0), ([0, 1, 0, 2, 1, 1, 1, 0, 1], 0), ([0, 1, 1, 2, 1, 0, 1, 1, 2], 0), ([0, 1, 1, 2, 1, 2, 1, 1, 0], 0), ([0, 2, 0, 2, 0, 1, 2, 1, 1], 0), ([0, 2, 1, 2, 0, 0, 2, 2, 2], 0), ([0, 2, 1, 2, 0, 2, 2, 2, 0], 0), ([0, 2, 1, 2, 2, 0, 2, 0, 2], 0), ([0, 2, 1, 2, 2, 2, 2, 0, 0], 0), ([1, 0, 0, 1, 2, 1, 1, 1, 1], 0), ([1, 0, 1, 1, 2, 0, 1, 2, 2], 0), ([1, 0, 1, 1, 2, 2, 1, 2, 0], 0), ([1, 1, 0, 1, 1, 1, 0, 0, 1], 0), ([1, 1, 1, 1, 1, 0, 0, 1, 2], 0), ([1, 1, 1, 1, 1, 2, 0, 1, 0], 0), ([1, 2, 0, 1, 0, 1, 1, 1, 1], 0), ([1, 2, 1, 1, 0, 0, 1, 2, 2], 0), ([1, 2, 1, 1, 0, 2, 1, 2, 0], 0), ([1, 2, 1, 1, 2, 0, 1, 0, 2], 0), ([1, 2, 1, 1, 2, 2, 1, 0, 0], 0), ([2, 0, 0, 0, 2, 1, 2, 1, 1], 0), ([2, 0, 0, 2, 2, 1, 0, 1, 1], 0), ([2, 0, 1, 0, 2, 0, 2, 2, 2], 0), ([2, 0, 1, 0, 2, 2, 2, 2, 0], 0), ([2, 0, 1, 2, 2, 0, 0, 2, 2], 0), ([2, 0, 1, 2, 2, 2, 0, 2, 0], 0), ([2, 1, 0, 0, 1, 1, 1, 0, 1], 0), ([2, 1, 1, 0, 1, 0, 1, 1, 2], 0), ([2, 1, 1, 0, 1, 2, 1, 1, 0], 0), ([2, 2, 0, 0, 0, 1, 2, 1, 1], 0), ([2, 2, 0, 2, 0, 1, 0, 1, 1], 0), ([2, 2, 1, 0, 0, 0, 2, 2, 2], 0), ([2, 2, 1, 0, 0, 2, 2, 2, 0], 0), ([2, 2, 1, 0, 2, 0, 2, 0, 2], 0), ([2, 2, 1, 0, 2, 2, 2, 0, 0], 0), ([2, 2, 1, 2, 0, 0, 0, 2, 2], 0), ([2, 2, 1, 2, 0, 2, 0, 2, 0], 0), ([2, 2, 1, 2, 2, 0, 0, 0, 2], 0), ([2, 2, 1, 2, 2, 2, 0, 0, 0], 0)]

/-- `s` and `t` on different sides, with two gaps between them: the 44 passages that matter, with their reserves. -/
def fanAboveThreeRowsCross : List (List ℕ × ℕ) :=
  [([0, 0, 0, 2, 1, 1, 2, 2, 1], 0), ([0, 0, 1, 2, 1, 0, 2, 1, 2], 0), ([0, 0, 1, 2, 1, 2, 2, 1, 0], 0), ([0, 0, 2, 2, 1, 1, 2, 0, 1], 0), ([0, 1, 0, 2, 0, 1, 1, 1, 1], 0), ([0, 1, 1, 2, 0, 0, 1, 2, 2], 0), ([0, 1, 1, 2, 0, 2, 1, 2, 0], 0), ([0, 1, 1, 2, 2, 0, 1, 0, 2], 0), ([0, 1, 1, 2, 2, 2, 1, 0, 0], 0), ([0, 2, 0, 2, 1, 1, 2, 0, 1], 0), ([0, 2, 1, 2, 1, 0, 0, 1, 2], 0), ([0, 2, 1, 2, 1, 2, 0, 1, 0], 0), ([0, 2, 2, 2, 1, 1, 0, 0, 1], 0), ([1, 0, 0, 1, 1, 1, 1, 2, 1], 0), ([1, 0, 1, 1, 1, 0, 1, 1, 2], 0), ([1, 0, 1, 1, 1, 2, 1, 1, 0], 0), ([1, 0, 2, 1, 1, 1, 1, 0, 1], 0), ([1, 1, 0, 1, 0, 1, 0, 1, 1], 0), ([1, 1, 1, 1, 0, 0, 0, 2, 2], 0), ([1, 1, 1, 1, 0, 2, 0, 2, 0], 0), ([1, 1, 1, 1, 2, 0, 0, 0, 2], 0), ([1, 1, 1, 1, 2, 2, 0, 0, 0], 0), ([1, 2, 0, 1, 1, 1, 1, 0, 1], 0), ([2, 0, 0, 0, 1, 1, 2, 2, 1], 0), ([2, 0, 0, 2, 1, 1, 0, 2, 1], 0), ([2, 0, 1, 0, 1, 0, 2, 1, 2], 0), ([2, 0, 1, 0, 1, 2, 2, 1, 0], 0), ([2, 0, 1, 2, 1, 0, 0, 1, 2], 0), ([2, 0, 1, 2, 1, 2, 0, 1, 0], 0), ([2, 0, 2, 0, 1, 1, 2, 0, 1], 0), ([2, 0, 2, 2, 1, 1, 0, 0, 1], 0), ([2, 1, 0, 0, 0, 1, 1, 1, 1], 0), ([2, 1, 1, 0, 0, 0, 1, 2, 2], 0), ([2, 1, 1, 0, 0, 2, 1, 2, 0], 0), ([2, 1, 1, 0, 2, 0, 1, 0, 2], 0), ([2, 1, 1, 0, 2, 2, 1, 0, 0], 0), ([2, 2, 0, 0, 1, 1, 2, 0, 1], 0), ([2, 2, 0, 2, 1, 1, 0, 0, 1], 0), ([2, 2, 1, 0, 1, 0, 0, 1, 2], 0), ([2, 2, 1, 0, 1, 2, 0, 1, 0], 0), ([2, 2, 1, 2, 1, 0, 0, 1, 2], 340), ([2, 2, 1, 2, 1, 2, 0, 1, 0], 340), ([2, 2, 2, 0, 1, 1, 0, 0, 1], 0), ([2, 2, 2, 2, 1, 1, 0, 0, 1], 340)]

/-- **The five places of `s` and `t`** with one end in the last column: which set of reserves, the patterns that matter, the passages of the robot in the first gap, and the ends of the tour behind the three gaps. -/
inductive FanAboveThreeCase : Bool → List (List ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | far : FanAboveThreeCase false fanAboveThreeRowsFar 1 0 0 0 0 1 0
  | own : FanAboveThreeCase false fanAboveThreeRowsOwn 0 0 0 0 0 1 0
  | one : FanAboveThreeCase true fanAboveThreeRowsOne 1 1 0 0 0 1 0
  | two : FanAboveThreeCase true fanAboveThreeRowsTwo 1 0 0 1 0 1 0
  | cross : FanAboveThreeCase true fanAboveThreeRowsCross 1 0 1 0 0 1 0

variable {rows : List (List ℕ × ℕ)} {k σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : ℕ}

set_option maxHeartbeats 10000000 in
/-- **A few patterns are enough**: the bounds for the listed patterns give the bound for all passages up to `2` that a tour with these ends can have. -/
theorem fanAboveThree_enough (hc : FanAboveThreeCase κ rows k σ₁ τ₁ σ₂ τ₂ σ₃ τ₃) (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ X rows) :
    ∀ p₀ ≤ 2, ∀ p₁ ≤ 2, ∀ p₂ ≤ 2, ∀ q₀ ≤ 2, ∀ q₁ ≤ 2, ∀ q₂ ≤ 2, ∀ n₁ ≤ 2, ∀ n₂ ≤ 2, ∀ n₃ ≤ 2, FanAboveThreeTop p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ Z →
      FanAboveThreeAt κ l (X - 1999 / 1000 * fanAboveThreePrice P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ [p₀, p₁, p₂, q₀, q₁, q₂, n₁, n₂, n₃]) (p₀ + k) Z := by
  cases hc
  all_goals intro p₀ hp₀ p₁ hp₁ p₂ hp₂ q₀ hq₀ q₁ hq₁ q₂ hq₂ n₁ hn₁ n₂ hn₂ n₃ hn₃ t
  all_goals obtain ⟨e1, o1, e2, o2, e3, o3, u0, u1, u2, j2, j1, j0, z⟩ := t
  all_goals interval_cases n₃ <;> interval_cases p₂ <;> first | (exfalso; revert e3; decide) | skip
  all_goals interval_cases q₂ <;> first | (exfalso; revert o3; decide) | (exfalso; revert j2; decide) | skip
  all_goals clear e3 o3 u2 j2
  all_goals interval_cases n₂ <;> interval_cases p₁ <;> first | (exfalso; revert e2; decide) | skip
  all_goals interval_cases q₁ <;> first | (exfalso; revert o2; decide) | (exfalso; revert u1; decide) | (exfalso; revert j1; decide) | skip
  all_goals clear e2 o2 u1 j1
  all_goals interval_cases n₁ <;> interval_cases p₀ <;> first | (exfalso; revert e1; decide) | skip
  all_goals interval_cases q₀ <;> first | (exfalso; revert o1; decide) | (exfalso; revert u0; decide) | (exfalso; revert j0; decide) | skip
  all_goals first
    | exact fanAboveThree_at_apart 0 (by decide) (fun y => absurd (z y) (by decide)) (fanAboveThree_test s h _ _ (by decide))
    | exact fanAboveThree_at_apart 2 (by decide) (fun y => absurd (z y) (by decide)) (fanAboveThree_test s h _ _ (by decide))
    | exact fanAboveThree_at_all (FanAboveThreeSizes.pos s).le 1 (by decide) (fanAboveThree_test s h _ _ (by decide))
    | exact fanAboveThree_at_all (FanAboveThreeSizes.pos s).le 3 (by decide) (fanAboveThree_test s h _ _ (by decide))

variable {t t' : ℝ}

/-- The rows, as one conjunction. -/
theorem fanAboveThree_all_rows {l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ X : ℝ} : ∀ {rows : List (List ℕ × ℕ)}, rows.foldr (fun r p => X ≤ 1999 / 1000 * fanAboveThreePrice P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ r.1 - r.2 / 100 * l ∧ p) True → FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ X rows
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | _ :: _, ⟨h, h'⟩ => List.forall_mem_cons.2 ⟨h, fanAboveThree_all_rows h'⟩

/-! ### The walks against every row -/

set_option maxHeartbeats 1000000 in
/-- The walk that turns in column `h + 2`, first on the side of `t`. -/
theorem fanAboveThree_leaf_own_on (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (hQ : 2 * l ≤ Q₁) (hQ' : l ≤ Q₀ ∨ 4 * l ≤ Q₂) (h : P₁ ≤ 11 / 5 * l) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁ + P₂) (m₂ : t ≤ Q₂ + N₂ + P₂) (m₃ : t ≤ N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (2 * P₀ + 2 * P₁ + Q₀ + Q₁ + Q₂ + t) fanAboveThreeRowsOwn := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOwn, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  rcases hQ' with hQ' | hQ' <;> and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- The walk that turns in column `h + 1`, first on the side of `t`. -/
theorem fanAboveThree_leaf_own_turn (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (hQ : 2 * l ≤ Q₁) (hQ' : l ≤ Q₀ ∨ 4 * l ≤ Q₂) (h : 11 / 5 * l ≤ P₁) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁) (m₂ : t ≤ Q₂ + N₂) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (2 * P₀ + Q₀ + Q₁ + Q₂ + P₂ + t) fanAboveThreeRowsOwn := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOwn, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  rcases hQ' with hQ' | hQ' <;> and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- The fixed walk, the middle long link on the other side. -/
theorem fanAboveThree_leaf_far_on (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (hP : l ≤ P₀) (hQ : 2 * l ≤ Q₁) (hP' : 4 * l ≤ P₂) (h : Q₁ - 1 / 4 * N₁ ≤ 37 / 10 * l) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + P₁ + P₂ + 2 * Q₀ + 2 * Q₁ + 2 * Q₂) fanAboveThreeRowsFar := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsFar, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- The walk that turns in column `h + 1`, the middle long link on the other side. -/
theorem fanAboveThree_leaf_far_turn (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (hP : l ≤ P₀) (hP' : 4 * l ≤ P₂) (h : 37 / 10 * l ≤ Q₁ - 1 / 4 * N₁) (m₁ : t ≤ P₁ + N₁ + Q₁) (m₂ : t ≤ N₂) (m'₁ : t' ≤ Q₂ + Q₁ + N₁ + P₁ + P₂) (m'₂ : t' ≤ Q₂ + N₂ + P₂) (m'₃ : t' ≤ N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + P₁ + 2 * Q₀ + Q₂ + t + t') fanAboveThreeRowsFar := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsFar, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- The fixed walk, the middle long link on the side of `t`. -/
theorem fanAboveThree_leaf_far_on' (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (hP : 2 * l ≤ P₁) (h : Q₁ - 1 / 4 * N₁ ≤ 4 * l) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + P₁ + P₂ + 2 * Q₀ + 2 * Q₁ + 2 * Q₂) fanAboveThreeRowsFar := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsFar, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- The walk that turns in column `h + 1` and goes on along the side of `t`, the middle long link on this side. -/
theorem fanAboveThree_leaf_far_turn' (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (hP : 2 * l ≤ P₁) (h : 4 * l ≤ Q₁ - 1 / 4 * N₁) (h' : P₁ - N₁ ≤ l) (m₁ : t ≤ P₁ + N₁ + Q₁) (m₂ : t ≤ N₂) (m'₁ : t' ≤ Q₂ + Q₁ + N₁ + P₁ + P₂) (m'₂ : t' ≤ Q₂ + N₂ + P₂) (m'₃ : t' ≤ N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + P₁ + 2 * Q₀ + Q₂ + t + t') fanAboveThreeRowsFar := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsFar, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- The walk that turns in column `h + 1` and goes over the rung, the middle long link on the side of `t`. -/
theorem fanAboveThree_leaf_far_over (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 4 * l ≤ Q₁ - 1 / 4 * N₁) (h' : l ≤ P₁ - N₁) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁) (m₂ : t ≤ Q₂ + N₂) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + 2 * Q₀ + Q₁ + Q₂ + N₁ + P₂ + t) fanAboveThreeRowsFar := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsFar, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- `s = (e, h + 1)`, first to column `h + 2`. -/
theorem fanAboveThree_leaf_one_on (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : P₁ ≤ 13 / 10 * l) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁ + P₂) (m₂ : t ≤ N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + 2 * P₁ + Q₀ + Q₁ + Q₂ + t) fanAboveThreeRowsOne := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOne, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- `s = (e, h + 1)`, down at once. -/
theorem fanAboveThree_leaf_one_turn (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 13 / 10 * l ≤ P₁) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁) (m₂ : t ≤ Q₂ + N₂) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + Q₀ + Q₁ + Q₂ + P₂ + t) fanAboveThreeRowsOne := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOne, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- `s = (e, h + 2)`, down at once. -/
theorem fanAboveThree_leaf_two (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁ + P₂) (m₂ : t ≤ N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + P₁ + Q₀ + Q₁ + Q₂ + t) fanAboveThreeRowsTwo := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsTwo, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- `s = (!e, h + 1)`, the fixed walk. -/
theorem fanAboveThree_leaf_cross_on (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : Q₁ ≤ 26 / 5 * l) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + Q₀ + 2 * Q₁ + 2 * Q₂ + P₁ + P₂) fanAboveThreeRowsCross := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsCross, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- `s = (!e, h + 1)`, down at once. -/
theorem fanAboveThree_leaf_cross_turn (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 26 / 5 * l ≤ Q₁) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁ + P₂) (m₂ : t ≤ Q₂ + N₂ + P₂) (m₃ : t ≤ N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₀ + P₁ + Q₀ + N₂ + Q₂ + t) fanAboveThreeRowsCross := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsCross, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- From the last column to a node before the last three gaps, over the last rung. -/
theorem fanAboveThree_leaf_low_up (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 4 * l ≤ P₂ - 1 / 2 * N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (N₃ + Q₂ + Q₁ + Q₀ + P₀ + P₁ + P₁ + P₀) fanAboveThreeRowsOwn := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOwn, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- From the last column to a node before the last three gaps, along the side of the start. -/
theorem fanAboveThree_leaf_low_down (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : P₂ - 1 / 2 * N₃ ≤ 4 * l) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₂ + P₁ + P₀ + Q₀ + Q₁ + Q₂ + Q₂ + Q₁ + Q₀) fanAboveThreeRowsFar := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsFar, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- From the last column to `(e, h + 1)`, over the last rung. -/
theorem fanAboveThree_leaf_one_up (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 4 * l ≤ P₂ - 1 / 2 * N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (N₃ + Q₂ + Q₁ + Q₀ + P₀ + P₁ + P₁) fanAboveThreeRowsOne := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOne, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- From the last column to `(e, h + 1)`, along the side of the start. -/
theorem fanAboveThree_leaf_one_down (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : P₂ - 1 / 2 * N₃ ≤ 4 * l) (h' : P₁ ≤ 1 / 2 * N₂) (m₁ : t ≤ Q₂ + Q₁ + N₁) (m₂ : t ≤ Q₂ + N₂ + P₁) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₂ + P₁ + P₀ + Q₀ + Q₁ + Q₂ + t) fanAboveThreeRowsOne := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOne, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- From the last column to `(e, h + 1)`, over the rung in column `h + 2`. -/
theorem fanAboveThree_leaf_one_over (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : P₂ - 1 / 2 * N₃ ≤ 4 * l) (h' : 1 / 2 * N₂ ≤ P₁) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₂ + N₂ + Q₂ + Q₂ + Q₁ + Q₀ + P₀) fanAboveThreeRowsOne := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOne, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- From the last column to `(e, h + 2)`, over the last rung. -/
theorem fanAboveThree_leaf_two_up (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 4 * l ≤ P₂ - 1 / 2 * N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (N₃ + Q₂ + Q₁ + Q₀ + P₀ + P₁) fanAboveThreeRowsTwo := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsTwo, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- From the last column to `(e, h + 2)`, along the side of the start. -/
theorem fanAboveThree_leaf_two_down (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : P₂ - 1 / 2 * N₃ ≤ 4 * l) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁) (m₂ : t ≤ Q₂ + N₂) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₂ + P₁ + P₀ + Q₀ + Q₁ + Q₂ + t) fanAboveThreeRowsTwo := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsTwo, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- From the last column to `(!e, h + 1)`, over the last rung. -/
theorem fanAboveThree_leaf_cross_up (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 4 * l ≤ P₂ - 1 / 2 * N₃) (m₁ : t ≤ P₁ + N₁) (m₂ : t ≤ N₂ + Q₁) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (N₃ + Q₂ + Q₁ + Q₀ + P₀ + P₁ + t) fanAboveThreeRowsCross := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsCross, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

set_option maxHeartbeats 1000000 in
/-- From the last column to `(!e, h + 1)`, along the side of the start. -/
theorem fanAboveThree_leaf_cross_down (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : P₂ - 1 / 2 * N₃ ≤ 4 * l) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₂ + P₁ + P₀ + Q₀ + Q₁ + Q₂ + Q₂ + Q₁) fanAboveThreeRowsCross := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsCross, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

end Three

/-! ## The gaps before the last ones -/

section Step

theorem fanAboveThree_values : fanAboveThreeReserve false 0 = 55 ∧ fanAboveThreeReserve false 1 = 680 ∧ fanAboveThreeReserve false 2 = 168 ∧ fanAboveThreeReserve false 3 = 340 ∧
    fanAboveThreeReserve true 0 = 0 ∧ fanAboveThreeReserve true 1 = 0 ∧ fanAboveThreeReserve true 2 = 0 ∧ fanAboveThreeReserve true 3 = 340 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {κ : Bool} {l X S T r : ℝ} {p q n d d' : ℕ} {Z Z' : Prop}

theorem FanAboveThreeAt.nonpos (h : FanAboveThreeAt κ l X d Z) (l0 : 0 < l) : X ≤ 0 := by
  rcases Nat.mod_two_eq_zero_or_one d with e | e
  · have := h.even e
    cases κ <;> norm_num [fanAboveThree_values] at this <;> linarith
  · have := h.odd e
    cases κ <;> norm_num [fanAboveThree_values] at this <;> linarith

/-- **One gap and the rung behind it.**  `S` and `T` are the robot less `1999/1000` of the tour on the two side links, `r` is the weight of the rung. -/
theorem fanAboveThree_step (l0 : 0 < l) (h : FanAboveThreeAt κ (2 * l) X d Z) (hr : 2 * l ≤ r) (hd : (d + n + d') % 2 = 0)
    (hS : (d' % 2 = 0 → (p ≠ 0 → S ≤ 0) ∧ S ≤ 2 * (17 / 5 * l)) ∧ (d' % 2 = 1 → (p ≠ 0 → S ≤ 17 / 5000 * l) ∧ S ≤ 17 / 5 * l))
    (hT : (d' % 2 = 0 → (q ≠ 0 → T ≤ 0) ∧ T ≤ 2 * (17 / 5 * l)) ∧ (d' % 2 = 1 → (q ≠ 0 → T ≤ 17 / 5000 * l) ∧ T ≤ 17 / 5 * l))
    (once : κ = true → (p ≠ 0 → S ≤ 0) ∧ (q ≠ 0 → T ≤ 0) ∧ (d' % 2 = 0 → p ≠ 0 ∧ q ≠ 0))
    (used : ¬ (p = 0 ∧ q = 0)) (j1 : p = 0 ∨ q = 0 → n ≠ 0 ∨ Z) (j2 : Z' → p ≠ 0 ∧ q ≠ 0 ∧ (n ≠ 0 ∨ Z)) : FanAboveThreeAt κ l (S + T - n * (1999 / 1000 * r) + X) d' Z' := by
  have X0 := h.nonpos (by linarith)
  have mul : ∀ i : ℕ, i ≤ n → (i : ℝ) * (1999 / 1000 * r) ≤ n * (1999 / 1000 * r) := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have m0 := mul 0 (Nat.zero_le _)
  push_cast at m0
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases κ
  · norm_num only [fanAboveThree_values] at h1 h2 h3 h4
    have even : d' % 2 = 0 → X - n * (1999 / 1000 * r) ≤ -(11 / 10 * l) ∧ (n ≠ 0 ∨ Z → X - n * (1999 / 1000 * r) ≤ -(3679 / 500 * l)) := fun e => by
      rcases Nat.lt_or_ge n 2 with n2 | n2
      · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        · have := h1 (by omega)
          refine ⟨by push_cast; linarith, fun z => ?_⟩
          have := h2 (by omega) (z.resolve_left fun h => h rfl)
          push_cast; linarith
        · have := h3 (by omega)
          exact ⟨by push_cast; linarith, fun _ => by push_cast; linarith⟩
      · have m2 := mul 2 n2
        push_cast at m2
        exact ⟨by linarith, fun _ => by linarith⟩
    have odd : d' % 2 = 1 → X - n * (1999 / 1000 * r) ≤ -(84 / 25 * l) ∧ (n ≠ 0 ∨ Z → X - n * (1999 / 1000 * r) ≤ -(2549 / 500 * l)) := fun e => by
      rcases Nat.lt_or_ge n 2 with n2 | n2
      · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        · have := h3 (by omega)
          refine ⟨by push_cast; linarith, fun z => ?_⟩
          have := h4 (by omega) (z.resolve_left fun h => h rfl)
          push_cast; linarith
        · have := h1 (by omega)
          exact ⟨by push_cast; linarith, fun _ => by push_cast; linarith⟩
      · have m2 := mul 2 n2
        push_cast at m2
        exact ⟨by linarith, fun _ => by linarith⟩
    refine ⟨fun e => ?_, fun e z => ?_, fun e => ?_, fun e z => ?_⟩ <;> norm_num only [fanAboveThree_values]
    · obtain ⟨s1, s2⟩ := hS.1 e
      obtain ⟨t1, t2⟩ := hT.1 e
      obtain ⟨x1, x2⟩ := even e
      by_cases hp : p = 0
      · linarith [t1 fun hq => used ⟨hp, hq⟩, x2 (j1 (Or.inl hp))]
      · by_cases hq : q = 0
        · linarith [s1 hp, x2 (j1 (Or.inr hq))]
        · linarith [s1 hp, t1 hq]
    · obtain ⟨hp, hq, z⟩ := j2 z
      linarith [(hS.1 e).1 hp, (hT.1 e).1 hq, (even e).2 z]
    · obtain ⟨s1, s2⟩ := hS.2 e
      obtain ⟨t1, t2⟩ := hT.2 e
      obtain ⟨x1, x2⟩ := odd e
      by_cases hp : p = 0
      · linarith [t1 fun hq => used ⟨hp, hq⟩, x2 (j1 (Or.inl hp))]
      · by_cases hq : q = 0
        · linarith [s1 hp, x2 (j1 (Or.inr hq))]
        · linarith [s1 hp, t1 hq]
    · obtain ⟨hp, hq, z⟩ := j2 z
      linarith [(hS.2 e).1 hp, (hT.2 e).1 hq, (odd e).2 z]
  · obtain ⟨o1, o2, o3⟩ := once rfl
    norm_num only [fanAboveThree_values] at h4
    have joined : d' % 2 = 1 → n ≠ 0 ∨ Z → X - n * (1999 / 1000 * r) ≤ -(17 / 5 * l) := fun e z => by
      by_cases hn : n = 0
      · have := h4 (by omega) (z.resolve_left fun h => h hn)
        linarith
      · have m1 := mul 1 (by omega)
        push_cast at m1
        linarith
    refine ⟨fun e => ?_, fun e z => ?_, fun e => ?_, fun e z => ?_⟩ <;> norm_num only [fanAboveThree_values]
    · linarith [o1 (o3 e).1, o2 (o3 e).2]
    · linarith [o1 (o3 e).1, o2 (o3 e).2]
    · by_cases hp : p = 0
      · linarith [o2 fun hq => used ⟨hp, hq⟩, joined e (j1 (Or.inl hp)), (hS.2 e).2]
      · by_cases hq : q = 0
        · linarith [o1 hp, joined e (j1 (Or.inr hq)), (hT.2 e).2]
        · linarith [o1 hp, o2 hq]
    · obtain ⟨hp, hq, z⟩ := j2 z
      linarith [o1 hp, o2 hq, joined e z]

/-- **Column `0`**: `S` is the robot less `1999/1000` of the tour on rung `0`, which the tour passes `n` times. -/
theorem fanAboveThree_end (l0 : 0 < l) (h : FanAboveThreeAt κ l X d Z) (hS : (d % 2 = 0 → (n ≠ 0 → S ≤ 0) ∧ S ≤ 2 * (17 / 5 * l)) ∧ (d % 2 = 1 → (n ≠ 0 → S ≤ 17 / 5000 * l) ∧ S ≤ 17 / 5 * l))
    (once : κ = true → (n ≠ 0 → S ≤ 0) ∧ (d % 2 = 0 → n ≠ 0)) (hn : n ≠ 0 ∨ Z) : S + X ≤ 0 := by
  have X0 := h.nonpos l0
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases κ
  · norm_num only [fanAboveThree_values] at h1 h2 h3 h4
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · rcases hn with hn | z
      · linarith [(hS.1 hd).1 hn]
      · linarith [(hS.1 hd).2, h2 hd z]
    · rcases hn with hn | z
      · linarith [(hS.2 hd).1 hn, h3 hd]
      · linarith [(hS.2 hd).2, h4 hd z]
  · obtain ⟨o1, o2⟩ := once rfl
    by_cases h0 : n = 0
    · have hd : d % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one d with hd | hd
        exacts [absurd h0 (o2 hd), hd]
      have := h4 hd (hn.resolve_left fun h => h h0)
      norm_num only [fanAboveThree_values] at this
      linarith [(hS.2 hd).2]
    · linarith [o1 h0]

/-- A smaller number has the same bound. -/
theorem FanAboveThreeAt.mono {κ : Bool} {l X X' : ℝ} {m : ℕ} {Z : Prop} (h : FanAboveThreeAt κ l X m Z) (e : X' ≤ X) : FanAboveThreeAt κ l X' m Z :=
  ⟨fun a => e.trans (h.even a), fun a z => e.trans (h.even_joined a z), fun a => e.trans (h.odd a), fun a z => e.trans (h.odd_joined a z)⟩

end Step

/-! ## A tour in the last gaps, and the gaps before them -/

section Tour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K h x y x' y' : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {g : ℕ → Bool} {κ : Bool} {θ : ℝ} {b b' d d' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- **The weights**: the side links of gap `j` weigh at most `17/5 · 2 ^ j`, the one on the side `g j` at least `2 ^ j`, and rung `j` weighs between `2 ^ j` and `17/5 · 2 ^ j`. -/
structure FanAboveThreeWeights (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (g : ℕ → Bool) (K : ℕ) : Prop where
  side0 : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j
  side1 : ∀ a, ∀ j < K, rungsSide c w a j ≤ 17 / 5 * 2 ^ j
  long : ∀ j < K, 2 ^ j ≤ rungsSide c w (g j) j
  rung0 : ∀ j ≤ K, 2 ^ j ≤ rungsRung c w j
  rung1 : ∀ j ≤ K, rungsRung c w j ≤ 17 / 5 * 2 ^ j

omit [DecidableEq V] in
/-- **The gaps before column `h`.**  The robot passes them like the fixed walk between `(d, x')` and `(d', y')`, which are the ends of the tour as far as they lie in the columns up to `h`; for `κ = true` it passes every side link there once.
If the bound holds at column `h`, the robot pays at most `1999/1000` of what the tour pays, in total. -/
theorem fanAboveThree_below (W : FanAboveThreeWeights c w g K) (u : FanAboveLastUse K x y b b' m n) (hh : h ≤ K) (ends : ∀ a, ∀ i ≤ h, fanAboveRungsEnds d x' d' y' a i % 2 = fanAboveRungsEnds b x b' y a i % 2)
    (once : κ = true → d ≠ d' ∧ h ≤ x' ∧ h ≤ y') {X : ℝ} {k : ℕ} (e : Bool) (hk : k % 2 = fanAboveLastPass d x' d' y' e h % 2) (hX : FanAboveThreeAt κ (2 ^ h) X (m e h + k) (fanAboveLastJoined m n h)) :
    X + fanAboveLastPrice h c w d x' d' y' ≤ 1999 / 1000 * (n 0 * rungsRung c w 0 + ∑ j ∈ Finset.range h, (m false j * rungsSide c w false j + m true j * rungsSide c w true j + n (j + 1) * rungsRung c w (j + 1))) := by
  -- both sides agree in parity, in every gap
  have par : ∀ j ≤ h, (m false j + fanAboveLastPass d x' d' y' false j) % 2 = (m true j + fanAboveLastPass d x' d' y' true j) % 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e1 := u.first_even false
      have e2 := u.first_even true
      have f1 := fanAboveLast_pass_first d x' d' y' false
      have f2 := fanAboveLast_pass_first d x' d' y' true
      have g1 := ends false 0 (Nat.zero_le _)
      have g2 := ends true 0 (Nat.zero_le _)
      unfold fanAboveRungsEnds at g1 g2
      omega
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have e1 := u.even false j (by omega)
      have e2 := u.even true j (by omega)
      have f1 := fanAboveLast_pass_even d x' d' y' false j
      have f2 := fanAboveLast_pass_even d x' d' y' true j
      have g1 := ends false (j + 1) hj
      have g2 := ends true (j + 1) hj
      unfold fanAboveRungsEnds at g1 g2
      omega
  have side : ∀ a, ∀ j < h, _ := fun a j (hj : j < h) => fanAboveLast_side (p := m a j) (α := fanAboveLastPass d x' d' y' a j) (a := rungsSide c w a j) (A := 17 / 5 * 2 ^ j) (a' := 1999 / 1000 * rungsSide c w a j) (E := 17 / 5000 * 2 ^ j)
    (fanAboveLast_pass d x' d' y' a j) (W.side0 a j (by omega)) (W.side1 a j (by omega)) (by linarith [W.side0 a j (by omega)]) (by linarith [W.side1 a j (by omega)])
  have go : ∀ k j, j + k = h → FanAboveThreeAt κ (2 ^ j)
      (∑ i ∈ Finset.Ico j h, (fanAboveLastPass d x' d' y' false i * rungsSide c w false i + fanAboveLastPass d x' d' y' true i * rungsSide c w true i - 1999 / 1000 * (m false i * rungsSide c w false i + m true i * rungsSide c w true i + n (i + 1) * rungsRung c w (i + 1))) + X)
      (m false j + fanAboveLastPass d x' d' y' false j) (fanAboveLastJoined m n j) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = h := by omega
      rw [Finset.Ico_self, Finset.sum_empty, zero_add]
      refine hX.congr ?_
      have := par j le_rfl
      cases e <;> omega
    | succ k ih =>
      intro j hj
      have jh : j < h := by omega
      have i2 := ih (j + 1) (by omega)
      have p : (0 : ℝ) < 2 ^ j := by positivity
      rw [pow_succ, mul_comm] at i2
      have hS := side false j jh
      have hT := side true j jh
      rw [← par j jh.le] at hT
      have r := W.rung0 (j + 1) (by omega)
      rw [pow_succ, mul_comm] at r
      have one : κ = true → ∀ a, fanAboveLastPass d x' d' y' a j = 1 := fun hκ a => by
        obtain ⟨o1, o2, o3⟩ := once hκ
        have f1 : j < x' := by omega
        have f2 : j < y' := by omega
        unfold fanAboveLastPass
        cases a <;> cases d <;> cases d' <;> simp_all
      have low : ∀ (i : ℕ) (z : ℝ), 0 ≤ z → i ≠ 0 → ((1 : ℕ) : ℝ) * z - i * (1999 / 1000 * z) ≤ 0 := fun i z z0 hi => by
        have : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right this z0]
      have key := fanAboveThree_step p i2 r (n := n (j + 1)) (d' := m false j + fanAboveLastPass d x' d' y' false j) (by
        have e1 := u.even false j (by omega)
        have f1 := fanAboveLast_pass_even d x' d' y' false j
        have g1 := ends false (j + 1) (by omega)
        unfold fanAboveRungsEnds at g1
        omega) hS hT (fun hκ => by
          have f1 := one hκ false
          have f2 := one hκ true
          have f3 := par j jh.le
          refine ⟨fun hp => ?_, fun hq => ?_, fun e => ⟨by omega, by omega⟩⟩
          · rw [f1]; exact low _ _ (W.side0 _ _ (by omega)) hp
          · rw [f2]; exact low _ _ (W.side0 _ _ (by omega)) hq) (u.used j (by omega)) (u.joined j (by omega)) (Z' := fanAboveLastJoined m n j) fun z => ⟨z.1, z.2.1, u.behind j z⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot jh]
      convert key using 1
      ring
  have g0 := go h 0 (Nat.zero_add h)
  have r0 := W.rung0 0 (Nat.zero_le _)
  have r1 := W.rung1 0 (Nat.zero_le _)
  have p0 : (0 : ℝ) < 2 ^ 0 := by positivity
  have hS := fanAboveLast_side (p := n 0) (α := fanAboveLastOver d d') (a := rungsRung c w 0) (A := 17 / 5 * 2 ^ 0) (a' := 1999 / 1000 * rungsRung c w 0) (E := 17 / 5000 * 2 ^ 0) (by unfold fanAboveLastOver; split_ifs <;> simp) (by linarith) r1 (by linarith) (by linarith)
  have q : (n 0 + fanAboveLastOver d d') % 2 = (m false 0 + fanAboveLastPass d x' d' y' false 0) % 2 := by
    have e1 := u.first_even false
    have f1 := fanAboveLast_pass_first d x' d' y' false
    have g1 := ends false 0 (Nat.zero_le _)
    unfold fanAboveRungsEnds at g1
    omega
  rw [q] at hS
  have key := fanAboveThree_end p0 g0 hS (fun hκ => by
    have : fanAboveLastOver d d' = 1 := by simp [fanAboveLastOver, (once hκ).1]
    refine ⟨fun h0 => ?_, fun e => by omega⟩
    have : (1 : ℝ) ≤ n 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    rw [‹fanAboveLastOver d d' = 1›]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ rungsRung c w 0 by linarith)]) u.first
  rw [← Finset.range_eq_Ico, Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  rw [fanAboveLastPrice]
  linarith

omit [DecidableEq V] in
/-- The last three gaps of a tour. -/
theorem fanAboveThree_use (u : FanAboveLastUse (h + 3) x y b b' m n) (e : Bool) :
    FanAboveThreeTop (m e h) (m e (h + 1)) (m e (h + 2)) (m (!e) h) (m (!e) (h + 1)) (m (!e) (h + 2)) (n (h + 1)) (n (h + 2)) (n (h + 3)) (fanAboveRungsEnds b x b' y e (h + 1)) (fanAboveRungsEnds b x b' y (!e) (h + 1))
      (fanAboveRungsEnds b x b' y e (h + 2)) (fanAboveRungsEnds b x b' y (!e) (h + 2)) (fanAboveRungsEnds b x b' y e (h + 3)) (fanAboveRungsEnds b x b' y (!e) (h + 3)) (fanAboveLastJoined m n h) := by
  have last : ¬ fanAboveLastJoined m n (h + 3) := fun z => z.1 (u.last false)
  have ev : ∀ a, ∀ j < h + 3, (n (j + 1) + m a j + m a (j + 1) + fanAboveRungsEnds b x b' y a (j + 1)) % 2 = 0 := fun a j hj => by
    have := u.even a j hj
    unfold fanAboveRungsEnds; omega
  have ev' : ∀ a, (n (h + 3) + m a (h + 2) + fanAboveRungsEnds b x b' y a (h + 3)) % 2 = 0 := fun a => by
    have t : (n (h + 3) + m a (h + 2) + m a (h + 3) + fanAboveRungsEnds b x b' y a (h + 3)) % 2 = 0 := ev a (h + 2) (by omega)
    have z : m a (h + 3) = 0 := u.last a
    omega
  have both : ∀ j, m false j ≠ 0 ∧ m true j ≠ 0 → m e j ≠ 0 ∧ m (!e) j ≠ 0 := fun j z => by
    cases e
    exacts [z, z.symm]
  have used : ∀ j < h + 3, ¬ (m e j = 0 ∧ m (!e) j = 0) := fun j hj z => u.used j hj (by
    cases e
    exacts [z, z.symm])
  have join : ∀ j < h + 3, m e j = 0 ∨ m (!e) j = 0 → n (j + 1) ≠ 0 ∨ fanAboveLastJoined m n (j + 1) := fun j hj z => u.joined j hj (by
    cases e
    exacts [z, z.symm])
  have b2 : fanAboveLastJoined m n (h + 2) → m e (h + 2) ≠ 0 ∧ m (!e) (h + 2) ≠ 0 ∧ n (h + 3) ≠ 0 := fun z =>
    ⟨(both _ ⟨z.1, z.2.1⟩).1, (both _ ⟨z.1, z.2.1⟩).2, (u.behind (h + 2) z).resolve_right last⟩
  have b1 : fanAboveLastJoined m n (h + 1) → m e (h + 1) ≠ 0 ∧ m (!e) (h + 1) ≠ 0 ∧ (n (h + 2) ≠ 0 ∨ (m e (h + 2) ≠ 0 ∧ m (!e) (h + 2) ≠ 0 ∧ n (h + 3) ≠ 0)) := fun z =>
    ⟨(both _ ⟨z.1, z.2.1⟩).1, (both _ ⟨z.1, z.2.1⟩).2, (u.behind (h + 1) z).imp_right b2⟩
  exact ⟨ev e h (by omega), ev (!e) h (by omega), ev e (h + 1) (by omega), ev (!e) (h + 1) (by omega), ev' e, ev' (!e), used h (by omega), used (h + 1) (by omega), used (h + 2) (by omega),
    fun z => (join (h + 2) (by omega) z).resolve_right last, fun z => (join (h + 1) (by omega) z).imp_right b2, fun z => (join h (by omega) z).imp_right b1,
    fun z => ⟨(both _ ⟨z.1, z.2.1⟩).1, (both _ ⟨z.1, z.2.1⟩).2, (u.behind h z).imp_right b1⟩⟩

omit [DecidableEq V] in
/-- Both side links of a gap together. -/
theorem fanAboveThree_long (W : FanAboveThreeWeights c w g K) (e : Bool) {j : ℕ} (hj : j < K) : 2 ^ j ≤ rungsSide c w e j + rungsSide c w (!e) j := by
  have h1 := W.long j hj
  have h2 := W.side0 e j hj
  have h3 := W.side0 (!e) j hj
  rcases Bool.eq_or_eq_not (g j) e with h | h <;> rw [h] at h1 <;> linarith

omit [DecidableEq V] in
/-- The weights of the last three gaps. -/
theorem fanAboveThree_sizes (W : FanAboveThreeWeights c w g (h + 3)) (e : Bool) :
    FanAboveThreeSizes (2 ^ h) (rungsSide c w e h) (rungsSide c w e (h + 1)) (rungsSide c w e (h + 2)) (rungsSide c w (!e) h) (rungsSide c w (!e) (h + 1)) (rungsSide c w (!e) (h + 2)) (rungsRung c w (h + 1)) (rungsRung c w (h + 2)) (rungsRung c w (h + 3)) := by
  have e1 : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h := by ring
  have e2 : (2 : ℝ) ^ (h + 2) = 4 * 2 ^ h := by ring
  have e3 : (2 : ℝ) ^ (h + 3) = 8 * 2 ^ h := by ring
  have s := fun a j (hj : j < h + 3) => And.intro (W.side0 a j hj) (W.side1 a j hj)
  have r := fun j (hj : j ≤ h + 3) => And.intro (W.rung0 j hj) (W.rung1 j hj)
  refine ⟨by positivity, s _ _ (by omega), ?_, ?_, s _ _ (by omega), ?_, ?_, fanAboveThree_long W e (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e1]; exact s _ _ (by omega)
  · rw [← e2]; exact s _ _ (by omega)
  · rw [← e1]; exact s _ _ (by omega)
  · rw [← e2]; exact s _ _ (by omega)
  · rw [← e1]; exact fanAboveThree_long W e (by omega)
  · rw [← e2]; exact fanAboveThree_long W e (by omega)
  · rw [← e1]; exact r _ (by omega)
  · rw [← e2]; exact r _ (by omega)
  · rw [← e3]; exact r _ (by omega)

/-- **The price of a robot against a tour**: the bound for the last three gaps, for at most two passages of every link, is enough. -/
theorem fanAboveThree_compare (H : RungsLadder G B (h + 3) c) (W : FanAboveThreeWeights c w g (h + 3)) (hx : x ≤ h + 3) (hy : y ≤ h + 3) (e : Bool) (ends : ∀ a, ∀ i ≤ h, fanAboveRungsEnds d x' d' y' a i % 2 = fanAboveRungsEnds b x b' y a i % 2)
    (once : κ = true → d ≠ d' ∧ h ≤ x' ∧ h ≤ y') {C : ℝ} {k : ℕ} (hk : k % 2 = fanAboveLastPass d x' d' y' e h % 2)
    (top : ∀ {Z : Prop}, ∀ p₀ ≤ 2, ∀ p₁ ≤ 2, ∀ p₂ ≤ 2, ∀ q₀ ≤ 2, ∀ q₁ ≤ 2, ∀ q₂ ≤ 2, ∀ n₁ ≤ 2, ∀ n₂ ≤ 2, ∀ n₃ ≤ 2,
      FanAboveThreeTop p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ (fanAboveRungsEnds b x b' y e (h + 1)) (fanAboveRungsEnds b x b' y (!e) (h + 1)) (fanAboveRungsEnds b x b' y e (h + 2)) (fanAboveRungsEnds b x b' y (!e) (h + 2)) (fanAboveRungsEnds b x b' y e (h + 3)) (fanAboveRungsEnds b x b' y (!e) (h + 3)) Z →
      FanAboveThreeAt κ (2 ^ h) (C - 1999 / 1000 * fanAboveThreePrice (rungsSide c w e h) (rungsSide c w e (h + 1)) (rungsSide c w e (h + 2)) (rungsSide c w (!e) h) (rungsSide c w (!e) (h + 1)) (rungsSide c w (!e) (h + 2)) (rungsRung c w (h + 1)) (rungsRung c w (h + 2)) (rungsRung c w (h + 3)) [p₀, p₁, p₂, q₀, q₁, q₂, n₁, n₂, n₃]) (p₀ + k) Z)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) : C + fanAboveLastPrice h c w d x' d' y' ≤ 1999 / 1000 * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  have t := fanAboveThree_use u e
  obtain ⟨p₀, a1, a2, a3, a4⟩ := fanAboveRungs_small (m e h)
  obtain ⟨p₁, b1, b2, b3, b4⟩ := fanAboveRungs_small (m e (h + 1))
  obtain ⟨p₂, c1, c2, c3, c4⟩ := fanAboveRungs_small (m e (h + 2))
  obtain ⟨q₀, d1, d2, d3, d4⟩ := fanAboveRungs_small (m (!e) h)
  obtain ⟨q₁, e1, e2, e3, e4⟩ := fanAboveRungs_small (m (!e) (h + 1))
  obtain ⟨q₂, f1, f2, f3, f4⟩ := fanAboveRungs_small (m (!e) (h + 2))
  obtain ⟨n₁, g1, g2, g3, g4⟩ := fanAboveRungs_small (n (h + 1))
  obtain ⟨n₂, h1, h2, h3, h4⟩ := fanAboveRungs_small (n (h + 2))
  obtain ⟨n₃, i1, i2, i3, i4⟩ := fanAboveRungs_small (n (h + 3))
  have t' : FanAboveThreeTop p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ (fanAboveRungsEnds b x b' y e (h + 1)) (fanAboveRungsEnds b x b' y (!e) (h + 1)) (fanAboveRungsEnds b x b' y e (h + 2)) (fanAboveRungsEnds b x b' y (!e) (h + 2)) (fanAboveRungsEnds b x b' y e (h + 3)) (fanAboveRungsEnds b x b' y (!e) (h + 3)) (fanAboveLastJoined m n h) := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, u1, u2, u3, u4⟩ := t
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simpa only [ne_eq, a4, b4, c4, d4, e4, f4, g4, h4, i4]
  have key := top p₀ a1 p₁ b1 p₂ c1 q₀ d1 q₁ e1 q₂ f1 n₁ g1 n₂ h1 n₃ i1 t'
  have s := fanAboveThree_sizes W e
  have l0 := s.pos
  have mul : ∀ {i j : ℕ} {w : ℝ}, i ≤ j → 0 ≤ w → (i : ℝ) * w ≤ j * w := fun h hw => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw
  have m1 := mul a2 s.p₀.1
  have m2 := mul b2 s.p₁.1
  have m3 := mul c2 s.p₂.1
  have m4 := mul d2 s.q₀.1
  have m5 := mul e2 s.q₁.1
  have m6 := mul f2 s.q₂.1
  have m7 := mul g2 (show 0 ≤ rungsRung c w (h + 1) by linarith [s.n₁.1])
  have m8 := mul h2 (show 0 ≤ rungsRung c w (h + 2) by linarith [s.n₂.1])
  have m9 := mul i2 (show 0 ≤ rungsRung c w (h + 3) by linarith [s.n₃.1])
  have key := (key.congr (m' := m e h + k) (by omega)).mono (X' := C - 1999 / 1000 * fanAboveThreePrice (rungsSide c w e h) (rungsSide c w e (h + 1)) (rungsSide c w e (h + 2)) (rungsSide c w (!e) h) (rungsSide c w (!e) (h + 1)) (rungsSide c w (!e) (h + 2)) (rungsRung c w (h + 1)) (rungsRung c w (h + 2)) (rungsRung c w (h + 3)) [m e h, m e (h + 1), m e (h + 2), m (!e) h, m (!e) (h + 1), m (!e) (h + 2), n (h + 1), n (h + 2), n (h + 3)]) (by
    simp only [fanAboveThreePrice]; linarith)
  have := fanAboveThree_below W u (by omega) ends once e hk key
  rw [hu, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [fanAboveThreePrice] at this
  cases e <;> simp only [Bool.not_false, Bool.not_true] at this <;> linarith

end Tour

/-! ## The last two gaps: the fixed walk -/

section Pair

/-- **The weights of the last two gaps**, `l` is the size of the first: `P`, `Q` its side links, `N` the rung behind it, `U`, `V` the side links of the last gap, `R` the last rung. -/
structure FanAboveThreePair (l P Q N U V R : ℝ) : Prop where
  pos : 0 < l
  P0 : 0 ≤ P
  Q0 : 0 ≤ Q
  U0 : 0 ≤ U
  V0 : 0 ≤ V
  P1 : P ≤ 17 / 5 * l
  Q1 : Q ≤ 17 / 5 * l
  U1 : U ≤ 34 / 5 * l
  V1 : V ≤ 34 / 5 * l
  PQ : l ≤ P + Q
  UV : 2 * l ≤ U + V
  N0 : 2 * l ≤ N
  N1 : N ≤ 34 / 5 * l
  R0 : 4 * l ≤ R

variable {κ : Bool} {l P Q N U V R C : ℝ} {p q n u v k σ₁ σ₂ σ₃ σ₄ d : ℕ} {Z : Prop}

/-- It is enough to look at tours that pass every link at most twice. -/
theorem fanAboveThree_pair (s : FanAboveThreePair l P Q N U V R) (t : FanAboveRungsTop p q n u v k σ₁ σ₂ σ₃ σ₄ Z)
    (h : ∀ p' ≤ 2, ∀ q' ≤ 2, ∀ n' ≤ 2, ∀ u' ≤ 2, ∀ v' ≤ 2, ∀ k' ≤ 2, FanAboveRungsTop p' q' n' u' v' k' σ₁ σ₂ σ₃ σ₄ Z →
      FanAboveThreeAt κ l (C - 1999 / 1000 * (p' * P + q' * Q + n' * N + u' * U + v' * V + k' * R)) (p' + d) Z) :
    FanAboveThreeAt κ l (C - 1999 / 1000 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + d) Z := by
  obtain ⟨p', p1, p2, p3, p4⟩ := fanAboveRungs_small p
  obtain ⟨q', q1, q2, q3, q4⟩ := fanAboveRungs_small q
  obtain ⟨n', n1, n2, n3, n4⟩ := fanAboveRungs_small n
  obtain ⟨u', u1, u2, u3, u4⟩ := fanAboveRungs_small u
  obtain ⟨v', v1, v2, v3, v4⟩ := fanAboveRungs_small v
  obtain ⟨k', k1, k2, k3, k4⟩ := fanAboveRungs_small k
  have t' : FanAboveRungsTop p' q' n' u' v' k' σ₁ σ₂ σ₃ σ₄ Z := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
    have b5 : ¬ (p' = 0 ∧ q' = 0) := by rw [p4, q4]; exact a5
    have b6 : ¬ (u' = 0 ∧ v' = 0) := by rw [u4, v4]; exact a6
    have b7 : u' = 0 ∨ v' = 0 → k' ≠ 0 := by rw [u4, v4, Ne, k4]; exact a7
    have b8 : p' = 0 ∨ q' = 0 → n' ≠ 0 ∨ (u' ≠ 0 ∧ v' ≠ 0 ∧ k' ≠ 0) := by simp only [ne_eq, p4, q4, n4, u4, v4, k4]; exact a8
    have b9 : Z → p' ≠ 0 ∧ q' ≠ 0 ∧ (n' ≠ 0 ∨ (u' ≠ 0 ∧ v' ≠ 0 ∧ k' ≠ 0)) := by simp only [ne_eq, p4, q4, n4, u4, v4, k4]; exact a9
    clear a5 a6 a7 a8 a9 p4 q4 n4 u4 v4 k4
    exact ⟨by omega, by omega, by omega, by omega, b5, b6, b7, b8, b9⟩
  clear p4 q4 n4 u4 v4 k4
  have H := h p' p1 q' q1 n' n1 u' u1 v' v1 k' k1 t'
  have mul : ∀ {i j : ℕ} {w : ℝ}, i ≤ j → 0 ≤ w → (i : ℝ) * w ≤ j * w := fun h hw => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw
  have l0 := s.pos
  have m1 := mul p2 s.P0
  have m2 := mul q2 s.Q0
  have m3 := mul n2 (show 0 ≤ N by linarith [s.N0])
  have m4 := mul u2 s.U0
  have m5 := mul v2 s.V0
  have m6 := mul k2 (show 0 ≤ R by linarith [s.R0])
  exact ⟨fun e => by linarith [H.even (by omega)], fun e z => by linarith [H.even_joined (by omega) z], fun e => by linarith [H.odd (by omega)], fun e z => by linarith [H.odd_joined (by omega) z]⟩

set_option maxHeartbeats 1000000 in
/-- `s` and `t` before the last two columns, the fixed walk. -/
theorem fanAboveThree_pair_low (s : FanAboveThreePair l P Q N U V R) (t : FanAboveRungsTop p q n u v k 0 0 0 0 Z) :
    FanAboveThreeAt false l (2 * P + 2 * Q + 2 * U + 2 * V - 1999 / 1000 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 2) Z := by
  refine fanAboveThree_pair s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- One end between the last two gaps, on the side `e`, the fixed walk. -/
theorem fanAboveThree_pair_one (s : FanAboveThreePair l P Q N U V R) (t : FanAboveRungsTop p q n u v k 1 0 0 0 Z) :
    FanAboveThreeAt false l (P + 2 * Q + 2 * U + 2 * V - 1999 / 1000 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveThree_pair s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- Both ends between the last two gaps, the fixed walk. -/
theorem fanAboveThree_pair_both (s : FanAboveThreePair l P Q N U V R) (t : FanAboveRungsTop p q n u v k 1 1 0 0 Z) :
    FanAboveThreeAt false l (P + Q + 2 * U + 2 * V - 1999 / 1000 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveThree_pair s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- One end between the last two gaps and one in the last column, on different sides, the fixed walk. -/
theorem fanAboveThree_pair_opposite (s : FanAboveThreePair l P Q N U V R) (t : FanAboveRungsTop p q n u v k 0 1 1 0 Z) :
    FanAboveThreeAt true l (P + Q + U + 2 * V - 1999 / 1000 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveThree_pair s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith)⟩

set_option maxHeartbeats 1000000 in
/-- Both ends in the last column, the fixed walk. -/
theorem fanAboveThree_pair_last (s : FanAboveThreePair l P Q N U V R) (t : FanAboveRungsTop p q n u v k 0 0 1 1 Z) :
    FanAboveThreeAt true l (P + Q + U + V - 1999 / 1000 * (p * P + q * Q + n * N + u * U + v * V + k * R)) (p + 1) Z := by
  refine fanAboveThree_pair s t fun p hp q hq n hn u hu v hv k hk t => ?_
  obtain ⟨l0, P0, Q0, U0, V0, P1, Q1, U1, V1, PQ, UV, N0, N1, R0⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := t
  interval_cases k <;> interval_cases u
  all_goals interval_cases v <;> first | omega | skip
  all_goals interval_cases n
  all_goals interval_cases p <;> first | omega | skip
  all_goals interval_cases q <;> first | omega | skip
  all_goals exact ⟨fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e => by first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith), fun e z => by have := a9 z; first | omega | (norm_num only [fanAboveThree_values, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; linarith)⟩

end Pair

section Compare

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K h x y x' y' : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {g : ℕ → Bool} {κ : Bool} {θ : ℝ} {b b' d d' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

omit [DecidableEq V] in
/-- The weights of the last two gaps. -/
theorem fanAboveThree_pair_sizes (W : FanAboveThreeWeights c w g (h + 2)) (e : Bool) :
    FanAboveThreePair (2 ^ h) (rungsSide c w e h) (rungsSide c w (!e) h) (rungsRung c w (h + 1)) (rungsSide c w e (h + 1)) (rungsSide c w (!e) (h + 1)) (rungsRung c w (h + 2)) := by
  have both : ∀ j < h + 2, 2 ^ j ≤ rungsSide c w e j + rungsSide c w (!e) j := fun j hj => fanAboveThree_long W e hj
  have e1 : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h := by ring
  have e2 : (2 : ℝ) ^ (h + 2) = 4 * 2 ^ h := by ring
  have a1 := W.side1 e (h + 1) (by omega)
  have a2 := W.side1 (!e) (h + 1) (by omega)
  have a3 := both (h + 1) (by omega)
  have a4 := W.rung0 (h + 1) (by omega)
  have a5 := W.rung1 (h + 1) (by omega)
  have a6 := W.rung0 (h + 2) le_rfl
  rw [e1] at a1 a2 a3 a4 a5
  rw [e2] at a6
  exact ⟨by positivity, W.side0 _ _ (by omega), W.side0 _ _ (by omega), W.side0 _ _ (by omega), W.side0 _ _ (by omega), W.side1 _ _ (by omega), W.side1 _ _ (by omega), by linarith, by linarith, both h (by omega), a3, a4, by linarith, a6⟩

/-- **The price of a robot against a tour**: the bound for the last two gaps is enough. -/
theorem fanAboveThree_pair_compare (H : RungsLadder G B (h + 2) c) (W : FanAboveThreeWeights c w g (h + 2)) (hx : x ≤ h + 2) (hy : y ≤ h + 2) (e : Bool) (ends : ∀ a, ∀ i ≤ h, fanAboveRungsEnds d x' d' y' a i % 2 = fanAboveRungsEnds b x b' y a i % 2) (once : κ = true → d ≠ d' ∧ h ≤ x' ∧ h ≤ y') {C : ℝ} {k : ℕ}
    (hk : k % 2 = fanAboveLastPass d x' d' y' e h % 2)
    (top : ∀ {p q n u v k' : ℕ} {Z : Prop}, FanAboveRungsTop p q n u v k' (fanAboveRungsEnds b x b' y e (h + 1)) (fanAboveRungsEnds b x b' y (!e) (h + 1)) (fanAboveRungsEnds b x b' y e (h + 2)) (fanAboveRungsEnds b x b' y (!e) (h + 2)) Z →
      FanAboveThreeAt κ (2 ^ h) (C - 1999 / 1000 * (p * rungsSide c w e h + q * rungsSide c w (!e) h + n * rungsRung c w (h + 1) + u * rungsSide c w e (h + 1) + v * rungsSide c w (!e) (h + 1) + k' * rungsRung c w (h + 2))) (p + k) Z)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) : C + fanAboveLastPrice h c w d x' d' y' ≤ 1999 / 1000 * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  have := fanAboveThree_below W u (by omega) ends once e hk (top (fanAboveRungs_use u e))
  rw [hu, Finset.sum_range_succ, Finset.sum_range_succ]
  cases e <;> simp only [Bool.not_false, Bool.not_true] at this <;> linarith

/-- **The fixed walk** has ratio at most `1999/1000` if both ends lie before the last column, or if one end lies in it and the other one on the other side in one of the last two columns. -/
theorem fanAboveThree_fixed (H : RungsLadder G B (h + 2) c) (W : FanAboveThreeWeights c w g (h + 2)) (hxy : x ≤ y) (hy : y ≤ h + 2) (hne : (b, x) ≠ (b', y))
    (last : y = h + 2 → h + 1 ≤ x ∧ b ≠ b')
    (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice (h + 2) c w b x b' y ≤ 1999 / 1000 * walkWeight w Q := by
  have s := fanAboveThree_pair_sizes W b'
  have go := fun {κ : Bool} (once : κ = true → b ≠ b' ∧ h ≤ x ∧ h ≤ y) {C : ℝ} {k : ℕ} => fanAboveThree_pair_compare H W (hxy.trans hy) hy b' (κ := κ) (d := b) (x' := x) (d' := b') (y' := y) (fun _ _ _ => rfl) once (C := C) (k := k) (Q := Q)
  rw [fanAboveRungs_price b', fanAboveRungs_price b', ← add_assoc]
  rcases Nat.lt_or_ge y (h + 1) with y1 | y1
  · refine go (κ := false) (fun e => by simp at e) (k := _) rfl (fun {p q n u v k' Z} t => ?_) hQ
    have t' : FanAboveRungsTop p q n u v k' 0 0 0 0 Z := by simpa [fanAboveRungsEnds, show h + 1 ≠ x by omega, show h + 1 ≠ y by omega, show h + 2 ≠ x by omega, show h + 2 ≠ y by omega] using t
    have := fanAboveThree_pair_low s t'
    simp only [fanAboveLastPass, show ¬ h < x by omega, show ¬ h < y by omega, show ¬ h + 1 < x by omega, show ¬ h + 1 < y by omega, and_false, iff_self, ite_true]
    convert this using 1
    push_cast; ring
  · rcases Nat.lt_or_ge y (h + 2) with y2 | y2
    · obtain rfl : y = h + 1 := by omega
      rcases Nat.lt_or_ge x (h + 1) with x1 | x1
      · refine go (κ := false) (fun e => by simp at e) (k := _) rfl (fun {p q n u v k' Z} t => ?_) hQ
        have t' : FanAboveRungsTop p q n u v k' 1 0 0 0 Z := by simpa [fanAboveRungsEnds, show h + 1 ≠ x by omega, show h + 2 ≠ x by omega] using t
        have := fanAboveThree_pair_one s t'
        simp [fanAboveLastPass, show ¬ h < x by omega, show ¬ h + 1 < x by omega]
        convert this using 1
        ring
      · obtain rfl : x = h + 1 := by omega
        obtain rfl : b = !b' := by
          rcases Bool.eq_or_eq_not b b' with rfl | h
          exacts [absurd rfl hne, h]
        refine go (κ := false) (fun e => by simp at e) (k := _) rfl (fun {p q n u v k' Z} t => ?_) hQ
        have t' : FanAboveRungsTop p q n u v k' 1 1 0 0 Z := by simpa [fanAboveRungsEnds] using t
        have := fanAboveThree_pair_both s t'
        simp [fanAboveLastPass]
        convert this using 1
        ring
    · obtain rfl : y = h + 2 := by omega
      obtain ⟨x1, hb⟩ := last rfl
      obtain rfl : b = !b' := Bool.eq_not_of_ne hb
      refine go (κ := true) (fun _ => ⟨hb, by omega, by omega⟩) (k := _) rfl (fun {p q n u v k' Z} t => ?_) hQ
      rcases Nat.lt_or_ge x (h + 2) with x2 | x2
      · obtain rfl : x = h + 1 := by omega
        have t' : FanAboveRungsTop p q n u v k' 0 1 1 0 Z := by simpa [fanAboveRungsEnds] using t
        have := fanAboveThree_pair_opposite s t'
        simp [fanAboveLastPass]
        convert this using 1
        ring
      · obtain rfl : x = h + 2 := by omega
        have t' : FanAboveRungsTop p q n u v k' 0 0 1 1 Z := by simpa [fanAboveRungsEnds] using t
        have := fanAboveThree_pair_last s t'
        simp [fanAboveLastPass]
        convert this using 1
        ring

end Compare

/-! ## The prices against a tour, for the last three gaps -/

section Price

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K h i i' x : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {g : ℕ → Bool} {b e : Bool} {C : ℝ} {Q : List V}

/-- The bounds for a list of passages, for the weights of the last three gaps, seen from the side `e`. -/
def FanAboveThreeFit (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (h : ℕ) (e : Bool) (C : ℝ) (rows : List (List ℕ × ℕ)) : Prop :=
  FanAboveThreeRows (2 ^ h) (rungsSide c w e h) (rungsSide c w e (h + 1)) (rungsSide c w e (h + 2)) (rungsSide c w (!e) h) (rungsSide c w (!e) (h + 1)) (rungsSide c w (!e) (h + 2)) (rungsRung c w (h + 1)) (rungsRung c w (h + 2)) (rungsRung c w (h + 3)) C rows

/-- From column `h` of one side around column `0` to column `h` of the other side. -/
def fanAboveThreeAround (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (h : ℕ) : ℝ := ∑ k ∈ Finset.Ico 0 h, rungsSide c w false k + rungsRung c w 0 + ∑ k ∈ Finset.Ico 0 h, rungsSide c w true k

omit [DecidableEq V] in
theorem fanAboveThree_around (e : Bool) : ∑ k ∈ Finset.Ico 0 h, rungsSide c w e k + rungsRung c w 0 + ∑ k ∈ Finset.Ico 0 h, rungsSide c w (!e) k = fanAboveThreeAround c w h := by
  unfold fanAboveThreeAround
  cases e <;> simp only [Bool.not_false, Bool.not_true]
  ring

omit [DecidableEq V] in
/-- It is the price of the fixed walk in the first gaps, if both ends lie behind them, on different sides. -/
theorem fanAboveThree_price_around (hi : h ≤ i) (hi' : h ≤ i') : fanAboveLastPrice h c w (!e) i e i' = fanAboveThreeAround c w h := by
  have one : ∀ a, ∑ j ∈ Finset.range h, (fanAboveLastPass (!e) i e i' a j : ℝ) * rungsSide c w a j = ∑ j ∈ Finset.Ico 0 h, rungsSide c w a j := fun a => by
    rw [Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := (Finset.mem_Ico.1 hj).2
    have : fanAboveLastPass (!e) i e i' a j = 1 := by
      unfold fanAboveLastPass
      cases a <;> cases e <;> simp [show j < i by omega, show j < i' by omega]
    rw [this]; simp
  have r0 : fanAboveLastOver (!e) e = 1 := by unfold fanAboveLastOver; simp
  rw [fanAboveLast_price, one, one, r0, Bool.not_not, ← fanAboveThree_around e]
  push_cast; ring

/-- `s` before the last three gaps, the robot climbs the side `!e` first. -/
theorem fanAboveThree_price_far (H : RungsLadder G B (h + 3) c) (W : FanAboveThreeWeights c w g (h + 3)) (hx : x ≤ h) (rows : FanAboveThreeFit c w h e C fanAboveThreeRowsFar) (hQ : ModesTour G B (c b x) (c e (h + 3)) Q) :
    C + fanAboveLastPrice h c w b x e (h + 3) ≤ 1999 / 1000 * walkWeight w Q := by
  refine fanAboveThree_compare H W (κ := false) (k := 1) (by omega) le_rfl e (fun _ _ _ => rfl) (by simp) (by simp [fanAboveLastPass, show ¬ h < x by omega]) ?_ hQ
  intro Z p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t
  have t' : FanAboveThreeTop p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ 0 0 0 0 1 0 Z := by
    simpa [fanAboveRungsEnds, show h + 1 ≠ x by omega, show h + 2 ≠ x by omega, show h + 3 ≠ x by omega] using t
  exact fanAboveThree_enough .far (fanAboveThree_sizes W e) rows p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t'

/-- The same ends, the robot climbs the side `e` first. -/
theorem fanAboveThree_price_own (H : RungsLadder G B (h + 3) c) (W : FanAboveThreeWeights c w g (h + 3)) (hx : x ≤ h) (rows : FanAboveThreeFit c w h e C fanAboveThreeRowsOwn) (hQ : ModesTour G B (c b x) (c e (h + 3)) Q) :
    C + fanAboveLastPrice h c w b x (!e) (h + 3) ≤ 1999 / 1000 * walkWeight w Q := by
  refine fanAboveThree_compare H W (κ := false) (k := 0) (by omega) le_rfl e (fun a i hi => ?_) (by simp) ?_ ?_ hQ
  · simp [fanAboveRungsEnds, show i ≠ h + 3 by omega]
  · have := fanAboveLast_pass b x (!e) (h + 3) e h
    unfold fanAboveLastPass
    cases b <;> cases e <;> simp [show ¬ h < x by omega]
  intro Z p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t
  have t' : FanAboveThreeTop p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ 0 0 0 0 1 0 Z := by
    simpa [fanAboveRungsEnds, show h + 1 ≠ x by omega, show h + 2 ≠ x by omega, show h + 3 ≠ x by omega] using t
  exact fanAboveThree_enough .own (fanAboveThree_sizes W e) rows p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t'

/-- `s = (e, h + 1)`. -/
theorem fanAboveThree_price_one (H : RungsLadder G B (h + 3) c) (W : FanAboveThreeWeights c w g (h + 3)) (rows : FanAboveThreeFit c w h e C fanAboveThreeRowsOne) (hQ : ModesTour G B (c e (h + 1)) (c e (h + 3)) Q) :
    C + fanAboveThreeAround c w h ≤ 1999 / 1000 * walkWeight w Q := by
  rw [← fanAboveThree_price_around (e := e) (show h ≤ h + 3 by omega) (show h ≤ h + 3 by omega)]
  refine fanAboveThree_compare H W (κ := true) (k := 1) (by omega) le_rfl e (fun a i hi => ?_) (fun _ => ⟨by simp, by omega, by omega⟩) (by simp [fanAboveLastPass]) ?_ hQ
  · simp [fanAboveRungsEnds, show i ≠ h + 3 by omega, show i ≠ h + 1 by omega]
  intro Z p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t
  have t' : FanAboveThreeTop p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ 1 0 0 0 1 0 Z := by simpa [fanAboveRungsEnds] using t
  exact fanAboveThree_enough .one (fanAboveThree_sizes W e) rows p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t'

/-- `s = (e, h + 2)`. -/
theorem fanAboveThree_price_two (H : RungsLadder G B (h + 3) c) (W : FanAboveThreeWeights c w g (h + 3)) (rows : FanAboveThreeFit c w h e C fanAboveThreeRowsTwo) (hQ : ModesTour G B (c e (h + 2)) (c e (h + 3)) Q) :
    C + fanAboveThreeAround c w h ≤ 1999 / 1000 * walkWeight w Q := by
  rw [← fanAboveThree_price_around (e := e) (show h ≤ h + 3 by omega) (show h ≤ h + 3 by omega)]
  refine fanAboveThree_compare H W (κ := true) (k := 1) (by omega) le_rfl e (fun a i hi => ?_) (fun _ => ⟨by simp, by omega, by omega⟩) (by simp [fanAboveLastPass]) ?_ hQ
  · simp [fanAboveRungsEnds, show i ≠ h + 3 by omega, show i ≠ h + 2 by omega]
  intro Z p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t
  have t' : FanAboveThreeTop p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ 0 0 1 0 1 0 Z := by simpa [fanAboveRungsEnds] using t
  exact fanAboveThree_enough .two (fanAboveThree_sizes W e) rows p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t'

/-- `s = (!e, h + 1)`. -/
theorem fanAboveThree_price_cross (H : RungsLadder G B (h + 3) c) (W : FanAboveThreeWeights c w g (h + 3)) (rows : FanAboveThreeFit c w h e C fanAboveThreeRowsCross) (hQ : ModesTour G B (c (!e) (h + 1)) (c e (h + 3)) Q) :
    C + fanAboveThreeAround c w h ≤ 1999 / 1000 * walkWeight w Q := by
  rw [← fanAboveThree_price_around (e := e) (show h ≤ h + 3 by omega) (show h ≤ h + 3 by omega)]
  refine fanAboveThree_compare H W (κ := true) (k := 1) (by omega) le_rfl e (fun a i hi => ?_) (fun _ => ⟨by simp, by omega, by omega⟩) (by simp [fanAboveLastPass]) ?_ hQ
  · simp [fanAboveRungsEnds, show i ≠ h + 3 by omega, show i ≠ h + 1 by omega]
  intro Z p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t
  have t' : FanAboveThreeTop p₀ p₁ p₂ q₀ q₁ q₂ n₁ n₂ n₃ 0 1 0 0 1 0 Z := by simpa [fanAboveRungsEnds] using t
  exact fanAboveThree_enough .cross (fanAboveThree_sizes W e) rows p₀ a₀ p₁ a₁ p₂ a₂ q₀ b₀ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t'

omit [DecidableEq V] in
/-- Tours from `q` to `p` are tours from `p` to `q`, read backwards. -/
theorem fanAboveThree_flip {p q : V} (h : ∀ Q, ModesTour G B p q Q → C ≤ 1999 / 1000 * walkWeight w Q) : ∀ Q, ModesTour G B q p Q → C ≤ 1999 / 1000 * walkWeight w Q := fun Q hQ => by
  rw [← looks_reverse w Q]; exact h _ (fanAboveRungs_back hQ)

end Price

/-! ## Legs of walks -/

section Legs

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K h x : ℕ} {c : Bool → ℕ → V} {p q r : V} {P P' : (Sym2 V → ℝ) → ℝ} {D D' : Bool → ℕ → Prop}

/-- **A leg**: a fixed walk from `p` to `q` of price `P w`, through the nodes `(a, j)` with `D a j`. -/
def FanAboveThreeLeg (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (p q : V) (P : (Sym2 V → ℝ) → ℝ) (D : Bool → ℕ → Prop) : Prop :=
  ∃ L, LooksWay G B p q L ∧ (∀ w, walkWeight w L = P w) ∧ ∀ a j, D a j → c a j ∈ L

theorem FanAboveThreeLeg.glue (h1 : FanAboveThreeLeg G B c p q P D) (h2 : FanAboveThreeLeg G B c q r P' D') : FanAboveThreeLeg G B c p r (fun w => P w + P' w) (fun a j => D a j ∨ D' a j) := by
  obtain ⟨L, a1, a2, a3⟩ := h1
  obtain ⟨M, b1, b2, b3⟩ := h2
  obtain ⟨N, c1, c2, c3⟩ := longRungs_glue a1 b1
  exact ⟨N, c1, fun w => by rw [c2, a2, b2], fun a j h => (c3 _).2 (h.imp (a3 a j) (b3 a j))⟩

theorem FanAboveThreeLeg.back (h : FanAboveThreeLeg G B c p q P D) : FanAboveThreeLeg G B c q p P D := by
  obtain ⟨L, a1, a2, a3⟩ := h
  exact ⟨L.reverse, ladders_reverse a1, fun w => by rw [looks_reverse, a2], fun a j h => List.mem_reverse.2 (a3 a j h)⟩

/-- Standing in a node. -/
theorem fanAboveThree_here (H : RungsLadder G B K c) (a : Bool) {j : ℕ} (hj : j ≤ K) : FanAboveThreeLeg G B c (c a j) (c a j) (fun _ => 0) (fun a' i => a' = a ∧ i = j) :=
  ⟨[c a j], ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact (H.mem _).2 ⟨a, j, hj, rfl⟩⟩, fun w => by simp [walkWeight], fun a' i hi => by
    obtain ⟨rfl, rfl⟩ := hi; simp⟩

/-- Over a rung. -/
theorem fanAboveThree_over (H : RungsLadder G B K c) (e : Bool) {j : ℕ} (hj : j ≤ K) : FanAboveThreeLeg G B c (c e j) (c (!e) j) (fun w => rungsRung c w j) (fun _ i => i = j) :=
  ⟨_, rungs_pair (H.rung e hj), fun w => by rw [rungs_pair_weight, rungs_rung w e j], fun a i hi => by
    subst hi
    rcases Bool.eq_or_eq_not a e with rfl | rfl <;> simp⟩

/-- Along a side link. -/
theorem fanAboveThree_up (H : RungsLadder G B K c) (a : Bool) {j : ℕ} (hj : j < K) : FanAboveThreeLeg G B c (c a j) (c a (j + 1)) (fun w => rungsSide c w a j) (fun a' i => a' = a ∧ (i = j ∨ i = j + 1)) :=
  ⟨_, rungs_pair (H.side a hj), fun w => by rw [rungs_pair_weight]; rfl, fun a' i hi => by
    obtain ⟨rfl, rfl | rfl⟩ := hi <;> simp⟩

/-- Around column `0`. -/
theorem fanAboveThree_turn (H : RungsLadder G B K c) (e : Bool) (hh : h ≤ K) : FanAboveThreeLeg G B c (c e h) (c (!e) h) (fun w => fanAboveThreeAround c w h) (fun _ i => i ≤ h) := by
  obtain ⟨L, a1, a2, a3⟩ := fanAboveRungs_turn H hh hh e
  refine ⟨L, a1, fun w => by rw [a3, fanAboveThree_around], fun a i hi => a2 _ ?_⟩
  rcases Bool.eq_or_eq_not a e with rfl | rfl
  exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, hi, rfl⟩]

/-- From `(b, x)` to column `h`. -/
theorem fanAboveThree_climb (H : RungsLadder G B K c) (hx : x ≤ h) (hh : h < K) (b e : Bool) :
    FanAboveThreeLeg G B c (c b x) (c (!e) h) (fun w => fanAboveLastPrice h c w b x e K - fanAboveThreeAround c w h) (fun _ _ => False) := by
  obtain ⟨L, a1, -, a3⟩ := fanAboveRungs_climb H hx hh b e
  refine ⟨L, a1, fun w => ?_, fun _ _ h => h.elim⟩
  have := fanAboveThree_around (c := c) (w := w) (h := h) (!e)
  rw [Bool.not_not] at this
  beta_reduce
  rw [← a3 w, ← this]; ring

end Legs

/-! ## Plans, step by step -/

section Go

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K i : ℕ} {c : Bool → ℕ → V} {p q r : V} {P P' P₁ P₂ T C : (Sym2 V → ℝ) → ℝ} {D D' S : Bool → ℕ → Prop} {Kn : (Sym2 V → ℝ) → Prop} {a : Bool}

/-- What the robot knows fixes the weights of all links at the nodes of `S`. -/
def FanAboveThreeDet (c : Bool → ℕ → V) (Kn : (Sym2 V → ℝ) → Prop) (S : Bool → ℕ → Prop) : Prop := ∀ a j, S a j → ∀ E, c a j ∈ E → ∀ w w', Kn w → Kn w' → w E = w' E

/-- What the robot knows fixes the number `P w`. -/
def FanAboveThreeSure (Kn : (Sym2 V → ℝ) → Prop) (P : (Sym2 V → ℝ) → ℝ) : Prop := ∀ w w', Kn w → Kn w' → P w = P w'

theorem FanAboveThreeSure.add (h : FanAboveThreeSure Kn P) (h' : FanAboveThreeSure Kn P') : FanAboveThreeSure Kn fun w => P w + P' w := fun w w' hw hw' => by
  change P w + P' w = P w' + P' w'
  rw [h w w' hw hw', h' w w' hw hw']

theorem FanAboveThreeSure.sub (h : FanAboveThreeSure Kn P) (h' : FanAboveThreeSure Kn P') (z z' : ℝ) : FanAboveThreeSure Kn fun w => z * P w - z' * P' w := fun w w' hw hw' => by
  change z * P w - z' * P' w = z * P w' - z' * P' w'
  rw [h w w' hw hw', h' w w' hw hw']

theorem FanAboveThreeDet.side (h : FanAboveThreeDet c Kn S) {a : Bool} {j : ℕ} (hS : S a j ∨ S a (j + 1)) : FanAboveThreeSure Kn fun w => rungsSide c w a j := fun w w' hw hw' => by
  rcases hS with hS | hS
  · exact h a j hS _ (Sym2.mem_mk_left _ _) w w' hw hw'
  · exact h a (j + 1) hS _ (Sym2.mem_mk_right _ _) w w' hw hw'

theorem FanAboveThreeDet.rung (h : FanAboveThreeDet c Kn S) (e : Bool) {j : ℕ} (hS : S e j ∨ S (!e) j) : FanAboveThreeSure Kn fun w => rungsRung c w j := by
  have key : ∀ a, S a j → FanAboveThreeSure Kn fun w => rungsRung c w j := fun a hS w w' hw hw' => by
    cases a
    · exact h false j hS _ (Sym2.mem_mk_left _ _) w w' hw hw'
    · exact h true j hS _ (Sym2.mem_mk_right _ _) w w' hw hw'
  exact hS.elim (key e) (key (!e))

/-- **A plan for the rest**: after a walk of price `C w` through the nodes of `S` the robot stands in `p`; it can go on to `q` through all other nodes, for `T w` in all. -/
def FanAboveThreeGo (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (T : (Sym2 V → ℝ) → ℝ) (q : V) (Kn : (Sym2 V → ℝ) → Prop) (S : Bool → ℕ → Prop) (C : (Sym2 V → ℝ) → ℝ) (p : V) : Prop :=
  FanAboveThreeDet c Kn S → FanAboveEndPlan G B Kn p q (fun v => ∃ a, ∃ j ≤ K, c a j = v ∧ ¬ S a j) fun w => T w - C w

theorem fanAboveThree_start (H : RungsLadder G B K c) (h : FanAboveThreeGo G B K c T q Kn (fun _ _ => False) (fun _ => 0) p) : FanAboveEndPlan G B Kn p q (· ∈ B) T :=
  (h fun _ _ h => h.elim).mono (fun _ => id) (fun v hv => by
    obtain ⟨a, j, hj, e⟩ := (H.mem v).1 hv
    exact ⟨a, j, hj, e, id⟩) fun w _ => by simp

/-- What is known may be used. -/
theorem fanAboveThree_know (h : FanAboveThreeDet c Kn S → FanAboveThreeGo G B K c T q Kn S C p) : FanAboveThreeGo G B K c T q Kn S C p := fun d => h d d

/-- One more leg. -/
theorem fanAboveThree_go (l : FanAboveThreeLeg G B c p r P D) (h : ∀ Kn', (∀ w, Kn' w → Kn w) → FanAboveThreeGo G B K c T q Kn' (fun a j => S a j ∨ D a j) (fun w => C w + P w) r) : FanAboveThreeGo G B K c T q Kn S C p := fun det => by
  obtain ⟨L, a1, a2, a3⟩ := l
  refine fanAboveEnd_after (U₁ := fun v => ∃ a, ∃ j ≤ K, c a j = v ∧ ¬ (S a j ∨ D a j)) a1 (fun ν => ?_) ?_
  · refine (h (fun w => Kn w ∧ ∀ e, (∃ x ∈ L, x ∈ e) → w e = ν e) (fun w hw => hw.1) ?_).mono (fun _ => id) (fun _ => id) fun w _ => by rw [a2]; linarith
    rintro a j (hS | hD) E hE w w' hw hw'
    · exact det a j hS E hE w w' hw.1 hw'.1
    · rw [hw.2 E ⟨_, a3 a j hD, hE⟩, hw'.2 E ⟨_, a3 a j hD, hE⟩]
  · rintro v ⟨a, j, hj, rfl, hS⟩
    by_cases hD : D a j
    · exact Or.inl (a3 a j hD)
    · exact Or.inr ⟨a, j, hj, rfl, fun h => h.elim hS hD⟩

/-- The last leg. -/
theorem fanAboveThree_done (l : FanAboveThreeLeg G B c p q P D) (cover : ∀ a, ∀ j ≤ K, S a j ∨ D a j) (le : ∀ w, Kn w → C w + P w ≤ T w) : FanAboveThreeGo G B K c T q Kn S C p := fun _ => by
  obtain ⟨L, a1, a2, a3⟩ := l
  refine fanAboveEnd_fixed a1 ?_ fun w hw => by rw [a2]; linarith [le w hw]
  rintro v ⟨a, j, hj, rfl, hS⟩
  exact a3 a j ((cover a j hj).resolve_left hS)

/-- A number the robot knows can be compared. -/
theorem FanAboveThreeSure.split (h : FanAboveThreeSure Kn P) (z : ℝ) : (∀ w, Kn w → P w ≤ z) ∨ ∀ w, Kn w → z ≤ P w := by
  by_cases e : ∃ w, Kn w ∧ P w ≤ z
  · obtain ⟨w, hw, e⟩ := e
    exact Or.inl fun w' hw' => by rw [h w' w hw' hw]; exact e
  · exact Or.inr fun w hw => (not_le.1 fun e' => e ⟨w, hw, e'⟩).le

/-- **The cheaper one of two legs.** -/
theorem FanAboveThreeLeg.min (h₁ : FanAboveThreeLeg G B c p (c a i) P₁ D) (h₂ : FanAboveThreeLeg G B c p (c a i) P₂ D') (s₁ : FanAboveThreeSure Kn P₁) (s₂ : FanAboveThreeSure Kn P₂) :
    ∃ P, FanAboveThreeLeg G B c p (c a i) P (fun a' j => a' = a ∧ j = i) ∧ FanAboveThreeSure Kn P ∧ ∀ w, Kn w → P w ≤ P₁ w ∧ P w ≤ P₂ w := by
  have weak : ∀ {P D}, FanAboveThreeLeg G B c p (c a i) P D → FanAboveThreeLeg G B c p (c a i) P (fun a' j => a' = a ∧ j = i) := by
    rintro P D ⟨L, a1, a2, -⟩
    refine ⟨L, a1, a2, ?_⟩
    rintro a' j ⟨rfl, rfl⟩
    exact List.mem_of_getLast? a1.last
  rcases (s₁.sub s₂ 1 1).split 0 with h | h
  · exact ⟨P₁, weak h₁, s₁, fun w hw => ⟨le_rfl, by linarith [h w hw]⟩⟩
  · exact ⟨P₂, weak h₂, s₂, fun w hw => ⟨by linarith [h w hw], le_rfl⟩⟩

/-- Every node of the columns up to `h + 3` has been seen. -/
theorem fanAboveThree_cover {h : ℕ} (e : Bool) (h0 : ∀ a, ∀ j ≤ h, D a j) (h1 : D e (h + 1)) (h1' : D (!e) (h + 1)) (h2 : D e (h + 2)) (h2' : D (!e) (h + 2)) (h3 : D e (h + 3)) (h3' : D (!e) (h + 3)) : ∀ a, ∀ j ≤ h + 3, D a j := fun a j hj => by
  have hj : j ≤ h ∨ j = h + 1 ∨ j = h + 2 ∨ j = h + 3 := by omega
  rcases hj with hj | rfl | rfl | rfl
  · exact h0 a j hj
  all_goals rcases Bool.eq_or_eq_not a e with rfl | rfl <;> assumption

/-- Every node of the first three columns has been seen. -/
theorem fanAboveThree_cover_short (e : Bool) (h0 : D e 0) (h0' : D (!e) 0) (h1 : D e 1) (h1' : D (!e) 1) (h2 : D e 2) (h2' : D (!e) 2) : ∀ a, ∀ j ≤ 2, D a j := fun a j hj => by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl <;> rcases Bool.eq_or_eq_not a e with rfl | rfl <;> assumption

end Go

/-! ## The plans for at least three gaps -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {h x : ℕ} {c : Bool → ℕ → V} {g : ℕ → Bool} {b e : Bool} {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → ℝ}

/-- `T w` is at least every number that is at most `1999/1000` times the price of every tour. -/
def FanAboveThreeGoal (G : SimpleGraph V) (B : Finset V) (Ok : (Sym2 V → ℝ) → Prop) (p q : V) (T : (Sym2 V → ℝ) → ℝ) : Prop :=
  ∀ w, Ok w → ∀ C, (∀ Q, ModesTour G B p q Q → C ≤ 1999 / 1000 * walkWeight w Q) → C ≤ T w

theorem fanAboveThree_two_pow (h : ℕ) : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h ∧ (2 : ℝ) ^ (h + 2) = 4 * 2 ^ h := ⟨by ring, by ring⟩

/-- **The legs in the last three gaps**: along the side `e` (`E`) and the side `!e` (`O`), over the rungs (`R`) from `e` to `!e`, and around column `0`; with a prime backwards. -/
structure FanAboveThreeLegs (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (h : ℕ) (e : Bool) : Prop where
  E0 : FanAboveThreeLeg G B c (c e h) (c e (h + 1)) (fun w => rungsSide c w e h) (fun a i => a = e ∧ (i = h ∨ i = h + 1))
  E0' : FanAboveThreeLeg G B c (c e (h + 1)) (c e h) (fun w => rungsSide c w e h) (fun a i => a = e ∧ (i = h ∨ i = h + 1))
  O0 : FanAboveThreeLeg G B c (c (!e) h) (c (!e) (h + 1)) (fun w => rungsSide c w (!e) h) (fun a i => a = !e ∧ (i = h ∨ i = h + 1))
  O0' : FanAboveThreeLeg G B c (c (!e) (h + 1)) (c (!e) h) (fun w => rungsSide c w (!e) h) (fun a i => a = !e ∧ (i = h ∨ i = h + 1))
  E1 : FanAboveThreeLeg G B c (c e (h + 1)) (c e (h + 2)) (fun w => rungsSide c w e (h + 1)) (fun a i => a = e ∧ (i = h + 1 ∨ i = h + 2))
  E1' : FanAboveThreeLeg G B c (c e (h + 2)) (c e (h + 1)) (fun w => rungsSide c w e (h + 1)) (fun a i => a = e ∧ (i = h + 1 ∨ i = h + 2))
  O1 : FanAboveThreeLeg G B c (c (!e) (h + 1)) (c (!e) (h + 2)) (fun w => rungsSide c w (!e) (h + 1)) (fun a i => a = !e ∧ (i = h + 1 ∨ i = h + 2))
  O1' : FanAboveThreeLeg G B c (c (!e) (h + 2)) (c (!e) (h + 1)) (fun w => rungsSide c w (!e) (h + 1)) (fun a i => a = !e ∧ (i = h + 1 ∨ i = h + 2))
  E2 : FanAboveThreeLeg G B c (c e (h + 2)) (c e (h + 3)) (fun w => rungsSide c w e (h + 2)) (fun a i => a = e ∧ (i = h + 2 ∨ i = h + 3))
  E2' : FanAboveThreeLeg G B c (c e (h + 3)) (c e (h + 2)) (fun w => rungsSide c w e (h + 2)) (fun a i => a = e ∧ (i = h + 2 ∨ i = h + 3))
  O2 : FanAboveThreeLeg G B c (c (!e) (h + 2)) (c (!e) (h + 3)) (fun w => rungsSide c w (!e) (h + 2)) (fun a i => a = !e ∧ (i = h + 2 ∨ i = h + 3))
  O2' : FanAboveThreeLeg G B c (c (!e) (h + 3)) (c (!e) (h + 2)) (fun w => rungsSide c w (!e) (h + 2)) (fun a i => a = !e ∧ (i = h + 2 ∨ i = h + 3))
  R1 : FanAboveThreeLeg G B c (c e (h + 1)) (c (!e) (h + 1)) (fun w => rungsRung c w (h + 1)) (fun _ i => i = h + 1)
  R1' : FanAboveThreeLeg G B c (c (!e) (h + 1)) (c e (h + 1)) (fun w => rungsRung c w (h + 1)) (fun _ i => i = h + 1)
  R2 : FanAboveThreeLeg G B c (c e (h + 2)) (c (!e) (h + 2)) (fun w => rungsRung c w (h + 2)) (fun _ i => i = h + 2)
  R2' : FanAboveThreeLeg G B c (c (!e) (h + 2)) (c e (h + 2)) (fun w => rungsRung c w (h + 2)) (fun _ i => i = h + 2)
  R3 : FanAboveThreeLeg G B c (c e (h + 3)) (c (!e) (h + 3)) (fun w => rungsRung c w (h + 3)) (fun _ i => i = h + 3)
  R3' : FanAboveThreeLeg G B c (c (!e) (h + 3)) (c e (h + 3)) (fun w => rungsRung c w (h + 3)) (fun _ i => i = h + 3)
  turn : FanAboveThreeLeg G B c (c e h) (c (!e) h) (fun w => fanAboveThreeAround c w h) (fun _ i => i ≤ h)
  turn' : FanAboveThreeLeg G B c (c (!e) h) (c e h) (fun w => fanAboveThreeAround c w h) (fun _ i => i ≤ h)

omit [DecidableEq V] in
theorem fanAboveThree_legs (H : RungsLadder G B (h + 3) c) (e : Bool) : FanAboveThreeLegs G B c h e :=
  ⟨fanAboveThree_up H e (by omega), (fanAboveThree_up H e (by omega)).back, fanAboveThree_up H (!e) (by omega), (fanAboveThree_up H (!e) (by omega)).back,
    fanAboveThree_up H e (by omega), (fanAboveThree_up H e (by omega)).back, fanAboveThree_up H (!e) (by omega), (fanAboveThree_up H (!e) (by omega)).back,
    fanAboveThree_up H e (by omega), (fanAboveThree_up H e (by omega)).back, fanAboveThree_up H (!e) (by omega), (fanAboveThree_up H (!e) (by omega)).back,
    fanAboveThree_over H e (by omega), (fanAboveThree_over H e (by omega)).back, fanAboveThree_over H e (by omega), (fanAboveThree_over H e (by omega)).back,
    fanAboveThree_over H e (by omega), (fanAboveThree_over H e (by omega)).back, fanAboveThree_turn H e (by omega), (fanAboveThree_turn H e (by omega)).back⟩

/-- **The robot climbs the side of `t`**: the middle long link is on the other side, and one more. -/
theorem fanAboveThree_plan_own (H : RungsLadder G B (h + 3) c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g (h + 3)) (hx : x ≤ h) (g1 : g (h + 1) = !e) (g2 : g h = !e ∨ g (h + 2) = !e)
    (hT : FanAboveThreeGoal G B Ok (c b x) (c e (h + 3)) T) : FanAboveEndPlan G B Ok (c b x) (c e (h + 3)) (· ∈ B) T := by
  have M := fanAboveThree_legs H e
  have climb := fanAboveThree_climb H hx (show h < h + 3 by omega) b (!e)
  rw [Bool.not_not] at climb
  have long : ∀ {a : Bool}, ∀ w, Ok w → (g h = a → 2 ^ h ≤ rungsSide c w a h) ∧ (g (h + 1) = a → 2 * 2 ^ h ≤ rungsSide c w a (h + 1)) ∧ (g (h + 2) = a → 4 * 2 ^ h ≤ rungsSide c w a (h + 2)) := fun w hw => by
    have k0 := (W w hw).long h (by omega)
    have k1 := (W w hw).long (h + 1) (by omega)
    have k2 := (W w hw).long (h + 2) (by omega)
    rw [(fanAboveThree_two_pow h).1] at k1
    rw [(fanAboveThree_two_pow h).2] at k2
    exact ⟨fun e => e ▸ k0, fun e => e ▸ k1, fun e => e ▸ k2⟩
  refine fanAboveThree_start H (fanAboveThree_go (climb.glue M.E0) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases (d₁.side (a := e) (j := h + 1) (by simp)).split (11 / 5 * 2 ^ h) with D | D
  · refine fanAboveThree_go ((((((M.E1.glue M.E1').glue M.E0').glue M.turn).glue M.O0).glue M.O1).glue M.O2) fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₂) ((((M.O2'.glue M.O1').glue M.R1').glue M.E1).glue M.E2) ((M.O2'.glue M.R2').glue M.E2) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp))
    obtain ⟨P', p1', p2', p3'⟩ := FanAboveThreeLeg.min (Kn := K₂) p1 M.R3' p2 (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp))
    refine fanAboveThree_done (p1') (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w hw)) _ fun Q hQ => ?_
    have ok := s₁ w (s₂ w hw)
    obtain ⟨q1, q2⟩ := p3 w hw
    obtain ⟨q3, q4⟩ := p3' w hw
    have := fanAboveThree_price_own H (W w ok) hx (fanAboveThree_leaf_own_on (t := P' w) (fanAboveThree_sizes (W w ok) e) (((long w ok).2.1) g1) (g2.imp (long w ok).1 (long w ok).2.2) (D w (s₂ w hw)) (by linarith) (by linarith) q4) hQ
    linarith
  · refine fanAboveThree_go ((((M.E0'.glue M.turn).glue M.O0).glue M.O1).glue M.O2) fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₂) (((M.O2'.glue M.O1').glue M.R1').glue M.E1) (M.O2'.glue M.R2') (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp))
    refine fanAboveThree_done (p1.glue M.E2) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w hw)) _ fun Q hQ => ?_
    have ok := s₁ w (s₂ w hw)
    obtain ⟨q1, q2⟩ := p3 w hw
    have := fanAboveThree_price_own H (W w ok) hx (fanAboveThree_leaf_own_turn (t := P w) (fanAboveThree_sizes (W w ok) e) (((long w ok).2.1) g1) (g2.imp (long w ok).1 (long w ok).2.2) (D w (s₂ w hw)) (by linarith) (by linarith)) hQ
    linarith

/-- **The robot climbs the other side**: the middle long link is on the side of `t`, or it is the only one on the other side. -/
theorem fanAboveThree_plan_far (H : RungsLadder G B (h + 3) c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g (h + 3)) (hx : x ≤ h) (gs : g (h + 1) = !e → g h = e ∧ g (h + 2) = e)
    (hT : FanAboveThreeGoal G B Ok (c b x) (c e (h + 3)) T) : FanAboveEndPlan G B Ok (c b x) (c e (h + 3)) (· ∈ B) T := by
  have M := fanAboveThree_legs H e
  have climb := fanAboveThree_climb H hx (show h < h + 3 by omega) b e
  have long : ∀ {a : Bool}, ∀ w, Ok w → (g h = a → 2 ^ h ≤ rungsSide c w a h) ∧ (g (h + 1) = a → 2 * 2 ^ h ≤ rungsSide c w a (h + 1)) ∧ (g (h + 2) = a → 4 * 2 ^ h ≤ rungsSide c w a (h + 2)) := fun w hw => by
    have k0 := (W w hw).long h (by omega)
    have k1 := (W w hw).long (h + 1) (by omega)
    have k2 := (W w hw).long (h + 2) (by omega)
    rw [(fanAboveThree_two_pow h).1] at k1
    rw [(fanAboveThree_two_pow h).2] at k2
    exact ⟨fun e => e ▸ k0, fun e => e ▸ k1, fun e => e ▸ k2⟩
  refine fanAboveThree_start H (fanAboveThree_go (climb.glue M.O0) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  have choice : (∀ w, K₁ w → FanAboveThreeFit c w h e (rungsSide c w e h + rungsSide c w e (h + 1) + rungsSide c w e (h + 2) + 2 * rungsSide c w (!e) h + 2 * rungsSide c w (!e) (h + 1) + 2 * rungsSide c w (!e) (h + 2)) fanAboveThreeRowsFar) ∨ (g (h + 1) = e ∧ ∀ w, K₁ w → 4 * 2 ^ h ≤ 1 * rungsSide c w (!e) (h + 1) - 1 / 4 * rungsRung c w (h + 1)) ∨ (g (h + 1) = !e ∧ ∀ w, K₁ w → 37 / 10 * 2 ^ h ≤ 1 * rungsSide c w (!e) (h + 1) - 1 / 4 * rungsRung c w (h + 1)) := by
    rcases Bool.eq_or_eq_not (g (h + 1)) e with g1 | g1
    · rcases ((d₁.side (a := !e) (j := h + 1) (by simp)).sub (d₁.rung e (j := h + 1) (by simp)) 1 (1 / 4)).split (4 * 2 ^ h) with D | D
      · exact Or.inl fun w hw => fanAboveThree_leaf_far_on' (fanAboveThree_sizes (W w (s₁ w hw)) e) ((long w (s₁ w hw)).2.1 g1) (by linarith [D w hw])
      · exact Or.inr (Or.inl ⟨g1, D⟩)
    · obtain ⟨g0, g2⟩ := gs g1
      rcases ((d₁.side (a := !e) (j := h + 1) (by simp)).sub (d₁.rung e (j := h + 1) (by simp)) 1 (1 / 4)).split (37 / 10 * 2 ^ h) with D | D
      · exact Or.inl fun w hw => fanAboveThree_leaf_far_on (fanAboveThree_sizes (W w (s₁ w hw)) e) ((long w (s₁ w hw)).1 g0) ((long w (s₁ w hw)).2.1 g1) ((long w (s₁ w hw)).2.2 g2) (by linarith [D w hw])
      · exact Or.inr (Or.inr ⟨g1, D⟩)
  rcases choice with fit | ⟨g1, D⟩ | ⟨g1, D⟩
  · refine fanAboveThree_done ((((((((M.O1.glue M.O2).glue M.O2').glue M.O1').glue M.O0').glue M.turn').glue M.E0).glue M.E1).glue M.E2) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w hw) _ fun Q hQ => ?_
    have ok := s₁ w hw
    have := fanAboveThree_price_far H (W w ok) hx (fit w hw) hQ
    linarith
  · refine fanAboveThree_go ((M.O0'.glue M.turn').glue M.E0) fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    rcases ((d₂.side (a := e) (j := h + 1) (by simp)).sub (d₂.rung e (j := h + 1) (by simp)) 1 1).split (2 ^ h) with D' | D'
    · refine fanAboveThree_go (M.E1) fun K₃ s₃ => fanAboveThree_know fun d₃ => ?_
      obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₃) ((M.E1'.glue M.R1).glue M.O1) (M.R2) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₃ (by simp) | exact FanAboveThreeDet.rung d₃ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₃ (by simp) | exact FanAboveThreeDet.rung d₃ e (by simp))
      refine fanAboveThree_go (p1.glue M.O2) fun K₄ s₄ => fanAboveThree_know fun d₄ => ?_
      obtain ⟨P₂, p1₂, p2₂, p3₂⟩ := FanAboveThreeLeg.min (Kn := K₄) ((((M.O2'.glue M.O1').glue M.R1').glue M.E1).glue M.E2) ((M.O2'.glue M.R2').glue M.E2) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₄ (by simp) | exact FanAboveThreeDet.rung d₄ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₄ (by simp) | exact FanAboveThreeDet.rung d₄ e (by simp))
      obtain ⟨P', p1', p2', p3'⟩ := FanAboveThreeLeg.min (Kn := K₄) p1₂ M.R3' p2₂ (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₄ (by simp) | exact FanAboveThreeDet.rung d₄ e (by simp))
      refine fanAboveThree_done (p1') (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w (s₃ w (s₄ w hw)))) _ fun Q hQ => ?_
      have ok := s₁ w (s₂ w (s₃ w (s₄ w hw)))
      obtain ⟨q1, q2⟩ := p3 w (s₄ w hw)
      obtain ⟨q5, q6⟩ := p3₂ w hw
      obtain ⟨q3, q4⟩ := p3' w hw
      have := fanAboveThree_price_far H (W w ok) hx (fanAboveThree_leaf_far_turn' (t := P w) (t' := P' w) (fanAboveThree_sizes (W w ok) e) ((long w ok).2.1 g1) (by linarith [D w (s₂ w (s₃ w (s₄ w hw)))]) (by linarith [D' w (s₃ w (s₄ w hw))]) (by linarith) (by linarith) (by linarith) (by linarith) q4) hQ
      linarith
    · refine fanAboveThree_go ((M.R1.glue M.O1).glue M.O2) fun K₃ s₃ => fanAboveThree_know fun d₃ => ?_
      obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₃) (((M.O2'.glue M.O1').glue M.R1').glue M.E1) (M.O2'.glue M.R2') (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₃ (by simp) | exact FanAboveThreeDet.rung d₃ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₃ (by simp) | exact FanAboveThreeDet.rung d₃ e (by simp))
      refine fanAboveThree_done (p1.glue M.E2) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w (s₃ w hw))) _ fun Q hQ => ?_
      have ok := s₁ w (s₂ w (s₃ w hw))
      obtain ⟨q1, q2⟩ := p3 w hw
      have := fanAboveThree_price_far H (W w ok) hx (fanAboveThree_leaf_far_over (t := P w) (fanAboveThree_sizes (W w ok) e) (by linarith [D w (s₂ w (s₃ w hw))]) (by linarith [D' w (s₃ w hw)]) (by linarith) (by linarith)) hQ
      linarith
  · obtain ⟨g0, g2⟩ := gs g1
    refine fanAboveThree_go ((M.O0'.glue M.turn').glue M.E0) fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    refine fanAboveThree_go (M.E1) fun K₃ s₃ => fanAboveThree_know fun d₃ => ?_
    obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₃) ((M.E1'.glue M.R1).glue M.O1) (M.R2) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₃ (by simp) | exact FanAboveThreeDet.rung d₃ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₃ (by simp) | exact FanAboveThreeDet.rung d₃ e (by simp))
    refine fanAboveThree_go (p1.glue M.O2) fun K₄ s₄ => fanAboveThree_know fun d₄ => ?_
    obtain ⟨P₂, p1₂, p2₂, p3₂⟩ := FanAboveThreeLeg.min (Kn := K₄) ((((M.O2'.glue M.O1').glue M.R1').glue M.E1).glue M.E2) ((M.O2'.glue M.R2').glue M.E2) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₄ (by simp) | exact FanAboveThreeDet.rung d₄ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₄ (by simp) | exact FanAboveThreeDet.rung d₄ e (by simp))
    obtain ⟨P', p1', p2', p3'⟩ := FanAboveThreeLeg.min (Kn := K₄) p1₂ M.R3' p2₂ (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₄ (by simp) | exact FanAboveThreeDet.rung d₄ e (by simp))
    refine fanAboveThree_done (p1') (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w (s₃ w (s₄ w hw)))) _ fun Q hQ => ?_
    have ok := s₁ w (s₂ w (s₃ w (s₄ w hw)))
    obtain ⟨q1, q2⟩ := p3 w (s₄ w hw)
    obtain ⟨q5, q6⟩ := p3₂ w hw
    obtain ⟨q3, q4⟩ := p3' w hw
    have := fanAboveThree_price_far H (W w ok) hx (fanAboveThree_leaf_far_turn (t := P w) (t' := P' w) (fanAboveThree_sizes (W w ok) e) ((long w ok).1 g0) ((long w ok).2.2 g2) (by linarith [D w (s₂ w (s₃ w (s₄ w hw)))]) (by linarith) (by linarith) (by linarith) (by linarith) q4) hQ
    linarith

/-- `s = (e, h + 1)`, `t = (e, h + 3)`. -/
theorem fanAboveThree_plan_one (H : RungsLadder G B (h + 3) c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g (h + 3))
    (hT : FanAboveThreeGoal G B Ok (c e (h + 1)) (c e (h + 3)) T) : FanAboveEndPlan G B Ok (c e (h + 1)) (c e (h + 3)) (· ∈ B) T := by
  have M := fanAboveThree_legs H e
  refine fanAboveThree_start H (fanAboveThree_go (fanAboveThree_here H e (show h + 1 ≤ h + 3 by omega)) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases (d₁.side (a := e) (j := h + 1) (by simp)).split (13 / 10 * 2 ^ h) with D | D
  · refine fanAboveThree_go ((((((M.E1.glue M.E1').glue M.E0').glue M.turn).glue M.O0).glue M.O1).glue M.O2) fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₂) ((((M.O2'.glue M.O1').glue M.R1').glue M.E1).glue M.E2) M.R3' (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp))
    refine fanAboveThree_done (p1) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w hw)) _ fun Q hQ => ?_
    have ok := s₁ w (s₂ w hw)
    obtain ⟨q1, q2⟩ := p3 w hw
    have := fanAboveThree_price_one H (W w ok) (fanAboveThree_leaf_one_on (t := P w) (fanAboveThree_sizes (W w ok) e) (D w (s₂ w hw)) (by linarith) q2) hQ
    linarith
  · refine fanAboveThree_go ((((M.E0'.glue M.turn).glue M.O0).glue M.O1).glue M.O2) fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₂) (((M.O2'.glue M.O1').glue M.R1').glue M.E1) (M.O2'.glue M.R2') (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp))
    refine fanAboveThree_done (p1.glue M.E2) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w hw)) _ fun Q hQ => ?_
    have ok := s₁ w (s₂ w hw)
    obtain ⟨q1, q2⟩ := p3 w hw
    have := fanAboveThree_price_one H (W w ok) (fanAboveThree_leaf_one_turn (t := P w) (fanAboveThree_sizes (W w ok) e) (D w (s₂ w hw)) (by linarith) (by linarith)) hQ
    linarith

/-- `s = (e, h + 2)`, `t = (e, h + 3)`. -/
theorem fanAboveThree_plan_two (H : RungsLadder G B (h + 3) c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g (h + 3))
    (hT : FanAboveThreeGoal G B Ok (c e (h + 2)) (c e (h + 3)) T) : FanAboveEndPlan G B Ok (c e (h + 2)) (c e (h + 3)) (· ∈ B) T := by
  have M := fanAboveThree_legs H e
  refine fanAboveThree_start H (fanAboveThree_go (((((M.E1'.glue M.E0').glue M.turn).glue M.O0).glue M.O1).glue M.O2) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₁) ((((M.O2'.glue M.O1').glue M.R1').glue M.E1).glue M.E2) (M.R3') (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₁ (by simp) | exact FanAboveThreeDet.rung d₁ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₁ (by simp) | exact FanAboveThreeDet.rung d₁ e (by simp))
  refine fanAboveThree_done (p1) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w hw) _ fun Q hQ => ?_
  have ok := s₁ w hw
  obtain ⟨q1, q2⟩ := p3 w hw
  have := fanAboveThree_price_two H (W w ok) (fanAboveThree_leaf_two (t := P w) (fanAboveThree_sizes (W w ok) e) (by linarith) q2) hQ
  linarith

/-- `s = (!e, h + 1)`, `t = (e, h + 3)`. -/
theorem fanAboveThree_plan_cross (H : RungsLadder G B (h + 3) c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g (h + 3))
    (hT : FanAboveThreeGoal G B Ok (c (!e) (h + 1)) (c e (h + 3)) T) : FanAboveEndPlan G B Ok (c (!e) (h + 1)) (c e (h + 3)) (· ∈ B) T := by
  have M := fanAboveThree_legs H e
  refine fanAboveThree_start H (fanAboveThree_go (fanAboveThree_here H (!e) (show h + 1 ≤ h + 3 by omega)) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases (d₁.side (a := !e) (j := h + 1) (by simp)).split (26 / 5 * 2 ^ h) with D | D
  · refine fanAboveThree_done ((((((((M.O1.glue M.O2).glue M.O2').glue M.O1').glue M.O0').glue M.turn').glue M.E0).glue M.E1).glue M.E2) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w hw) _ fun Q hQ => ?_
    have ok := s₁ w hw
    have := fanAboveThree_price_cross H (W w ok) (fanAboveThree_leaf_cross_on (fanAboveThree_sizes (W w ok) e) (D w hw)) hQ
    linarith
  · refine fanAboveThree_go (((((M.O0'.glue M.turn').glue M.E0).glue M.E1).glue M.R2).glue M.O2) fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₂) ((((M.O2'.glue M.O1').glue M.R1').glue M.E1).glue M.E2) ((M.O2'.glue M.R2').glue M.E2) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp))
    obtain ⟨P', p1', p2', p3'⟩ := FanAboveThreeLeg.min (Kn := K₂) p1 M.R3' p2 (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp))
    refine fanAboveThree_done (p1') (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w hw)) _ fun Q hQ => ?_
    have ok := s₁ w (s₂ w hw)
    obtain ⟨q1, q2⟩ := p3 w hw
    obtain ⟨q3, q4⟩ := p3' w hw
    have := fanAboveThree_price_cross H (W w ok) (fanAboveThree_leaf_cross_turn (t := P' w) (fanAboveThree_sizes (W w ok) e) (D w (s₂ w hw)) (by linarith) (by linarith) q4) hQ
    linarith

/-- From the last column to a node before the last three gaps. -/
theorem fanAboveThree_plan_low_back (H : RungsLadder G B (h + 3) c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g (h + 3)) (hx : x ≤ h)
    (hT : FanAboveThreeGoal G B Ok (c e (h + 3)) (c b x) T) : FanAboveEndPlan G B Ok (c e (h + 3)) (c b x) (· ∈ B) T := by
  have M := fanAboveThree_legs H e
  have climb' := fanAboveThree_climb H hx (show h < h + 3 by omega) b (!e)
  rw [Bool.not_not] at climb'
  have climb := fanAboveThree_climb H hx (show h < h + 3 by omega) b e
  refine fanAboveThree_start H (fanAboveThree_go (fanAboveThree_here H e (show h + 3 ≤ h + 3 by omega)) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases ((d₁.side (a := e) (j := h + 2) (by simp)).sub (d₁.rung e (j := h + 3) (by simp)) 1 (1 / 2)).split (4 * 2 ^ h) with D | D
  · refine fanAboveThree_done ((((((((((M.E2'.glue M.E1').glue M.E0').glue M.turn).glue M.O0).glue M.O1).glue M.O2).glue M.O2').glue M.O1').glue M.O0').glue climb.back) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w hw
    have := fanAboveThree_price_far H (W w ok) hx (fanAboveThree_leaf_low_down (fanAboveThree_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith
  · refine fanAboveThree_done (((((((((M.R3.glue M.O2').glue M.O1').glue M.O0').glue M.turn').glue M.E0).glue M.E1).glue M.E1').glue M.E0').glue climb'.back) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w hw
    have := fanAboveThree_price_own H (W w ok) hx (fanAboveThree_leaf_low_up (fanAboveThree_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith

/-- From the last column to `(e, h + 1)`. -/
theorem fanAboveThree_plan_one_back (H : RungsLadder G B (h + 3) c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g (h + 3))
    (hT : FanAboveThreeGoal G B Ok (c e (h + 3)) (c e (h + 1)) T) : FanAboveEndPlan G B Ok (c e (h + 3)) (c e (h + 1)) (· ∈ B) T := by
  have M := fanAboveThree_legs H e
  refine fanAboveThree_start H (fanAboveThree_go (fanAboveThree_here H e (show h + 3 ≤ h + 3 by omega)) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases ((d₁.side (a := e) (j := h + 2) (by simp)).sub (d₁.rung e (j := h + 3) (by simp)) 1 (1 / 2)).split (4 * 2 ^ h) with D | D
  · refine fanAboveThree_go (M.E2') fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    rcases ((d₂.side (a := e) (j := h + 1) (by simp)).sub (d₂.rung e (j := h + 2) (by simp)) 1 (1 / 2)).split 0 with D' | D'
    · refine fanAboveThree_go (((((M.E1'.glue M.E0').glue M.turn).glue M.O0).glue M.O1).glue M.O2) fun K₃ s₃ => fanAboveThree_know fun d₃ => ?_
      obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₃) ((M.O2'.glue M.O1').glue M.R1') ((M.O2'.glue M.R2').glue M.E1') (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₃ (by simp) | exact FanAboveThreeDet.rung d₃ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₃ (by simp) | exact FanAboveThreeDet.rung d₃ e (by simp))
      refine fanAboveThree_done (p1) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w (s₃ w hw))) _ (fanAboveThree_flip fun Q hQ => ?_)
      have ok := s₁ w (s₂ w (s₃ w hw))
      obtain ⟨q1, q2⟩ := p3 w hw
      have := fanAboveThree_price_one H (W w ok) (fanAboveThree_leaf_one_down (t := P w) (fanAboveThree_sizes (W w ok) e) (by linarith [D w (s₂ w (s₃ w hw))]) (by linarith [D' w (s₃ w hw)]) (by linarith) (by linarith)) hQ
      linarith
    · refine fanAboveThree_done ((((((M.R2.glue M.O2).glue M.O2').glue M.O1').glue M.O0').glue M.turn').glue M.E0) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w hw)) _ (fanAboveThree_flip fun Q hQ => ?_)
      have ok := s₁ w (s₂ w hw)
      have := fanAboveThree_price_one H (W w ok) (fanAboveThree_leaf_one_over (fanAboveThree_sizes (W w ok) e) (by linarith [D w (s₂ w hw)]) (by linarith [D' w hw])) hQ
      linarith
  · refine fanAboveThree_done (((((((M.R3.glue M.O2').glue M.O1').glue M.O0').glue M.turn').glue M.E0).glue M.E1).glue M.E1') (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w hw
    have := fanAboveThree_price_one H (W w ok) (fanAboveThree_leaf_one_up (fanAboveThree_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith

/-- From the last column to `(e, h + 2)`. -/
theorem fanAboveThree_plan_two_back (H : RungsLadder G B (h + 3) c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g (h + 3))
    (hT : FanAboveThreeGoal G B Ok (c e (h + 3)) (c e (h + 2)) T) : FanAboveEndPlan G B Ok (c e (h + 3)) (c e (h + 2)) (· ∈ B) T := by
  have M := fanAboveThree_legs H e
  refine fanAboveThree_start H (fanAboveThree_go (fanAboveThree_here H e (show h + 3 ≤ h + 3 by omega)) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases ((d₁.side (a := e) (j := h + 2) (by simp)).sub (d₁.rung e (j := h + 3) (by simp)) 1 (1 / 2)).split (4 * 2 ^ h) with D | D
  · refine fanAboveThree_go ((((((M.E2'.glue M.E1').glue M.E0').glue M.turn).glue M.O0).glue M.O1).glue M.O2) fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₂) (((M.O2'.glue M.O1').glue M.R1').glue M.E1) (M.O2'.glue M.R2') (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp))
    refine fanAboveThree_done (p1) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w hw)) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w (s₂ w hw)
    obtain ⟨q1, q2⟩ := p3 w hw
    have := fanAboveThree_price_two H (W w ok) (fanAboveThree_leaf_two_down (t := P w) (fanAboveThree_sizes (W w ok) e) (by linarith [D w (s₂ w hw)]) (by linarith) (by linarith)) hQ
    linarith
  · refine fanAboveThree_done ((((((M.R3.glue M.O2').glue M.O1').glue M.O0').glue M.turn').glue M.E0).glue M.E1) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w hw
    have := fanAboveThree_price_two H (W w ok) (fanAboveThree_leaf_two_up (fanAboveThree_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith

/-- From the last column to `(!e, h + 1)`. -/
theorem fanAboveThree_plan_cross_back (H : RungsLadder G B (h + 3) c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g (h + 3))
    (hT : FanAboveThreeGoal G B Ok (c e (h + 3)) (c (!e) (h + 1)) T) : FanAboveEndPlan G B Ok (c e (h + 3)) (c (!e) (h + 1)) (· ∈ B) T := by
  have M := fanAboveThree_legs H e
  refine fanAboveThree_start H (fanAboveThree_go (fanAboveThree_here H e (show h + 3 ≤ h + 3 by omega)) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases ((d₁.side (a := e) (j := h + 2) (by simp)).sub (d₁.rung e (j := h + 3) (by simp)) 1 (1 / 2)).split (4 * 2 ^ h) with D | D
  · refine fanAboveThree_done ((((((((M.E2'.glue M.E1').glue M.E0').glue M.turn).glue M.O0).glue M.O1).glue M.O2).glue M.O2').glue M.O1') (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w hw
    have := fanAboveThree_price_cross H (W w ok) (fanAboveThree_leaf_cross_down (fanAboveThree_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith
  · refine fanAboveThree_go ((((((M.R3.glue M.O2').glue M.O1').glue M.O0').glue M.turn').glue M.E0).glue M.E1) fun K₂ s₂ => fanAboveThree_know fun d₂ => ?_
    obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₂) (M.E1'.glue M.R1) (M.R2.glue M.O1') (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₂ (by simp) | exact FanAboveThreeDet.rung d₂ e (by simp))
    refine fanAboveThree_done (p1) (by refine fanAboveThree_cover e ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp [*]) fun w hw => hT w (s₁ w (s₂ w hw)) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w (s₂ w hw)
    obtain ⟨q1, q2⟩ := p3 w hw
    have := fanAboveThree_price_cross H (W w ok) (fanAboveThree_leaf_cross_up (t := P w) (fanAboveThree_sizes (W w ok) e) (by linarith [D w (s₂ w hw)]) (by linarith) (by linarith)) hQ
    linarith

end Plans

/-! ## Two gaps: the whole ladder -/

section Whole

variable {l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ X t : ℝ}

/-- **What a tour does in a ladder with two gaps**: as `FanAboveThreeTop`, without the first gap; `n₁` belongs to rung `0`. -/
structure FanAboveThreeWhole (p₁ p₂ q₁ q₂ n₁ n₂ n₃ σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : ℕ) : Prop where
  e1 : (n₁ + p₁ + σ₁) % 2 = 0
  o1 : (n₁ + q₁ + τ₁) % 2 = 0
  e2 : (n₂ + p₁ + p₂ + σ₂) % 2 = 0
  o2 : (n₂ + q₁ + q₂ + τ₂) % 2 = 0
  e3 : (n₃ + p₂ + σ₃) % 2 = 0
  o3 : (n₃ + q₂ + τ₃) % 2 = 0
  used₁ : ¬ (p₁ = 0 ∧ q₁ = 0)
  used₂ : ¬ (p₂ = 0 ∧ q₂ = 0)
  join₂ : p₂ = 0 ∨ q₂ = 0 → n₃ ≠ 0
  join₁ : p₁ = 0 ∨ q₁ = 0 → n₂ ≠ 0 ∨ (p₂ ≠ 0 ∧ q₂ ≠ 0 ∧ n₃ ≠ 0)
  first : n₁ ≠ 0 ∨ (p₁ ≠ 0 ∧ q₁ ≠ 0 ∧ (n₂ ≠ 0 ∨ (p₂ ≠ 0 ∧ q₂ ≠ 0 ∧ n₃ ≠ 0)))

/-- `s` and `t` in the columns `0` and `2` of one side: the 13 passages that matter. -/
def fanAboveThreeRowsNear : List (List ℕ × ℕ) :=
  [([0, 0, 0, 0, 1, 1, 1, 2, 1], 0), ([0, 0, 1, 0, 1, 0, 1, 1, 2], 0), ([0, 0, 1, 0, 1, 2, 1, 1, 0], 0), ([0, 0, 2, 0, 1, 1, 1, 0, 1], 0), ([0, 1, 0, 0, 0, 1, 2, 1, 1], 0), ([0, 1, 0, 0, 2, 1, 0, 1, 1], 0), ([0, 2, 0, 0, 1, 1, 1, 0, 1], 0), ([0, 1, 1, 0, 0, 0, 2, 2, 2], 0), ([0, 1, 1, 0, 0, 2, 2, 2, 0], 0), ([0, 1, 1, 0, 2, 0, 0, 2, 2], 0), ([0, 1, 1, 0, 2, 0, 2, 0, 2], 0), ([0, 1, 1, 0, 2, 2, 0, 2, 0], 0), ([0, 1, 1, 0, 2, 2, 2, 0, 0], 0)]

/-- `s` and `t` in the columns `0` and `2`, on different sides: the 14 passages that matter. -/
def fanAboveThreeRowsOver : List (List ℕ × ℕ) :=
  [([0, 1, 0, 0, 0, 1, 1, 1, 1], 0), ([0, 0, 0, 0, 1, 1, 2, 2, 1], 0), ([0, 0, 1, 0, 1, 0, 2, 1, 2], 0), ([0, 0, 1, 0, 1, 2, 2, 1, 0], 0), ([0, 0, 2, 0, 1, 1, 2, 0, 1], 0), ([0, 1, 1, 0, 0, 0, 1, 2, 2], 0), ([0, 1, 1, 0, 0, 2, 1, 2, 0], 0), ([0, 1, 1, 0, 2, 0, 1, 0, 2], 0), ([0, 1, 1, 0, 2, 2, 1, 0, 0], 0), ([0, 2, 0, 0, 1, 1, 0, 2, 1], 0), ([0, 2, 0, 0, 1, 1, 2, 0, 1], 0), ([0, 2, 1, 0, 1, 0, 0, 1, 2], 0), ([0, 2, 1, 0, 1, 2, 0, 1, 0], 0), ([0, 2, 2, 0, 1, 1, 0, 0, 1], 0)]

/-- `s` and `t` in the columns `1` and `2` of one side: the 14 passages that matter. -/
def fanAboveThreeRowsNext : List (List ℕ × ℕ) :=
  [([0, 1, 0, 0, 1, 1, 1, 0, 1], 0), ([0, 0, 0, 0, 2, 1, 2, 1, 1], 0), ([0, 1, 1, 0, 1, 0, 1, 1, 2], 0), ([0, 1, 1, 0, 1, 2, 1, 1, 0], 0), ([0, 2, 0, 0, 0, 1, 2, 1, 1], 0), ([0, 2, 0, 0, 2, 1, 0, 1, 1], 0), ([0, 0, 1, 0, 2, 0, 2, 2, 2], 0), ([0, 0, 1, 0, 2, 2, 2, 2, 0], 0), ([0, 2, 1, 0, 0, 0, 2, 2, 2], 0), ([0, 2, 1, 0, 0, 2, 2, 2, 0], 0), ([0, 2, 1, 0, 2, 0, 0, 2, 2], 0), ([0, 2, 1, 0, 2, 0, 2, 0, 2], 0), ([0, 2, 1, 0, 2, 2, 0, 2, 0], 0), ([0, 2, 1, 0, 2, 2, 2, 0, 0], 0)]

/-- **The three places of `s` and `t`** in a ladder with two gaps: the patterns that matter, and the ends of the tour. -/
inductive FanAboveThreeWholeCase : List (List ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | near : FanAboveThreeWholeCase fanAboveThreeRowsNear 1 0 0 0 1 0
  | over : FanAboveThreeWholeCase fanAboveThreeRowsOver 0 1 0 0 1 0
  | next : FanAboveThreeWholeCase fanAboveThreeRowsNext 0 0 1 0 1 0

variable {rows : List (List ℕ × ℕ)} {σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : ℕ}

set_option maxHeartbeats 2000000 in
/-- **A few patterns are enough**, for two gaps. -/
theorem fanAboveThree_whole (hc : FanAboveThreeWholeCase rows σ₁ τ₁ σ₂ τ₂ σ₃ τ₃) (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ X rows) :
    ∀ p₁ ≤ 2, ∀ p₂ ≤ 2, ∀ q₁ ≤ 2, ∀ q₂ ≤ 2, ∀ n₁ ≤ 2, ∀ n₂ ≤ 2, ∀ n₃ ≤ 2, FanAboveThreeWhole p₁ p₂ q₁ q₂ n₁ n₂ n₃ σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ →
      X - 1999 / 1000 * fanAboveThreePrice P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ [0, p₁, p₂, 0, q₁, q₂, n₁, n₂, n₃] ≤ 0 := by
  cases hc
  all_goals intro p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ n₁ hn₁ n₂ hn₂ n₃ hn₃ t
  all_goals obtain ⟨e1, o1, e2, o2, e3, o3, u1, u2, j2, j1, j0⟩ := t
  all_goals interval_cases n₃ <;> interval_cases p₂ <;> first | (exfalso; revert e3; decide) | skip
  all_goals interval_cases q₂ <;> first | (exfalso; revert o3; decide) | (exfalso; revert j2; decide) | skip
  all_goals clear e3 o3 u2 j2
  all_goals interval_cases n₂ <;> interval_cases p₁ <;> first | (exfalso; revert e2; decide) | skip
  all_goals interval_cases q₁ <;> first | (exfalso; revert o2; decide) | (exfalso; revert u1; decide) | (exfalso; revert j1; decide) | skip
  all_goals clear e2 o2 u1 j1
  all_goals interval_cases n₁ <;> first | (exfalso; revert e1; decide) | (exfalso; revert j0; decide) | skip
  all_goals exact (fanAboveThree_test s h _ 0 (by decide)).trans (by simp)

/-- From `(e, 0)` to `(e, 2)`. -/
theorem fanAboveThree_leaf_near (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁) (m₂ : t ≤ Q₂ + N₂) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (N₁ + Q₁ + Q₂ + P₂ + t) fanAboveThreeRowsNear := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsNear, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

/-- From `(e, 1)` to `(e, 2)`. -/
theorem fanAboveThree_leaf_next (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁ + P₂) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₁ + N₁ + Q₁ + Q₂ + t) fanAboveThreeRowsNext := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsNext, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

/-- From `(e, 2)` to `(e, 1)`. -/
theorem fanAboveThree_leaf_next_back (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (m₁ : t ≤ Q₂ + Q₁ + N₁ + P₁) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₂ + P₁ + N₁ + Q₁ + Q₂ + t) fanAboveThreeRowsNext := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsNext, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

/-- From `(!e, 0)` to `(e, 2)`, the fixed walk. -/
theorem fanAboveThree_leaf_over_on (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : Q₁ ≤ 1 / 2 * N₂) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (2 * Q₁ + 2 * Q₂ + N₁ + P₁ + P₂) fanAboveThreeRowsOver := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOver, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

/-- From `(!e, 0)` to `(e, 2)`, over rung `1`. -/
theorem fanAboveThree_leaf_over_turn (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 1 / 2 * N₂ ≤ Q₁) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (Q₁ + 2 * Q₂ + N₂ + 2 * P₁ + P₂) fanAboveThreeRowsOver := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOver, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

/-- From `(e, 2)` to `(e, 0)`, along the side of the start. -/
theorem fanAboveThree_leaf_near_down (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : P₂ - 1 / 2 * N₃ ≤ 24 / 5 * l) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₂ + P₁ + 2 * N₁ + 2 * Q₁ + 2 * Q₂) fanAboveThreeRowsNear := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsNear, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

/-- From `(e, 2)` to `(e, 0)`, over the last rung. -/
theorem fanAboveThree_leaf_near_up (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 24 / 5 * l ≤ P₂ - 1 / 2 * N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (N₃ + Q₂ + Q₁ + N₁ + 2 * P₁) fanAboveThreeRowsNear := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsNear, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

/-- From `(e, 2)` to `(!e, 0)`, along the side of the start. -/
theorem fanAboveThree_leaf_over_down (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : P₂ - 1 / 2 * N₃ ≤ 24 / 5 * l) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (P₂ + P₁ + N₁ + 2 * Q₁ + 2 * Q₂) fanAboveThreeRowsOver := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOver, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

/-- From `(e, 2)` to `(!e, 0)`, over the last rung. -/
theorem fanAboveThree_leaf_over_up (s : FanAboveThreeSizes l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃) (h : 24 / 5 * l ≤ P₂ - 1 / 2 * N₃) :
    FanAboveThreeRows l P₀ P₁ P₂ Q₀ Q₁ Q₂ N₁ N₂ N₃ (N₃ + Q₂ + Q₁ + 2 * N₁ + 2 * P₁) fanAboveThreeRowsOver := by
  obtain ⟨l0, ⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, ⟨a11, a12⟩, b1, b2, b3, ⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := s
  refine fanAboveThree_all_rows ?_
  simp only [fanAboveThreeRowsOver, fanAboveThreePrice, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero, zero_div, sub_zero]
  and_intros <;> first | linarith | trivial

end Whole

/-! ## The plans for two gaps -/

section Short

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {x y : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {g : ℕ → Bool} {b b' e : Bool} {C : ℝ} {Q : List V} {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → ℝ}

omit [DecidableEq V] in
/-- The weights of a ladder with two gaps, as those of the last two of three gaps of the sizes `1/2`, `1`, `2`. -/
theorem fanAboveThree_whole_sizes (W : FanAboveThreeWeights c w g 2) (e : Bool) : FanAboveThreeSizes (1 / 2) (1 / 2) (rungsSide c w e 0) (rungsSide c w e 1) (1 / 2) (rungsSide c w (!e) 0) (rungsSide c w (!e) 1) (rungsRung c w 0) (rungsRung c w 1) (rungsRung c w 2) := by
  have s := fun a j (hj : j < 2) => And.intro (W.side0 a j hj) (W.side1 a j hj)
  have r := fun j (hj : j ≤ 2) => And.intro (W.rung0 j hj) (W.rung1 j hj)
  have b0 := fanAboveThree_long W e (show 0 < 2 by omega)
  have b1 := fanAboveThree_long W e (show 1 < 2 by omega)
  have s1 := s e 0 (by omega)
  have s2 := s e 1 (by omega)
  have s3 := s (!e) 0 (by omega)
  have s4 := s (!e) 1 (by omega)
  have r0 := r 0 (by omega)
  have r1 := r 1 (by omega)
  have r2 := r 2 (by omega)
  norm_num at b0 b1 s1 s2 s3 s4 r0 r1 r2
  constructor <;> norm_num <;> assumption

/-- **The price of a robot against a tour** in a ladder with two gaps. -/
theorem fanAboveThree_whole_compare (H : RungsLadder G B 2 c) (W : FanAboveThreeWeights c w g 2) (hx : x ≤ 2) (hy : y ≤ 2) (e : Bool)
    (top : ∀ p₁ ≤ 2, ∀ p₂ ≤ 2, ∀ q₁ ≤ 2, ∀ q₂ ≤ 2, ∀ n₁ ≤ 2, ∀ n₂ ≤ 2, ∀ n₃ ≤ 2, FanAboveThreeWhole p₁ p₂ q₁ q₂ n₁ n₂ n₃ (fanAboveRungsEnds b x b' y e 0) (fanAboveRungsEnds b x b' y (!e) 0) (fanAboveRungsEnds b x b' y e 1) (fanAboveRungsEnds b x b' y (!e) 1) (fanAboveRungsEnds b x b' y e 2) (fanAboveRungsEnds b x b' y (!e) 2) →
      C - 1999 / 1000 * fanAboveThreePrice (1 / 2) (rungsSide c w e 0) (rungsSide c w e 1) (1 / 2) (rungsSide c w (!e) 0) (rungsSide c w (!e) 1) (rungsRung c w 0) (rungsRung c w 1) (rungsRung c w 2) [0, p₁, p₂, 0, q₁, q₂, n₁, n₂, n₃] ≤ 0)
    (hQ : ModesTour G B (c b x) (c b' y) Q) : C ≤ 1999 / 1000 * walkWeight w Q := by
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  have last : ¬ fanAboveLastJoined m n 2 := fun z => z.1 (u.last false)
  have ev0 : ∀ a, (n 0 + m a 0 + fanAboveRungsEnds b x b' y a 0) % 2 = 0 := fun a => by
    have := u.first_even a
    unfold fanAboveRungsEnds; omega
  have ev1 : ∀ a, (n 1 + m a 0 + m a 1 + fanAboveRungsEnds b x b' y a 1) % 2 = 0 := fun a => by
    have t : (n 1 + m a 0 + m a 1 + (if (a, 1) = (b, x) then 1 else 0) + if (a, 1) = (b', y) then 1 else 0) % 2 = 0 := u.even a 0 (by omega)
    unfold fanAboveRungsEnds; omega
  have ev2 : ∀ a, (n 2 + m a 1 + fanAboveRungsEnds b x b' y a 2) % 2 = 0 := fun a => by
    have t : (n 2 + m a 1 + m a 2 + (if (a, 2) = (b, x) then 1 else 0) + if (a, 2) = (b', y) then 1 else 0) % 2 = 0 := u.even a 1 (by omega)
    have := u.last a
    unfold fanAboveRungsEnds; omega
  have both : ∀ j, m false j ≠ 0 ∧ m true j ≠ 0 → m e j ≠ 0 ∧ m (!e) j ≠ 0 := fun j z => by
    cases e
    exacts [z, z.symm]
  have used : ∀ j < 2, ¬ (m e j = 0 ∧ m (!e) j = 0) := fun j hj z => u.used j hj (by
    cases e
    exacts [z, z.symm])
  have join : ∀ j < 2, m e j = 0 ∨ m (!e) j = 0 → n (j + 1) ≠ 0 ∨ fanAboveLastJoined m n (j + 1) := fun j hj z => u.joined j hj (by
    cases e
    exacts [z, z.symm])
  have b1 : fanAboveLastJoined m n 1 → m e 1 ≠ 0 ∧ m (!e) 1 ≠ 0 ∧ n 2 ≠ 0 := fun z => ⟨(both _ ⟨z.1, z.2.1⟩).1, (both _ ⟨z.1, z.2.1⟩).2, (u.behind 1 z).resolve_right last⟩
  have b0 : fanAboveLastJoined m n 0 → m e 0 ≠ 0 ∧ m (!e) 0 ≠ 0 ∧ (n 1 ≠ 0 ∨ (m e 1 ≠ 0 ∧ m (!e) 1 ≠ 0 ∧ n 2 ≠ 0)) := fun z => ⟨(both _ ⟨z.1, z.2.1⟩).1, (both _ ⟨z.1, z.2.1⟩).2, (u.behind 0 z).imp_right b1⟩
  have z1 := fun z => (join 1 (by omega) z).resolve_right last
  have z2 := fun z => (join 0 (by omega) z).imp_right b1
  have z3 := u.first.imp_right b0
  obtain ⟨p₁, a1, a2, a3, a4⟩ := fanAboveRungs_small (m e 0)
  obtain ⟨p₂, c1, c2, c3, c4⟩ := fanAboveRungs_small (m e 1)
  obtain ⟨q₁, d1, d2, d3, d4⟩ := fanAboveRungs_small (m (!e) 0)
  obtain ⟨q₂, e1, e2, e3, e4⟩ := fanAboveRungs_small (m (!e) 1)
  obtain ⟨n₁, f1, f2, f3, f4⟩ := fanAboveRungs_small (n 0)
  obtain ⟨n₂, g1, g2, g3, g4⟩ := fanAboveRungs_small (n 1)
  obtain ⟨n₃, h1, h2, h3, h4⟩ := fanAboveRungs_small (n 2)
  have x0 := ev0 e
  have x1 := ev0 (!e)
  have x2 := ev1 e
  have x3 := ev1 (!e)
  have x4 := ev2 e
  have x5 := ev2 (!e)
  have key := top p₁ a1 p₂ c1 q₁ d1 q₂ e1 n₁ f1 n₂ g1 n₃ h1 (by
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ne_eq, a4, c4, d4, e4, f4, g4, h4]
    exacts [used 0 (by omega), used 1 (by omega), z1, z2, z3])
  have mul : ∀ {i j : ℕ} {w : ℝ}, i ≤ j → 0 ≤ w → (i : ℝ) * w ≤ j * w := fun h hw => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw
  have rung := fun j (hj : j ≤ 2) => (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j).trans (W.rung0 j hj)
  have m1 := mul a2 (W.side0 e 0 (by omega))
  have m2 := mul c2 (W.side0 e 1 (by omega))
  have m3 := mul d2 (W.side0 (!e) 0 (by omega))
  have m4 := mul e2 (W.side0 (!e) 1 (by omega))
  have m5 := mul f2 (rung 0 (by omega))
  have m6 := mul g2 (rung 1 (by omega))
  have m7 := mul h2 (rung 2 (by omega))
  rw [hu, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [fanAboveThreePrice, Nat.cast_zero, zero_mul, zero_add] at key ⊢
  cases e <;> simp only [Bool.not_false, Bool.not_true] at key m1 m2 m3 m4 <;> linarith

/-- The legs in the first two gaps, as `FanAboveThreeLegs`. -/
structure FanAboveThreeShort (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (e : Bool) : Prop where
  E0 : FanAboveThreeLeg G B c (c e 0) (c e 1) (fun w => rungsSide c w e 0) (fun a i => a = e ∧ (i = 0 ∨ i = 1))
  E0' : FanAboveThreeLeg G B c (c e 1) (c e 0) (fun w => rungsSide c w e 0) (fun a i => a = e ∧ (i = 0 ∨ i = 1))
  O0 : FanAboveThreeLeg G B c (c (!e) 0) (c (!e) 1) (fun w => rungsSide c w (!e) 0) (fun a i => a = !e ∧ (i = 0 ∨ i = 1))
  O0' : FanAboveThreeLeg G B c (c (!e) 1) (c (!e) 0) (fun w => rungsSide c w (!e) 0) (fun a i => a = !e ∧ (i = 0 ∨ i = 1))
  E1 : FanAboveThreeLeg G B c (c e 1) (c e 2) (fun w => rungsSide c w e 1) (fun a i => a = e ∧ (i = 1 ∨ i = 2))
  E1' : FanAboveThreeLeg G B c (c e 2) (c e 1) (fun w => rungsSide c w e 1) (fun a i => a = e ∧ (i = 1 ∨ i = 2))
  O1 : FanAboveThreeLeg G B c (c (!e) 1) (c (!e) 2) (fun w => rungsSide c w (!e) 1) (fun a i => a = !e ∧ (i = 1 ∨ i = 2))
  O1' : FanAboveThreeLeg G B c (c (!e) 2) (c (!e) 1) (fun w => rungsSide c w (!e) 1) (fun a i => a = !e ∧ (i = 1 ∨ i = 2))
  R0 : FanAboveThreeLeg G B c (c e 0) (c (!e) 0) (fun w => rungsRung c w 0) (fun _ i => i = 0)
  R0' : FanAboveThreeLeg G B c (c (!e) 0) (c e 0) (fun w => rungsRung c w 0) (fun _ i => i = 0)
  R1 : FanAboveThreeLeg G B c (c e 1) (c (!e) 1) (fun w => rungsRung c w 1) (fun _ i => i = 1)
  R1' : FanAboveThreeLeg G B c (c (!e) 1) (c e 1) (fun w => rungsRung c w 1) (fun _ i => i = 1)
  R2 : FanAboveThreeLeg G B c (c e 2) (c (!e) 2) (fun w => rungsRung c w 2) (fun _ i => i = 2)
  R2' : FanAboveThreeLeg G B c (c (!e) 2) (c e 2) (fun w => rungsRung c w 2) (fun _ i => i = 2)

omit [DecidableEq V] in
theorem fanAboveThree_short (H : RungsLadder G B 2 c) (e : Bool) : FanAboveThreeShort G B c e :=
  ⟨fanAboveThree_up H e (by omega), (fanAboveThree_up H e (by omega)).back, fanAboveThree_up H (!e) (by omega), (fanAboveThree_up H (!e) (by omega)).back,
    fanAboveThree_up H e (by omega), (fanAboveThree_up H e (by omega)).back, fanAboveThree_up H (!e) (by omega), (fanAboveThree_up H (!e) (by omega)).back,
    fanAboveThree_over H e (by omega), (fanAboveThree_over H e (by omega)).back, fanAboveThree_over H e (by omega), (fanAboveThree_over H e (by omega)).back,
    fanAboveThree_over H e (by omega), (fanAboveThree_over H e (by omega)).back⟩

theorem fanAboveThree_price_near (H : RungsLadder G B 2 c) (W : FanAboveThreeWeights c w g 2) (rows : FanAboveThreeRows (1 / 2) (1 / 2) (rungsSide c w e 0) (rungsSide c w e 1) (1 / 2) (rungsSide c w (!e) 0) (rungsSide c w (!e) 1) (rungsRung c w 0) (rungsRung c w 1) (rungsRung c w 2) C fanAboveThreeRowsNear)
    (hQ : ModesTour G B (c e 0) (c e 2) Q) : C ≤ 1999 / 1000 * walkWeight w Q := by
  refine fanAboveThree_whole_compare H W (by omega) le_rfl e ?_ hQ
  intro p₁ a₁ p₂ a₂ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t
  have t' : FanAboveThreeWhole p₁ p₂ q₁ q₂ n₁ n₂ n₃ 1 0 0 0 1 0 := by simpa [fanAboveRungsEnds] using t
  exact fanAboveThree_whole .near (fanAboveThree_whole_sizes W e) rows p₁ a₁ p₂ a₂ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t'

theorem fanAboveThree_price_over (H : RungsLadder G B 2 c) (W : FanAboveThreeWeights c w g 2) (rows : FanAboveThreeRows (1 / 2) (1 / 2) (rungsSide c w e 0) (rungsSide c w e 1) (1 / 2) (rungsSide c w (!e) 0) (rungsSide c w (!e) 1) (rungsRung c w 0) (rungsRung c w 1) (rungsRung c w 2) C fanAboveThreeRowsOver)
    (hQ : ModesTour G B (c (!e) 0) (c e 2) Q) : C ≤ 1999 / 1000 * walkWeight w Q := by
  refine fanAboveThree_whole_compare H W (by omega) le_rfl e ?_ hQ
  intro p₁ a₁ p₂ a₂ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t
  have t' : FanAboveThreeWhole p₁ p₂ q₁ q₂ n₁ n₂ n₃ 0 1 0 0 1 0 := by simpa [fanAboveRungsEnds] using t
  exact fanAboveThree_whole .over (fanAboveThree_whole_sizes W e) rows p₁ a₁ p₂ a₂ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t'

theorem fanAboveThree_price_next (H : RungsLadder G B 2 c) (W : FanAboveThreeWeights c w g 2) (rows : FanAboveThreeRows (1 / 2) (1 / 2) (rungsSide c w e 0) (rungsSide c w e 1) (1 / 2) (rungsSide c w (!e) 0) (rungsSide c w (!e) 1) (rungsRung c w 0) (rungsRung c w 1) (rungsRung c w 2) C fanAboveThreeRowsNext)
    (hQ : ModesTour G B (c e 1) (c e 2) Q) : C ≤ 1999 / 1000 * walkWeight w Q := by
  refine fanAboveThree_whole_compare H W (by omega) le_rfl e ?_ hQ
  intro p₁ a₁ p₂ a₂ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t
  have t' : FanAboveThreeWhole p₁ p₂ q₁ q₂ n₁ n₂ n₃ 0 0 1 0 1 0 := by simpa [fanAboveRungsEnds] using t
  exact fanAboveThree_whole .next (fanAboveThree_whole_sizes W e) rows p₁ a₁ p₂ a₂ q₁ b₁ q₂ b₂ n₁ m₁ n₂ m₂ n₃ m₃ t'

/-- From `(e, 0)` to `(e, 2)`: over rung `0`, and out on the other side. -/
theorem fanAboveThree_plan_near (H : RungsLadder G B 2 c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g 2) (hT : FanAboveThreeGoal G B Ok (c e 0) (c e 2) T) : FanAboveEndPlan G B Ok (c e 0) (c e 2) (· ∈ B) T := by
  have M := fanAboveThree_short H e
  refine fanAboveThree_start H (fanAboveThree_go ((M.R0.glue M.O0).glue M.O1) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  obtain ⟨P, p1, p2, p3⟩ := FanAboveThreeLeg.min (Kn := K₁) (((M.O1'.glue M.O0').glue M.R0').glue M.E0) (M.O1'.glue M.R1') (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₁ (by simp) | exact FanAboveThreeDet.rung d₁ e (by simp)) (by repeat' first | refine FanAboveThreeSure.add ?_ ?_ | exact FanAboveThreeDet.side d₁ (by simp) | exact FanAboveThreeDet.rung d₁ e (by simp))
  refine fanAboveThree_done (p1.glue M.E1) (by refine fanAboveThree_cover_short e ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) fun w hw => hT w (s₁ w hw) _ fun Q hQ => ?_
  have ok := s₁ w hw
  obtain ⟨q1, q2⟩ := p3 w hw
  have := fanAboveThree_price_near H (W w ok) (fanAboveThree_leaf_near (t := P w) (fanAboveThree_whole_sizes (W w ok) e) (by linarith) (by linarith)) hQ
  linarith

/-- From `(e, 1)` to `(e, 2)`. -/
theorem fanAboveThree_plan_next (H : RungsLadder G B 2 c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g 2) (hT : FanAboveThreeGoal G B Ok (c e 1) (c e 2) T) : FanAboveEndPlan G B Ok (c e 1) (c e 2) (· ∈ B) T := by
  have M := fanAboveThree_short H e
  refine fanAboveThree_start H (fanAboveThree_go ((M.E0'.glue M.R0).glue M.O0) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  refine fanAboveThree_done (((((M.O1.glue M.O1').glue M.O0').glue M.R0').glue M.E0).glue M.E1) (by refine fanAboveThree_cover_short e ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) fun w hw => hT w (s₁ w hw) _ fun Q hQ => ?_
  have ok := s₁ w hw
  have := fanAboveThree_price_next H (W w ok) (fanAboveThree_leaf_next (fanAboveThree_whole_sizes (W w ok) e) le_rfl) hQ
  linarith

/-- From `(!e, 0)` to `(e, 2)`: out on the side of the start; back over rung `1` if its first link is dear. -/
theorem fanAboveThree_plan_over (H : RungsLadder G B 2 c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g 2) (hT : FanAboveThreeGoal G B Ok (c (!e) 0) (c e 2) T) : FanAboveEndPlan G B Ok (c (!e) 0) (c e 2) (· ∈ B) T := by
  have M := fanAboveThree_short H e
  refine fanAboveThree_start H (fanAboveThree_go (M.O0) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases ((d₁.side (a := !e) (j := 0) (by simp)).sub (d₁.rung e (j := 1) (by simp)) 1 (1 / 2)).split 0 with D | D
  · refine fanAboveThree_done (((((M.O1.glue M.O1').glue M.O0').glue M.R0').glue M.E0).glue M.E1) (by refine fanAboveThree_cover_short e ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) fun w hw => hT w (s₁ w hw) _ fun Q hQ => ?_
    have ok := s₁ w hw
    have := fanAboveThree_price_over H (W w ok) (fanAboveThree_leaf_over_on (fanAboveThree_whole_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith
  · refine fanAboveThree_done (((((M.O1.glue M.O1').glue M.R1').glue M.E0').glue M.E0).glue M.E1) (by refine fanAboveThree_cover_short e ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) fun w hw => hT w (s₁ w hw) _ fun Q hQ => ?_
    have ok := s₁ w hw
    have := fanAboveThree_price_over H (W w ok) (fanAboveThree_leaf_over_turn (fanAboveThree_whole_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith

/-- From `(e, 2)` to `(e, 1)`. -/
theorem fanAboveThree_plan_next_back (H : RungsLadder G B 2 c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g 2) (hT : FanAboveThreeGoal G B Ok (c e 2) (c e 1) T) : FanAboveEndPlan G B Ok (c e 2) (c e 1) (· ∈ B) T := by
  have M := fanAboveThree_short H e
  refine fanAboveThree_start H (fanAboveThree_go ((((M.E1'.glue M.E0').glue M.R0).glue M.O0).glue M.O1) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  refine fanAboveThree_done (((M.O1'.glue M.O0').glue M.R0').glue M.E0) (by refine fanAboveThree_cover_short e ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
  have ok := s₁ w hw
  have := fanAboveThree_price_next H (W w ok) (fanAboveThree_leaf_next_back (fanAboveThree_whole_sizes (W w ok) e) le_rfl) hQ
  linarith

/-- From `(e, 2)` to `(e, 0)`. -/
theorem fanAboveThree_plan_near_back (H : RungsLadder G B 2 c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g 2) (hT : FanAboveThreeGoal G B Ok (c e 2) (c e 0) T) : FanAboveEndPlan G B Ok (c e 2) (c e 0) (· ∈ B) T := by
  have M := fanAboveThree_short H e
  refine fanAboveThree_start H (fanAboveThree_go (fanAboveThree_here H e (show 2 ≤ 2 by omega)) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases ((d₁.side (a := e) (j := 1) (by simp)).sub (d₁.rung e (j := 2) (by simp)) 1 (1 / 2)).split (12 / 5) with D | D
  · refine fanAboveThree_done (((((((M.E1'.glue M.E0').glue M.R0).glue M.O0).glue M.O1).glue M.O1').glue M.O0').glue M.R0') (by refine fanAboveThree_cover_short e ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w hw
    have := fanAboveThree_price_near H (W w ok) (fanAboveThree_leaf_near_down (fanAboveThree_whole_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith
  · refine fanAboveThree_done (((((M.R2.glue M.O1').glue M.O0').glue M.R0').glue M.E0).glue M.E0') (by refine fanAboveThree_cover_short e ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w hw
    have := fanAboveThree_price_near H (W w ok) (fanAboveThree_leaf_near_up (fanAboveThree_whole_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith

/-- From `(e, 2)` to `(!e, 0)`. -/
theorem fanAboveThree_plan_over_back (H : RungsLadder G B 2 c) (W : ∀ w, Ok w → FanAboveThreeWeights c w g 2) (hT : FanAboveThreeGoal G B Ok (c e 2) (c (!e) 0) T) : FanAboveEndPlan G B Ok (c e 2) (c (!e) 0) (· ∈ B) T := by
  have M := fanAboveThree_short H e
  refine fanAboveThree_start H (fanAboveThree_go (fanAboveThree_here H e (show 2 ≤ 2 by omega)) fun K₁ s₁ => fanAboveThree_know fun d₁ => ?_)
  rcases ((d₁.side (a := e) (j := 1) (by simp)).sub (d₁.rung e (j := 2) (by simp)) 1 (1 / 2)).split (12 / 5) with D | D
  · refine fanAboveThree_done ((((((M.E1'.glue M.E0').glue M.R0).glue M.O0).glue M.O1).glue M.O1').glue M.O0') (by refine fanAboveThree_cover_short e ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w hw
    have := fanAboveThree_price_over H (W w ok) (fanAboveThree_leaf_over_down (fanAboveThree_whole_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith
  · refine fanAboveThree_done ((((((M.R2.glue M.O1').glue M.O0').glue M.R0').glue M.E0).glue M.E0').glue M.R0) (by refine fanAboveThree_cover_short e ?_ ?_ ?_ ?_ ?_ ?_ <;> simp) fun w hw => hT w (s₁ w hw) _ (fanAboveThree_flip fun Q hQ => ?_)
    have ok := s₁ w hw
    have := fanAboveThree_price_over H (W w ok) (fanAboveThree_leaf_over_up (fanAboveThree_whole_sizes (W w ok) e) (by linarith [D w hw])) hQ
    linarith

end Short

/-! ## The plan for every length -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K h x y : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g : ℕ → Bool} {b b' : Bool}

omit [DecidableEq V] in
/-- An online plan whose price is at most `1999/1000` times that of every tour is a plan with this ratio. -/
theorem fanAboveThree_finish {C : (Sym2 V → ℝ) → ℝ} {p q : V} (h : FanAboveEndPlan G B (ChordsOk G B lo θ) p q (· ∈ B) C) (hC : ∀ w, ChordsOk G B lo θ w → ∀ Q, ModesTour G B p q Q → C w ≤ 1999 / 1000 * walkWeight w Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B p q (1999 / 1000) W := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨W, h1, fun w => (h2 w).1.tour (h2 w).2.1, fun w hw Q hQ => ((h2 w).2.2 hw).trans (hC w hw Q hQ)⟩

/-- An online plan for the greatest price that every tour allows is a plan with ratio `1999/1000`. -/
theorem fanAboveThree_goal (H : RungsLadder G B K c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveThreeWeights c w g K) (hx : x ≤ K) (hy : y ≤ K)
    (h : ∀ T, FanAboveThreeGoal G B (ChordsOk G B lo θ) (c b x) (c b' y) T → FanAboveEndPlan G B (ChordsOk G B lo θ) (c b x) (c b' y) (· ∈ B) T) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := by
  obtain ⟨L, hL, -⟩ := fanAboveLast_walk H hx hy b b'
  refine fanAboveThree_finish (h (fun w => sInf {r | ∃ Q, ModesTour G B (c b x) (c b' y) Q ∧ r = 1999 / 1000 * walkWeight w Q}) fun w _ C hC => ?_) fun w hw Q hQ => ?_
  · refine le_csInf ⟨_, L, hL, rfl⟩ ?_
    rintro r ⟨Q, hQ, rfl⟩
    exact hC Q hQ
  · refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
    rintro r ⟨Q, hQ, rfl⟩
    obtain ⟨m, n, -, hu⟩ := fanAboveLast_use H hx hy hQ
    have ok := W w hw
    have r0 : ∀ j ≤ K, 0 ≤ rungsRung c w j := fun j hj => (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j).trans (ok.rung0 j hj)
    have : 0 ≤ walkWeight w Q := by
      rw [hu]
      refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (r0 0 (Nat.zero_le _))) (Finset.sum_nonneg fun j hj => ?_)
      have hj := Finset.mem_range.1 hj
      exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ok.side0 _ _ hj)) (mul_nonneg (Nat.cast_nonneg _) (ok.side0 _ _ hj))) (mul_nonneg (Nat.cast_nonneg _) (r0 _ hj))
    linarith

/-- **The plan for at least two gaps**, for `s` and `t` any two nodes. -/
theorem fanAboveThree_plan (H : RungsLadder G B (h + 2) c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveThreeWeights c w g (h + 2)) (hx : x ≤ h + 2) (hy : y ≤ h + 2) (hne : (b, x) ≠ (b', y)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := by
  by_cases fix : (y = h + 2 → h + 1 ≤ x ∧ b ≠ b') ∧ (x = h + 2 → h + 1 ≤ y ∧ b ≠ b')
  · obtain ⟨L, l1, l2⟩ := fanAboveLast_walk H hx hy b b'
    refine fanAboveThree_finish (fanAboveEnd_fixed (looks_way l1) (fun v hv => (l1.mem v).2 hv) fun w _ => (l2 w).le) fun w hw Q hQ => ?_
    rcases Nat.le_total x y with xy | xy
    · exact fanAboveThree_fixed H (W w hw) xy hy hne fix.1 hQ
    · rw [fanAboveRungs_price_comm, ← looks_reverse w Q]
      exact fanAboveThree_fixed H (W w hw) xy hx hne.symm (fun e => ⟨(fix.2 e).1, (fix.2 e).2.symm⟩) (fanAboveRungs_back hQ)
  refine fanAboveThree_goal H W hx hy fun T hT => ?_
  rcases Nat.lt_or_ge x (h + 2) with x1 | x1
  · -- `t` in the last column
    obtain ⟨rfl, st⟩ : y = h + 2 ∧ (h + 1 ≤ x → b = b') := by
      by_contra e
      refine fix ⟨fun e' => ?_, fun e' => absurd e' (by omega)⟩
      by_contra e''
      exact e ⟨e', fun hx => by by_contra hb; exact e'' ⟨hx, hb⟩⟩
    cases h with
    | zero =>
      obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · rcases Bool.eq_or_eq_not b b' with rfl | rfl
        exacts [fanAboveThree_plan_near H W hT, fanAboveThree_plan_over H W hT]
      · obtain rfl := st (by omega)
        exact fanAboveThree_plan_next H W hT
    | succ h =>
      obtain x2 | rfl | rfl : x ≤ h ∨ x = h + 1 ∨ x = h + 2 := by omega
      · by_cases own : g (h + 1) = !b' ∧ (g h = !b' ∨ g (h + 2) = !b')
        · exact fanAboveThree_plan_own H W x2 own.1 own.2 hT
        · refine fanAboveThree_plan_far H W x2 (fun g1 => ⟨?_, ?_⟩) hT <;> refine (Bool.eq_or_eq_not _ _).resolve_right fun g2 => own ⟨g1, ?_⟩
          exacts [Or.inl g2, Or.inr g2]
      · rcases Bool.eq_or_eq_not b b' with rfl | rfl
        exacts [fanAboveThree_plan_one H W hT, fanAboveThree_plan_cross H W hT]
      · obtain rfl := st (by omega)
        exact fanAboveThree_plan_two H W hT
  · -- `s` in the last column
    obtain rfl : x = h + 2 := by omega
    have y1 : y < h + 2 ∧ (h + 1 ≤ y → b' = b) := by
      by_contra e
      have key : h + 1 ≤ y ∧ b ≠ b' := by
        rcases Nat.lt_or_ge y (h + 2) with y1 | y1
        · by_contra e'
          exact e ⟨y1, fun hy => by by_contra hb; exact e' ⟨hy, fun h => hb h.symm⟩⟩
        · obtain rfl : y = h + 2 := by omega
          exact ⟨by omega, fun h => hne (by rw [h])⟩
      exact fix ⟨fun _ => ⟨by omega, key.2⟩, fun _ => key⟩
    obtain ⟨y1, st⟩ := y1
    cases h with
    | zero =>
      obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
      · rcases Bool.eq_or_eq_not b' b with rfl | rfl
        exacts [fanAboveThree_plan_near_back H W hT, fanAboveThree_plan_over_back H W hT]
      · obtain rfl := st (by omega)
        exact fanAboveThree_plan_next_back H W hT
    | succ h =>
      obtain y2 | rfl | rfl : y ≤ h ∨ y = h + 1 ∨ y = h + 2 := by omega
      · exact fanAboveThree_plan_low_back H W y2 hT
      · rcases Bool.eq_or_eq_not b' b with rfl | rfl
        exacts [fanAboveThree_plan_one_back H W hT, fanAboveThree_plan_cross_back H W hT]
      · obtain rfl := st (by omega)
        exact fanAboveThree_plan_two_back H W hT

/-- **One gap**: the fixed walk. -/
theorem fanAboveThree_plan_short (H : RungsLadder G B 1 c) (W : ∀ w, ChordsOk G B lo θ w → FanAboveThreeWeights c w g 1) (hx : x ≤ 1) (hy : y ≤ 1) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (1999 / 1000) W := by
  obtain ⟨L, l1, l2⟩ := fanAboveLast_walk H hx hy b b'
  refine fanAboveThree_finish (fanAboveEnd_fixed (looks_way l1) (fun v hv => (l1.mem v).2 hv) fun w _ => (l2 w).le) fun w hw Q hQ => ?_
  obtain ⟨m, n, u, hu⟩ := fanAboveLast_use H hx hy hQ
  have ok := W w hw
  have last : ¬ fanAboveLastJoined m n 1 := fun z => z.1 (u.last false)
  have two : ∀ a, fanAboveLastPass b x b' y a 1 = 2 := fun a => by simp [fanAboveLastPass, show ¬ 1 < x by omega, show ¬ 1 < y by omega]
  have ev : ∀ a, (n 1 + (m a 0 + fanAboveLastPass b x b' y a 0)) % 2 = 0 := fun a => by
    have e1 : (n 1 + m a 0 + m a 1 + (if (a, 1) = (b, x) then 1 else 0) + if (a, 1) = (b', y) then 1 else 0) % 2 = 0 := u.even a 0 (by omega)
    have f1 : (fanAboveLastPass b x b' y a 0 + fanAboveLastPass b x b' y a 1 + (if (a, 1) = (b, x) then 1 else 0) + if (a, 1) = (b', y) then 1 else 0) % 2 = 0 := fanAboveLast_pass_even b x b' y a 0
    have := u.last a
    have := two a
    omega
  have ev0 : (n 0 + fanAboveLastOver b b') % 2 = (m false 0 + fanAboveLastPass b x b' y false 0) % 2 := by
    have e1 := u.first_even false
    have f1 := fanAboveLast_pass_first b x b' y false
    omega
  have used := u.used 0 (by omega)
  have j1 : m false 0 = 0 ∨ m true 0 = 0 → n 1 ≠ 0 := fun h => (u.joined 0 (by omega) h).resolve_right last
  have j2 : n 0 ≠ 0 ∨ (m false 0 ≠ 0 ∧ m true 0 ≠ 0 ∧ n 1 ≠ 0) := u.first.imp_right fun z => ⟨z.1, z.2.1, (u.behind 0 z).resolve_right last⟩
  have side := fun a => fanAboveLast_side (p := m a 0) (α := fanAboveLastPass b x b' y a 0) (a := rungsSide c w a 0) (A := 17 / 5) (a' := 1999 / 1000 * rungsSide c w a 0) (E := 17 / 5000)
    (fanAboveLast_pass b x b' y a 0) (ok.side0 a 0 (by omega)) (by simpa using ok.side1 a 0 (by omega)) (by linarith [ok.side0 a 0 (by omega)]) (by have := ok.side1 a 0 (by omega); norm_num at this; linarith)
  have r0 := ok.rung0 0 (by omega)
  have r1 := ok.rung1 0 (by omega)
  have r2 := ok.rung0 1 le_rfl
  norm_num at r0 r1 r2
  have hR := fanAboveLast_side (p := n 0) (α := fanAboveLastOver b b') (a := rungsRung c w 0) (A := 17 / 5) (a' := 1999 / 1000 * rungsRung c w 0) (E := 17 / 5000) (by unfold fanAboveLastOver; split_ifs <;> simp) (by linarith) r1 (by linarith) (by linarith)
  have hS := side false
  have hT := side true
  have e1 := ev false
  have e2 := ev true
  rw [hu, fanAboveLastPrice, Finset.sum_range_one, Finset.sum_range_one]
  have mul : ∀ i : ℕ, i ≤ n 1 → (i : ℝ) * rungsRung c w 1 ≤ n 1 * rungsRung c w 1 := fun i h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  rw [zero_add]
  have m0 := mul 0 (Nat.zero_le _)
  push_cast at m0
  rcases Nat.mod_two_eq_zero_or_one (n 1) with k | k
  · obtain ⟨s1, s2⟩ := hS.1 (by omega)
    obtain ⟨t1, t2⟩ := hT.1 (by omega)
    obtain ⟨o1, o2⟩ := hR.1 (by omega)
    by_cases k0 : n 1 = 0
    · have p1 : m false 0 ≠ 0 := fun h => j1 (Or.inl h) k0
      have p2 : m true 0 ≠ 0 := fun h => j1 (Or.inr h) k0
      have p3 : n 0 ≠ 0 := j2.resolve_right fun h => h.2.2 k0
      linarith [s1 p1, t1 p2, o1 p3]
    · have m2 := mul 2 (by omega)
      push_cast at m2
      by_cases p3 : n 0 = 0
      · have := j2.resolve_left fun h => h p3
        linarith [s1 this.1, t1 this.2.1]
      · by_cases p1 : m false 0 = 0
        · linarith [o1 p3, t1 fun h => used ⟨p1, h⟩]
        · by_cases p2 : m true 0 = 0
          · linarith [o1 p3, s1 p1]
          · linarith [o1 p3, s1 p1, t1 p2]
  · obtain ⟨s1, s2⟩ := hS.2 (by omega)
    obtain ⟨t1, t2⟩ := hT.2 (by omega)
    obtain ⟨o1, o2⟩ := hR.2 (by omega)
    have m1 := mul 1 (by omega)
    push_cast at m1
    by_cases p3 : n 0 = 0
    · have := j2.resolve_left fun h => h p3
      linarith [s1 this.1, t1 this.2.1]
    · by_cases p1 : m false 0 = 0
      · linarith [o1 p3, t1 fun h => used ⟨p1, h⟩]
      · by_cases p2 : m true 0 = 0
        · linarith [o1 p3, s1 p1]
        · linarith [o1 p3, s1 p1, t1 p2]

end Plan

/-! ## The instances -/

section Instances

/-- **Links and rungs `2 ^ i`, `1 ≤ ϑ ≤ 17/5`, `s` and `t` any two different nodes, any length**: ratio at most `1999/1000`, by one rule.  The other link of a gap may have any lower end in `(0, 2 ^ j]`, on either side. -/
theorem fanAboveThree_ratio {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 1 ≤ θ) (h2 : θ ≤ 17 / 5) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ 1999 / 1000 := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n + 1) (r := fun i => 2 ^ i) (α := fun j => if f j then 2 ^ j else σ j) (β := fun j => if f j then σ j else 2 ^ j) p
    (fun j => by split_ifs; exacts [p j, (hσ j).1]) (fun j => by split_ifs; exacts [(hσ j).1, p j]) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have W : ∀ w, ChordsOk I'.G Finset.univ I'.lo I'.vartheta w → FanAboveThreeWeights c w (fun j => !f j) (n + 1) := fun w hw => by
    obtain ⟨k1, k2⟩ := H.ok pos hw
    rw [hv] at k1 k2
    have up : ∀ (z : ℝ) (j : ℕ), 0 < z → z ≤ 2 ^ j → θ * z ≤ 17 / 5 * 2 ^ j := fun z j z0 hz => mul_le_mul h2 hz z0.le (by norm_num)
    refine ⟨fun a j hj => ?_, fun a j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · linarith [(k1 a j hj).1, (k1 a j hj).2.1]
    · obtain ⟨q1, -, q3⟩ := k1 a j hj
      refine q3.trans (up _ j q1 ?_)
      cases a
      · rw [e3 j hj]; split_ifs; exacts [le_rfl, (hσ j).2]
      · rw [e2 j hj]; split_ifs; exacts [(hσ j).2, le_rfl]
    · have q1 := (k1 false j hj).2.1
      have q2 := (k1 true j hj).2.1
      rw [e3 j hj] at q1
      rw [e2 j hj] at q2
      cases hf : f j <;> simp only [hf, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true] at q1 q2 ⊢ <;> assumption
    · have := (k2 j hj).2.1
      rwa [e1 j hj] at this
    · have := (k2 j hj).2.2
      rw [e1 j hj] at this
      exact this.trans (up _ j (p j) le_rfl)
  have plan : ∃ W, ModesPlan I'.G (ChordsOk I'.G Finset.univ I'.lo I'.vartheta) Finset.univ (c b x) (c b' y) (1999 / 1000) W := by
    cases n with
    | zero => exact fanAboveThree_plan_short H W hx hy b b'
    | succ h => exact fanAboveThree_plan H W hx hy hne
  obtain ⟨W, hW⟩ := plan
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **Item (2) of the task, for `3 ≤ ϑ ≤ 17/5`** (and for `2 < ϑ`): the ratio is at most `min(ϑ, 2) - 1/1000`, for `t` in any column, so also in the last `13`, for `s` anywhere, and for every length. -/
theorem fanAboveThree_two_ratio {n : ℕ} {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ j) (h1 : 2 < θ) (h2 : θ ≤ 17 / 5) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ i ≤ n + 1, rungsRung c I.lo i = 2 ^ i) ∧ (∀ j < n + 1, rungsSide c I.lo true j = if f j then σ j else 2 ^ j) ∧ (∀ j < n + 1, rungsSide c I.lo false j = if f j then 2 ^ j else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 1000 = 1999 / 1000 by norm_num]
  exact fanAboveThree_ratio hσ (by linarith) h2 f b b' hx hy hne

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveThree
