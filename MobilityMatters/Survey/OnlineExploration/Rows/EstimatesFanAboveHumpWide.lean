module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHump
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `2 ^ min(j, n - j)`, `s` and `t` any two nodes, `ϑ ≤ 56/25`

Hub task #7833 (continues `EstimatesFanAboveHump`, #7822), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (2) of the task is proved, with the value `56/25 = 2.24`** (before: `41/20`).
**Item (1) is not proved**: for `56/25 < ϑ < 941/251` there is neither a rule nor a lower bound here.  The value `3` named in item (2) is not reached.
**Item (3), links `q ^ min(j, n - j)` with `q ≠ 2`, is not proved.**

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  One side link of gap `j` is `2 ^ min(j, n - j)`, the other one anything in `(0, 2 ^ min(j, n - j)]`, on either side; rung `i` is `2 ^ min(i, n - i)`.

1. `fanAboveHumpWide_ratio`: the rule `fanAboveLastRule (399 / 200)` has ratio at most `399/200` for all `1 ≤ ϑ ≤ 56/25`, all lengths `n ≥ 1`, all changes of the short side, all shorter links, and `s`, `t` any two different nodes.
2. `fanAboveHumpWide_two`: for `2 < ϑ ≤ 56/25` this is `min(ϑ, 2) - 1/200`.
3. `fanAboveHumpWide_plan` is the same for walks.

For `ϑ ≤ 41/20` the bound `199/100` of `fanAboveHump_ratio` is better.

## Proof

*The rule* (`fanAboveHumpWide_plan`).  In `EstimatesFanAboveHump` the robot follows a tour of least price at the lower ends.  Here it follows a walk of least **robust price** (`fanAboveHumpWideTotal`).  This price is a sum over the links, but a second passage does not cost the same as the first one, and the price of a gap and of the rung before it depends on the size of the shorter link of the gap: it is given at the sizes `0`, `1/2` and `1` (times the gap) and is linear between them (`fanAboveHumpWideAt`).
There is one list of prices for each half of the ladder, one for the middle gap and one for the last rungs (`fanAboveHumpWideRung`, `fanAboveHumpWideLong`, `fanAboveHumpWideShort`, `fanAboveHumpWideMidLong`, `fanAboveHumpWideMidShort`, `fanAboveHumpWideEnd`; some prices are negative).
The price depends only on the lower ends, which the robot knows, so the walk is fixed before the start and the plan is online.  A least walk exists, as there are finitely many walks with at most two passages of each link (`fanAboveHumpWide_least`).

*The exchange* (`fanAboveHumpWide_exchange`).  Let `P` be the walk of the robot, `T` any tour and `Φ` the robust price.  There are two more walks `X`, `Y` with
`10000 (w(P) - 399/200 · w(T)) + Φ(X) + Φ(Y) - 2 Φ(P) ≤ 0`.  As `Φ(P) ≤ Φ(X)` and `Φ(P) ≤ Φ(Y)`, the ratio follows.

*Where `X` and `Y` come from* (`fanAboveHumpWide_half`).  This is the induction of `fanAboveHump_half`, from the ends of the ladder to the middle gap, with the states of that file (parity against `P`; are the two nodes of the column joined).  `fanAboveHumpWideTable` lists pairs of states of `X` and `Y`, each with a bound.

*One step* (`fanAboveHumpWide_step_ok`, `fanAboveHumpWide_end_ok`, `fanAboveHumpWide_mid_ok`).  Inequalities between integers for the moves at one column, checked by the kernel (`decide +kernel`).  Between two of the sizes `0`, `1/2`, `1` everything is linear, so for each move of `P` and `T` either one choice of moves for `X`, `Y` is good at both ends, or one is good at the left end, one at the right end, and at each place between them one of the two is good (`fanAboveHumpWideBelow`, `fanAboveHumpWide_below`).

*Parities, connections and tours* are taken from `EstimatesFanAboveHump`.

## By computation (no theorem rests on this)

* The prices and the table were found by local search and linear programming: for fixed choices of the moves the best prices and bounds are a linear program; then the choices are improved, and so on, with random restarts.  Less than `25` CPU-minutes for all searches of this task, by estimate.
* **How far this method goes.**  Excess of the bound, in units of the middle gap (negative means that the method works).  Prices without the dependence on the shorter link: `-0.02` at `ϑ = 2.18` for the ratio `199/100`, and `0.06` at `ϑ = 2.25` even for the ratio `2`.  With it: `-0.075` at `2.2` and `0.025` at `2.25` for `199/100`; `-0.006` at `2.24` for `399/200`; `0.005` at `2.25` for `1.998`; `0.30` at `2.35` for the ratio `2`.  Five sizes instead of three, or tables that also look at the passages of the next rung, gave little or nothing more; three exchanged walks instead of two gave nothing in the one run without the dependence on the shorter link.  These are local optima, so they do not show that no other prices work.
* **Links `q ^ min(j, n - j)`**: the same search, without the dependence on the shorter link, found an excess of `0.16` for `q = 3`, `ϑ = 2.3` and of `0.39` for `q = 4`, `ϑ = 2.4`, both for the ratio `2`.  Smaller `ϑ` were not tried.
* **Rules made of fixed patterns are worse.**  Tried by a recursion over the columns for `6` to `9` gaps: three passages in each gap between `s` and `t`, or three passages up to the middle, one passage of a middle gap, and then a zigzag that stops at the first dear rung.  At `ϑ = 2.25` the best of them paid up to `5.5` (in units of the middle gap) more than `199/100` times a tour.
* All rules proved here and in `EstimatesFanAboveHump` fix the walk before the start.  A larger range seems to need a robot that looks at the weights; no such rule was found.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "few" means at most two passages of each link (`FanAboveHumpWideFew`), "a move" the passages of a rung and of the two side links behind it.

| source | Lean | status |
|---|---|---|
| (none) worst weight of a link, as a number | `fanAboveHumpWideGain` | DEFINED |
| (none) **the robust price**: numbers for one column, the last rung, the middle gap | `fanAboveHumpWidePick`, `fanAboveHumpWideRung`, `fanAboveHumpWideLong`, `fanAboveHumpWideShort`, `fanAboveHumpWideEnd`, `fanAboveHumpWideMidLong`, `fanAboveHumpWideMidShort`, `fanAboveHumpWidePrice`, `fanAboveHumpWideMidPrice` | DEFINED |
| (none) **the table**, and the bounds for one step | `fanAboveHumpWideTable`, `fanAboveHumpWideInto`, `fanAboveHumpWideValue`, `fanAboveHumpWideValues`, `fanAboveHumpWideBelow`, `fanAboveHumpWideSome`, `fanAboveHumpWideMidValue`, `fanAboveHumpWideMidValues` | DEFINED |
| (none) the table is right for one column, the last column, the middle gap | `fanAboveHumpWide_step_ok`, `fanAboveHumpWide_end_ok`, `fanAboveHumpWide_mid_ok` | PROVED (finite checks by the kernel; at most two passages of each link) |
| (none) one link at its worst weight | `fanAboveHumpWide_gain` | PROVED (hypotheses: at most two passages, weight in `[l, 56/25 l]`, `l ≥ 0`) |
| (none) one of two segments is low; the same between the three sizes | `fanAboveHumpWide_below`; `fanAboveHumpWide_some` | PROVED (hypotheses: `fanAboveHumpWideBelow`, factors `≥ 0` with sum `1`; `fanAboveHumpWideSome`, three factors `≥ 0` with sum `1`, the first or the last one `0`) |
| (none) linear between three sizes | `fanAboveHumpWideAt`; `fanAboveHumpWide_at` | DEFINED; PROVED (hypothesis: size in `[0, 1]`) |
| (none) few passages; the robust price of a walk on one half | `FanAboveHumpWideFew`, `fanAboveHumpWideSum`; `fanAboveHumpWide_sum_congr` | DEFINED; PROVED (hypothesis: equal passages from column `k` on) |
| (none) a move before a walk | `fanAboveHumpWide_cons` | PROVED (hypotheses: a move between the two states, a walk with few passages behind it) |
| (none) the weights of one half; the difference | `FanAboveHumpWideHalf`, `fanAboveHumpWideDiff` | DEFINED |
| (none) **one half** | `fanAboveHumpWide_half` | PROVED (hypotheses: `FanAboveHumpWideHalf`, `s k` the size of the shorter link over the gap, few passages, `P` and the tour in the states of the entry) |
| (none) the robust price on the ladder; two halves and a middle gap | `fanAboveHumpWideTotal`; `fanAboveHumpWide_put` | DEFINED; PROVED (hypotheses: two halves with few passages, a middle gap with at most two passages that fits) |
| (none) the weights of the ladder; choices at the middle gap | `FanAboveHumpWideSizes`; `fanAboveHumpWide_mids` | DEFINED; PROVED (hypothesis: a choice of the list) |
| (none) **the exchange** | `fanAboveHumpWide_exchange` | PROVED (hypotheses: `FanAboveHumpWideSizes` with `p + 1 + r` gaps, `r = p` or `r + 1 = p`, few passages, `P` and the tour as walks on the ladder) |
| (none) a walk of least price | `fanAboveHumpWide_least` | PROVED (hypothesis: there is a walk from `s` to `t` through all nodes with few passages) |
| (none) **the plan** | `fanAboveHumpWide_plan` | PROVED (hypotheses: ladder with `N ≥ 1` gaps, positive, `θ ≤ 56/25`, rungs exactly `2 ^ min(i, N - i)`, in each gap one side link exactly `2 ^ min(j, N - j)` and the other at most that, `x, y ≤ N`, two different nodes) |
| (none) **links and rungs `2 ^ min(j, n - j)`, any `s`, `t`** | `fanAboveHumpWide_ratio` | PROVED (hypotheses: `n ≥ 1`, shorter links in `(0, 2 ^ min(j, n - j)]`, `1 ≤ θ ≤ 56/25`, `x, y ≤ n`, two different nodes) |
| (none) **item (2), with the value `56/25`** | `fanAboveHumpWide_two` | PROVED (the same hypotheses with `2 < θ ≤ 56/25`) |
| (none) links and rungs `2 ^ min(j, n - j)`, `56/25 < ϑ < 941/251` (rest of item (1)) | none | NOT STATED: no rule proved, and no lower bound |
| (none) links `q ^ min(j, n - j)`, `q ≠ 2`, `ϑ > 2` (item (3)) | none | NOT STATED: only the search above |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Links and rungs `2 ^ min(j, n - j)` with `56/25 < ϑ < 941/251`**, for every `s` and `t`: neither a rule with ratio below `2` nor a lower bound.  For `ϑ ≥ 941/251` this family is not treated either.
2. **Links `q ^ min(j, n - j)` with `q ≠ 2`** for `ϑ > 2`.  The table uses that sizes halve.
3. Rungs other than `2 ^ min(i, n - i)`, and gaps in which both side links are shorter than `2 ^ min(j, n - j)`.
4. The ladder with one column (`n = 0`), which has no gap.
5. The growing ladder (another task); graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpWide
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump

/-! ## One column: the price, the table and its check -/

section Numbers

/-- Units of `1/10000`: `a` passages of the robot less `399/200` times `b` passages of a tour, for a link with lower end `1`, at the worst weight in `[1, 56/25]`. -/
def fanAboveHumpWideGain : ℕ → ℕ → ℤ
  | 0, b => -(19950 * b)
  | 1, 0 => 22400
  | 1, b => 10000 - 19950 * b
  | 2, 0 => 44800
  | 2, 1 => 112
  | a, b => 10000 * a - 19950 * b

/-- No passage is free, one costs the first number, two the second one. -/
def fanAboveHumpWidePick (z : ℤ × ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => z.1
  | _ => z.2

/-- **The robust price** of one and of two passages of a rung of size `1`, if the shorter link behind it has the size `0`, `1/2` or `1` times the gap (second argument `0`, `1`, `2`).  The first argument says whether the gap belongs to the growing half. -/
def fanAboveHumpWideRung : Bool → ℕ → ℤ × ℤ
  | false, 0 => (18436, 38778)
  | false, 1 => (16187, 34735)
  | false, _ => (18436, 90000)
  | true, 0 => (17963, 90000)
  | true, 1 => (17001, 90000)
  | true, _ => (17057, 90000)

/-- The same for the longer side link of a gap. -/
def fanAboveHumpWideLong : Bool → ℕ → ℤ × ℤ
  | false, 0 => (18488, 90000)
  | false, 1 => (18301, 90000)
  | false, _ => (20146, 90000)
  | true, 0 => (19475, 34414)
  | true, 1 => (19629, 32908)
  | true, _ => (21443, 33855)

/-- The same for the shorter side link, in units of the size of the gap. -/
def fanAboveHumpWideShort : Bool → ℕ → ℤ × ℤ
  | false, 0 => (-2012, -2012)
  | false, 1 => (10745, 15056)
  | false, _ => (17913, 31319)
  | true, 0 => (142, 142)
  | true, 1 => (13257, 16485)
  | true, _ => (24087, 31630)

/-- The same for the rung of the last column. -/
def fanAboveHumpWideEnd : Bool → ℤ × ℤ
  | false => (18436, 33887)
  | true => (18488, 33426)

/-- The same for the longer link of the middle gap. -/
def fanAboveHumpWideMidLong : ℕ → ℤ × ℤ
  | 0 => (18436, 90000)
  | 1 => (16629, 90000)
  | _ => (9715, 90000)

/-- The same for the shorter link of the middle gap. -/
def fanAboveHumpWideMidShort : ℕ → ℤ × ℤ
  | 0 => (-6690, -6690)
  | 1 => (7242, 14769)
  | _ => (8792, 32216)

/-- The robust price of a move: `a.1` passages of the rung, `a.2.1` of the longer link, `a.2.2` of the shorter one. -/
def fanAboveHumpWidePrice (S : Bool) (j : ℕ) (a : ℕ × ℕ × ℕ) : ℤ :=
  fanAboveHumpRung S * fanAboveHumpWidePick (fanAboveHumpWideRung S j) a.1 + fanAboveHumpWidePick (fanAboveHumpWideLong S j) a.2.1 + fanAboveHumpWidePick (fanAboveHumpWideShort S j) a.2.2

/-- The robust price at the middle gap. -/
def fanAboveHumpWideMidPrice (j x y : ℕ) : ℤ := fanAboveHumpWidePick (fanAboveHumpWideMidLong j) x + fanAboveHumpWidePick (fanAboveHumpWideMidShort j) y

/-- **The table**: `((d, J), (d', J'), φ)` stands for two walks in these states and the bound `φ / 10000` times the size of the next gap.
The arguments: does the gap belong to the growing half; `J` of `P`; the parity and `J` of the tour. -/
def fanAboveHumpWideTable : Bool → Bool → Bool → Bool → List ((Bool × Bool) × (Bool × Bool) × ℤ)
  | false, false, false, false => [((false, false), (false, false), -65), ((false, false), (false, true), -5092), ((false, false), (true, false), 13327), ((false, false), (true, true), -18445), ((false, true), (false, true), -9404), ((true, false), (true, false), 27468), ((true, true), (true, true), -19638)]
  | false, false, false, true => [((false, false), (false, false), 44816), ((false, false), (false, true), 10928), ((false, false), (true, false), 29364), ((false, true), (false, true), 1905), ((false, true), (true, false), 18092), ((true, false), (true, false), 34905), ((true, true), (true, true), 13913)]
  | false, false, true, false => [((false, false), (false, false), 11721), ((false, false), (false, true), -15133), ((false, false), (true, false), -5150), ((false, false), (true, true), -6715), ((false, true), (false, true), -25302), ((false, true), (true, false), -8300), ((true, false), (true, false), 11020), ((true, false), (true, true), -19100), ((true, true), (true, true), -23931)]
  | false, false, true, true => [((false, false), (false, false), 22416), ((false, false), (false, true), 22416), ((false, false), (true, true), 3979), ((false, true), (false, true), 22416), ((true, false), (true, false), 53317), ((true, true), (true, true), -9058)]
  | false, true, false, false => [((false, false), (false, false), 29427), ((false, false), (false, true), 1656), ((false, false), (true, false), 20092), ((false, true), (false, true), -1474), ((false, true), (true, false), 15070), ((true, false), (true, false), 32345)]
  | false, true, false, true => [((false, false), (false, false), 67789), ((false, true), (false, true), 4875), ((false, true), (true, false), 18451)]
  | false, true, true, false => [((false, false), (false, true), 13952), ((false, true), (false, true), -13970), ((false, true), (true, false), -1499), ((false, true), (true, true), -1499), ((true, false), (true, false), 16937)]
  | false, true, true, true => [((false, false), (true, true), 32388), ((false, true), (false, true), 22416), ((false, true), (true, false), 37866), ((true, false), (true, false), 53317)]
  | true, false, false, false => [((false, false), (false, false), -5059), ((false, false), (true, false), 9993), ((false, false), (true, true), -24421), ((false, true), (true, false), 9993), ((true, false), (true, false), 39871), ((true, false), (true, true), 5871)]
  | true, false, false, true => [((false, false), (false, false), 89616), ((false, false), (false, true), 22763), ((false, false), (true, false), 59740), ((false, true), (true, false), 11015), ((true, false), (true, false), 45444), ((true, true), (true, true), 29863)]
  | true, false, true, false => [((false, false), (false, false), 16556), ((false, false), (true, false), -4997), ((false, false), (true, true), -16547), ((false, true), (true, false), -24427), ((true, false), (true, false), 5544), ((true, false), (true, true), -20854)]
  | true, false, true, true => [((false, false), (false, false), 44816), ((false, false), (true, false), 74691), ((false, false), (true, true), 7839), ((false, true), (true, false), 74691), ((true, false), (true, true), 37715), ((true, true), (true, true), -13770)]
  | true, true, false, false => [((false, false), (false, false), 53919), ((false, false), (false, true), -2388), ((false, false), (true, false), 31392), ((false, false), (true, true), 24043), ((false, true), (true, false), 10135), ((true, false), (true, false), 41462)]
  | true, true, false, true => [((false, false), (false, false), 133719), ((false, true), (false, true), 4915), ((true, false), (true, false), 73967)]
  | true, true, true, false => [((false, false), (false, true), 26967), ((false, true), (false, true), -11552), ((false, true), (true, false), -2909), ((true, false), (true, false), 34067), ((true, false), (true, true), 34067), ((true, true), (true, true), 34067)]
  | true, true, true, true => [((false, false), (true, true), 63943), ((false, true), (true, false), 74691)]

/-- The moves of a walk in the state `u` that lead to the state `t`. -/
def fanAboveHumpWideInto (p q r : ℕ) (u t : Bool × Bool) : List (ℕ × ℕ × ℕ) :=
  (fanAboveHumpMoves u.1 u.2 p q r).filter fun a => (fanAboveHumpTurn u.1 p a.1, fanAboveHumpNext (fanAboveHumpMeet u.2 a.1) a.2.1 a.2.2) == t

/-- Twice the bound for the moves `a`, `b` of the two walks, for a shorter link of size `0`, `1/2` and `1`; `c` is the bound behind the gap. -/
def fanAboveHumpWideValue (S : Bool) (p q r n x y : ℕ) (c : ℤ) (a b : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  let z := fun j => 2 * (fanAboveHumpRung S * fanAboveHumpWideGain p n + fanAboveHumpWideGain q x + fanAboveHumpWidePrice S j a + fanAboveHumpWidePrice S j b - 2 * fanAboveHumpWidePrice S j (p, q, r)) + c
  (z 0, z 1 + fanAboveHumpWideGain r y, z 2 + 2 * fanAboveHumpWideGain r y)

/-- These bounds for all moves of the two walks. -/
def fanAboveHumpWideValues (S JP d JT : Bool) (p q r n x y : ℕ) (u v : Bool × Bool) : List (ℤ × ℤ × ℤ) :=
  (fanAboveHumpWideTable S (fanAboveHumpNext (fanAboveHumpMeet JP p) q r) (fanAboveHumpTurn d p n) (fanAboveHumpNext (fanAboveHumpMeet JT n) x y)).flatMap fun e =>
    ((fanAboveHumpWideInto p q r u e.1).flatMap fun a => (fanAboveHumpWideInto p q r v e.2.1).map fun b => fanAboveHumpWideValue S p q r n x y e.2.2 a b) ++
      (fanAboveHumpWideInto p q r u e.2.1).flatMap fun a => (fanAboveHumpWideInto p q r v e.1).map fun b => fanAboveHumpWideValue S p q r n x y e.2.2 a b

/-- Of the segments with these ends, one lies below `c`, or two of them together at each place. -/
def fanAboveHumpWideBelow (l : List (ℤ × ℤ)) (c : ℤ) : Bool :=
  (l.any fun a => decide (a.1 ≤ c) && decide (a.2 ≤ c)) || (l.filter fun a => decide (a.1 ≤ c)).any fun a => (l.filter fun b => decide (b.2 ≤ c)).any fun b => decide ((a.2 - c) * (b.1 - c) ≤ (c - a.1) * (c - b.2))

/-- The same on both halves of `[0, 1]`. -/
def fanAboveHumpWideSome (l : List (ℤ × ℤ × ℤ)) (c : ℤ) : Bool := fanAboveHumpWideBelow (l.map fun z => (z.1, z.2.1)) c && fanAboveHumpWideBelow (l.map fun z => (z.2.1, z.2.2)) c

/-- **The table, one column and the gap behind it.** -/
theorem fanAboveHumpWide_step_ok : ∀ (S JP d JT : Bool) (p q r n x y : Fin 3), fanAboveHumpFits (fanAboveHumpTurn false p p) (fanAboveHumpMeet JP p) q r q r = true → fanAboveHumpFits (fanAboveHumpTurn d p n) (fanAboveHumpMeet JT n) q r x y = true →
    (fanAboveHumpWideTable S JP d JT).all (fun e => fanAboveHumpWideSome (fanAboveHumpWideValues S JP d JT p q r n x y e.1 e.2.1) (2 * e.2.2)) = true := by
  decide +kernel

/-- **The table, the last column.** -/
theorem fanAboveHumpWide_end_ok : ∀ (S JP d JT : Bool) (p n : Fin 3), fanAboveHumpMeet JP p = true → fanAboveHumpTurn d p n = false → fanAboveHumpMeet JT n = true →
    (fanAboveHumpWideTable S JP d JT).all (fun e => (List.range 3).any fun a => (List.range 3).any fun b => fanAboveHumpMeet e.1.2 a && !fanAboveHumpTurn e.1.1 p a && fanAboveHumpMeet e.2.1.2 b && !fanAboveHumpTurn e.2.1.1 p b &&
      decide (fanAboveHumpRung S * (fanAboveHumpWideGain p n + fanAboveHumpWidePick (fanAboveHumpWideEnd S) a + fanAboveHumpWidePick (fanAboveHumpWideEnd S) b - 2 * fanAboveHumpWidePick (fanAboveHumpWideEnd S) p) ≤ e.2.2)) = true := by
  decide +kernel

/-- Twice the bound at the middle gap for the passages `a`, `b` of the two walks. -/
def fanAboveHumpWideMidValue (q r x y : ℕ) (c : ℤ) (a b : ℕ × ℕ) : ℤ × ℤ × ℤ :=
  let z := fun j => 2 * (fanAboveHumpWideGain q x + fanAboveHumpWideMidPrice j a.1 a.2 + fanAboveHumpWideMidPrice j b.1 b.2 - 2 * fanAboveHumpWideMidPrice j q r) + c
  (z 0, z 1 + fanAboveHumpWideGain r y, z 2 + 2 * fanAboveHumpWideGain r y)

/-- These bounds for all choices; `k = 1` if the next gap has half the size, `k = 2` if it has the same size. -/
def fanAboveHumpWideMidValues (k : ℤ) (d : Bool) (q r x y : ℕ) (R L R' L' : Bool) : List (ℤ × ℤ × ℤ) :=
  (fanAboveHumpWideTable false R d R').flatMap fun e => (fanAboveHumpWideTable true L d L').flatMap fun f =>
    (fanAboveHumpMids e.1.1 q r).flatMap fun a => ((fanAboveHumpMids e.2.1.1 q r).filter fun b => a.2.1 == e.1.2 && b.2.1 == e.2.1.2 && ((f.1 == (e.1.1, a.2.2) && f.2.1 == (e.2.1.1, b.2.2)) || (f.2.1 == (e.1.1, a.2.2) && f.1 == (e.2.1.1, b.2.2)))).map fun b =>
      fanAboveHumpWideMidValue q r x y (k * e.2.2 + f.2.2) a.1 b.1

/-- **The table, the middle gap.** -/
theorem fanAboveHumpWide_mid_ok : ∀ (o d R L R' L' : Bool) (q r x y : Fin 3), fanAboveHumpMid false q r q r R L = true → fanAboveHumpMid d q r x y R' L' = true →
    fanAboveHumpWideSome (fanAboveHumpWideMidValues (if o then 2 else 1) d q r x y R L R' L') 0 = true := by
  decide +kernel

end Numbers

/-! ## One half of the ladder -/

section Half

variable {n₀ n : ℕ → ℕ} {m₀ m : Bool → ℕ → ℕ} {ρ w : ℕ → ℝ} {σ v : Bool → ℕ → ℝ} {S : Bool} {l s : ℕ → ℝ} {h : ℕ → Bool}

/-- The worst weight of a link. -/
theorem fanAboveHumpWide_gain {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) {l z : ℝ} (_l0 : 0 ≤ l) (h1 : l ≤ z) (h2 : z ≤ 56 / 25 * l) : 10000 * (a * z - 399 / 200 * (b * z)) ≤ (fanAboveHumpWideGain a b : ℝ) * l := by
  interval_cases a <;> interval_cases b <;> simp only [fanAboveHumpWideGain] <;> push_cast <;> linarith

/-- One of the segments is low enough at a given place. -/
theorem fanAboveHumpWide_below {L : List (ℤ × ℤ)} {c : ℤ} (h : fanAboveHumpWideBelow L c = true) {s t : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) (st : s + t = 1) : ∃ a ∈ L, s * (a.1 : ℝ) + t * (a.2 : ℝ) ≤ c := by
  simp only [fanAboveHumpWideBelow, Bool.or_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain rfl : s = 1 - t := by linarith
  rcases h with ⟨a, ha, h1, h2⟩ | ⟨a, ⟨ha, h1⟩, b, ⟨hb, h2⟩, h3⟩
  · have h1 : (a.1 : ℝ) ≤ c := by exact_mod_cast h1
    have h2 : (a.2 : ℝ) ≤ c := by exact_mod_cast h2
    exact ⟨a, ha, by nlinarith⟩
  · have h1 : (a.1 : ℝ) ≤ c := by exact_mod_cast h1
    have h2 : (b.2 : ℝ) ≤ c := by exact_mod_cast h2
    have h3 : ((a.2 : ℝ) - c) * (b.1 - c) ≤ (c - a.1) * (c - b.2) := by exact_mod_cast h3
    by_contra hc
    push Not at hc
    have A := hc a ha
    have B := hc b hb
    have A' : (1 - t) * ((c : ℝ) - a.1) < t * (a.2 - c) := by linarith
    have B' : t * ((c : ℝ) - b.2) < (1 - t) * (b.1 - c) := by linarith
    have := mul_lt_mul'' A' B' (mul_nonneg s0 (by linarith)) (mul_nonneg t0 (by linarith))
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg s0 t0)
    linarith

/-- **Between the breakpoints**: the function on `[0, 1]` that has the values `f 0`, `f 1`, `f 2` at `0`, `1/2`, `1` and is linear between them. -/
noncomputable def fanAboveHumpWideAt (s : ℝ) (f : ℕ → ℝ) : ℝ := max (1 - 2 * s) 0 * f 0 + (1 - max (1 - 2 * s) 0 - max (2 * s - 1) 0) * f 1 + max (2 * s - 1) 0 * f 2

/-- The three factors, for `0 ≤ s ≤ 1`. -/
theorem fanAboveHumpWide_at {z : ℝ} (s0 : 0 ≤ z) (s1 : z ≤ 1) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 1 - a - b ∧ (a = 0 ∨ b = 0) ∧ 2 * z = 1 - a + b ∧ ∀ f, fanAboveHumpWideAt z f = a * f 0 + (1 - a - b) * f 1 + b * f 2 := by
  refine ⟨max (1 - 2 * z) 0, max (2 * z - 1) 0, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, fun f => rfl⟩
  all_goals
    rcases le_total (2 * z) 1 with c | c
    · simp only [max_eq_left (show 0 ≤ 1 - 2 * z by linarith), max_eq_right (show 2 * z - 1 ≤ 0 by linarith)]
      first | linarith | exact Or.inr trivial
    · simp only [max_eq_right (show 1 - 2 * z ≤ 0 by linarith), max_eq_left (show 0 ≤ 2 * z - 1 by linarith)]
      first | linarith | exact Or.inl trivial

/-- One of the choices is good for the size of the shorter link. -/
theorem fanAboveHumpWide_some {L : List (ℤ × ℤ × ℤ)} {c : ℤ} (h : fanAboveHumpWideSome L c = true) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ab : 0 ≤ 1 - a - b) (z : a = 0 ∨ b = 0) : ∃ e ∈ L, a * (e.1 : ℝ) + (1 - a - b) * (e.2.1 : ℝ) + b * (e.2.2 : ℝ) ≤ c := by
  simp only [fanAboveHumpWideSome, Bool.and_eq_true] at h
  rcases z with rfl | rfl
  · obtain ⟨e, he, hle⟩ := fanAboveHumpWide_below h.2 ab b0 (by ring)
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    exact ⟨e, he', by linarith⟩
  · obtain ⟨e, he, hle⟩ := fanAboveHumpWide_below h.1 a0 ab (by ring)
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    exact ⟨e, he', by linarith⟩

/-- At most two passages of each link. -/
def FanAboveHumpWideFew (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : Prop := (∀ i, n i ≤ 2) ∧ ∀ a j, m a j ≤ 2

/-- **The robust price of a walk on a half**: `l k` is the size of the gap behind column `k`, `s k` times this the size of its shorter link, and `h k` the side of the longer one. -/
noncomputable def fanAboveHumpWideSum (S : Bool) (l s : ℕ → ℝ) (h : ℕ → Bool) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, k => l k * ((fanAboveHumpRung S : ℝ) * (fanAboveHumpWidePick (fanAboveHumpWideEnd S) (n k) : ℝ))
  | r + 1, k => l k * fanAboveHumpWideAt (s k) (fun j => (fanAboveHumpWidePrice S j (n k, m (h k) k, m (!h k) k) : ℝ)) + fanAboveHumpWideSum S l s h n m r (k + 1)

/-- Only the passages from column `k` on matter. -/
theorem fanAboveHumpWide_sum_congr {n' : ℕ → ℕ} {m' : Bool → ℕ → ℕ} : ∀ (r k : ℕ), (∀ i, k ≤ i → i ≤ k + r → n i = n' i) → (∀ a i, k ≤ i → i < k + r → m a i = m' a i) → fanAboveHumpWideSum S l s h n m r k = fanAboveHumpWideSum S l s h n' m' r k
  | 0, k, h1, h2 => by
    unfold fanAboveHumpWideSum
    rw [h1 k le_rfl le_rfl]
  | r + 1, k, h1, h2 => by
    unfold fanAboveHumpWideSum
    rw [h1 k le_rfl (by omega), h2 (h k) k le_rfl (by omega), h2 (!h k) k le_rfl (by omega), fanAboveHumpWide_sum_congr r (k + 1) (fun i a b => h1 i (by omega) (by omega)) (fun a i b e => h2 a i (by omega) (by omega))]

/-- **A move put before a walk.** -/
theorem fanAboveHumpWide_cons {r k : ℕ} {u t : Bool × Bool} {A : ℕ × ℕ × ℕ} (hA : A ∈ fanAboveHumpWideInto (n₀ k) (m₀ (h k) k) (m₀ (!h k) k) u t) (f : FanAboveHumpWideFew n m)
    (hX : fanAboveHumpTail n₀ m₀ n m r (k + 1) t.1 t.2) :
    ∃ n' m', fanAboveHumpTail n₀ m₀ n' m' (r + 1) k u.1 u.2 ∧ FanAboveHumpWideFew n' m' ∧ fanAboveHumpWideSum S l s h n' m' (r + 1) k = l k * fanAboveHumpWideAt (s k) (fun j => (fanAboveHumpWidePrice S j A : ℝ)) + fanAboveHumpWideSum S l s h n m r (k + 1) := by
  obtain ⟨hA1, ht⟩ := List.mem_filter.1 hA
  obtain ⟨hA2, ok⟩ := List.mem_filter.1 hA1
  rw [beq_iff_eq] at ht
  subst ht
  have small : A.1 ≤ 2 ∧ A.2.1 ≤ 2 ∧ A.2.2 ≤ 2 := by
    have all : ∀ a ∈ fanAboveHumpAll, a.1 ≤ 2 ∧ a.2.1 ≤ 2 ∧ a.2.2 ≤ 2 := by decide
    exact all A hA2
  refine ⟨fun i => if i = k then A.1 else n i, fun a i => if i = k then (if a = h k then A.2.1 else A.2.2) else m a i, ⟨?_, ?_⟩, ⟨fun i => ?_, fun a i => ?_⟩, ?_⟩
  · cases e : h k
    · simpa [e] using ok
    · rw [fanAboveHump_fits_swap]; simpa [e] using ok
  · refine fanAboveHump_tail_congr r (k + 1) _ _ (fun i h1 h2 => ?_) (fun a i h1 h2 => ?_) ?_ (n := n) (m := m)
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega)]
    · cases e : h k
      · simpa using hX
      · rw [fanAboveHump_next_swap]; simpa using hX
  · dsimp only
    split_ifs
    exacts [small.1, f.1 i]
  · dsimp only
    split_ifs
    exacts [small.2.1, small.2.2, f.2 a i]
  · rw [fanAboveHumpWideSum, ← fanAboveHumpWide_sum_congr r (k + 1) (n := n) (m := m) (fun i h1 h2 => by rw [ite_eq_right (by omega)]) (fun a i h1 h2 => by rw [ite_eq_right (by omega)])]
    simp

/-- **The weights of one half** with `N` gaps: the sizes as in `FanAboveHumpHalf`, and weights up to `56/25` times the lower ends. -/
structure FanAboveHumpWideHalf (S : Bool) (N : ℕ) (l : ℕ → ℝ) (h : ℕ → Bool) (ρ w : ℕ → ℝ) (σ v : Bool → ℕ → ℝ) : Prop where
  sizes : FanAboveHumpHalf S N l h ρ ρ σ σ
  rung_ok : ∀ k ≤ N, ρ k ≤ w k ∧ w k ≤ 56 / 25 * ρ k
  side_ok : ∀ a, ∀ k < N, σ a k ≤ v a k ∧ v a k ≤ 56 / 25 * σ a k

/-- What the robot on `P` pays less `399/200` times the tour, and the robust prices of two other walks against that of `P`. -/
noncomputable def fanAboveHumpWideDiff (p t p' x y : ℝ) : ℝ := 10000 * (p - 399 / 200 * t) + (x + y - 2 * p')

/-- **One half**: for all entries of the table there are two walks that pay for the bound. -/
theorem fanAboveHumpWide_half {N : ℕ} (H : FanAboveHumpWideHalf S N l h ρ w σ v) (hs : ∀ k < N, s k = σ (!h k) k / l k) (p1 : FanAboveHumpWideFew n₀ m₀) (t1 : FanAboveHumpWideFew n m) : ∀ (r k : ℕ) (JP d JT : Bool), k + r = N →
    fanAboveHumpTail n₀ m₀ n₀ m₀ r k false JP → fanAboveHumpTail n₀ m₀ n m r k d JT → ∀ e ∈ fanAboveHumpWideTable S JP d JT,
    ∃ nx mx ny my, (fanAboveHumpTail n₀ m₀ nx mx r k e.1.1 e.1.2 ∧ FanAboveHumpWideFew nx mx) ∧ (fanAboveHumpTail n₀ m₀ ny my r k e.2.1.1 e.2.1.2 ∧ FanAboveHumpWideFew ny my) ∧
      fanAboveHumpWideDiff (fanAboveHumpCost w v n₀ m₀ r k) (fanAboveHumpCost w v n m r k) (fanAboveHumpWideSum S l s h n₀ m₀ r k) (fanAboveHumpWideSum S l s h nx mx r k) (fanAboveHumpWideSum S l s h ny my r k) ≤ (e.2.2 : ℝ) * l k
  | 0, k, JP, d, JT, hk, hP, hT, e, he => by
    unfold fanAboveHumpTail at hP hT
    have key := List.all_eq_true.1 (fanAboveHumpWide_end_ok S JP d JT ⟨n₀ k, by have := p1.1 k; omega⟩ ⟨n k, by have := t1.1 k; omega⟩ hP.2 hT.1 hT.2) e he
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at key
    obtain ⟨a, a3, b, b3, ⟨⟨⟨a1, a2⟩, b1⟩, b2⟩, c⟩ := key
    refine ⟨fun _ => a, fun _ _ => 0, fun _ => b, fun _ _ => 0, ⟨⟨a2, a1⟩, fun _ => Nat.le_of_lt_succ a3, fun _ _ => Nat.zero_le _⟩, ⟨⟨b2, b1⟩, fun _ => Nat.le_of_lt_succ b3, fun _ _ => Nat.zero_le _⟩, ?_⟩
    have l0 := H.sizes.pos k
    have R := H.sizes.rung k (by omega)
    have R0 : (0 : ℝ) ≤ fanAboveHumpRung S := by unfold fanAboveHumpRung; split_ifs <;> norm_num
    obtain ⟨w1, w2⟩ := H.rung_ok k (by omega)
    have g := fanAboveHumpWide_gain (p1.1 k) (t1.1 k) (by rw [R]; positivity) w1 w2
    have c' : (fanAboveHumpRung S : ℝ) * (fanAboveHumpWideGain (n₀ k) (n k) + fanAboveHumpWidePick (fanAboveHumpWideEnd S) a + fanAboveHumpWidePick (fanAboveHumpWideEnd S) b - 2 * fanAboveHumpWidePick (fanAboveHumpWideEnd S) (n₀ k)) ≤ e.2.2 := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_right c' l0.le
    unfold fanAboveHumpWideDiff fanAboveHumpCost fanAboveHumpWideSum
    rw [R] at g
    linarith
  | r + 1, k, JP, d, JT, hk, hP, hT, e, he => by
    obtain ⟨P1, P2⟩ := hP
    obtain ⟨T1, T2⟩ := hT
    -- the longer link first
    have sw : ∀ (d J : Bool) (g : Bool → ℕ → ℕ), fanAboveHumpFits d J (m₀ false k) (m₀ true k) (g false k) (g true k) = fanAboveHumpFits d J (m₀ (h k) k) (m₀ (!h k) k) (g (h k) k) (g (!h k) k) := fun d J g => by
      cases h k
      · rfl
      · exact fanAboveHump_fits_swap _ _ _ _ _ _
    have nx : ∀ (J : Bool) (g : Bool → ℕ → ℕ), fanAboveHumpNext J (g false k) (g true k) = fanAboveHumpNext J (g (h k) k) (g (!h k) k) := fun J g => by
      cases h k
      · rfl
      · exact fanAboveHump_next_swap _ _ _
    rw [sw] at P1 T1
    rw [nx] at P2 T2
    have key := List.all_eq_true.1 (fanAboveHumpWide_step_ok S JP d JT ⟨n₀ k, by have := p1.1 k; omega⟩ ⟨m₀ (h k) k, by have := p1.2 (h k) k; omega⟩ ⟨m₀ (!h k) k, by have := p1.2 (!h k) k; omega⟩
      ⟨n k, by have := t1.1 k; omega⟩ ⟨m (h k) k, by have := t1.2 (h k) k; omega⟩ ⟨m (!h k) k, by have := t1.2 (!h k) k; omega⟩ P1 T1) e he
    have l0 := H.sizes.pos k
    obtain ⟨s0, s1⟩ := H.sizes.short k (by omega)
    have sk := hs k (by omega)
    obtain ⟨a, b, a0, b0, ab, z0, sab, at'⟩ := fanAboveHumpWide_at (z := s k) (by rw [sk]; positivity) (by rw [sk]; exact (div_le_one l0).2 s1)
    obtain ⟨z, hz, hle⟩ := fanAboveHumpWide_some key a0 b0 ab z0
    have P2' : fanAboveHumpTail n₀ m₀ n₀ m₀ r (k + 1) false (fanAboveHumpNext (fanAboveHumpMeet JP (n₀ k)) (m₀ (h k) k) (m₀ (!h k) k)) := by
      have : fanAboveHumpTurn false (n₀ k) (n₀ k) = false := by
        unfold fanAboveHumpTurn
        rw [show (n₀ k + n₀ k) % 2 = 0 by omega]; rfl
      rwa [this] at P2
    obtain ⟨A, B, f, u, u', hA, hB, rfl, nx', mx', ny', my', X, Y, ih⟩ : ∃ (A B : ℕ × ℕ × ℕ) (f : (Bool × Bool) × (Bool × Bool) × ℤ) (u u' : Bool × Bool), A ∈ fanAboveHumpWideInto (n₀ k) (m₀ (h k) k) (m₀ (!h k) k) e.1 u ∧ B ∈ fanAboveHumpWideInto (n₀ k) (m₀ (h k) k) (m₀ (!h k) k) e.2.1 u' ∧
        z = fanAboveHumpWideValue S (n₀ k) (m₀ (h k) k) (m₀ (!h k) k) (n k) (m (h k) k) (m (!h k) k) f.2.2 A B ∧ ∃ nx mx ny my, (fanAboveHumpTail n₀ m₀ nx mx r (k + 1) u.1 u.2 ∧ FanAboveHumpWideFew nx mx) ∧ (fanAboveHumpTail n₀ m₀ ny my r (k + 1) u'.1 u'.2 ∧ FanAboveHumpWideFew ny my) ∧
        fanAboveHumpWideDiff (fanAboveHumpCost w v n₀ m₀ r (k + 1)) (fanAboveHumpCost w v n m r (k + 1)) (fanAboveHumpWideSum S l s h n₀ m₀ r (k + 1)) (fanAboveHumpWideSum S l s h nx mx r (k + 1)) (fanAboveHumpWideSum S l s h ny my r (k + 1)) ≤ (f.2.2 : ℝ) * l (k + 1) := by
      simp only [fanAboveHumpWideValues, List.mem_flatMap, List.mem_append, List.mem_map] at hz
      obtain ⟨f, hf, ⟨A, hA, B, hB, hz⟩ | ⟨A, hA, B, hB, hz⟩⟩ := hz
      · exact ⟨A, B, f, _, _, hA, hB, hz.symm, fanAboveHumpWide_half H hs p1 t1 r (k + 1) _ _ _ (by omega) P2' T2 f hf⟩
      · obtain ⟨nx', mx', ny', my', X, Y, ih⟩ := fanAboveHumpWide_half H hs p1 t1 r (k + 1) _ _ _ (by omega) P2' T2 f hf
        refine ⟨A, B, f, _, _, hA, hB, hz.symm, ny', my', nx', mx', Y, X, ?_⟩
        unfold fanAboveHumpWideDiff at ih ⊢
        linarith
    obtain ⟨n1, m1, X1, X3, X2⟩ := fanAboveHumpWide_cons (S := S) (l := l) (s := s) hA X.2 X.1
    obtain ⟨n2, m2, Y1, Y3, Y2⟩ := fanAboveHumpWide_cons (S := S) (l := l) (s := s) hB Y.2 Y.1
    refine ⟨n1, m1, n2, m2, ⟨X1, X3⟩, ⟨Y1, Y3⟩, ?_⟩
    rw [X2, Y2]
    have R := H.sizes.rung k (by omega)
    have R0 : (0 : ℝ) ≤ fanAboveHumpRung S := by unfold fanAboveHumpRung; split_ifs <;> norm_num
    obtain ⟨w1, w2⟩ := H.rung_ok k (by omega)
    have L := H.sizes.long k (by omega)
    obtain ⟨a1, a2⟩ := H.side_ok (h k) k (by omega)
    obtain ⟨b1, b2⟩ := H.side_ok (!h k) k (by omega)
    have g1 := fanAboveHumpWide_gain (p1.1 k) (t1.1 k) (by rw [R]; positivity) w1 w2
    have g2 := fanAboveHumpWide_gain (p1.2 (h k) k) (t1.2 (h k) k) (by rw [L]; positivity) a1 a2
    have g3 := fanAboveHumpWide_gain (p1.2 (!h k) k) (t1.2 (!h k) k) s0 b1 b2
    rw [H.sizes.half k] at ih
    have hle' := mul_le_mul_of_nonneg_right hle l0.le
    simp only [fanAboveHumpWideValue] at hle'
    push_cast at hle'
    have e1 : σ (!h k) k = (1 - a + b) / 2 * l k := by
      rw [← sab, sk]; field_simp
    unfold fanAboveHumpWideDiff at ih ⊢
    simp only [fanAboveHumpCost, fanAboveHumpWideSum, at']
    rw [fanAboveHump_sides (h k) fun a => (m₀ a k : ℝ) * v a k, fanAboveHump_sides (h k) fun a => (m a k : ℝ) * v a k]
    rw [e1] at g3
    rw [R] at g1
    rw [L] at g2
    linarith

end Half

/-! ## The whole ladder -/

section Whole

variable {n₀ n : ℕ → ℕ} {m₀ m : Bool → ℕ → ℕ} {ρ w : ℕ → ℝ} {σ v : Bool → ℕ → ℝ} {p r : ℕ} {h : ℕ → Bool}

/-- **The robust price of a walk on the ladder** with the middle gap `p`, `r` gaps behind it and `p` before it; it depends only on the lower ends. -/
noncomputable def fanAboveHumpWideTotal (p r : ℕ) (h : ℕ → Bool) (σ : Bool → ℕ → ℝ) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℝ :=
  2 ^ p * fanAboveHumpWideAt (σ (!h p) p / 2 ^ p) (fun j => (fanAboveHumpWideMidPrice j (m (h p) p) (m (!h p) p) : ℝ)) +
    fanAboveHumpWideSum false (fun k => 2 ^ r / 2 ^ k) (fun k => fanAboveHumpOut p (σ (!fanAboveHumpOut p h k)) k / (2 ^ r / 2 ^ k)) (fanAboveHumpOut p h) (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 +
    fanAboveHumpWideSum true (fun k => 2 ^ p / 2 / 2 ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (2 ^ p / 2 / 2 ^ k)) (fanAboveHumpInSide p h) (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0

/-- **Two halves and a middle gap** are a walk. -/
theorem fanAboveHumpWide_put {d R L : Bool} {x y : ℕ} {nR nL : ℕ → ℕ} {mR mL : Bool → ℕ → ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hm : fanAboveHumpMid d (m₀ (h p) p) (m₀ (!h p) p) x y R L = true)
    (hR : fanAboveHumpTail (fanAboveHumpOut p n₀) (fun a => fanAboveHumpOut p (m₀ a)) nR mR r 0 d R ∧ FanAboveHumpWideFew nR mR) (hL : fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) nL mL p 0 d L ∧ FanAboveHumpWideFew nL mL) :
    ∃ n m, (∀ a j, m a j ≠ 0 → j < p + 1 + r) ∧ (∀ i, n i ≠ 0 → i ≤ p + 1 + r) ∧ FanAboveHumpWhole p r (h p) n₀ m₀ n m d ∧ FanAboveHumpWideFew n m ∧
      fanAboveHumpWideTotal p r h σ n m = 2 ^ p * fanAboveHumpWideAt (σ (!h p) p / 2 ^ p) (fun j => (fanAboveHumpWideMidPrice j x y : ℝ)) +
        fanAboveHumpWideSum false (fun k => 2 ^ r / 2 ^ k) (fun k => fanAboveHumpOut p (σ (!fanAboveHumpOut p h k)) k / (2 ^ r / 2 ^ k)) (fanAboveHumpOut p h) nR mR r 0 +
        fanAboveHumpWideSum true (fun k => 2 ^ p / 2 / 2 ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (2 ^ p / 2 / 2 ^ k)) (fanAboveHumpInSide p h) nL mL p 0 := by
  set n : ℕ → ℕ := fun j => if j ≤ p then nL (p - j) else if j ≤ p + 1 + r then nR (j - p - 1) else 0 with hn
  set m : Bool → ℕ → ℕ := fun a j => if j < p then mL a (p - 1 - j) else if j = p then (if a = h p then x else y) else if j < p + 1 + r then mR a (j - p - 1) else 0 with hm'
  have o1 : ∀ i, 0 ≤ i → i ≤ 0 + r → nR i = fanAboveHumpOut p n i := fun i _ hi => by
    simp only [hn, fanAboveHumpOut]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show p + 1 + i - p - 1 = i by omega]
  have o2 : ∀ a i, 0 ≤ i → i < 0 + r → mR a i = fanAboveHumpOut p (m a) i := fun a i _ hi => by
    simp only [hm', fanAboveHumpOut]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show p + 1 + i - p - 1 = i by omega]
  have o3 : ∀ i, 0 ≤ i → i ≤ 0 + p → nL i = fanAboveHumpIn p n i := fun i _ hi => by
    simp only [hn, fanAboveHumpIn]
    rw [ite_eq_left (by omega), show p - (p - i) = i by omega]
  have o4 : ∀ a i, 0 ≤ i → i < 0 + p → mL a i = fanAboveHumpInSide p (m a) i := fun a i _ hi => by
    simp only [hm', fanAboveHumpInSide]
    rw [ite_eq_left (by omega), show p - 1 - (p - 1 - i) = i by omega]
  have e1 : m (h p) p = x := by simp [hm']
  have e2 : m (!h p) p = y := by simp [hm']
  refine ⟨n, m, fun a j hj => ?_, fun i hi => ?_, ⟨R, L, by rw [e1, e2]; exact hm, fanAboveHump_tail_congr r 0 d R o1 o2 hR.1, fanAboveHump_tail_congr p 0 d L o3 o4 hL.1⟩, ⟨fun i => ?_, fun a i => ?_⟩, ?_⟩
  · by_contra hc
    exact hj (by simp only [hm']; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
  · by_contra hc
    exact hi (by simp only [hn]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
  · simp only [hn]
    split_ifs
    exacts [hL.2.1 _, hR.2.1 _, Nat.zero_le _]
  · simp only [hm']
    split_ifs
    exacts [hL.2.2 _ _, hx, hy, hR.2.2 _ _, Nat.zero_le _]
  · unfold fanAboveHumpWideTotal
    rw [← fanAboveHumpWide_sum_congr r 0 o1 o2, ← fanAboveHumpWide_sum_congr p 0 o3 o4, e1, e2]

/-- **The weights of the ladder**: the sizes as in `FanAboveHumpSizes`, and weights up to `56/25` times the lower ends. -/
structure FanAboveHumpWideSizes (N : ℕ) (h : ℕ → Bool) (ρ w : ℕ → ℝ) (σ v : Bool → ℕ → ℝ) : Prop where
  sizes : FanAboveHumpSizes N h ρ ρ σ σ
  rung_ok : ∀ i ≤ N, ρ i ≤ w i ∧ w i ≤ 56 / 25 * ρ i
  side_ok : ∀ a, ∀ j < N, σ a j ≤ v a j ∧ v a j ≤ 56 / 25 * σ a j

/-- The choices at the middle gap have at most two passages. -/
theorem fanAboveHumpWide_mids {d : Bool} {q r : ℕ} {A : (ℕ × ℕ) × (Bool × Bool)} (h : A ∈ fanAboveHumpMids d q r) : A.1.1 ≤ 2 ∧ A.1.2 ≤ 2 := by
  have h := (List.mem_filter.1 h).1
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨x, hx, y, hy, rfl | rfl | rfl⟩ := h <;> exact ⟨Nat.le_of_lt_succ hx, Nat.le_of_lt_succ hy⟩

/-- **The exchange**: for a walk `P` and a tour there are two other walks whose robust prices pay for the difference. -/
theorem fanAboveHumpWide_exchange (H : FanAboveHumpWideSizes (p + 1 + r) h ρ w σ v) (hr : r = p ∨ r + 1 = p) (p1 : FanAboveHumpWideFew n₀ m₀) (t1 : FanAboveHumpWideFew n m) {d : Bool}
    (hP : FanAboveHumpWhole p r (h p) n₀ m₀ n₀ m₀ false) (hT : FanAboveHumpWhole p r (h p) n₀ m₀ n m d) :
    ∃ nx mx ny my dx dy, ((∀ a j, mx a j ≠ 0 → j < p + 1 + r) ∧ (∀ i, nx i ≠ 0 → i ≤ p + 1 + r) ∧ FanAboveHumpWhole p r (h p) n₀ m₀ nx mx dx ∧ FanAboveHumpWideFew nx mx) ∧ ((∀ a j, my a j ≠ 0 → j < p + 1 + r) ∧ (∀ i, ny i ≠ 0 → i ≤ p + 1 + r) ∧ FanAboveHumpWhole p r (h p) n₀ m₀ ny my dy ∧ FanAboveHumpWideFew ny my) ∧
      fanAboveHumpWideDiff (fanAboveHumpTotal p r w v n₀ m₀) (fanAboveHumpTotal p r w v n m) (fanAboveHumpWideTotal p r h σ n₀ m₀) (fanAboveHumpWideTotal p r h σ nx mx) (fanAboveHumpWideTotal p r h σ ny my) ≤ 0 := by
  obtain ⟨R, L, P1, P2, P3⟩ := hP
  obtain ⟨R', L', T1, T2, T3⟩ := hT
  obtain ⟨o, ho⟩ : ∃ o : Bool, o = decide (r = p) := ⟨_, rfl⟩
  have key := fanAboveHumpWide_mid_ok o d R L R' L' ⟨m₀ (h p) p, by have := p1.2 (h p) p; omega⟩ ⟨m₀ (!h p) p, by have := p1.2 (!h p) p; omega⟩ ⟨m (h p) p, by have := t1.2 (h p) p; omega⟩ ⟨m (!h p) p, by have := t1.2 (!h p) p; omega⟩ P1 T1
  have l0 : (0 : ℝ) < 2 ^ p := by positivity
  have mp : min p (p + 1 + r - p) = p := by omega
  have long := H.sizes.long p (by omega)
  obtain ⟨s0, s1⟩ := H.sizes.short p (by omega)
  rw [mp] at long s1
  obtain ⟨a, b, a0, b0, ab, z0, sab, at'⟩ := fanAboveHumpWide_at (z := σ (!h p) p / 2 ^ p) (by positivity) ((div_le_one l0).2 s1)
  obtain ⟨z, hz, hle⟩ := fanAboveHumpWide_some key a0 b0 ab z0
  simp only [fanAboveHumpWideMidValues, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨e, he, f, hf, A, hA, B, ⟨hB, ⟨c1, c2⟩, hs⟩, rfl⟩ := hz
  have mA := (List.mem_filter.1 hA).2
  have mB := (List.mem_filter.1 hB).2
  obtain ⟨A1, A2⟩ := fanAboveHumpWide_mids hA
  obtain ⟨B1, B2⟩ := fanAboveHumpWide_mids hB
  have Ho : FanAboveHumpWideHalf false r (fun k => 2 ^ r / 2 ^ k) (fanAboveHumpOut p h) (fanAboveHumpOut p ρ) (fanAboveHumpOut p w) (fun a => fanAboveHumpOut p (σ a)) (fun a => fanAboveHumpOut p (v a)) :=
    ⟨H.sizes.out (by omega), fun k hk => H.rung_ok _ (by omega), fun a k hk => H.side_ok a _ (by omega)⟩
  have Hi : FanAboveHumpWideHalf true p (fun k => 2 ^ p / 2 / 2 ^ k) (fanAboveHumpInSide p h) (fanAboveHumpIn p ρ) (fanAboveHumpIn p w) (fun a => fanAboveHumpInSide p (σ a)) (fun a => fanAboveHumpInSide p (v a)) :=
    ⟨H.sizes.into (by omega), fun k hk => H.rung_ok _ (by omega), fun a k hk => H.side_ok a _ (by omega)⟩
  obtain ⟨n1, m1, n2, m2, X1, Y1, ih1⟩ := fanAboveHumpWide_half (s := fun k => fanAboveHumpOut p (σ (!fanAboveHumpOut p h k)) k / (2 ^ r / 2 ^ k)) (n₀ := fanAboveHumpOut p n₀) (m₀ := fun a => fanAboveHumpOut p (m₀ a)) (n := fanAboveHumpOut p n) (m := fun a => fanAboveHumpOut p (m a)) Ho (fun _ _ => rfl)
    ⟨fun k => p1.1 _, fun a k => p1.2 a _⟩ ⟨fun k => t1.1 _, fun a k => t1.2 a _⟩ r 0 _ _ _ (by omega) P2 T2 e he
  obtain ⟨n3, m3, n4, m4, X2, Y2, ih2⟩ : ∃ nx mx ny my, (fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) nx mx p 0 e.1.1 A.2.2 ∧ FanAboveHumpWideFew nx mx) ∧ (fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) ny my p 0 e.2.1.1 B.2.2 ∧ FanAboveHumpWideFew ny my) ∧
      fanAboveHumpWideDiff (fanAboveHumpCost (fanAboveHumpIn p w) (fun a => fanAboveHumpInSide p (v a)) (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) p 0) (fanAboveHumpCost (fanAboveHumpIn p w) (fun a => fanAboveHumpInSide p (v a)) (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0)
        (fanAboveHumpWideSum true (fun k => 2 ^ p / 2 / 2 ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (2 ^ p / 2 / 2 ^ k)) (fanAboveHumpInSide p h) (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) p 0)
        (fanAboveHumpWideSum true (fun k => 2 ^ p / 2 / 2 ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (2 ^ p / 2 / 2 ^ k)) (fanAboveHumpInSide p h) nx mx p 0)
        (fanAboveHumpWideSum true (fun k => 2 ^ p / 2 / 2 ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (2 ^ p / 2 / 2 ^ k)) (fanAboveHumpInSide p h) ny my p 0) ≤ (f.2.2 : ℝ) * (2 ^ p / 2 / 2 ^ 0) := by
    obtain ⟨nx, mx, ny, my, X, Y, ih⟩ := fanAboveHumpWide_half (s := fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (2 ^ p / 2 / 2 ^ k)) (n₀ := fanAboveHumpIn p n₀) (m₀ := fun a => fanAboveHumpInSide p (m₀ a)) (n := fanAboveHumpIn p n) (m := fun a => fanAboveHumpInSide p (m a)) Hi (fun _ _ => rfl)
      ⟨fun k => p1.1 _, fun a k => p1.2 a _⟩ ⟨fun k => t1.1 _, fun a k => t1.2 a _⟩ p 0 _ _ _ (by omega) P3 T3 f hf
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at X; rw [h2] at Y
      exact ⟨nx, mx, ny, my, X, Y, ih⟩
    · rw [h2] at X; rw [h1] at Y
      refine ⟨ny, my, nx, mx, Y, X, ?_⟩
      unfold fanAboveHumpWideDiff at ih ⊢
      linarith
  rw [c1] at mA; rw [c2] at mB
  obtain ⟨nx, mx, x1, x2, x3, x5, x4⟩ := fanAboveHumpWide_put (σ := σ) A1 A2 mA X1 X2
  obtain ⟨ny, my, y1, y2, y3, y5, y4⟩ := fanAboveHumpWide_put (σ := σ) B1 B2 mB Y1 Y2
  refine ⟨nx, mx, ny, my, _, _, ⟨x1, x2, x3, x5⟩, ⟨y1, y2, y3, y5⟩, ?_⟩
  rw [x4, y4]
  obtain ⟨g1, g2⟩ := H.side_ok (h p) p (by omega)
  obtain ⟨g3, g4⟩ := H.side_ok (!h p) p (by omega)
  have G1 := fanAboveHumpWide_gain (p1.2 (h p) p) (t1.2 (h p) p) (by rw [long]; positivity) g1 g2
  have G2 := fanAboveHumpWide_gain (p1.2 (!h p) p) (t1.2 (!h p) p) s0 g3 g4
  have hle' := mul_le_mul_of_nonneg_right hle l0.le
  simp only [fanAboveHumpWideMidValue] at hle'
  push_cast at hle'
  have e1 : σ (!h p) p = (1 - a + b) / 2 * 2 ^ p := by
    rw [← sab]; field_simp
  have size : (2 : ℝ) ^ r / 2 ^ 0 = (if o then 2 else 1) * (2 ^ p / 2) := by
    rcases hr with rfl | rfl
    · simp only [ho, decide_true, ite_true]; ring
    · simp only [ho, show (r = r + 1) = False by simp, decide_false, Bool.false_eq_true, ite_false]; rw [pow_succ]; ring
  rw [size] at ih1
  unfold fanAboveHumpWideDiff at ih1 ih2 ⊢
  simp only [fanAboveHumpTotal]
  rw [show fanAboveHumpWideTotal p r h σ n₀ m₀ = _ from rfl]
  unfold fanAboveHumpWideTotal
  simp only [at']
  rw [fanAboveHump_sides (h p) fun a => (m₀ a p : ℝ) * v a p, fanAboveHump_sides (h p) fun a => (m a p : ℝ) * v a p]
  rw [e1] at G2
  rw [long] at G1
  cases o
  · simp only [Bool.false_eq_true, ite_false] at ih1 hle'
    linarith
  · simp only [ite_true] at ih1 hle'
    linarith

end Whole

/-! ## Following the walk of least robust price -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {x y : ℕ} {b b' : Bool} {s t : Bool × ℕ}

/-- **A walk of least price**, for any price: there are only finitely many walks with at most two passages of each link. -/
theorem fanAboveHumpWide_least (W : (ℕ → ℕ) → (Bool → ℕ → ℕ) → ℝ) (ex : ∃ m n, FanAboveHumpUse K s t m n ∧ FanAboveHumpWideFew n m) :
    ∃ m n, FanAboveHumpUse K s t m n ∧ FanAboveHumpWideFew n m ∧ ∀ m' n', FanAboveHumpUse K s t m' n' → FanAboveHumpWideFew n' m' → W n m ≤ W n' m' := by
  let A : Set ((Bool → ℕ → ℕ) × (ℕ → ℕ)) := {z | FanAboveHumpUse K s t z.1 z.2 ∧ FanAboveHumpWideFew z.2 z.1}
  let f : (Bool → Fin (K + 1) → Fin 3) × (Fin (K + 1) → Fin 3) → (Bool → ℕ → ℕ) × (ℕ → ℕ) := fun z => (fun a j => if h : j < K + 1 then (z.1 a ⟨j, h⟩ : ℕ) else 0, fun i => if h : i < K + 1 then (z.2 ⟨i, h⟩ : ℕ) else 0)
  have fin : A.Finite := by
    refine (Set.finite_range f).subset ?_
    rintro ⟨m, n⟩ ⟨u, h1, h2⟩
    refine ⟨(fun a j => ⟨m a j, Nat.lt_succ_of_le (h2 a j)⟩, fun i => ⟨n i, Nat.lt_succ_of_le (h1 i)⟩), ?_⟩
    refine Prod.ext (funext fun a => funext fun j => ?_) (funext fun i => ?_)
    · by_cases h : j < K + 1
      · simp [f, h]
      · have : m a j = 0 := by
          by_contra hc
          have := u.inside.1 a j hc
          omega
        simp [f, h, this]
    · by_cases h : i < K + 1
      · simp [f, h]
      · have : n i = 0 := by
          by_contra hc
          have := u.inside.2 i hc
          omega
        simp [f, h, this]
  obtain ⟨m, n, h1, h2⟩ := ex
  obtain ⟨⟨m, n⟩, ⟨u1, u2⟩, u3⟩ := Set.exists_min_image A (fun z => W z.2 z.1) fin ⟨(m, n), h1, h2⟩
  exact ⟨m, n, u1, u2, fun m' n' h1 h2 => u3 (m', n') ⟨h1, h2⟩⟩

/-- **The plan**: follow a walk of least robust price. -/
theorem fanAboveHumpWide_plan {N : ℕ} (hN : 1 ≤ N) (H : RungsLadder G B N c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h2 : θ ≤ 56 / 25) {h : ℕ → Bool} (hr : ∀ i ≤ N, rungsRung c lo i = 2 ^ min i (N - i)) (hl : ∀ j < N, rungsSide c lo (h j) j = 2 ^ min j (N - j))
    (hs : ∀ j < N, rungsSide c lo (!h j) j ≤ 2 ^ min j (N - j)) (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (399 / 200) W := by
  obtain ⟨p, r, rfl, hpr⟩ : ∃ p r, N = p + 1 + r ∧ (r = p ∨ r + 1 = p) := ⟨N / 2, N - N / 2 - 1, by omega, by omega⟩
  have hlo' : ∀ u v, BranchLink G B u v → 0 ≤ lo s(u, v) := fun u v h => (hlo u v h).le
  -- a walk of least robust price
  obtain ⟨L₁, hL₁, -⟩ := fanAboveLast_walk H hx hy b b'
  obtain ⟨m₁, n₁, w1, w2, w3, -⟩ := fanAboveHump_use H hx hy hL₁
  obtain ⟨m₀, n₀, u₀, p1, least⟩ := fanAboveHumpWide_least (fanAboveHumpWideTotal p r h (rungsSide c lo)) ⟨m₁, n₁, w1, w2, w3⟩
  obtain ⟨l, hl1, hl2⟩ := u₀.tour H hx hy hne
  refine ⟨fun _ => l, fun _ _ => Or.inl rfl, fun _ => hl1, fun w hw Q hQ => ?_⟩
  obtain ⟨m, n, u, t1, t2, hT⟩ := fanAboveHump_use H hx hy hQ
  have hw0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := fun u v h => (hlo' u v h).trans (hw u v h).1
  obtain ⟨ok1, ok2⟩ := H.ok hlo hw
  have S : FanAboveHumpWideSizes (p + 1 + r) h (rungsRung c lo) (rungsRung c w) (rungsSide c lo) (rungsSide c w) := by
    refine ⟨⟨hr, hl, fun j hj => ⟨(ok1 _ j hj).1.le, hs j hj⟩, fun i hi => ⟨le_rfl, ?_⟩, fun a j hj => ⟨le_rfl, ?_⟩⟩, fun i hi => ⟨(ok2 i hi).2.1, (ok2 i hi).2.2.trans (mul_le_mul_of_nonneg_right h2 (ok2 i hi).1.le)⟩, fun a j hj => ⟨(ok1 a j hj).2.1, (ok1 a j hj).2.2.trans (mul_le_mul_of_nonneg_right h2 (ok1 a j hj).1.le)⟩⟩
    · linarith [(ok2 i hi).1]
    · linarith [(ok1 a j hj).1]
  have wP := u₀.whole u₀ (h p)
  rw [show ((m₀ (h p) p + m₀ (h p) p) % 2 == 1) = false by rw [show (m₀ (h p) p + m₀ (h p) p) % 2 = 0 by omega]; rfl] at wP
  obtain ⟨nx, mx, ny, my, dx, dy, ⟨x1, x2, x3, x4⟩, ⟨y1, y2, y3, y4⟩, key⟩ := fanAboveHumpWide_exchange S hpr p1 ⟨t1, t2⟩ wP (u₀.whole u (h p))
  have X := least _ _ (x3.use u₀ x1 x2) x4
  have Y := least _ _ (y3.use u₀ y1 y2) y4
  have a1 := hl2 w hw0
  have a2 := hT w hw0
  rw [fanAboveHump_total] at a1 a2
  unfold fanAboveHumpWideDiff at key
  linarith

end Plan

/-! ## The ratio, and the instances -/

section Rule

/-- **Links and rungs `2 ^ min(j, n - j)`, `s` and `t` any two nodes, `ϑ ≤ 56/25`**: one rule has ratio at most `399/200` for every length `n ≥ 1`, every change of the short side and all shorter links. -/
theorem fanAboveHumpWide_ratio {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ min j (n - j)) (h1 : 1 ≤ θ) (h2 : θ ≤ 56 / 25) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else 2 ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then 2 ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (399 / 200)) J ∧ ratio (fanAboveLastRule (399 / 200)) J ≤ 399 / 200 := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := fun i => 2 ^ min i (n - i)) (α := fun j => if f j then 2 ^ min j (n - j) else σ j) (β := fun j => if f j then σ j else 2 ^ min j (n - j)) p (fun j => by split_ifs; exacts [p j, (hσ j).1]) (fun j => by split_ifs; exacts [(hσ j).1, p j]) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  obtain ⟨W, hW⟩ := fanAboveHumpWide_plan (θ := I'.vartheta) (h := fun j => !f j) hn H pos (by rw [hv]; exact h2) e1 (fun j hj => by
    cases hf : f j
    · simpa [hf] using e2 j hj
    · simpa [hf] using e3 j hj) (fun j hj => by
    cases hf : f j
    · have := e3 j hj
      simp only [hf, Bool.false_eq_true, ite_false] at this
      simpa [this] using (hσ j).2
    · have := e2 j hj
      simp only [hf, ite_true] at this
      simpa [this] using (hσ j).2) hx hy hne
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I' hab.1)⟩⟩

/-- **Item (2) for `2 < ϑ ≤ 56/25`**: the ratio is at most `min(ϑ, 2) - 1/200`, for every length, `s` and `t` any two nodes. -/
theorem fanAboveHumpWide_two {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ min j (n - j)) (h1 : 2 < θ) (h2 : θ ≤ 56 / 25) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else 2 ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then 2 ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (399 / 200)) J ∧ ratio (fanAboveLastRule (399 / 200)) J ≤ min θ 2 - 1 / 200 := by
  obtain ⟨I, c, a1, a2, a3, a4, a5, a6, a7, a8⟩ := fanAboveHumpWide_ratio hn hσ (by linarith) h2 f b b' hx hy hne
  refine ⟨I, c, a1, a2, a3, a4, a5, a6, a7, fun J hJ => ⟨(a8 J hJ).1, (a8 J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

end Rule

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpWide
