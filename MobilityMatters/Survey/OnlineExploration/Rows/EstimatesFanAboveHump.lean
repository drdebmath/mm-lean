module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveLast
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `2 ^ min(j, n - j)`, `s` and `t` any two nodes, `ϑ ≤ 41/20`

Hub task #7822 (continues `EstimatesFanAboveLast`, #7814, and `EstimatesFanBell`, #7798), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Items (2) and (3) of the task are proved for `q = 2` and `2 < ϑ ≤ 41/20`.**  For `41/20 < ϑ < 941/251` and for `q ≠ 2` they are open.
**Item (1), game values, is a computation** (below).

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.

1. **Links and rungs `2 ^ min(j, n - j)`** (`fanAboveHump_ratio`): one rule has ratio at most `199/100` for all `1 ≤ ϑ ≤ 41/20`, all lengths `n ≥ 1`, all changes of the short side, all shorter links up to the longer one, and `s`, `t` any two nodes.
2. **`2 < ϑ ≤ 41/20`** (`fanAboveHump_two`): this is `min(ϑ, 2) - 1/100`.  `s` and `t` at the two light ends (item (2)) is the case `x = 0`, `y = n`.
3. `fanAboveHump_plan` is the same for walks.

## Proof

*The rule* (`fanAboveHump_plan`).  Follow a tour `P` of least price at the lower ends.  The walk does not depend on the weights that the robot sees, so the plan is online.

*The exchange* (`fanAboveHump_exchange`).  Let `T` be any tour.  There are two more tours `X`, `Y`, put together from pieces of `P` and `T`, such that
`w(P) - 199/100 · w(T) + 2 (lo(X) + lo(Y)) - 4 lo(P) ≤ 0`.  As `lo(P) ≤ lo(X)` and `lo(P) ≤ lo(Y)`, the ratio follows.
If `X = P` and `Y = T` in all columns, then a link that only `P` uses costs at most `ϑ - 2`, a link that only `T` uses `1/100`, and a common link gains; so `P` and `T` with no common link are the hard case, and there the pieces can be joined at a lower price near the middle.

*Where `X` and `Y` come from* (`fanAboveHump_half`).  Go from an end of the ladder to the middle gap.  For the part behind a column a walk has only two properties that matter: its parity against `P`, and whether the two nodes of the column are joined on the near side.
For each state of `P` and `T`, `fanAboveHumpTable` lists pairs of states of `X` and `Y`, each with a bound (`60` numbers, in thousandths of the size of the next gap).  By induction there are `X` and `Y` for each entry of the list.  The sizes halve from gap to gap, and this pays for the bounds.
At the middle gap the two halves are put together.  For even `n` the gaps on both sides of it have half its size, for odd `n` one of them has the same size.

*One step* (`fanAboveHump_step_ok`, `fanAboveHump_end_ok`, `fanAboveHump_mid_ok`).  These are inequalities between integers for the moves at one column: at most two passages of a rung and of two side links, by `P` and by `T`.  The kernel checks them (`decide +kernel`, about 12 seconds for all three).  They hold for all lengths and weights, because a price is linear in the size `s` of the shorter link: `s = 0` and `s = 1` suffice, and in some cases one of two choices is good, depending on `s` (`fanAboveHump_some`).

*Tours and states* (`fanAboveHump_joins`, `fanAboveHump_all`, `fanAboveHump_evens`).  A tour gives such states (`FanAboveHumpUse.whole`), and walks in such states are tours (`FanAboveHumpWhole.use`, with `fanStates_euler`).

## By computation (no theorem rests on this)

* **Game values for short ladders** (item (1)), links and rungs `2 ^ min(j, n - j)`, every change, shorter links `0.001`, `1/2` or `1` times the longer ones, each weight at one end of its interval, all rules:
  | gaps | `s`, `t` | `ϑ = 2.05` | `ϑ = 3` | `ϑ = 3.75` |
  |---|---|---|---|---|
  | `1` | any two nodes | `1.263` | `1.500` | `1.501` |
  | `2` | at the two ends | `1.394` | `1.500` | `1.583` |
  | `2` | any two nodes | `1.394` | not computed | `1.583` |
  | `3` | at the two ends | `1.394` | `1.500` | `1.575` |
  The weights between the ends are left out, so these are lower bounds for the values of the game.  There is no sign of a family that forces `2`.
* The table was found by value iteration.  With two exchanged walks and this rule the method stops at about `ϑ = 2.07`.
* The rule itself seems good for longer: in a local search over windows of `4` to `6` gaps around the middle, light ends contracted, `s` and `t` at the two ends, its ratio at `ϑ = 2.25` was at most `1.95`.  The best fixed walk stayed at or below about `1.96` for `ϑ = 2.5` on windows of `5` gaps, but reached `2.08` on `3` gaps, and more than `2.2` for `ϑ = 3`.  So for larger `ϑ` a walk that looks at the weights is needed.
* Rules that decide from the shape of one gap at a time, from the middle outwards, are worse: the best one found has the bound `2.38` for `ϑ = 2.25`.
* All searches together took about 10 CPU-minutes.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "against `P`" means that parities are compared with those of the walk `P`.

| source | Lean | status |
|---|---|---|
| (none) worst weight of a link; states of a walk; its moves | `fanAboveHumpGain`, `fanAboveHumpTurn`, `fanAboveHumpMeet`, `fanAboveHumpFits`, `fanAboveHumpNext`, `fanAboveHumpAll`, `fanAboveHumpMoves`, `fanAboveHumpMid`, `fanAboveHumpMids` | DEFINED |
| (none) **the table**, and the bounds for one step | `fanAboveHumpTable`, `fanAboveHumpRung`, `fanAboveHumpValues`, `fanAboveHumpSome`, `fanAboveHumpMidValues` | DEFINED |
| (none) the table is right for one column, the last column, the middle gap | `fanAboveHump_step_ok`, `fanAboveHump_end_ok`, `fanAboveHump_mid_ok` | PROVED (finite checks by the kernel; at most two passages of each link) |
| (none) a walk on one half, its price | `fanAboveHumpTail`, `fanAboveHumpCost`; `fanAboveHump_tail_congr`, `fanAboveHump_cost_congr`, `fanAboveHump_cost_sum` | DEFINED; PROVED |
| (none) exchange of the sides; a move before a walk | `fanAboveHump_fits_swap`, `fanAboveHump_next_swap`, `fanAboveHump_sides`; `fanAboveHump_cons` | PROVED (hypotheses of the last: a move of the list, a walk behind it) |
| (none) one link at its worst weight; one of two choices | `fanAboveHump_gain`; `fanAboveHump_some` | PROVED (hypotheses: at most two passages, weight in `[l, 41/20 l]`, `l ≥ 0`; `fanAboveHumpSome`, `0 ≤ s ≤ 1`) |
| (none) the weights of one half; the difference | `FanAboveHumpHalf`, `fanAboveHumpDiff` | DEFINED |
| (none) **one half** | `fanAboveHump_half` | PROVED (hypotheses: `FanAboveHumpHalf`, at most two passages, `P` and the tour in the states of the entry) |
| (none) parities and connections apart | `fanAboveHumpEven`, `fanAboveHumpJoin`, `FanAboveHumpClosed`; `fanAboveHump_tail_iff`, `fanAboveHump_turn`, `fanAboveHump_meet`, `fanAboveHump_next` | DEFINED; PROVED |
| (none) parities as equations at the nodes | `fanAboveHump_even_iff`, `fanAboveHump_evens`, `fanAboveHump_same` | PROVED (hypotheses: a common parity at the first gap; for the second no passage behind the last column) |
| (none) joined halves and closed sets of nodes | `fanAboveHump_join_all`, `fanAboveHump_join_not`, `fanAboveHump_closed`, `fanAboveHump_joins`, `fanAboveHump_all` | PROVED (hypotheses: about passages on the ladder, as stated there) |
| (none) the halves of a ladder; a walk on it, its price | `fanAboveHumpOut`, `fanAboveHumpIn`, `fanAboveHumpInSide`, `FanAboveHumpWhole`, `fanAboveHumpTotal`; `fanAboveHump_put`, `fanAboveHump_total` | DEFINED; PROVED (hypotheses of `fanAboveHump_put`: two halves and a middle gap that fit) |
| (none) the sizes `2 ^ min(j, N - j)`; both halves | `FanAboveHumpSizes`; `FanAboveHumpSizes.out`, `FanAboveHumpSizes.into` | DEFINED; PROVED (hypotheses: `FanAboveHumpSizes`; `r ≤ p`; `p ≤ r + 1`) |
| (none) **the exchange** | `fanAboveHump_exchange` | PROVED (hypotheses: `FanAboveHumpSizes` with `p + 1 + r` gaps, `r = p` or `r + 1 = p`, at most two passages, `P` and the tour as walks on the ladder) |
| (none) passages of a tour | `fanAboveHumpFew`, `FanAboveHumpUse`; `fanAboveHump_few`, `fanAboveHump_use`, `FanAboveHumpUse.tour`, `FanAboveHumpUse.whole`, `FanAboveHumpWhole.use` | DEFINED; PROVED (hypotheses: ladder, `x, y ≤ K`, a tour; ladder, two different nodes; two such walks; such a walk and states against it) |
| (none) **the plan** | `fanAboveHump_plan` | PROVED (hypotheses: ladder with `N ≥ 1` gaps, positive, `θ ≤ 41/20`, rungs exactly `2 ^ min(i, N - i)`, in each gap one side link exactly `2 ^ min(j, N - j)` and the other at most that, `x, y ≤ N`, two different nodes) |
| (none) **links and rungs `2 ^ min(j, n - j)`, any `s`, `t`** | `fanAboveHump_ratio` | PROVED (hypotheses: `n ≥ 1`, shorter links in `(0, 2 ^ min(j, n - j)]`, `1 ≤ θ ≤ 41/20`, `x, y ≤ n`, two different nodes) |
| (none) **items (2) and (3) for `2 < ϑ ≤ 41/20`** | `fanAboveHump_two` | PROVED (the same hypotheses with `2 < θ ≤ 41/20`) |
| (none) links `2 ^ min(j, n - j)`, `41/20 < ϑ < 941/251` (rest of items (2) and (3)) | none | NOT STATED: no rule proved, and no lower bound |
| (none) links `q ^ min(j, n - j)`, `q ≠ 2`, `ϑ > 2` | none | NOT STATED: not treated here |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Links and rungs `2 ^ min(j, n - j)` with `41/20 < ϑ < 941/251`**, for every `s` and `t`: neither a rule with ratio below `2` nor a lower bound.
2. **Links `q ^ min(j, n - j)` with `q ≠ 2`** for `ϑ > 2`.  The table uses that sizes halve.
3. Rungs other than `2 ^ min(i, n - i)`, and gaps in which both side links are shorter than `2 ^ min(j, n - j)`.  With these the same search found no table.
4. The bound `199/100` is one number for all `ϑ ≤ 41/20`.  It is below `min(ϑ, 2)` only for `ϑ > 199/100`; for `5/3 ≤ ϑ ≤ 2` and a change in every column see `fanBell_two`.
5. The ladder with one column (`n = 0`), which has no gap.
6. The growing ladder with `3 ≤ ϑ < 941/251` (another task); graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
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

/-! ## One column: the table and its check -/

section Numbers

/-- Thousandths: `a` passages of the robot less `199/100` times `b` passages of a tour, for a link with lower end `1`, at the worst weight in `[1, 41/20]`. -/
def fanAboveHumpGain : ℕ → ℕ → ℤ
  | 0, b => -(1990 * b)
  | 1, 0 => 2050
  | 1, b => 1000 - 1990 * b
  | 2, 0 => 4100
  | 2, 1 => 21
  | a, b => 1000 * a - 1990 * b

/-- The parity of a walk against `P` after a rung that `P` passes `p` times and the walk `x` times. -/
def fanAboveHumpTurn (d : Bool) (p x : ℕ) : Bool := d ^^ ((p + x) % 2 == 1)

/-- Are the two nodes of a column joined on the near side or by the rung? -/
def fanAboveHumpMeet (J : Bool) (x : ℕ) : Bool := J || x != 0

/-- **One gap of a walk**: `x`, `y` are its passages of the two side links, `p`, `q` those of `P`; `d` is the parity against `P`, and `J` says that the nodes before the gap are joined. -/
def fanAboveHumpFits (d J : Bool) (p q x y : ℕ) : Bool :=
  ((p + x) % 2 == 1) == d && ((q + y) % 2 == 1) == d && (J || (x != 0 && y != 0)) && (x != 0 || y != 0)

/-- Are the two nodes behind the gap joined on the near side? -/
def fanAboveHumpNext (J : Bool) (x y : ℕ) : Bool := J && (x != 0 && y != 0)

/-- All triples of numbers up to `2`. -/
def fanAboveHumpAll : List (ℕ × ℕ × ℕ) := (List.range 3).flatMap fun n => (List.range 3).flatMap fun x => (List.range 3).map fun y => (n, x, y)

/-- The moves of a walk at a column and the gap behind it, if `P` makes the move `(p, q, r)`. -/
def fanAboveHumpMoves (d J : Bool) (p q r : ℕ) : List (ℕ × ℕ × ℕ) :=
  fanAboveHumpAll.filter fun m => fanAboveHumpFits (fanAboveHumpTurn d p m.1) (fanAboveHumpMeet J m.1) q r m.2.1 m.2.2

/-- **The table**: `((d, J), (d', J'), φ)` stands for two walks in these states and the bound `φ / 1000` times the size of the next gap.
The arguments: does the gap belong to the growing half; `J` of `P`; the parity and `J` of the tour. -/
def fanAboveHumpTable : Bool → Bool → Bool → Bool → List ((Bool × Bool) × (Bool × Bool) × ℤ)
  | false, false, false, false => [((false, false), (false, false), -17), ((false, false), (false, true), -206), ((false, false), (true, false), 1794), ((false, false), (true, true), -1083)]
  | false, false, false, true => [((false, false), (false, false), 4100), ((false, false), (false, true), 143), ((false, true), (false, true), 115), ((false, true), (true, false), 2115)]
  | false, false, true, false => [((false, false), (false, false), 2220), ((false, false), (false, true), -845), ((false, false), (true, false), -155), ((false, false), (true, true), 220), ((false, true), (false, true), -845), ((false, true), (true, false), -195), ((true, false), (true, false), 1805), ((true, false), (true, true), -912)]
  | false, false, true, true => [((false, false), (false, false), 2165), ((false, false), (true, true), 165), ((false, true), (true, false), 4050), ((true, true), (true, true), -27)]
  | false, true, false, false => [((false, false), (false, true), 103), ((false, false), (true, false), 2103), ((false, true), (false, true), 170), ((false, true), (true, false), 2170), ((false, true), (true, true), -895)]
  | false, true, false, true => [((false, true), (false, true), 152)]
  | false, true, true, false => [((false, false), (true, true), 4120), ((false, true), (false, true), -845), ((false, true), (true, false), 10)]
  | false, true, true, true => [((false, true), (true, true), 93)]
  | true, false, false, false => [((false, false), (false, false), -268), ((false, false), (false, true), -1152), ((false, false), (true, false), 2310), ((false, false), (true, true), -825)]
  | true, false, false, true => [((false, false), (false, true), 200), ((false, false), (true, false), 4200), ((false, true), (false, true), 160), ((false, true), (true, false), 2747)]
  | true, false, true, false => [((false, false), (false, false), 2887), ((false, false), (false, true), 1514), ((false, false), (true, false), -359), ((false, false), (true, true), -1113), ((false, true), (true, false), -1233), ((true, false), (true, false), 2767), ((true, false), (true, true), -586)]
  | true, false, true, true => [((false, false), (false, false), 4100), ((false, false), (false, true), 4100), ((false, false), (true, true), 100), ((false, true), (false, true), 4240)]
  | true, true, false, false => [((false, false), (false, true), 80), ((false, false), (true, false), 4080), ((false, true), (false, true), -446), ((true, false), (true, false), 6787)]
  | true, true, false, true => [((false, true), (false, true), 160)]
  | true, true, true, false => [((false, false), (true, false), 8020), ((false, true), (false, true), 84), ((false, true), (true, false), 20), ((false, true), (true, true), 160)]
  | true, true, true, true => [((false, false), (true, true), 8020), ((false, true), (true, false), 8100)]

/-- The factor between a rung and the gap behind it. -/
def fanAboveHumpRung (S : Bool) : ℤ := if S then 2 else 1

/-- Twice the bounds for a shorter link of size `0` and of the full size, for all moves of the two walks. -/
def fanAboveHumpValues (S JP d JT : Bool) (p q r n x y : ℕ) (u v : Bool × Bool) : List (ℤ × ℤ) :=
  let F := fanAboveHumpTable S (fanAboveHumpNext (fanAboveHumpMeet JP p) q r) (fanAboveHumpTurn d p n) (fanAboveHumpNext (fanAboveHumpMeet JT n) x y)
  (fanAboveHumpMoves u.1 u.2 p q r).flatMap fun a => (fanAboveHumpMoves v.1 v.2 p q r).flatMap fun b =>
    (F.filter fun e => e.1 == (fanAboveHumpTurn u.1 p a.1, fanAboveHumpNext (fanAboveHumpMeet u.2 a.1) a.2.1 a.2.2) && e.2.1 == (fanAboveHumpTurn v.1 p b.1, fanAboveHumpNext (fanAboveHumpMeet v.2 b.1) b.2.1 b.2.2)
      || e.2.1 == (fanAboveHumpTurn u.1 p a.1, fanAboveHumpNext (fanAboveHumpMeet u.2 a.1) a.2.1 a.2.2) && e.1 == (fanAboveHumpTurn v.1 p b.1, fanAboveHumpNext (fanAboveHumpMeet v.2 b.1) b.2.1 b.2.2)).map fun e =>
      let z := 2 * (fanAboveHumpRung S * (fanAboveHumpGain p n - 4000 * p + 2000 * (a.1 + b.1)) + (fanAboveHumpGain q x - 4000 * q + 2000 * (a.2.1 + b.2.1))) + e.2.2
      (z, z + 2 * (fanAboveHumpGain r y - 4000 * r + 2000 * (a.2.2 + b.2.2)))

/-- One of the pairs, or two of them on average, are at most `c`. -/
def fanAboveHumpSome (l : List (ℤ × ℤ)) (c : ℤ) : Bool := (l.any fun a => decide (a.1 ≤ c) && decide (a.2 ≤ c)) || l.any fun a => l.any fun b => decide (a.1 + b.1 ≤ 2 * c) && decide (a.2 + b.2 ≤ 2 * c)

/-- **The table, one column and the gap behind it.** -/
theorem fanAboveHump_step_ok : ∀ (S JP d JT : Bool) (p q r n x y : Fin 3), fanAboveHumpFits (fanAboveHumpTurn false p p) (fanAboveHumpMeet JP p) q r q r = true → fanAboveHumpFits (fanAboveHumpTurn d p n) (fanAboveHumpMeet JT n) q r x y = true →
    (fanAboveHumpTable S JP d JT).all (fun e => fanAboveHumpSome (fanAboveHumpValues S JP d JT p q r n x y e.1 e.2.1) (2 * e.2.2)) = true := by
  decide +kernel

/-- **The table, the last column.** -/
theorem fanAboveHump_end_ok : ∀ (S JP d JT : Bool) (p n : Fin 3), fanAboveHumpMeet JP p = true → fanAboveHumpTurn d p n = false → fanAboveHumpMeet JT n = true →
    (fanAboveHumpTable S JP d JT).all (fun e => (List.range 3).any fun a => (List.range 3).any fun b => fanAboveHumpMeet e.1.2 a && !fanAboveHumpTurn e.1.1 p a && fanAboveHumpMeet e.2.1.2 b && !fanAboveHumpTurn e.2.1.1 p b &&
      decide (fanAboveHumpRung S * (fanAboveHumpGain p n - 4000 * p + 2000 * (a + b)) ≤ e.2.2)) = true := by
  decide +kernel

/-- **The middle gap** of a walk: the passages, and where its nodes are joined (behind it, before it). -/
def fanAboveHumpMid (d : Bool) (q r x y : ℕ) (R L : Bool) : Bool := ((q + x) % 2 == 1) == d && ((r + y) % 2 == 1) == d && (x != 0 || y != 0) && (if x != 0 && y != 0 then R ^^ L else !R && !L)

/-- The choices at the middle gap. -/
def fanAboveHumpMids (d : Bool) (q r : ℕ) : List ((ℕ × ℕ) × (Bool × Bool)) :=
  ((List.range 3).flatMap fun x => (List.range 3).flatMap fun y => [((x, y), (false, false)), ((x, y), (true, false)), ((x, y), (false, true))]).filter fun m => fanAboveHumpMid d q r m.1.1 m.1.2 m.2.1 m.2.2

/-- Twice the bounds at the middle gap; `k = 1` if the next gap has half the size, `k = 2` if it has the same size. -/
def fanAboveHumpMidValues (k : ℤ) (d : Bool) (q r x y : ℕ) (R L R' L' : Bool) : List (ℤ × ℤ) :=
  (fanAboveHumpTable false R d R').flatMap fun e => (fanAboveHumpTable true L d L').flatMap fun f =>
    (fanAboveHumpMids e.1.1 q r).flatMap fun a => ((fanAboveHumpMids e.2.1.1 q r).filter fun b => a.2.1 == e.1.2 && b.2.1 == e.2.1.2 && ((f.1 == (e.1.1, a.2.2) && f.2.1 == (e.2.1.1, b.2.2)) || (f.2.1 == (e.1.1, a.2.2) && f.1 == (e.2.1.1, b.2.2)))).map fun b =>
      let z := 2 * (fanAboveHumpGain q x - 4000 * q + 2000 * (a.1.1 + b.1.1)) + k * e.2.2 + f.2.2
      (z, z + 2 * (fanAboveHumpGain r y - 4000 * r + 2000 * (a.1.2 + b.1.2)))

/-- **The table, the middle gap.** -/
theorem fanAboveHump_mid_ok : ∀ (o d R L R' L' : Bool) (q r x y : Fin 3), fanAboveHumpMid false q r q r R L = true → fanAboveHumpMid d q r x y R' L' = true →
    fanAboveHumpSome (fanAboveHumpMidValues (if o then 2 else 1) d q r x y R L R' L') 0 = true := by
  decide +kernel

end Numbers

/-! ## Walks on one half of the ladder -/

section Half

variable {n₀ n n' : ℕ → ℕ} {m₀ m m' : Bool → ℕ → ℕ} {ρ w : ℕ → ℝ} {σ v : Bool → ℕ → ℝ}

/-- **A walk on the half from column `k` on**, with `r` more gaps, against `P = (n₀, m₀)`: `n i` passages of rung `i`, `m a i` of the side link `a` behind column `i`.
`d` is the parity against `P` before column `k`, and `J` says that the nodes of column `k` are joined before it. -/
def fanAboveHumpTail (n₀ : ℕ → ℕ) (m₀ : Bool → ℕ → ℕ) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℕ → ℕ → Bool → Bool → Prop
  | 0, k, d, J => fanAboveHumpTurn d (n₀ k) (n k) = false ∧ fanAboveHumpMeet J (n k) = true
  | r + 1, k, d, J => fanAboveHumpFits (fanAboveHumpTurn d (n₀ k) (n k)) (fanAboveHumpMeet J (n k)) (m₀ false k) (m₀ true k) (m false k) (m true k) = true ∧
      fanAboveHumpTail n₀ m₀ n m r (k + 1) (fanAboveHumpTurn d (n₀ k) (n k)) (fanAboveHumpNext (fanAboveHumpMeet J (n k)) (m false k) (m true k))

/-- Its price. -/
noncomputable def fanAboveHumpCost (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, k => n k * ρ k
  | r + 1, k => n k * ρ k + (m false k * σ false k + m true k * σ true k) + fanAboveHumpCost ρ σ n m r (k + 1)

/-- Only the passages from column `k` on matter. -/
theorem fanAboveHump_tail_congr : ∀ (r k : ℕ) (d J : Bool), (∀ i, k ≤ i → i ≤ k + r → n i = n' i) → (∀ a i, k ≤ i → i < k + r → m a i = m' a i) → fanAboveHumpTail n₀ m₀ n m r k d J → fanAboveHumpTail n₀ m₀ n' m' r k d J
  | 0, k, d, J, h1, h2, h => by
    unfold fanAboveHumpTail at h ⊢
    rwa [← h1 k le_rfl le_rfl]
  | r + 1, k, d, J, h1, h2, h => by
    unfold fanAboveHumpTail at h ⊢
    rw [← h1 k le_rfl (by omega), ← h2 false k le_rfl (by omega), ← h2 true k le_rfl (by omega)]
    exact ⟨h.1, fanAboveHump_tail_congr r (k + 1) _ _ (fun i a b => h1 i (by omega) (by omega)) (fun a i b e => h2 a i (by omega) (by omega)) h.2⟩

/-- The same for the price. -/
theorem fanAboveHump_cost_congr : ∀ (r k : ℕ), (∀ i, k ≤ i → i ≤ k + r → n i = n' i) → (∀ a i, k ≤ i → i < k + r → m a i = m' a i) → fanAboveHumpCost ρ σ n m r k = fanAboveHumpCost ρ σ n' m' r k
  | 0, k, h1, h2 => by
    unfold fanAboveHumpCost
    rw [h1 k le_rfl le_rfl]
  | r + 1, k, h1, h2 => by
    unfold fanAboveHumpCost
    rw [← h1 k le_rfl (by omega), ← h2 false k le_rfl (by omega), ← h2 true k le_rfl (by omega), fanAboveHump_cost_congr r (k + 1) (fun i a b => h1 i (by omega) (by omega)) (fun a i b e => h2 a i (by omega) (by omega))]

/-- The two sides of a gap can be exchanged. -/
theorem fanAboveHump_fits_swap (d J : Bool) (p q x y : ℕ) : fanAboveHumpFits d J p q x y = fanAboveHumpFits d J q p y x := by
  unfold fanAboveHumpFits
  generalize ((p + x) % 2 == 1) = A
  generalize ((q + y) % 2 == 1) = B
  generalize (x != 0) = X
  generalize (y != 0) = Y
  revert d J A B X Y; decide

/-- The same for the nodes behind the gap. -/
theorem fanAboveHump_next_swap (J : Bool) (x y : ℕ) : fanAboveHumpNext J x y = fanAboveHumpNext J y x := by
  unfold fanAboveHumpNext
  rw [Bool.and_comm (x != 0)]

/-- **A move put before a walk**: `h` is the side of the longer link. -/
theorem fanAboveHump_cons {r k : ℕ} {d J : Bool} (h : Bool) {A : ℕ × ℕ × ℕ} (hA : A ∈ fanAboveHumpMoves d J (n₀ k) (m₀ h k) (m₀ (!h) k))
    (hX : fanAboveHumpTail n₀ m₀ n m r (k + 1) (fanAboveHumpTurn d (n₀ k) A.1) (fanAboveHumpNext (fanAboveHumpMeet J A.1) A.2.1 A.2.2)) :
    ∃ n' m', fanAboveHumpTail n₀ m₀ n' m' (r + 1) k d J ∧ fanAboveHumpCost ρ σ n' m' (r + 1) k = A.1 * ρ k + (A.2.1 * σ h k + A.2.2 * σ (!h) k) + fanAboveHumpCost ρ σ n m r (k + 1) := by
  have ok := (List.mem_filter.1 hA).2
  refine ⟨fun i => if i = k then A.1 else n i, fun a i => if i = k then (if a = h then A.2.1 else A.2.2) else m a i, ⟨?_, ?_⟩, ?_⟩
  · cases h
    · simpa using ok
    · rw [fanAboveHump_fits_swap]; simpa using ok
  · refine fanAboveHump_tail_congr r (k + 1) _ _ (fun i h1 h2 => ?_) (fun a i h1 h2 => ?_) ?_ (n := n) (m := m)
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega)]
    · cases h
      · simpa using hX
      · rw [fanAboveHump_next_swap]; simpa using hX
  · rw [fanAboveHumpCost, ← fanAboveHump_cost_congr r (k + 1) (n := n) (m := m) (fun i h1 h2 => by rw [ite_eq_right (by omega)]) (fun a i h1 h2 => by rw [ite_eq_right (by omega)])]
    cases h <;> simp [add_comm]

/-- The worst weight of a link. -/
theorem fanAboveHump_gain {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) {l z : ℝ} (l0 : 0 ≤ l) (h1 : l ≤ z) (h2 : z ≤ 41 / 20 * l) : 1000 * (a * z - 199 / 100 * (b * z)) ≤ (fanAboveHumpGain a b : ℝ) * l := by
  interval_cases a <;> interval_cases b <;> simp only [fanAboveHumpGain] <;> push_cast <;> linarith

/-- One of the pairs is good for the size `s` of the shorter link. -/
theorem fanAboveHump_some {l : List (ℤ × ℤ)} {c : ℤ} (h : fanAboveHumpSome l c = true) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : ∃ a ∈ l, (1 - s) * (a.1 : ℝ) + s * (a.2 : ℝ) ≤ c := by
  simp only [fanAboveHumpSome, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨a, ha, h1, h2⟩ | ⟨a, ha, b, hb, h1, h2⟩
  · have h1 : (a.1 : ℝ) ≤ c := by exact_mod_cast h1
    have h2 : (a.2 : ℝ) ≤ c := by exact_mod_cast h2
    exact ⟨a, ha, by nlinarith⟩
  · have h1 : (a.1 : ℝ) + b.1 ≤ 2 * c := by exact_mod_cast h1
    have h2 : (a.2 : ℝ) + b.2 ≤ 2 * c := by exact_mod_cast h2
    by_contra hc
    push Not at hc
    have := hc a ha
    have := hc b hb
    nlinarith

/-- **The weights of one half** with `N` gaps: `l k` is the size of the gap behind column `k`, halved from gap to gap; a rung has once or twice this size (`S`), the side link `h k` has this size, and the other one is at most as long.
`ρ`, `σ` are the lower ends, `w`, `v` the weights. -/
structure FanAboveHumpHalf (S : Bool) (N : ℕ) (l : ℕ → ℝ) (h : ℕ → Bool) (ρ w : ℕ → ℝ) (σ v : Bool → ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < l k
  half : ∀ k, l (k + 1) = l k / 2
  rung : ∀ k ≤ N, ρ k = (fanAboveHumpRung S : ℝ) * l k
  long : ∀ k < N, σ (h k) k = l k
  short : ∀ k < N, 0 ≤ σ (!h k) k ∧ σ (!h k) k ≤ l k
  rung_ok : ∀ k ≤ N, ρ k ≤ w k ∧ w k ≤ 41 / 20 * ρ k
  side_ok : ∀ a, ∀ k < N, σ a k ≤ v a k ∧ v a k ≤ 41 / 20 * σ a k

/-- What the robot on `P` pays less `199/100` times the tour, and the two other walks against `P` at the lower ends, in thousandths. -/
noncomputable def fanAboveHumpDiff (p t p' x y : ℝ) : ℝ := 1000 * (p - 199 / 100 * t + 2 * (x + y) - 4 * p')

/-- A sum over both sides of a gap. -/
theorem fanAboveHump_sides (h : Bool) (f : Bool → ℝ) : f false + f true = f h + f (!h) := by cases h <;> simp [add_comm]

/-- **One half**: for all entries of the table there are two walks that pay for the bound. -/
theorem fanAboveHump_half {S : Bool} {N : ℕ} {l : ℕ → ℝ} {h : ℕ → Bool} (H : FanAboveHumpHalf S N l h ρ w σ v) (p1 : ∀ k, n₀ k ≤ 2) (p2 : ∀ a k, m₀ a k ≤ 2) (t1 : ∀ k, n k ≤ 2) (t2 : ∀ a k, m a k ≤ 2) : ∀ (r k : ℕ) (JP d JT : Bool), k + r = N →
    fanAboveHumpTail n₀ m₀ n₀ m₀ r k false JP → fanAboveHumpTail n₀ m₀ n m r k d JT → ∀ e ∈ fanAboveHumpTable S JP d JT,
    ∃ nx mx ny my, fanAboveHumpTail n₀ m₀ nx mx r k e.1.1 e.1.2 ∧ fanAboveHumpTail n₀ m₀ ny my r k e.2.1.1 e.2.1.2 ∧
      fanAboveHumpDiff (fanAboveHumpCost w v n₀ m₀ r k) (fanAboveHumpCost w v n m r k) (fanAboveHumpCost ρ σ n₀ m₀ r k) (fanAboveHumpCost ρ σ nx mx r k) (fanAboveHumpCost ρ σ ny my r k) ≤ (e.2.2 : ℝ) * l k
  | 0, k, JP, d, JT, hk, hP, hT, e, he => by
    unfold fanAboveHumpTail at hP hT
    have key := List.all_eq_true.1 (fanAboveHump_end_ok S JP d JT ⟨n₀ k, by have := p1 k; omega⟩ ⟨n k, by have := t1 k; omega⟩ hP.2 hT.1 hT.2) e he
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at key
    obtain ⟨a, -, b, -, ⟨⟨⟨a1, a2⟩, b1⟩, b2⟩, c⟩ := key
    refine ⟨fun _ => a, fun _ _ => 0, fun _ => b, fun _ _ => 0, ⟨a2, a1⟩, ⟨b2, b1⟩, ?_⟩
    have l0 := H.pos k
    have R := H.rung k (by omega)
    have R0 : (0 : ℝ) ≤ fanAboveHumpRung S := by unfold fanAboveHumpRung; split_ifs <;> norm_num
    obtain ⟨w1, w2⟩ := H.rung_ok k (by omega)
    have g := fanAboveHump_gain (p1 k) (t1 k) (by rw [R]; positivity) w1 w2
    have c' : (fanAboveHumpRung S : ℝ) * (fanAboveHumpGain (n₀ k) (n k) - 4000 * n₀ k + 2000 * (a + b)) ≤ e.2.2 := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_right c' l0.le
    unfold fanAboveHumpDiff fanAboveHumpCost
    rw [R] at g ⊢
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
    have key := List.all_eq_true.1 (fanAboveHump_step_ok S JP d JT ⟨n₀ k, by have := p1 k; omega⟩ ⟨m₀ (h k) k, by have := p2 (h k) k; omega⟩ ⟨m₀ (!h k) k, by have := p2 (!h k) k; omega⟩
      ⟨n k, by have := t1 k; omega⟩ ⟨m (h k) k, by have := t2 (h k) k; omega⟩ ⟨m (!h k) k, by have := t2 (!h k) k; omega⟩ P1 T1) e he
    have l0 := H.pos k
    obtain ⟨s0, s1⟩ := H.short k (by omega)
    obtain ⟨z, hz, hle⟩ := fanAboveHump_some key (s := σ (!h k) k / l k) (by positivity) ((div_le_one l0).2 s1)
    simp only [fanAboveHumpValues, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
    obtain ⟨A, hA, B, hB, f, ⟨hf, hs⟩, rfl⟩ := hz
    have P2' : fanAboveHumpTail n₀ m₀ n₀ m₀ r (k + 1) false (fanAboveHumpNext (fanAboveHumpMeet JP (n₀ k)) (m₀ (h k) k) (m₀ (!h k) k)) := by
      have : fanAboveHumpTurn false (n₀ k) (n₀ k) = false := by
        unfold fanAboveHumpTurn
        rw [show (n₀ k + n₀ k) % 2 = 0 by omega]; rfl
      rwa [this] at P2
    obtain ⟨nx', mx', ny', my', X, Y, ih⟩ : ∃ nx mx ny my, fanAboveHumpTail n₀ m₀ nx mx r (k + 1) (fanAboveHumpTurn e.1.1 (n₀ k) A.1) (fanAboveHumpNext (fanAboveHumpMeet e.1.2 A.1) A.2.1 A.2.2) ∧
        fanAboveHumpTail n₀ m₀ ny my r (k + 1) (fanAboveHumpTurn e.2.1.1 (n₀ k) B.1) (fanAboveHumpNext (fanAboveHumpMeet e.2.1.2 B.1) B.2.1 B.2.2) ∧
        fanAboveHumpDiff (fanAboveHumpCost w v n₀ m₀ r (k + 1)) (fanAboveHumpCost w v n m r (k + 1)) (fanAboveHumpCost ρ σ n₀ m₀ r (k + 1)) (fanAboveHumpCost ρ σ nx mx r (k + 1)) (fanAboveHumpCost ρ σ ny my r (k + 1)) ≤ (f.2.2 : ℝ) * l (k + 1) := by
      obtain ⟨nx', mx', ny', my', X, Y, ih⟩ := fanAboveHump_half H p1 p2 t1 t2 r (k + 1) _ _ _ (by omega) P2' T2 f hf
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at X; rw [h2] at Y
        exact ⟨nx', mx', ny', my', X, Y, ih⟩
      · rw [h2] at X; rw [h1] at Y
        refine ⟨ny', my', nx', mx', Y, X, ?_⟩
        unfold fanAboveHumpDiff at ih ⊢
        linarith
    obtain ⟨n1, m1, X1, X2⟩ := fanAboveHump_cons (ρ := ρ) (σ := σ) (h k) hA X
    obtain ⟨n2, m2, Y1, Y2⟩ := fanAboveHump_cons (ρ := ρ) (σ := σ) (h k) hB Y
    refine ⟨n1, m1, n2, m2, X1, Y1, ?_⟩
    rw [X2, Y2]
    have R := H.rung k (by omega)
    have R0 : (0 : ℝ) ≤ fanAboveHumpRung S := by unfold fanAboveHumpRung; split_ifs <;> norm_num
    obtain ⟨w1, w2⟩ := H.rung_ok k (by omega)
    have L := H.long k (by omega)
    obtain ⟨a1, a2⟩ := H.side_ok (h k) k (by omega)
    obtain ⟨b1, b2⟩ := H.side_ok (!h k) k (by omega)
    have g1 := fanAboveHump_gain (p1 k) (t1 k) (by rw [R]; positivity) w1 w2
    have g2 := fanAboveHump_gain (p2 (h k) k) (t2 (h k) k) (by rw [L]; positivity) a1 a2
    have g3 := fanAboveHump_gain (p2 (!h k) k) (t2 (!h k) k) s0 b1 b2
    rw [H.half k] at ih
    have hle' := mul_le_mul_of_nonneg_right hle l0.le
    push_cast at hle'
    have e1 : σ (!h k) k / l k * l k = σ (!h k) k := div_mul_cancel₀ _ l0.ne'
    unfold fanAboveHumpDiff at ih ⊢
    simp only [fanAboveHumpCost]
    rw [fanAboveHump_sides (h k) fun a => (m₀ a k : ℝ) * v a k, fanAboveHump_sides (h k) fun a => (m a k : ℝ) * v a k, fanAboveHump_sides (h k) fun a => (m₀ a k : ℝ) * σ a k]
    generalize σ (!h k) k / l k = s at hle' e1
    rw [← e1] at g3 ⊢
    rw [R] at g1 ⊢
    rw [L] at g2 ⊢
    linarith

end Half

/-! ## Parity and connection -/

section States

variable {n₀ n : ℕ → ℕ} {m₀ m : Bool → ℕ → ℕ} {p r : ℕ}

/-- The parities in `fanAboveHumpTail`. -/
def fanAboveHumpEven (n₀ : ℕ → ℕ) (m₀ : Bool → ℕ → ℕ) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℕ → ℕ → Bool → Prop
  | 0, k, d => fanAboveHumpTurn d (n₀ k) (n k) = false
  | r + 1, k, d => (∀ a, ((m₀ a k + m a k) % 2 == 1) = fanAboveHumpTurn d (n₀ k) (n k)) ∧ fanAboveHumpEven n₀ m₀ n m r (k + 1) (fanAboveHumpTurn d (n₀ k) (n k))

/-- The connections in `fanAboveHumpTail`. -/
def fanAboveHumpJoin (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℕ → ℕ → Bool → Prop
  | 0, k, J => fanAboveHumpMeet J (n k) = true
  | r + 1, k, J => (fanAboveHumpMeet J (n k) = true ∨ (m false k ≠ 0 ∧ m true k ≠ 0)) ∧ (m false k ≠ 0 ∨ m true k ≠ 0) ∧ fanAboveHumpJoin n m r (k + 1) (fanAboveHumpNext (fanAboveHumpMeet J (n k)) (m false k) (m true k))

/-- A walk on the half has the right parities and is joined. -/
theorem fanAboveHump_tail_iff : ∀ (r k : ℕ) (d J : Bool), fanAboveHumpTail n₀ m₀ n m r k d J ↔ fanAboveHumpEven n₀ m₀ n m r k d ∧ fanAboveHumpJoin n m r k J
  | 0, k, d, J => Iff.rfl
  | r + 1, k, d, J => by
    unfold fanAboveHumpTail fanAboveHumpEven fanAboveHumpJoin
    rw [fanAboveHump_tail_iff r (k + 1)]
    simp only [fanAboveHumpFits, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.forall_bool, beq_iff_eq (α := Bool)]
    tauto

/-- The parity behind a rung. -/
theorem fanAboveHump_turn {g x y : ℕ} {d : Bool} (hd : (g % 2 == 1) = d) : fanAboveHumpTurn d x y = ((g + (x + y)) % 2 == 1) := by
  subst hd
  unfold fanAboveHumpTurn
  rcases Nat.mod_two_eq_zero_or_one g with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (x + y) with h2 | h2 <;> rw [Nat.add_mod g, h1, h2] <;> rfl

/-- The parities as equations at the nodes. -/
theorem fanAboveHump_even_iff : ∀ (r k : ℕ) (d : Bool) (g : Bool → ℕ), (∀ a, (g a % 2 == 1) = d) →
    (fanAboveHumpEven n₀ m₀ n m r k d ↔ ∀ a i, i ≤ r → ((if i = 0 then g a else m₀ a (k + i - 1) + m a (k + i - 1)) + (n₀ (k + i) + n (k + i)) + if i = r then 0 else m₀ a (k + i) + m a (k + i)) % 2 = 0)
  | 0, k, d, g, hg => by
    unfold fanAboveHumpEven
    constructor
    · intro h a i hi
      obtain rfl : i = 0 := by omega
      rw [fanAboveHump_turn (hg a)] at h
      have : (g a + (n₀ k + n k)) % 2 ≠ 1 := by simpa using h
      simp only [ite_true, add_zero]
      omega
    · intro h
      have := h false 0 le_rfl
      simp only [ite_true, add_zero] at this
      rw [fanAboveHump_turn (hg false), this]; rfl
  | r + 1, k, d, g, hg => by
    unfold fanAboveHumpEven
    have shift : ∀ a i, (if i + 1 = 0 then g a else m₀ a (k + (i + 1) - 1) + m a (k + (i + 1) - 1)) = if i = 0 then m₀ a k + m a k else m₀ a (k + 1 + i - 1) + m a (k + 1 + i - 1) := fun a i => by
      rw [ite_eq_right (by omega), show k + (i + 1) - 1 = k + i by omega, show k + 1 + i - 1 = k + i by omega]
      by_cases h : i = 0
      · subst h; simp
      · rw [ite_eq_right h]
    constructor
    · rintro ⟨h1, h2⟩ a i hi
      rcases i with _ | i
      · have := h1 a
        rw [fanAboveHump_turn (hg a)] at this
        have : ((m₀ a k + m a k) % 2 = 1) ↔ (g a + (n₀ k + n k)) % 2 = 1 := by rwa [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at this
        simp only [ite_true, add_zero, ite_eq_right (show ¬ 0 = r + 1 by omega)]
        omega
      · have := (fanAboveHump_even_iff r (k + 1) _ (fun a => m₀ a k + m a k) h1).1 h2 a i (by omega)
        rw [shift, show k + (i + 1) = k + 1 + i by omega]
        simpa using this
    · intro h
      have h1 : ∀ a, ((m₀ a k + m a k) % 2 == 1) = fanAboveHumpTurn d (n₀ k) (n k) := fun a => by
        have := h a 0 (by omega)
        simp only [ite_true, add_zero, ite_eq_right (show ¬ 0 = r + 1 by omega)] at this
        rw [fanAboveHump_turn (hg a), Bool.eq_iff_iff]
        simp only [beq_iff_eq]
        omega
      refine ⟨h1, (fanAboveHump_even_iff r (k + 1) _ (fun a => m₀ a k + m a k) h1).2 fun a i hi => ?_⟩
      have := h a (i + 1) (by omega)
      rw [shift, show k + (i + 1) = k + 1 + i by omega] at this
      simpa using this

/-- A set of nodes from column `k` on that no passage leaves. -/
structure FanAboveHumpClosed (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) (r k : ℕ) (U : Bool → ℕ → Prop) : Prop where
  side : ∀ a i, k ≤ i → i < k + r → m a i ≠ 0 → (U a i ↔ U a (i + 1))
  rung : ∀ i, k ≤ i → i ≤ k + r → n i ≠ 0 → (U false i ↔ U true i)

/-- `fanAboveHumpMeet` in words. -/
theorem fanAboveHump_meet {J : Bool} {x : ℕ} : fanAboveHumpMeet J x = true ↔ J = true ∨ x ≠ 0 := by simp [fanAboveHumpMeet]

/-- `fanAboveHumpNext` in words. -/
theorem fanAboveHump_next {J : Bool} {x y : ℕ} : fanAboveHumpNext J x y = true ↔ J = true ∧ x ≠ 0 ∧ y ≠ 0 := by simp [fanAboveHumpNext]

/-- If the half is joined, such a set is empty or everything. -/
theorem fanAboveHump_join_all : ∀ (r k : ℕ) (J : Bool), fanAboveHumpJoin n m r k J → ∀ U, FanAboveHumpClosed n m r k U → (J = true → (U false k ↔ U true k)) → ∀ a i, k ≤ i → i ≤ k + r → (U a i ↔ U false k)
  | 0, k, J, h, U, hU, hJ, a, i, h1, h2 => by
    obtain rfl : i = k := by omega
    have : U false i ↔ U true i := by
      rcases fanAboveHump_meet.1 h with h | h
      · exact hJ h
      · exact hU.rung i le_rfl (by omega) h
    cases a
    · exact Iff.rfl
    · exact this.symm
  | r + 1, k, J, ⟨h1, h2, h3⟩, U, hU, hJ, a, i, i1, i2 => by
    have ag : fanAboveHumpMeet J (n k) = true → (U false k ↔ U true k) := fun h => by
      rcases fanAboveHump_meet.1 h with h | h
      · exact hJ h
      · exact hU.rung k le_rfl (by omega) h
    have lk : ∀ a, m a k ≠ 0 → (U a k ↔ U a (k + 1)) := fun a => hU.side a k le_rfl (by omega)
    have ih := fanAboveHump_join_all r (k + 1) _ h3 U ⟨fun a i a1 a2 => hU.side a i (by omega) (by omega), fun i a1 a2 => hU.rung i (by omega) (by omega)⟩ fun h => by
      obtain ⟨j1, j2, j3⟩ := fanAboveHump_next.1 h
      rw [← lk _ j2, ← lk _ j3]; exact ag j1
    have base : ∀ a, U a k ↔ U false (k + 1) := by
      have t := ih true (k + 1) le_rfl (by omega)
      rcases h1 with h1 | ⟨j2, j3⟩
      · have := ag h1
        have : U false k ↔ U false (k + 1) := by
          rcases h2 with h2 | h2
          · exact lk _ h2
          · rw [this, lk _ h2]; exact t
        intro a; cases a
        · exact this
        · rw [← ag h1]; exact this
      · intro a; cases a
        · exact lk _ j2
        · rw [lk _ j3]; exact t
    rw [base false]
    rcases Nat.eq_or_lt_of_le i1 with rfl | i3
    · exact base a
    · exact ih a i i3 (by omega)

/-- If the half is not joined, there is a set that is neither empty nor everything. -/
theorem fanAboveHump_join_not : ∀ (r k : ℕ) (J : Bool), ¬ fanAboveHumpJoin n m r k J → ∃ U, FanAboveHumpClosed n m r k U ∧ (J = true → (U false k ↔ U true k)) ∧ ∃ a i a' i', (k ≤ i ∧ i ≤ k + r) ∧ (k ≤ i' ∧ i' ≤ k + r) ∧ U a i ∧ ¬ U a' i'
  | 0, k, J, h => by
    unfold fanAboveHumpJoin at h
    rw [fanAboveHump_meet, not_or, not_not] at h
    refine ⟨fun a _ => a = false, ⟨fun a i _ _ _ => Iff.rfl, fun i h1 h2 h3 => ?_⟩, fun hJ => absurd hJ h.1, false, k, true, k, by omega, by omega, rfl, by simp⟩
    obtain rfl : i = k := by omega
    exact absurd h.2 h3
  | r + 1, k, J, h => by
    by_cases c1 : m false k ≠ 0 ∨ m true k ≠ 0
    swap
    · push Not at c1
      refine ⟨fun _ i => i = k, ⟨fun a i h1 h2 h3 => ?_, fun _ _ _ _ => Iff.rfl⟩, fun _ => Iff.rfl, false, k, false, k + 1, by omega, by omega, rfl, by omega⟩
      have : i ≠ k := by rintro rfl; cases a; exacts [h3 c1.1, h3 c1.2]
      show i = k ↔ i + 1 = k
      omega
    by_cases c2 : fanAboveHumpMeet J (n k) = true ∨ (m false k ≠ 0 ∧ m true k ≠ 0)
    swap
    · rw [not_or, fanAboveHump_meet, not_or, not_not] at c2
      obtain ⟨⟨hJ, hn⟩, hm⟩ := c2
      obtain ⟨z, hz⟩ : ∃ z, m z k = 0 := by
        by_contra hc
        push Not at hc
        exact hm ⟨hc _, hc _⟩
      refine ⟨fun a i => a = z ∧ i = k, ⟨fun a i h1 h2 h3 => ?_, fun i h1 h2 h3 => ?_⟩, fun h => absurd h hJ, z, k, !z, k, by omega, by omega, ⟨rfl, rfl⟩, by simp⟩
      · have : ¬ (a = z ∧ i = k) := by rintro ⟨rfl, rfl⟩; exact h3 hz
        constructor
        · exact fun h => absurd h this
        · rintro ⟨-, h⟩; omega
      · have : i ≠ k := by rintro rfl; exact h3 hn
        simp [this]
    obtain ⟨U, hU, uJ, a, i, a', i', hi, hi', u1, u2⟩ := fanAboveHump_join_not r (k + 1) (fanAboveHumpNext (fanAboveHumpMeet J (n k)) (m false k) (m true k)) fun h' => h ⟨c2, c1, h'⟩
    by_cases c3 : fanAboveHumpMeet J (n k) = true
    · obtain ⟨b, hb⟩ : ∃ b, m b k ≠ 0 := by rcases c1 with h | h; exacts [⟨_, h⟩, ⟨_, h⟩]
      refine ⟨fun a i => if i = k then U b (k + 1) else U a i, ⟨fun a j h1 h2 h3 => ?_, fun j h1 h2 h3 => ?_⟩, fun _ => by simp, a, i, a', i', by omega, by omega, ?_, ?_⟩
      · simp only [ite_eq_right (show ¬ j + 1 = k by omega)]
        by_cases e : j = k
        · subst e
          simp only [ite_true]
          rcases Bool.eq_or_eq_not a b with rfl | rfl
          · exact Iff.rfl
          · have := uJ (fanAboveHump_next.2 ⟨c3, by cases b; exacts [hb, h3], by cases b; exacts [h3, hb]⟩)
            cases b
            · exact this
            · exact this.symm
        · simp only [ite_eq_right e]
          exact hU.side a j (by omega) (by omega) h3
      · by_cases e : j = k
        · simp [e]
        · simp only [ite_eq_right e]
          exact hU.rung j (by omega) (by omega) h3
      · simp only [ite_eq_right (show ¬ i = k by omega)]; exact u1
      · simp only [ite_eq_right (show ¬ i' = k by omega)]; exact u2
    · rw [fanAboveHump_meet, not_or, not_not] at c3
      refine ⟨fun a i => if i = k then U a (k + 1) else U a i, ⟨fun a j h1 h2 h3 => ?_, fun j h1 h2 h3 => ?_⟩, fun h => absurd h c3.1, a, i, a', i', by omega, by omega, ?_, ?_⟩
      · simp only [ite_eq_right (show ¬ j + 1 = k by omega)]
        by_cases e : j = k
        · simp [e]
        · simp only [ite_eq_right e]
          exact hU.side a j (by omega) (by omega) h3
      · have e : j ≠ k := by rintro rfl; exact h3 c3.2
        simp only [ite_eq_right e]
        exact hU.rung j (by omega) (by omega) h3
      · simp only [ite_eq_right (show ¬ i = k by omega)]; exact u1
      · simp only [ite_eq_right (show ¬ i' = k by omega)]; exact u2

/-! ### The whole ladder: the middle gap `p`, the columns behind it and before it -/

/-- The rungs behind gap `p`, and the side links there. -/
def fanAboveHumpOut {α : Type} (p : ℕ) (f : ℕ → α) (k : ℕ) : α := f (p + 1 + k)

/-- The rungs before gap `p`, from the gap on. -/
def fanAboveHumpIn {α : Type} (p : ℕ) (f : ℕ → α) (k : ℕ) : α := f (p - k)

/-- The side links before gap `p`, from the gap on. -/
def fanAboveHumpInSide {α : Type} (p : ℕ) (f : ℕ → α) (k : ℕ) : α := f (p - 1 - k)

/-- Sets on both halves that fit at the middle gap give a set on the ladder. -/
theorem fanAboveHump_closed (i1 : ∀ a j, m a j ≠ 0 → j < p + 1 + r) (i2 : ∀ i, n i ≠ 0 → i ≤ p + 1 + r) {R L : Bool → ℕ → Prop} (hR : FanAboveHumpClosed (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 R)
    (hL : FanAboveHumpClosed (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 L) (h : ∀ a, m a p ≠ 0 → (L a 0 ↔ R a 0)) : FanStatesClosed m n fun a j => if j ≤ p then L a (p - j) else R a (j - p - 1) := by
  refine ⟨fun a j hj => ?_, fun j hj => ?_⟩
  · have jK := i1 a j hj
    rcases Nat.lt_trichotomy j p with h1 | rfl | h1
    · simp only [ite_eq_left (show j ≤ p by omega), ite_eq_left (show j + 1 ≤ p by omega)]
      have := hL.side a (p - 1 - j) (Nat.zero_le _) (by omega) (by unfold fanAboveHumpInSide; rwa [show p - 1 - (p - 1 - j) = j by omega])
      rw [show p - 1 - j + 1 = p - j by omega] at this
      rw [show p - (j + 1) = p - 1 - j by omega]; exact this.symm
    · simpa using h a hj
    · simp only [ite_eq_right (show ¬ j ≤ p by omega), ite_eq_right (show ¬ j + 1 ≤ p by omega)]
      have := hR.side a (j - p - 1) (Nat.zero_le _) (by omega) (by unfold fanAboveHumpOut; rwa [show p + 1 + (j - p - 1) = j by omega])
      rwa [show j - p - 1 + 1 = j + 1 - p - 1 by omega] at this
  · have jK := i2 j hj
    by_cases h1 : j ≤ p
    · simp only [ite_eq_left h1]
      exact hL.rung (p - j) (Nat.zero_le _) (by omega) (by unfold fanAboveHumpIn; rwa [show p - (p - j) = j by omega])
    · simp only [ite_eq_right h1]
      exact hR.rung (j - p - 1) (Nat.zero_le _) (by omega) (by unfold fanAboveHumpOut; rwa [show p + 1 + (j - p - 1) = j by omega])

/-- **How the two halves of a connected walk are joined.** -/
theorem fanAboveHump_joins (i1 : ∀ a j, m a j ≠ 0 → j < p + 1 + r) (i2 : ∀ i, n i ≠ 0 → i ≤ p + 1 + r) (all : ∀ U, FanStatesClosed m n U → ∀ a i a' i', i ≤ p + 1 + r → i' ≤ p + 1 + r → (U a i ↔ U a' i')) :
    ∃ R L, (m false p ≠ 0 ∨ m true p ≠ 0) ∧ (if m false p ≠ 0 ∧ m true p ≠ 0 then (R ^^ L) = true else R = false ∧ L = false) ∧
      fanAboveHumpJoin (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 R ∧ fanAboveHumpJoin (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 L := by
  have key : ∀ R L : Bool → ℕ → Prop, FanAboveHumpClosed (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 R → FanAboveHumpClosed (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 L → (∀ a, m a p ≠ 0 → (L a 0 ↔ R a 0)) →
      (∀ a i a' i', i ≤ r → i' ≤ r → (R a i ↔ R a' i')) ∧ (∀ a i a' i', i ≤ p → i' ≤ p → (L a i ↔ L a' i')) ∧ (L false 0 ↔ R false 0) := fun R L hR hL h => by
    have A := all _ (fanAboveHump_closed i1 i2 hR hL h)
    refine ⟨fun a i a' i' hi hi' => ?_, fun a i a' i' hi hi' => ?_, ?_⟩
    · have := A a (p + 1 + i) a' (p + 1 + i') (by omega) (by omega)
      simpa [show ¬ p + 1 + i ≤ p by omega, show ¬ p + 1 + i' ≤ p by omega, show p + 1 + i - p - 1 = i by omega, show p + 1 + i' - p - 1 = i' by omega] using this
    · have := A a (p - i) a' (p - i') (by omega) (by omega)
      simpa [show p - (p - i) = i by omega, show p - (p - i') = i' by omega] using this
    · have := A false p false (p + 1) (by omega) (by omega)
      simpa using this
  have cst : ∀ (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) (r : ℕ) (Q : Prop), FanAboveHumpClosed n m r 0 fun _ _ => Q := fun _ _ _ _ => ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  have used : m false p ≠ 0 ∨ m true p ≠ 0 := by
    by_contra hc
    push Not at hc
    have := (key (fun _ _ => True) (fun _ _ => False) (cst _ _ _ _) (cst _ _ _ _) fun a ha => by cases a; exacts [absurd hc.1 ha, absurd hc.2 ha]).2.2
    simp at this
  by_cases both : m false p ≠ 0 ∧ m true p ≠ 0
  · -- a half joined at the gap by the other half
    have cR : fanAboveHumpJoin (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 true := by
      by_contra hc
      obtain ⟨U, hU, uJ, a, i, a', i', hi, hi', u1, u2⟩ := fanAboveHump_join_not _ _ _ hc
      have := (key U (fun _ _ => U false 0) hU (cst _ _ _ _) fun a _ => by cases a; exacts [Iff.rfl, uJ rfl]).1 a i a' i' (by omega) (by omega)
      exact u2 (this.1 u1)
    have cL : fanAboveHumpJoin (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 true := by
      by_contra hc
      obtain ⟨U, hU, uJ, a, i, a', i', hi, hi', u1, u2⟩ := fanAboveHump_join_not _ _ _ hc
      have := (key (fun _ _ => U false 0) U (cst _ _ _ _) hU fun a _ => by cases a; exacts [Iff.rfl, (uJ rfl).symm]).2.1 a i a' i' (by omega) (by omega)
      exact u2 (this.1 u1)
    by_cases h1 : fanAboveHumpJoin (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 false
    · exact ⟨false, true, used, by rw [ite_eq_left both]; rfl, h1, cL⟩
    by_cases h2 : fanAboveHumpJoin (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 false
    · exact ⟨true, false, used, by rw [ite_eq_left both]; rfl, cR, h2⟩
    exfalso
    obtain ⟨U, hU, -, a, i, a', i', hi, hi', u1, u2⟩ := fanAboveHump_join_not _ _ _ h1
    obtain ⟨U', hU', -, b, k, b', k', hk, hk', v1, v2⟩ := fanAboveHump_join_not _ _ _ h2
    have c1 : ¬ (U false 0 ↔ U true 0) := fun e => u2 (((key U (fun _ _ => U false 0) hU (cst _ _ _ _) fun a _ => by cases a; exacts [Iff.rfl, e]).1 a i a' i' (by omega) (by omega)).1 u1)
    have c2 : ¬ (U' false 0 ↔ U' true 0) := fun e => v2 (((key (fun _ _ => U' false 0) U' (cst _ _ _ _) hU' fun a _ => by cases a; exacts [Iff.rfl, e.symm]).2.1 b k b' k' (by omega) (by omega)).1 v1)
    by_cases c3 : U' false 0 ↔ U false 0
    · exact u2 (((key U U' hU hU' fun a _ => by cases a; exacts [c3, by tauto]).1 a i a' i' (by omega) (by omega)).1 u1)
    · have hN : FanAboveHumpClosed (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 fun a i => ¬ U' a i := ⟨fun a i h1 h2 h3 => not_congr (hU'.side a i h1 h2 h3), fun i h1 h2 h3 => not_congr (hU'.rung i h1 h2 h3)⟩
      exact u2 (((key U _ hU hN fun a _ => by cases a <;> tauto).1 a i a' i' (by omega) (by omega)).1 u1)
  · simp only [ne_eq] at both ⊢
    refine ⟨false, false, used, by rw [ite_eq_right both]; exact ⟨rfl, rfl⟩, ?_, ?_⟩
    all_goals
      obtain ⟨z, hz⟩ : ∃ z, ∀ a, m a p ≠ 0 → a = z := by
        by_cases h : m false p = 0
        · exact ⟨true, fun a ha => by cases a; exacts [absurd h ha, rfl]⟩
        · exact ⟨false, fun a ha => by cases a; exacts [rfl, absurd ⟨h, ha⟩ both]⟩
      by_contra hc
      obtain ⟨U, hU, -, a, i, a', i', hi, hi', u1, u2⟩ := fanAboveHump_join_not _ _ _ hc
    · exact u2 (((key U (fun _ _ => U z 0) hU (cst _ _ _ _) fun a ha => by rw [hz a ha]).1 a i a' i' (by omega) (by omega)).1 u1)
    · exact u2 (((key (fun _ _ => U z 0) U (cst _ _ _ _) hU fun a ha => by rw [hz a ha]).2.1 a i a' i' (by omega) (by omega)).1 u1)

/-- **The converse**: two joined halves and the middle gap give a connected walk. -/
theorem fanAboveHump_all {R L : Bool} (h0 : m false p ≠ 0 ∨ m true p ≠ 0) (h : if m false p ≠ 0 ∧ m true p ≠ 0 then (R ^^ L) = true else R = false ∧ L = false)
    (hR : fanAboveHumpJoin (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 R) (hL : fanAboveHumpJoin (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 L) {U : Bool → ℕ → Prop} (hU : FanStatesClosed m n U) :
    ∀ a i a' i', i ≤ p + 1 + r → i' ≤ p + 1 + r → (U a i ↔ U a' i') := by
  have uR : FanAboveHumpClosed (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 fun a i => U a (p + 1 + i) := ⟨fun a i _ _ h => hU.1 a _ h, fun i _ _ h => hU.2 _ h⟩
  have uL : FanAboveHumpClosed (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 fun a i => U a (p - i) := ⟨fun a i _ h2 h => by
    have := hU.1 a (p - 1 - i) h
    rw [show p - 1 - i + 1 = p - i by omega] at this
    show U a (p - i) ↔ U a (p - (i + 1))
    rw [show p - (i + 1) = p - 1 - i by omega]; exact this.symm, fun i _ _ h => hU.2 _ h⟩
  have aR := fanAboveHump_join_all _ _ _ hR _ uR
  have aL := fanAboveHump_join_all _ _ _ hL _ uL
  simp only [Nat.zero_le, true_imp_iff, Nat.zero_add, Nat.add_zero, Nat.sub_zero] at aR aL
  have lk := fun a => hU.1 a p
  have both : (R = true → (U false (p + 1) ↔ U true (p + 1))) ∧ (L = true → (U false p ↔ U true p)) := by
    by_cases hb : m false p ≠ 0 ∧ m true p ≠ 0
    · rw [ite_eq_left hb] at h
      have e1 := lk _ hb.1
      have e2 := lk _ hb.2
      cases R <;> cases L
      · simp at h
      · have := aR (by simp) true 0 (Nat.zero_le _)
        simp only [Nat.add_zero] at this
        exact ⟨by simp, fun _ => by tauto⟩
      · have := aL (by simp) true 0 (Nat.zero_le _)
        simp only [Nat.sub_zero] at this
        exact ⟨fun _ => by tauto, by simp⟩
      · simp at h
    · rw [ite_eq_right hb] at h
      rw [h.1, h.2]; simp
  have aR := aR both.1
  have aL := aL both.2
  have mid : U false p ↔ U false (p + 1) := by
    rcases h0 with h0 | h0
    · exact lk _ h0
    · have a1 := aR true 0 (Nat.zero_le _)
      have a2 := aL true 0 (Nat.zero_le _)
      simp only [Nat.add_zero, Nat.sub_zero] at a1 a2
      rw [← a1, ← a2]; exact lk _ h0
  have one : ∀ a i, i ≤ p + 1 + r → (U a i ↔ U false p) := fun a i hi => by
    by_cases h1 : i ≤ p
    · have := aL a (p - i) (by omega)
      rwa [show p - (p - i) = i by omega] at this
    · have := aR a (i - p - 1) (by omega)
      rw [show p + 1 + (i - p - 1) = i by omega] at this
      rw [this, mid]
  intro a i a' i' hi hi'
  rw [one a i hi, one a' i' hi']

/-- **The parities of both halves** are the equations at the nodes. -/
theorem fanAboveHump_evens {d : Bool} (i1 : ∀ a, m₀ a (p + 1 + r) = 0) (i2 : ∀ a, m a (p + 1 + r) = 0) (hd : ∀ a, ((m₀ a p + m a p) % 2 == 1) = d) :
    (fanAboveHumpEven (fanAboveHumpOut p n₀) (fun a => fanAboveHumpOut p (m₀ a)) (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 d ∧
      fanAboveHumpEven (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 d) ↔
    ∀ a j, j ≤ p + 1 + r → (fanStatesDeg m₀ n₀ (a, j) + fanStatesDeg m n (a, j)) % 2 = 0 := by
  rw [fanAboveHump_even_iff r 0 d _ hd, fanAboveHump_even_iff p 0 d _ hd]
  have oR : ∀ a i, i ≤ r → ((if i = 0 then m₀ a p + m a p else fanAboveHumpOut p (m₀ a) (0 + i - 1) + fanAboveHumpOut p (m a) (0 + i - 1)) + (fanAboveHumpOut p n₀ (0 + i) + fanAboveHumpOut p n (0 + i)) +
      if i = r then 0 else fanAboveHumpOut p (m₀ a) (0 + i) + fanAboveHumpOut p (m a) (0 + i)) = fanStatesDeg m₀ n₀ (a, p + 1 + i) + fanStatesDeg m n (a, p + 1 + i) := fun a i hi => by
    unfold fanStatesDeg fanAboveHumpOut
    simp only [ite_eq_right (show ¬ p + 1 + i = 0 by omega), Nat.zero_add]
    have e1 : (if i = 0 then m₀ a p + m a p else m₀ a (p + 1 + (i - 1)) + m a (p + 1 + (i - 1))) = m₀ a (p + 1 + i - 1) + m a (p + 1 + i - 1) := by
      split_ifs with h
      · subst h; rfl
      · rw [show p + 1 + (i - 1) = p + 1 + i - 1 by omega]
    have e2 : (if i = r then 0 else m₀ a (p + 1 + i) + m a (p + 1 + i)) = m₀ a (p + 1 + i) + m a (p + 1 + i) := by
      split_ifs with h
      · subst h; rw [i1, i2]
      · rfl
    rw [e1, e2]; ring
  have oL : ∀ a i, i ≤ p → ((if i = 0 then m₀ a p + m a p else fanAboveHumpInSide p (m₀ a) (0 + i - 1) + fanAboveHumpInSide p (m a) (0 + i - 1)) + (fanAboveHumpIn p n₀ (0 + i) + fanAboveHumpIn p n (0 + i)) +
      if i = p then 0 else fanAboveHumpInSide p (m₀ a) (0 + i) + fanAboveHumpInSide p (m a) (0 + i)) = fanStatesDeg m₀ n₀ (a, p - i) + fanStatesDeg m n (a, p - i) := fun a i hi => by
    unfold fanStatesDeg fanAboveHumpIn fanAboveHumpInSide
    simp only [Nat.zero_add]
    have e1 : (if i = 0 then m₀ a p + m a p else m₀ a (p - 1 - (i - 1)) + m a (p - 1 - (i - 1))) = m₀ a (p - i) + m a (p - i) := by
      split_ifs with h
      · subst h; rfl
      · rw [show p - 1 - (i - 1) = p - i by omega]
    have e2 : (if i = p then 0 else m₀ a (p - 1 - i) + m a (p - 1 - i)) = (if p - i = 0 then 0 else m₀ a (p - i - 1)) + (if p - i = 0 then 0 else m a (p - i - 1)) := by
      by_cases h : i = p
      · simp [h]
      · simp only [ite_eq_right h, ite_eq_right (show ¬ p - i = 0 by omega)]
        rw [show p - 1 - i = p - i - 1 by omega]
    rw [e1, e2]; ring
  constructor
  · rintro ⟨h1, h2⟩ a j hj
    by_cases c : j ≤ p
    · have := h2 a (p - j) (by omega)
      rwa [oL a _ (by omega), show p - (p - j) = j by omega] at this
    · have := h1 a (j - p - 1) (by omega)
      rwa [oR a _ (by omega), show p + 1 + (j - p - 1) = j by omega] at this
  · intro h
    exact ⟨fun a i hi => by rw [oR a i hi]; exact h a _ (by omega), fun a i hi => by rw [oL a i hi]; exact h a _ (by omega)⟩

/-- In each gap the two sides have the same parity against `P`. -/
theorem fanAboveHump_same (K : ℕ) (h : ∀ a j, j ≤ K → (fanStatesDeg m₀ n₀ (a, j) + fanStatesDeg m n (a, j)) % 2 = 0) : ∀ j, j ≤ K → (m₀ false j + m false j) % 2 = (m₀ true j + m true j) % 2
  | 0, _ => by
    have h1 := h false 0 (Nat.zero_le _)
    have h2 := h true 0 (Nat.zero_le _)
    simp only [fanStatesDeg, ite_true] at h1 h2
    omega
  | j + 1, hj => by
    have h1 := h false (j + 1) hj
    have h2 := h true (j + 1) hj
    have := fanAboveHump_same K h j (by omega)
    simp only [fanStatesDeg, ite_eq_right (show ¬ j + 1 = 0 by omega), Nat.add_sub_cancel] at h1 h2
    omega

end States

/-! ## The whole ladder -/

section Whole

variable {n₀ n : ℕ → ℕ} {m₀ m : Bool → ℕ → ℕ} {ρ w : ℕ → ℝ} {σ v : Bool → ℕ → ℝ} {p r : ℕ}

/-- **A walk on the ladder against `P = (n₀, m₀)`**: the middle gap `p`, whose longer side link is on the side `h`, `r` gaps behind it and `p` before it. -/
def FanAboveHumpWhole (p r : ℕ) (h : Bool) (n₀ : ℕ → ℕ) (m₀ : Bool → ℕ → ℕ) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) (d : Bool) : Prop :=
  ∃ R L, fanAboveHumpMid d (m₀ h p) (m₀ (!h) p) (m h p) (m (!h) p) R L = true ∧ fanAboveHumpTail (fanAboveHumpOut p n₀) (fun a => fanAboveHumpOut p (m₀ a)) (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 d R ∧
    fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0 d L

/-- Its price. -/
noncomputable def fanAboveHumpTotal (p r : ℕ) (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℝ :=
  (m false p * σ false p + m true p * σ true p) + fanAboveHumpCost (fanAboveHumpOut p ρ) (fun a => fanAboveHumpOut p (σ a)) (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 +
    fanAboveHumpCost (fanAboveHumpIn p ρ) (fun a => fanAboveHumpInSide p (σ a)) (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0

/-- **Two halves and a middle gap** are a walk. -/
theorem fanAboveHump_put (h : Bool) {d R L : Bool} {x y : ℕ} {nR nL : ℕ → ℕ} {mR mL : Bool → ℕ → ℕ} (hm : fanAboveHumpMid d (m₀ h p) (m₀ (!h) p) x y R L = true)
    (hR : fanAboveHumpTail (fanAboveHumpOut p n₀) (fun a => fanAboveHumpOut p (m₀ a)) nR mR r 0 d R) (hL : fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) nL mL p 0 d L) :
    ∃ n m, (∀ a j, m a j ≠ 0 → j < p + 1 + r) ∧ (∀ i, n i ≠ 0 → i ≤ p + 1 + r) ∧ FanAboveHumpWhole p r h n₀ m₀ n m d ∧
      fanAboveHumpTotal p r ρ σ n m = (x * σ h p + y * σ (!h) p) + fanAboveHumpCost (fanAboveHumpOut p ρ) (fun a => fanAboveHumpOut p (σ a)) nR mR r 0 + fanAboveHumpCost (fanAboveHumpIn p ρ) (fun a => fanAboveHumpInSide p (σ a)) nL mL p 0 := by
  set n : ℕ → ℕ := fun j => if j ≤ p then nL (p - j) else if j ≤ p + 1 + r then nR (j - p - 1) else 0 with hn
  set m : Bool → ℕ → ℕ := fun a j => if j < p then mL a (p - 1 - j) else if j = p then (if a = h then x else y) else if j < p + 1 + r then mR a (j - p - 1) else 0 with hm'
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
  have e1 : m h p = x := by simp [hm']
  have e2 : m (!h) p = y := by simp [hm']
  refine ⟨n, m, fun a j hj => ?_, fun i hi => ?_, ⟨R, L, by rw [e1, e2]; exact hm, fanAboveHump_tail_congr r 0 d R o1 o2 hR, fanAboveHump_tail_congr p 0 d L o3 o4 hL⟩, ?_⟩
  · by_contra hc
    exact hj (by simp only [hm']; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
  · by_contra hc
    exact hi (by simp only [hn]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
  · unfold fanAboveHumpTotal
    rw [← fanAboveHump_cost_congr r 0 o1 o2, ← fanAboveHump_cost_congr p 0 o3 o4, fanAboveHump_sides h fun a => (m a p : ℝ) * σ a p, e1, e2]

/-- **The weights of the ladder**: columns `0, …, N`; gap `j` has the size `2 ^ min(j, N - j)`, rung `i` the lower end `2 ^ min(i, N - i)`, the side link `h j` is as long as the gap and the other one at most as long.
`ρ`, `σ` are the lower ends, `w`, `v` the weights, at most `41/20` times as large. -/
structure FanAboveHumpSizes (N : ℕ) (h : ℕ → Bool) (ρ w : ℕ → ℝ) (σ v : Bool → ℕ → ℝ) : Prop where
  rung : ∀ i ≤ N, ρ i = 2 ^ min i (N - i)
  long : ∀ j < N, σ (h j) j = 2 ^ min j (N - j)
  short : ∀ j < N, 0 ≤ σ (!h j) j ∧ σ (!h j) j ≤ 2 ^ min j (N - j)
  rung_ok : ∀ i ≤ N, ρ i ≤ w i ∧ w i ≤ 41 / 20 * ρ i
  side_ok : ∀ a, ∀ j < N, σ a j ≤ v a j ∧ v a j ≤ 41 / 20 * σ a j

/-- The half behind the middle gap. -/
theorem FanAboveHumpSizes.out {h : ℕ → Bool} (H : FanAboveHumpSizes (p + 1 + r) h ρ w σ v) (hr : r ≤ p) :
    FanAboveHumpHalf false r (fun k => 2 ^ r / 2 ^ k) (fanAboveHumpOut p h) (fanAboveHumpOut p ρ) (fanAboveHumpOut p w) (fun a => fanAboveHumpOut p (σ a)) (fun a => fanAboveHumpOut p (v a)) := by
  have e : ∀ k ≤ r, (2 : ℝ) ^ min (p + 1 + k) (p + 1 + r - (p + 1 + k)) = 2 ^ r / 2 ^ k := fun k hk => by
    rw [show min (p + 1 + k) (p + 1 + r - (p + 1 + k)) = r - k by omega, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hk]
  refine ⟨fun k => by positivity, fun k => by rw [pow_succ]; field_simp, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => H.rung_ok _ (by omega), fun a k hk => H.side_ok a _ (by omega)⟩
  · have := H.rung (p + 1 + k) (by omega)
    rw [e k hk] at this
    simpa [fanAboveHumpRung, fanAboveHumpOut] using this
  · have := H.long (p + 1 + k) (by omega)
    rwa [e k hk.le] at this
  · have := H.short (p + 1 + k) (by omega)
    rwa [e k hk.le] at this

/-- The half before the middle gap. -/
theorem FanAboveHumpSizes.into {h : ℕ → Bool} (H : FanAboveHumpSizes (p + 1 + r) h ρ w σ v) (hr : p ≤ r + 1) :
    FanAboveHumpHalf true p (fun k => 2 ^ p / 2 / 2 ^ k) (fanAboveHumpInSide p h) (fanAboveHumpIn p ρ) (fanAboveHumpIn p w) (fun a => fanAboveHumpInSide p (σ a)) (fun a => fanAboveHumpInSide p (v a)) := by
  have e : ∀ k < p, (2 : ℝ) ^ min (p - 1 - k) (p + 1 + r - (p - 1 - k)) = 2 ^ p / 2 / 2 ^ k := fun k hk => by
    rw [show min (p - 1 - k) (p + 1 + r - (p - 1 - k)) = p - 1 - k by omega, div_div, eq_div_iff (by positivity), ← pow_succ', ← pow_add, show p - 1 - k + (k + 1) = p by omega]
  refine ⟨fun k => by positivity, fun k => by rw [pow_succ]; field_simp, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => H.rung_ok _ (by omega), fun a k hk => H.side_ok a _ (by omega)⟩
  · have := H.rung (p - k) (by omega)
    rw [show min (p - k) (p + 1 + r - (p - k)) = p - k by omega] at this
    show ρ (p - k) = _
    have e2 : (2 : ℝ) ^ (p - k) * 2 ^ k = 2 ^ p := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [this, fanAboveHumpRung, ite_eq_left rfl, ← e2]
    push_cast; field_simp
  · have := H.long (p - 1 - k) (by omega)
    rwa [e k hk] at this
  · have := H.short (p - 1 - k) (by omega)
    rwa [e k hk] at this

/-- **The exchange**: for a walk `P` and a tour there are two other walks that pay for the difference. -/
theorem fanAboveHump_exchange {h : ℕ → Bool} (H : FanAboveHumpSizes (p + 1 + r) h ρ w σ v) (hr : r = p ∨ r + 1 = p) (p1 : ∀ k, n₀ k ≤ 2) (p2 : ∀ a k, m₀ a k ≤ 2) (t1 : ∀ k, n k ≤ 2) (t2 : ∀ a k, m a k ≤ 2) {d : Bool}
    (hP : FanAboveHumpWhole p r (h p) n₀ m₀ n₀ m₀ false) (hT : FanAboveHumpWhole p r (h p) n₀ m₀ n m d) :
    ∃ nx mx ny my dx dy, ((∀ a j, mx a j ≠ 0 → j < p + 1 + r) ∧ (∀ i, nx i ≠ 0 → i ≤ p + 1 + r) ∧ FanAboveHumpWhole p r (h p) n₀ m₀ nx mx dx) ∧ ((∀ a j, my a j ≠ 0 → j < p + 1 + r) ∧ (∀ i, ny i ≠ 0 → i ≤ p + 1 + r) ∧ FanAboveHumpWhole p r (h p) n₀ m₀ ny my dy) ∧
      fanAboveHumpDiff (fanAboveHumpTotal p r w v n₀ m₀) (fanAboveHumpTotal p r w v n m) (fanAboveHumpTotal p r ρ σ n₀ m₀) (fanAboveHumpTotal p r ρ σ nx mx) (fanAboveHumpTotal p r ρ σ ny my) ≤ 0 := by
  obtain ⟨R, L, P1, P2, P3⟩ := hP
  obtain ⟨R', L', T1, T2, T3⟩ := hT
  obtain ⟨o, ho⟩ : ∃ o : Bool, o = decide (r = p) := ⟨_, rfl⟩
  have key := fanAboveHump_mid_ok o d R L R' L' ⟨m₀ (h p) p, by have := p2 (h p) p; omega⟩ ⟨m₀ (!h p) p, by have := p2 (!h p) p; omega⟩ ⟨m (h p) p, by have := t2 (h p) p; omega⟩ ⟨m (!h p) p, by have := t2 (!h p) p; omega⟩ P1 T1
  have l0 : (0 : ℝ) < 2 ^ p := by positivity
  have mp : min p (p + 1 + r - p) = p := by omega
  have long := H.long p (by omega)
  obtain ⟨s0, s1⟩ := H.short p (by omega)
  rw [mp] at long s1
  obtain ⟨z, hz, hle⟩ := fanAboveHump_some key (s := σ (!h p) p / 2 ^ p) (by positivity) ((div_le_one l0).2 s1)
  simp only [fanAboveHumpMidValues, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨e, he, f, hf, A, hA, B, ⟨hB, ⟨a1, b1⟩, hs⟩, rfl⟩ := hz
  have mA := (List.mem_filter.1 hA).2
  have mB := (List.mem_filter.1 hB).2
  obtain ⟨n1, m1, n2, m2, X1, Y1, ih1⟩ := fanAboveHump_half (n₀ := fanAboveHumpOut p n₀) (m₀ := fun a => fanAboveHumpOut p (m₀ a)) (n := fanAboveHumpOut p n) (m := fun a => fanAboveHumpOut p (m a)) (H.out (by omega)) (fun k => p1 _) (fun a k => p2 a _) (fun k => t1 _) (fun a k => t2 a _) r 0 _ _ _ (by omega) P2 T2 e he
  obtain ⟨n3, m3, n4, m4, X2, Y2, ih2⟩ : ∃ nx mx ny my, fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) nx mx p 0 e.1.1 A.2.2 ∧ fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) ny my p 0 e.2.1.1 B.2.2 ∧
      fanAboveHumpDiff (fanAboveHumpCost (fanAboveHumpIn p w) (fun a => fanAboveHumpInSide p (v a)) (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) p 0) (fanAboveHumpCost (fanAboveHumpIn p w) (fun a => fanAboveHumpInSide p (v a)) (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0)
        (fanAboveHumpCost (fanAboveHumpIn p ρ) (fun a => fanAboveHumpInSide p (σ a)) (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) p 0) (fanAboveHumpCost (fanAboveHumpIn p ρ) (fun a => fanAboveHumpInSide p (σ a)) nx mx p 0) (fanAboveHumpCost (fanAboveHumpIn p ρ) (fun a => fanAboveHumpInSide p (σ a)) ny my p 0) ≤ (f.2.2 : ℝ) * (2 ^ p / 2 / 2 ^ 0) := by
    obtain ⟨nx, mx, ny, my, X, Y, ih⟩ := fanAboveHump_half (n₀ := fanAboveHumpIn p n₀) (m₀ := fun a => fanAboveHumpInSide p (m₀ a)) (n := fanAboveHumpIn p n) (m := fun a => fanAboveHumpInSide p (m a)) (H.into (by omega)) (fun k => p1 _) (fun a k => p2 a _) (fun k => t1 _) (fun a k => t2 a _) p 0 _ _ _ (by omega) P3 T3 f hf
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at X; rw [h2] at Y
      exact ⟨nx, mx, ny, my, X, Y, ih⟩
    · rw [h2] at X; rw [h1] at Y
      refine ⟨ny, my, nx, mx, Y, X, ?_⟩
      unfold fanAboveHumpDiff at ih ⊢
      linarith
  rw [a1] at mA; rw [b1] at mB
  obtain ⟨nx, mx, x1, x2, x3, x4⟩ := fanAboveHump_put (ρ := ρ) (σ := σ) (h p) mA X1 X2
  obtain ⟨ny, my, y1, y2, y3, y4⟩ := fanAboveHump_put (ρ := ρ) (σ := σ) (h p) mB Y1 Y2
  refine ⟨nx, mx, ny, my, _, _, ⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, ?_⟩
  rw [x4, y4]
  obtain ⟨g1, g2⟩ := H.side_ok (h p) p (by omega)
  obtain ⟨g3, g4⟩ := H.side_ok (!h p) p (by omega)
  have G1 := fanAboveHump_gain (p2 (h p) p) (t2 (h p) p) (by rw [long]; positivity) g1 g2
  have G2 := fanAboveHump_gain (p2 (!h p) p) (t2 (!h p) p) s0 g3 g4
  have hle' := mul_le_mul_of_nonneg_right hle l0.le
  push_cast at hle'
  have e1 : σ (!h p) p / 2 ^ p * 2 ^ p = σ (!h p) p := div_mul_cancel₀ _ l0.ne'
  have size : (2 : ℝ) ^ r / 2 ^ 0 = (if o then 2 else 1) * (2 ^ p / 2) := by
    rcases hr with rfl | rfl
    · simp only [ho, decide_true, ite_true]; ring
    · simp only [ho, show (r = r + 1) = False by simp, decide_false, Bool.false_eq_true, ite_false]; rw [pow_succ]; ring
  rw [size] at ih1
  unfold fanAboveHumpDiff at ih1 ih2 ⊢
  simp only [fanAboveHumpTotal]
  rw [fanAboveHump_sides (h p) fun a => (m₀ a p : ℝ) * v a p, fanAboveHump_sides (h p) fun a => (m a p : ℝ) * v a p, fanAboveHump_sides (h p) fun a => (m₀ a p : ℝ) * σ a p]
  generalize σ (!h p) p / 2 ^ p = s at hle' e1
  rw [← e1] at G2 ⊢
  rw [long] at G1 ⊢
  cases o
  · simp only [Bool.false_eq_true, ite_false] at ih1 hle'
    linarith
  · simp only [ite_true] at ih1 hle'
    linarith

/-- The price as two sums. -/
theorem fanAboveHump_cost_sum : ∀ r k : ℕ, fanAboveHumpCost ρ σ n m r k = ∑ i ∈ Finset.range r, ((m false (k + i) : ℝ) * σ false (k + i) + (m true (k + i) : ℝ) * σ true (k + i)) + ∑ i ∈ Finset.range (r + 1), (n (k + i) : ℝ) * ρ (k + i)
  | 0, k => by simp [fanAboveHumpCost]
  | r + 1, k => by
    have e1 := Finset.sum_range_succ' (fun i => (m false (k + i) : ℝ) * σ false (k + i) + (m true (k + i) : ℝ) * σ true (k + i)) r
    have e2 := Finset.sum_range_succ' (fun i => (n (k + i) : ℝ) * ρ (k + i)) (r + 1)
    rw [fanAboveHumpCost, fanAboveHump_cost_sum r (k + 1), e1, e2]
    simp only [Nat.add_zero, show ∀ i, k + 1 + i = k + (i + 1) from fun i => by omega]
    ring

/-- The price on the ladder is that of the two halves and the middle gap. -/
theorem fanAboveHump_total {V : Type} (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : fanStatesCost (p + 1 + r) c w m n = fanAboveHumpTotal p r (rungsRung c w) (rungsSide c w) n m := by
  unfold fanStatesCost fanAboveHumpTotal
  rw [fanAboveHump_cost_sum, fanAboveHump_cost_sum, Finset.sum_range_add, Finset.sum_range_succ, show p + 1 + r + 1 = p + 1 + (r + 1) by omega, Finset.sum_range_add _ (p + 1)]
  simp only [fanAboveHumpOut, fanAboveHumpIn, fanAboveHumpInSide, Nat.zero_add]
  rw [Finset.sum_range_reflect (fun j => (m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) p]
  have := Finset.sum_range_reflect (fun j => (n j : ℝ) * rungsRung c w j) (p + 1)
  simp only [Nat.add_sub_cancel] at this
  rw [this]
  ring

end Whole

/-! ## Following the least walk -/

section Plan

/-- One or two passages instead of many. -/
def fanAboveHumpFew (x : ℕ) : ℕ := if x = 0 then 0 else if x % 2 = 1 then 1 else 2

/-- At most two, at most as many, and with the same parity. -/
theorem fanAboveHump_few (x : ℕ) : fanAboveHumpFew x ≤ 2 ∧ fanAboveHumpFew x ≤ x ∧ (fanAboveHumpFew x ≠ 0 ↔ x ≠ 0) ∧ fanAboveHumpFew x % 2 = x % 2 := by
  unfold fanAboveHumpFew
  split_ifs <;> omega

/-- **The passages of a walk from `s` to `t` through all nodes.** -/
structure FanAboveHumpUse (K : ℕ) (s t : Bool × ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : Prop where
  inside : FanStatesIn K m n
  even : ∀ z, Even (fanStatesDeg m n z + (if z = s then 1 else 0) + if z = t then 1 else 0)
  all : ∀ U, FanStatesClosed m n U → ∀ a i a' i', i ≤ K → i' ≤ K → (U a i ↔ U a' i')

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {x y : ℕ} {b b' : Bool} {s t : Bool × ℕ} {m₀ m : Bool → ℕ → ℕ} {n₀ n : ℕ → ℕ} {p r : ℕ}

/-- Every tour has such passages, each link at most twice, at no higher price. -/
theorem fanAboveHump_use (H : RungsLadder G B K c) (hx : x ≤ K) (hy : y ≤ K) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) :
    ∃ m n, FanAboveHumpUse K (b, x) (b', y) m n ∧ (∀ i, n i ≤ 2) ∧ (∀ a j, m a j ≤ 2) ∧ ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → fanStatesCost K c w m n ≤ walkWeight w Q := by
  obtain ⟨m, n, h1, h2, h3, h5, -, -⟩ := fanBell_count H hx hy hQ
  have few := fanAboveHump_few
  refine ⟨fun a j => fanAboveHumpFew (m a j), fun i => fanAboveHumpFew (n i), ⟨⟨fun a j hj => h1.1 a j ((few _).2.2.1.1 hj), fun i hi => h1.2 i ((few _).2.2.1.1 hi)⟩, fun z => ?_, fun U hU a i a' i' hi hi' => ?_⟩, fun i => (few _).1, fun a j => (few _).1, fun w hw => ?_⟩
  · have := h3 z
    rw [Nat.even_iff] at this ⊢
    have e1 := (few (n z.2)).2.2.2
    have e2 := (few (m z.1 (z.2 - 1))).2.2.2
    have e3 := (few (m z.1 z.2)).2.2.2
    unfold fanStatesDeg at this ⊢
    by_cases h : z.2 = 0
    · simp only [h, ite_true] at this e1 e3 ⊢; omega
    · simp only [ite_eq_right h] at this ⊢; omega
  · have hU : FanStatesClosed m n U := ⟨fun a j hj => hU.1 a j ((few _).2.2.1.2 hj), fun i hi => hU.2 i ((few _).2.2.1.2 hi)⟩
    by_cases hs : U b x
    · have := h5 U hU hs
      exact iff_of_true (this a i hi) (this a' i' hi')
    · have := h5 (fun a i => ¬ U a i) ⟨fun a j hj => not_congr (hU.1 a j hj), fun i hi => not_congr (hU.2 i hi)⟩ hs
      exact iff_of_false (this a i hi) (this a' i' hi')
  · rw [← h2 w]
    unfold fanStatesCost
    have cast : ∀ x : ℕ, ((fanAboveHumpFew x : ℕ) : ℝ) ≤ x := fun x => by exact_mod_cast (few x).2.1
    refine add_le_add (Finset.sum_le_sum fun j hj => add_le_add ?_ ?_) (Finset.sum_le_sum fun i hi => ?_)
    · exact mul_le_mul_of_nonneg_right (cast _) (hw _ _ (H.side false (Finset.mem_range.1 hj)))
    · exact mul_le_mul_of_nonneg_right (cast _) (hw _ _ (H.side true (Finset.mem_range.1 hj)))
    · exact mul_le_mul_of_nonneg_right (cast _) (hw _ _ (H.rung false (by have := Finset.mem_range.1 hi; omega)))

omit [DecidableEq V] in
/-- Such passages belong to a tour that is not dearer. -/
theorem FanAboveHumpUse.tour (H : RungsLadder G B K c) (u : FanAboveHumpUse K (b, x) (b', y) m n) (hx : x ≤ K) (hy : y ≤ K) (hne : (b, x) ≠ (b', y)) :
    ∃ l, ModesTour G B (c b x) (c b' y) l ∧ ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l ≤ fanStatesCost K c w m n := by
  obtain ⟨l, h1, h2, h3, -⟩ := fanStates_euler H u.inside hy hne u.even
  refine ⟨l, h1.tour fun z hz => ?_, h2⟩
  obtain ⟨a, j, hj, rfl⟩ := (H.mem z).1 hz
  exact (u.all _ h3 b x a j hx hj).1 (List.mem_of_mem_head? h1.head)

/-- The states of such a walk against another one. -/
theorem FanAboveHumpUse.whole (u₀ : FanAboveHumpUse (p + 1 + r) s t m₀ n₀) (u : FanAboveHumpUse (p + 1 + r) s t m n) (h : Bool) : FanAboveHumpWhole p r h n₀ m₀ n m ((m₀ h p + m h p) % 2 == 1) := by
  have z : ∀ {m n} (_ : FanAboveHumpUse (p + 1 + r) s t m n) (a : Bool), m a (p + 1 + r) = 0 := fun u a => by
    by_contra hc
    exact absurd (u.inside.1 a _ hc) (lt_irrefl _)
  have ev : ∀ a j, j ≤ p + 1 + r → (fanStatesDeg m₀ n₀ (a, j) + fanStatesDeg m n (a, j)) % 2 = 0 := fun a j _ => by
    have h1 := u₀.even (a, j)
    have h2 := u.even (a, j)
    rw [Nat.even_iff] at h1 h2
    omega
  have same := fanAboveHump_same _ ev p (by omega)
  have hd : ∀ a, ((m₀ a p + m a p) % 2 == 1) = ((m₀ h p + m h p) % 2 == 1) := fun a => by
    cases a <;> cases h <;> first | rfl | rw [same]
  obtain ⟨e1, e2⟩ := (fanAboveHump_evens (z u₀) (z u) hd).2 ev
  obtain ⟨R, L, j1, j2, j3, j4⟩ := fanAboveHump_joins u.inside.1 u.inside.2 u.all
  refine ⟨R, L, ?_, (fanAboveHump_tail_iff _ _ _ _).2 ⟨e1, j3⟩, (fanAboveHump_tail_iff _ _ _ _).2 ⟨e2, j4⟩⟩
  unfold fanAboveHumpMid
  rw [hd (!h)]
  have o : ∀ f : Bool → Prop, (f h ∧ f (!h) ↔ f false ∧ f true) ∧ (f h ∨ f (!h) ↔ f false ∨ f true) := fun f => by cases h <;> simp [and_comm, or_comm]
  have o1 := (o fun a => m a p ≠ 0).1
  have o2 := (o fun a => m a p ≠ 0).2
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
  refine ⟨o2.2 j1, ?_⟩
  by_cases c : m false p ≠ 0 ∧ m true p ≠ 0
  · rw [ite_eq_left c] at j2
    rw [ite_eq_left (o1.2 c)]; exact j2
  · rw [ite_eq_right c] at j2
    rw [ite_eq_right fun h => c (o1.1 h), j2.1, j2.2]; rfl

/-- **The converse**: a walk in these states goes from `s` to `t` through all nodes. -/
theorem FanAboveHumpWhole.use (u₀ : FanAboveHumpUse (p + 1 + r) s t m₀ n₀) {h d : Bool} (i1 : ∀ a j, m a j ≠ 0 → j < p + 1 + r) (i2 : ∀ i, n i ≠ 0 → i ≤ p + 1 + r) (W : FanAboveHumpWhole p r h n₀ m₀ n m d) : FanAboveHumpUse (p + 1 + r) s t m n := by
  obtain ⟨R, L, h1, h2, h3⟩ := W
  obtain ⟨e1, j1⟩ := (fanAboveHump_tail_iff _ _ _ _).1 h2
  obtain ⟨e2, j2⟩ := (fanAboveHump_tail_iff _ _ _ _).1 h3
  unfold fanAboveHumpMid at h1
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq (α := Bool)] at h1
  obtain ⟨⟨⟨d1, d2⟩, u1⟩, u2⟩ := h1
  have o : ∀ f : Bool → Prop, (f h ∧ f (!h) ↔ f false ∧ f true) ∧ (f h ∨ f (!h) ↔ f false ∨ f true) := fun f => by cases h <;> simp [and_comm, or_comm]
  have o1 := (o fun a => m a p ≠ 0).1
  have o2 := (o fun a => m a p ≠ 0).2
  have hd : ∀ a, ((m₀ a p + m a p) % 2 == 1) = d := fun a => by
    rcases Bool.eq_or_eq_not a h with rfl | rfl
    · exact d1
    · exact d2
  have z : ∀ a, m a (p + 1 + r) = 0 := fun a => by
    by_contra hc
    exact absurd (i1 a _ hc) (lt_irrefl _)
  have z₀ : ∀ a, m₀ a (p + 1 + r) = 0 := fun a => by
    by_contra hc
    exact absurd (u₀.inside.1 a _ hc) (lt_irrefl _)
  have ev := (fanAboveHump_evens z₀ z hd).1 ⟨e1, e2⟩
  refine ⟨⟨i1, i2⟩, fun q => ?_, fun U hU => fanAboveHump_all (R := R) (L := L) (o2.1 u1) ?_ j1 j2 hU⟩
  · have h1 := u₀.even q
    rw [Nat.even_iff] at h1 ⊢
    by_cases hq : q.2 ≤ p + 1 + r
    · have := ev q.1 q.2 hq
      simp only [Prod.mk.eta] at this
      omega
    · have zero : ∀ {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}, (∀ a j, m a j ≠ 0 → j < p + 1 + r) → (∀ i, n i ≠ 0 → i ≤ p + 1 + r) → fanStatesDeg m n q = 0 := fun {m n} i1 i2 => by
        have a1 : n q.2 = 0 := by by_contra hc; exact hq (i2 _ hc)
        have a2 : m q.1 q.2 = 0 := by by_contra hc; have := i1 _ _ hc; omega
        have a3 : m q.1 (q.2 - 1) = 0 := by by_contra hc; have := i1 _ _ hc; omega
        simp [fanStatesDeg, a1, a2, a3]
      rw [zero u₀.inside.1 u₀.inside.2] at h1
      rw [zero i1 i2]; exact h1
  · by_cases c : m false p ≠ 0 ∧ m true p ≠ 0
    · rw [ite_eq_left (o1.2 c)] at u2
      rw [ite_eq_left c]; exact u2
    · rw [ite_eq_right fun h => c (o1.1 h)] at u2
      rw [ite_eq_right c]; simpa using u2

/-- **The plan**: follow a tour of least price at the lower ends. -/
theorem fanAboveHump_plan [Fintype V] {N : ℕ} (hN : 1 ≤ N) (H : RungsLadder G B N c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h2 : θ ≤ 41 / 20) {h : ℕ → Bool} (hr : ∀ i ≤ N, rungsRung c lo i = 2 ^ min i (N - i)) (hl : ∀ j < N, rungsSide c lo (h j) j = 2 ^ min j (N - j))
    (hs : ∀ j < N, rungsSide c lo (!h j) j ≤ 2 ^ min j (N - j)) (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (199 / 100) W := by
  obtain ⟨p, r, rfl, hpr⟩ : ∃ p r, N = p + 1 + r ∧ (r = p ∨ r + 1 = p) := ⟨N / 2, N - N / 2 - 1, by omega, by omega⟩
  have hlo' : ∀ u v, BranchLink G B u v → 0 ≤ lo s(u, v) := fun u v h => (hlo u v h).le
  -- a tour of least price
  obtain ⟨L₁, hL₁, -⟩ := fanAboveLast_walk H hx hy b b'
  obtain ⟨P, hP, hmin⟩ := fanStates_shortest (lo := lo) (T := ModesTour G B (c b x) (c b' y)) hlo (fun l hl => hl.chain) ⟨L₁, hL₁⟩
  obtain ⟨m₀, n₀, u₀, p1, p2, hle⟩ := fanAboveHump_use H hx hy hP
  obtain ⟨l, hl1, hl2⟩ := u₀.tour H hx hy hne
  refine ⟨fun _ => l, fun _ _ => Or.inl rfl, fun _ => hl1, fun w hw Q hQ => ?_⟩
  obtain ⟨m, n, u, t1, t2, hT⟩ := fanAboveHump_use H hx hy hQ
  have hw0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := fun u v h => (hlo' u v h).trans (hw u v h).1
  obtain ⟨ok1, ok2⟩ := H.ok hlo hw
  have S : FanAboveHumpSizes (p + 1 + r) h (rungsRung c lo) (rungsRung c w) (rungsSide c lo) (rungsSide c w) := by
    refine ⟨hr, hl, fun j hj => ⟨(ok1 _ j hj).1.le, hs j hj⟩, fun i hi => ⟨(ok2 i hi).2.1, (ok2 i hi).2.2.trans (mul_le_mul_of_nonneg_right h2 (ok2 i hi).1.le)⟩, fun a j hj => ⟨(ok1 a j hj).2.1, (ok1 a j hj).2.2.trans (mul_le_mul_of_nonneg_right h2 (ok1 a j hj).1.le)⟩⟩
  have wP := u₀.whole u₀ (h p)
  rw [show ((m₀ (h p) p + m₀ (h p) p) % 2 == 1) = false by rw [show (m₀ (h p) p + m₀ (h p) p) % 2 = 0 by omega]; rfl] at wP
  obtain ⟨nx, mx, ny, my, dx, dy, ⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, key⟩ := fanAboveHump_exchange S hpr p1 p2 t1 t2 wP (u₀.whole u (h p))
  have least : ∀ {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}, FanAboveHumpUse (p + 1 + r) (b, x) (b', y) m n → fanStatesCost (p + 1 + r) c lo m₀ n₀ ≤ fanStatesCost (p + 1 + r) c lo m n := fun {m n} u => by
    obtain ⟨l', a1, a2⟩ := u.tour H hx hy hne
    exact (hle lo hlo').trans ((hmin l' a1).trans (a2 lo hlo'))
  have X := least (x3.use u₀ x1 x2)
  have Y := least (y3.use u₀ y1 y2)
  have a1 := hl2 w hw0
  have a2 := hT w hw0
  rw [fanAboveHump_total] at a1 a2
  rw [fanAboveHump_total, fanAboveHump_total] at X Y
  unfold fanAboveHumpDiff at key
  linarith

end Plan

/-! ## The ratio, and the instances -/

section Rule

/-- **Links and rungs `2 ^ min(j, n - j)`, `s` and `t` any two nodes, `ϑ ≤ 41/20`**: one rule has ratio at most `199/100` for every length `n ≥ 1`, every change of the short side and all shorter links. -/
theorem fanAboveHump_ratio {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ min j (n - j)) (h1 : 1 ≤ θ) (h2 : θ ≤ 41 / 20) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else 2 ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then 2 ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ 199 / 100 := by
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := fun i => 2 ^ min i (n - i)) (α := fun j => if f j then 2 ^ min j (n - j) else σ j) (β := fun j => if f j then σ j else 2 ^ min j (n - j)) p (fun j => by split_ifs; exacts [p j, (hσ j).1]) (fun j => by split_ifs; exacts [(hσ j).1, p j]) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  obtain ⟨W, hW⟩ := fanAboveHump_plan (θ := I'.vartheta) (h := fun j => !f j) hn H pos (by rw [hv]; exact h2) e1 (fun j hj => by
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

/-- **Items (2) and (3) for `2 < ϑ ≤ 41/20`**: the ratio is at most `min(ϑ, 2) - 1/100`, for every length, `s` and `t` any two nodes. -/
theorem fanAboveHump_two {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ 2 ^ min j (n - j)) (h1 : 2 < θ) (h2 : θ ≤ 41 / 20) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else 2 ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then 2 ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (199 / 100)) J ∧ ratio (fanAboveLastRule (199 / 100)) J ≤ min θ 2 - 1 / 100 := by
  obtain ⟨I, c, a1, a2, a3, a4, a5, a6, a7, a8⟩ := fanAboveHump_ratio hn hσ (by linarith) h2 f b b' hx hy hne
  refine ⟨I, c, a1, a2, a3, a4, a5, a6, a7, fun J hJ => ⟨(a8 J hJ).1, (a8 J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

end Rule

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
