module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpWide
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `q ^ min(j, n - j)` for all real `q` from `51/50` to `10`, `ϑ` slightly above `2`

Hub task #7843 (continues `EstimatesFanAboveHumpWide`, #7833), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for a class of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (3) of the task is proved on explicit ranges**: links `q ^ min(j, n - j)` for every real `q` in `[51/50, 10]`, with a bound on `ϑ` that depends on `q`.
**Items (1) and (2) are not proved**: for `q = 2` and `56/25 < ϑ < 941/251` there is neither a rule nor a lower bound here.  For `q = 2` this file gives nothing new (`fanAboveHumpWide_ratio` reaches `56/25`).

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  All sizes are lower ends.  One side link of gap `j` is `q ^ min(j, n - j)`, the other one anything in `(0, q ^ min(j, n - j)]`, on either side; rung `i` is `q ^ min(i, n - i)`.

The ranges (`FanAboveHumpFarRange`): `51/50 ≤ q`, and `q ≤ 4` with `ϑ ≤ 17/8`, or `q ≤ 7` with `ϑ ≤ 33/16`, or `q ≤ 10` with `ϑ ≤ 101/50`.

1. `fanAboveHumpFar_ratio`: in these ranges the rule `fanAboveLastRule (399 / 200)` has ratio at most `399/200` for all `ϑ ≥ 1`, all lengths `n ≥ 1`, all changes of the short side, all shorter links, and `s`, `t` any two different nodes.
2. `fanAboveHumpFar_two`: for `ϑ > 2` this is `min(ϑ, 2) - 1/200`.
3. `fanAboveHumpFar_plan` is the same for walks, for any data that pass the check `FanAboveHumpFarOk`.

## Proof

*The rule* is that of `EstimatesFanAboveHumpWide`: the robot follows a walk of least robust price (`fanAboveHumpFarTotal`).  The price depends only on the lower ends, which the robot knows, so the walk is fixed before the start.  Here the prices also depend on the range of `q` and, at the middle gap, on the parity of `n`.

*The exchange* (`fanAboveHumpFar_exchange`, `fanAboveHumpFar_half`) is that of the same file: for the walk `P` of the robot, any tour `T` and the robust price `Φ` there are two more walks `X`, `Y` with `10000 (w(P) - 399/200 · w(T)) + Φ(X) + Φ(Y) - 2 Φ(P) ≤ 0`.

*All `q` at once.*  The bounds of the table are measured in the size of the **rung** of the column (in `EstimatesFanAboveHumpWide`: of the gap).  Then the gap behind a column has the size `1` or `u = 1/q`, the next rung has the size `u`, and the inequality of one step is linear in `u`, and piecewise linear in the size `s` of the shorter link.  So it is enough to check the four corners: two neighbours among `s = 0, 1/2, 1`, and the two ends of a range of `u` (`fanAboveHumpFar_step`, `fanAboveHumpFar_middle`).  In a few cases no single choice of moves for `X`, `Y` is good at all four corners, but an average of two choices in eighths is; then at each place one of the two is good (`fanAboveHumpFar_seg`).

*The data* (`fanAboveHumpFarData1`, …, `fanAboveHumpFarData7`): prices and a table for each of the ranges `[51/50, 5/4]`, `[5/4, 3/2]`, `[3/2, 7/4]`, `[7/4, 2]`, `[2, 4]`, `[4, 7]`, `[7, 10]` of `q`.  The check is a finite one, by the kernel (`decide +kernel`).

*Parities, connections and tours* are taken from `EstimatesFanAboveHump`.

## By computation (no theorem rests on this)

* The data were found by linear programming: for fixed choices of the moves the best prices and bounds are a linear program; then the choices are improved, and so on, starting from the prices of #7833.  Less than `25` CPU-minutes for all searches of this task, by estimate.
* **How far this method goes.**  Excess of the bound at the middle gap, in units of this gap, for the ratio `399/200` (negative means that the method works), for one set of prices on the whole range of `q`:
  `[2, 3]`: `-0.05` at `ϑ = 2.15`, `-0.005` at `2.18`; `[2, 4]`: `-0.009` at `2.125`; `[2, 5]`: `-0.003` at `2.1`; `[2, 7]`: `-0.023` at `2.05`; `[4, 7]`: `-0.012` at `2.0625`; `[2, 8]`: `-0.046` at `2.02`; `[7, 10]`: `-0.032` at `2.02`.
  It failed for `q = 3` at `2.2` (`0.011`), `[3, 4]` at `2.15` (`0.018`), `[2, 4]` at `2.15` even for the ratio `1.998` (`0.021`), and `[1.01, 1.25]` at `2.125`.  These are local optima, so they do not show that no other prices work.
* **Large `q`** (by hand, not in Lean).  A fixed walk that passes the middle gap once can be made to take the dearer of two links with the same lower end, and for large `q` this gap outweighs all others.  So no fixed walk can have a ratio below a given number `< ϑ` for all `q`, and the bound on `ϑ` has to fall towards `2` as `q` grows.  A robot that sees both links before it chooses would not have this problem; no such rule is proved here.

## Status

"Ladder" means `RungsLadder`, "few" means at most two passages of each link (`FanAboveHumpWideFew`), "a move" the passages of a rung and of the two side links behind it, "data" a `FanAboveHumpFarData` with `FanAboveHumpFarOk`, "`u` in range" that `den · u` lies between `lo` and `hi`.

| source | Lean | status |
|---|---|---|
| (none) prices, table and range of `1/q` | `FanAboveHumpFarData` | DEFINED |
| (none) worst weight of a link; the ends of `1/q`; prices of a gap; the bound for one move, for all moves, at the middle gap | `fanAboveHumpFarGain`, `fanAboveHumpFarEnd`, `fanAboveHumpFarGap`, `fanAboveHumpFarMid`, `fanAboveHumpFarValue`, `fanAboveHumpFarGoes`, `fanAboveHumpFarValues`, `fanAboveHumpFarMids` | DEFINED |
| (none) the check | `fanAboveHumpFarLow`, `fanAboveHumpFarSeg`, `FanAboveHumpFarStep`, `FanAboveHumpFarLast`, `FanAboveHumpFarMiddle`, `FanAboveHumpFarOk` | DEFINED |
| (none) **the seven data and their check** | `fanAboveHumpFarData1` to `fanAboveHumpFarData7`; `fanAboveHumpFar_out1`, `fanAboveHumpFar_into1`, `fanAboveHumpFar_ok1`, and so on to `7` | DEFINED; PROVED (finite checks by the kernel) |
| (none) one link at its worst weight | `fanAboveHumpFar_gain` | PROVED (hypotheses: data, at most two passages, weight in `[l, top / 10000 · l]`, `l ≥ 0`) |
| (none) four corners; one of two choices; the ends as parts of `u` | `fanAboveHumpFar_mean`, `fanAboveHumpFar_seg`, `fanAboveHumpFar_some`, `fanAboveHumpFar_ends` | PROVED (hypotheses: about numbers only, as stated there; for the last: data, `u` in range) |
| (none) prices as real numbers | `fanAboveHumpFarStretch`, `fanAboveHumpFarPart`, `fanAboveHumpFarMidPart`, `fanAboveHumpFarSum`, `fanAboveHumpFarTotal` | DEFINED |
| (none) **one step, and the middle gap, for all sizes and all `q`** | `fanAboveHumpFar_step`, `fanAboveHumpFar_middle` | PROVED (hypotheses: data, `u` in range, `0 ≤ s ≤ 1`, the check at this place) |
| (none) prices and moves put together | `fanAboveHumpFar_sum_congr`, `fanAboveHumpFar_cons`, `fanAboveHumpFar_put` | PROVED (hypotheses: a move of the list with a walk behind it; two halves and a middle gap that fit, few) |
| (none) sizes and weights of a half and of the ladder; powers | `FanAboveHumpFarHalf`, `FanAboveHumpFarSizes`; `FanAboveHumpFarSizes.out`, `FanAboveHumpFarSizes.into`; `fanAboveHumpFar_pow`, `fanAboveHumpFar_next` | DEFINED; PROVED (hypotheses: `q > 0`; for the halves `FanAboveHumpFarSizes`, `r ≤ p`, `p ≤ r + 1`) |
| (none) **one half** | `fanAboveHumpFar_half` | PROVED (hypotheses: data, `u > 0` in range, `FanAboveHumpFarHalf`, few, `P` and the tour in the states of the entry) |
| (none) **the exchange** | `fanAboveHumpFar_exchange` | PROVED (hypotheses: data, `q > 0`, `1/q` in range, `FanAboveHumpFarSizes` with `p + 1 + r` gaps, `r = p` or `r + 1 = p`, few, `P` and the tour as walks on the ladder) |
| (none) **the plan** | `fanAboveHumpFar_plan` | PROVED (hypotheses: data, `q > 0`, `1/q` in range, ladder with `N ≥ 1` gaps, lower ends `> 0`, `θ ≤ top / 10000`, rungs exactly `q ^ min(i, N - i)`, in each gap one side link exactly `q ^ min(j, N - j)` and the other at most that, `x, y ≤ N`, two different nodes) |
| (none) the ranges, and data for each `q` in them | `FanAboveHumpFarRange`, `fanAboveHumpFar_cover` | DEFINED; PROVED (hypothesis: `FanAboveHumpFarRange`) |
| (none) **links and rungs `q ^ min(j, n - j)`, any two different nodes** (item (3) on these ranges) | `fanAboveHumpFar_ratio` | PROVED (hypotheses: `n ≥ 1`, shorter links in `(0, q ^ min(j, n - j)]`, `1 ≤ θ`, `FanAboveHumpFarRange q θ`, `x, y ≤ n`, two different nodes) |
| (none) **the same as `min(ϑ, 2) - 1/200`** | `fanAboveHumpFar_two` | PROVED (the same hypotheses with `2 < θ`) |
| (none) links and rungs `2 ^ min(j, n - j)`, `56/25 < ϑ < 941/251` (items (1) and (2)) | none | NOT STATED: no rule proved, and no lower bound |
| (none) other `q` and `ϑ` (rest of item (3)) | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Links and rungs `2 ^ min(j, n - j)` with `56/25 < ϑ < 941/251`** (items (1) and (2)), for every `s` and `t`: neither a rule with ratio below `2` nor a lower bound.
2. **Links `q ^ min(j, n - j)` outside the ranges above**: `q < 51/50` (also `q = 1`) and `q > 10` for every `ϑ > 2`; `q ≤ 4` with `ϑ > 17/8` (but for `q = 2`, `ϑ ≤ 56/25`), `4 < q ≤ 7` with `ϑ > 33/16`, `7 < q ≤ 10` with `ϑ > 101/50`.
3. The bound `399/200` is one number.  It is below `min(ϑ, 2)` only for `ϑ > 399/200`.
4. Rungs other than `q ^ min(i, n - i)`, and gaps in which both side links are shorter than `q ^ min(j, n - j)`.
5. The case `s = t`, and the ladder with one column (`n = 0`), which has no gap.
6. The growing ladder (another task); graphs that are not ladders; randomised algorithms; lower bounds; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpFar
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

open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpWide

/-! ## The data and their check -/

section Numbers

/-- **The data of one rule**, in units of `1/10000`: `1/q` lies between `lo / den` and `hi / den`, and `ϑ` is at most `top`.
`rung`, `long`, `short` give the robust prices of one and of two passages of a rung, of the longer and of the shorter side link, in one half of the ladder (first argument: the growing half), if the shorter link has `0`, `1/2` or `1` times the size of the gap (second argument `0`, `1`, `2`).
`last` is for the rung of the last column, `midLong` and `midShort` for the middle gap (first argument: is the number of gaps odd).
`table`: `((d, J), (d', J'), φ)` stands for two walks in these states and the bound `φ` times the rung of the column; the arguments are the half, `J` of `P`, and the parity and `J` of the tour. -/
structure FanAboveHumpFarData where
  lo : ℤ
  hi : ℤ
  den : ℤ
  top : ℤ
  rung : Bool → ℕ → ℤ × ℤ
  long : Bool → ℕ → ℤ × ℤ
  short : Bool → ℕ → ℤ × ℤ
  last : Bool → ℤ × ℤ
  midLong : Bool → ℕ → ℤ × ℤ
  midShort : Bool → ℕ → ℤ × ℤ
  table : Bool → Bool → Bool → Bool → List ((Bool × Bool) × (Bool × Bool) × ℤ)

/-- Units of `1/10000`: `a` passages of the robot less `399/200` times `b` passages of a tour, for a link with lower end `1`, at the worst weight in `[1, T / 10000]`, `T ≤ 25000`. -/
def fanAboveHumpFarGain (T : ℤ) : ℕ → ℕ → ℤ
  | 0, b => -(19950 * b)
  | 1, 0 => T
  | 1, b => 10000 - 19950 * b
  | 2, 0 => 2 * T
  | 2, 1 => 125
  | a, b => 10000 * a - 19950 * b

/-- The two ends for `1/q`, times `den`. -/
def fanAboveHumpFarEnd (C : FanAboveHumpFarData) (i : Bool) : ℤ := if i then C.hi else C.lo

/-- The robust price of the passages `z` of a gap: first the longer link. -/
def fanAboveHumpFarGap (C : FanAboveHumpFarData) (S : Bool) (j : ℕ) (z : ℕ × ℕ) : ℤ := fanAboveHumpWidePick (C.long S j) z.1 + fanAboveHumpWidePick (C.short S j) z.2

/-- The same at the middle gap. -/
def fanAboveHumpFarMid (C : FanAboveHumpFarData) (o : Bool) (j : ℕ) (z : ℕ × ℕ) : ℤ := fanAboveHumpWidePick (C.midLong o j) z.1 + fanAboveHumpWidePick (C.midShort o j) z.2

/-- `2 den` times the bound for the moves `a`, `b` of the two walks against the moves `P`, `T` of the robot and the tour, for a shorter link of size `j / 2` and for one end `i` of `1/q`; `c` is the bound at the next column. -/
def fanAboveHumpFarValue (C : FanAboveHumpFarData) (S : Bool) (P T : ℕ × ℕ × ℕ) (c : ℤ) (a b : ℕ × ℕ × ℕ) (j : ℕ) (i : Bool) : ℤ :=
  2 * C.den * (fanAboveHumpFarGain C.top P.1 T.1 + fanAboveHumpWidePick (C.rung S j) a.1 + fanAboveHumpWidePick (C.rung S j) b.1 - 2 * fanAboveHumpWidePick (C.rung S j) P.1) +
    (if S then fanAboveHumpFarEnd C i else C.den) * (2 * fanAboveHumpFarGain C.top P.2.1 T.2.1 + j * fanAboveHumpFarGain C.top P.2.2 T.2.2 + 2 * (fanAboveHumpFarGap C S j a.2 + fanAboveHumpFarGap C S j b.2 - 2 * fanAboveHumpFarGap C S j P.2)) +
    2 * fanAboveHumpFarEnd C i * c

/-- The state behind the gap after the move `a` in the state `u`; `p` is the number of passages of the rung by `P`. -/
def fanAboveHumpFarGoes (p : ℕ) (u : Bool × Bool) (a : ℕ × ℕ × ℕ) : Bool × Bool := (fanAboveHumpTurn u.1 p a.1, fanAboveHumpNext (fanAboveHumpMeet u.2 a.1) a.2.1 a.2.2)

/-- These bounds for all moves of the two walks. -/
def fanAboveHumpFarValues (C : FanAboveHumpFarData) (S JP d JT : Bool) (P T : ℕ × ℕ × ℕ) (u v : Bool × Bool) : List (ℕ → Bool → ℤ) :=
  (fanAboveHumpMoves u.1 u.2 P.1 P.2.1 P.2.2).flatMap fun a => (fanAboveHumpMoves v.1 v.2 P.1 P.2.1 P.2.2).flatMap fun b =>
    ((C.table S (fanAboveHumpNext (fanAboveHumpMeet JP P.1) P.2.1 P.2.2) (fanAboveHumpTurn d P.1 T.1) (fanAboveHumpNext (fanAboveHumpMeet JT T.1) T.2.1 T.2.2)).filter fun f =>
      f.1 == fanAboveHumpFarGoes P.1 u a && f.2.1 == fanAboveHumpFarGoes P.1 v b || f.2.1 == fanAboveHumpFarGoes P.1 u a && f.1 == fanAboveHumpFarGoes P.1 v b).map fun f => fanAboveHumpFarValue C S P T f.2.2 a b

/-- At most `c` at the four corners: sizes `k / 2` and `(k + 1) / 2` of the shorter link, and both ends of `1/q`. -/
def fanAboveHumpFarLow (z : ℕ → Bool → ℤ) (k : ℕ) (c : ℤ) : Bool := decide (z k false ≤ c) && decide (z k true ≤ c) && decide (z (k + 1) false ≤ c) && decide (z (k + 1) true ≤ c)

/-- One of the functions, or an average of two of them in eighths, is at most `c` at the four corners. -/
def fanAboveHumpFarSeg (l : List (ℕ → Bool → ℤ)) (c : ℤ) (k : ℕ) : Bool :=
  (l.any fun z => fanAboveHumpFarLow z k c) || l.any fun z => (decide (z k false ≤ c) || decide (z k true ≤ c)) && l.any fun z' => (decide (z' (k + 1) false ≤ c) || decide (z' (k + 1) true ≤ c)) && (List.range 7).any fun t => fanAboveHumpFarLow (fun j i => ((t : ℤ) + 1) * z j i + (7 - (t : ℤ)) * z' j i) k (8 * c)

/-- `2 den` times the bounds at the middle gap for all choices; `o` says that the next gap behind it has the same size. -/
def fanAboveHumpFarMids (C : FanAboveHumpFarData) (o d : Bool) (q r x y : ℕ) (R L R' L' : Bool) : List (ℕ → Bool → ℤ) :=
  (C.table false R d R').flatMap fun e => (C.table true L d L').flatMap fun f =>
    (fanAboveHumpMids e.1.1 q r).flatMap fun a => ((fanAboveHumpMids e.2.1.1 q r).filter fun b => a.2.1 == e.1.2 && b.2.1 == e.2.1.2 && ((f.1 == (e.1.1, a.2.2) && f.2.1 == (e.2.1.1, b.2.2)) || (f.2.1 == (e.1.1, a.2.2) && f.1 == (e.2.1.1, b.2.2)))).map fun b =>
      fun j i => C.den * (2 * fanAboveHumpFarGain C.top q x + j * fanAboveHumpFarGain C.top r y + 2 * (fanAboveHumpFarMid C o j a.1 + fanAboveHumpFarMid C o j b.1 - 2 * fanAboveHumpFarMid C o j (q, r))) +
        2 * (if o then C.den else fanAboveHumpFarEnd C i) * e.2.2 + 2 * C.den * f.2.2

/-- One column and the gap behind it, in one half. -/
def FanAboveHumpFarStep (C : FanAboveHumpFarData) (S : Bool) : Prop := ∀ (JP d JT : Bool) (p q r n x y : Fin 3), fanAboveHumpFits (fanAboveHumpTurn false p p) (fanAboveHumpMeet JP p) q r q r = true → fanAboveHumpFits (fanAboveHumpTurn d p n) (fanAboveHumpMeet JT n) q r x y = true →
    ((C.table S JP d JT).all fun e => fanAboveHumpFarSeg (fanAboveHumpFarValues C S JP d JT (p, q, r) (n, x, y) e.1 e.2.1) (2 * C.den * e.2.2) 0 && fanAboveHumpFarSeg (fanAboveHumpFarValues C S JP d JT (p, q, r) (n, x, y) e.1 e.2.1) (2 * C.den * e.2.2) 1) = true

/-- The last column. -/
def FanAboveHumpFarLast (C : FanAboveHumpFarData) : Prop := ∀ (S JP d JT : Bool) (p n : Fin 3), fanAboveHumpMeet JP p = true → fanAboveHumpTurn d p n = false → fanAboveHumpMeet JT n = true →
    ((C.table S JP d JT).all fun e => (List.range 3).any fun a => (List.range 3).any fun b => fanAboveHumpMeet e.1.2 a && !fanAboveHumpTurn e.1.1 p a && fanAboveHumpMeet e.2.1.2 b && !fanAboveHumpTurn e.2.1.1 p b &&
      decide (fanAboveHumpFarGain C.top p n + fanAboveHumpWidePick (C.last S) a + fanAboveHumpWidePick (C.last S) b - 2 * fanAboveHumpWidePick (C.last S) p ≤ e.2.2)) = true

/-- The middle gap. -/
def FanAboveHumpFarMiddle (C : FanAboveHumpFarData) : Prop := ∀ (o d R L R' L' : Bool) (q r x y : Fin 3), fanAboveHumpMid false q r q r R L = true → fanAboveHumpMid d q r x y R' L' = true →
    (fanAboveHumpFarSeg (fanAboveHumpFarMids C o d q r x y R L R' L') 0 0 && fanAboveHumpFarSeg (fanAboveHumpFarMids C o d q r x y R L R' L') 0 1) = true

instance (C : FanAboveHumpFarData) (S : Bool) : Decidable (FanAboveHumpFarStep C S) := by unfold FanAboveHumpFarStep; infer_instance
instance (C : FanAboveHumpFarData) : Decidable (FanAboveHumpFarLast C) := by unfold FanAboveHumpFarLast; infer_instance
instance (C : FanAboveHumpFarData) : Decidable (FanAboveHumpFarMiddle C) := by unfold FanAboveHumpFarMiddle; infer_instance

/-- **Data that pass the check.** -/
structure FanAboveHumpFarOk (C : FanAboveHumpFarData) : Prop where
  den_pos : 0 < C.den
  lo_pos : 0 < C.lo
  ends : C.lo < C.hi
  top_le : 0 ≤ C.top ∧ C.top ≤ 25000
  step : ∀ S, FanAboveHumpFarStep C S
  last : FanAboveHumpFarLast C
  middle : FanAboveHumpFarMiddle C

end Numbers

/-! ## The seven tables -/

section Tables

/-- The data for `51/50 ≤ q ≤ 5/4` and `ϑ ≤ 17/8`. -/
def fanAboveHumpFarData1 : FanAboveHumpFarData where
  lo := 204
  hi := 250
  den := 255
  top := 21250
  rung
    | false, 0 => (15507, 57861)
    | false, 1 => (14652, 86286)
    | false, _ => (15600, 58186)
    | true, 0 => (15872, 45260)
    | true, 1 => (14547, 89313)
    | true, _ => (16723, 53770)
  long
    | false, 0 => (16091, 62794)
    | false, 1 => (17777, 93770)
    | false, _ => (21563, 59658)
    | true, 0 => (16723, 53436)
    | true, 1 => (17108, 49573)
    | true, _ => (19297, 56520)
  short
    | false, 0 => (-10037, -10037)
    | false, 1 => (11096, 14705)
    | false, _ => (21955, 32403)
    | true, 0 => (-13501, -13501)
    | true, 1 => (12300, 14403)
    | true, _ => (19505, 32129)
  last
    | false => (15600, 34365)
    | true => (16723, 33484)
  midLong
    | false, 0 => (16091, 149136)
    | false, 1 => (16091, 160112)
    | false, _ => (57837, 238928)
    | true, 0 => (15221, 149136)
    | true, 1 => (14529, 156976)
    | true, _ => (37028, 209136)
  midShort
    | false, 0 => (-18257, -18257)
    | false, 1 => (8465, 23415)
    | false, _ => (52323, 111177)
    | true, 0 => (-17922, -17922)
    | true, 1 => (6730, 20989)
    | true, _ => (30231, 81938)
  table
    | false, false, false, false => [((false, false), (false, false), -3170), ((false, false), (true, true), -17319), ((true, true), (true, true), -15013), ((true, false), (true, false), 27659), ((false, false), (false, true), -8113), ((false, false), (true, false), 8894), ((false, true), (false, true), -9870), ((false, true), (true, false), 8894), ((true, false), (true, true), -1813)]
    | false, false, false, true => [((false, false), (false, false), 42580), ((false, false), (true, false), 23816), ((true, true), (true, true), 6139), ((false, true), (false, true), 124), ((false, false), (false, true), 8215), ((true, false), (true, true), 7503), ((false, true), (true, false), 15293), ((true, false), (true, false), 31840)]
    | false, false, true, false => [((false, false), (true, false), -6338), ((false, true), (false, true), -24196), ((true, true), (true, true), -24303), ((false, true), (true, false), -11056), ((false, false), (false, false), 6772), ((true, false), (true, true), -15489), ((true, false), (true, false), 7709), ((false, false), (true, true), -8796), ((false, false), (false, true), -11576)]
    | false, false, true, true => [((false, false), (false, false), 21330), ((false, false), (true, true), 5730), ((false, true), (true, false), 40094), ((true, true), (true, true), -3372), ((false, false), (true, false), 40094), ((false, true), (false, true), 21330), ((true, false), (true, false), 58859)]
    | false, true, false, false => [((false, false), (false, true), -2684), ((false, true), (true, true), -17319), ((true, false), (true, false), 27659), ((false, true), (false, true), -5757), ((false, true), (true, false), 8894), ((false, false), (true, false), 12823)]
    | false, true, false, true => [((false, true), (false, true), 1847), ((false, true), (true, false), 15680), ((false, true), (true, true), 15680), ((true, false), (true, false), 31840)]
    | false, true, true, false => [((false, true), (true, false), -4270), ((false, true), (false, true), -13184), ((true, false), (true, false), 11330), ((false, true), (true, true), -4270)]
    | false, true, true, true => [((false, true), (true, false), 40094), ((false, true), (true, true), 5730), ((false, true), (false, true), 21330), ((false, false), (true, false), 40094)]
    | true, false, false, false => [((false, false), (false, false), -984), ((false, false), (true, true), -14951), ((false, false), (true, false), 7864), ((false, false), (false, true), -8008), ((true, false), (true, false), 23652), ((false, true), (false, true), -9870), ((true, true), (true, true), -7660), ((false, true), (true, false), 6891), ((true, false), (true, true), 993)]
    | true, false, false, true => [((false, false), (false, false), 42580), ((false, false), (true, false), 25819), ((false, false), (true, true), 25819), ((false, true), (false, true), 3562), ((false, false), (false, true), 9096), ((false, true), (true, false), 16885), ((true, true), (true, true), 9058), ((true, false), (true, false), 32853)]
    | true, false, true, false => [((false, false), (true, false), -4745), ((false, true), (false, true), -14564), ((true, true), (true, true), -20249), ((true, false), (true, false), 9975), ((false, false), (false, true), -7207), ((false, false), (false, false), 10336), ((true, false), (true, true), -10962), ((false, false), (true, true), -5537), ((false, true), (true, false), -9172)]
    | true, false, true, true => [((false, false), (false, false), 21330), ((false, false), (true, true), 4607), ((false, true), (true, false), 38091), ((true, true), (true, true), -1761), ((false, false), (true, false), 38091), ((false, true), (false, true), 21330), ((true, false), (true, false), 54852)]
    | true, true, false, false => [((false, false), (false, true), -2723), ((true, false), (true, false), 30268), ((true, true), (true, true), -2367), ((false, true), (false, true), -3713), ((false, false), (true, false), 13149), ((false, true), (true, false), 10923)]
    | true, true, false, true => [((false, true), (false, true), 3562), ((true, false), (true, false), 33527), ((false, true), (true, true), 16803), ((false, true), (true, false), 16885), ((true, true), (true, true), 33527)]
    | true, true, true, false => [((false, true), (true, false), -3147), ((true, false), (true, false), 13577), ((false, true), (false, true), -7575), ((false, true), (true, true), -3147), ((true, true), (true, true), 13577)]
    | true, true, true, true => [((false, true), (true, false), 38091), ((true, true), (true, true), 13577), ((true, false), (true, true), 21367), ((false, true), (false, true), 21330)]

/-- The check of one column in the half `S = false` (by the kernel). -/
theorem fanAboveHumpFar_out1 : FanAboveHumpFarStep fanAboveHumpFarData1 false := by decide +kernel

/-- The check of one column in the half `S = true` (by the kernel). -/
theorem fanAboveHumpFar_into1 : FanAboveHumpFarStep fanAboveHumpFarData1 true := by decide +kernel

/-- These data pass the check (by the kernel). -/
theorem fanAboveHumpFar_ok1 : FanAboveHumpFarOk fanAboveHumpFarData1 := ⟨by decide, by decide, by decide, by decide, Bool.rec fanAboveHumpFar_out1 fanAboveHumpFar_into1, by decide +kernel, by decide +kernel⟩

/-- The data for `5/4 ≤ q ≤ 3/2` and `ϑ ≤ 17/8`. -/
def fanAboveHumpFarData2 : FanAboveHumpFarData where
  lo := 10
  hi := 12
  den := 15
  top := 21250
  rung
    | false, 0 => (17476, 52373)
    | false, 1 => (15335, 49822)
    | false, _ => (16446, 63648)
    | true, 0 => (15953, 44832)
    | true, 1 => (14329, 44832)
    | true, _ => (15603, 44832)
  long
    | false, 0 => (17476, 52672)
    | false, 1 => (17805, 52672)
    | false, _ => (21599, 52672)
    | true, 0 => (15916, 34230)
    | true, 1 => (14992, 29831)
    | true, _ => (19751, 35298)
  short
    | false, 0 => (-4492, -4492)
    | false, 1 => (9691, 12508)
    | false, _ => (22349, 31447)
    | true, 0 => (-1326, -1326)
    | true, 1 => (9863, 11216)
    | true, _ => (21266, 31166)
  last
    | false => (16795, 35267)
    | true => (16307, 33141)
  midLong
    | false, 0 => (17442, 90304)
    | false, 1 => (22152, 82464)
    | false, _ => (33696, 95904)
    | true, 0 => (16446, 90304)
    | true, 1 => (23890, 90304)
    | true, _ => (22342, 82464)
  midShort
    | false, 0 => (-8750, -8750)
    | false, 1 => (6585, 16825)
    | false, _ => (28754, 67197)
    | true, 0 => (-11957, -11957)
    | true, 1 => (12477, 19983)
    | true, _ => (15188, 41759)
  table
    | false, false, false, false => [((false, false), (false, false), -3105), ((false, false), (true, true), -18723), ((true, true), (true, true), -23288), ((false, false), (true, false), 8542), ((false, false), (false, true), -9201), ((true, false), (true, false), 27014), ((false, true), (false, true), -9930)]
    | false, false, false, true => [((false, false), (false, false), 42520), ((true, false), (true, false), 31541), ((false, false), (false, true), 7253), ((true, true), (true, true), 5576), ((false, true), (false, true), 537), ((false, false), (true, false), 24048), ((false, true), (true, false), 16109)]
    | false, false, true, false => [((false, false), (true, false), -6617), ((false, true), (false, true), -29396), ((true, true), (true, true), -26729), ((true, false), (true, false), 7064), ((false, false), (false, true), -15855), ((true, false), (true, true), -17009), ((false, false), (false, false), 7401), ((false, false), (true, true), -10075), ((false, true), (true, false), -11408)]
    | false, false, true, true => [((false, false), (false, false), 21787), ((true, true), (true, true), -8048), ((false, true), (true, false), 39742), ((false, false), (true, true), 5340), ((true, false), (true, false), 58214), ((false, true), (false, true), 21270)]
    | false, true, false, false => [((false, false), (false, false), 30653), ((false, true), (true, false), 9742), ((false, false), (false, true), -671), ((false, true), (false, true), -5859), ((true, false), (true, false), 27014), ((false, false), (true, false), 16805)]
    | false, true, false, true => [((false, true), (false, true), 537), ((false, true), (true, false), 16983), ((false, true), (true, true), 16815)]
    | false, true, true, false => [((false, true), (true, false), -2967), ((false, true), (false, true), -13900), ((true, false), (true, false), 13659), ((false, true), (true, true), -3135)]
    | false, true, true, true => [((false, true), (true, false), 39742), ((true, true), (true, true), 13659), ((true, false), (true, true), 22947), ((false, true), (false, true), 21270)]
    | true, false, false, false => [((false, false), (false, false), 462), ((false, false), (true, true), -12519), ((false, false), (true, false), 7077), ((false, false), (false, true), -8828), ((true, false), (true, false), 23738), ((false, true), (false, true), -9930), ((false, true), (true, false), 6904), ((true, false), (true, true), 3319), ((true, true), (true, true), -10570)]
    | true, false, false, true => [((false, false), (false, true), 9379), ((true, false), (true, false), 27749), ((false, true), (true, true), -4950), ((false, true), (false, true), -3456), ((false, false), (true, false), 25686), ((false, true), (true, false), 12146), ((false, false), (false, false), 42520)]
    | true, false, true, false => [((false, false), (true, false), -3079), ((false, true), (false, true), -18347), ((false, false), (true, true), -4082), ((true, false), (true, false), 3788), ((true, true), (true, true), -18068), ((true, false), (true, true), -11738), ((false, false), (false, false), 11871), ((false, false), (false, true), -6094), ((false, true), (true, false), -12086)]
    | true, false, true, true => [((false, false), (true, true), 5671), ((false, true), (false, true), 21270), ((false, false), (false, false), 21624), ((true, true), (true, true), -3991), ((true, false), (true, false), 54938), ((false, false), (false, true), 21270)]
    | true, true, false, false => [((false, false), (false, true), -2624), ((false, false), (true, false), 13330), ((false, true), (true, true), -11390), ((false, false), (false, false), 26402), ((false, true), (false, true), -4129), ((false, true), (true, false), 8771), ((true, false), (true, false), 24724)]
    | true, true, false, true => [((false, true), (false, true), 3416), ((false, true), (true, false), 16327), ((false, true), (true, true), 16327)]
    | true, true, true, false => [((false, true), (true, false), -3623), ((true, false), (true, false), 12684), ((false, true), (true, true), -3623), ((false, true), (false, true), -5296), ((true, true), (true, true), 12684), ((true, false), (true, true), 12684), ((false, false), (false, true), 13211)]
    | true, true, true, true => [((false, true), (true, true), 4963), ((true, false), (true, true), 21797), ((true, true), (true, true), 12684), ((false, true), (false, true), 21270)]

/-- The check of one column in the half `S = false` (by the kernel). -/
theorem fanAboveHumpFar_out2 : FanAboveHumpFarStep fanAboveHumpFarData2 false := by decide +kernel

/-- The check of one column in the half `S = true` (by the kernel). -/
theorem fanAboveHumpFar_into2 : FanAboveHumpFarStep fanAboveHumpFarData2 true := by decide +kernel

/-- These data pass the check (by the kernel). -/
theorem fanAboveHumpFar_ok2 : FanAboveHumpFarOk fanAboveHumpFarData2 := ⟨by decide, by decide, by decide, by decide, Bool.rec fanAboveHumpFar_out2 fanAboveHumpFar_into2, by decide +kernel, by decide +kernel⟩

/-- The data for `3/2 ≤ q ≤ 7/4` and `ϑ ≤ 17/8`. -/
def fanAboveHumpFarData3 : FanAboveHumpFarData where
  lo := 12
  hi := 14
  den := 21
  top := 21250
  rung
    | false, 0 => (13524, 42517)
    | false, 1 => (12434, 39966)
    | false, _ => (14355, 59392)
    | true, 0 => (16014, 59392)
    | true, 1 => (14605, 59392)
    | true, _ => (15057, 59392)
  long
    | false, 0 => (13656, 59392)
    | false, 1 => (14438, 59392)
    | false, _ => (15286, 59392)
    | true, 0 => (13502, 34027)
    | true, 1 => (14416, 31186)
    | true, _ => (18282, 34398)
  short
    | false, 0 => (-6420, -6420)
    | false, 1 => (7922, 11500)
    | false, _ => (16004, 26870)
    | true, 0 => (-5084, -5084)
    | true, 1 => (9949, 11367)
    | true, _ => (19261, 27824)
  last
    | false => (13104, 30934)
    | true => (14470, 28853)
  midLong
    | false, 0 => (15166, 70368)
    | false, 1 => (22105, 70368)
    | false, _ => (21372, 70368)
    | true, 0 => (13104, 70368)
    | true, 1 => (20548, 70368)
    | true, _ => (18522, 70368)
  midShort
    | false, 0 => (-8251, -8251)
    | false, 1 => (9314, 16316)
    | false, _ => (19206, 42824)
    | true, 0 => (-5642, -5642)
    | true, 1 => (6131, 13637)
    | true, _ => (14730, 41384)
  table
    | false, false, false, false => [((false, false), (false, false), -725), ((false, false), (true, true), -14249), ((false, false), (true, false), 7890), ((false, false), (false, true), -5719), ((true, false), (true, false), 25720), ((true, true), (true, true), -11588), ((false, true), (false, true), -9033), ((false, true), (true, false), 7890), ((true, false), (true, true), -1437)]
    | false, false, false, true => [((false, false), (false, false), 42510), ((false, true), (true, false), 15191), ((true, true), (true, true), 11418), ((false, true), (false, true), 2546), ((false, false), (true, false), 24942), ((false, false), (false, true), 11576)]
    | false, false, true, false => [((false, false), (true, false), -3782), ((false, true), (true, false), -12060), ((true, true), (true, true), -18551), ((true, false), (true, false), 5770), ((true, false), (true, true), -17306), ((false, false), (false, false), 8497), ((false, true), (false, true), -19049), ((false, false), (true, true), -5027), ((false, false), (false, true), -10616)]
    | false, false, true, true => [((false, false), (false, false), 21260), ((false, true), (true, false), 39090), ((true, true), (true, true), -2211), ((false, false), (true, true), 8156), ((false, false), (false, true), 21260)]
    | false, true, false, false => [((false, false), (false, true), -2734), ((true, false), (true, false), 25720), ((false, false), (false, false), 21978), ((false, true), (false, true), -4913), ((false, false), (true, false), 10790), ((false, true), (true, false), 7890)]
    | false, true, false, true => [((false, true), (false, true), 2546), ((false, true), (true, false), 15191), ((false, true), (true, true), 13114)]
    | false, true, true, false => [((false, true), (true, false), -6836), ((false, true), (false, true), -14157), ((true, false), (true, false), 6688), ((false, true), (true, true), -6836)]
    | false, true, true, true => [((false, true), (true, false), 39090), ((false, false), (true, true), 24098)]
    | true, false, false, false => [((false, false), (false, false), 259), ((false, false), (true, true), -9437), ((false, false), (true, false), 6930), ((false, false), (false, true), -8611), ((true, false), (true, false), 20667), ((false, true), (false, true), -9940), ((true, true), (true, true), -9302)]
    | true, false, false, true => [((false, false), (false, true), 13657), ((true, false), (true, false), 25469), ((false, false), (false, false), 42510), ((false, true), (true, false), 10234), ((false, true), (false, true), -3416), ((false, true), (true, true), -725), ((false, false), (true, false), 28128)]
    | true, false, true, false => [((false, false), (true, false), -1461), ((false, true), (false, true), -18336), ((true, true), (true, true), -19748), ((true, false), (true, false), 4469), ((false, false), (false, false), 11975), ((true, false), (true, true), -10468), ((false, true), (true, false), -10479), ((false, false), (true, true), -4039), ((false, false), (false, true), -4310)]
    | true, false, true, true => [((false, false), (true, true), 6790), ((false, false), (false, false), 21847), ((true, false), (true, true), 21172), ((true, true), (true, true), -730), ((false, true), (false, true), 21260), ((false, false), (false, true), 21260), ((false, true), (true, true), 6790)]
    | true, true, false, false => [((false, false), (false, false), 17815), ((false, true), (true, false), 6739), ((false, false), (false, true), -1777), ((false, true), (false, true), -6288), ((false, false), (true, false), 14237), ((true, false), (true, false), 22753)]
    | true, true, false, true => [((false, true), (false, true), 1909), ((false, true), (true, false), 15435), ((true, true), (true, true), 28951), ((true, false), (true, true), 28951)]
    | true, true, true, false => [((false, true), (true, false), -4515), ((true, false), (true, false), 10089), ((true, true), (true, true), 9001), ((false, false), (false, true), 10026), ((true, false), (true, true), 9001), ((false, true), (false, true), -4481)]
    | true, true, true, true => [((false, true), (true, true), 6790), ((true, false), (true, true), 21172), ((false, true), (false, true), 21260), ((true, true), (true, true), 9001), ((false, false), (false, true), 21260)]

/-- The check of one column in the half `S = false` (by the kernel). -/
theorem fanAboveHumpFar_out3 : FanAboveHumpFarStep fanAboveHumpFarData3 false := by decide +kernel

/-- The check of one column in the half `S = true` (by the kernel). -/
theorem fanAboveHumpFar_into3 : FanAboveHumpFarStep fanAboveHumpFarData3 true := by decide +kernel

/-- These data pass the check (by the kernel). -/
theorem fanAboveHumpFar_ok3 : FanAboveHumpFarOk fanAboveHumpFarData3 := ⟨by decide, by decide, by decide, by decide, Bool.rec fanAboveHumpFar_out3 fanAboveHumpFar_into3, by decide +kernel, by decide +kernel⟩

/-- The data for `7/4 ≤ q ≤ 2` and `ϑ ≤ 17/8`. -/
def fanAboveHumpFarData4 : FanAboveHumpFarData where
  lo := 7
  hi := 8
  den := 14
  top := 21250
  rung
    | false, 0 => (17127, 44568)
    | false, 1 => (15489, 42017)
    | false, _ => (17635, 61443)
    | true, 0 => (19119, 55101)
    | true, 1 => (18310, 55101)
    | true, _ => (17639, 55101)
  long
    | false, 0 => (17601, 50467)
    | false, 1 => (17658, 50467)
    | false, _ => (19043, 50467)
    | true, 0 => (17117, 38609)
    | true, 1 => (17903, 36628)
    | true, _ => (19852, 37444)
  short
    | false, 0 => (-2287, -2287)
    | false, 1 => (9741, 13135)
    | false, _ => (19764, 30646)
    | true, 0 => (-3503, -3503)
    | true, 1 => (11105, 13031)
    | true, _ => (25788, 32551)
  last
    | false => (16441, 34233)
    | true => (17756, 36300)
  midLong
    | false, 0 => (18196, 92419)
    | false, 1 => (22013, 92419)
    | false, _ => (29433, 100259)
    | true, 0 => (16441, 92419)
    | true, 1 => (18069, 100259)
    | true, _ => (14440, 92419)
  midShort
    | false, 0 => (-4200, -4200)
    | false, 1 => (10247, 19755)
    | false, _ => (26287, 67115)
    | true, 0 => (-7647, -7647)
    | true, 1 => (11095, 21674)
    | true, _ => (12150, 38050)
  table
    | false, false, false, false => [((false, false), (false, false), -1361), ((false, false), (true, true), -18488), ((true, false), (true, false), 25644), ((true, true), (true, true), -21562), ((false, false), (false, true), -7112), ((false, false), (true, false), 9952), ((false, true), (false, true), -9940), ((false, true), (true, false), 7852), ((true, false), (true, true), -2186)]
    | false, false, false, true => [((false, false), (false, false), 42510), ((false, true), (true, false), 15247), ((true, true), (true, true), 6926), ((false, true), (false, true), -408), ((false, false), (false, true), 8277), ((true, false), (true, false), 31612), ((false, false), (true, false), 24718)]
    | false, false, true, false => [((false, false), (true, false), -6281), ((false, true), (false, true), -27165), ((true, true), (true, true), -25057), ((true, false), (true, false), 7273), ((false, false), (false, true), -16959), ((false, false), (false, false), 9196), ((true, false), (true, true), -21658), ((false, false), (true, true), -7931), ((false, true), (true, false), -10553)]
    | false, false, true, true => [((false, false), (false, false), 21260), ((true, false), (true, false), 56844), ((false, false), (true, true), 4819), ((true, true), (true, true), -9792), ((false, true), (false, true), 21260)]
    | false, true, false, false => [((false, false), (false, false), 28576), ((false, true), (true, false), 11313), ((false, false), (false, true), -919), ((false, true), (false, true), -4218), ((true, false), (true, false), 28275)]
    | false, true, false, true => [((false, true), (false, true), 1925), ((false, true), (true, false), 16451), ((false, true), (true, true), 16451)]
    | false, true, true, false => [((false, true), (true, false), -3499), ((false, false), (false, true), 14293), ((true, false), (true, false), 13628), ((false, true), (false, true), -14566), ((false, true), (true, true), -3499)]
    | false, true, true, true => [((false, true), (true, true), 4819), ((false, false), (false, true), 21260), ((false, true), (false, true), 21260), ((true, false), (true, true), 22611)]
    | true, false, false, false => [((false, false), (false, false), -778), ((false, false), (true, false), 9179), ((false, false), (true, true), -8939), ((true, false), (true, false), 28299), ((false, false), (false, true), -9940), ((false, true), (false, true), -9940), ((true, true), (true, true), -7938)]
    | true, false, false, true => [((false, false), (false, true), 6210), ((false, false), (true, false), 23965), ((false, true), (true, false), 14290), ((false, false), (false, false), 42510), ((false, true), (true, true), -6185), ((false, true), (false, true), 1194), ((true, false), (true, true), 12895)]
    | true, false, true, false => [((false, false), (true, false), -2696), ((false, true), (false, true), -18863), ((true, true), (true, true), -15593), ((true, false), (true, false), 13460), ((false, false), (false, false), 12231), ((false, true), (true, false), -5660), ((false, false), (true, true), -6889), ((false, false), (false, true), -6348), ((true, false), (true, true), -7055)]
    | true, false, true, true => [((false, false), (true, true), 3504), ((false, false), (false, false), 21260), ((false, true), (true, true), 3504), ((true, true), (true, true), 276), ((false, true), (false, true), 21260), ((true, false), (true, true), 22049), ((false, false), (false, true), 21260)]
    | true, true, false, false => [((false, false), (false, false), 32711), ((false, true), (true, false), 10100), ((false, false), (false, true), 287), ((false, false), (true, false), 19407), ((false, true), (false, true), -8099), ((false, true), (true, true), -8479), ((true, false), (true, false), 29219)]
    | true, true, false, true => [((false, true), (true, true), 17766), ((false, true), (true, false), 17766), ((false, true), (false, true), 1496)]
    | true, true, true, false => [((false, true), (true, false), -2184), ((true, false), (true, false), 15952), ((true, true), (true, true), 15572), ((false, false), (false, true), 16360), ((false, true), (false, true), -3792), ((true, false), (true, true), 15572)]
    | true, true, true, true => [((false, true), (true, true), 3504), ((false, false), (false, true), 21260), ((false, true), (false, true), 21260), ((true, true), (true, true), 15572), ((true, false), (true, true), 22049)]

/-- The check of one column in the half `S = false` (by the kernel). -/
theorem fanAboveHumpFar_out4 : FanAboveHumpFarStep fanAboveHumpFarData4 false := by decide +kernel

/-- The check of one column in the half `S = true` (by the kernel). -/
theorem fanAboveHumpFar_into4 : FanAboveHumpFarStep fanAboveHumpFarData4 true := by decide +kernel

/-- These data pass the check (by the kernel). -/
theorem fanAboveHumpFar_ok4 : FanAboveHumpFarOk fanAboveHumpFarData4 := ⟨by decide, by decide, by decide, by decide, Bool.rec fanAboveHumpFar_out4 fanAboveHumpFar_into4, by decide +kernel, by decide +kernel⟩

/-- The data for `2 ≤ q ≤ 4` and `ϑ ≤ 17/8`. -/
def fanAboveHumpFarData5 : FanAboveHumpFarData where
  lo := 1
  hi := 2
  den := 4
  top := 21250
  rung
    | false, 0 => (17007, 43909)
    | false, 1 => (15370, 41358)
    | false, _ => (17043, 81200)
    | true, 0 => (17530, 81200)
    | true, 1 => (16198, 81200)
    | true, _ => (16582, 81200)
  long
    | false, 0 => (17295, 81200)
    | false, 1 => (17579, 81200)
    | false, _ => (17871, 81200)
    | true, 0 => (10872, 26589)
    | true, 1 => (13943, 27204)
    | true, _ => (19240, 32886)
  short
    | false, 0 => (-1874, -1874)
    | false, 1 => (10022, 13643)
    | false, _ => (20446, 31007)
    | true, 0 => (0, 0)
    | true, 1 => (11301, 14434)
    | true, _ => (22096, 30589)
  last
    | false => (15050, 30904)
    | true => (16839, 32556)
  midLong
    | false, 0 => (16839, 81200)
    | false, 1 => (18130, 81200)
    | false, _ => (14515, 81200)
    | true, 0 => (16877, 81200)
    | true, 1 => (16731, 81200)
    | true, _ => (14515, 81200)
  midShort
    | false, 0 => (-5890, -5890)
    | false, 1 => (11522, 15917)
    | false, _ => (11147, 33016)
    | true, 0 => (-5878, -5930)
    | true, 1 => (12995, 18774)
    | true, _ => (13592, 35416)
  table
    | false, false, false, false => [((false, false), (false, false), 202), ((false, false), (true, true), -16805), ((true, false), (true, false), 30074), ((true, true), (true, true), -19482), ((false, false), (true, false), 14396), ((false, true), (false, true), -3940), ((false, true), (true, false), 13067), ((true, false), (true, true), 24)]
    | false, false, false, true => [((false, false), (false, false), 42503), ((true, false), (true, false), 34929), ((false, true), (false, true), 2726), ((true, true), (true, true), 10795), ((false, true), (true, false), 18630), ((false, false), (false, true), 11599), ((false, false), (true, false), 26649)]
    | false, false, true, false => [((false, false), (true, false), -5554), ((false, false), (false, false), 10740), ((false, true), (true, false), -5601), ((true, true), (true, true), -23274), ((true, false), (true, false), 12760), ((false, true), (false, true), -22066), ((false, false), (true, true), -6267), ((false, false), (false, true), -15653), ((true, false), (true, true), -20336)]
    | false, false, true, true => [((false, false), (false, false), 21352), ((false, false), (true, true), 6203), ((false, true), (true, false), 37107), ((true, true), (true, true), -6959), ((false, false), (false, true), 21253)]
    | false, true, false, false => [((false, false), (false, false), 26968), ((false, true), (true, false), 14696), ((false, false), (false, true), 304), ((false, true), (false, true), -2249), ((true, false), (true, false), 31703), ((false, false), (true, false), 17311)]
    | false, true, false, true => [((false, true), (false, true), 2726), ((false, true), (true, false), 18630), ((false, true), (true, true), 15053), ((true, false), (true, false), 34929)]
    | false, true, true, false => [((false, true), (true, false), -2840), ((false, true), (false, true), -14453), ((true, false), (true, false), 14167), ((false, true), (true, true), -4219), ((false, false), (false, true), 12788)]
    | false, true, true, true => [((false, true), (true, false), 37107), ((false, false), (false, true), 21253), ((false, true), (true, true), 6203), ((true, false), (true, true), 22057)]
    | true, false, false, false => [((false, false), (false, false), -1958), ((false, false), (true, false), 5770), ((true, true), (true, true), -2550), ((true, false), (true, false), 21487), ((false, false), (true, true), -3761), ((false, false), (false, true), -3314), ((false, true), (true, false), 5770), ((true, false), (true, true), 8192)]
    | true, false, false, true => [((false, false), (false, true), 9947), ((true, false), (true, false), 23074), ((true, true), (true, true), 11069), ((false, false), (true, false), 26786), ((false, true), (false, true), -3144), ((false, true), (true, false), 6443), ((false, false), (false, false), 42503)]
    | true, false, true, false => [((false, false), (true, false), -3365), ((true, false), (true, false), 3124), ((false, false), (false, false), 8673), ((true, true), (true, true), -10433), ((false, true), (false, true), -9943), ((true, false), (true, true), -5481), ((false, false), (false, true), -4445)]
    | true, false, true, true => [((false, false), (true, true), 4414), ((false, false), (false, false), 21253), ((true, false), (true, true), 20131), ((false, true), (false, true), 21253), ((true, true), (true, true), 1316), ((false, false), (false, true), 21253)]
    | true, true, false, false => [((false, false), (true, true), 9497), ((false, false), (true, false), 13259), ((true, false), (true, false), 21487), ((false, false), (false, true), -1732), ((false, true), (false, true), -3314), ((false, true), (true, false), 5770), ((true, true), (true, true), -2550)]
    | true, true, false, true => [((false, true), (true, true), 16842), ((false, true), (false, true), 7270), ((true, true), (true, true), 33680), ((false, true), (true, false), 16842)]
    | true, true, true, false => [((true, false), (true, false), 13730), ((false, true), (true, false), -3108), ((false, false), (false, true), 12609), ((true, true), (true, true), 13730), ((false, false), (true, false), 29447), ((false, true), (false, true), -2786), ((true, false), (true, true), 13730), ((false, false), (false, false), 45164)]
    | true, true, true, true => [((false, false), (false, true), 21253), ((true, false), (true, true), 20131), ((true, true), (true, true), 13730), ((false, true), (false, true), 21253)]

/-- The check of one column in the half `S = false` (by the kernel). -/
theorem fanAboveHumpFar_out5 : FanAboveHumpFarStep fanAboveHumpFarData5 false := by decide +kernel

/-- The check of one column in the half `S = true` (by the kernel). -/
theorem fanAboveHumpFar_into5 : FanAboveHumpFarStep fanAboveHumpFarData5 true := by decide +kernel

/-- These data pass the check (by the kernel). -/
theorem fanAboveHumpFar_ok5 : FanAboveHumpFarOk fanAboveHumpFarData5 := ⟨by decide, by decide, by decide, by decide, Bool.rec fanAboveHumpFar_out5 fanAboveHumpFar_into5, by decide +kernel, by decide +kernel⟩

/-- The data for `4 ≤ q ≤ 7` and `ϑ ≤ 33/16`. -/
def fanAboveHumpFarData6 : FanAboveHumpFarData where
  lo := 4
  hi := 7
  den := 28
  top := 20625
  rung
    | false, 0 => (16319, 43909)
    | false, 1 => (15813, 41358)
    | false, _ => (17918, 77200)
    | true, 0 => (20457, 77200)
    | true, 1 => (23201, 77200)
    | true, _ => (23031, 77200)
  long
    | false, 0 => (16048, 77200)
    | false, 1 => (14999, 77200)
    | false, _ => (22981, 77200)
    | true, 0 => (7286, 22589)
    | true, 1 => (12490, 27483)
    | true, _ => (18839, 32333)
  short
    | false, 0 => (-1196, -1196)
    | false, 1 => (9199, 12113)
    | false, _ => (22001, 37028)
    | true, 0 => (0, 0)
    | true, 1 => (6849, 12116)
    | true, _ => (17694, 29372)
  last
    | false => (14778, 29867)
    | true => (17793, 34956)
  midLong
    | false, 0 => (17793, 77200)
    | false, 1 => (18896, 77200)
    | false, _ => (10515, 77200)
    | true, 0 => (16420, 77200)
    | true, 1 => (17386, 77200)
    | true, _ => (18515, 77200)
  midShort
    | false, 0 => (-5890, -5890)
    | false, 1 => (8114, 12697)
    | false, _ => (10998, 33016)
    | true, 0 => (-2196, -2196)
    | true, 1 => (4042, 18026)
    | true, _ => (17592, 35416)
  table
    | false, false, false, false => [((false, false), (false, false), 158), ((false, false), (true, true), -16161), ((false, false), (true, false), 14417), ((true, true), (true, true), -28278), ((true, false), (true, false), 30114), ((false, true), (false, true), -2462), ((false, true), (true, false), 13795)]
    | false, false, false, true => [((false, false), (false, false), 41253), ((false, true), (true, false), 15498), ((true, true), (true, true), 11075), ((false, true), (false, true), -135), ((true, false), (true, true), 11075), ((false, false), (false, true), 11386)]
    | false, false, true, false => [((false, false), (true, false), -5533), ((false, false), (false, false), 10432), ((true, false), (true, false), 10164), ((false, true), (false, true), -22412), ((true, true), (true, true), -22206), ((false, true), (true, false), -6155), ((false, false), (true, true), -5887), ((false, false), (false, true), -18056), ((true, false), (true, true), -19881)]
    | false, false, true, true => [((false, false), (false, false), 20667), ((false, true), (true, false), 35717), ((false, false), (true, true), 5850), ((true, true), (true, true), -8928), ((true, false), (true, true), 20939)]
    | false, true, false, false => [((false, false), (false, true), 435), ((true, false), (true, false), 30856), ((false, true), (false, true), -1719), ((false, true), (true, true), -15884), ((false, true), (true, false), 14537)]
    | false, true, false, true => [((false, true), (false, true), 1392), ((false, true), (true, false), 16361), ((false, true), (true, true), 14781)]
    | false, true, true, false => [((false, true), (true, false), -3589), ((false, true), (false, true), -17215), ((false, false), (false, true), 11579), ((true, false), (true, false), 12730), ((false, true), (true, true), -4740)]
    | false, true, true, true => [((false, true), (false, true), 20628), ((false, false), (false, true), 20628), ((false, true), (true, true), 5850)]
    | true, false, false, false => [((false, false), (false, false), -1655), ((false, false), (true, false), 7216), ((false, false), (true, true), -1429), ((true, false), (true, false), 24378), ((true, true), (true, true), -18), ((true, false), (true, true), 5624)]
    | true, false, false, true => [((false, false), (false, false), 41253), ((false, true), (true, false), 7216), ((true, true), (true, true), 6928), ((false, false), (true, false), 24090), ((true, false), (true, false), 24378), ((false, true), (false, true), -795), ((false, true), (true, true), 485), ((false, false), (false, true), 6297)]
    | true, false, true, false => [((false, false), (true, false), -2430), ((false, false), (false, false), 128), ((true, false), (true, false), 4428), ((false, true), (false, true), -4970), ((true, false), (true, true), -2491), ((false, true), (true, false), -2430)]
    | true, false, true, true => [((false, false), (false, false), 20628), ((true, false), (true, true), 19997), ((false, false), (true, true), 2835), ((false, true), (true, false), 37791), ((true, true), (true, true), 2622), ((false, true), (false, true), 20628)]
    | true, true, false, false => [((false, false), (true, true), 12852), ((false, true), (true, false), 7216), ((false, false), (false, true), -1655), ((false, false), (true, false), 12852), ((true, false), (true, false), 24378)]
    | true, true, false, true => [((false, true), (true, true), 17796), ((false, true), (true, false), 17796), ((true, true), (true, true), 35590), ((false, true), (false, true), 4254)]
    | true, true, true, false => [((false, true), (true, false), -2154), ((false, false), (false, true), 15009), ((true, false), (true, true), 15640), ((false, false), (true, true), 32802), ((false, true), (false, true), -1062)]
    | true, true, true, true => [((false, false), (false, true), 20628), ((true, false), (true, true), 19997), ((false, true), (false, true), 20628), ((true, true), (true, true), 15640), ((false, true), (true, false), 37791)]

/-- The check of one column in the half `S = false` (by the kernel). -/
theorem fanAboveHumpFar_out6 : FanAboveHumpFarStep fanAboveHumpFarData6 false := by decide +kernel

/-- The check of one column in the half `S = true` (by the kernel). -/
theorem fanAboveHumpFar_into6 : FanAboveHumpFarStep fanAboveHumpFarData6 true := by decide +kernel

/-- These data pass the check (by the kernel). -/
theorem fanAboveHumpFar_ok6 : FanAboveHumpFarOk fanAboveHumpFarData6 := ⟨by decide, by decide, by decide, by decide, Bool.rec fanAboveHumpFar_out6 fanAboveHumpFar_into6, by decide +kernel, by decide +kernel⟩

/-- The data for `7 ≤ q ≤ 10` and `ϑ ≤ 101/50`. -/
def fanAboveHumpFarData7 : FanAboveHumpFarData where
  lo := 7
  hi := 10
  den := 70
  top := 20200
  rung
    | false, 0 => (15952, 44709)
    | false, 1 => (15234, 42158)
    | false, _ => (17838, 76400)
    | true, 0 => (17306, 76400)
    | true, 1 => (16563, 76400)
    | true, _ => (15822, 76400)
  long
    | false, 0 => (15618, 76400)
    | false, 1 => (14841, 76400)
    | false, _ => (19282, 76400)
    | true, 0 => (14069, 29082)
    | true, 1 => (17316, 29872)
    | true, _ => (22453, 34563)
  short
    | false, 0 => (-1180, -1180)
    | false, 1 => (8777, 11540)
    | false, _ => (18555, 31292)
    | true, 0 => (0, 0)
    | true, 1 => (12651, 15960)
    | true, _ => (20411, 31029)
  last
    | false => (14903, 29935)
    | true => (19196, 37734)
  midLong
    | false, 0 => (19197, 76400)
    | false, 1 => (19067, 76400)
    | false, _ => (15240, 76400)
    | true, 0 => (15428, 76400)
    | true, 1 => (17953, 76400)
    | true, _ => (15315, 76400)
  midShort
    | false, 0 => (-10690, -10690)
    | false, 1 => (10746, 16561)
    | false, _ => (16894, 37816)
    | true, 0 => (-3271, -2710)
    | true, 1 => (7463, 18826)
    | true, _ => (12792, 36216)
  table
    | false, false, false, false => [((false, false), (false, false), 19), ((false, false), (true, true), -15933), ((true, false), (true, false), 29974), ((true, true), (true, true), -28704), ((false, false), (true, false), 14278), ((false, true), (false, true), -1866), ((false, true), (true, false), 14023)]
    | false, false, false, true => [((false, false), (false, false), 40403), ((false, true), (true, false), 15767), ((true, true), (true, true), 10338), ((false, true), (false, true), 338), ((true, false), (true, true), 10338), ((false, false), (false, true), 10468)]
    | false, false, true, false => [((false, false), (true, false), -5672), ((false, false), (false, false), 10141), ((false, true), (true, false), -5927), ((true, false), (true, false), 10024), ((false, true), (false, true), -21816), ((true, true), (true, true), -21762), ((false, false), (false, true), -19265), ((false, false), (true, true), -5811), ((true, false), (true, true), -19957)]
    | false, false, true, true => [((false, false), (false, false), 20205), ((false, true), (true, false), 35236), ((false, false), (true, true), 5300), ((true, true), (true, true), -9602), ((true, false), (true, true), 20333)]
    | false, true, false, false => [((false, false), (false, false), 22427), ((false, true), (true, false), 14367), ((false, true), (false, true), -1120), ((false, false), (false, true), 187), ((true, false), (true, false), 30318)]
    | false, true, false, true => [((false, true), (false, true), 505), ((false, false), (false, true), 29979)]
    | false, true, true, false => [((false, true), (true, false), -3993), ((false, true), (false, true), -18374), ((false, false), (false, true), 11041), ((true, false), (true, false), 11958), ((false, true), (true, true), -4910)]
    | false, true, true, true => [((false, true), (false, true), 20203), ((false, false), (false, true), 20203), ((false, true), (true, true), 5300), ((true, false), (true, true), 20333)]
    | true, false, false, false => [((false, false), (false, false), -1103), ((false, false), (true, false), 8590), ((false, false), (true, true), -1540), ((true, false), (true, false), 27128), ((true, true), (true, true), -1093), ((true, false), (true, true), 2591)]
    | true, false, false, true => [((false, false), (false, false), 40403), ((false, true), (true, false), 8590), ((false, false), (false, true), 2669), ((false, true), (true, true), -521), ((false, false), (true, false), 21866)]
    | true, false, true, false => [((false, false), (true, false), -1651), ((true, false), (true, false), 7178), ((false, false), (false, false), 128), ((true, true), (true, true), -3319), ((false, true), (true, false), -1651), ((true, false), (true, true), -2175)]
    | true, false, true, true => [((false, false), (false, false), 20203), ((true, false), (true, true), 19544), ((false, false), (true, true), 1006), ((false, true), (false, true), 20203), ((true, true), (true, true), -73)]
    | true, true, false, false => [((false, false), (false, true), -1103), ((false, false), (true, false), 17033), ((false, false), (true, true), 17033), ((true, false), (true, false), 27128), ((false, true), (false, true), -1103), ((false, true), (true, false), 8590)]
    | true, true, false, true => [((false, true), (true, true), 19199), ((false, true), (false, true), 1462), ((true, true), (true, true), 38396), ((false, true), (true, false), 19199)]
    | true, true, true, false => [((false, true), (true, false), -750), ((true, false), (true, false), 18446), ((false, false), (false, true), 17787), ((true, true), (true, true), 18446), ((false, true), (false, true), -1114), ((true, false), (true, true), 18446)]
    | true, true, true, true => [((false, true), (true, true), 1006), ((false, false), (false, true), 20203), ((true, true), (true, true), 18446), ((false, true), (false, true), 20203)]

/-- The check of one column in the half `S = false` (by the kernel). -/
theorem fanAboveHumpFar_out7 : FanAboveHumpFarStep fanAboveHumpFarData7 false := by decide +kernel

/-- The check of one column in the half `S = true` (by the kernel). -/
theorem fanAboveHumpFar_into7 : FanAboveHumpFarStep fanAboveHumpFarData7 true := by decide +kernel

/-- These data pass the check (by the kernel). -/
theorem fanAboveHumpFar_ok7 : FanAboveHumpFarOk fanAboveHumpFarData7 := ⟨by decide, by decide, by decide, by decide, Bool.rec fanAboveHumpFar_out7 fanAboveHumpFar_into7, by decide +kernel, by decide +kernel⟩

end Tables

/-! ## From the corners to all sizes and all `q` -/

section Corners

variable {C : FanAboveHumpFarData}

/-- The worst weight of a link. -/
theorem fanAboveHumpFar_gain (hC : FanAboveHumpFarOk C) {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) {l z : ℝ} (h1 : l ≤ z) (l0 : 0 ≤ l) (h2 : z ≤ C.top / 10000 * l) : 10000 * (a * z - 399 / 200 * (b * z)) ≤ (fanAboveHumpFarGain C.top a b : ℝ) * l := by
  have T : (C.top : ℝ) ≤ 25000 := by exact_mod_cast hC.top_le.2
  have := mul_le_mul_of_nonneg_right T l0
  interval_cases a <;> interval_cases b <;> simp only [fanAboveHumpFarGain] <;> push_cast <;> linarith

/-- An average over four corners. -/
theorem fanAboveHumpFar_mean {e f τ τ' z₁ z₂ z₃ z₄ c : ℝ} (e0 : 0 ≤ e) (f0 : 0 ≤ f) (ef : e + f = 1) (t0 : 0 ≤ τ) (t1 : 0 ≤ τ') (tt : τ + τ' = 1) (h1 : z₁ ≤ c) (h2 : z₂ ≤ c) (h3 : z₃ ≤ c) (h4 : z₄ ≤ c) :
    e * (τ * z₁ + τ' * z₂) + f * (τ * z₃ + τ' * z₄) ≤ c := by
  have a : τ * z₁ + τ' * z₂ ≤ c := by
    calc _ ≤ τ * c + τ' * c := add_le_add (mul_le_mul_of_nonneg_left h1 t0) (mul_le_mul_of_nonneg_left h2 t1)
      _ = c := by rw [← add_mul, tt, one_mul]
  have b : τ * z₃ + τ' * z₄ ≤ c := by
    calc _ ≤ τ * c + τ' * c := add_le_add (mul_le_mul_of_nonneg_left h3 t0) (mul_le_mul_of_nonneg_left h4 t1)
      _ = c := by rw [← add_mul, tt, one_mul]
  calc _ ≤ e * c + f * c := add_le_add (mul_le_mul_of_nonneg_left a e0) (mul_le_mul_of_nonneg_left b f0)
    _ = c := by rw [← add_mul, ef, one_mul]

/-- One of the functions is low enough at a given place between the corners. -/
theorem fanAboveHumpFar_seg {l : List (ℕ → Bool → ℤ)} {c : ℤ} {k : ℕ} (h : fanAboveHumpFarSeg l c k = true) {e f τ τ' : ℝ} (e0 : 0 ≤ e) (f0 : 0 ≤ f) (ef : e + f = 1) (t0 : 0 ≤ τ) (t1 : 0 ≤ τ') (tt : τ + τ' = 1) :
    ∃ z ∈ l, e * (τ * (z k false : ℝ) + τ' * (z k true : ℝ)) + f * (τ * (z (k + 1) false : ℝ) + τ' * (z (k + 1) true : ℝ)) ≤ c := by
  have low : ∀ {z : ℕ → Bool → ℤ} {c : ℤ}, fanAboveHumpFarLow z k c = true → e * (τ * (z k false : ℝ) + τ' * (z k true : ℝ)) + f * (τ * (z (k + 1) false : ℝ) + τ' * (z (k + 1) true : ℝ)) ≤ c := fun {z c} hz => by
    simp only [fanAboveHumpFarLow, Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
    exact fanAboveHumpFar_mean e0 f0 ef t0 t1 tt (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4)
  rw [fanAboveHumpFarSeg, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨z, hz, h⟩ | ⟨z, hz, h⟩
  · exact ⟨z, hz, low h⟩
  · rw [Bool.and_eq_true] at h
    obtain ⟨z', hz', h⟩ := List.any_eq_true.1 h.2
    rw [Bool.and_eq_true] at h
    obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h.2
    have key := low h
    push_cast at key
    have t7 : (t : ℝ) + 1 ≤ 7 := by exact_mod_cast List.mem_range.1 ht
    have t8 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    by_contra hc
    push Not at hc
    have A := mul_lt_mul_of_pos_left (hc z hz) (show (0 : ℝ) < t + 1 by linarith)
    have B := mul_lt_mul_of_pos_left (hc z' hz') (show (0 : ℝ) < 7 - t by linarith)
    linarith

/-- **All sizes `s` of the shorter link**: `a`, `1 - a - b`, `b` are the parts of the three sizes. -/
theorem fanAboveHumpFar_some {l : List (ℕ → Bool → ℤ)} {c : ℤ} (h : (fanAboveHumpFarSeg l c 0 && fanAboveHumpFarSeg l c 1) = true) {a b τ τ' : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ab : 0 ≤ 1 - a - b) (z0 : a = 0 ∨ b = 0) (t0 : 0 ≤ τ) (t1 : 0 ≤ τ') (tt : τ + τ' = 1) :
    ∃ z ∈ l, a * (τ * (z 0 false : ℝ) + τ' * (z 0 true : ℝ)) + (1 - a - b) * (τ * (z 1 false : ℝ) + τ' * (z 1 true : ℝ)) + b * (τ * (z 2 false : ℝ) + τ' * (z 2 true : ℝ)) ≤ c := by
  rw [Bool.and_eq_true] at h
  rcases z0 with rfl | rfl
  · obtain ⟨z, hz, h⟩ := fanAboveHumpFar_seg h.2 ab b0 (by ring) t0 t1 tt
    exact ⟨z, hz, by linarith⟩
  · obtain ⟨z, hz, h⟩ := fanAboveHumpFar_seg h.1 a0 ab (by ring) t0 t1 tt
    exact ⟨z, hz, by linarith⟩

/-- The size of the gap behind a column over the rung of the column, `u = 1/q`. -/
noncomputable def fanAboveHumpFarStretch (S : Bool) (u : ℝ) : ℝ := if S then u else 1

/-- **The robust price** of a move over the size of the rung: `A.1` passages of the rung, `A.2.1` of the longer link, `A.2.2` of the shorter one, which has `s` times the size of the gap. -/
noncomputable def fanAboveHumpFarPart (C : FanAboveHumpFarData) (S : Bool) (u s : ℝ) (A : ℕ × ℕ × ℕ) : ℝ :=
  fanAboveHumpWideAt s (fun j => (fanAboveHumpWidePick (C.rung S j) A.1 : ℝ)) + fanAboveHumpFarStretch S u * fanAboveHumpWideAt s (fun j => (fanAboveHumpFarGap C S j A.2 : ℝ))

/-- The robust price at the middle gap over its size. -/
noncomputable def fanAboveHumpFarMidPart (C : FanAboveHumpFarData) (o : Bool) (s : ℝ) (z : ℕ × ℕ) : ℝ := fanAboveHumpWideAt s (fun j => (fanAboveHumpFarMid C o j z : ℝ))

/-- **The ends for `1/q`** as parts of a given `u`. -/
theorem fanAboveHumpFar_ends (hC : FanAboveHumpFarOk C) {u : ℝ} (h1 : (C.lo : ℝ) ≤ C.den * u) (h2 : C.den * u ≤ (C.hi : ℝ)) : ∃ τ τ' : ℝ, 0 ≤ τ ∧ 0 ≤ τ' ∧ τ + τ' = 1 ∧ τ * C.lo + τ' * C.hi = C.den * u := by
  have e : (0 : ℝ) < C.hi - C.lo := by
    have : (C.lo : ℝ) < C.hi := by exact_mod_cast hC.ends
    linarith
  refine ⟨(C.hi - C.den * u) / (C.hi - C.lo), (C.den * u - C.lo) / (C.hi - C.lo), div_nonneg (by linarith) e.le, div_nonneg (by linarith) e.le, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq e.ne']; ring
  · field_simp; ring

/-- **One step for all sizes and all `q`.** -/
theorem fanAboveHumpFar_step (hC : FanAboveHumpFarOk C) {u s : ℝ} (h1 : (C.lo : ℝ) ≤ C.den * u) (h2 : C.den * u ≤ (C.hi : ℝ)) (s0 : 0 ≤ s) (s1 : s ≤ 1) {S JP d JT : Bool} {P T : ℕ × ℕ × ℕ} {x y : Bool × Bool} {c : ℤ}
    (h : (fanAboveHumpFarSeg (fanAboveHumpFarValues C S JP d JT P T x y) (2 * C.den * c) 0 && fanAboveHumpFarSeg (fanAboveHumpFarValues C S JP d JT P T x y) (2 * C.den * c) 1) = true) :
    ∃ f ∈ C.table S (fanAboveHumpNext (fanAboveHumpMeet JP P.1) P.2.1 P.2.2) (fanAboveHumpTurn d P.1 T.1) (fanAboveHumpNext (fanAboveHumpMeet JT T.1) T.2.1 T.2.2), ∃ A B,
      (A ∈ fanAboveHumpWideInto P.1 P.2.1 P.2.2 x f.1 ∧ B ∈ fanAboveHumpWideInto P.1 P.2.1 P.2.2 y f.2.1 ∨ A ∈ fanAboveHumpWideInto P.1 P.2.1 P.2.2 x f.2.1 ∧ B ∈ fanAboveHumpWideInto P.1 P.2.1 P.2.2 y f.1) ∧
      fanAboveHumpFarGain C.top P.1 T.1 + fanAboveHumpFarStretch S u * (fanAboveHumpFarGain C.top P.2.1 T.2.1 + s * fanAboveHumpFarGain C.top P.2.2 T.2.2) + (fanAboveHumpFarPart C S u s A + fanAboveHumpFarPart C S u s B - 2 * fanAboveHumpFarPart C S u s P) + u * f.2.2 ≤ c := by
  obtain ⟨a, b, a0, b0, ab, z0, sab, at'⟩ := fanAboveHumpWide_at s0 s1
  obtain ⟨τ, τ', t0, t1, tt, hu⟩ := fanAboveHumpFar_ends hC h1 h2
  obtain ⟨z, hz, hle⟩ := fanAboveHumpFar_some h a0 b0 ab z0 t0 t1 tt
  obtain ⟨f, hf, A, B, hAB, rfl⟩ : ∃ f ∈ C.table S (fanAboveHumpNext (fanAboveHumpMeet JP P.1) P.2.1 P.2.2) (fanAboveHumpTurn d P.1 T.1) (fanAboveHumpNext (fanAboveHumpMeet JT T.1) T.2.1 T.2.2), ∃ A B,
      (A ∈ fanAboveHumpWideInto P.1 P.2.1 P.2.2 x f.1 ∧ B ∈ fanAboveHumpWideInto P.1 P.2.1 P.2.2 y f.2.1 ∨ A ∈ fanAboveHumpWideInto P.1 P.2.1 P.2.2 x f.2.1 ∧ B ∈ fanAboveHumpWideInto P.1 P.2.1 P.2.2 y f.1) ∧ z = fanAboveHumpFarValue C S P T f.2.2 A B := by
    have into : ∀ {u t : Bool × Bool} {a : ℕ × ℕ × ℕ}, a ∈ fanAboveHumpMoves u.1 u.2 P.1 P.2.1 P.2.2 → t = fanAboveHumpFarGoes P.1 u a → a ∈ fanAboveHumpWideInto P.1 P.2.1 P.2.2 u t := fun ha ht => List.mem_filter.2 ⟨ha, beq_iff_eq.2 ht.symm⟩
    simp only [fanAboveHumpFarValues, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
    obtain ⟨A, hA, B, hB, f, ⟨hf, ⟨s1, s2⟩ | ⟨s1, s2⟩⟩, hz⟩ := hz
    · exact ⟨f, hf, A, B, Or.inl ⟨into hA s1, into hB s2⟩, hz.symm⟩
    · exact ⟨f, hf, A, B, Or.inr ⟨into hA s1, into hB s2⟩, hz.symm⟩
  refine ⟨f, hf, A, B, hAB, ?_⟩
  have D0 : (0 : ℝ) < C.den := by exact_mod_cast hC.den_pos
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (hle.trans (le_of_eq ?_))) (show (0 : ℝ) < 2 * C.den by linarith)
  · obtain rfl : τ' = 1 - τ := by linarith
    obtain rfl : s = (1 - a + b) / 2 := by linarith
    simp only [fanAboveHumpFarPart, at', fanAboveHumpFarValue, fanAboveHumpFarStretch, fanAboveHumpFarEnd]
    generalize fanAboveHumpFarGain C.top P.1 T.1 = g₁
    generalize fanAboveHumpFarGain C.top P.2.1 T.2.1 = g₂
    generalize fanAboveHumpFarGain C.top P.2.2 T.2.2 = g₃
    cases S
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      push_cast
      linear_combination (-2 * (f.2.2 : ℝ)) * hu
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      push_cast
      linear_combination (-2 * (f.2.2 : ℝ) - (2 * (g₂ : ℝ) + (1 - a + b) * g₃ + 2 * ((a * (fanAboveHumpFarGap C true 0 A.2 : ℝ) + (1 - a - b) * (fanAboveHumpFarGap C true 1 A.2 : ℝ) + b * (fanAboveHumpFarGap C true 2 A.2 : ℝ)) + (a * (fanAboveHumpFarGap C true 0 B.2 : ℝ) + (1 - a - b) * (fanAboveHumpFarGap C true 1 B.2 : ℝ) + b * (fanAboveHumpFarGap C true 2 B.2 : ℝ)) - 2 * (a * (fanAboveHumpFarGap C true 0 P.2 : ℝ) + (1 - a - b) * (fanAboveHumpFarGap C true 1 P.2 : ℝ) + b * (fanAboveHumpFarGap C true 2 P.2 : ℝ))))) * hu
  · push_cast; ring

/-- **The middle gap for all sizes and all `q`.** -/
theorem fanAboveHumpFar_middle (hC : FanAboveHumpFarOk C) {u s : ℝ} (h1 : (C.lo : ℝ) ≤ C.den * u) (h2 : C.den * u ≤ (C.hi : ℝ)) (s0 : 0 ≤ s) (s1 : s ≤ 1) {o d R L R' L' : Bool} {q r x y : ℕ}
    (h : (fanAboveHumpFarSeg (fanAboveHumpFarMids C o d q r x y R L R' L') 0 0 && fanAboveHumpFarSeg (fanAboveHumpFarMids C o d q r x y R L R' L') 0 1) = true) :
    ∃ e ∈ C.table false R d R', ∃ f ∈ C.table true L d L', ∃ A ∈ fanAboveHumpMids e.1.1 q r, ∃ B ∈ fanAboveHumpMids e.2.1.1 q r, (A.2.1 = e.1.2 ∧ B.2.1 = e.2.1.2) ∧ (f.1 = (e.1.1, A.2.2) ∧ f.2.1 = (e.2.1.1, B.2.2) ∨ f.2.1 = (e.1.1, A.2.2) ∧ f.1 = (e.2.1.1, B.2.2)) ∧
      fanAboveHumpFarGain C.top q x + s * fanAboveHumpFarGain C.top r y + (fanAboveHumpFarMidPart C o s A.1 + fanAboveHumpFarMidPart C o s B.1 - 2 * fanAboveHumpFarMidPart C o s (q, r)) + (if o then 1 else u) * e.2.2 + f.2.2 ≤ 0 := by
  obtain ⟨a, b, a0, b0, ab, z0, sab, at'⟩ := fanAboveHumpWide_at s0 s1
  obtain ⟨τ, τ', t0, t1, tt, hu⟩ := fanAboveHumpFar_ends hC h1 h2
  obtain ⟨z, hz, hle⟩ := fanAboveHumpFar_some h a0 b0 ab z0 t0 t1 tt
  simp only [fanAboveHumpFarMids, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨e, he, f, hf, A, hA, B, ⟨hB, hs, hs'⟩, rfl⟩ := hz
  refine ⟨e, he, f, hf, A, hA, B, hB, hs, hs', ?_⟩
  have D0 : (0 : ℝ) < C.den := by exact_mod_cast hC.den_pos
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (hle.trans (le_of_eq ?_))) (show (0 : ℝ) < 2 * C.den by linarith)
  · obtain rfl : τ' = 1 - τ := by linarith
    obtain rfl : s = (1 - a + b) / 2 := by linarith
    simp only [fanAboveHumpFarMidPart, at', fanAboveHumpFarEnd]
    cases o
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      push_cast
      linear_combination (-2 * (e.2.2 : ℝ)) * hu
    · simp only [ite_true]
      push_cast
      ring
  · push_cast; ring

end Corners

/-! ## One half of the ladder -/

section Half

variable {C : FanAboveHumpFarData} {n₀ n : ℕ → ℕ} {m₀ m : Bool → ℕ → ℕ} {ρ w : ℕ → ℝ} {σ v : Bool → ℕ → ℝ} {S : Bool} {u : ℝ} {R s : ℕ → ℝ} {h : ℕ → Bool}

/-- **The robust price of a walk on a half**: `R k` is the size of rung `k`, `s k` the size of the shorter link behind it as a part of its gap, and `h k` the side of the longer one. -/
noncomputable def fanAboveHumpFarSum (C : FanAboveHumpFarData) (S : Bool) (u : ℝ) (R s : ℕ → ℝ) (h : ℕ → Bool) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, k => R k * (fanAboveHumpWidePick (C.last S) (n k) : ℝ)
  | r + 1, k => R k * fanAboveHumpFarPart C S u (s k) (n k, m (h k) k, m (!h k) k) + fanAboveHumpFarSum C S u R s h n m r (k + 1)

/-- Only the passages from column `k` on matter. -/
theorem fanAboveHumpFar_sum_congr {n' : ℕ → ℕ} {m' : Bool → ℕ → ℕ} : ∀ (r k : ℕ), (∀ i, k ≤ i → i ≤ k + r → n i = n' i) → (∀ a i, k ≤ i → i < k + r → m a i = m' a i) → fanAboveHumpFarSum C S u R s h n m r k = fanAboveHumpFarSum C S u R s h n' m' r k
  | 0, k, h1, h2 => by
    unfold fanAboveHumpFarSum
    rw [h1 k le_rfl le_rfl]
  | r + 1, k, h1, h2 => by
    unfold fanAboveHumpFarSum
    rw [h1 k le_rfl (by omega), h2 (h k) k le_rfl (by omega), h2 (!h k) k le_rfl (by omega), fanAboveHumpFar_sum_congr r (k + 1) (fun i a b => h1 i (by omega) (by omega)) (fun a i b e => h2 a i (by omega) (by omega))]

/-- **A move put before a walk.** -/
theorem fanAboveHumpFar_cons {r k : ℕ} {z t : Bool × Bool} {A : ℕ × ℕ × ℕ} (hA : A ∈ fanAboveHumpWideInto (n₀ k) (m₀ (h k) k) (m₀ (!h k) k) z t) (f : FanAboveHumpWideFew n m)
    (hX : fanAboveHumpTail n₀ m₀ n m r (k + 1) t.1 t.2) :
    ∃ n' m', fanAboveHumpTail n₀ m₀ n' m' (r + 1) k z.1 z.2 ∧ FanAboveHumpWideFew n' m' ∧ fanAboveHumpFarSum C S u R s h n' m' (r + 1) k = R k * fanAboveHumpFarPart C S u (s k) A + fanAboveHumpFarSum C S u R s h n m r (k + 1) := by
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
  · rw [fanAboveHumpFarSum, ← fanAboveHumpFar_sum_congr r (k + 1) (n := n) (m := m) (fun i h1 h2 => by rw [ite_eq_right (by omega)]) (fun a i h1 h2 => by rw [ite_eq_right (by omega)])]
    simp

/-- **The weights of one half** with `N` gaps: `R k` is the size of rung `k`, the next one has `u` times this size; the gap behind column `k` has the size `R k` (`S = false`) or `u R k` (`S = true`), the side link `h k` has this size, and the other one is at most as long.
`ρ`, `σ` are the lower ends, `w`, `v` the weights, at most `T` times as large. -/
structure FanAboveHumpFarHalf (S : Bool) (N : ℕ) (u T : ℝ) (R : ℕ → ℝ) (h : ℕ → Bool) (ρ w : ℕ → ℝ) (σ v : Bool → ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < R k
  next : ∀ k, R (k + 1) = u * R k
  rung : ∀ k ≤ N, ρ k = R k
  long : ∀ k < N, σ (h k) k = fanAboveHumpFarStretch S u * R k
  short : ∀ k < N, 0 ≤ σ (!h k) k ∧ σ (!h k) k ≤ fanAboveHumpFarStretch S u * R k
  rung_ok : ∀ k ≤ N, ρ k ≤ w k ∧ w k ≤ T * ρ k
  side_ok : ∀ a, ∀ k < N, σ a k ≤ v a k ∧ v a k ≤ T * σ a k

/-- **One half**: for all entries of the table there are two walks that pay for the bound. -/
theorem fanAboveHumpFar_half (hC : FanAboveHumpFarOk C) (u0 : 0 < u) (h1 : (C.lo : ℝ) ≤ C.den * u) (h2 : C.den * u ≤ (C.hi : ℝ)) {N : ℕ} (H : FanAboveHumpFarHalf S N u (C.top / 10000) R h ρ w σ v) (hs : ∀ k < N, s k = σ (!h k) k / (fanAboveHumpFarStretch S u * R k))
    (p1 : FanAboveHumpWideFew n₀ m₀) (t1 : FanAboveHumpWideFew n m) : ∀ (r k : ℕ) (JP d JT : Bool), k + r = N →
    fanAboveHumpTail n₀ m₀ n₀ m₀ r k false JP → fanAboveHumpTail n₀ m₀ n m r k d JT → ∀ e ∈ C.table S JP d JT,
    ∃ nx mx ny my, (fanAboveHumpTail n₀ m₀ nx mx r k e.1.1 e.1.2 ∧ FanAboveHumpWideFew nx mx) ∧ (fanAboveHumpTail n₀ m₀ ny my r k e.2.1.1 e.2.1.2 ∧ FanAboveHumpWideFew ny my) ∧
      fanAboveHumpWideDiff (fanAboveHumpCost w v n₀ m₀ r k) (fanAboveHumpCost w v n m r k) (fanAboveHumpFarSum C S u R s h n₀ m₀ r k) (fanAboveHumpFarSum C S u R s h nx mx r k) (fanAboveHumpFarSum C S u R s h ny my r k) ≤ (e.2.2 : ℝ) * R k
  | 0, k, JP, d, JT, hk, hP, hT, e, he => by
    unfold fanAboveHumpTail at hP hT
    have key := List.all_eq_true.1 (hC.last S JP d JT ⟨n₀ k, by have := p1.1 k; omega⟩ ⟨n k, by have := t1.1 k; omega⟩ hP.2 hT.1 hT.2) e he
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at key
    obtain ⟨a, a3, b, b3, ⟨⟨⟨a1, a2⟩, b1⟩, b2⟩, c⟩ := key
    refine ⟨fun _ => a, fun _ _ => 0, fun _ => b, fun _ _ => 0, ⟨⟨a2, a1⟩, fun _ => Nat.le_of_lt_succ a3, fun _ _ => Nat.zero_le _⟩, ⟨⟨b2, b1⟩, fun _ => Nat.le_of_lt_succ b3, fun _ _ => Nat.zero_le _⟩, ?_⟩
    have l0 := H.pos k
    have E := H.rung k (by omega)
    obtain ⟨w1, w2⟩ := H.rung_ok k (by omega)
    rw [E] at w1 w2
    have g := fanAboveHumpFar_gain hC (p1.1 k) (t1.1 k) w1 l0.le w2
    have c' : (fanAboveHumpFarGain C.top (n₀ k) (n k) + fanAboveHumpWidePick (C.last S) a + fanAboveHumpWidePick (C.last S) b - 2 * fanAboveHumpWidePick (C.last S) (n₀ k) : ℝ) ≤ e.2.2 := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_right c' l0.le
    unfold fanAboveHumpWideDiff fanAboveHumpCost fanAboveHumpFarSum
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
    have key := List.all_eq_true.1 (hC.step S JP d JT ⟨n₀ k, by have := p1.1 k; omega⟩ ⟨m₀ (h k) k, by have := p1.2 (h k) k; omega⟩ ⟨m₀ (!h k) k, by have := p1.2 (!h k) k; omega⟩
      ⟨n k, by have := t1.1 k; omega⟩ ⟨m (h k) k, by have := t1.2 (h k) k; omega⟩ ⟨m (!h k) k, by have := t1.2 (!h k) k; omega⟩ P1 T1) e he
    have l0 := H.pos k
    have G0 : 0 < fanAboveHumpFarStretch S u := by unfold fanAboveHumpFarStretch; split_ifs; exacts [u0, one_pos]
    have gl : 0 < fanAboveHumpFarStretch S u * R k := mul_pos G0 l0
    obtain ⟨s0, s1⟩ := H.short k (by omega)
    have sk := hs k (by omega)
    have e1 : σ (!h k) k = s k * (fanAboveHumpFarStretch S u * R k) := by rw [sk, div_mul_cancel₀ _ gl.ne']
    obtain ⟨f, hf, A, B, hAB, hle⟩ := fanAboveHumpFar_step hC h1 h2 (s := s k) (by rw [sk]; exact div_nonneg s0 gl.le) (by rw [sk]; exact (div_le_one gl).2 s1) key
    have P2' : fanAboveHumpTail n₀ m₀ n₀ m₀ r (k + 1) false (fanAboveHumpNext (fanAboveHumpMeet JP (n₀ k)) (m₀ (h k) k) (m₀ (!h k) k)) := by
      have : fanAboveHumpTurn false (n₀ k) (n₀ k) = false := by
        unfold fanAboveHumpTurn
        rw [show (n₀ k + n₀ k) % 2 = 0 by omega]; rfl
      rwa [this] at P2
    obtain ⟨z, z', hA, hB, nx', mx', ny', my', X, Y, ih⟩ : ∃ z z' : Bool × Bool, A ∈ fanAboveHumpWideInto (n₀ k) (m₀ (h k) k) (m₀ (!h k) k) e.1 z ∧ B ∈ fanAboveHumpWideInto (n₀ k) (m₀ (h k) k) (m₀ (!h k) k) e.2.1 z' ∧
        ∃ nx mx ny my, (fanAboveHumpTail n₀ m₀ nx mx r (k + 1) z.1 z.2 ∧ FanAboveHumpWideFew nx mx) ∧ (fanAboveHumpTail n₀ m₀ ny my r (k + 1) z'.1 z'.2 ∧ FanAboveHumpWideFew ny my) ∧
        fanAboveHumpWideDiff (fanAboveHumpCost w v n₀ m₀ r (k + 1)) (fanAboveHumpCost w v n m r (k + 1)) (fanAboveHumpFarSum C S u R s h n₀ m₀ r (k + 1)) (fanAboveHumpFarSum C S u R s h nx mx r (k + 1)) (fanAboveHumpFarSum C S u R s h ny my r (k + 1)) ≤ (f.2.2 : ℝ) * R (k + 1) := by
      obtain ⟨nx', mx', ny', my', X, Y, ih⟩ := fanAboveHumpFar_half hC u0 h1 h2 H hs p1 t1 r (k + 1) _ _ _ (by omega) P2' T2 f hf
      rcases hAB with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact ⟨_, _, hA, hB, nx', mx', ny', my', X, Y, ih⟩
      · refine ⟨_, _, hA, hB, ny', my', nx', mx', Y, X, ?_⟩
        unfold fanAboveHumpWideDiff at ih ⊢
        linarith
    obtain ⟨n1, m1, X1, X3, X2⟩ := fanAboveHumpFar_cons (C := C) (S := S) (u := u) (R := R) (s := s) hA X.2 X.1
    obtain ⟨n2, m2, Y1, Y3, Y2⟩ := fanAboveHumpFar_cons (C := C) (S := S) (u := u) (R := R) (s := s) hB Y.2 Y.1
    refine ⟨n1, m1, n2, m2, ⟨X1, X3⟩, ⟨Y1, Y3⟩, ?_⟩
    rw [X2, Y2]
    have E := H.rung k (by omega)
    obtain ⟨w1, w2⟩ := H.rung_ok k (by omega)
    have L := H.long k (by omega)
    obtain ⟨a1, a2⟩ := H.side_ok (h k) k (by omega)
    obtain ⟨b1, b2⟩ := H.side_ok (!h k) k (by omega)
    rw [E] at w1 w2
    rw [L] at a1 a2
    have g1 := fanAboveHumpFar_gain hC (p1.1 k) (t1.1 k) w1 l0.le w2
    have g2 := fanAboveHumpFar_gain hC (p1.2 (h k) k) (t1.2 (h k) k) a1 gl.le a2
    have g3 := fanAboveHumpFar_gain hC (p1.2 (!h k) k) (t1.2 (!h k) k) b1 s0 b2
    rw [H.next k] at ih
    have hle' := mul_le_mul_of_nonneg_right hle l0.le
    rw [e1] at g3
    unfold fanAboveHumpWideDiff at ih ⊢
    simp only [fanAboveHumpCost, fanAboveHumpFarSum]
    rw [fanAboveHump_sides (h k) fun a => (m₀ a k : ℝ) * v a k, fanAboveHump_sides (h k) fun a => (m a k : ℝ) * v a k]
    linarith

end Half

/-! ## The whole ladder -/

section Whole

variable {C : FanAboveHumpFarData} {n₀ n : ℕ → ℕ} {m₀ m : Bool → ℕ → ℕ} {ρ w : ℕ → ℝ} {σ v : Bool → ℕ → ℝ} {p r : ℕ} {q : ℝ} {h : ℕ → Bool}

/-- **The robust price of a walk on the ladder** with the middle gap `p`, `r` gaps behind it and `p` before it; it depends only on the lower ends. -/
noncomputable def fanAboveHumpFarTotal (C : FanAboveHumpFarData) (q : ℝ) (p r : ℕ) (h : ℕ → Bool) (σ : Bool → ℕ → ℝ) (n : ℕ → ℕ) (m : Bool → ℕ → ℕ) : ℝ :=
  q ^ p * fanAboveHumpFarMidPart C (decide (r = p)) (σ (!h p) p / q ^ p) (m (h p) p, m (!h p) p) +
    fanAboveHumpFarSum C false q⁻¹ (fun k => q ^ r / q ^ k) (fun k => fanAboveHumpOut p (σ (!fanAboveHumpOut p h k)) k / (fanAboveHumpFarStretch false q⁻¹ * (q ^ r / q ^ k))) (fanAboveHumpOut p h) (fanAboveHumpOut p n) (fun a => fanAboveHumpOut p (m a)) r 0 +
    fanAboveHumpFarSum C true q⁻¹ (fun k => q ^ p / q ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (fanAboveHumpFarStretch true q⁻¹ * (q ^ p / q ^ k))) (fanAboveHumpInSide p h) (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0

/-- **Two halves and a middle gap** are a walk. -/
theorem fanAboveHumpFar_put {d R L : Bool} {x y : ℕ} {nR nL : ℕ → ℕ} {mR mL : Bool → ℕ → ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hm : fanAboveHumpMid d (m₀ (h p) p) (m₀ (!h p) p) x y R L = true)
    (hR : fanAboveHumpTail (fanAboveHumpOut p n₀) (fun a => fanAboveHumpOut p (m₀ a)) nR mR r 0 d R ∧ FanAboveHumpWideFew nR mR) (hL : fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) nL mL p 0 d L ∧ FanAboveHumpWideFew nL mL) :
    ∃ n m, (∀ a j, m a j ≠ 0 → j < p + 1 + r) ∧ (∀ i, n i ≠ 0 → i ≤ p + 1 + r) ∧ FanAboveHumpWhole p r (h p) n₀ m₀ n m d ∧ FanAboveHumpWideFew n m ∧
      fanAboveHumpFarTotal C q p r h σ n m = q ^ p * fanAboveHumpFarMidPart C (decide (r = p)) (σ (!h p) p / q ^ p) (x, y) +
        fanAboveHumpFarSum C false q⁻¹ (fun k => q ^ r / q ^ k) (fun k => fanAboveHumpOut p (σ (!fanAboveHumpOut p h k)) k / (fanAboveHumpFarStretch false q⁻¹ * (q ^ r / q ^ k))) (fanAboveHumpOut p h) nR mR r 0 +
        fanAboveHumpFarSum C true q⁻¹ (fun k => q ^ p / q ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (fanAboveHumpFarStretch true q⁻¹ * (q ^ p / q ^ k))) (fanAboveHumpInSide p h) nL mL p 0 := by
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
  · unfold fanAboveHumpFarTotal
    rw [← fanAboveHumpFar_sum_congr r 0 o1 o2, ← fanAboveHumpFar_sum_congr p 0 o3 o4, e1, e2]

/-- **The weights of the ladder**: columns `0, …, N`; gap `j` has the size `q ^ min(j, N - j)`, rung `i` the lower end `q ^ min(i, N - i)`, the side link `h j` is as long as the gap and the other one at most as long.
`ρ`, `σ` are the lower ends, `w`, `v` the weights, at most `T` times as large. -/
structure FanAboveHumpFarSizes (N : ℕ) (q T : ℝ) (h : ℕ → Bool) (ρ w : ℕ → ℝ) (σ v : Bool → ℕ → ℝ) : Prop where
  rung : ∀ i ≤ N, ρ i = q ^ min i (N - i)
  long : ∀ j < N, σ (h j) j = q ^ min j (N - j)
  short : ∀ j < N, 0 ≤ σ (!h j) j ∧ σ (!h j) j ≤ q ^ min j (N - j)
  rung_ok : ∀ i ≤ N, ρ i ≤ w i ∧ w i ≤ T * ρ i
  side_ok : ∀ a, ∀ j < N, σ a j ≤ v a j ∧ v a j ≤ T * σ a j

/-- A smaller power as a quotient. -/
theorem fanAboveHumpFar_pow (q0 : 0 < q) {k r : ℕ} (hk : k ≤ r) : q ^ (r - k) = q ^ r / q ^ k := by
  rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hk]

/-- The next size. -/
theorem fanAboveHumpFar_next (q0 : 0 < q) (r k : ℕ) : q ^ r / q ^ (k + 1) = q⁻¹ * (q ^ r / q ^ k) := by
  rw [pow_succ]; field_simp

/-- The half behind the middle gap. -/
theorem FanAboveHumpFarSizes.out {T : ℝ} (q0 : 0 < q) (H : FanAboveHumpFarSizes (p + 1 + r) q T h ρ w σ v) (hr : r ≤ p) :
    FanAboveHumpFarHalf false r q⁻¹ T (fun k => q ^ r / q ^ k) (fanAboveHumpOut p h) (fanAboveHumpOut p ρ) (fanAboveHumpOut p w) (fun a => fanAboveHumpOut p (σ a)) (fun a => fanAboveHumpOut p (v a)) := by
  have e : ∀ k ≤ r, q ^ min (p + 1 + k) (p + 1 + r - (p + 1 + k)) = q ^ r / q ^ k := fun k hk => by
    rw [show min (p + 1 + k) (p + 1 + r - (p + 1 + k)) = r - k by omega, fanAboveHumpFar_pow q0 hk]
  have g : fanAboveHumpFarStretch false q⁻¹ = 1 := rfl
  refine ⟨fun k => by positivity, fun k => fanAboveHumpFar_next q0 r k, fun k hk => (H.rung (p + 1 + k) (by omega)).trans (e k hk), fun k hk => ?_, fun k hk => ?_, fun k hk => H.rung_ok _ (by omega), fun a k hk => H.side_ok a _ (by omega)⟩
  · rw [g, one_mul]
    exact (H.long (p + 1 + k) (by omega)).trans (e k hk.le)
  · rw [g, one_mul]
    have := H.short (p + 1 + k) (by omega)
    rwa [e k hk.le] at this

/-- The half before the middle gap. -/
theorem FanAboveHumpFarSizes.into {T : ℝ} (q0 : 0 < q) (H : FanAboveHumpFarSizes (p + 1 + r) q T h ρ w σ v) (hr : p ≤ r + 1) :
    FanAboveHumpFarHalf true p q⁻¹ T (fun k => q ^ p / q ^ k) (fanAboveHumpInSide p h) (fanAboveHumpIn p ρ) (fanAboveHumpIn p w) (fun a => fanAboveHumpInSide p (σ a)) (fun a => fanAboveHumpInSide p (v a)) := by
  have e : ∀ k < p, q ^ min (p - 1 - k) (p + 1 + r - (p - 1 - k)) = q⁻¹ * (q ^ p / q ^ k) := fun k hk => by
    rw [show min (p - 1 - k) (p + 1 + r - (p - 1 - k)) = p - (k + 1) by omega, fanAboveHumpFar_pow q0 (by omega), fanAboveHumpFar_next q0]
  have g : fanAboveHumpFarStretch true q⁻¹ = q⁻¹ := rfl
  refine ⟨fun k => by positivity, fun k => fanAboveHumpFar_next q0 p k, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => H.rung_ok _ (by omega), fun a k hk => H.side_ok a _ (by omega)⟩
  · refine (H.rung (p - k) (by omega)).trans ?_
    rw [show min (p - k) (p + 1 + r - (p - k)) = p - k by omega, fanAboveHumpFar_pow q0 hk]
  · rw [g]
    exact (H.long (p - 1 - k) (by omega)).trans (e k hk)
  · rw [g]
    have := H.short (p - 1 - k) (by omega)
    rwa [e k hk] at this

/-- **The exchange**: for a walk `P` and a tour there are two other walks whose robust prices pay for the difference. -/
theorem fanAboveHumpFar_exchange (hC : FanAboveHumpFarOk C) (q0 : 0 < q) (h1 : (C.lo : ℝ) ≤ C.den * q⁻¹) (h2 : C.den * q⁻¹ ≤ (C.hi : ℝ)) (H : FanAboveHumpFarSizes (p + 1 + r) q (C.top / 10000) h ρ w σ v) (hr : r = p ∨ r + 1 = p) (p1 : FanAboveHumpWideFew n₀ m₀) (t1 : FanAboveHumpWideFew n m) {d : Bool}
    (hP : FanAboveHumpWhole p r (h p) n₀ m₀ n₀ m₀ false) (hT : FanAboveHumpWhole p r (h p) n₀ m₀ n m d) :
    ∃ nx mx ny my dx dy, ((∀ a j, mx a j ≠ 0 → j < p + 1 + r) ∧ (∀ i, nx i ≠ 0 → i ≤ p + 1 + r) ∧ FanAboveHumpWhole p r (h p) n₀ m₀ nx mx dx ∧ FanAboveHumpWideFew nx mx) ∧ ((∀ a j, my a j ≠ 0 → j < p + 1 + r) ∧ (∀ i, ny i ≠ 0 → i ≤ p + 1 + r) ∧ FanAboveHumpWhole p r (h p) n₀ m₀ ny my dy ∧ FanAboveHumpWideFew ny my) ∧
      fanAboveHumpWideDiff (fanAboveHumpTotal p r w v n₀ m₀) (fanAboveHumpTotal p r w v n m) (fanAboveHumpFarTotal C q p r h σ n₀ m₀) (fanAboveHumpFarTotal C q p r h σ nx mx) (fanAboveHumpFarTotal C q p r h σ ny my) ≤ 0 := by
  obtain ⟨R, L, P1, P2, P3⟩ := hP
  obtain ⟨R', L', T1, T2, T3⟩ := hT
  have l0 : 0 < q ^ p := by positivity
  have mp : min p (p + 1 + r - p) = p := by omega
  have long := H.long p (by omega)
  obtain ⟨s0, s1⟩ := H.short p (by omega)
  rw [mp] at long s1
  have key := hC.middle (decide (r = p)) d R L R' L' ⟨m₀ (h p) p, by have := p1.2 (h p) p; omega⟩ ⟨m₀ (!h p) p, by have := p1.2 (!h p) p; omega⟩ ⟨m (h p) p, by have := t1.2 (h p) p; omega⟩ ⟨m (!h p) p, by have := t1.2 (!h p) p; omega⟩ P1 T1
  obtain ⟨e, he, f, hf, A, hA, B, hB, ⟨c1, c2⟩, hs, hle⟩ := fanAboveHumpFar_middle hC h1 h2 (div_nonneg s0 l0.le) ((div_le_one l0).2 s1) key
  have mA := (List.mem_filter.1 hA).2
  have mB := (List.mem_filter.1 hB).2
  obtain ⟨A1, A2⟩ := fanAboveHumpWide_mids hA
  obtain ⟨B1, B2⟩ := fanAboveHumpWide_mids hB
  obtain ⟨n1, m1, n2, m2, X1, Y1, ih1⟩ := fanAboveHumpFar_half (s := fun k => fanAboveHumpOut p (σ (!fanAboveHumpOut p h k)) k / (fanAboveHumpFarStretch false q⁻¹ * (q ^ r / q ^ k))) (n₀ := fanAboveHumpOut p n₀) (m₀ := fun a => fanAboveHumpOut p (m₀ a)) (n := fanAboveHumpOut p n) (m := fun a => fanAboveHumpOut p (m a)) hC (inv_pos.2 q0) h1 h2 (H.out q0 (by omega)) (fun _ _ => rfl)
    ⟨fun k => p1.1 _, fun a k => p1.2 a _⟩ ⟨fun k => t1.1 _, fun a k => t1.2 a _⟩ r 0 _ _ _ (by omega) P2 T2 e he
  obtain ⟨n3, m3, n4, m4, X2, Y2, ih2⟩ : ∃ nx mx ny my, (fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) nx mx p 0 e.1.1 A.2.2 ∧ FanAboveHumpWideFew nx mx) ∧ (fanAboveHumpTail (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) ny my p 0 e.2.1.1 B.2.2 ∧ FanAboveHumpWideFew ny my) ∧
      fanAboveHumpWideDiff (fanAboveHumpCost (fanAboveHumpIn p w) (fun a => fanAboveHumpInSide p (v a)) (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) p 0) (fanAboveHumpCost (fanAboveHumpIn p w) (fun a => fanAboveHumpInSide p (v a)) (fanAboveHumpIn p n) (fun a => fanAboveHumpInSide p (m a)) p 0)
        (fanAboveHumpFarSum C true q⁻¹ (fun k => q ^ p / q ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (fanAboveHumpFarStretch true q⁻¹ * (q ^ p / q ^ k))) (fanAboveHumpInSide p h) (fanAboveHumpIn p n₀) (fun a => fanAboveHumpInSide p (m₀ a)) p 0)
        (fanAboveHumpFarSum C true q⁻¹ (fun k => q ^ p / q ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (fanAboveHumpFarStretch true q⁻¹ * (q ^ p / q ^ k))) (fanAboveHumpInSide p h) nx mx p 0)
        (fanAboveHumpFarSum C true q⁻¹ (fun k => q ^ p / q ^ k) (fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (fanAboveHumpFarStretch true q⁻¹ * (q ^ p / q ^ k))) (fanAboveHumpInSide p h) ny my p 0) ≤ (f.2.2 : ℝ) * (q ^ p / q ^ 0) := by
    obtain ⟨nx, mx, ny, my, X, Y, ih⟩ := fanAboveHumpFar_half (s := fun k => fanAboveHumpInSide p (σ (!fanAboveHumpInSide p h k)) k / (fanAboveHumpFarStretch true q⁻¹ * (q ^ p / q ^ k))) (n₀ := fanAboveHumpIn p n₀) (m₀ := fun a => fanAboveHumpInSide p (m₀ a)) (n := fanAboveHumpIn p n) (m := fun a => fanAboveHumpInSide p (m a)) hC (inv_pos.2 q0) h1 h2 (H.into q0 (by omega)) (fun _ _ => rfl)
      ⟨fun k => p1.1 _, fun a k => p1.2 a _⟩ ⟨fun k => t1.1 _, fun a k => t1.2 a _⟩ p 0 _ _ _ (by omega) P3 T3 f hf
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at X; rw [h2] at Y
      exact ⟨nx, mx, ny, my, X, Y, ih⟩
    · rw [h2] at X; rw [h1] at Y
      refine ⟨ny, my, nx, mx, Y, X, ?_⟩
      unfold fanAboveHumpWideDiff at ih ⊢
      linarith
  rw [c1] at mA; rw [c2] at mB
  obtain ⟨nx, mx, x1, x2, x3, x5, x4⟩ := fanAboveHumpFar_put (C := C) (q := q) (σ := σ) A1 A2 mA X1 X2
  obtain ⟨ny, my, y1, y2, y3, y5, y4⟩ := fanAboveHumpFar_put (C := C) (q := q) (σ := σ) B1 B2 mB Y1 Y2
  refine ⟨nx, mx, ny, my, _, _, ⟨x1, x2, x3, x5⟩, ⟨y1, y2, y3, y5⟩, ?_⟩
  rw [x4, y4]
  obtain ⟨g1, g2⟩ := H.side_ok (h p) p (by omega)
  obtain ⟨g3, g4⟩ := H.side_ok (!h p) p (by omega)
  rw [long] at g1 g2
  have G1 := fanAboveHumpFar_gain hC (p1.2 (h p) p) (t1.2 (h p) p) g1 l0.le g2
  have G2 := fanAboveHumpFar_gain hC (p1.2 (!h p) p) (t1.2 (!h p) p) g3 s0 g4
  have hle' := mul_le_mul_of_nonneg_right hle l0.le
  have e1 : σ (!h p) p = σ (!h p) p / q ^ p * q ^ p := (div_mul_cancel₀ _ l0.ne').symm
  have size : q ^ r / q ^ 0 = (if decide (r = p) = true then 1 else q⁻¹) * q ^ p := by
    rcases hr with rfl | rfl
    · simp
    · simp only [show (r = r + 1) = False by simp, decide_false, Bool.false_eq_true, ite_false, pow_zero, div_one]
      rw [pow_succ]; field_simp
  rw [size] at ih1
  rw [pow_zero, div_one] at ih2
  unfold fanAboveHumpWideDiff at ih1 ih2 ⊢
  simp only [fanAboveHumpTotal]
  rw [show fanAboveHumpFarTotal C q p r h σ n₀ m₀ = _ from rfl]
  unfold fanAboveHumpFarTotal
  rw [fanAboveHump_sides (h p) fun a => (m₀ a p : ℝ) * v a p, fanAboveHump_sides (h p) fun a => (m a p : ℝ) * v a p]
  generalize σ (!h p) p / q ^ p = s at *
  rw [e1] at G2
  linarith

end Whole

/-! ## Following the walk of least robust price -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {x y : ℕ} {b b' : Bool}

/-- **The plan** for data that pass the check: follow a walk of least robust price. -/
theorem fanAboveHumpFar_plan {C : FanAboveHumpFarData} (hC : FanAboveHumpFarOk C) {q : ℝ} (q0 : 0 < q) (h1 : (C.lo : ℝ) ≤ C.den * q⁻¹) (h2 : C.den * q⁻¹ ≤ (C.hi : ℝ)) {N : ℕ} (hN : 1 ≤ N) (H : RungsLadder G B N c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h3 : θ ≤ C.top / 10000) {h : ℕ → Bool}
    (hr : ∀ i ≤ N, rungsRung c lo i = q ^ min i (N - i)) (hl : ∀ j < N, rungsSide c lo (h j) j = q ^ min j (N - j)) (hs : ∀ j < N, rungsSide c lo (!h j) j ≤ q ^ min j (N - j)) (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (399 / 200) W := by
  obtain ⟨p, r, rfl, hpr⟩ : ∃ p r, N = p + 1 + r ∧ (r = p ∨ r + 1 = p) := ⟨N / 2, N - N / 2 - 1, by omega, by omega⟩
  have hlo' : ∀ u v, BranchLink G B u v → 0 ≤ lo s(u, v) := fun u v h => (hlo u v h).le
  obtain ⟨L₁, hL₁, -⟩ := fanAboveLast_walk H hx hy b b'
  obtain ⟨m₁, n₁, w1, w2, w3, -⟩ := fanAboveHump_use H hx hy hL₁
  obtain ⟨m₀, n₀, u₀, p1, least⟩ := fanAboveHumpWide_least (fanAboveHumpFarTotal C q p r h (rungsSide c lo)) ⟨m₁, n₁, w1, w2, w3⟩
  obtain ⟨l, hl1, hl2⟩ := u₀.tour H hx hy hne
  refine ⟨fun _ => l, fun _ _ => Or.inl rfl, fun _ => hl1, fun w hw Q hQ => ?_⟩
  obtain ⟨m, n, u, t1, t2, hT⟩ := fanAboveHump_use H hx hy hQ
  have hw0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := fun u v h => (hlo' u v h).trans (hw u v h).1
  obtain ⟨ok1, ok2⟩ := H.ok hlo hw
  have S : FanAboveHumpFarSizes (p + 1 + r) q (C.top / 10000) h (rungsRung c lo) (rungsRung c w) (rungsSide c lo) (rungsSide c w) :=
    ⟨hr, hl, fun j hj => ⟨(ok1 _ j hj).1.le, hs j hj⟩, fun i hi => ⟨(ok2 i hi).2.1, (ok2 i hi).2.2.trans (mul_le_mul_of_nonneg_right h3 (ok2 i hi).1.le)⟩, fun a j hj => ⟨(ok1 a j hj).2.1, (ok1 a j hj).2.2.trans (mul_le_mul_of_nonneg_right h3 (ok1 a j hj).1.le)⟩⟩
  have wP := u₀.whole u₀ (h p)
  rw [show ((m₀ (h p) p + m₀ (h p) p) % 2 == 1) = false by rw [show (m₀ (h p) p + m₀ (h p) p) % 2 = 0 by omega]; rfl] at wP
  obtain ⟨nx, mx, ny, my, dx, dy, ⟨x1, x2, x3, x4⟩, ⟨y1, y2, y3, y4⟩, key⟩ := fanAboveHumpFar_exchange hC q0 h1 h2 S hpr p1 ⟨t1, t2⟩ wP (u₀.whole u (h p))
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

/-- **The ranges of `q` and `ϑ`** that the seven tables cover. -/
def FanAboveHumpFarRange (q θ : ℝ) : Prop := 51 / 50 ≤ q ∧ (q ≤ 4 ∧ θ ≤ 17 / 8 ∨ q ≤ 7 ∧ θ ≤ 33 / 16 ∨ q ≤ 10 ∧ θ ≤ 101 / 50)

/-- **There is a table for each `q` and `ϑ` in these ranges.** -/
theorem fanAboveHumpFar_cover {q θ : ℝ} (h : FanAboveHumpFarRange q θ) : ∃ C, FanAboveHumpFarOk C ∧ (C.lo : ℝ) ≤ C.den * q⁻¹ ∧ C.den * q⁻¹ ≤ (C.hi : ℝ) ∧ θ ≤ C.top / 10000 := by
  obtain ⟨h0, h⟩ := h
  have q0 : 0 < q := by linarith
  have use : ∀ C, FanAboveHumpFarOk C → (C.lo : ℝ) * q ≤ C.den → (C.den : ℝ) ≤ C.hi * q → θ ≤ C.top / 10000 → ∃ C, FanAboveHumpFarOk C ∧ (C.lo : ℝ) ≤ C.den * q⁻¹ ∧ C.den * q⁻¹ ≤ (C.hi : ℝ) ∧ θ ≤ C.top / 10000 := fun C hC a b t =>
    ⟨C, hC, by rw [← div_eq_mul_inv, le_div_iff₀ q0]; exact a, by rw [← div_eq_mul_inv, div_le_iff₀ q0]; exact b, t⟩
  have t17 : q ≤ 4 → θ ≤ 17 / 8 → ∃ C, FanAboveHumpFarOk C ∧ (C.lo : ℝ) ≤ C.den * q⁻¹ ∧ C.den * q⁻¹ ≤ (C.hi : ℝ) ∧ θ ≤ C.top / 10000 := fun q4 t => by
    rcases le_total q (5 / 4) with b | b
    · exact use _ fanAboveHumpFar_ok1 (by norm_num [fanAboveHumpFarData1]; linarith) (by norm_num [fanAboveHumpFarData1]; linarith) (by norm_num [fanAboveHumpFarData1]; linarith)
    rcases le_total q (3 / 2) with c | c
    · exact use _ fanAboveHumpFar_ok2 (by norm_num [fanAboveHumpFarData2]; linarith) (by norm_num [fanAboveHumpFarData2]; linarith) (by norm_num [fanAboveHumpFarData2]; linarith)
    rcases le_total q (7 / 4) with d | d
    · exact use _ fanAboveHumpFar_ok3 (by norm_num [fanAboveHumpFarData3]; linarith) (by norm_num [fanAboveHumpFarData3]; linarith) (by norm_num [fanAboveHumpFarData3]; linarith)
    rcases le_total q 2 with e | e
    · exact use _ fanAboveHumpFar_ok4 (by norm_num [fanAboveHumpFarData4]; linarith) (by norm_num [fanAboveHumpFarData4]; linarith) (by norm_num [fanAboveHumpFarData4]; linarith)
    · exact use _ fanAboveHumpFar_ok5 (by norm_num [fanAboveHumpFarData5]; linarith) (by norm_num [fanAboveHumpFarData5]; linarith) (by norm_num [fanAboveHumpFarData5]; linarith)
  have t33 : q ≤ 7 → θ ≤ 33 / 16 → ∃ C, FanAboveHumpFarOk C ∧ (C.lo : ℝ) ≤ C.den * q⁻¹ ∧ C.den * q⁻¹ ≤ (C.hi : ℝ) ∧ θ ≤ C.top / 10000 := fun q7 t => by
    rcases le_total q 4 with a | a
    · exact t17 a (by linarith)
    · exact use _ fanAboveHumpFar_ok6 (by norm_num [fanAboveHumpFarData6]; linarith) (by norm_num [fanAboveHumpFarData6]; linarith) (by norm_num [fanAboveHumpFarData6]; linarith)
  rcases h with ⟨a, t⟩ | ⟨a, t⟩ | ⟨a, t⟩
  · exact t17 a t
  · exact t33 a t
  · rcases le_total q 7 with b | b
    · exact t33 b (by linarith)
    · exact use _ fanAboveHumpFar_ok7 (by norm_num [fanAboveHumpFarData7]; linarith) (by norm_num [fanAboveHumpFarData7]; linarith) (by norm_num [fanAboveHumpFarData7]; linarith)

/-- **Links and rungs `q ^ min(j, n - j)`, `s` and `t` any two different nodes**: one rule has ratio at most `399/200` for every real `q` with `51/50 ≤ q ≤ 4` and `ϑ ≤ 17/8`, or `q ≤ 7` and `ϑ ≤ 33/16`, or `q ≤ 10` and `ϑ ≤ 101/50` (`FanAboveHumpFarRange`), for every length `n ≥ 1`, every change of the short side and all shorter links. -/
theorem fanAboveHumpFar_ratio {n : ℕ} (hn : 1 ≤ n) {q θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ min j (n - j)) (h1 : 1 ≤ θ) (h2 : FanAboveHumpFarRange q θ) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else q ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then q ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (399 / 200)) J ∧ ratio (fanAboveLastRule (399 / 200)) J ≤ 399 / 200 := by
  have q0 : 0 < q := by linarith [h2.1]
  have p : ∀ j : ℕ, 0 < q ^ min j (n - j) := fun j => by positivity
  obtain ⟨C, hC, u1, u2, u3⟩ := fanAboveHumpFar_cover h2
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := fun i => q ^ min i (n - i)) (α := fun j => if f j then q ^ min j (n - j) else σ j) (β := fun j => if f j then σ j else q ^ min j (n - j)) p (fun j => by split_ifs; exacts [p j, (hσ j).1]) (fun j => by split_ifs; exacts [(hσ j).1, p j]) h1 hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  obtain ⟨W, hW⟩ := fanAboveHumpFar_plan (θ := I'.vartheta) (h := fun j => !f j) hC q0 u1 u2 hn H pos (by rw [hv]; exact u3) e1 (fun j hj => by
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

/-- **The same for `ϑ > 2`**: the ratio is at most `min(ϑ, 2) - 1/200`. -/
theorem fanAboveHumpFar_two {n : ℕ} (hn : 1 ≤ n) {q θ : ℝ} {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j ∧ σ j ≤ q ^ min j (n - j)) (h1 : 2 < θ) (h2 : FanAboveHumpFarRange q θ) (f : ℕ → Bool) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ j < n, rungsSide c I.lo true j = if f j then σ j else q ^ min j (n - j)) ∧ (∀ j < n, rungsSide c I.lo false j = if f j then q ^ min j (n - j) else σ j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (399 / 200)) J ∧ ratio (fanAboveLastRule (399 / 200)) J ≤ min θ 2 - 1 / 200 := by
  obtain ⟨I, c, a1, a2, a3, a4, a5, a6, a7, a8⟩ := fanAboveHumpFar_ratio hn hσ (by linarith) h2 f b b' hx hy hne
  refine ⟨I, c, a1, a2, a3, a4, a5, a6, a7, fun J hJ => ⟨(a8 J hJ).1, (a8 J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

end Rule

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpFar
