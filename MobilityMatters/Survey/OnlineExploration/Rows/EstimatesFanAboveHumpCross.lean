module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpAll
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)`: `s` and `t` opposite each other in the middle column (all even `n ≥ 4`), and `s`, `t` in different halves with one of them in a middle column (odd `n ≥ 5`), ratio `39/20` for all `ϑ ≤ 15/4`

Hub task #8017 (continues `EstimatesFanAboveHumpAll`, #7995), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (2) of the task is proved in full**: even `n ≥ 4`, `s` and `t` opposite each other in the middle column (Result 1).
**Item (1)** (`s` and `t` in different halves, all `n ≥ 4`) **is proved for a small part of the pairs only**: `n` odd, and `s` or `t` in one of the two middle columns (Result 2).  All other pairs of item (1) stay open, for even `n` all of them.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  All lower ends are equal to the sizes, upper ends are `ϑ` times the lower ends, `1 ≤ ϑ ≤ 15/4`, and `s ≠ t`.

1. `fanAboveHumpCross_middle`: even `n ≥ 4`, `s` and `t` the two nodes of column `n/2`: ratio at most `39/20`.  With `EstimatesFanAboveHumpAll` this gives all pairs in the same half, all `n ≥ 3` (`fanAboveHumpCross_half`).
2. `fanAboveHumpCross_odd`: odd `n ≥ 5`, `s` and `t` in different halves, `s` or `t` in column `(n - 1)/2` or `(n + 1)/2`, the other one anywhere in the other half: ratio at most `39/20`, by one walk that does not look at the weights.

For `2 < ϑ < 941/251` both bounds are `min(ϑ, 2) - 1/20`.  They hold for all `n` at once, not by a table for each `n`.

## The rules

*Result 1.*  Let `x = n/2`, `s = (b, x)`, `t = (!b, x)`.  Let `u` and `v` be the side links of gap `x` on the sides `b` and `!b`, `R` the rung `x` and `r` the rung `x + 1`.  At `s` the robot sees `u` and `R`.
* If `u ≤ 2 · 2 ^ x`, it goes over `u` and around the heavy end (the columns `x + 1, …, n`; gap `x` has twice the size of gap `x - 1`) to `(!b, x + 1)`.  There it has seen `u`, `v`, `R`, `r`, and it goes back to `s` over `v` and `R` or over `r` and `u`, whichever is cheaper.  Then it goes around the columns `x, …, 0` to `t`.
* If not, it goes around the columns `x, …, 0` to `t` first, over `v` and around the other end to `(b, x + 1)`, and from there to `t` over `u` and `R` or over `r` and `v`, whichever is cheaper.

*Result 2.*  `x = (n - 1)/2`, `s = (b, x)`, `t` in a column `y > x`: the walk of `EstimatesFanAboveHumpAll`: around column `0` to `(!b, x)`, one side link of each gap up to column `y` with each rung strictly between, around the last column, and the rung `y` if it is needed.  The other cases are this walk backwards, or the ladder read from its other end.

## Proof

The excess of a walk over a tour (walk minus `39/20` times tour) is counted link by link in units of `1/80` of the sizes, and a tour is read column by column with a state: the parity of its passages, and whether its part so far joins the two sides (`EstimatesFanAboveHumpAll`).

*Result 1.*  All four walks agree outside the links `u`, `v`, `R`, `r`.  So the bounds of `EstimatesFanAboveHumpAll` for the left loop (up to column `x - 1`) and for the right loop (from column `x + 1` on) serve all of them.
What is left are the passages of a tour of gap `x - 1`, rung `x`, gap `x` and rung `x + 1`: finitely many cases, the same for all `n`.  In each case one of the two ways to close the loop has no positive excess, for all weights (`fanAboveHumpCross_mid`, `decide +kernel`); the robot takes the cheaper way, so it pays no more than this one.
The threshold `2` enters through `fanAboveHumpCrossCut`: the first link is known to be in `[1, 2]` or in `[2, 15/4]` times the size.

*Result 2.*  As in `EstimatesFanAboveHumpAll`, with one more gap of full size in the middle.  With the old numbers the step over this gap fails if gap `j` has the size of column `j`; `fanAboveHumpCrossRight` and `fanAboveHumpCrossZig` have sharper numbers for this case.
The three inductions are stated again (`fanAboveHumpCross_left`, `…_right`, `…_zig`), because the old ones assume `n ≤ 2 x`, which fails here by one.

## By computation (no theorem rests on this)

Local Python, less than 3 CPU-minutes in total by estimate (the task allows 30): dynamic programs over tours, and the numbers of the bounds.
* Result 1: the worst ratio of the rule for `ϑ = 15/4` is about `1.58`, `1.55`, `1.54` for `n = 4`, `6`, `8`.  The fixed walk that makes both loops and crosses rung `n/2` has `2.33`, `2.09`, `2.00`, `1.96` for `n = 2`, `4`, `6`, `8`: so the tests are needed for small `n`.
* Result 2: the worst ratio of the walk for `ϑ = 15/4` is about `1.91` for `n = 5`, `7`, `9`, `11`.
* The rest of item (1): among the fixed walks with one or three passages of each gap between `s` and `t` (loops at both ends, `n = 4`, `5`, `6`, `8`, at most five gaps between `s` and `t`), the best ratio for `ϑ = 15/4` is `2` or more for most pairs, up to about `2.48`.  This is no lower bound for rules that look at the weights.

## Status

"Ladder" means `RungsLadder`; "passages" means `FanAboveHumpUse`; "plan" means `ModesPlan`; "near" means `FanAboveHumpAllNear`: weights between the size and `15/4` times the size; "different halves" means `2x < n < 2y` or `2y < n < 2x`.

| source | Lean | status |
|---|---|---|
| (none) excess of the first link, bounds for the right loop and the zigzag | `fanAboveHumpCrossCut`, `fanAboveHumpCrossRight`, `fanAboveHumpCrossZig` | DEFINED |
| (none) the finite steps | `fanAboveHumpCross_mid`, `…_odd_zig`, `…_odd_right`, `…_zig_step`, `…_zig_right`, `…_zig_last`, `…_right_step`, `…_right_last` | PROVED (finite checks by the kernel) |
| (none) left loop | `fanAboveHumpCross_left` | PROVED (hypotheses: passages, at most two of each link, `x ≤ y`, `x ≤ K`, `3 ≤ K`, the walk makes the left loop, `i + 1 < x`) |
| (none) right loop | `fanAboveHumpCross_right` | PROVED (hypotheses: passages, at most two of each link, `x ≤ y`, the walk makes the right loop, `y ≤ i < K ≤ 2i`) |
| (none) zigzag | `fanAboveHumpCross_zig` | PROVED (hypotheses: passages, at most two of each link, `x ≤ i < y ≤ K ≤ 2i`) |
| (none) odd length: the excess is at most `0` | `fanAboveHumpCross_total` | PROVED (hypotheses: passages, at most two of each link, `K = 2x + 1`, `2 ≤ x < y ≤ K`) |
| (none) the excess in weights | `fanAboveHumpCrossExcess` | DEFINED |
| (none) its steps, its value at the end | `fanAboveHumpCross_excess_succ`, `fanAboveHumpCross_excess_cost` | PROVED (no hypotheses) |
| (none) it is at most the excess in sizes | `fanAboveHumpCross_excess_le`, `fanAboveHumpCross_excess_zero` | PROVED (hypotheses: near, at most two passages of each link by both; for the second of the rungs only; for the first also `i + d ≤ K`) |
| (none) the first link | `fanAboveHumpCross_cut` | PROVED (hypotheses: at most two passages, weight in `[1, 2]` or `[2, 15/4]` times the size) |
| (none) the two loops, what the rule pays | `fanAboveHumpCrossLoops`, `fanAboveHumpCrossPay` | DEFINED |
| (none) price of the full round trip | `fanAboveHumpCross_ring` | PROVED (hypothesis: `0 < x < K`) |
| (none) **price of the rule against a tour** | `fanAboveHumpCross_price` | PROVED (hypotheses: near, passages, at most two of each link, `K = 2x`, `2 ≤ x`) |
| (none) the parts of the walk; the rule is online | `fanAboveHumpCross_legs`, `fanAboveHumpCross_rule` | PROVED (hypotheses: ladder, `x < K`) |
| (none) **plan, middle column** | `fanAboveHumpCross_plan_middle` | PROVED (hypotheses: ladder, weights `≥ 0` and near, `K = 2x`, `2 ≤ x`) |
| (none) plan, odd length, one end in the last column of the first half | `fanAboveHumpCross_plan_first` | PROVED (hypotheses: ladder, weights `≥ 0` and near, `K = 2x + 1`, `2 ≤ x < y ≤ K`) |
| (none) **plan, odd length** | `fanAboveHumpCross_plan_odd` | PROVED (hypotheses: ladder, weights `≥ 0` and near, `5 ≤ K` odd, `x, y ≤ K`, different halves, `x` or `y` a middle column) |
| (none) from plans to instances | `fanAboveHumpCross_ratio` | PROVED (CONDITIONAL: a plan with ratio `39/20` for each such ladder; also `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, two different nodes) |
| (none) **item (2)** | `fanAboveHumpCross_middle` | PROVED (hypotheses: `4 ≤ n = 2x`, `1 ≤ θ ≤ 15/4`) |
| (none) all pairs in the same half | `fanAboveHumpCross_half` | PROVED (hypotheses: `3 ≤ n`, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, same half, two different nodes) |
| (none) **a part of item (1)** | `fanAboveHumpCross_odd` | PROVED (hypotheses: `5 ≤ n` odd, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, different halves, `x` or `y` equal to `(n - 1)/2` or `(n + 1)/2`) |
| (none) the rest of item (1) | none | NOT STATED: no rule, no lower bound for `ϑ > 5997/1990` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Full-size links, even `n ≥ 4`, `s` and `t` in different halves** (one column `< n/2`, the other `> n/2`), `5997/1990 < ϑ < 941/251`: no rule and no lower bound, for no such pair.  The window `941/251 ≤ ϑ ≤ 15/4` of these pairs is not treated in this file either.
2. **Full-size links, odd `n ≥ 5`, `s` and `t` in different halves, neither of them in column `(n - 1)/2` or `(n + 1)/2`**, `5997/1990 < ϑ < 941/251`: no rule and no lower bound.  The window `941/251 ≤ ϑ ≤ 15/4` of these pairs is not treated in this file either.
3. **A lower bound for every rule** at some `ϑ < 941/251`.
4. **Side links shorter than the size** for `n ≥ 3`, below `1990/5997 ϑ` times the size, or at all for `ϑ > 5997/1990`; for `n = 2` the configuration left out in `EstimatesFanAboveHumpLong`; two short side links in the same gap; rungs with other lower ends than the sizes.
5. `ϑ > 15/4`.
6. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`).
7. The case `s = t`, and the ladder with one column (`n = 0`).
8. The constant `39/20` and the threshold `2` are not optimised.
9. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpCross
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShort
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEqual
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpAll

local notation "Py" => fanAboveHumpAllPay
local notation "Sz" => fanAboveHumpAllSize
local notation "Od" => fanAboveHumpAllOdd
local notation "Jn" => fanAboveHumpAllJoin
local notation "Fi" => fanAboveHumpAllFine
local notation "Up" => fanAboveHumpAllUp
local notation "Dn" => fanAboveHumpAllDown
local notation "Lf" => fanAboveHumpAllLeft
local notation "Rt" => fanAboveHumpAllRight
local notation "St" => fanAboveHumpAllState
local notation "Tu" => fanAboveHumpAllTurn

/-! ### The finite steps -/

/-- Excess of the first link in units of `1/80`, if its weight is between `1` and `2` times the size, or (`h`) between `2` and `15/4` times the size. -/
def fanAboveHumpCrossCut (h : Bool) (p k : ℕ) : ℤ := if 39 * k < 20 * p then (if h then 15 else 8) * (20 * p - 39 * k) else (if h then 8 else 4) * (20 * p - 39 * k)
/-- Bound for the future in the right loop, for each way to read the ladder. -/
def fanAboveHumpCrossRight : Bool → Bool → Bool → ℤ
  | true, o, J => fanAboveHumpAllRight o J
  | false, false, true => -48
  | false, false, false => -580
  | false, true, _ => -190
/-- Bound for the future in the zigzag, for each way to read the ladder. -/
def fanAboveHumpCrossZig : Bool → Bool → Bool → ℤ
  | true, o, J => fanAboveHumpAllZig o J
  | false, false, true => 212
  | false, false, false => -320
  | false, true, true => -86
  | false, true, false => -398

local notation "Rc" => fanAboveHumpCrossRight
local notation "Zc" => fanAboveHumpCrossZig

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 100000 in
/-- The middle column: one of the two ways to close the loop is good, whatever the tour does. -/
theorem fanAboveHumpCross_mid : ∀ h J : Bool, ∀ f < 3, ∀ g < 3, ∀ kR < 3, ∀ ku < 3, ∀ kv < 3, ∀ k < 3, f % 2 = g % 2 ∧ Fi J f g = true ∧ (f + kR + ku) % 2 = 1 ∧ (g + kR + kv) % 2 = 1 ∧ Fi (Jn J kR f g) ku kv = true →
    Lf (Od f) J + (Py 1 f + Py 1 g) + Rt (Od (ku + k)) (Jn (Jn J kR f g) k ku kv) + 2 * (fanAboveHumpCrossCut h 1 ku + Py 1 kv + Py 1 kR) + Py 0 k ≤ 0 ∨
    Lf (Od f) J + (Py 1 f + Py 1 g) + Rt (Od (ku + k)) (Jn (Jn J kR f g) k ku kv) + 2 * (fanAboveHumpCrossCut h (if h then 0 else 2) ku + Py (if h then 2 else 0) kv + Py 0 kR) + Py 1 k ≤ 0 := by decide +kernel
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 100000 in
/-- Odd length, the walk goes on in the zigzag behind the middle gap. -/
theorem fanAboveHumpCross_odd_zig : ∀ t J : Bool, ∀ f < 3, ∀ g < 3, ∀ kR < 3, ∀ ka < 3, ∀ kb < 3, ∀ k < 3, f % 2 = g % 2 ∧ Fi J f g = true ∧ (f + kR + ka) % 2 = 0 ∧ (g + kR + kb) % 2 = 1 ∧ Fi (Jn J kR f g) ka kb = true →
    Lf (Od f) J + (Py 1 f + Py 1 g) * (if t then 2 else 1) + 2 * Py 0 kR + 2 * (Py 1 ka + Py 0 kb) + 2 * Py 1 k + 2 * Zc t (Od (kb + k)) (Jn (Jn J kR f g) k ka kb) ≤ 0 := by decide +kernel
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 100000 in
/-- Odd length, `t` in the column behind the middle gap. -/
theorem fanAboveHumpCross_odd_right : ∀ t J : Bool, ∀ f < 3, ∀ g < 3, ∀ kR < 3, ∀ ka < 3, ∀ kb < 3, ∀ k < 3, ∀ e < 2, f % 2 = g % 2 ∧ Fi J f g = true ∧ (f + kR + ka) % 2 = 0 ∧ (g + kR + kb) % 2 = 1 ∧ Fi (Jn J kR f g) ka kb = true →
    Lf (Od f) J + (Py 1 f + Py 1 g) * (if t then 2 else 1) + 2 * Py 0 kR + 2 * (Py 1 ka + Py 0 kb) + 2 * Py e k + 2 * Rc t (Od (ka + k + e)) (Jn (Jn J kR f g) k ka kb) ≤ 0 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpCross_zig_step : ∀ J t : Bool, ∀ ka < 3, ∀ kb < 3, ∀ k < 3, (ka + kb) % 2 = 1 → Fi J ka kb = true →
    (Py 1 ka + Py 0 kb) * (if t then 1 else 2) + Py 1 k + Zc t (Od (kb + k)) (Jn J k ka kb) ≤ Zc t (Od ka) J * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpCross_zig_right : ∀ J t : Bool, ∀ ka < 3, ∀ kb < 3, ∀ k < 3, ∀ e < 2, (ka + kb) % 2 = 1 → Fi J ka kb = true →
    (Py 1 ka + Py 0 kb) * (if t then 1 else 2) + Py e k + Rc t (Od (ka + k + e)) (Jn J k ka kb) ≤ Zc t (Od ka) J * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpCross_zig_last : ∀ J t : Bool, ∀ ka < 3, ∀ kb < 3, ∀ k < 3, ∀ e < 2, (ka + kb) % 2 = 1 → Fi J ka kb = true → (ka + k + e) % 2 = 0 → Jn J k ka kb = true →
    (Py 1 ka + Py 0 kb) * (if t then 1 else 2) + Py (1 + e) k ≤ Zc t (Od ka) J * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpCross_right_step : ∀ J t : Bool, ∀ kf < 3, ∀ kt < 3, ∀ k < 3, kf % 2 = kt % 2 → Fi J kf kt = true →
    (Py 1 kf + Py 1 kt) * (if t then 1 else 2) + Py 0 k + Rc t (Od (kf + k)) (Jn J k kf kt) ≤ Rc t (Od kf) J * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpCross_right_last : ∀ J t : Bool, ∀ kf < 3, ∀ kt < 3, ∀ k < 3, kf % 2 = kt % 2 → Fi J kf kt = true → (kf + k) % 2 = 0 → Jn J k kf kt = true →
    (Py 1 kf + Py 1 kt) * (if t then 1 else 2) + Py 1 k ≤ Rc t (Od kf) J * 2 := by decide +kernel

/-! ### The loops and the zigzag -/

variable {K : ℕ} {s t : Bool × ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {b b' : Bool} {x y : ℕ} {p : Bool → ℕ → ℕ} {q : ℕ → ℕ}

/-- **The left loop**, for `x` in any column. -/
theorem fanAboveHumpCross_left (t : Bool) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : x ≤ y) (hx : x ≤ K) (hK3 : 3 ≤ K) (hp : ∀ a, ∀ j < x, p a j = 1) (q0 : q 0 = 1) (hq : ∀ i, 0 < i → i < x → q i = 0) :
    ∀ i, i + 1 < x → fanAboveHumpAllSum t K p m q n (i + 1) ≤ Lf (Od (m false (i + 1))) (St m n (i + 1)) * Sz K (i + 1)
  | 0, hi => by
    have g0 := fanAboveHumpAll_gap_par u 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g0
    have h0 := fanAboveHumpAll_par u false 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
    have e0 : (n 0 + m false 0) % 2 = 0 := by
      have h := Nat.even_iff.1 (u.even (false, 0))
      simp only [fanStatesDeg, Prod.mk.injEq, ite_true] at h
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
      omega
    have F := fanAboveHumpAll_fine u (show 0 < K by omega) false
    have k := fanAboveHumpAll_left_base t (n 0) (by have := n2 0; omega) (m false 0) (by have := m2 false 0; omega) (m true 0) (by have := m2 true 0; omega) (n 1) (by have := n2 1; omega) (by omega) (by omega) F
    rw [fanAboveHumpAll_sum_succ t K p m q n false 0, Bool.not_false, hp false 0 (by omega), hp true 0 (by omega), hq (0 + 1) (by omega) hi, fanAboveHumpAll_odd (show m false (0 + 1) % 2 = (m false 0 + n 1) % 2 by simp only [zero_add] at h0 ⊢; omega)]
    have s0 : Sz K 0 = 1 := by simp [fanAboveHumpAllSize]
    have s1 : Sz K (0 + 1) = 2 := by simp [fanAboveHumpAllSize, show min 1 (K - 1) = 1 by omega]
    have sg : fanAboveHumpAllGap t K 0 = if t then 2 else 1 := by cases t <;> simp [fanAboveHumpAllGap, s0] ; exact s1
    have z : fanAboveHumpAllSum t K p m q n 0 = Py 1 (n 0) := by simp [fanAboveHumpAllSum, q0, s0]
    rw [z, sg, s1]
    exact k
  | i + 1, hi => by
    have ih := fanAboveHumpCross_left t u n2 m2 hxy hx hK3 hp q0 hq i (by omega)
    generalize hj : i + 1 = j at *
    obtain ⟨v, v0, r, r3, z1, z2, z3, -, -⟩ := fanAboveHumpAll_sizes (show j < K by omega)
    have g0 := fanAboveHumpAll_gap_par u j
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g0
    have h0 := fanAboveHumpAll_par u false j
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpAll_left_step (St m n j) t (m false j) (by have := m2 false j; omega) (m true j) (by have := m2 true j; omega) (n (j + 1)) (by have := n2 (j + 1); omega) r r3 (by omega) (fanAboveHumpAll_fine u (by omega) false)) v0
    rw [fanAboveHumpAll_sum_succ t K p m q n false j, Bool.not_false, hp false j (by omega), hp true j (by omega), hq (j + 1) (by omega) hi, fanAboveHumpAll_odd (show m false (j + 1) % 2 = (m false j + n (j + 1)) % 2 by omega), fanAboveHumpAll_state_succ m n false j, Bool.not_false, z2, z3]
    rw [z1] at ih
    linear_combination k + ih

/-- **The right loop**, from a column in the second half on. -/
theorem fanAboveHumpCross_right (t : Bool) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : x ≤ y) (hp : ∀ a j, y ≤ j → j < K → p a j = 1) (hq : ∀ i, y < i → i < K → q i = 0) (qK : y < K → q K = 1) (a : Bool) :
    ∀ d i, i + d + 1 = K → y ≤ i → K ≤ 2 * i → fanAboveHumpAllSum t K p m q n K - fanAboveHumpAllSum t K p m q n i ≤ Rc t (Od (m a i)) (St m n i) * Sz K i := by
  intro d i hd hi hK
  obtain ⟨v, v0, r, r3, z1, z2, z3, z4, -⟩ := fanAboveHumpAll_sizes (show i < K by omega)
  obtain rfl := z4 (by omega)
  have g0 := fanAboveHumpAll_gap_par u i
  rw [ite_eq_left (by omega), ite_eq_left (by omega)] at g0
  have g1 : m a i % 2 = m (!a) i % 2 := by cases a <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have h0 := fanAboveHumpAll_par u a i
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
  have F := fanAboveHumpAll_fine u (show i < K by omega) a
  have S := fanAboveHumpAll_sum_succ t K p m q n a i
  rw [hp a i hi (by omega), hp _ i hi (by omega), z3, z2] at S
  have D2 : Dn 2 = 2 := rfl
  have U2 : Up 2 = 1 := rfl
  rw [D2] at z1 S
  rw [U2] at z2 S
  have ka := m2 a i
  have kb := m2 (!a) i
  have kn := n2 (i + 1)
  cases d with
  | zero =>
    obtain rfl : i + 1 = K := by omega
    have W := fanAboveHumpAll_whole u
    rw [fanAboveHumpAll_state_succ m n a i] at W
    have mK : m a (i + 1) = 0 := by
      by_contra h
      exact absurd (u.inside.1 a _ h) (lt_irrefl _)
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_right_last (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) g1 F (by omega) W) v0
    rw [S, z1, qK (by omega)]
    linear_combination k
  | succ d =>
    have ih := fanAboveHumpCross_right t u n2 m2 hxy hp hq qK a d (i + 1) (by omega) (by omega) (by omega)
    rw [hq (i + 1) (by omega) (by omega)] at S
    rw [fanAboveHumpAll_odd (show m a (i + 1) % 2 = (m a i + n (i + 1)) % 2 by omega), fanAboveHumpAll_state_succ m n a i, z2] at ih
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_right_step (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) g1 F) v0
    rw [z1]
    linear_combination k + ih + S

/-- **The zigzag**, from a column in the second half on. -/
theorem fanAboveHumpCross_zig (t : Bool) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) :
    ∀ d i, i + d + 1 = y → x ≤ i → K ≤ 2 * i → fanAboveHumpAllSum t K (fanAboveHumpAllSide K b x y) m (fanAboveHumpAllRung K b b' x y) n K - fanAboveHumpAllSum t K (fanAboveHumpAllSide K b x y) m (fanAboveHumpAllRung K b b' x y) n i ≤ Zc t (Od (m (Tu b x i) i)) (St m n i) * Sz K i := by
  intro d i hd hi hK
  have tu := fanAboveHumpAll_turn_succ b hi
  have po := fanAboveHumpAll_side_on (x := x) (y := y) b (show i < K by omega)
  have pf := fanAboveHumpAll_side_off (x := x) (y := y) b (show i < K by omega) hi (by omega)
  have me : i + 1 = y → fanAboveHumpAllMeet b b' x y = if Tu b x i = b' then 1 else 0 := fun h => by
    unfold fanAboveHumpAllMeet; rw [show y - 1 = i by omega]; simp only [eq_comm]
  generalize Tu b x i = a at *
  obtain ⟨v, v0, r, r3, z1, z2, z3, z4, -⟩ := fanAboveHumpAll_sizes (show i < K by omega)
  obtain rfl := z4 (by omega)
  have g0 := fanAboveHumpAll_gap_par u i
  rw [ite_eq_left (by omega), ite_eq_right (by omega)] at g0
  have g1 : (m a i + m (!a) i) % 2 = 1 := by cases a <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have F := fanAboveHumpAll_fine u (show i < K by omega) a
  have S := fanAboveHumpAll_sum_succ t K (fanAboveHumpAllSide K b x y) m (fanAboveHumpAllRung K b b' x y) n a i
  rw [po, pf, z3, z2] at S
  have D2 : Dn 2 = 2 := rfl
  have U2 : Up 2 = 1 := rfl
  rw [D2] at z1 S
  rw [U2] at z2 S
  have ka := m2 a i
  have kb := m2 (!a) i
  have kn := n2 (i + 1)
  cases d with
  | zero =>
    have hy' : i + 1 = y := by omega
    have h0 := fanAboveHumpAll_par u a i
    have me := me hy'
    obtain ⟨e, he⟩ : ∃ e, e = if a = b' then 1 else 0 := ⟨_, rfl⟩
    have e2 : e < 2 := by rw [he]; split_ifs <;> omega
    rw [ite_eq_right (by omega), show (if a = b' ∧ i + 1 = y then 1 else 0) = e by rw [he]; simp [hy']] at h0
    rw [← he] at me
    rcases Nat.lt_or_ge y K with h | h
    · have R := fanAboveHumpCross_right t u n2 m2 (by omega) (p := fanAboveHumpAllSide K b x y) (q := fanAboveHumpAllRung K b b' x y) (fun a j h1 h2 => fanAboveHumpAll_side_one b a h2 (Or.inr h1))
        (fun i h1 h2 => by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
        (fun h1 => by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]) a (K - y - 1) (i + 1) (by omega) (by omega) (by omega)
      rw [fanAboveHumpAll_odd (show m a (i + 1) % 2 = (m a i + n (i + 1) + e) % 2 by omega), fanAboveHumpAll_state_succ m n a i, z2] at R
      have q1 : fanAboveHumpAllRung K b b' x y (i + 1) = e := by
        unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hy', ite_eq_left h, me, zero_add]
      rw [q1] at S
      have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_zig_right (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) e e2 g1 F) v0
      rw [z1]
      linear_combination k + R + S
    · obtain rfl : y = K := by omega
      subst hy'
      have W := fanAboveHumpAll_whole u
      rw [fanAboveHumpAll_state_succ m n a i] at W
      have mK : m a (i + 1) = 0 := by
        by_contra h
        exact absurd (u.inside.1 a _ h) (lt_irrefl _)
      have q1 : fanAboveHumpAllRung (i + 1) b b' x (i + 1) (i + 1) = 1 + e := by
        unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), me]
      rw [q1] at S
      have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_zig_last (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) e e2 g1 F (by omega) W) v0
      rw [z1]
      linear_combination k + S
  | succ d =>
    have h0 := fanAboveHumpAll_par u (!a) i
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
    have ih := fanAboveHumpCross_zig t u n2 m2 hy d (i + 1) (by omega) (by omega) (by omega)
    have q1 : fanAboveHumpAllRung K b b' x y (i + 1) = 1 := by
      unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [q1] at S
    rw [tu, fanAboveHumpAll_odd (show m (!a) (i + 1) % 2 = (m (!a) i + n (i + 1)) % 2 by omega), fanAboveHumpAll_state_succ m n a i, z2] at ih
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_zig_step (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) g1 F) v0
    rw [z1]
    linear_combination k + ih + S

/-! ### Odd length, `s` in the last column of the first half -/

/-- **The excess of the walk is not positive** for `K = 2 x + 1`. -/
theorem fanAboveHumpCross_total (t : Bool) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : x < y) (hy : y ≤ K) (hK : K = 2 * x + 1) (hx : 2 ≤ x) :
    fanAboveHumpAllSum t K (fanAboveHumpAllSide K b x y) m (fanAboveHumpAllRung K b b' x y) n K ≤ 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 + 1 := ⟨x - 2, by omega⟩
  have q0 : ∀ j, 0 < j → j ≤ i + 1 + 1 → fanAboveHumpAllRung K b b' (i + 1 + 1) y j = 0 := fun j h1 h2 => by
    unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_left h2]
  have L := fanAboveHumpCross_left t u n2 m2 hxy.le (by omega) (by omega) (p := fanAboveHumpAllSide K b (i + 1 + 1) y) (fun a j hj => fanAboveHumpAll_side_one b a (by omega) (Or.inl hj)) rfl (fun j h1 h2 => q0 j h1 h2.le) i (by omega)
  have po : ∀ a, fanAboveHumpAllSide K b (i + 1 + 1) y a (i + 1) = 1 := fun a => fanAboveHumpAll_side_one b a (by omega) (Or.inl (by omega))
  have tu : Tu b (i + 1 + 1) (i + 1 + 1) = !b := by simp [fanAboveHumpAllTurn]
  have tu' : Tu b (i + 1 + 1) (i + 1 + 1 + 1) = b := by rw [fanAboveHumpAll_turn_succ b le_rfl, tu, Bool.not_not]
  have pa := fanAboveHumpAll_side_on (x := i + 1 + 1) (y := y) b (show i + 1 + 1 < K by omega)
  have pb := fanAboveHumpAll_side_off (x := i + 1 + 1) (y := y) b (show i + 1 + 1 < K by omega) le_rfl hxy
  rw [tu] at pa pb
  have z1 : Sz K (i + 1) = 2 ^ (i + 1) := by simp [fanAboveHumpAllSize, show min (i + 1) (K - (i + 1)) = i + 1 by omega]
  have z2 : Sz K (i + 1 + 1) = 2 * 2 ^ (i + 1) := by simp only [fanAboveHumpAllSize, show min (i + 1 + 1) (K - (i + 1 + 1)) = i + 1 + 1 by omega]; ring
  have z3 : Sz K (i + 1 + 1 + 1) = 2 * 2 ^ (i + 1) := by simp only [fanAboveHumpAllSize, show min (i + 1 + 1 + 1) (K - (i + 1 + 1 + 1)) = i + 1 + 1 by omega]; ring
  have g1 : fanAboveHumpAllGap t K (i + 1) = (if t then 2 else 1) * 2 ^ (i + 1) := by cases t <;> simp [fanAboveHumpAllGap, z1, z2]
  have g2 : fanAboveHumpAllGap t K (i + 1 + 1) = 2 * 2 ^ (i + 1) := by cases t <;> simp [fanAboveHumpAllGap, z2, z3]
  have v0 : (0 : ℤ) ≤ 2 ^ (i + 1) := by positivity
  have h1 := fanAboveHumpAll_gap_par u (i + 1)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1
  have h2 := fanAboveHumpAll_par u (!b) (i + 1)
  rw [ite_eq_right (by simp), ite_eq_right (by omega)] at h2
  have h3 := fanAboveHumpAll_par u b (i + 1)
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)] at h3
  have e1 : m (!b) (i + 1) % 2 = m b (i + 1) % 2 := by cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have e2 : m false (i + 1) % 2 = m (!b) (i + 1) % 2 := by
    cases b <;> simp only [Bool.not_false, Bool.not_true]
    omega
  have F1 := fanAboveHumpAll_fine u (show i + 1 < K by omega) (!b)
  have F2 := fanAboveHumpAll_fine u (show i + 1 + 1 < K by omega) (!b)
  have T1 := fanAboveHumpAll_state_succ m n (!b) (i + 1)
  have T2 := fanAboveHumpAll_state_succ m n (!b) (i + 1 + 1)
  have S1 := fanAboveHumpAll_sum_succ t K (fanAboveHumpAllSide K b (i + 1 + 1) y) m (fanAboveHumpAllRung K b b' (i + 1 + 1) y) n (!b) (i + 1)
  have S2 := fanAboveHumpAll_sum_succ t K (fanAboveHumpAllSide K b (i + 1 + 1) y) m (fanAboveHumpAllRung K b b' (i + 1 + 1) y) n (!b) (i + 1 + 1)
  rw [po, po, q0 (i + 1 + 1) (by omega) le_rfl, g1, z2] at S1
  rw [pa, pb, g2, z3] at S2
  rw [fanAboveHumpAll_odd e2, z1] at L
  rw [Bool.not_not] at F1 F2 T1 T2 S1 S2
  rw [T1] at F2 T2
  have a1 := m2 (!b) (i + 1)
  have a2 := m2 b (i + 1)
  have a3 := m2 (!b) (i + 1 + 1)
  have a4 := m2 b (i + 1 + 1)
  have a5 := n2 (i + 1 + 1)
  have a6 := n2 (i + 1 + 1 + 1)
  rcases Nat.lt_or_ge (i + 1 + 1 + 1) y with h | h
  · have q1 : fanAboveHumpAllRung K b b' (i + 1 + 1) y (i + 1 + 1 + 1) = 1 := by
      unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    have h4 := fanAboveHumpAll_par u b (i + 1 + 1)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h4
    have Z := fanAboveHumpCross_zig t u n2 m2 hy (y - (i + 1 + 1 + 1) - 1) (i + 1 + 1 + 1) (by omega) (by omega) (by omega)
    rw [tu', fanAboveHumpAll_odd (show m b (i + 1 + 1 + 1) % 2 = (m b (i + 1 + 1) + n (i + 1 + 1 + 1)) % 2 by omega), T2, z3] at Z
    rw [q1] at S2
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_odd_zig t (St m n (i + 1)) (m (!b) (i + 1)) (by omega) (m b (i + 1)) (by omega) (n (i + 1 + 1)) (by omega) (m (!b) (i + 1 + 1)) (by omega) (m b (i + 1 + 1)) (by omega) (n (i + 1 + 1 + 1)) (by omega) ⟨e1, F1, by omega, by omega, F2⟩) v0
    linear_combination k + L + S1 + S2 + Z
  · obtain rfl : y = i + 1 + 1 + 1 := by omega
    obtain ⟨e, he⟩ : ∃ e, e = if (!b) = b' then 1 else 0 := ⟨_, rfl⟩
    have e3 : e < 2 := by rw [he]; split_ifs <;> omega
    have me : fanAboveHumpAllMeet b b' (i + 1 + 1) (i + 1 + 1 + 1) = e := by
      unfold fanAboveHumpAllMeet; rw [show i + 1 + 1 + 1 - 1 = i + 1 + 1 by omega, tu, he]; simp only [eq_comm]
    have q1 : fanAboveHumpAllRung K b b' (i + 1 + 1) (i + 1 + 1 + 1) (i + 1 + 1 + 1) = e := by
      unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), me, zero_add]
    have h4 := fanAboveHumpAll_par u (!b) (i + 1 + 1)
    rw [ite_eq_right (by omega), show (if (!b) = b' ∧ i + 1 + 1 + 1 = i + 1 + 1 + 1 then 1 else 0) = e by rw [he]; simp only [and_true]] at h4
    have R := fanAboveHumpCross_right t u n2 m2 (by omega) (p := fanAboveHumpAllSide K b (i + 1 + 1) (i + 1 + 1 + 1)) (q := fanAboveHumpAllRung K b b' (i + 1 + 1) (i + 1 + 1 + 1)) (fun a j h1 h2 => fanAboveHumpAll_side_one b a h2 (Or.inr h1))
      (fun i h1 h2 => by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
      (fun h1 => by unfold fanAboveHumpAllRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]) (!b) (K - (i + 1 + 1 + 1) - 1) (i + 1 + 1 + 1) (by omega) le_rfl (by omega)
    rw [fanAboveHumpAll_odd (show m (!b) (i + 1 + 1 + 1) % 2 = (m (!b) (i + 1 + 1) + n (i + 1 + 1 + 1) + e) % 2 by omega), T2, z3] at R
    rw [q1] at S2
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_odd_right t (St m n (i + 1)) (m (!b) (i + 1)) (by omega) (m b (i + 1)) (by omega) (n (i + 1 + 1)) (by omega) (m (!b) (i + 1 + 1)) (by omega) (m b (i + 1 + 1)) (by omega) (n (i + 1 + 1 + 1)) (by omega) e e3 ⟨e1, F1, by omega, by omega, F2⟩) v0
    linear_combination k + L + S1 + S2 + R

/-! ### Even length, `s` and `t` in the middle column -/

variable {V : Type} {c : Bool → ℕ → V} {w : Sym2 V → ℝ}

/-- The excess in weights: the walk `(p, q)` minus `39/20` times the tour `(m, n)`, up to column `i`. -/
noncomputable def fanAboveHumpCrossExcess (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (p m : Bool → ℕ → ℕ) (q n : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, (((p false j : ℝ) - 39 / 20 * m false j) * rungsSide c w false j + ((p true j : ℝ) - 39 / 20 * m true j) * rungsSide c w true j) + ∑ j ∈ Finset.range (i + 1), ((q j : ℝ) - 39 / 20 * n j) * rungsRung c w j

theorem fanAboveHumpCross_excess_succ (p m : Bool → ℕ → ℕ) (q n : ℕ → ℕ) (a : Bool) (i : ℕ) : fanAboveHumpCrossExcess c w p m q n (i + 1) =
    fanAboveHumpCrossExcess c w p m q n i + (((p a i : ℝ) - 39 / 20 * m a i) * rungsSide c w a i + ((p (!a) i : ℝ) - 39 / 20 * m (!a) i) * rungsSide c w (!a) i) + ((q (i + 1) : ℝ) - 39 / 20 * n (i + 1)) * rungsRung c w (i + 1) := by
  unfold fanAboveHumpCrossExcess
  rw [Finset.sum_range_succ _ i, Finset.sum_range_succ _ (i + 1)]
  cases a <;> simp only [Bool.not_false, Bool.not_true] <;> ring

theorem fanAboveHumpCross_excess_cost (p m : Bool → ℕ → ℕ) (q n : ℕ → ℕ) : fanAboveHumpCrossExcess c w p m q n K = fanStatesCost K c w p q - 39 / 20 * fanStatesCost K c w m n := by
  unfold fanAboveHumpCrossExcess fanStatesCost
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_) <;> ring

/-- The excess in weights of a part of the ladder is at most that in sizes. -/
theorem fanAboveHumpCross_excess_le {t : Bool} (h : FanAboveHumpAllNear t K c w) (p2 : ∀ a j, p a j ≤ 2) (q2 : ∀ i, q i ≤ 2) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) {i : ℕ} : ∀ d, i + d ≤ K →
    fanAboveHumpCrossExcess c w p m q n (i + d) - fanAboveHumpCrossExcess c w p m q n i ≤ ((fanAboveHumpAllSum t K p m q n (i + d) - fanAboveHumpAllSum t K p m q n i : ℤ) : ℝ) / 80
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := fanAboveHumpCross_excess_le h p2 q2 n2 m2 (i := i) d (by omega)
    have x1 := fanAboveHumpAll_link (p2 false (i + d)) (m2 false (i + d)) (h.2 false (i + d) (by omega)).1 (h.2 false (i + d) (by omega)).2
    have x2 := fanAboveHumpAll_link (p2 true (i + d)) (m2 true (i + d)) (h.2 true (i + d) (by omega)).1 (h.2 true (i + d) (by omega)).2
    have x3 := fanAboveHumpAll_link (q2 (i + d + 1)) (n2 (i + d + 1)) (h.1 (i + d + 1) (by omega)).1 (h.1 (i + d + 1) (by omega)).2
    rw [← add_assoc, fanAboveHumpCross_excess_succ p m q n false, fanAboveHumpAll_sum_succ t K p m q n false, Bool.not_false]
    push_cast at ih x1 x2 x3 ⊢
    linear_combination ih + x1 + x2 + x3

theorem fanAboveHumpCross_excess_zero {t : Bool} (h : FanAboveHumpAllNear t K c w) (q2 : ∀ i, q i ≤ 2) (n2 : ∀ i, n i ≤ 2) :
    fanAboveHumpCrossExcess c w p m q n 0 ≤ ((fanAboveHumpAllSum t K p m q n 0 : ℤ) : ℝ) / 80 := by
  have x3 := fanAboveHumpAll_link (q2 0) (n2 0) (h.1 0 (by omega)).1 (h.1 0 (by omega)).2
  simp only [fanAboveHumpCrossExcess, fanAboveHumpAllSum, Finset.range_zero, Finset.sum_empty, Finset.sum_range_one, zero_add]
  linear_combination x3

/-- What the first link adds, if its weight is on one side of `2` times the size. -/
theorem fanAboveHumpCross_cut {S : ℤ} {w : ℝ} {p k : ℕ} (hp : p ≤ 2) (hk : k ≤ 2) (h : Bool) (h1 : ((if h then 2 else 1 : ℤ) : ℝ) * S ≤ w) (h2 : w ≤ (if h then 15 / 4 else 2) * S) : (p : ℝ) * w - 39 / 20 * (k * w) ≤ ((fanAboveHumpCrossCut h p k * S : ℤ) : ℝ) / 80 := by
  cases h <;> interval_cases p <;> interval_cases k <;> norm_num [fanAboveHumpCrossCut] at h1 h2 ⊢ <;> linarith

/-- The price of the two loops without the middle: around the light end up to column `x`, and around the heavy end from column `x + 1` on. -/
noncomputable def fanAboveHumpCrossLoops (K x : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℝ :=
  fanAboveHumpTwoBefore (rungsRung c w) (rungsSide c w) x + fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (x + 1)

/-- The price of the full round trip with the rung `x`. -/
theorem fanAboveHumpCross_ring (hx : 0 < x) (hK : x < K) (b : Bool) :
    fanStatesCost K c w (fanAboveHumpAllSide K b x x) (fanAboveHumpAllRing K x) = fanAboveHumpCrossLoops K x c w + (rungsSide c w b x + rungsSide c w (!b) x) + rungsRung c w x := by
  have a1 : ∑ j ∈ Finset.range K, ((fanAboveHumpAllSide K b x x false j : ℝ) * rungsSide c w false j + (fanAboveHumpAllSide K b x x true j : ℝ) * rungsSide c w true j) = ∑ j ∈ Finset.range K, (rungsSide c w false j + rungsSide c w true j) :=
    Finset.sum_congr rfl fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [fanAboveHumpAll_side_one b _ hj (by omega), fanAboveHumpAll_side_one b _ hj (by omega)]; push_cast; ring
  have a2 : ∑ i ∈ Finset.range (K + 1), (fanAboveHumpAllRing K x i : ℝ) * rungsRung c w i = rungsRung c w 0 + rungsRung c w x + rungsRung c w K := by
    have e : ∀ i, (fanAboveHumpAllRing K x i : ℝ) * rungsRung c w i = (if i = 0 then rungsRung c w i else 0) + (if i = x then rungsRung c w i else 0) + if i = K then rungsRung c w i else 0 := fun i => by
      unfold fanAboveHumpAllRing
      by_cases h1 : i = 0
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; ring
      · by_cases h2 : i = x
        · rw [ite_eq_left (Or.inr ⟨hK, Or.inl h2⟩), ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega)]; push_cast; ring
        · by_cases h3 : i = K
          · rw [ite_eq_left (Or.inr ⟨hK, Or.inr h3⟩), ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; push_cast; ring
          · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 (by omega))]
  have a3 : ∑ j ∈ Finset.range K, (rungsSide c w false j + rungsSide c w true j) = ∑ j ∈ Finset.range x, (rungsSide c w false j + rungsSide c w true j) + (rungsSide c w false x + rungsSide c w true x) + ∑ j ∈ Finset.Ico (x + 1) K, (rungsSide c w false j + rungsSide c w true j) := by
    rw [← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ (by omega)]
  unfold fanStatesCost fanAboveHumpCrossLoops fanAboveHumpTwoBefore fanAboveHumpTwoBehind
  rw [a1, a2, a3]
  cases b <;> simp only [Bool.not_false, Bool.not_true] <;> ring

/-- **The price of the rule against a tour**: `s` and `t` opposite each other in the middle column `x`, `K = 2 x`. -/
theorem fanAboveHumpCross_price (H : FanAboveHumpAllNear false K c w) (u : FanAboveHumpUse K (b, x) (!b, x) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * x) (hx : 2 ≤ x) :
    (rungsSide c w b x ≤ 2 * 2 ^ x → fanAboveHumpCrossLoops K x c w + rungsSide c w b x + min (rungsSide c w (!b) x + rungsRung c w x) (rungsRung c w (x + 1) + rungsSide c w b x) ≤ 39 / 20 * fanStatesCost K c w m n) ∧
      (2 * 2 ^ x ≤ rungsSide c w b x → fanAboveHumpCrossLoops K x c w + rungsSide c w (!b) x + min (rungsSide c w b x + rungsRung c w x) (rungsRung c w (x + 1) + rungsSide c w (!b) x) ≤ 39 / 20 * fanStatesCost K c w m n) := by
  have C := fanAboveHumpCross_ring (c := c) (w := w) (K := K) (show 0 < x by omega) (by omega) b
  obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 + 1 := ⟨x - 2, by omega⟩
  have side : ∀ a, ∀ j < K, fanAboveHumpAllSide K b (i + 1 + 1) (i + 1 + 1) a j = 1 := fun a j hj => fanAboveHumpAll_side_one b a hj (by omega)
  have r0 : ∀ j, 0 < j → j ≠ i + 1 + 1 → j ≠ K → fanAboveHumpAllRing K (i + 1 + 1) j = 0 := fun j h1 h2 h3 => by unfold fanAboveHumpAllRing; rw [ite_eq_right (by omega)]
  have r1 : fanAboveHumpAllRing K (i + 1 + 1) (i + 1 + 1) = 1 := by unfold fanAboveHumpAllRing; rw [ite_eq_left (by omega)]
  have rK : fanAboveHumpAllRing K (i + 1 + 1) K = 1 := by unfold fanAboveHumpAllRing; rw [ite_eq_left (by omega)]
  have L := fanAboveHumpAll_left false u n2 m2 le_rfl (by omega) (by omega) (by omega) (fun a j hj => side a j (by omega)) (q := fanAboveHumpAllRing K (i + 1 + 1)) rfl (fun j h1 h2 => r0 j h1 (by omega) (by omega)) i (by omega)
  have R := fanAboveHumpAll_right false u n2 m2 le_rfl (by omega) (p := fanAboveHumpAllSide K b (i + 1 + 1) (i + 1 + 1)) (q := fanAboveHumpAllRing K (i + 1 + 1)) (fun a i _ h2 => side a i h2)
    (fun j h1 h2 => r0 j (by omega) (by omega) (by omega)) (fun _ => rK) b (K - (i + 1 + 1 + 1) - 1) (i + 1 + 1 + 1) (by omega) (by omega)
  have z1 : Sz K (i + 1) = 2 ^ (i + 1) := by simp [fanAboveHumpAllSize, show min (i + 1) (K - (i + 1)) = i + 1 by omega]
  have z2 : Sz K (i + 1 + 1) = 2 * 2 ^ (i + 1) := by simp only [fanAboveHumpAllSize, show min (i + 1 + 1) (K - (i + 1 + 1)) = i + 1 + 1 by omega]; ring
  have z3 : Sz K (i + 1 + 1 + 1) = 2 ^ (i + 1) := by simp only [fanAboveHumpAllSize, show min (i + 1 + 1 + 1) (K - (i + 1 + 1 + 1)) = i + 1 by omega]
  have g1 : fanAboveHumpAllGap false K (i + 1) = 2 ^ (i + 1) := z1
  have g2 : fanAboveHumpAllGap false K (i + 1 + 1) = 2 * 2 ^ (i + 1) := z2
  have v0 : (0 : ℤ) ≤ 2 ^ (i + 1) := by positivity
  have h1 := fanAboveHumpAll_gap_par u (i + 1)
  rw [ite_eq_right (by omega)] at h1
  have h2 := fanAboveHumpAll_par u b (i + 1)
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by simp)] at h2
  have h3 := fanAboveHumpAll_par u (!b) (i + 1)
  rw [ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩] at h3
  have h4 := fanAboveHumpAll_par u b (i + 1 + 1)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h4
  have e1 : m b (i + 1) % 2 = m (!b) (i + 1) % 2 := by cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have e2 : m false (i + 1) % 2 = m b (i + 1) % 2 := by
    cases b <;> simp only [Bool.not_false, Bool.not_true] at *
    omega
  have F1 := fanAboveHumpAll_fine u (show i + 1 < K by omega) b
  have F2 := fanAboveHumpAll_fine u (show i + 1 + 1 < K by omega) b
  have T1 := fanAboveHumpAll_state_succ m n b (i + 1)
  have T2 := fanAboveHumpAll_state_succ m n b (i + 1 + 1)
  rw [T1] at F2 T2
  rw [fanAboveHumpAll_odd e2, z1] at L
  rw [fanAboveHumpAll_odd (show m b (i + 1 + 1 + 1) % 2 = (m b (i + 1 + 1) + n (i + 1 + 1 + 1)) % 2 by omega), T2, z3] at R
  have S1 := fanAboveHumpCross_excess_succ (c := c) (w := w) (fanAboveHumpAllSide K b (i + 1 + 1) (i + 1 + 1)) m (fanAboveHumpAllRing K (i + 1 + 1)) n b (i + 1)
  have S2 := fanAboveHumpCross_excess_succ (c := c) (w := w) (fanAboveHumpAllSide K b (i + 1 + 1) (i + 1 + 1)) m (fanAboveHumpAllRing K (i + 1 + 1)) n b (i + 1 + 1)
  rw [side _ _ (by omega), side _ _ (by omega), r1] at S1
  rw [side _ _ (by omega), side _ _ (by omega), r0 (i + 1 + 1 + 1) (by omega) (by omega) (by omega)] at S2
  have E0 := fanAboveHumpCross_excess_zero (p := fanAboveHumpAllSide K b (i + 1 + 1) (i + 1 + 1)) (m := m) H fanAboveHumpAll_ring_two n2 (q := fanAboveHumpAllRing K (i + 1 + 1))
  have E1 := fanAboveHumpCross_excess_le (i := 0) H fanAboveHumpAll_side_two fanAboveHumpAll_ring_two n2 m2 (p := fanAboveHumpAllSide K b (i + 1 + 1) (i + 1 + 1)) (q := fanAboveHumpAllRing K (i + 1 + 1)) (i + 1) (by omega)
  have E2 := fanAboveHumpCross_excess_le (i := i + 1 + 1 + 1) H fanAboveHumpAll_side_two fanAboveHumpAll_ring_two n2 m2 (p := fanAboveHumpAllSide K b (i + 1 + 1) (i + 1 + 1)) (q := fanAboveHumpAllRing K (i + 1 + 1)) (K - (i + 1 + 1 + 1)) (by omega)
  rw [show i + 1 + 1 + 1 + (K - (i + 1 + 1 + 1)) = K by omega, fanAboveHumpCross_excess_cost, C] at E2
  rw [Nat.zero_add] at E1
  have a1 := m2 b (i + 1)
  have a2 := m2 (!b) (i + 1)
  have a3 := m2 b (i + 1 + 1)
  have a4 := m2 (!b) (i + 1 + 1)
  have a5 := n2 (i + 1 + 1)
  have a6 := n2 (i + 1 + 1 + 1)
  have l1 := fanAboveHumpAll_link (p := 1) (by omega) a1 (H.2 b (i + 1) (by omega)).1 (H.2 b (i + 1) (by omega)).2
  have l2 := fanAboveHumpAll_link (p := 1) (by omega) a2 (H.2 (!b) (i + 1) (by omega)).1 (H.2 (!b) (i + 1) (by omega)).2
  have lv := fun {p : ℕ} (hp : p ≤ 2) => fanAboveHumpAll_link hp a4 (H.2 (!b) (i + 1 + 1) (by omega)).1 (H.2 (!b) (i + 1 + 1) (by omega)).2
  have lR := fun {p : ℕ} (hp : p ≤ 2) => fanAboveHumpAll_link hp a5 (H.1 (i + 1 + 1) (by omega)).1 (H.1 (i + 1 + 1) (by omega)).2
  have lr := fun {p : ℕ} (hp : p ≤ 2) => fanAboveHumpAll_link hp a6 (H.1 (i + 1 + 1 + 1) (by omega)).1 (H.1 (i + 1 + 1 + 1) (by omega)).2
  have Hu := H.2 b (i + 1 + 1) (by omega)
  have mid := fun h => fanAboveHumpCross_mid h (St m n (i + 1)) (m b (i + 1)) (by omega) (m (!b) (i + 1)) (by omega) (n (i + 1 + 1)) (by omega) (m b (i + 1 + 1)) (by omega) (m (!b) (i + 1 + 1)) (by omega) (n (i + 1 + 1 + 1)) (by omega) ⟨e1, F1, by omega, by omega, F2⟩
  rw [g1] at l1 l2
  rw [g2] at lv Hu
  rw [z2] at lR
  rw [z3] at lr
  have L' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 L
  have R' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 R
  have pw : (2 : ℝ) ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by ring
  rw [pw]
  constructor
  · intro hu
    have lu := fun {p : ℕ} (hp : p ≤ 2) => fanAboveHumpCross_cut hp a3 false (S := 2 * 2 ^ (i + 1)) (w := rungsSide c w b (i + 1 + 1)) (by simpa using Hu.1) (by push_cast; simpa using hu)
    rcases mid false with k | k
    · refine (add_le_add_right (min_le_left _ _) _).trans ?_
      have k' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 (mul_nonpos_of_nonpos_of_nonneg k v0)
      have q1 := lu (p := 1) (by omega)
      have q2 := lv (p := 1) (by omega)
      have q3 := lR (p := 1) (by omega)
      have q4 := lr (p := 0) (by omega)
      push_cast at L' R' k' q1 q2 q3 q4 l1 l2 E0 E1 E2 S1 S2 ⊢
      linear_combination E0 + E1 + E2 + S1 + S2 + l1 + l2 + q1 + q2 + q3 + q4 + (L' + R' + k') / 80
    · refine (add_le_add_right (min_le_right _ _) _).trans ?_
      have k' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 (mul_nonpos_of_nonpos_of_nonneg k v0)
      have q1 := lu (p := 2) (by omega)
      have q2 := lv (p := 0) (by omega)
      have q3 := lR (p := 0) (by omega)
      have q4 := lr (p := 1) (by omega)
      simp only [Bool.false_eq_true, ite_false] at k'
      push_cast at L' R' k' q1 q2 q3 q4 l1 l2 E0 E1 E2 S1 S2 ⊢
      linear_combination E0 + E1 + E2 + S1 + S2 + l1 + l2 + q1 + q2 + q3 + q4 + (L' + R' + k') / 80
  · intro hu
    have lu := fun {p : ℕ} (hp : p ≤ 2) => fanAboveHumpCross_cut hp a3 true (S := 2 * 2 ^ (i + 1)) (w := rungsSide c w b (i + 1 + 1)) (by push_cast; simpa using hu) (by simpa using Hu.2)
    rcases mid true with k | k
    · refine (add_le_add_right (min_le_left _ _) _).trans ?_
      have k' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 (mul_nonpos_of_nonpos_of_nonneg k v0)
      have q1 := lu (p := 1) (by omega)
      have q2 := lv (p := 1) (by omega)
      have q3 := lR (p := 1) (by omega)
      have q4 := lr (p := 0) (by omega)
      push_cast at L' R' k' q1 q2 q3 q4 l1 l2 E0 E1 E2 S1 S2 ⊢
      linear_combination E0 + E1 + E2 + S1 + S2 + l1 + l2 + q1 + q2 + q3 + q4 + (L' + R' + k') / 80
    · refine (add_le_add_right (min_le_right _ _) _).trans ?_
      have k' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 (mul_nonpos_of_nonpos_of_nonneg k v0)
      have q1 := lu (p := 0) (by omega)
      have q2 := lv (p := 2) (by omega)
      have q3 := lR (p := 0) (by omega)
      have q4 := lr (p := 1) (by omega)
      simp only [ite_true] at k'
      push_cast at L' R' k' q1 q2 q3 q4 l1 l2 E0 E1 E2 S1 S2 ⊢
      linear_combination E0 + E1 + E2 + S1 + S2 + l1 + l2 + q1 + q2 + q3 + q4 + (L' + R' + k') / 80

/-! ### The plans -/

variable [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {Ok : (Sym2 V → ℝ) → Prop}

omit [DecidableEq V] in
/-- The two walks behind the first link: from `(d, x)` over the link `(d, x)`–`(d, x + 1)` around the heavy end to `(!d, x + 1)`, and from there to `(d, x)` in two ways. -/
theorem fanAboveHumpCross_legs (H : RungsLadder G B K c) (hx : x < K) (d : Bool) :
    (∃ l, LooksWay G B (c d x) (c (!d) (x + 1)) l ∧ (∀ w, walkWeight w l = rungsSide c w d x + fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (x + 1)) ∧ ∀ e, ∀ k, x + 1 ≤ k → k ≤ K → c e k ∈ l) ∧
      (∃ l, LooksWay G B (c (!d) (x + 1)) (c d x) l ∧ ∀ w, walkWeight w l = rungsSide c w (!d) x + rungsRung c w x) ∧
      ∃ l, LooksWay G B (c (!d) (x + 1)) (c d x) l ∧ ∀ w, walkWeight w l = rungsRung c w (x + 1) + rungsSide c w d x := by
  have back : ∀ (w : Sym2 V → ℝ) a, w s(c a (x + 1), c a x) = rungsSide c w a x := fun w a => congrArg w Sym2.eq_swap
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨l, a1, a2, a3⟩ := fanAboveHumpTwo_round_walk H (show x + 1 ≤ K by omega) d
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair (H.side d hx)) a1
    exact ⟨M, m1, fun w => by rw [m2, a2, rungs_pair_weight]; rfl, fun e k h1 h2 => (m3 _).2 (Or.inr (a3 e k h1 h2))⟩
  · have r := H.rung (!d) (show x ≤ K by omega)
    rw [Bool.not_not] at r
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue (rungs_pair (looks_symm (H.side (!d) hx))) (rungs_pair r)
    refine ⟨M, m1, fun w => ?_⟩
    have := rungs_rung (c := c) w (!d) x
    rw [Bool.not_not] at this
    rw [m2, rungs_pair_weight, rungs_pair_weight, back w (!d), this]
  · have r := H.rung (!d) (show x + 1 ≤ K by omega)
    rw [Bool.not_not] at r
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue (rungs_pair r) (rungs_pair (looks_symm (H.side d hx)))
    refine ⟨M, m1, fun w => ?_⟩
    have := rungs_rung (c := c) w (!d) (x + 1)
    rw [Bool.not_not] at this
    rw [m2, rungs_pair_weight, rungs_pair_weight, back w d, this]

/-- **What the rule pays.** -/
noncomputable def fanAboveHumpCrossPay (K x : ℕ) (b : Bool) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℝ :=
  if rungsSide c w b x ≤ 2 * 2 ^ x then fanAboveHumpCrossLoops K x c w + rungsSide c w b x + min (rungsSide c w (!b) x + rungsRung c w x) (rungsRung c w (x + 1) + rungsSide c w b x)
  else fanAboveHumpCrossLoops K x c w + rungsSide c w (!b) x + min (rungsSide c w b x + rungsRung c w x) (rungsRung c w (x + 1) + rungsSide c w (!b) x)

omit [DecidableEq V] in
/-- **The rule is an online plan**: the first test sees the links at `s`, the second one those at the node where the robot stands. -/
theorem fanAboveHumpCross_rule (H : RungsLadder G B K c) (hx : x < K) (b : Bool) : FanAboveEndPlan G B (fun _ => True) (c b x) (c (!b) x) (fun v => v ∈ B) (fanAboveHumpCrossPay K x b c) := by
  have node : ∀ v ∈ B, (∃ e, ∃ j ≤ x, v = c e j) ∨ ∃ e, ∃ k, x + 1 ≤ k ∧ k ≤ K ∧ v = c e k := fun v hv => by
    obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Nat.lt_or_ge x j with h | h
    exacts [Or.inr ⟨a, j, h, hj, rfl⟩, Or.inl ⟨a, j, h, rfl⟩]
  obtain ⟨lb, b1, b2, b3⟩ := fanAboveHumpTwo_around H hx.le b
  have L0 : LooksWay G B (c b x) (c b x) [c b x] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ hx.le⟩
  refine fanAboveEnd_after L0 (U₁ := fun v => v ∈ B) (fun ν => ?_) fun v hv => Or.inr hv
  have seen : ∀ w : Sym2 V → ℝ, (True ∧ ∀ e, (∃ z ∈ [c b x], z ∈ e) → w e = ν e) → rungsSide c w b x = rungsSide c ν b x := fun w hw => hw.2 _ ⟨_, List.mem_singleton_self _, by simp⟩
  have w0 : ∀ w : Sym2 V → ℝ, walkWeight w [c b x] = 0 := fun w => by simp [walkWeight]
  by_cases hν : rungsSide c ν b x ≤ 2 * 2 ^ x
  · obtain ⟨⟨l, l1, l2, l3⟩, ⟨m1, m2, m3⟩, r1, r2, r3⟩ := fanAboveHumpCross_legs H hx b
    refine fanAboveEnd_after l1 (U₁ := fun v => ∃ e, ∃ j ≤ x, v = c e j) (fun μ => ?_) fun v hv => ?_
    · have at1 : c (!b) (x + 1) ∈ l := l3 _ _ le_rfl hx
      have at2 : c b (x + 1) ∈ l := l3 _ _ le_rfl hx
      have at3 : c b x ∈ l := List.mem_of_mem_head? l1.head
      by_cases hμ : rungsSide c μ (!b) x + rungsRung c μ x ≤ rungsRung c μ (x + 1) + rungsSide c μ b x
      · obtain ⟨M, n1, n2, n3⟩ := longRungs_glue m2 b1
        refine fanAboveEnd_fixed n1 (fun v ⟨e, j, hj, hv⟩ => (n3 v).2 (Or.inr (hv ▸ b3 e j hj))) fun w hw => ?_
        have s1 : rungsSide c w (!b) x = rungsSide c μ (!b) x := hw.2 _ ⟨_, at1, by simp⟩
        have s2 : rungsSide c w b x = rungsSide c μ b x := hw.2 _ ⟨_, at3, by simp⟩
        have s3 : rungsRung c w x = rungsRung c μ x := hw.2 _ ⟨_, at3, by cases b <;> simp⟩
        have s4 : rungsRung c w (x + 1) = rungsRung c μ (x + 1) := hw.2 _ ⟨_, at1, by cases b <;> simp⟩
        rw [← s1, ← s2, ← s3, ← s4] at hμ
        rw [← seen w hw.1] at hν
        rw [n2, m3, b2, l2, w0, fanAboveHumpCrossPay, ite_eq_left hν, min_eq_left hμ, fanAboveHumpCrossLoops]
        linarith
      · obtain ⟨M, n1, n2, n3⟩ := longRungs_glue r2 b1
        refine fanAboveEnd_fixed n1 (fun v ⟨e, j, hj, hv⟩ => (n3 v).2 (Or.inr (hv ▸ b3 e j hj))) fun w hw => ?_
        have s1 : rungsSide c w (!b) x = rungsSide c μ (!b) x := hw.2 _ ⟨_, at1, by simp⟩
        have s2 : rungsSide c w b x = rungsSide c μ b x := hw.2 _ ⟨_, at3, by simp⟩
        have s3 : rungsRung c w x = rungsRung c μ x := hw.2 _ ⟨_, at3, by cases b <;> simp⟩
        have s4 : rungsRung c w (x + 1) = rungsRung c μ (x + 1) := hw.2 _ ⟨_, at1, by cases b <;> simp⟩
        rw [← s1, ← s2, ← s3, ← s4] at hμ
        rw [← seen w hw.1] at hν
        rw [n2, r3, b2, l2, w0, fanAboveHumpCrossPay, ite_eq_left hν, min_eq_right (not_le.1 hμ).le, fanAboveHumpCrossLoops]
        linarith
    · rcases node v hv with h | ⟨e, k, h1, h2, h⟩
      exacts [Or.inr h, Or.inl (h ▸ l3 e k h1 h2)]
  · obtain ⟨⟨l, l1, l2, l3⟩, ⟨m1, m2, m3⟩, r1, r2, r3⟩ := fanAboveHumpCross_legs H hx (!b)
    rw [Bool.not_not] at l1 m2 r2
    simp only [Bool.not_not] at m3
    obtain ⟨P, p1, p2, p3⟩ := longRungs_glue b1 l1
    refine fanAboveEnd_after p1 (U₁ := fun _ => False) (fun μ => ?_) fun v hv => ?_
    · have at1 : c b (x + 1) ∈ P := (p3 _).2 (Or.inr (l3 _ _ le_rfl hx))
      have at2 : c (!b) x ∈ P := (p3 _).2 (Or.inl (b3 _ _ le_rfl))
      by_cases hμ : rungsSide c μ b x + rungsRung c μ x ≤ rungsRung c μ (x + 1) + rungsSide c μ (!b) x
      · refine fanAboveEnd_fixed m2 (fun v hv => hv.elim) fun w hw => ?_
        have s1 : rungsSide c w (!b) x = rungsSide c μ (!b) x := hw.2 _ ⟨_, at2, by simp⟩
        have s2 : rungsSide c w b x = rungsSide c μ b x := hw.2 _ ⟨_, at1, by simp⟩
        have s3 : rungsRung c w x = rungsRung c μ x := hw.2 _ ⟨_, at2, by cases b <;> simp⟩
        have s4 : rungsRung c w (x + 1) = rungsRung c μ (x + 1) := hw.2 _ ⟨_, at1, by cases b <;> simp⟩
        rw [← s1, ← s2, ← s3, ← s4] at hμ
        rw [← seen w hw.1] at hν
        rw [m3, p2, b2, l2, w0, fanAboveHumpCrossPay, ite_eq_right hν, min_eq_left hμ, fanAboveHumpCrossLoops]
        linarith
      · refine fanAboveEnd_fixed r2 (fun v hv => hv.elim) fun w hw => ?_
        have s1 : rungsSide c w (!b) x = rungsSide c μ (!b) x := hw.2 _ ⟨_, at2, by simp⟩
        have s2 : rungsSide c w b x = rungsSide c μ b x := hw.2 _ ⟨_, at1, by simp⟩
        have s3 : rungsRung c w x = rungsRung c μ x := hw.2 _ ⟨_, at2, by cases b <;> simp⟩
        have s4 : rungsRung c w (x + 1) = rungsRung c μ (x + 1) := hw.2 _ ⟨_, at1, by cases b <;> simp⟩
        rw [← s1, ← s2, ← s3, ← s4] at hμ
        rw [← seen w hw.1] at hν
        rw [r3, p2, b2, l2, w0, fanAboveHumpCrossPay, ite_eq_right hν, min_eq_right (not_le.1 hμ).le, fanAboveHumpCrossLoops]
        linarith
    · refine Or.inl ((p3 v).2 ?_)
      rcases node v hv with ⟨e, j, h1, h⟩ | ⟨e, k, h1, h2, h⟩
      exacts [Or.inl (h ▸ b3 e j h1), Or.inr (h ▸ l3 e k h1 h2)]

/-- **The plan for `s` and `t` opposite each other in the middle column.** -/
theorem fanAboveHumpCross_plan_middle (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear false K c w) (hK : K = 2 * x) (hx : 2 ≤ x) (b : Bool) :
    ∃ W, ModesPlan G Ok B (c b x) (c (!b) x) (39 / 20) W := by
  refine fanAboveHumpEqual_modes (fanAboveHumpCross_rule H (show x < K by omega) b) (fun v hv => hv) fun w hw Q hQ => ?_
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H (by omega) (by omega) hQ
  have P := fanAboveHumpCross_price (h w hw) u n2 m2 hK hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc w (nn w hw)) (by norm_num))
  unfold fanAboveHumpCrossPay
  split_ifs with e
  exacts [P.1 e, P.2 (not_le.1 e).le]

/-- One walk, odd length, one end in the last column of the first half, the other end anywhere behind it. -/
theorem fanAboveHumpCross_plan_first {t : Bool} (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear t K c w)
    (hK : K = 2 * x + 1) (hx : 2 ≤ x) (hxy : x < y) (hy : y ≤ K) (b b' : Bool) : (∃ W, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) W) ∧ ∃ W, ModesPlan G Ok B (c b' y) (c b x) (39 / 20) W := by
  have u := fanAboveHumpAll_walk (K := K) b b' (by omega) hxy hy
  have key : ∀ w, Ok w → ∀ m n, FanAboveHumpUse K (b, x) (b', y) m n → (∀ i, n i ≤ 2) → (∀ a j, m a j ≤ 2) → fanStatesCost K c w (fanAboveHumpAllSide K b x y) (fanAboveHumpAllRung K b b' x y) ≤ 39 / 20 * fanStatesCost K c w m n := fun w hw m n u n2 m2 =>
    fanAboveHumpAll_price (h w hw) fanAboveHumpAll_side_two fanAboveHumpAll_rung_two n2 m2 (fanAboveHumpCross_total t u n2 m2 hxy hy hK hx)
  have ne : (b, x) ≠ (b', y) := fun e => by rw [Prod.mk.injEq] at e; omega
  constructor
  · obtain ⟨l, l1, l2⟩ := u.tour H (by omega) hy ne
    refine ⟨fun _ => l, fun _ _ => Or.inl rfl, fun _ => l1, fun w hw Q hQ => ?_⟩
    obtain ⟨m, n, u', n2, m2, hc⟩ := fanAboveHump_use H (by omega) hy hQ
    exact (l2 w (nn w hw)).trans ((key w hw m n u' n2 m2).trans (mul_le_mul_of_nonneg_left (hc w (nn w hw)) (by norm_num)))
  · obtain ⟨l, l1, l2⟩ := (fanAboveHumpAll_swap u).tour H hy (by omega) ne.symm
    refine ⟨fun _ => l, fun _ _ => Or.inl rfl, fun _ => l1, fun w hw Q hQ => ?_⟩
    obtain ⟨m, n, u', n2, m2, hc⟩ := fanAboveHump_use H hy (by omega) hQ
    exact (l2 w (nn w hw)).trans ((key w hw m n (fanAboveHumpAll_swap u') n2 m2).trans (mul_le_mul_of_nonneg_left (hc w (nn w hw)) (by norm_num)))

/-- **The plan for odd length, `s` and `t` in different halves, one of them in a middle column.** -/
theorem fanAboveHumpCross_plan_odd (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear false K c w)
    (hK5 : 5 ≤ K) (hx : x ≤ K) (hy : y ≤ K) (odd : K % 2 = 1) (cross : (2 * x < K ∧ K < 2 * y) ∨ (2 * y < K ∧ K < 2 * x)) (mid : 2 * x + 1 = K ∨ 2 * x = K + 1 ∨ 2 * y + 1 = K ∨ 2 * y = K + 1) (b b' : Bool) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) W := by
  have first := fun {x y : ℕ} (h1 : 2 * x + 1 = K) (h2 : x < y) (h3 : y ≤ K) => fanAboveHumpCross_plan_first H nn h h1.symm (by omega) h2 h3
  have last := fun {x y : ℕ} (h1 : 2 * x = K + 1) (h2 : y < x) (b b' : Bool) => by
    have := fanAboveHumpCross_plan_first (x := K - x) (y := K - y) H.turn nn (fun w hw => fanAboveHumpAll_near_turn (h w hw)) (by omega) (by omega) (by omega) (by omega) b b'
    simpa only [Nat.sub_sub_self (show x ≤ K by omega), Nat.sub_sub_self (show y ≤ K by omega)] using this
  rcases cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases k : 2 * x + 1 = K
    · exact (first k (by omega) hy b b').1
    · exact (last (x := y) (y := x) (by omega) (by omega) b' b).2
  · by_cases k : 2 * y + 1 = K
    · exact (first (x := y) (y := x) k (by omega) hx b' b).2
    · exact (last (x := x) (y := y) (by omega) (by omega) b b').1

/-! ### Instances -/

/-- From a plan for all weights near the sizes to one instance and one rule. -/
theorem fanAboveHumpCross_ratio {n : ℕ} {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y))
    (plan : ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (c : Bool → ℕ → Fin N) (Ok : (Sym2 (Fin N) → ℝ) → Prop), RungsLadder G Finset.univ n c → (∀ w, Ok w → ∀ u v, BranchLink G Finset.univ u v → 0 ≤ w s(u, v)) → (∀ w, Ok w → FanAboveHumpAllNear false n c w) → ∃ W, ModesPlan G Ok Finset.univ (c b x) (c b' y) (39 / 20) W) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  have pp : ∀ i : ℕ, (0 : ℝ) < 2 ^ min i (n - i) := fun i => by positivity
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) (r := fun i => 2 ^ min i (n - i)) (α := fun i => 2 ^ min i (n - i)) (β := fun i => 2 ^ min i (n - i)) pp pp pp h1 hx hy hne
  have side : ∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j) := fun a j hj => by
    cases a
    exacts [e3 j hj, e2 j hj]
  have sz : ∀ i, ((Sz n i : ℤ) : ℝ) = 2 ^ min i (n - i) := fun i => by simp [fanAboveHumpAllSize]
  have near : ∀ w : Sym2 (Fin I.n) → ℝ, (∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) → FanAboveHumpAllNear false n c w := fun w hw => by
    refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
    · have a : I.lo s(c false i, c true i) ≤ rungsRung c w i ∧ rungsRung c w i ≤ I.hi s(c false i, c true i) := hw _ (H.rung false hi).1
      have a' : I.lo s(c false i, c true i) = 2 ^ min i (n - i) := e1 i hi
      rw [hhi, a'] at a
      rw [sz]
      exact ⟨a.1, a.2.trans (mul_le_mul_of_nonneg_right h2 (pp i).le)⟩
    · have k : I.lo s(c a j, c a (j + 1)) ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ I.hi s(c a j, c a (j + 1)) := hw _ (H.side _ hj).1
      have k' : I.lo s(c a j, c a (j + 1)) = 2 ^ min j (n - j) := side a j hj
      rw [hhi, k'] at k
      rw [show ((fanAboveHumpAllGap false n j : ℤ) : ℝ) = 2 ^ min j (n - j) from sz j]
      exact ⟨k.1, k.2.trans (mul_le_mul_of_nonneg_right h2 (pp j).le)⟩
  obtain ⟨W, hW⟩ := plan I.n I.G c (fun w => ∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) H (fun w hw u v huv => (I.lo_pos _ huv.1).le.trans (hw _ huv.1).1) near
  rw [← g1, ← g2] at hW
  have gl : ModesGlobal I (39 / 20) W := opposite_global le_rfl hW fun w hw => hw
  refine ⟨I, c, H, hv, hhi, e1, side, g1, g2, ⟨W, gl⟩, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨_, gl⟩

/-- **Full-size links, any even `n ≥ 4`, `s` and `t` opposite each other in the middle column**: ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpCross_middle {n x : ℕ} (hn : 4 ≤ n) (hx : 2 * x = n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b : Bool) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c (!b) x ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 :=
  fanAboveHumpCross_ratio h1 h2 b (!b) (by omega) (by omega) (by simp) fun _ _ _ _ H nn near => fanAboveHumpCross_plan_middle H nn near hx.symm (by omega) b

/-- **Full-size links, any `n ≥ 3`, `s` and `t` any two nodes in the same half** (a middle column of even `n` belongs to both halves): ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpCross_half {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (half : (n ≤ 2 * x ∧ n ≤ 2 * y) ∨ (2 * x ≤ n ∧ 2 * y ≤ n)) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  by_cases hm : x = y ∧ 2 * x = n
  · obtain ⟨rfl, hm⟩ := hm
    obtain rfl : b' = !b := by revert hne; cases b <;> cases b' <;> simp
    exact fanAboveHumpCross_middle (by omega) hm h1 h2 b
  · exact fanAboveHumpCross_ratio h1 h2 b b' hx hy hne fun _ _ _ _ H nn near => (fanAboveHumpAll_plan H nn near hn hx hy half hne hm).imp' (fun l _ => l) fun _ h => h

/-- **Full-size links, any odd `n ≥ 5`, `s` and `t` in different halves, one of them in one of the two middle columns** `(n - 1)/2`, `(n + 1)/2`: ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`, by one walk. -/
theorem fanAboveHumpCross_odd {n : ℕ} (hn : 5 ≤ n) (odd : n % 2 = 1) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (cross : (2 * x < n ∧ n < 2 * y) ∨ (2 * y < n ∧ n < 2 * x)) (mid : 2 * x + 1 = n ∨ 2 * x = n + 1 ∨ 2 * y + 1 = n ∨ 2 * y = n + 1) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 :=
  fanAboveHumpCross_ratio h1 h2 b b' hx hy (fun e => by rw [Prod.mk.injEq] at e; omega) fun _ _ _ _ H nn near => fanAboveHumpCross_plan_odd H nn near hn hx hy odd cross mid b b'

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpCross
