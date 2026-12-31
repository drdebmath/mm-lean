module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpCross
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)`, even `n ≥ 4`: `s` in column `n/2 - 1` or `n/2 + 1` and `t` any node of the other half, ratio `39/20` for all `ϑ ≤ 15/4`

Hub task #8026 (continues `EstimatesFanAboveHumpCross`, #8017), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task** (even `n ≥ 4`, `s` and `t` in different halves) **is proved for a part of the pairs only**: the start `s` is in column `n/2 - 1` or `n/2 + 1`.  If only the target `t` is in one of these columns, and for all other pairs, it stays open.
**Item (2)** (odd `n ≥ 5`, neither end in a middle column) is not treated.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  All lower ends are equal to the sizes, upper ends are `ϑ` times the lower ends, `1 ≤ ϑ ≤ 15/4`.

* `fanAboveHumpEven_start`: even `n ≥ 4`; `s` in column `n/2 - 1` and `t` in any column `> n/2`, or `s` in column `n/2 + 1` and `t` in any column `< n/2`; both on any side: ratio at most `39/20`.
* `fanAboveHumpEven_start_below`: for `2 < ϑ < 941/251` this is `min(ϑ, 2) - 1/20`.

The bound holds for all `n` at once, not by a table for each `n`.

## The rules

Read the ladder so that `s = (b, x)` with `x = n/2 - 1` (from its other end if `s` is in column `n/2 + 1`), and let `S = 2 ^ x`.
The *left loop* goes from `(b, x)` around column `0` to `(!b, x)`.  The *zigzag* from `(a, x + 1)` takes one side link of each gap and each rung strictly between, up to the column of `t`, and ends with the round trip over the last column (`fanAboveHumpEvenGo`).

*`s` in column `n/2 - 1`* (`fanAboveHumpEvenPayNear`; the gaps `x` and `x + 1` have the sizes `S` and `2 S`).
* If the side link at `s` is at most `11/4 · S`: over it to `(b, x + 1)` and back, the left loop, on to `(!b, x + 1)`.  All links of gap `x + 1` are now known.  If the side link on the side `!b` is at most rung `x + 1` plus the side link on the side `b` minus `2 S`, the zigzag from here; if not, over the rung and the zigzag from `(b, x + 1)`.
* If it is dearer: the left loop, on to `(!b, x + 1)`, and to `(b, x + 1)` by the cheaper of the rung and the way back over column `x`; then the zigzag.

*`s` in column `n/2 + 1`* (`fanAboveHumpEvenPayFar`; read from the other end, the gaps `x` and `x + 1` have the sizes `2 S` and `S`).
The left loop; from `(!b, x)` to column `x + 1` directly or over rung `x` and the side `b`, whichever is cheaper.  There (`fanAboveHumpEvenStand`), if rung `x + 1` is at most `5 S`, over it and the zigzag; if not, the zigzag at once, with a detour from column `x + 2` to the other node of column `x + 1` and back.

## Proof

The excess of a walk over a tour (walk minus `39/20` times tour) is counted link by link in units of `1/80` of the sizes, and a tour is read column by column with a state: the parity of its passages, and whether its part so far joins the two sides (`EstimatesFanAboveHumpAll`).
* *Past and future.*  Induction over the columns bounds the left loop up to gap `x - 1` (`fanAboveHumpEven_past`), the right loop (`fanAboveHumpEven_right`) and the zigzag from either side (`fanAboveHumpEven_zig`), the last two with the finite steps of `EstimatesFanAboveHumpCross`.
* *The middle.*  What is left are the passages of a tour of rung `x`, gap `x`, rung `x + 1`, gap `x + 1`, rung `x + 2`: finitely many cases, the same for all `n` (`FanAboveHumpEvenGood`).  For each tour, the walk itself has no positive excess, or the walk it was compared with has none, even with the offset of the test (eight checks, `decide +kernel`).  As the test holds, the walk pays no more than that other walk plus the offset.
* *One link* (`fanAboveHumpEven_link`): the thresholds `11/4 · S` and `5 S` enter as bounds for the weight of this link.

Why the start matters: the tests need links near the middle, and a rule with tests cannot be walked backwards, so the case with `t` in column `n/2 ± 1` does not follow.

## By computation (no theorem rests on this)

Local Python and C++, less than 5 CPU-minutes in total by estimate (the task allows 30).
* Games on the columns `x, …, x + 2` with a few weights for each link, the rest of the ladder replaced by the bounds above: they suggested the rules.  Such grids give lower estimates of the excess only.
* The same games with `s` two or three columns before the middle had a negative value on coarse grids (two or three weights for each link).  This hints that more pairs have a rule; no rule was found and nothing is proved.
* Rules that finish each column before the next one, look at one gap only, and go on in a fixed zigzag from column `n/2`: their bound fails already for one gap before the middle.
* For odd `n` the rule for `s` in column `n/2 - 1`, used with `s` in column `(n - 3)/2`, does not pass the check of the middle, for the thresholds that were tried.

## Status

"Ladder" means `RungsLadder`; "passages" means `FanAboveHumpUse`, with at most two passages of each link; "plan" means `ModesPlan`; "near" means `FanAboveHumpAllNear`: weights between the size and `15/4` times the size; "start" means (`2x + 2 = n` and `n < 2y`) or (`2x = n + 2` and `2y < n`).

| source | Lean | status |
|---|---|---|
| (none) bounds for the past, excess of one link, of the middle, of the end | `fanAboveHumpEvenPast`, `…Ex`, `…Mid`, `…End`, `…Times` | DEFINED |
| (none) the check of the middle; it can be evaluated | `FanAboveHumpEvenGood`, `fanAboveHumpEven_dec` | DEFINED |
| (none) the finite steps | `fanAboveHumpEven_past_base`, `…_past_step`, `…_good_light`, `…_good_heavy`, `…_good_rung`, `…_good_detour` | PROVED (finite checks by the kernel) |
| (none) joined sides, split by the rung | `fanAboveHumpEven_join` | PROVED (no hypotheses) |
| (none) one link | `fanAboveHumpEven_link` | PROVED (hypothesis: weight between `l/4` and `h/4` times the size) |
| (none) price of the zigzag, of a tour behind and before a column | `fanAboveHumpEvenGo`, `…Ahead`, `…Gone` | DEFINED |
| (none) their steps and sums | `fanAboveHumpEven_ahead_succ`, `…_ahead_last`, `…_gone_succ`, `…_cost`, `…_behind_succ`, `…_behind_last` | PROVED (hypotheses: `i < K`, or `i ≤ K` for `…_cost`; none for `…_last` and `…_gone_succ`) |
| (none) left loop | `fanAboveHumpEven_past` | PROVED (hypotheses: near, passages, `x ≤ y`, `2x ≤ K`, `i < x`) |
| (none) right loop | `fanAboveHumpEven_right` | PROVED (hypotheses: near, passages, `x ≤ y ≤ i < K ≤ 2i`) |
| (none) zigzag, from either side | `fanAboveHumpEven_zig` | PROVED (hypotheses: near, passages, `x ≤ i < y ≤ K ≤ 2i`) |
| (none) the part behind gap `x + 1` | `fanAboveHumpEven_tail` | PROVED (hypotheses: near, passages, `K = 2x + 2`, `1 ≤ x`, `x + 2 ≤ y ≤ K`) |
| (none) **price of a walk against a tour** | `fanAboveHumpEven_price` | PROVED (CONDITIONAL: the check of the middle `FanAboveHumpEvenGood` for these walks, and the test; also the hypotheses of `…_tail` and the bounds for the side link at `s` and rung `x + 1`) |
| (none) the zigzag is a walk; a detour | `fanAboveHumpEven_go_walk`, `fanAboveHumpEven_detour` | PROVED (hypotheses: ladder, `i + d + 1 ≤ K`; a walk through `v`, a link from `v` to `z`) |
| (none) the nodes behind a column | `FanAboveHumpEvenFrom`; `fanAboveHumpEven_node` | DEFINED; PROVED (hypotheses: ladder, a node of it) |
| (none) what the rules pay | `fanAboveHumpEvenStand`, `…PayFar`, `…PayNear` | DEFINED |
| (none) **the rules are online** | `fanAboveHumpEven_stand`, `…_rule_far`, `…_rule_near` | PROVED (hypotheses: ladder, `x + k + 2 ≤ K`) |
| (none) **the rules against a tour** | `fanAboveHumpEven_near_le`, `…_far_le` | PROVED (hypotheses: near (for `…_far_le` read from the other end), passages, `K = 2x + 2`, `1 ≤ x`, `x + k + 2 ≤ K`) |
| (none) **the plan** | `fanAboveHumpEven_plan` | PROVED (hypotheses: ladder, weights `≥ 0` and near, `4 ≤ K`, `y ≤ K`, start) |
| (none) **a part of item (1)** | `fanAboveHumpEven_start` | PROVED (hypotheses: `4 ≤ n`, `1 ≤ θ ≤ 15/4`, `y ≤ n`, start) |
| (none) the same as `min θ 2 - 1/20` | `fanAboveHumpEven_start_below` | PROVED (hypotheses: `4 ≤ n`, `2 < θ < 941/251`, `y ≤ n`, start) |
| (none) the rest of item (1); item (2) | none | NOT STATED: no rule, no lower bound for `ϑ > 5997/1990` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Full-size links, even `n ≥ 4`, `s` and `t` in different halves, `s` in neither of the columns `n/2 - 1`, `n/2 + 1`**, `5997/1990 < ϑ ≤ 15/4`: no rule and no lower bound.  This includes the pairs with `t` in column `n/2 - 1` or `n/2 + 1` and `s` farther from the middle; for `n = 4` it is `s` in column `0` or `4`.
2. **Full-size links, odd `n ≥ 5`, `s` and `t` in different halves, neither of them in column `(n - 1)/2` or `(n + 1)/2`**, `5997/1990 < ϑ ≤ 15/4`: no rule and no lower bound (item (2) of the task).
3. **A lower bound for every rule** at some `ϑ < 941/251`.
4. **Side links shorter than the size** for `n ≥ 3`, below `1990/5997 ϑ` times the size, or at all for `ϑ > 5997/1990`; for `n = 2` the configuration left out in `EstimatesFanAboveHumpLong`; two short side links in the same gap; rungs with other lower ends than the sizes.
5. `ϑ > 15/4`.
6. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`).
7. The case `s = t`, and the ladder with one column (`n = 0`).
8. The constant `39/20`, the thresholds `11/4 · S` and `5 S` and the offset `2 S` are not optimised.
9. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEven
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpCross

local notation "Py" => fanAboveHumpAllPay
local notation "Sz" => fanAboveHumpAllSize
local notation "Od" => fanAboveHumpAllOdd
local notation "Jn" => fanAboveHumpAllJoin
local notation "Fi" => fanAboveHumpAllFine
local notation "Up" => fanAboveHumpAllUp
local notation "Dn" => fanAboveHumpAllDown
local notation "St" => fanAboveHumpAllState
local notation "Rc" => fanAboveHumpCrossRight
local notation "Zc" => fanAboveHumpCrossZig
local notation "Bef" => fanAboveHumpTwoBefore
local notation "Beh" => fanAboveHumpTwoBehind

/-! ### The numbers and the finite steps -/

/-- Bound for the past in the left loop, before the rung of the column, for each way to read the ladder (`t`), for the parity of the last gap and whether the sides are joined. -/
def fanAboveHumpEvenPast : Bool → Bool → Bool → ℤ
  | false, true, true => -114
  | false, true, false => -152
  | false, false, true => -348
  | false, false, false => -82
  | true, true, true => -190
  | true, true, false => -304
  | true, false, true => -580
  | true, false, false => -48
/-- Excess of a link in units of `1/80` of its size, if its weight is between `l/4` and `h/4` times the size: the walk uses it `p` times, the tour `k` times. -/
def fanAboveHumpEvenEx (l h : ℤ) (p k : ℕ) : ℤ := if 39 * k < 20 * p then h * (20 * p - 39 * k) else l * (20 * p - 39 * k)
/-- Excess in the middle (rung `x`, gap `x`, rung `x + 1`, gap `x + 1`, rung `x + 2`), in units of `2 ^ x / 80`. -/
def fanAboveHumpEvenMid (t : Bool) (la ha lR hR : ℤ) (p0 pa pb q1 p1 r1 q2 k0 a0 b0 k1 a1 b1 k2 : ℕ) : ℤ :=
  fanAboveHumpEvenEx 4 15 p0 k0 + (fanAboveHumpEvenEx la ha pa a0 + fanAboveHumpEvenEx 4 15 pb b0) * (if t then 2 else 1) + fanAboveHumpEvenEx lR hR q1 k1 * 2 +
    (fanAboveHumpEvenEx 4 15 p1 a1 + fanAboveHumpEvenEx 4 15 r1 b1) * (if t then 1 else 2) + fanAboveHumpEvenEx 4 15 q2 k2
/-- Bound for the future behind column `x + 2`: the right loop (`md = 0, 1`: the walk uses rung `x + 2` that often) or the zigzag (`md = 2`).  `arr`: the walk crosses gap `x + 1` on the side `!b` (the tour uses it there `b1` times), otherwise on the side `b` (`a1` times). -/
def fanAboveHumpEvenEnd (t arr : Bool) (md : ℕ) (J : Bool) (a1 b1 k2 : ℕ) : ℤ :=
  if md = 2 then Zc t (Od ((if arr then a1 else b1) + k2)) J else Rc t (Od ((if arr then b1 else a1) + k2 + md)) J
/-- Passages of rung `x + 2` by the walk. -/
def fanAboveHumpEvenTimes (md : ℕ) : ℕ := if md = 2 then 1 else md

/-- **The check of the middle**: for each tour, the walk (first six numbers) or the walk it was compared with (next six; the test says it is cheaper by at most `D` sizes) has no positive excess. -/
def FanAboveHumpEvenGood (t : Bool) (la ha lR hR : ℤ) (p0 pa pb q1 p1 r1 p0' pa' pb' q1' p1' r1' : ℕ) (D : ℤ) (arr : Bool) : Prop :=
  ∀ md < 3, ∀ J : Bool, ∀ f < 2, ∀ k0 < 3, ∀ a0 < 3, ∀ b0 < 3, ∀ k1 < 3, ∀ a1 < 3, ∀ b1 < 3, ∀ k2 < 3,
    (f + k0 + a0) % 2 = 1 ∧ (f + k0 + b0) % 2 = 0 ∧ Fi (decide (0 < k0) || J) a0 b0 = true ∧ (a0 + k1 + a1) % 2 = 0 ∧ (b0 + k1 + b1) % 2 = 0 ∧ Fi (Jn (decide (0 < k0) || J) k1 a0 b0) a1 b1 = true →
      fanAboveHumpEvenPast t (Od f) J + fanAboveHumpEvenEnd t arr md (Jn (Jn (decide (0 < k0) || J) k1 a0 b0) k2 a1 b1) a1 b1 k2 + fanAboveHumpEvenMid t la ha lR hR p0 pa pb q1 p1 r1 (fanAboveHumpEvenTimes md) k0 a0 b0 k1 a1 b1 k2 ≤ 0 ∨
      fanAboveHumpEvenPast t (Od f) J + fanAboveHumpEvenEnd t arr md (Jn (Jn (decide (0 < k0) || J) k1 a0 b0) k2 a1 b1) a1 b1 k2 + fanAboveHumpEvenMid t la ha lR hR p0' pa' pb' q1' p1' r1' (fanAboveHumpEvenTimes md) k0 a0 b0 k1 a1 b1 k2 + 80 * D ≤ 0

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 4000 in
/-- The check can be evaluated. -/
instance fanAboveHumpEven_dec (t : Bool) (la ha lR hR : ℤ) (p0 pa pb q1 p1 r1 p0' pa' pb' q1' p1' r1' : ℕ) (D : ℤ) (arr : Bool) : Decidable (FanAboveHumpEvenGood t la ha lR hR p0 pa pb q1 p1 r1 p0' pa' pb' q1' p1' r1' D arr) := by
  unfold FanAboveHumpEvenGood
  infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpEven_past_base : ∀ t : Bool, ∀ k < 3, ∀ f < 3, ∀ g < 3, k % 2 = f % 2 → f % 2 = g % 2 → Fi (decide (0 < k)) f g = true →
    Py 1 k + (Py 1 f + Py 1 g) * (if t then 2 else 1) ≤ fanAboveHumpEvenPast t (Od f) (Jn (decide (0 < k)) 0 f g) * 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fanAboveHumpEven_past_step : ∀ t J : Bool, ∀ o < 2, ∀ k < 3, ∀ f < 3, ∀ g < 3, (o + k + f) % 2 = 0 → f % 2 = g % 2 → Fi (decide (0 < k) || J) f g = true →
    fanAboveHumpEvenPast t (Od o) J + Py 0 k + (Py 1 f + Py 1 g) * (if t then 2 else 1) ≤ fanAboveHumpEvenPast t (Od f) (Jn (decide (0 < k) || J) 0 f g) * 2 := by decide +kernel

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 100000 in
/-- `s` in column `n/2 - 1`, first link at most `11/4`: `t` is reached from the side `!b`, or over the rung. -/
theorem fanAboveHumpEven_good_light : FanAboveHumpEvenGood false 4 11 4 15 0 2 1 0 0 1 0 2 1 1 1 0 (-2) true ∧ FanAboveHumpEvenGood false 4 11 4 15 0 2 1 1 1 0 0 2 1 0 0 1 2 false := by decide +kernel
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 100000 in
/-- `s` in column `n/2 - 1`, first link at least `11/4`: over the rung, or back over column `x`. -/
theorem fanAboveHumpEven_good_heavy : FanAboveHumpEvenGood false 11 15 4 15 0 0 1 1 1 0 1 1 2 0 1 0 0 false ∧ FanAboveHumpEvenGood false 11 15 4 15 1 1 2 0 1 0 0 0 1 1 1 0 0 false := by decide +kernel
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 100000 in
/-- `s` in column `n/2 + 1`, middle rung at most `5/2`. -/
theorem fanAboveHumpEven_good_rung : FanAboveHumpEvenGood true 4 15 4 10 0 0 1 1 1 0 1 1 0 1 1 0 0 false ∧ FanAboveHumpEvenGood true 4 15 4 10 1 1 0 1 0 1 0 0 1 1 0 1 0 true := by decide +kernel
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 100000 in
/-- `s` in column `n/2 + 1`, middle rung at least `5/2`: a detour in place of the rung. -/
theorem fanAboveHumpEven_good_detour : FanAboveHumpEvenGood true 4 15 10 15 0 0 1 0 2 1 1 1 0 0 2 1 0 true ∧ FanAboveHumpEvenGood true 4 15 10 15 1 1 0 0 1 2 0 0 1 0 1 2 0 false := by decide +kernel

theorem fanAboveHumpEven_join (J : Bool) (k f g : ℕ) : Jn J k f g = (decide (0 < k) || Jn J 0 f g) := by simp [fanAboveHumpAllJoin]

/-- One link, weight between `l/4` and `h/4` times the size `S`. -/
theorem fanAboveHumpEven_link {S l h : ℤ} {w : ℝ} (p k : ℕ) (h1 : (l : ℝ) / 4 * S ≤ w) (h2 : w ≤ (h : ℝ) / 4 * S) : (p : ℝ) * w - 39 / 20 * (k * w) ≤ ((fanAboveHumpEvenEx l h p k * S : ℤ) : ℝ) / 80 := by
  unfold fanAboveHumpEvenEx
  split_ifs with c
  · have c' : (39 * k : ℝ) < 20 * p := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 20 * p - 39 * k by linarith)
    push_cast
    linear_combination this / 20
  · have c' : (20 * p : ℝ) ≤ 39 * k := by exact_mod_cast not_lt.1 c
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 39 * k - 20 * p by linarith)
    push_cast
    linear_combination this / 20

/-! ### Prices of the parts -/

variable {V : Type} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {K : ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {b b' : Bool} {x y : ℕ} {t : Bool}

/-- **What the zigzag costs** from the side `a` of column `i` to `t` on the side `b'` of column `i + d + 1`, with the round trip over the last column. -/
noncomputable def fanAboveHumpEvenGo (K : ℕ) (ρ : ℕ → ℝ) (σ : Bool → ℕ → ℝ) (b' : Bool) : ℕ → ℕ → Bool → ℝ
  | 0, i, a => σ a i + (if a = b' then ρ (i + 1) else 0) + Beh K ρ σ (i + 1)
  | d + 1, i, a => σ a i + ρ (i + 1) + fanAboveHumpEvenGo K ρ σ b' d (i + 1) (!a)

/-- Price of the passages behind column `i`. -/
noncomputable def fanAboveHumpEvenAhead (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (K : ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico i K, ((m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) + ∑ j ∈ Finset.Ico (i + 1) (K + 1), (n j : ℝ) * rungsRung c w j

/-- Price of the passages before column `i`. -/
noncomputable def fanAboveHumpEvenGone (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, ((m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) + ∑ j ∈ Finset.range i, (n j : ℝ) * rungsRung c w j

local notation "Ru" => rungsRung c w
local notation "Si" => rungsSide c w
local notation "Ah" => fanAboveHumpEvenAhead c w K m n
local notation "Go" => fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w)

theorem fanAboveHumpEven_ahead_succ (a : Bool) {i : ℕ} (hi : i < K) : Ah i = ((m a i : ℝ) * Si a i + (m (!a) i : ℝ) * Si (!a) i) + (n (i + 1) : ℝ) * Ru (i + 1) + Ah (i + 1) := by
  unfold fanAboveHumpEvenAhead
  rw [Finset.sum_eq_sum_Ico_succ_bot hi, Finset.sum_eq_sum_Ico_succ_bot (show i + 1 < K + 1 by omega)]
  cases a <;> simp only [Bool.not_false, Bool.not_true] <;> ring

theorem fanAboveHumpEven_ahead_last : Ah K = 0 := by simp [fanAboveHumpEvenAhead]

theorem fanAboveHumpEven_gone_succ (i : ℕ) : fanAboveHumpEvenGone c w m n (i + 1) = fanAboveHumpEvenGone c w m n i + (n i : ℝ) * Ru i + ((m false i : ℝ) * Si false i + (m true i : ℝ) * Si true i) := by
  unfold fanAboveHumpEvenGone
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  ring

theorem fanAboveHumpEven_cost {i : ℕ} (hi : i ≤ K) : fanStatesCost K c w m n = fanAboveHumpEvenGone c w m n i + (n i : ℝ) * Ru i + Ah i := by
  unfold fanStatesCost fanAboveHumpEvenGone fanAboveHumpEvenAhead
  rw [← Finset.sum_range_add_sum_Ico _ hi, ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ K + 1 by omega), Finset.sum_range_succ _ i]
  ring

theorem fanAboveHumpEven_behind_succ (a : Bool) {i : ℕ} (hi : i < K) : Beh K (Ru) (Si) i = Si a i + Si (!a) i + Beh K (Ru) (Si) (i + 1) := by
  unfold fanAboveHumpTwoBehind
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  cases a <;> simp only [Bool.not_false, Bool.not_true] <;> ring

theorem fanAboveHumpEven_behind_last : Beh K (Ru) (Si) K = Ru K := by simp [fanAboveHumpTwoBehind]

/-! ### The past and the future -/

/-- **The left loop**, up to the gap before column `i + 1`. -/
theorem fanAboveHumpEven_past (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : x ≤ y) (hx : 2 * x ≤ K) :
    ∀ i, i < x → Bef (Ru) (Si) (i + 1) - 39 / 20 * fanAboveHumpEvenGone c w m n (i + 1) ≤ ((fanAboveHumpEvenPast t (Od (m false i)) (Jn (St m n i) 0 (m false i) (m true i)) * Sz K (i + 1) : ℤ) : ℝ) / 80 := by
  intro i hi
  have s1 : Sz K (i + 1) = 2 * Sz K i := by simp only [fanAboveHumpAllSize, show min (i + 1) (K - (i + 1)) = i + 1 by omega, show min i (K - i) = i by omega]; ring
  have sg : fanAboveHumpAllGap t K i = (if t then 2 else 1) * Sz K i := by cases t <;> simp [fanAboveHumpAllGap, s1]
  have v0 : 0 ≤ Sz K i := by unfold fanAboveHumpAllSize; positivity
  have g0 := fanAboveHumpAll_gap_par u i
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g0
  have F := fanAboveHumpAll_fine u (show i < K by omega) false
  have a1 := m2 false i
  have a2 := m2 true i
  have a3 := n2 i
  have l1 := fanAboveHumpAll_link (p := 1) (by omega) a1 (h.2 false i (by omega)).1 (h.2 false i (by omega)).2
  have l2 := fanAboveHumpAll_link (p := 1) (by omega) a2 (h.2 true i (by omega)).1 (h.2 true i (by omega)).2
  have lr := fun {p : ℕ} (hp : p ≤ 2) => fanAboveHumpAll_link hp a3 (h.1 i (by omega)).1 (h.1 i (by omega)).2
  rw [sg] at l1 l2
  have B : Bef (Ru) (Si) (i + 1) = Bef (Ru) (Si) i + (Si false i + Si true i) := by
    unfold fanAboveHumpTwoBefore; rw [Finset.sum_range_succ]; ring
  rw [B, fanAboveHumpEven_gone_succ, s1]
  rw [Bool.not_false] at F
  cases i with
  | zero =>
    have e0 : (n 0 + m false 0) % 2 = 0 := by
      have h := Nat.even_iff.1 (u.even (false, 0))
      simp only [fanStatesDeg, Prod.mk.injEq, ite_true] at h
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
      omega
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpEven_past_base t (n 0) (by omega) (m false 0) (by omega) (m true 0) (by omega) (by omega) (by omega) F) v0
    have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
    have z1 : Bef (Ru) (Si) 0 = Ru 0 := by simp [fanAboveHumpTwoBefore]
    have z2 : fanAboveHumpEvenGone c w m n 0 = 0 := by simp [fanAboveHumpEvenGone]
    have q := lr (p := 1) (by omega)
    rw [z1, z2]
    show _ ≤ ((fanAboveHumpEvenPast t (Od (m false 0)) (Jn (decide (0 < n 0)) 0 (m false 0) (m true 0)) * (2 * Sz K 0) : ℤ) : ℝ) / 80
    generalize (if t then (2 : ℤ) else 1) = g at *
    push_cast at l1 l2 q k' ⊢
    linear_combination l1 + l2 + q + k' / 80
  | succ i =>
    have ih := fanAboveHumpEven_past h u n2 m2 hxy hx i (by omega)
    have h0 := fanAboveHumpAll_par u false i
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
    have T : St m n (i + 1) = (decide (0 < n (i + 1)) || Jn (St m n i) 0 (m false i) (m true i)) := fanAboveHumpEven_join _ _ _ _
    rw [T] at F ⊢
    rw [← fanAboveHumpAll_odd (Nat.mod_mod (m false i) 2)] at ih
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpEven_past_step t (Jn (St m n i) 0 (m false i) (m true i)) (m false i % 2) (by omega) (n (i + 1)) (by omega) (m false (i + 1)) (by omega) (m true (i + 1)) (by omega) (by omega) (by omega) F) v0
    have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
    have q := lr (p := 0) (by omega)
    generalize (if t then (2 : ℤ) else 1) = g at *
    push_cast at l1 l2 q k' ih ⊢
    linear_combination l1 + l2 + q + k' / 80 + ih

/-- **The right loop**, from a column in the second half on, in weights. -/
theorem fanAboveHumpEven_right (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : x ≤ y) (a : Bool) :
    ∀ d i, i + d + 1 = K → y ≤ i → K ≤ 2 * i → Beh K (Ru) (Si) i - 39 / 20 * Ah i ≤ ((Rc t (Od (m a i)) (St m n i) * Sz K i : ℤ) : ℝ) / 80 := by
  intro d i hd hi hK
  obtain ⟨v, v0, r, r3, z1, z2, z3, z4, -⟩ := fanAboveHumpAll_sizes (show i < K by omega)
  obtain rfl := z4 (by omega)
  replace z1 : Sz K i = 2 * v := z1
  replace z2 : Sz K (i + 1) = v := z2.trans (one_mul v)
  replace z3 : fanAboveHumpAllGap t K i = (if t then 1 else 2) * v := z3 t
  have g0 := fanAboveHumpAll_gap_par u i
  rw [ite_eq_left (by omega), ite_eq_left (by omega)] at g0
  have g1 : m a i % 2 = m (!a) i % 2 := by cases a <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have h0 := fanAboveHumpAll_par u a i
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
  have F := fanAboveHumpAll_fine u (show i < K by omega) a
  have ka := m2 a i
  have kb := m2 (!a) i
  have kn := n2 (i + 1)
  have l1 := fanAboveHumpAll_link (p := 1) (by omega) ka (h.2 a i (by omega)).1 (h.2 a i (by omega)).2
  have l2 := fanAboveHumpAll_link (p := 1) (by omega) kb (h.2 (!a) i (by omega)).1 (h.2 (!a) i (by omega)).2
  have lr := fun {p : ℕ} (hp : p ≤ 2) => fanAboveHumpAll_link hp kn (h.1 (i + 1) (by omega)).1 (h.1 (i + 1) (by omega)).2
  rw [z3] at l1 l2
  rw [z2] at lr
  rw [fanAboveHumpEven_ahead_succ a (by omega), fanAboveHumpEven_behind_succ a (by omega), z1]
  cases d with
  | zero =>
    obtain rfl : i + 1 = K := by omega
    have W := fanAboveHumpAll_whole u
    rw [fanAboveHumpAll_state_succ m n a i] at W
    have mK : m a (i + 1) = 0 := by
      by_contra h
      exact absurd (u.inside.1 a _ h) (lt_irrefl _)
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_right_last (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) g1 F (by omega) W) v0
    have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
    have q := lr (p := 1) (by omega)
    rw [fanAboveHumpEven_ahead_last, fanAboveHumpEven_behind_last]
    generalize (if t then (1 : ℤ) else 2) = g at *
    push_cast at l1 l2 q k' ⊢
    linear_combination l1 + l2 + q + k' / 80
  | succ d =>
    have ih := fanAboveHumpEven_right h u n2 m2 hxy a d (i + 1) (by omega) (by omega) (by omega)
    rw [fanAboveHumpAll_odd (show m a (i + 1) % 2 = (m a i + n (i + 1)) % 2 by omega), fanAboveHumpAll_state_succ m n a i, z2] at ih
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_right_step (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) g1 F) v0
    have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
    have q := lr (p := 0) (by omega)
    generalize (if t then (1 : ℤ) else 2) = g at *
    push_cast at l1 l2 q k' ih ⊢
    linear_combination l1 + l2 + q + k' / 80 + ih

/-- **The zigzag**, from a column in the second half on, from either side. -/
theorem fanAboveHumpEven_zig (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) :
    ∀ d i a, i + d + 1 = y → x ≤ i → K ≤ 2 * i → Go b' d i a - 39 / 20 * Ah i ≤ ((Zc t (Od (m a i)) (St m n i) * Sz K i : ℤ) : ℝ) / 80 := by
  intro d i a hd hi hK
  obtain ⟨v, v0, r, r3, z1, z2, z3, z4, -⟩ := fanAboveHumpAll_sizes (show i < K by omega)
  obtain rfl := z4 (by omega)
  replace z1 : Sz K i = 2 * v := z1
  replace z2 : Sz K (i + 1) = v := z2.trans (one_mul v)
  replace z3 : fanAboveHumpAllGap t K i = (if t then 1 else 2) * v := z3 t
  have g0 := fanAboveHumpAll_gap_par u i
  rw [ite_eq_left (by omega), ite_eq_right (by omega)] at g0
  have g1 : (m a i + m (!a) i) % 2 = 1 := by cases a <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have F := fanAboveHumpAll_fine u (show i < K by omega) a
  have ka := m2 a i
  have kb := m2 (!a) i
  have kn := n2 (i + 1)
  have l1 := fanAboveHumpAll_link (p := 1) (by omega) ka (h.2 a i (by omega)).1 (h.2 a i (by omega)).2
  have l2 := fanAboveHumpAll_link (p := 0) (by omega) kb (h.2 (!a) i (by omega)).1 (h.2 (!a) i (by omega)).2
  have lr := fun {p : ℕ} (hp : p ≤ 2) => fanAboveHumpAll_link hp kn (h.1 (i + 1) (by omega)).1 (h.1 (i + 1) (by omega)).2
  rw [z3] at l1 l2
  rw [z2] at lr
  rw [fanAboveHumpEven_ahead_succ a (by omega), z1]
  cases d with
  | zero =>
    have hy' : i + 1 = y := by omega
    have h0 := fanAboveHumpAll_par u a i
    obtain ⟨e, he⟩ : ∃ e, e = if a = b' then 1 else 0 := ⟨_, rfl⟩
    have e2 : e < 2 := by rw [he]; split_ifs <;> omega
    rw [ite_eq_right (by omega), show (if a = b' ∧ i + 1 = y then 1 else 0) = e by rw [he]; simp [hy']] at h0
    have er : (if a = b' then Ru (i + 1) else 0) = (e : ℝ) * Ru (i + 1) := by rw [he]; split_ifs <;> simp
    simp only [fanAboveHumpEvenGo]
    rw [er]
    rcases Nat.lt_or_ge y K with hh | hh
    · have R := fanAboveHumpEven_right h u n2 m2 (by omega) a (K - y - 1) (i + 1) (by omega) (by omega) (by omega)
      rw [fanAboveHumpAll_odd (show m a (i + 1) % 2 = (m a i + n (i + 1) + e) % 2 by omega), fanAboveHumpAll_state_succ m n a i, z2] at R
      have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_zig_right (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) e e2 g1 F) v0
      have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
      have q := lr (p := e) (by omega)
      generalize (if t then (1 : ℤ) else 2) = g at *
      push_cast at l1 l2 q k' R ⊢
      linear_combination l1 + l2 + q + k' / 80 + R
    · obtain rfl : y = K := by omega
      subst hy'
      have W := fanAboveHumpAll_whole u
      rw [fanAboveHumpAll_state_succ m n a i] at W
      have mK : m a (i + 1) = 0 := by
        by_contra h
        exact absurd (u.inside.1 a _ h) (lt_irrefl _)
      have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_zig_last (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) e e2 g1 F (by omega) W) v0
      have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
      have q := lr (p := 1 + e) (by omega)
      rw [fanAboveHumpEven_ahead_last, fanAboveHumpEven_behind_last]
      generalize (if t then (1 : ℤ) else 2) = g at *
      push_cast at l1 l2 q k' ⊢
      linear_combination l1 + l2 + q + k' / 80
  | succ d =>
    have h0 := fanAboveHumpAll_par u (!a) i
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
    have ih := fanAboveHumpEven_zig h u n2 m2 hy d (i + 1) (!a) (by omega) (by omega) (by omega)
    rw [fanAboveHumpAll_odd (show m (!a) (i + 1) % 2 = (m (!a) i + n (i + 1)) % 2 by omega), fanAboveHumpAll_state_succ m n a i, z2] at ih
    have k := mul_le_mul_of_nonneg_right (fanAboveHumpCross_zig_step (St m n i) t (m a i) (by omega) (m (!a) i) (by omega) (n (i + 1)) (by omega) g1 F) v0
    have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
    have q := lr (p := 1) (by omega)
    simp only [fanAboveHumpEvenGo]
    generalize (if t then (1 : ℤ) else 2) = g at *
    push_cast at l1 l2 q k' ih ⊢
    linear_combination l1 + l2 + q + k' / 80 + ih

/-! ### The price of a walk against a tour -/

/-- **The tail**: what the walk pays behind the crossing of gap `x + 1`. -/
theorem fanAboveHumpEven_tail (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * x + 2) (hx : 1 ≤ x) (hyK : y ≤ K) (arr : Bool) (d : ℕ) (hd : x + 1 + d + 1 = y) :
    ∃ md < 3, Go b' d (x + 1) (arr ^^ b) - Si (arr ^^ b) (x + 1) - (fanAboveHumpEvenTimes md : ℝ) * Ru (x + 2) - 39 / 20 * Ah (x + 2) ≤
      ((fanAboveHumpEvenEnd t arr md (Jn (St m n (x + 1)) (n (x + 2)) (m b (x + 1)) (m (!b) (x + 1))) (m b (x + 1)) (m (!b) (x + 1)) (n (x + 2)) * 2 ^ x : ℤ) : ℝ) / 80 := by
  have z : Sz K (x + 2) = 2 ^ x := by simp only [fanAboveHumpAllSize, show min (x + 2) (K - (x + 2)) = x by omega]
  have T := fanAboveHumpAll_state_succ m n b (x + 1)
  cases d with
  | zero =>
    obtain ⟨e, he⟩ : ∃ e, e = if (arr ^^ b) = b' then 1 else 0 := ⟨_, rfl⟩
    have e2 : e < 2 := by rw [he]; split_ifs <;> omega
    have h0 := fanAboveHumpAll_par u (arr ^^ b) (x + 1)
    rw [ite_eq_right (by omega), show (if (arr ^^ b) = b' ∧ x + 1 + 1 = y then 1 else 0) = e by rw [he]; simp [show x + 1 + 1 = y by omega]] at h0
    change (n (x + 2) + m (arr ^^ b) (x + 1) + m (arr ^^ b) (x + 2) + 0 + e) % 2 = 0 at h0
    have er : (if (arr ^^ b) = b' then Ru (x + 1 + 1) else 0) = (e : ℝ) * Ru (x + 1 + 1) := by rw [he]; split_ifs <;> simp
    have R := fanAboveHumpEven_right h u n2 m2 (by omega) (arr ^^ b) (K - (x + 2) - 1) (x + 2) (by omega) (by omega) (by omega)
    rw [fanAboveHumpAll_odd (show m (arr ^^ b) (x + 2) % 2 = (m (arr ^^ b) (x + 1) + n (x + 2) + e) % 2 by omega), T, z] at R
    refine ⟨e, by omega, ?_⟩
    simp only [fanAboveHumpEvenGo, fanAboveHumpEvenEnd, fanAboveHumpEvenTimes]
    rw [er, ite_eq_right (show ¬e = 2 by omega), ite_eq_right (show ¬e = 2 by omega)]
    have s : m (arr ^^ b) (x + 1) = if arr then m (!b) (x + 1) else m b (x + 1) := by cases arr <;> simp
    rw [s] at R
    linear_combination R
  | succ d =>
    have h0 := fanAboveHumpAll_par u (!(arr ^^ b)) (x + 1)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h0
    change (n (x + 2) + m (!(arr ^^ b)) (x + 1) + m (!(arr ^^ b)) (x + 2) + 0 + 0) % 2 = 0 at h0
    have R := fanAboveHumpEven_zig h u n2 m2 hyK d (x + 2) (!(arr ^^ b)) (by omega) (by omega) (by omega)
    rw [fanAboveHumpAll_odd (show m (!(arr ^^ b)) (x + 2) % 2 = (m (!(arr ^^ b)) (x + 1) + n (x + 2)) % 2 by omega), T, z] at R
    refine ⟨2, by omega, ?_⟩
    simp only [fanAboveHumpEvenGo, fanAboveHumpEvenEnd, fanAboveHumpEvenTimes, ite_true]
    have s : m (!(arr ^^ b)) (x + 1) = if arr then m b (x + 1) else m (!b) (x + 1) := by cases arr <;> simp
    rw [s] at R
    push_cast at R ⊢
    linear_combination R

/-- **The price of a walk against a tour**: a walk that makes the left loop once, uses the links of the middle as given, and then goes on in the zigzag. -/
theorem fanAboveHumpEven_price {la ha lR hR D : ℤ} {p0 pa pb q1 p1 r1 p0' pa' pb' q1' p1' r1' : ℕ} {arr : Bool} (good : FanAboveHumpEvenGood t la ha lR hR p0 pa pb q1 p1 r1 p0' pa' pb' q1' p1' r1' D arr)
    (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * x + 2) (hx : 1 ≤ x) (hyK : y ≤ K) (d : ℕ) (hd : x + 1 + d + 1 = y)
    (a1 : (la : ℝ) / 4 * (((if t then 2 else 1) * 2 ^ x : ℤ) : ℝ) ≤ Si b x) (a2 : Si b x ≤ (ha : ℝ) / 4 * (((if t then 2 else 1) * 2 ^ x : ℤ) : ℝ)) (R1 : (lR : ℝ) / 4 * ((2 * 2 ^ x : ℤ) : ℝ) ≤ Ru (x + 1)) (R2 : Ru (x + 1) ≤ (hR : ℝ) / 4 * ((2 * 2 ^ x : ℤ) : ℝ))
    (test : (p0 : ℝ) * Ru x + pa * Si b x + pb * Si (!b) x + q1 * Ru (x + 1) + p1 * Si b (x + 1) + r1 * Si (!b) (x + 1) ≤ p0' * Ru x + pa' * Si b x + pb' * Si (!b) x + q1' * Ru (x + 1) + p1' * Si b (x + 1) + r1' * Si (!b) (x + 1) + D * 2 ^ x) :
    Bef (Ru) (Si) x + (p0 * Ru x + pa * Si b x + pb * Si (!b) x + q1 * Ru (x + 1) + p1 * Si b (x + 1) + r1 * Si (!b) (x + 1)) + (Go b' d (x + 1) (arr ^^ b) - Si (arr ^^ b) (x + 1)) ≤ 39 / 20 * fanStatesCost K c w m n := by
  obtain ⟨md, hmd, tail⟩ := fanAboveHumpEven_tail h u n2 m2 hK hx hyK arr d hd
  obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, by omega⟩
  have past := fanAboveHumpEven_past h u n2 m2 (by omega) (by omega) i (by omega)
  have z0 : Sz K (i + 1) = 2 ^ (i + 1) := by simp only [fanAboveHumpAllSize, show min (i + 1) (K - (i + 1)) = i + 1 by omega]
  have z1 : Sz K (i + 1 + 1) = 2 * 2 ^ (i + 1) := by simp only [fanAboveHumpAllSize, show min (i + 1 + 1) (K - (i + 1 + 1)) = i + 1 + 1 by omega]; ring
  have z2 : Sz K (i + 1 + 2) = 2 ^ (i + 1) := by simp only [fanAboveHumpAllSize, show min (i + 1 + 2) (K - (i + 1 + 2)) = i + 1 by omega]
  have g0 : fanAboveHumpAllGap t K (i + 1) = (if t then 2 else 1) * 2 ^ (i + 1) := by cases t <;> simp [fanAboveHumpAllGap, z0, z1]
  have g1 : fanAboveHumpAllGap t K (i + 1 + 1) = (if t then 1 else 2) * 2 ^ (i + 1) := by cases t <;> simp [fanAboveHumpAllGap, z1, z2]
  have v0 : (0 : ℤ) ≤ 2 ^ (i + 1) := by positivity
  have gp := fanAboveHumpAll_gap_par u i
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at gp
  have h1 := fanAboveHumpAll_par u b i
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)] at h1
  have h2 := fanAboveHumpAll_par u (!b) i
  rw [ite_eq_right (by simp), ite_eq_right (by omega)] at h2
  have h3 := fanAboveHumpAll_par u b (i + 1)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h3
  have h4 := fanAboveHumpAll_par u (!b) (i + 1)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h4
  have e1 : ∀ a, m false i % 2 = m a i % 2 := fun a => by
    cases a
    · rfl
    · omega
  have e2 := e1 b
  have e3 := e1 (!b)
  have F1 := fanAboveHumpAll_fine u (show i + 1 < K by omega) b
  have F2 := fanAboveHumpAll_fine u (show i + 1 + 1 < K by omega) b
  have T1 : St m n (i + 1) = (decide (0 < n (i + 1)) || Jn (St m n i) 0 (m false i) (m true i)) := fanAboveHumpEven_join _ _ _ _
  have T2 := fanAboveHumpAll_state_succ m n b (i + 1)
  rw [T2, T1] at F2 tail
  rw [T1] at F1
  rw [← fanAboveHumpAll_odd (Nat.mod_mod (m false i) 2), z0] at past
  have b1 := m2 b (i + 1)
  have b2 := m2 (!b) (i + 1)
  have b3 := m2 b (i + 1 + 1)
  have b4 := m2 (!b) (i + 1 + 1)
  have b5 := n2 (i + 1)
  have b6 := n2 (i + 1 + 1)
  have b7 := n2 (i + 1 + 2)
  have near : ∀ {S : ℤ} {ω : ℝ}, (S : ℝ) ≤ ω ∧ ω ≤ 15 / 4 * S → ((4 : ℤ) : ℝ) / 4 * S ≤ ω ∧ ω ≤ ((15 : ℤ) : ℝ) / 4 * S := fun h => ⟨by push_cast; linarith [h.1], by push_cast; exact h.2⟩
  have H0 := near (h.1 (i + 1) (by omega))
  have H2 := near (h.1 (i + 1 + 2) (by omega))
  have Hb := near (h.2 (!b) (i + 1) (by omega))
  have Hp := near (h.2 b (i + 1 + 1) (by omega))
  have Hq := near (h.2 (!b) (i + 1 + 1) (by omega))
  rw [z0] at H0
  rw [z2] at H2
  rw [g0] at Hb
  rw [g1] at Hp Hq
  have l0 := fun p => fanAboveHumpEven_link p (n (i + 1)) H0.1 H0.2
  have la' := fun p => fanAboveHumpEven_link p (m b (i + 1)) a1 a2
  have lb := fun p => fanAboveHumpEven_link p (m (!b) (i + 1)) Hb.1 Hb.2
  have l1 := fun p => fanAboveHumpEven_link p (n (i + 1 + 1)) R1 R2
  have lp := fun p => fanAboveHumpEven_link p (m b (i + 1 + 1)) Hp.1 Hp.2
  have lq := fun p => fanAboveHumpEven_link p (m (!b) (i + 1 + 1)) Hq.1 Hq.2
  have l2 := fanAboveHumpEven_link (fanAboveHumpEvenTimes md) (n (i + 1 + 2)) H2.1 H2.2
  have C := fanAboveHumpEven_cost (c := c) (w := w) (m := m) (n := n) (show i + 1 ≤ K by omega)
  rw [fanAboveHumpEven_ahead_succ b (show i + 1 < K by omega), fanAboveHumpEven_ahead_succ b (show i + 1 + 1 < K by omega)] at C
  rw [C]
  have key := good md hmd (Jn (St m n i) 0 (m false i) (m true i)) (m false i % 2) (by omega) (n (i + 1)) (by omega) (m b (i + 1)) (by omega) (m (!b) (i + 1)) (by omega) (n (i + 1 + 1)) (by omega) (m b (i + 1 + 1)) (by omega) (m (!b) (i + 1 + 1)) (by omega) (n (i + 1 + 2)) (by omega)
    ⟨by omega, by omega, F1, by omega, by omega, F2⟩
  rcases key with k | k
  · have k' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 (mul_nonpos_of_nonpos_of_nonneg k v0)
    have r0 := l0 p0
    have ra := la' pa
    have rb := lb pb
    have rh := l1 q1
    have rp := lp p1
    have rq := lq r1
    unfold fanAboveHumpEvenMid at k'
    generalize (if t then (2 : ℤ) else 1) = g at *
    generalize (if t then (1 : ℤ) else 2) = g' at *
    push_cast at past tail k' r0 ra rb rh rp rq l2 ⊢
    linear_combination past + tail + k' / 80 + r0 + ra + rb + rh + rp + rq + l2
  · have k' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 (mul_nonpos_of_nonpos_of_nonneg k v0)
    have r0 := l0 p0'
    have ra := la' pa'
    have rb := lb pb'
    have rh := l1 q1'
    have rp := lp p1'
    have rq := lq r1'
    unfold fanAboveHumpEvenMid at k'
    generalize (if t then (2 : ℤ) else 1) = g at *
    generalize (if t then (1 : ℤ) else 2) = g' at *
    push_cast at past tail k' r0 ra rb rh rp rq l2 test ⊢
    linear_combination past + tail + k' / 80 + r0 + ra + rb + rh + rp + rq + l2 + test

/-! ### The walks -/

variable {G : SimpleGraph V} {B : Finset V} {Ok : (Sym2 V → ℝ) → Prop} {p q v z : V}

/-- The zigzag is a walk. -/
theorem fanAboveHumpEven_go_walk (H : RungsLadder G B K c) (b' : Bool) : ∀ d i a, i + d + 1 ≤ K →
    ∃ l, LooksWay G B (c a i) (c b' (i + d + 1)) l ∧ (∀ w, walkWeight w l = fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' d i a) ∧ c a i ∈ l ∧ ∀ e k, i + 1 ≤ k → k ≤ K → c e k ∈ l
  | 0, i, a, hi => by
    have s1 := rungs_pair (H.side a (show i < K by omega))
    by_cases hb : a = b'
    · subst hb
      obtain ⟨M, m1, m2, m3⟩ := longRungs_glue s1 (rungs_pair (H.rung a (show i + 1 ≤ K by omega)))
      obtain ⟨l, l1, l2, l3⟩ := fanAboveHumpTwo_round_walk H (show i + 1 ≤ K by omega) (!a)
      rw [Bool.not_not] at l1
      obtain ⟨N, n1, n2, n3⟩ := longRungs_glue m1 l1
      refine ⟨N, n1, fun w => ?_, (n3 _).2 (Or.inl ((m3 _).2 (Or.inl (by simp)))), fun e k h1 h2 => (n3 _).2 (Or.inr (l3 e k h1 h2))⟩
      rw [n2, m2, l2, rungs_pair_weight, rungs_pair_weight, rungs_rung (c := c) w a]
      simp only [fanAboveHumpEvenGo, ite_true]
      rfl
    · obtain rfl : b' = !a := by revert hb; cases a <;> cases b' <;> simp
      obtain ⟨l, l1, l2, l3⟩ := fanAboveHumpTwo_round_walk H (show i + 1 ≤ K by omega) a
      obtain ⟨N, n1, n2, n3⟩ := longRungs_glue s1 l1
      refine ⟨N, n1, fun w => ?_, (n3 _).2 (Or.inl (by simp)), fun e k h1 h2 => (n3 _).2 (Or.inr (l3 e k h1 h2))⟩
      rw [n2, l2, rungs_pair_weight]
      simp only [fanAboveHumpEvenGo, ite_eq_right hb, add_zero]
      rfl
  | d + 1, i, a, hi => by
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair (H.side a (show i < K by omega))) (rungs_pair (H.rung a (show i + 1 ≤ K by omega)))
    obtain ⟨l, l1, l2, l3, l4⟩ := fanAboveHumpEven_go_walk H b' d (i + 1) (!a) (by omega)
    obtain ⟨N, n1, n2, n3⟩ := longRungs_glue m1 l1
    rw [show i + 1 + d + 1 = i + (d + 1) + 1 by omega] at n1
    refine ⟨N, n1, fun w => ?_, (n3 _).2 (Or.inl ((m3 _).2 (Or.inl (by simp)))), fun e k h1 h2 => (n3 _).2 ?_⟩
    · rw [n2, m2, l2, rungs_pair_weight, rungs_pair_weight, rungs_rung (c := c) w a]
      simp only [fanAboveHumpEvenGo]
      rfl
    · by_cases hk : k = i + 1
      · subst hk
        by_cases he : e = a
        · exact Or.inl ((m3 _).2 (Or.inl (by simp [he])))
        · obtain rfl : e = !a := by revert he; cases a <;> cases e <;> simp
          exact Or.inr l3
      · exact Or.inr (l4 e k (by omega) h2)

/-- A detour from a node of a walk to a neighbour and back. -/
theorem fanAboveHumpEven_detour {l : List V} (h : LooksWay G B p q l) (hv : v ∈ l) (hz : BranchLink G B v z) :
    ∃ M, LooksWay G B p q M ∧ (∀ w, walkWeight w M = walkWeight w l + 2 * w s(v, z)) ∧ z ∈ M ∧ ∀ u ∈ l, u ∈ M := by
  obtain ⟨l1, l2, a1, a2, a3, a4⟩ := fanGrow_split h hv
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue a1 (rungs_pair hz)
  obtain ⟨N, n1, n2, n3⟩ := longRungs_glue m1 (rungs_pair (looks_symm hz))
  obtain ⟨P, p1, p2, p3⟩ := longRungs_glue n1 a2
  refine ⟨P, p1, fun w => ?_, (p3 _).2 (Or.inl ((n3 _).2 (Or.inr (by simp)))), fun u hu => (p3 _).2 (((a4 u).1 hu).imp (fun h => (n3 _).2 (Or.inl ((m3 _).2 (Or.inl h)))) id)⟩
  rw [p2, n2, m2, a3, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := z)]
  ring

/-- The nodes from column `j` on. -/
def FanAboveHumpEvenFrom (c : Bool → ℕ → V) (K j : ℕ) (v : V) : Prop := ∃ e k, j ≤ k ∧ k ≤ K ∧ v = c e k

theorem fanAboveHumpEven_node (H : RungsLadder G B K c) (x : ℕ) (hv : v ∈ B) : (∃ e, ∃ j ≤ x, v = c e j) ∨ FanAboveHumpEvenFrom c K (x + 1) v := by
  obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
  rcases Nat.lt_or_ge x j with h | h
  exacts [Or.inr ⟨a, j, h, hj, rfl⟩, Or.inl ⟨a, j, h, rfl⟩]

/-! ### The rule for `s` in column `n/2 + 1` (the ladder read from its other end) -/

/-- What the robot pays from the side `d` of the middle column on, if it has not seen the other node there. -/
noncomputable def fanAboveHumpEvenStand (K x : ℕ) (b' : Bool) (k : ℕ) (d : Bool) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℝ :=
  if rungsRung c w (x + 1) ≤ 5 * 2 ^ x then rungsRung c w (x + 1) + fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' k (x + 1) (!d)
  else 2 * rungsSide c w (!d) (x + 1) + fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' k (x + 1) d

theorem fanAboveHumpEven_stand (H : RungsLadder G B K c) (k : ℕ) (hk : x + 1 + k + 1 ≤ K) (b' d : Bool) :
    FanAboveEndPlan G B (fun _ => True) (c d (x + 1)) (c b' (x + 1 + k + 1)) (FanAboveHumpEvenFrom c K (x + 1)) (fanAboveHumpEvenStand K x b' k d c) := by
  have L0 : LooksWay G B (c d (x + 1)) (c d (x + 1)) [c d (x + 1)] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ (by omega)⟩
  have w0 : ∀ w : Sym2 V → ℝ, walkWeight w [c d (x + 1)] = 0 := fun w => by simp [walkWeight]
  have cover : ∀ l : List V, c d (x + 1) ∈ l → c (!d) (x + 1) ∈ l → (∀ e k, x + 1 + 1 ≤ k → k ≤ K → c e k ∈ l) → ∀ v, FanAboveHumpEvenFrom c K (x + 1) v → v ∈ l := by
    rintro l h1 h2 h3 v ⟨e, j, j1, j2, rfl⟩
    by_cases hj : j = x + 1
    · subst hj
      cases e <;> cases d <;> assumption
    · exact h3 e j (by omega) j2
  refine fanAboveEnd_after L0 (U₁ := FanAboveHumpEvenFrom c K (x + 1)) (fun ν => ?_) fun v hv => Or.inr hv
  have seen : ∀ w : Sym2 V → ℝ, (True ∧ ∀ e, (∃ z ∈ [c d (x + 1)], z ∈ e) → w e = ν e) → rungsRung c w (x + 1) = rungsRung c ν (x + 1) := fun w hw => hw.2 _ ⟨_, List.mem_singleton_self _, by cases d <;> simp⟩
  by_cases hν : rungsRung c ν (x + 1) ≤ 5 * 2 ^ x
  · obtain ⟨l, l1, l2, l3, l4⟩ := fanAboveHumpEven_go_walk H b' k (x + 1) (!d) hk
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair (H.rung d (show x + 1 ≤ K by omega))) l1
    refine fanAboveEnd_fixed m1 (cover M ((m3 _).2 (Or.inl (by simp))) ((m3 _).2 (Or.inr l3)) fun e k h1 h2 => (m3 _).2 (Or.inr (l4 e k h1 h2))) fun w hw => ?_
    rw [← seen w hw] at hν
    rw [m2, l2, w0, rungs_pair_weight, rungs_rung (c := c) w d, fanAboveHumpEvenStand, ite_eq_left hν, sub_zero]
  · obtain ⟨l, l1, l2, l3, l4⟩ := fanAboveHumpEven_go_walk H b' k (x + 1) d hk
    obtain ⟨M, m1, m2, m3, m4⟩ := fanAboveHumpEven_detour l1 (l4 (!d) (x + 1 + 1) le_rfl (by omega)) (looks_symm (H.side (!d) (show x + 1 < K by omega)))
    refine fanAboveEnd_fixed m1 (cover M (m4 _ l3) m3 fun e k h1 h2 => m4 _ (l4 e k h1 h2)) fun w hw => ?_
    rw [← seen w hw] at hν
    have sw : w s(c (!d) (x + 1 + 1), c (!d) (x + 1)) = rungsSide c w (!d) (x + 1) := congrArg w Sym2.eq_swap
    rw [m2, l2, w0, sw, fanAboveHumpEvenStand, ite_eq_right hν, sub_zero]
    linarith

/-- **What the rule pays**, `s` in column `n/2 + 1`. -/
noncomputable def fanAboveHumpEvenPayFar (K x : ℕ) (b b' : Bool) (k : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℝ :=
  Bef (rungsRung c w) (rungsSide c w) x + if rungsSide c w (!b) x ≤ rungsRung c w x + rungsSide c w b x then rungsSide c w (!b) x + fanAboveHumpEvenStand K x b' k (!b) c w
    else rungsRung c w x + rungsSide c w b x + fanAboveHumpEvenStand K x b' k b c w

/-- **The rule is an online plan**, `s` in column `n/2 + 1`. -/
theorem fanAboveHumpEven_rule_far (H : RungsLadder G B K c) (k : ℕ) (hk : x + 1 + k + 1 ≤ K) (b b' : Bool) :
    FanAboveEndPlan G B (fun _ => True) (c b x) (c b' (x + 1 + k + 1)) (fun v => v ∈ B) (fanAboveHumpEvenPayFar K x b b' k c) := by
  obtain ⟨lb, b1, b2, b3⟩ := fanAboveHumpTwo_around H (show x ≤ K by omega) b
  refine fanAboveEnd_after b1 (U₁ := FanAboveHumpEvenFrom c K (x + 1)) (fun ν => ?_) fun v hv => ?_
  · have at1 : c b x ∈ lb := b3 _ _ le_rfl
    have at2 : c (!b) x ∈ lb := b3 _ _ le_rfl
    have seen : ∀ w : Sym2 V → ℝ, (True ∧ ∀ e, (∃ z ∈ lb, z ∈ e) → w e = ν e) → rungsSide c w (!b) x = rungsSide c ν (!b) x ∧ rungsRung c w x = rungsRung c ν x ∧ rungsSide c w b x = rungsSide c ν b x :=
      fun w hw => ⟨hw.2 _ ⟨_, at2, by simp⟩, hw.2 _ ⟨_, at1, by cases b <;> simp⟩, hw.2 _ ⟨_, at1, by simp⟩⟩
    by_cases hν : rungsSide c ν (!b) x ≤ rungsRung c ν x + rungsSide c ν b x
    · refine fanAboveEnd_after (rungs_pair (H.side (!b) (show x < K by omega))) (U₁ := FanAboveHumpEvenFrom c K (x + 1)) (fun μ => ?_) fun v hv => Or.inr hv
      refine (fanAboveHumpEven_stand H k hk b' (!b)).mono (fun _ _ => trivial) (fun _ h => h) fun w hw => ?_
      obtain ⟨s1, s2, s3⟩ := seen w hw.1
      rw [← s1, ← s2, ← s3] at hν
      rw [fanAboveHumpEvenPayFar, ite_eq_left hν, b2, rungs_pair_weight]
      have : w s(c (!b) x, c (!b) (x + 1)) = rungsSide c w (!b) x := rfl
      linarith
    · have r := H.rung (!b) (show x ≤ K by omega)
      rw [Bool.not_not] at r
      obtain ⟨M, m1, m2, -⟩ := longRungs_glue (rungs_pair r) (rungs_pair (H.side b (show x < K by omega)))
      refine fanAboveEnd_after m1 (U₁ := FanAboveHumpEvenFrom c K (x + 1)) (fun μ => ?_) fun v hv => Or.inr hv
      refine (fanAboveHumpEven_stand H k hk b' b).mono (fun _ _ => trivial) (fun _ h => h) fun w hw => ?_
      obtain ⟨s1, s2, s3⟩ := seen w hw.1
      rw [← s1, ← s2, ← s3] at hν
      have e1 := rungs_rung (c := c) w (!b) x
      rw [Bool.not_not] at e1
      rw [fanAboveHumpEvenPayFar, ite_eq_right hν, b2, m2, rungs_pair_weight, rungs_pair_weight, e1]
      have : w s(c b x, c b (x + 1)) = rungsSide c w b x := rfl
      linarith
  · rcases fanAboveHumpEven_node H x hv with ⟨e, j, h1, rfl⟩ | h
    exacts [Or.inl (b3 e j h1), Or.inr h]

/-! ### The rule for `s` in column `n/2 - 1` -/

/-- **What the rule pays**, `s` in column `n/2 - 1`. -/
noncomputable def fanAboveHumpEvenPayNear (K x : ℕ) (b b' : Bool) (k : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℝ :=
  if rungsSide c w b x ≤ 11 / 4 * 2 ^ x then
    2 * rungsSide c w b x + Bef (rungsRung c w) (rungsSide c w) x + rungsSide c w (!b) x + if rungsSide c w (!b) (x + 1) ≤ rungsRung c w (x + 1) + rungsSide c w b (x + 1) - 2 * 2 ^ x then fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' k (x + 1) (!b)
      else rungsRung c w (x + 1) + fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' k (x + 1) b
  else Bef (rungsRung c w) (rungsSide c w) x + rungsSide c w (!b) x + (if rungsRung c w (x + 1) ≤ rungsSide c w (!b) x + rungsRung c w x + rungsSide c w b x then rungsRung c w (x + 1) else rungsSide c w (!b) x + rungsRung c w x + rungsSide c w b x) + fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' k (x + 1) b

/-- **The rule is an online plan**, `s` in column `n/2 - 1`. -/
theorem fanAboveHumpEven_rule_near (H : RungsLadder G B K c) (k : ℕ) (hk : x + 1 + k + 1 ≤ K) (b b' : Bool) :
    FanAboveEndPlan G B (fun _ => True) (c b x) (c b' (x + 1 + k + 1)) (fun v => v ∈ B) (fanAboveHumpEvenPayNear K x b b' k c) := by
  have back : ∀ (w : Sym2 V → ℝ) a, w s(c a (x + 1), c a x) = rungsSide c w a x := fun w a => congrArg w Sym2.eq_swap
  have forth : ∀ (w : Sym2 V → ℝ) a, w s(c a x, c a (x + 1)) = rungsSide c w a x := fun w a => rfl
  have rungb : ∀ (w : Sym2 V → ℝ) j, w s(c (!b) j, c b j) = rungsRung c w j := fun w j => by have := rungs_rung (c := c) w (!b) j; rwa [Bool.not_not] at this
  have rb : ∀ j ≤ K, BranchLink G B (c (!b) j) (c b j) := fun j hj => by have := H.rung (!b) hj; rwa [Bool.not_not] at this
  obtain ⟨lb, b1, b2, b3⟩ := fanAboveHumpTwo_around H (show x ≤ K by omega) b
  obtain ⟨Lq, q1, q2, q3⟩ := longRungs_glue b1 (rungs_pair (H.side (!b) (show x < K by omega)))
  obtain ⟨gq, i1, i2, i3, i4⟩ := fanAboveHumpEven_go_walk H b' k (x + 1) (!b) hk
  obtain ⟨gp, j1, j2, j3, j4⟩ := fanAboveHumpEven_go_walk H b' k (x + 1) b hk
  obtain ⟨gr, k1, k2, k3⟩ := longRungs_glue (rungs_pair (rb (x + 1) (by omega))) j1
  have L0 : LooksWay G B (c b x) (c b x) [c b x] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ (by omega)⟩
  have w0 : ∀ w : Sym2 V → ℝ, walkWeight w [c b x] = 0 := fun w => by simp [walkWeight]
  refine fanAboveEnd_after L0 (U₁ := fun v => v ∈ B) (fun ν => ?_) fun v hv => Or.inr hv
  have seen : ∀ w : Sym2 V → ℝ, (True ∧ ∀ e, (∃ z ∈ [c b x], z ∈ e) → w e = ν e) → rungsSide c w b x = rungsSide c ν b x := fun w hw => hw.2 _ ⟨_, List.mem_singleton_self _, by simp⟩
  by_cases hν : rungsSide c ν b x ≤ 11 / 4 * 2 ^ x
  · obtain ⟨A, a1, a2, a3⟩ := longRungs_glue (rungs_pair (H.side b (show x < K by omega))) (rungs_pair (looks_symm (H.side b (show x < K by omega))))
    obtain ⟨P, p1, p2, p3⟩ := longRungs_glue a1 q1
    have atp : c b (x + 1) ∈ P := (p3 _).2 (Or.inl ((a3 _).2 (Or.inl (by simp))))
    have atq : c (!b) (x + 1) ∈ P := (p3 _).2 (Or.inr ((q3 _).2 (Or.inr (by simp))))
    refine fanAboveEnd_after p1 (U₁ := FanAboveHumpEvenFrom c K (x + 1 + 1)) (fun μ => ?_) fun v hv => ?_
    · have see : ∀ w : Sym2 V → ℝ, (∀ e, (∃ z ∈ P, z ∈ e) → w e = μ e) → rungsSide c w (!b) (x + 1) = rungsSide c μ (!b) (x + 1) ∧ rungsRung c w (x + 1) = rungsRung c μ (x + 1) ∧ rungsSide c w b (x + 1) = rungsSide c μ b (x + 1) :=
        fun w hw => ⟨hw _ ⟨_, atq, by simp⟩, hw _ ⟨_, atp, by cases b <;> simp⟩, hw _ ⟨_, atp, by simp⟩⟩
      by_cases hμ : rungsSide c μ (!b) (x + 1) ≤ rungsRung c μ (x + 1) + rungsSide c μ b (x + 1) - 2 * 2 ^ x
      · refine fanAboveEnd_fixed i1 (fun v ⟨e, j, h1, h2, h3⟩ => h3 ▸ i4 e j h1 h2) fun w hw => ?_
        obtain ⟨s1, s2, s3⟩ := see w hw.2
        rw [← s1, ← s2, ← s3] at hμ
        rw [← seen w hw.1] at hν
        rw [i2, p2, a2, q2, b2, w0, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, back w b, forth w b, forth w (!b), fanAboveHumpEvenPayNear, ite_eq_left hν, ite_eq_left hμ]
        linarith
      · refine fanAboveEnd_fixed k1 (fun v ⟨e, j, h1, h2, h3⟩ => h3 ▸ (k3 _).2 (Or.inr (j4 e j h1 h2))) fun w hw => ?_
        obtain ⟨s1, s2, s3⟩ := see w hw.2
        rw [← s1, ← s2, ← s3] at hμ
        rw [← seen w hw.1] at hν
        rw [k2, j2, p2, a2, q2, b2, w0, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, back w b, forth w b, forth w (!b), rungb w, fanAboveHumpEvenPayNear, ite_eq_left hν, ite_eq_right hμ]
        linarith
    · rcases fanAboveHumpEven_node H x hv with ⟨e, j, h1, rfl⟩ | ⟨e, j, h1, h2, rfl⟩
      · exact Or.inl ((p3 _).2 (Or.inr ((q3 _).2 (Or.inl (b3 e j h1)))))
      · by_cases hj : j = x + 1
        · subst hj
          left
          cases e <;> cases b <;> assumption
        · exact Or.inr ⟨e, j, by omega, h2, rfl⟩
  · have at1 : c b x ∈ Lq := (q3 _).2 (Or.inl (b3 _ _ le_rfl))
    have at2 : c (!b) x ∈ Lq := (q3 _).2 (Or.inl (b3 _ _ le_rfl))
    have atq : c (!b) (x + 1) ∈ Lq := (q3 _).2 (Or.inr (by simp))
    refine fanAboveEnd_after q1 (U₁ := fun v => v = c b (x + 1) ∨ FanAboveHumpEvenFrom c K (x + 1 + 1) v) (fun μ => ?_) fun v hv => ?_
    · have see : ∀ w : Sym2 V → ℝ, (∀ e, (∃ z ∈ Lq, z ∈ e) → w e = μ e) → rungsRung c w (x + 1) = rungsRung c μ (x + 1) ∧ rungsSide c w (!b) x = rungsSide c μ (!b) x ∧ rungsRung c w x = rungsRung c μ x ∧ rungsSide c w b x = rungsSide c μ b x :=
        fun w hw => ⟨hw _ ⟨_, atq, by cases b <;> simp⟩, hw _ ⟨_, at2, by simp⟩, hw _ ⟨_, at1, by cases b <;> simp⟩, hw _ ⟨_, at1, by simp⟩⟩
      by_cases hμ : rungsRung c μ (x + 1) ≤ rungsSide c μ (!b) x + rungsRung c μ x + rungsSide c μ b x
      · refine fanAboveEnd_fixed k1 (fun v hv => ?_) fun w hw => ?_
        · rcases hv with rfl | ⟨e, j, h1, h2, rfl⟩
          exacts [(k3 _).2 (Or.inr j3), (k3 _).2 (Or.inr (j4 e j h1 h2))]
        · obtain ⟨s1, s2, s3, s4⟩ := see w hw.2
          rw [← s1, ← s2, ← s3, ← s4] at hμ
          rw [← seen w hw.1] at hν
          rw [k2, j2, q2, b2, w0, rungs_pair_weight, rungs_pair_weight, forth w (!b), rungb w, fanAboveHumpEvenPayNear, ite_eq_right hν, ite_eq_left hμ]
          linarith
      · obtain ⟨A, a1, a2, a3⟩ := longRungs_glue (rungs_pair (looks_symm (H.side (!b) (show x < K by omega)))) (rungs_pair (rb x (by omega)))
        obtain ⟨C, c1, c2, c3⟩ := longRungs_glue a1 (rungs_pair (H.side b (show x < K by omega)))
        obtain ⟨D, d1, d2, d3⟩ := longRungs_glue c1 j1
        refine fanAboveEnd_fixed d1 (fun v hv => ?_) fun w hw => ?_
        · rcases hv with rfl | ⟨e, j, h1, h2, rfl⟩
          exacts [(d3 _).2 (Or.inr j3), (d3 _).2 (Or.inr (j4 e j h1 h2))]
        · obtain ⟨s1, s2, s3, s4⟩ := see w hw.2
          rw [← s1, ← s2, ← s3, ← s4] at hμ
          rw [← seen w hw.1] at hν
          rw [d2, c2, a2, j2, q2, b2, w0, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, back w (!b), forth w b, forth w (!b), rungb w, fanAboveHumpEvenPayNear, ite_eq_right hν, ite_eq_right hμ]
          linarith
    · rcases fanAboveHumpEven_node H x hv with ⟨e, j, h1, rfl⟩ | ⟨e, j, h1, h2, rfl⟩
      · exact Or.inl ((q3 _).2 (Or.inl (b3 e j h1)))
      · by_cases hj : j = x + 1
        · subst hj
          by_cases he : e = b
          · exact Or.inr (Or.inl (by rw [he]))
          · obtain rfl : e = !b := by revert he; cases b <;> cases e <;> simp
            exact Or.inl atq
        · exact Or.inr (Or.inr ⟨e, j, by omega, h2, rfl⟩)

/-! ### The plans -/

/-- **The rule against a tour**, `s` in column `n/2 - 1`. -/
theorem fanAboveHumpEven_near_le (h : FanAboveHumpAllNear false K c w) (u : FanAboveHumpUse K (b, x) (b', x + 1 + k + 1) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * x + 2) (hx : 1 ≤ x) (hyK : x + 1 + k + 1 ≤ K) :
    fanAboveHumpEvenPayNear K x b b' k c w ≤ 39 / 20 * fanStatesCost K c w m n := by
  have z0 : Sz K x = 2 ^ x := by simp only [fanAboveHumpAllSize, show min x (K - x) = x by omega]
  have z1 : Sz K (x + 1) = 2 * 2 ^ x := by simp only [fanAboveHumpAllSize, show min (x + 1) (K - (x + 1)) = x + 1 by omega]; ring
  have Ha := h.2 b x (by omega)
  have HR := h.1 (x + 1) (by omega)
  rw [show fanAboveHumpAllGap false K x = 2 ^ x from z0] at Ha
  rw [z1] at HR
  push_cast at Ha HR
  unfold fanAboveHumpEvenPayNear
  split_ifs with e1 e2 e2
  · have := fanAboveHumpEven_price fanAboveHumpEven_good_light.1 h u n2 m2 hK hx hyK k rfl (by push_cast; norm_num; exact Ha.1) (by push_cast; norm_num; linarith) (by push_cast; linarith [HR.1]) (by push_cast; linarith [HR.2]) (by push_cast; linarith)
    rw [Bool.true_xor] at this
    push_cast at this
    linarith
  · have := fanAboveHumpEven_price fanAboveHumpEven_good_light.2 h u n2 m2 hK hx hyK k rfl (by push_cast; norm_num; exact Ha.1) (by push_cast; norm_num; linarith) (by push_cast; linarith [HR.1]) (by push_cast; linarith [HR.2]) (by push_cast; linarith)
    rw [Bool.false_xor] at this
    push_cast at this
    linarith
  · have := fanAboveHumpEven_price fanAboveHumpEven_good_heavy.1 h u n2 m2 hK hx hyK k rfl (by push_cast; norm_num; linarith) (by push_cast; norm_num; linarith [Ha.2]) (by push_cast; linarith [HR.1]) (by push_cast; linarith [HR.2]) (by push_cast; linarith)
    rw [Bool.false_xor] at this
    push_cast at this
    linarith
  · have := fanAboveHumpEven_price fanAboveHumpEven_good_heavy.2 h u n2 m2 hK hx hyK k rfl (by push_cast; norm_num; linarith) (by push_cast; norm_num; linarith [Ha.2]) (by push_cast; linarith [HR.1]) (by push_cast; linarith [HR.2]) (by push_cast; linarith)
    rw [Bool.false_xor] at this
    push_cast at this
    linarith

/-- **The rule against a tour**, `s` in column `n/2 + 1`, the ladder read from its other end. -/
theorem fanAboveHumpEven_far_le (h : FanAboveHumpAllNear true K c w) (u : FanAboveHumpUse K (b, x) (b', x + 1 + k + 1) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * x + 2) (hx : 1 ≤ x) (hyK : x + 1 + k + 1 ≤ K) :
    fanAboveHumpEvenPayFar K x b b' k c w ≤ 39 / 20 * fanStatesCost K c w m n := by
  have z1 : Sz K (x + 1) = 2 * 2 ^ x := by simp only [fanAboveHumpAllSize, show min (x + 1) (K - (x + 1)) = x + 1 by omega]; ring
  have Ha := h.2 b x (by omega)
  have HR := h.1 (x + 1) (by omega)
  rw [show fanAboveHumpAllGap true K x = 2 * 2 ^ x from z1] at Ha
  rw [z1] at HR
  push_cast at Ha HR
  unfold fanAboveHumpEvenPayFar fanAboveHumpEvenStand
  rw [Bool.not_not]
  split_ifs with e1 e2 e2
  · have := fanAboveHumpEven_price fanAboveHumpEven_good_rung.1 h u n2 m2 hK hx hyK k rfl (by push_cast; norm_num; linarith [Ha.1]) (by push_cast; norm_num; linarith [Ha.2]) (by push_cast; linarith [HR.1]) (by push_cast; linarith) (by push_cast; linarith)
    rw [Bool.false_xor] at this
    push_cast at this
    linarith
  · have := fanAboveHumpEven_price fanAboveHumpEven_good_detour.1 h u n2 m2 hK hx hyK k rfl (by push_cast; norm_num; linarith [Ha.1]) (by push_cast; norm_num; linarith [Ha.2]) (by push_cast; linarith) (by push_cast; linarith [HR.2]) (by push_cast; linarith)
    rw [Bool.true_xor] at this
    push_cast at this
    linarith
  · have := fanAboveHumpEven_price fanAboveHumpEven_good_rung.2 h u n2 m2 hK hx hyK k rfl (by push_cast; norm_num; linarith [Ha.1]) (by push_cast; norm_num; linarith [Ha.2]) (by push_cast; linarith [HR.1]) (by push_cast; linarith) (by push_cast; linarith)
    rw [Bool.true_xor] at this
    push_cast at this
    linarith
  · have := fanAboveHumpEven_price fanAboveHumpEven_good_detour.2 h u n2 m2 hK hx hyK k rfl (by push_cast; norm_num; linarith [Ha.1]) (by push_cast; norm_num; linarith [Ha.2]) (by push_cast; linarith) (by push_cast; linarith [HR.2]) (by push_cast; linarith)
    rw [Bool.false_xor] at this
    push_cast at this
    linarith

variable [DecidableEq V]

/-- **The plan**: even length, `s` in column `n/2 - 1` or `n/2 + 1`, `t` any node of the other half. -/
theorem fanAboveHumpEven_plan (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear false K c w)
    (hK4 : 4 ≤ K) (hy : y ≤ K) (start : (2 * x + 2 = K ∧ K < 2 * y) ∨ (2 * x = K + 2 ∧ 2 * y < K)) (b b' : Bool) : ∃ W, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) W := by
  rcases start with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, y = x + 1 + k + 1 := ⟨y - x - 2, by omega⟩
    refine fanAboveHumpEqual_modes (fanAboveHumpEven_rule_near H k hy b b') (fun v hv => hv) fun w hw Q hQ => ?_
    obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H (by omega) hy hQ
    exact (fanAboveHumpEven_near_le (h w hw) u n2 m2 h1.symm (by omega) hy).trans (mul_le_mul_of_nonneg_left (hc w (nn w hw)) (by norm_num))
  · obtain ⟨x', rfl⟩ : ∃ x', x = K - x' := ⟨K - x, by omega⟩
    obtain ⟨k, rfl, hy'⟩ : ∃ k, y = K - (x' + 1 + k + 1) ∧ x' + 1 + k + 1 ≤ K := ⟨K - y - x' - 2, by omega, by omega⟩
    refine fanAboveHumpEqual_modes (fanAboveHumpEven_rule_far H.turn k hy' b b') (fun v hv => hv) fun w hw Q hQ => ?_
    obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H.turn (show x' ≤ K by omega) hy' hQ
    exact (fanAboveHumpEven_far_le (fanAboveHumpAll_near_turn (h w hw)) u n2 m2 (by omega) (by omega) hy').trans (mul_le_mul_of_nonneg_left (hc w (nn w hw)) (by norm_num))

/-- **Full-size links, any even `n ≥ 4`, `s` in column `n/2 - 1` or `n/2 + 1`, `t` any node of the other half**: ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpEven_start {n : ℕ} (hn : 4 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hy : y ≤ n) (start : (2 * x + 2 = n ∧ n < 2 * y) ∨ (2 * x = n + 2 ∧ 2 * y < n)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 :=
  fanAboveHumpCross_ratio h1 h2 b b' (by omega) hy (fun e => by rw [Prod.mk.injEq] at e; omega) fun _ _ _ _ H nn near => fanAboveHumpEven_plan H nn near hn hy start b b'

/-- The same as `min ϑ 2 - 1/20`, for `2 < ϑ < 941/251`, where row E2 is open. -/
theorem fanAboveHumpEven_start_below {n : ℕ} (hn : 4 ≤ n) {θ : ℝ} (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hy : y ≤ n) (start : (2 * x + 2 = n ∧ n < 2 * y) ∨ (2 * x = n + 2 ∧ 2 * y < n)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ min θ 2 - 1 / 20 := by
  obtain ⟨I, c, H, hv, -, e1, e2, g1, g2, -, k⟩ := fanAboveHumpEven_start hn (by linarith) (by linarith) b b' hy start
  refine ⟨I, c, H, hv, e1, e2, g1, g2, fun J hJ => ⟨(k J hJ).1, (k J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEven
