module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpEven
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)`, even `n ≥ 4`: `t` in column `n/2 - 1` or `n/2 + 1` and `s` farther out in the other half, ratio `39/20` for all `ϑ ≤ 15/4`

Hub task #8035 (continues `EstimatesFanAboveHumpEven`, #8026), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task is proved in full**: even `n ≥ 4`, `t` in column `n/2 - 1` or `n/2 + 1`, `s` farther out in the other half, one constant below `2` for all `n`.
**Item (2)** (both ends farther out) and **item (3)** (odd `n ≥ 5`) stay open.

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  All lower ends are equal to the sizes, upper ends are `ϑ` times the lower ends, `1 ≤ ϑ ≤ 15/4`.

* `fanAboveHumpEvenFar_start`: `n` even; `t` in column `n/2 + 1` and `s` in a column `≤ n/2 - 2`, or `t` in column `n/2 - 1` and `s` in a column `≥ n/2 + 2`; both on any side: ratio at most `39/20`.
* `fanAboveHumpEvenFar_beside`: with `EstimatesFanAboveHumpEven`, all pairs in different halves with `s` or `t` in column `n/2 - 1` or `n/2 + 1`.
* `fanAboveHumpEvenFar_start_below`: for `2 < ϑ < 941/251` the first bound is `min(ϑ, 2) - 1/20`.

## The rules

Read the ladder so that `s` is to the left of `t` (from its other end if `t` is in column `n/2 - 1`).  In the column of `s`, the *left loop* from `s` around column `0` to the other node of this column takes the place of the rung when the robot first goes to the other side.

*Column by column* (`fanAboveHumpEvenFarRun`).  The robot comes to a column `j`, visits its other node over the rung, and leaves the column over the side link there, or over the rung and the side link on the side where it came, whichever is cheaper (if the ladder is read from its other end, the first way must be cheaper by `5/4 · 2 ^ j`, see `fanAboveHumpEvenFarOff`).

*`t` in column `n/2 + 1`* (`fanAboveHumpEvenFarEnd`).  The rule above stops in column `i = n/2 - 2`, on a side `a`.  Let `S = 2 ^ i`.
* First to `(a, i + 1)`.  If `t` is on the side `a`, and the side link from here to column `i + 2` is at most `4 S`, or at most `5 S` while rung `i + 1` is at least `4 S`: on to `(a, i + 2)`, back to `(a, i)`, to the other side, and there along the columns `i + 1`, `i + 2` to column `i + 3`.
* If not: back to `(a, i)`, to the other side, along it to column `i + 2 = n/2`, and to the last node `(a, i + 2)` by the cheapest of three known ways (`fanAboveHumpEvenFarBack`: the rung, around over rung `i + 1`, or around over rung `i`).  From here over the side link on the side `a`, or back and over the side link on the other side, whichever is cheaper; the first way gets the offset `-17/2 S` if `t` is on the side `a`, otherwise `2 S` or `5 S` (rung `n/2` at most `9 S`, or not).

*`t` in column `n/2 - 1`* (`fanAboveHumpEvenFarTurn`).  The rule above goes on up to the middle column.  There, if the rung is at most `2` times its size (`t` on the side `a` where the robot stands) or `13/10` times its size (`t` on the other side), over the rung, and to the next column on one of the two sides by a test with offset `-3 · 2 ^ (n/2)` or `2 · 2 ^ (n/2)`.  If the rung is dearer: straight on, with a detour from column `n/2 + 1` to the missing node and back.

In both cases the walk ends with the round trip over the last column.

## Proof

The excess of a walk over a tour (walk minus `39/20` times tour) is counted link by link in units of `1/400` of the sizes, and a tour is read column by column with a state: the parity of its passages, and whether its part so far joins the two sides (`EstimatesFanAboveHumpAll`).
* *One check for all steps.*  `fanAboveHumpEvenFarGood` goes through all ways in which a tour can pass `L + 1` columns, and asks for each: one of the walks in a list has no positive excess.  `fanAboveHumpEvenFar_price` turns the check into a bound for the walk that was taken, if the tests say that it is not dearer than any walk in the list, up to an offset.
* *The past.*  The excess stays below a fixed vector (`fanAboveHumpEvenFarPhi`) times `2 ^ j`, for all `j` up to the middle.  The left loop at `s` is counted as one passage of the rung, so that `s` needs no case of its own.
* *The end.*  Three columns (`t` in column `n/2 + 1`) or one column (`t` in column `n/2 - 1`), the same check, with the bound for the round trip behind (`fanAboveHumpEven_right`).

All finite checks are proofs by the kernel (`decide +kernel`); they do not depend on `n`.

## By computation (no theorem rests on this)

Local C++ and Python searches, about 35 CPU-minutes in total by estimate, not measured (the task allows 30): games on two or three columns with a few weights for each link, and a search for short rules.
* They suggested the rules above.
* *Item (2)*: with the bound for the fixed zigzag behind column `n/2 + 1` (as in `EstimatesFanAboveHumpEven`) and this rule column by column, no rule with at most two tests on three columns passed the check (the search with three tests was stopped by its time limit).  Games on weights `1, 2, 15/4` had a positive value about `0.2 · 2 ^ (n/2)` for ratio `2` when read as given, and a negative value when read from the other end.  This says something about this method only.

## Status

"Ladder" means `RungsLadder`; "passages" means `FanAboveHumpUse`, with at most two passages of each link; "near" means `FanAboveHumpAllNear`: weights between the size and `15/4` times the size; "plan" means `ModesPlan`; "past" means `FanAboveHumpEvenFarPast`; "far" means `s` at least two columns before the middle and `t` in the column behind it, or the same from the other end.

| source | Lean | status |
|---|---|---|
| (none) excess and price of a list of links, bounds for them, links and passages of some columns | `fanAboveHumpEvenFarEx`, `…Sum`, `…Pay`, `FanAboveHumpEvenFarNear`, `fanAboveHumpEvenFarLinks`, `…Count` | DEFINED |
| (none) the check | `fanAboveHumpEvenFarWalk`, `…Good` | DEFINED |
| (none) one link, a list of links | `fanAboveHumpEvenFar_link`, `…_sum` | PROVED (hypotheses: the weights are within the bounds; lists of the same length) |
| (none) passages before a column; lengths; a small number | `fanAboveHumpEvenFar_gone`, `…_count`, `…_three` | PROVED (no hypotheses; `k ≤ 2` for `…_three`) |
| (none) each tour is one of the checked ways | `fanAboveHumpEvenFar_walk` | PROVED (hypotheses: passages, `x ≤ j`, `j + L < y ≤ K`, parities and state at column `j`, the check) |
| (none) the bound for the past | `FanAboveHumpEvenFarPast` | DEFINED |
| (none) **price of a walk against a tour** | `fanAboveHumpEvenFar_price` | PROVED (CONDITIONAL: the check, the past, the tests; also passages, bounds for the links, `x ≤ j`, `j + L < y ≤ K`) |
| (none) the tables | `fanAboveHumpEvenFarPhi`, `…Off`, `…Tail`, `…One`, `…Three`, `…Mid`, `…Ways` | DEFINED |
| (none) the finite checks | `fanAboveHumpEvenFar_good_step`, `…_good_start`, `…_good_tail`, `…_good_fixed`, `…_good_same`, `…_good_other`, `…_good_rung`, `…_good_detour` | PROVED (finite checks by the kernel) |
| (none) what the rules pay | `fanAboveHumpEvenFarRun`, `…Back`, `…Last`, `FanAboveHumpEvenFarOn`, `fanAboveHumpEvenFarEnd`, `…Turn` | DEFINED |
| (none) sizes near the middle | `fanAboveHumpEvenFar_near_rung`, `…_near_side`, `…_near_mid`, `…_end_near` | PROVED (hypotheses: near, the column is not behind the middle; `K = 2 (i + 1)` for `…_near_mid`; `K = 2 (i + 2)` and bounds for three links for `…_end_near`) |
| (none) the past at `s`; one column; all columns | `fanAboveHumpEvenFar_start_past`, `…_step`, `…_run` | PROVED (hypotheses: near, passages, columns up to the middle and before `y`; `…_step`: the past; `…_run`: CONDITIONAL on the bound for the end of the rule) |
| (none) the part behind the middle gap | `fanAboveHumpEvenFar_tail`, `…_end_fin` | PROVED (CONDITIONAL: the bound up to the middle gap; also near, passages, `K` even, `y = K/2 + 1`) |
| (none) sides | `fanAboveHumpEvenFar_beq`, `…_bne` | PROVED (hypotheses: the sides are equal; different) |
| (none) the last test | `fanAboveHumpEvenFar_end_choice` | PROVED (CONDITIONAL: the past, two checks; also near, passages, `K = 2 (i + 2)`, `x ≤ i`, `Z` at most each of the three ways) |
| (none) **the ends of the rules against a tour** | `fanAboveHumpEvenFar_end_le`, `…_turn_le` | PROVED (hypotheses: near (for `…_turn_le` read from the other end), passages, the past, `K = 2 (i + 2)` and `x ≤ i`; `K = 2 (i + 1)`, `1 ≤ i` and `x ≤ i + 1`) |
| (none) walks and links | `fanAboveHumpEvenFar_cons`, `…_ends`, `…_split`, `…_rung_back`, `…_side_back`, `…_side_on`, `…_link_back`, `…_back_walk` | PROVED (hypotheses: a link before a walk; a walk; a node behind a column; ladder and a column of it for the last two) |
| (none) plans from a column on | `FanAboveHumpEvenFarAlone`, `FanAboveHumpEvenFarArrive` | DEFINED |
| (none) **the rules are online** | `fanAboveHumpEvenFar_alone`, `…_step_plan`, `…_run_plan`, `…_turn_plan`, `…_end_plan`, `…_from_start` | PROVED (hypotheses: ladder, the columns exist; `…_alone`, `…_step_plan`, `…_run_plan`, `…_from_start`: a plan for the rest) |
| (none) **the plan** | `fanAboveHumpEvenFar_plan` | PROVED (hypotheses: ladder, weights `≥ 0` and near, `K = 2 M`, `x ≤ K`, far) |
| (none) **item (1)** | `fanAboveHumpEvenFar_start` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, `x ≤ n`, far, which forces `n` even and `n ≥ 4`) |
| (none) one end beside the middle column | `fanAboveHumpEvenFar_beside` | PROVED (hypotheses: `4 ≤ n`, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, different halves, `x` or `y` equal to `n/2 - 1` or `n/2 + 1` with `n` even) |
| (none) item (1) as `min θ 2 - 1/20` | `fanAboveHumpEvenFar_start_below` | PROVED (hypotheses: `2 < θ < 941/251`, `x ≤ n`, far) |
| (none) items (2) and (3) | none | NOT STATED: no rule, no lower bound for `ϑ > 5997/1990` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Full-size links, even `n ≥ 6`, `s` and `t` in different halves, neither of them in column `n/2 - 1` or `n/2 + 1`**, and for `n = 4` the pairs with `s`, `t` in the columns `0` and `4`, `5997/1990 < ϑ ≤ 15/4`: no rule and no lower bound (item (2) of the task).
2. **Full-size links, odd `n ≥ 5`, `s` and `t` in different halves, neither of them in column `(n - 1)/2` or `(n + 1)/2`**, `5997/1990 < ϑ ≤ 15/4`: no rule and no lower bound (item (3) of the task; not attempted here).
3. **A lower bound for every rule** at some `ϑ < 941/251`, or a family that forces ratios near `2`.
4. **Side links shorter than the size** for `n ≥ 3`, below `1990/5997 ϑ` times the size, or at all for `ϑ > 5997/1990`; for `n = 2` the configuration left out in `EstimatesFanAboveHumpLong`; two short side links in the same gap; rungs with other lower ends than the sizes.
5. `ϑ > 15/4`.
6. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`).
7. The case `s = t`, and the ladder with one column (`n = 0`).
8. The constant `39/20`, the thresholds and the offsets are not optimised.
9. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenFar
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEven

local notation "Sz" => fanAboveHumpAllSize
local notation "Od" => fanAboveHumpAllOdd
local notation "Jn" => fanAboveHumpAllJoin
local notation "Fi" => fanAboveHumpAllFine
local notation "St" => fanAboveHumpAllState
local notation "Rc" => fanAboveHumpCrossRight
local notation "Bef" => fanAboveHumpTwoBefore
local notation "Beh" => fanAboveHumpTwoBehind

/-! ### Lists of links and the check -/

/-- Excess of a link in units of `1/400` of its size, if its weight is between `l/20` and `h/20` times the size: the walk uses it `p` times, the tour `k` times. -/
def fanAboveHumpEvenFarEx (l h : ℤ) (p k : ℕ) : ℤ := if 39 * k < 20 * p then h * (20 * p - 39 * k) else l * (20 * p - 39 * k)
/-- Excess of a list of links, each given by its size and the two bounds for its weight. -/
def fanAboveHumpEvenFarSum : List (ℤ × ℤ × ℤ) → List ℕ → List ℕ → ℤ
  | r :: R, p :: P, k :: Q => r.1 * fanAboveHumpEvenFarEx r.2.1 r.2.2 p k + fanAboveHumpEvenFarSum R P Q
  | _, _, _ => 0
/-- Price of a list of links with the number of passages of each. -/
noncomputable def fanAboveHumpEvenFarPay : List ℝ → List ℕ → ℝ
  | w :: W, p :: P => p * w + fanAboveHumpEvenFarPay W P
  | _, _ => 0
/-- The bounds hold for these weights, in units of `S`. -/
def FanAboveHumpEvenFarNear (S : ℝ) (R : List (ℤ × ℤ × ℤ)) (W : List ℝ) : Prop :=
  List.Forall₂ (fun r w => (r.1 : ℝ) * r.2.1 / 20 * S ≤ w ∧ w ≤ (r.1 : ℝ) * r.2.2 / 20 * S) R W

/-- All ways in which a tour can pass a column and the gap behind it, `L + 1` times; `test` gets the parities of the last gap, whether the sides are joined, and the passages. -/
def fanAboveHumpEvenFarWalk (test : Bool → Bool → Bool → List ℕ → Bool) : ℕ → ℕ → ℕ → Bool → List ℕ → Bool
  | 0, p, q, J, l => [0, 1, 2].all fun k => [0, 1, 2].all fun f => !decide ((p + k + f) % 2 = 0) || [0, 1, 2].all fun g =>
      !(decide ((q + k + g) % 2 = 0) && Fi (decide (0 < k) || J) f g) || test (Od f) (Od g) (Jn (decide (0 < k) || J) 0 f g) (l ++ [k, f, g])
  | L + 1, p, q, J, l => [0, 1, 2].all fun k => [0, 1, 2].all fun f => !decide ((p + k + f) % 2 = 0) || [0, 1, 2].all fun g =>
      !(decide ((q + k + g) % 2 = 0) && Fi (decide (0 < k) || J) f g) || fanAboveHumpEvenFarWalk test L f g (Jn (decide (0 < k) || J) 0 f g) (l ++ [k, f, g])

/-- **The check**: for each tour, one of the walks in the list `A` (passages, offset) has no positive excess; `Φ` bounds the past, `E` the future. -/
def fanAboveHumpEvenFarGood (Φ : Bool → Bool → ℤ) (L : ℕ) (R : List (ℤ × ℤ × ℤ)) (E : Bool → Bool → Bool → ℤ) (A : List (List ℕ × ℤ)) : Bool :=
  (A.all fun p => p.1.length == R.length) && ([false, true].all fun J => [0, 1].all fun o =>
    fanAboveHumpEvenFarWalk (fun f g J' q => A.any fun p => decide (Φ (Od o) J + E f g J' + fanAboveHumpEvenFarSum R p.1 q + p.2 ≤ 0)) L o (1 - o) J [])

theorem fanAboveHumpEvenFar_link {S l h r : ℝ} {l' h' : ℤ} {w : ℝ} (p k : ℕ) (hl : l = l') (hh : h = h') (h1 : r * l / 20 * S ≤ w) (h2 : w ≤ r * h / 20 * S) : (p : ℝ) * w - 39 / 20 * (k * w) ≤ r * (fanAboveHumpEvenFarEx l' h' p k : ℤ) * S / 400 := by
  subst hl hh
  unfold fanAboveHumpEvenFarEx
  split_ifs with c
  · have c' : (39 * k : ℝ) < 20 * p := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 20 * p - 39 * k by linarith)
    push_cast
    linear_combination this / 20
  · have c' : (20 * p : ℝ) ≤ 39 * k := by exact_mod_cast not_lt.1 c
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 39 * k - 20 * p by linarith)
    push_cast
    linear_combination this / 20

theorem fanAboveHumpEvenFar_sum {S : ℝ} {R : List (ℤ × ℤ × ℤ)} {W : List ℝ} (h : FanAboveHumpEvenFarNear S R W) : ∀ P Q : List ℕ, P.length = R.length → Q.length = R.length →
    fanAboveHumpEvenFarPay W P - 39 / 20 * fanAboveHumpEvenFarPay W Q ≤ (fanAboveHumpEvenFarSum R P Q : ℝ) * S / 400 := by
  unfold FanAboveHumpEvenFarNear at h
  induction h with
  | nil => intro P Q _ _; simp [fanAboveHumpEvenFarPay, fanAboveHumpEvenFarSum]
  | @cons r w R W h _ ih =>
    intro P Q hP hQ
    obtain _ | ⟨p, P⟩ := P
    · simp at hP
    obtain _ | ⟨q, Q⟩ := Q
    · simp at hQ
    have i := ih P Q (by simpa using hP) (by simpa using hQ)
    have k := fanAboveHumpEvenFar_link p q rfl rfl h.1 h.2
    simp only [fanAboveHumpEvenFarPay, fanAboveHumpEvenFarSum]
    push_cast at k ⊢
    linear_combination i + k

/-! ### Tours, column by column -/

variable {V : Type} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {K : ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {b b' : Bool} {x y : ℕ} {t : Bool}

/-- The links of the columns `j, …, j + L` and of the gaps behind them: rung, side `a`, side `!a`. -/
def fanAboveHumpEvenFarLinks (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (a : Bool) : ℕ → ℕ → List ℝ
  | 0, j => [rungsRung c w j, rungsSide c w a j, rungsSide c w (!a) j]
  | L + 1, j => rungsRung c w j :: rungsSide c w a j :: rungsSide c w (!a) j :: fanAboveHumpEvenFarLinks c w a L (j + 1)
/-- The passages of these links. -/
def fanAboveHumpEvenFarCount (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (a : Bool) : ℕ → ℕ → List ℕ
  | 0, j => [n j, m a j, m (!a) j]
  | L + 1, j => n j :: m a j :: m (!a) j :: fanAboveHumpEvenFarCount m n a L (j + 1)

local notation "Ru" => rungsRung c w
local notation "Si" => rungsSide c w
local notation "Go" => fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w)
local notation "Gn" => fanAboveHumpEvenGone c w m n

theorem fanAboveHumpEvenFar_gone (a : Bool) : ∀ L j, Gn (j + L + 1) = Gn j + fanAboveHumpEvenFarPay (fanAboveHumpEvenFarLinks c w a L j) (fanAboveHumpEvenFarCount m n a L j)
  | 0, j => by
    rw [add_zero, fanAboveHumpEven_gone_succ]
    cases a <;> simp only [fanAboveHumpEvenFarLinks, fanAboveHumpEvenFarCount, fanAboveHumpEvenFarPay, Bool.not_false, Bool.not_true] <;> ring
  | L + 1, j => by
    rw [show j + (L + 1) + 1 = (j + 1) + L + 1 by omega, fanAboveHumpEvenFar_gone a L (j + 1), fanAboveHumpEven_gone_succ]
    cases a <;> simp only [fanAboveHumpEvenFarLinks, fanAboveHumpEvenFarCount, fanAboveHumpEvenFarPay, Bool.not_false, Bool.not_true] <;> ring

theorem fanAboveHumpEvenFar_count (a : Bool) : ∀ L i j, (fanAboveHumpEvenFarCount m n a L j).length = (fanAboveHumpEvenFarLinks c w a L i).length
  | 0, _, _ => rfl
  | L + 1, i, j => by simp only [fanAboveHumpEvenFarLinks, fanAboveHumpEvenFarCount, List.length_cons, fanAboveHumpEvenFar_count a L (i + 1) (j + 1)]

theorem fanAboveHumpEvenFar_three {k : ℕ} (h : k ≤ 2) : k ∈ [0, 1, 2] := by simp; omega

/-- **A tour is one of the ways that are checked.** -/
theorem fanAboveHumpEvenFar_walk (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) (a : Bool) (test : Bool → Bool → Bool → List ℕ → Bool) :
    ∀ L j p q J l, x ≤ j → j + L < y → (p + n j + m a j) % 2 = 0 → (q + n j + m (!a) j) % 2 = 0 → St m n j = (decide (0 < n j) || J) → fanAboveHumpEvenFarWalk test L p q J l = true →
      ∃ J', St m n (j + L + 1) = (decide (0 < n (j + L + 1)) || J') ∧ test (Od (m a (j + L))) (Od (m (!a) (j + L))) J' (l ++ fanAboveHumpEvenFarCount m n a L j) = true := by
  intro L
  induction L with
  | zero =>
    intro j p q J l hx hj hp hq hJ H
    have F := fanAboveHumpAll_fine u (show j < K by omega) a
    have s := fanAboveHumpAll_state_succ m n a j
    rw [fanAboveHumpEven_join] at s
    refine ⟨_, s, ?_⟩
    rw [hJ] at F ⊢
    have := List.all_eq_true.1 (List.all_eq_true.1 H _ (fanAboveHumpEvenFar_three (n2 j))) _ (fanAboveHumpEvenFar_three (m2 a j))
    simp only [hp, decide_true, Bool.not_true, Bool.false_or] at this
    have := List.all_eq_true.1 this _ (fanAboveHumpEvenFar_three (m2 (!a) j))
    simpa only [hq, F, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, add_zero, fanAboveHumpEvenFarCount] using this
  | succ L ih =>
    intro j p q J l hx hj hp hq hJ H
    have F := fanAboveHumpAll_fine u (show j < K by omega) a
    have s := fanAboveHumpAll_state_succ m n a j
    rw [fanAboveHumpEven_join] at s
    rw [hJ] at F s
    have := List.all_eq_true.1 (List.all_eq_true.1 H _ (fanAboveHumpEvenFar_three (n2 j))) _ (fanAboveHumpEvenFar_three (m2 a j))
    simp only [hp, decide_true, Bool.not_true, Bool.false_or] at this
    have := List.all_eq_true.1 this _ (fanAboveHumpEvenFar_three (m2 (!a) j))
    simp only [hq, F, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
    have h1 := fanAboveHumpAll_par u a j
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1
    have h2 := fanAboveHumpAll_par u (!a) j
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h2
    obtain ⟨J', r1, r2⟩ := ih (j + 1) _ _ _ _ (by omega) (by omega) (by omega) (by omega) s this
    rw [show j + 1 + L = j + (L + 1) by omega] at r1 r2
    refine ⟨J', r1, ?_⟩
    simpa only [fanAboveHumpEvenFarCount, List.append_assoc, List.cons_append, List.nil_append] using r2

/-- **The bound for the past** when the robot stands at the side `a` of column `j`, has finished all earlier columns, and has paid `W`; the crossing of column `j` is not yet paid. -/
def FanAboveHumpEvenFarPast (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (Φ : Bool → Bool → ℤ) (S : ℝ) (a : Bool) (j : ℕ) (W : ℝ) : Prop :=
  ∃ J, St m n j = (decide (0 < n j) || J) ∧ W - 39 / 20 * fanAboveHumpEvenGone c w m n j ≤ (Φ (Od (n j + m a j)) J : ℝ) * S / 400

/-- **The price of a walk against a tour** over the columns `j, …, j + L`. -/
theorem fanAboveHumpEvenFar_price {Φ : Bool → Bool → ℤ} {L : ℕ} {R : List (ℤ × ℤ × ℤ)} {E : Bool → Bool → Bool → ℤ} {A : List (List ℕ × ℤ)} (good : fanAboveHumpEvenFarGood Φ L R E A = true)
    (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) {a : Bool} {j : ℕ} (hx : x ≤ j) (hj : j + L < y) {S W W' : ℝ} (S0 : 0 ≤ S)
    (near : FanAboveHumpEvenFarNear S R (fanAboveHumpEvenFarLinks c w a L j)) (past : FanAboveHumpEvenFarPast c w m n Φ S a j W)
    (test : ∀ p ∈ A, W' ≤ W + fanAboveHumpEvenFarPay (fanAboveHumpEvenFarLinks c w a L j) p.1 + (p.2 : ℝ) * S / 400) :
    ∃ J', St m n (j + L + 1) = (decide (0 < n (j + L + 1)) || J') ∧ W' + (E (Od (m a (j + L))) (Od (m (!a) (j + L))) J' : ℝ) * S / 400 ≤ 39 / 20 * Gn (j + L + 1) := by
  obtain ⟨J, hJ, hW⟩ := past
  obtain ⟨len, good⟩ := (Bool.and_eq_true _ _).mp good
  have g0 := fanAboveHumpAll_gap_par u j
  rw [ite_eq_left (by omega), ite_eq_right (by omega)] at g0
  have g1 : (m a j + m (!a) j) % 2 = 1 := by cases a <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have H := List.all_eq_true.1 (List.all_eq_true.1 good J (by cases J <;> simp)) ((n j + m a j) % 2) (by have := Nat.mod_two_eq_zero_or_one (n j + m a j); simpa using this)
  obtain ⟨J', r1, r2⟩ := fanAboveHumpEvenFar_walk u n2 m2 hy a _ L j _ _ _ _ hx hj (by omega) (by omega) hJ H
  refine ⟨J', r1, ?_⟩
  obtain ⟨p, hp, r⟩ := List.any_eq_true.1 r2
  rw [decide_eq_true_eq, List.nil_append, fanAboveHumpAll_odd (Nat.mod_mod (n j + m a j) 2)] at r
  have lp : p.1.length = R.length := by simpa using List.all_eq_true.1 len p hp
  have k := fanAboveHumpEvenFar_sum near p.1 (fanAboveHumpEvenFarCount m n a L j) lp ((fanAboveHumpEvenFar_count a L j j).trans near.length_eq.symm)
  have r' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 r
  have r'' := mul_nonneg (sub_nonneg.2 r') S0
  have T := test p hp
  rw [fanAboveHumpEvenFar_gone a L j]
  push_cast at r'' ⊢
  linear_combination T + k + hW + r'' / 400

/-! ### The tables -/

/-- Bound for the past in units of `2 ^ j / 400`, for each way to read the ladder (`t`): parity of the last gap on the side where the robot stands, and whether the sides are joined. -/
def fanAboveHumpEvenFarPhi : Bool → Bool → Bool → ℤ
  | false, _, false => 890
  | false, _, true => -440
  | true, false, false => -55
  | true, false, true => -1350
  | true, true, false => 188
  | true, true, true => -1865
/-- Offset of the test behind a finished column, in units of `2 ^ j / 400`. -/
def fanAboveHumpEvenFarOff (t : Bool) : ℤ := if t then -500 else 0
/-- Bound for the future behind the crossing of gap `n/2`, in units of `2 ^ (n/2 - 1) / 400`; `e`: the walk arrives on the side of `t`; then the parity on this side, and whether the sides are joined. -/
def fanAboveHumpEvenFarTail : Bool → Bool → Bool → Bool → ℤ
  | false, false, false, false => -1730
  | false, false, false, true => -240
  | false, false, true, _ => -950
  | false, true, false, _ => 550
  | false, true, true, false => -1330
  | false, true, true, true => 1260
  | true, false, false, false => -1350
  | true, false, false, true => -240
  | true, false, true, _ => -570
  | true, true, false, _ => 930
  | true, true, true, false => -240
  | true, true, true, true => 1260
/-- One column and the gap behind it, before the middle. -/
def fanAboveHumpEvenFarOne (t : Bool) : List (ℤ × ℤ × ℤ) := [(1, 20, 75), (if t then 2 else 1, 20, 75), (if t then 2 else 1, 20, 75)]
/-- The three columns up to the middle, with bounds for the middle gap, rung and last rung. -/
def fanAboveHumpEvenFarThree (r r' a a' z z' : ℤ) : List (ℤ × ℤ × ℤ) :=
  [(1, 20, 75), (1, 20, 75), (1, 20, 75), (2, r, r'), (2, a, a'), (2, 20, 75), (4, z, z'), (4, 20, 75), (4, 20, 75)]
/-- The middle column, read from the other end, with bounds for its rung. -/
def fanAboveHumpEvenFarMid (r r' : ℤ) : List (ℤ × ℤ × ℤ) := [(2, r, r'), (1, 20, 75), (1, 20, 75)]
/-- The compared walks over three columns: leave the middle column on the side `a` (offset `d`), or on the other side (offset `e`). -/
def fanAboveHumpEvenFarWays (d e : ℤ) : List (List ℕ × ℤ) :=
  [([1, 2, 1, 0, 0, 1, 1, 1, 0], d), ([1, 2, 1, 1, 1, 2, 0, 1, 0], d), ([2, 3, 2, 0, 1, 2, 0, 1, 0], d),
    ([1, 2, 1, 0, 0, 1, 2, 0, 1], e), ([1, 2, 1, 1, 1, 2, 1, 0, 1], e), ([2, 3, 2, 0, 1, 2, 1, 0, 1], e),
    ([1, 2, 1, 2, 2, 3, 0, 0, 1], e), ([2, 3, 2, 1, 2, 3, 0, 0, 1], e), ([3, 4, 3, 0, 2, 3, 0, 0, 1], e)]

local notation "Ph" => fanAboveHumpEvenFarPhi
local notation "Tl" => fanAboveHumpEvenFarTail
local notation "Gd" => fanAboveHumpEvenFarGood

/-- One column: over to the other side, or back over the rung. -/
theorem fanAboveHumpEvenFar_good_step : ∀ t : Bool,
    Gd (Ph t) 0 (fanAboveHumpEvenFarOne t) (fun _ g J => -2 * Ph t g J) [([1, 0, 1], 0), ([2, 1, 0], fanAboveHumpEvenFarOff t)] = true ∧
    Gd (Ph t) 0 (fanAboveHumpEvenFarOne t) (fun f _ J => -2 * Ph t f J) [([2, 1, 0], 0), ([1, 0, 1], -fanAboveHumpEvenFarOff t)] = true := by decide +kernel
/-- The past at `s`: the left loop, counted as one passage of the rung. -/
theorem fanAboveHumpEvenFar_good_start : ∀ t o J : Bool, 5 * fanAboveHumpEvenPast t o J - 400 ≤ Ph t (!o) J := by decide +kernel
/-- The future behind the middle gap. -/
theorem fanAboveHumpEvenFar_good_tail : ∀ t J e : Bool, ∀ o < 2, ∀ k < 3,
    fanAboveHumpEvenFarEx 20 75 (if e then 1 else 0) k + 5 * Rc t (Od (o + k + if e then 1 else 0)) (decide (0 < k) || J) ≤ Tl t e (Od o) J := by decide +kernel
/-- The fixed walk over three columns. -/
theorem fanAboveHumpEvenFar_good_fixed :
    Gd (Ph false) 2 (fanAboveHumpEvenFarThree 20 75 20 40 20 75) (fun _ g J => 2 * Tl false false g J) [([1, 2, 1, 0, 2, 1, 0, 0, 1], 0)] = true ∧
    Gd (Ph false) 2 (fanAboveHumpEvenFarThree 40 75 20 50 20 75) (fun _ g J => 2 * Tl false false g J) [([1, 2, 1, 0, 2, 1, 0, 0, 1], 0)] = true := by decide +kernel
/-- The walk with a choice in the middle column, `t` on the side `a`. -/
theorem fanAboveHumpEvenFar_good_same :
    (Gd (Ph false) 2 (fanAboveHumpEvenFarThree 20 40 40 75 20 75) (fun f _ J => 2 * Tl false true f J) (fanAboveHumpEvenFarWays 0 (-3400)) = true ∧
      Gd (Ph false) 2 (fanAboveHumpEvenFarThree 20 40 40 75 20 75) (fun _ g J => 2 * Tl false false g J) (fanAboveHumpEvenFarWays 3400 0) = true) ∧
    Gd (Ph false) 2 (fanAboveHumpEvenFarThree 20 75 50 75 20 75) (fun f _ J => 2 * Tl false true f J) (fanAboveHumpEvenFarWays 0 (-3400)) = true ∧
      Gd (Ph false) 2 (fanAboveHumpEvenFarThree 20 75 50 75 20 75) (fun _ g J => 2 * Tl false false g J) (fanAboveHumpEvenFarWays 3400 0) = true := by decide +kernel
/-- The walk with a choice in the middle column, `t` on the side `!a`. -/
theorem fanAboveHumpEvenFar_good_other :
    (Gd (Ph false) 2 (fanAboveHumpEvenFarThree 20 75 20 75 20 45) (fun f _ J => 2 * Tl false false f J) (fanAboveHumpEvenFarWays 0 800) = true ∧
      Gd (Ph false) 2 (fanAboveHumpEvenFarThree 20 75 20 75 20 45) (fun _ g J => 2 * Tl false true g J) (fanAboveHumpEvenFarWays (-800) 0) = true) ∧
    Gd (Ph false) 2 (fanAboveHumpEvenFarThree 20 75 20 75 45 75) (fun f _ J => 2 * Tl false false f J) (fanAboveHumpEvenFarWays 0 2000) = true ∧
      Gd (Ph false) 2 (fanAboveHumpEvenFarThree 20 75 20 75 45 75) (fun _ g J => 2 * Tl false true g J) (fanAboveHumpEvenFarWays (-2000) 0) = true := by decide +kernel
/-- The middle column, read from the other end, cheap rung. -/
theorem fanAboveHumpEvenFar_good_rung :
    (Gd (fun o J => 2 * Ph true o J) 0 (fanAboveHumpEvenFarMid 20 40) (fun f _ J => Tl true true f J) [([2, 1, 0], 0), ([1, 0, 1], -2400)] = true ∧
      Gd (fun o J => 2 * Ph true o J) 0 (fanAboveHumpEvenFarMid 20 40) (fun _ g J => Tl true false g J) [([1, 0, 1], 0), ([2, 1, 0], 2400)] = true) ∧
    Gd (fun o J => 2 * Ph true o J) 0 (fanAboveHumpEvenFarMid 20 26) (fun f _ J => Tl true false f J) [([2, 1, 0], 0), ([1, 0, 1], 1600)] = true ∧
      Gd (fun o J => 2 * Ph true o J) 0 (fanAboveHumpEvenFarMid 20 26) (fun _ g J => Tl true true g J) [([1, 0, 1], 0), ([2, 1, 0], -1600)] = true := by decide +kernel
/-- The middle column, read from the other end, dear rung: a detour. -/
theorem fanAboveHumpEvenFar_good_detour :
    Gd (fun o J => 2 * Ph true o J) 0 (fanAboveHumpEvenFarMid 40 75) (fun f _ J => Tl true true f J) [([0, 1, 2], 0)] = true ∧
    Gd (fun o J => 2 * Ph true o J) 0 (fanAboveHumpEvenFarMid 26 75) (fun f _ J => Tl true false f J) [([0, 1, 2], 0)] = true := by decide +kernel

/-! ### The rules -/

/-- **Column by column**: what the robot pays from the side `a` of column `j` (this column not finished, all earlier ones finished) over `k` columns, and then `F`. -/
noncomputable def fanAboveHumpEvenFarRun (c : Bool → ℕ → V) (t : Bool) (F : (Sym2 V → ℝ) → ℕ → Bool → ℝ) : ℕ → ℕ → Bool → (Sym2 V → ℝ) → ℝ
  | 0, j, a, w => F w j a
  | k + 1, j, a, w => if rungsSide c w (!a) j ≤ rungsRung c w j + rungsSide c w a j + (fanAboveHumpEvenFarOff t : ℝ) * 2 ^ j / 400 then rungsRung c w j + rungsSide c w (!a) j + fanAboveHumpEvenFarRun c t F k (j + 1) (!a) w
      else 2 * rungsRung c w j + rungsSide c w a j + fanAboveHumpEvenFarRun c t F k (j + 1) a w

/-- The cheapest of three known ways from the side `!a` of column `i + 2` to its side `a`. -/
noncomputable def fanAboveHumpEvenFarBack (c : Bool → ℕ → V) (i : ℕ) (a : Bool) (w : Sym2 V → ℝ) : ℝ :=
  min (rungsRung c w (i + 2)) (rungsSide c w (!a) (i + 1) + min (rungsRung c w (i + 1) + rungsSide c w a (i + 1)) (rungsSide c w (!a) i + rungsRung c w i + rungsSide c w a i + rungsSide c w a (i + 1)))
/-- The offset of the last test. -/
noncomputable def fanAboveHumpEvenFarLast (c : Bool → ℕ → V) (i : ℕ) (b' a : Bool) (w : Sym2 V → ℝ) : ℝ := if a = b' then -17 / 2 else if rungsRung c w (i + 2) ≤ 9 * 2 ^ i then 2 else 5
/-- The robot goes on to the middle column before it turns back. -/
def FanAboveHumpEvenFarOn (c : Bool → ℕ → V) (i : ℕ) (b' a : Bool) (w : Sym2 V → ℝ) : Prop := a = b' ∧ (rungsSide c w a (i + 1) ≤ 4 * 2 ^ i ∨ rungsSide c w a (i + 1) ≤ 5 * 2 ^ i ∧ 4 * 2 ^ i ≤ rungsRung c w (i + 1))

open Classical in
/-- **The last three columns** `i, i + 1, i + 2 = n/2`, from the side `a` of column `i`. -/
noncomputable def fanAboveHumpEvenFarEnd (K : ℕ) (c : Bool → ℕ → V) (b' : Bool) (w : Sym2 V → ℝ) (i : ℕ) (a : Bool) : ℝ :=
  if FanAboveHumpEvenFarOn c i b' a w then
    2 * rungsSide c w a i + 2 * rungsSide c w a (i + 1) + rungsRung c w i + rungsSide c w (!a) i + rungsSide c w (!a) (i + 1) + fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' 0 (i + 2) (!a)
  else 2 * rungsSide c w a i + rungsRung c w i + rungsSide c w (!a) i + rungsSide c w (!a) (i + 1) + fanAboveHumpEvenFarBack c i a w +
    if rungsSide c w a (i + 2) ≤ fanAboveHumpEvenFarBack c i a w + rungsSide c w (!a) (i + 2) + fanAboveHumpEvenFarLast c i b' a w * 2 ^ i then fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' 0 (i + 2) a
      else fanAboveHumpEvenFarBack c i a w + fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' 0 (i + 2) (!a)

/-- **The middle column** `j = n/2`, the ladder read from its other end. -/
noncomputable def fanAboveHumpEvenFarTurn (K : ℕ) (c : Bool → ℕ → V) (b' : Bool) (w : Sym2 V → ℝ) (j : ℕ) (a : Bool) : ℝ :=
  if rungsRung c w j ≤ (if a = b' then 2 else 13 / 10) * 2 ^ j then
    rungsRung c w j + if rungsRung c w j + rungsSide c w a j ≤ rungsSide c w (!a) j + (if a = b' then -3 else 2) * 2 ^ j then rungsRung c w j + fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' 0 j a
      else fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' 0 j (!a)
  else 2 * rungsSide c w (!a) j + fanAboveHumpEvenGo K (rungsRung c w) (rungsSide c w) b' 0 j a

/-! ### The rules against a tour -/

theorem fanAboveHumpEvenFar_near_rung (h : FanAboveHumpAllNear t K c w) {i : ℕ} (hi : 2 * i ≤ K) : (2 : ℝ) ^ i ≤ Ru i ∧ Ru i ≤ 15 / 4 * 2 ^ i := by
  have k := h.1 i (by omega)
  rw [show Sz K i = 2 ^ i by simp only [fanAboveHumpAllSize, show min i (K - i) = i by omega]] at k
  push_cast at k
  exact k

theorem fanAboveHumpEvenFar_near_side (h : FanAboveHumpAllNear t K c w) (a : Bool) {i : ℕ} (hi : 2 * (i + 1) ≤ K) : (if t then 2 else 1) * (2 : ℝ) ^ i ≤ Si a i ∧ Si a i ≤ 15 / 4 * ((if t then 2 else 1) * 2 ^ i) := by
  have k := h.2 a i (by omega)
  rw [show fanAboveHumpAllGap t K i = (if t then 2 else 1) * 2 ^ i by
    cases t
    · simp only [fanAboveHumpAllGap, fanAboveHumpAllSize, Bool.false_eq_true, ite_false, show min i (K - i) = i by omega, one_mul]
    · simp only [fanAboveHumpAllGap, fanAboveHumpAllSize, ite_true, show min (i + 1) (K - (i + 1)) = i + 1 by omega, pow_succ']] at k
  cases t <;> push_cast at k <;> simpa using k

/-- The middle gap. -/
theorem fanAboveHumpEvenFar_near_mid (h : FanAboveHumpAllNear t K c w) (a : Bool) {i : ℕ} (hi : K = 2 * (i + 1)) : (if t then 1 else 2) * (2 : ℝ) ^ i ≤ Si a (i + 1) ∧ Si a (i + 1) ≤ 15 / 4 * ((if t then 1 else 2) * 2 ^ i) := by
  have k := h.2 a (i + 1) (by omega)
  rw [show fanAboveHumpAllGap t K (i + 1) = (if t then 1 else 2) * 2 ^ i by
    cases t
    · simp only [fanAboveHumpAllGap, fanAboveHumpAllSize, Bool.false_eq_true, ite_false, show min (i + 1) (K - (i + 1)) = i + 1 by omega, pow_succ']
    · simp only [fanAboveHumpAllGap, fanAboveHumpAllSize, ite_true, show min (i + 1 + 1) (K - (i + 1 + 1)) = i by omega, one_mul]] at k
  cases t <;> push_cast at k <;> simpa using k

/-- **The past at `s`.** -/
theorem fanAboveHumpEvenFar_start_past (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hxy : x < y) (hx : 2 * x ≤ K) :
    FanAboveHumpEvenFarPast c w m n (Ph t) (2 ^ x) b x (Bef (Ru) (Si) x - Ru x) := by
  have flip : ∀ {p q : ℕ}, (p + q) % 2 = 1 → Od p = !Od q := fun {p q} h => by
    unfold fanAboveHumpAllOdd
    rcases Nat.mod_two_eq_zero_or_one q with e | e
    · simp [e, show p % 2 = 1 by omega]
    · simp [e, show p % 2 = 0 by omega]
  have r := (fanAboveHumpEvenFar_near_rung h hx).1
  cases x with
  | zero =>
    refine ⟨false, (Bool.or_false _).symm, ?_⟩
    have e0 : (n 0 + m b 0) % 2 = 1 := by
      have h := Nat.even_iff.1 (u.even (b, 0))
      simp only [fanStatesDeg, Prod.mk.injEq, ite_true] at h
      rw [ite_eq_right (by omega)] at h
      omega
    have z1 : Bef (Ru) (Si) 0 = Ru 0 := by simp [fanAboveHumpTwoBefore]
    have z2 : Gn 0 = 0 := by simp [fanAboveHumpEvenGone]
    rw [z1, z2, show Od (n 0 + m b 0) = true from decide_eq_true e0]
    cases t <;> simp only [fanAboveHumpEvenFarPhi] <;> norm_num
  | succ i =>
    have p := fanAboveHumpEven_past h u n2 m2 hxy.le hx i (by omega)
    have g0 := fanAboveHumpAll_gap_par u i
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g0
    have h1 := fanAboveHumpAll_par u b i
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)] at h1
    have e : m b i % 2 = m false i % 2 := by cases b <;> omega
    refine ⟨_, fanAboveHumpEven_join _ _ _ _, ?_⟩
    rw [flip (show (n (i + 1) + m b (i + 1) + m false i) % 2 = 1 by omega)]
    have k : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 (fanAboveHumpEvenFar_good_start t (Od (m false i)) (Jn (St m n i) 0 (m false i) (m true i)))
    have k' := mul_le_mul_of_nonneg_right k (show (0 : ℝ) ≤ 2 ^ (i + 1) by positivity)
    rw [show Sz K (i + 1) = 2 ^ (i + 1) by simp only [fanAboveHumpAllSize, show min (i + 1) (K - (i + 1)) = i + 1 by omega]] at p
    push_cast at p k'
    linear_combination p + r + k' / 400

/-- **One column of the rule against a tour.** -/
theorem fanAboveHumpEvenFar_step (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) {a : Bool} {j : ℕ} (hx : x ≤ j) (hj : j + 1 < y) (hK : 2 * (j + 1) ≤ K)
    {W : ℝ} (past : FanAboveHumpEvenFarPast c w m n (Ph t) (2 ^ j) a j W) :
    (Si (!a) j ≤ Ru j + Si a j + (fanAboveHumpEvenFarOff t : ℝ) * 2 ^ j / 400 → FanAboveHumpEvenFarPast c w m n (Ph t) (2 ^ (j + 1)) (!a) (j + 1) (W + (Ru j + Si (!a) j))) ∧
    (¬Si (!a) j ≤ Ru j + Si a j + (fanAboveHumpEvenFarOff t : ℝ) * 2 ^ j / 400 → FanAboveHumpEvenFarPast c w m n (Ph t) (2 ^ (j + 1)) a (j + 1) (W + (2 * Ru j + Si a j))) := by
  have v0 : (0 : ℝ) ≤ 2 ^ j := by positivity
  have r := fanAboveHumpEvenFar_near_rung h (show 2 * j ≤ K by omega)
  have s1 := fanAboveHumpEvenFar_near_side h a hK
  have s2 := fanAboveHumpEvenFar_near_side h (!a) hK
  have near : FanAboveHumpEvenFarNear (2 ^ j) (fanAboveHumpEvenFarOne t) (fanAboveHumpEvenFarLinks c w a 0 j) := by
    refine .cons ?_ (.cons ?_ (.cons ?_ .nil)) <;> cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] at s1 s2 ⊢ <;> constructor <;> push_cast <;> linarith
  have par : ∀ e, Od (n (j + 1) + m e (j + 1)) = Od (m e (j + 0)) := fun e => by
    have h1 := fanAboveHumpAll_par u e j
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1
    exact fanAboveHumpAll_odd (by rw [add_zero]; omega)
  constructor <;> intro ht
  · obtain ⟨J, q1, q2⟩ := fanAboveHumpEvenFar_price (fanAboveHumpEvenFar_good_step t).1 u n2 m2 hy hx (by omega) v0 near past (W' := W + (Ru j + Si (!a) j)) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, fanAboveHumpEvenFarLinks, fanAboveHumpEvenFarPay]
      constructor <;> push_cast <;> linarith)
    refine ⟨J, q1, ?_⟩
    rw [par, pow_succ]
    push_cast at q2
    rw [add_zero] at q2 ⊢
    linarith
  · obtain ⟨J, q1, q2⟩ := fanAboveHumpEvenFar_price (fanAboveHumpEvenFar_good_step t).2 u n2 m2 hy hx (by omega) v0 near past (W' := W + (2 * Ru j + Si a j)) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, fanAboveHumpEvenFarLinks, fanAboveHumpEvenFarPay]
      constructor <;> push_cast <;> linarith)
    refine ⟨J, q1, ?_⟩
    rw [par, pow_succ]
    push_cast at q2
    rw [add_zero] at q2 ⊢
    linarith

/-- **The columns before the middle**: if the end of the rule is good for each past within the bound, then so is the whole rule. -/
theorem fanAboveHumpEvenFar_run (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', y) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hy : y ≤ K) {F : (Sym2 V → ℝ) → ℕ → Bool → ℝ} {J : ℕ} (hJ : J < y) (hK : 2 * J ≤ K) {X : ℝ}
    (last : ∀ a W, FanAboveHumpEvenFarPast c w m n (Ph t) (2 ^ J) a J W → W + F w J a ≤ X) : ∀ k j a W, j + k = J → x ≤ j → FanAboveHumpEvenFarPast c w m n (Ph t) (2 ^ j) a j W → W + fanAboveHumpEvenFarRun c t F k j a w ≤ X
  | 0, j, a, W, hj, _, past => by
    obtain rfl : j = J := hj
    exact last a W past
  | k + 1, j, a, W, hj, hx, past => by
    obtain ⟨s1, s2⟩ := fanAboveHumpEvenFar_step h u n2 m2 hy hx (by omega) (by omega) past
    unfold fanAboveHumpEvenFarRun
    split_ifs with e
    · linarith [fanAboveHumpEvenFar_run h u n2 m2 hy hJ hK last k (j + 1) (!a) _ (by omega) (by omega) (s1 e)]
    · linarith [fanAboveHumpEvenFar_run h u n2 m2 hy hJ hK last k (j + 1) a _ (by omega) (by omega) (s2 e)]

/-- **The future**: gap `n/2` is crossed on the side `e`, `t` is in the column behind it. -/
theorem fanAboveHumpEvenFar_tail {i : ℕ} (h : FanAboveHumpAllNear t K c w) (u : FanAboveHumpUse K (b, x) (b', i + 2) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * (i + 1)) (hi : 1 ≤ i) (hx : x ≤ i + 1) (e : Bool) {J : Bool} (hJ : St m n (i + 1 + 1) = (decide (0 < n (i + 1 + 1)) || J)) {W : ℝ}
    (H : W + (Tl t (e == b') (Od (m e (i + 1))) J : ℝ) * 2 ^ i / 400 ≤ 39 / 20 * Gn (i + 1 + 1)) : W - Si e (i + 1) + Go b' 0 (i + 1) e ≤ 39 / 20 * fanStatesCost K c w m n := by
  have z : Sz K (i + 1 + 1) = 2 ^ i := by simp only [fanAboveHumpAllSize, show min (i + 1 + 1) (K - (i + 1 + 1)) = i by omega]
  have R := fanAboveHumpEven_right h u n2 m2 (by omega) e (K - (i + 1 + 1) - 1) (i + 1 + 1) (by omega) (by omega) (by omega)
  have h0 := fanAboveHumpAll_par u e (i + 1)
  have ee : (if e = b' ∧ i + 1 + 1 = i + 2 then 1 else 0) = if (e == b') then 1 else 0 := by simp
  rw [ite_eq_right (by omega), ee] at h0
  have q := h.1 (i + 1 + 1) (by omega)
  rw [z] at q R
  push_cast at q R
  have k := fanAboveHumpEvenFar_good_tail t J (e == b') (m e (i + 1) % 2) (by omega) (n (i + 1 + 1)) (by have := n2 (i + 1 + 1); omega)
  rw [fanAboveHumpAll_odd (Nat.mod_mod (m e (i + 1)) 2), ← hJ, fanAboveHumpAll_odd (show (m e (i + 1) % 2 + n (i + 1 + 1) + if (e == b') then 1 else 0) % 2 = m e (i + 1 + 1) % 2 by omega)] at k
  have k' : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 k
  have k'' := mul_le_mul_of_nonneg_right k' (show (0 : ℝ) ≤ 2 ^ i by positivity)
  have l := fanAboveHumpEvenFar_link (S := 2 ^ i) (r := 1) (l := 20) (h := 75) (l' := 20) (h' := 75) (w := Ru (i + 1 + 1)) (if (e == b') then 1 else 0) (n (i + 1 + 1)) (by norm_num) (by norm_num) (by linarith [q.1]) (by linarith [q.2])
  have er : (if e = b' then Ru (i + 1 + 1) else 0) = (((if (e == b') then 1 else 0 : ℕ)) : ℝ) * Ru (i + 1 + 1) := by by_cases he : e = b' <;> simp [he]
  rw [fanAboveHumpEven_cost (show i + 1 + 1 ≤ K by omega)]
  simp only [fanAboveHumpEvenGo]
  rw [er]
  push_cast at k'' l R ⊢
  linear_combination H + l + k'' / 400 + R

theorem fanAboveHumpEvenFar_beq {a b' : Bool} (h : a = b') : (a == b') = true ∧ ((!a) == b') = false := by subst h; cases a <;> decide
theorem fanAboveHumpEvenFar_bne {a b' : Bool} (h : ¬a = b') : (a == b') = false ∧ ((!a) == b') = true := by revert h; cases a <;> cases b' <;> decide

/-- Bounds for the nine links of the last three columns. -/
theorem fanAboveHumpEvenFar_end_near {i : ℕ} (h : FanAboveHumpAllNear false K c w) (hK : K = 2 * (i + 2)) (a : Bool) {r r' l l' z z' : ℤ} (q1 : (2 : ℝ) * r / 20 * 2 ^ i ≤ Ru (i + 1)) (q2 : Ru (i + 1) ≤ (2 : ℝ) * r' / 20 * 2 ^ i) (q3 : (2 : ℝ) * l / 20 * 2 ^ i ≤ Si a (i + 1)) (q4 : Si a (i + 1) ≤ (2 : ℝ) * l' / 20 * 2 ^ i)
    (q5 : (4 : ℝ) * z / 20 * 2 ^ i ≤ Ru (i + 2)) (q6 : Ru (i + 2) ≤ (4 : ℝ) * z' / 20 * 2 ^ i) : FanAboveHumpEvenFarNear (2 ^ i) (fanAboveHumpEvenFarThree r r' l l' z z') (fanAboveHumpEvenFarLinks c w a 2 i) := by
  have p1 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := pow_succ' _ _
  have r0 := fanAboveHumpEvenFar_near_rung h (show 2 * i ≤ K by omega)
  have a0 := fanAboveHumpEvenFar_near_side h a (show 2 * (i + 1) ≤ K by omega)
  have b0 := fanAboveHumpEvenFar_near_side h (!a) (show 2 * (i + 1) ≤ K by omega)
  have b1 := fanAboveHumpEvenFar_near_side h (!a) (show 2 * (i + 1 + 1) ≤ K by omega)
  have a2 := fanAboveHumpEvenFar_near_mid h a (show K = 2 * (i + 1 + 1) by omega)
  have b2 := fanAboveHumpEvenFar_near_mid h (!a) (show K = 2 * (i + 1 + 1) by omega)
  simp only [Bool.false_eq_true, ite_false, one_mul, p1] at a0 b0 b1 a2 b2
  refine .cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨by push_cast; exact q1, by push_cast; exact q2⟩ (.cons ⟨by push_cast; exact q3, by push_cast; exact q4⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨by push_cast; exact q5, by push_cast; exact q6⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil)))))))) <;> push_cast
  · linarith [r0.1]
  · linarith [r0.2]
  · linarith [a0.1]
  · linarith [a0.2]
  · linarith [b0.1]
  · linarith [b0.2]
  · linarith [b1.1]
  · linarith [b1.2]
  · linarith [a2.1]
  · linarith [a2.2]
  · linarith [b2.1]
  · linarith [b2.2]

/-- From the check to the whole tour, for the last three columns. -/
theorem fanAboveHumpEvenFar_end_fin {i : ℕ} (h : FanAboveHumpAllNear false K c w) (u : FanAboveHumpUse K (b, x) (b', i + 3) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * (i + 2)) (hx : x ≤ i) (e : Bool) {T : Bool} (hT : (e == b') = T) {W : ℝ}
    (H : ∃ J', St m n (i + 2 + 1) = (decide (0 < n (i + 2 + 1)) || J') ∧ W + ((2 * Tl false T (Od (m e (i + 2))) J' : ℤ) : ℝ) * 2 ^ i / 400 ≤ 39 / 20 * Gn (i + 2 + 1)) :
    W - Si e (i + 2) + Go b' 0 (i + 2) e ≤ 39 / 20 * fanStatesCost K c w m n := by
  subst hT
  obtain ⟨J', q1, q2⟩ := H
  refine fanAboveHumpEvenFar_tail (i := i + 1) h u n2 m2 (by omega) (by omega) (by omega) e q1 ?_
  rw [pow_succ']
  push_cast at q2
  refine le_trans (le_of_eq ?_) q2
  show _ + (Tl false (e == b') (Od (m e (i + 2))) J' : ℝ) * _ / 400 = _
  ring

/-- **The last test**: leave the middle column on the side `a`, or go back over the way of price `Z`. -/
theorem fanAboveHumpEvenFar_end_choice {i : ℕ} (h : FanAboveHumpAllNear false K c w) (u : FanAboveHumpUse K (b, x) (b', i + 3) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * (i + 2)) (hx : x ≤ i) {a : Bool} {W Z : ℝ}
    (past : FanAboveHumpEvenFarPast c w m n (Ph false) (2 ^ i) a i W) (z1 : Z ≤ Ru (i + 2)) (z2 : Z ≤ Si (!a) (i + 1) + (Ru (i + 1) + Si a (i + 1))) (z3 : Z ≤ Si (!a) (i + 1) + (Si (!a) i + Ru i + Si a i + Si a (i + 1))) {R : List (ℤ × ℤ × ℤ)} {T T' : Bool} (t1 : (a == b') = T) (t2 : ((!a) == b') = T') {d d' : ℤ} (hd : d' = -d) {δ : ℝ} (hδ : δ = d / 400)
    (N : FanAboveHumpEvenFarNear (2 ^ i) R (fanAboveHumpEvenFarLinks c w a 2 i)) (g1 : Gd (Ph false) 2 R (fun f _ J => 2 * Tl false T f J) (fanAboveHumpEvenFarWays 0 d) = true) (g2 : Gd (Ph false) 2 R (fun _ g J => 2 * Tl false T' g J) (fanAboveHumpEvenFarWays d' 0) = true) :
    W + (2 * Si a i + Ru i + Si (!a) i + Si (!a) (i + 1) + Z + if Si a (i + 2) ≤ Z + Si (!a) (i + 2) + δ * 2 ^ i then Go b' 0 (i + 2) a else Z + Go b' 0 (i + 2) (!a)) ≤ 39 / 20 * fanStatesCost K c w m n := by
  subst hd hδ
  have v0 : (0 : ℝ) ≤ 2 ^ i := by positivity
  have L : fanAboveHumpEvenFarLinks c w a 2 i = [Ru i, Si a i, Si (!a) i, Ru (i + 1), Si a (i + 1), Si (!a) (i + 1), Ru (i + 2), Si a (i + 2), Si (!a) (i + 2)] := rfl
  split_ifs with e
  · have test : ∀ p ∈ fanAboveHumpEvenFarWays 0 d, W + (2 * Si a i + Ru i + Si (!a) i + Si (!a) (i + 1) + Z + Si a (i + 2)) ≤ W + fanAboveHumpEvenFarPay (fanAboveHumpEvenFarLinks c w a 2 i) p.1 + (p.2 : ℝ) * 2 ^ i / 400 := by
      simp only [fanAboveHumpEvenFarWays, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, L, fanAboveHumpEvenFarPay]
      clear g1 g2 N past
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
    have P := fanAboveHumpEvenFar_price g1 u n2 m2 (by omega) hx (by omega) v0 N past test
    have := fanAboveHumpEvenFar_end_fin h u n2 m2 hK hx a t1 P
    linarith
  · have test : ∀ p ∈ fanAboveHumpEvenFarWays (-d) 0, W + (2 * Si a i + Ru i + Si (!a) i + Si (!a) (i + 1) + Z + (Z + Si (!a) (i + 2))) ≤ W + fanAboveHumpEvenFarPay (fanAboveHumpEvenFarLinks c w a 2 i) p.1 + (p.2 : ℝ) * 2 ^ i / 400 := by
      simp only [fanAboveHumpEvenFarWays, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, L, fanAboveHumpEvenFarPay]
      clear g1 g2 N past
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
    have P := fanAboveHumpEvenFar_price g2 u n2 m2 (by omega) hx (by omega) v0 N past test
    have := fanAboveHumpEvenFar_end_fin h u n2 m2 hK hx (!a) t2 P
    linarith

/-- **The last three columns against a tour.** -/
theorem fanAboveHumpEvenFar_end_le {i : ℕ} (h : FanAboveHumpAllNear false K c w) (u : FanAboveHumpUse K (b, x) (b', i + 3) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * (i + 2)) (hx : x ≤ i) {a : Bool} {W : ℝ}
    (past : FanAboveHumpEvenFarPast c w m n (Ph false) (2 ^ i) a i W) : W + fanAboveHumpEvenFarEnd K c b' w i a ≤ 39 / 20 * fanStatesCost K c w m n := by
  have v0 : (0 : ℝ) ≤ 2 ^ i := by positivity
  have p1 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := pow_succ' _ _
  have r1 := fanAboveHumpEvenFar_near_rung h (show 2 * (i + 1) ≤ K by omega)
  have r2 := fanAboveHumpEvenFar_near_rung h (show 2 * (i + 2) ≤ K by omega)
  have A1 := fanAboveHumpEvenFar_near_side h a (show 2 * (i + 1 + 1) ≤ K by omega)
  simp only [Bool.false_eq_true, ite_false, one_mul] at A1
  rw [p1] at r1 A1
  rw [show (2 : ℝ) ^ (i + 2) = 4 * 2 ^ i by rw [pow_succ', p1]; ring] at r2
  have near := fun {r r' l l' z z' : ℤ} => fanAboveHumpEvenFar_end_near (r := r) (r' := r') (l := l) (l' := l') (z := z) (z' := z') h hK a
  unfold fanAboveHumpEvenFarEnd
  by_cases e1 : FanAboveHumpEvenFarOn c i b' a w
  · rw [ite_eq_left e1]
    obtain ⟨ab, e1⟩ := e1
    have bq := (fanAboveHumpEvenFar_beq ab).2
    have T : ∀ p ∈ [(([1, 2, 1, 0, 2, 1, 0, 0, 1] : List ℕ), (0 : ℤ))], W + (2 * Si a i + 2 * Si a (i + 1) + Ru i + Si (!a) i + Si (!a) (i + 1) + Si (!a) (i + 2)) ≤ W + fanAboveHumpEvenFarPay (fanAboveHumpEvenFarLinks c w a 2 i) p.1 + (p.2 : ℝ) * 2 ^ i / 400 := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, show fanAboveHumpEvenFarLinks c w a 2 i = [Ru i, Si a i, Si (!a) i, Ru (i + 1), Si a (i + 1), Si (!a) (i + 1), Ru (i + 2), Si a (i + 2), Si (!a) (i + 2)] from rfl, fanAboveHumpEvenFarPay]
      push_cast
      linarith
    have good := fanAboveHumpEvenFar_good_fixed
    rcases e1 with e1 | ⟨e1, e3⟩
    · have P := fanAboveHumpEvenFar_price good.1 u n2 m2 (by omega) hx (by omega) v0
        (near (by push_cast; linarith [r1.1]) (by push_cast; linarith [r1.2]) (by push_cast; linarith [A1.1]) (by push_cast; linarith) (by push_cast; linarith [r2.1]) (by push_cast; linarith [r2.2])) past T
      have := fanAboveHumpEvenFar_end_fin h u n2 m2 hK hx (!a) bq P
      linarith
    · have P := fanAboveHumpEvenFar_price good.2 u n2 m2 (by omega) hx (by omega) v0
        (near (by push_cast; linarith) (by push_cast; linarith [r1.2]) (by push_cast; linarith [A1.1]) (by push_cast; linarith) (by push_cast; linarith [r2.1]) (by push_cast; linarith [r2.2])) past T
      have := fanAboveHumpEvenFar_end_fin h u n2 m2 hK hx (!a) bq P
      linarith
  · rw [ite_eq_right e1]
    have z1 : fanAboveHumpEvenFarBack c i a w ≤ Ru (i + 2) := min_le_left _ _
    have z2 : fanAboveHumpEvenFarBack c i a w ≤ Si (!a) (i + 1) + (Ru (i + 1) + Si a (i + 1)) := (min_le_right _ _).trans (by gcongr; exact min_le_left _ _)
    have z3 : fanAboveHumpEvenFarBack c i a w ≤ Si (!a) (i + 1) + (Si (!a) i + Ru i + Si a i + Si a (i + 1)) := (min_le_right _ _).trans (by gcongr; exact min_le_right _ _)
    have choice := fun {R : List (ℤ × ℤ × ℤ)} {T T' : Bool} (t1 : (a == b') = T) (t2 : ((!a) == b') = T') {d d' : ℤ} => fanAboveHumpEvenFar_end_choice (R := R) (d := d) (d' := d') h u n2 m2 hK hx past z1 z2 z3 t1 t2
    unfold fanAboveHumpEvenFarLast
    by_cases ab : a = b'
    · rw [ite_eq_left ab]
      have bq := fanAboveHumpEvenFar_beq ab
      have good := fanAboveHumpEvenFar_good_same
      have e3 : 4 * 2 ^ i < Si a (i + 1) := by
        by_contra q
        exact e1 ⟨ab, Or.inl (not_lt.1 q)⟩
      rcases le_total (Ru (i + 1)) (4 * 2 ^ i) with e4 | e4
      · exact choice bq.1 bq.2 (d := -3400) (by norm_num) (by push_cast; norm_num) (near (by push_cast; linarith [r1.1]) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith [A1.2]) (by push_cast; linarith [r2.1]) (by push_cast; linarith [r2.2])) good.1.1 good.1.2
      · have e5 : 5 * 2 ^ i < Si a (i + 1) := by
          by_contra q
          exact e1 ⟨ab, Or.inr ⟨not_lt.1 q, e4⟩⟩
        exact choice bq.1 bq.2 (d := -3400) (by norm_num) (by push_cast; norm_num) (near (by push_cast; linarith [r1.1]) (by push_cast; linarith [r1.2]) (by push_cast; linarith) (by push_cast; linarith [A1.2]) (by push_cast; linarith [r2.1]) (by push_cast; linarith [r2.2])) good.2.1 good.2.2
    · rw [ite_eq_right ab]
      have bq := fanAboveHumpEvenFar_bne ab
      have good := fanAboveHumpEvenFar_good_other
      by_cases e4 : Ru (i + 2) ≤ 9 * 2 ^ i
      · rw [ite_eq_left e4]
        exact choice bq.1 bq.2 (d := 800) (by norm_num) (by push_cast; norm_num) (near (by push_cast; linarith [r1.1]) (by push_cast; linarith [r1.2]) (by push_cast; linarith [A1.1]) (by push_cast; linarith [A1.2]) (by push_cast; linarith [r2.1]) (by push_cast; linarith)) good.1.1 good.1.2
      · rw [ite_eq_right e4]
        exact choice bq.1 bq.2 (d := 2000) (by norm_num) (by push_cast; norm_num) (near (by push_cast; linarith [r1.1]) (by push_cast; linarith [r1.2]) (by push_cast; linarith [A1.1]) (by push_cast; linarith [A1.2]) (by push_cast; linarith) (by push_cast; linarith [r2.2])) good.2.1 good.2.2

/-- **The middle column against a tour**, the ladder read from its other end. -/
theorem fanAboveHumpEvenFar_turn_le {i : ℕ} (h : FanAboveHumpAllNear true K c w) (u : FanAboveHumpUse K (b, x) (b', i + 2) m n) (n2 : ∀ i, n i ≤ 2) (m2 : ∀ a j, m a j ≤ 2) (hK : K = 2 * (i + 1)) (hi : 1 ≤ i) (hx : x ≤ i + 1) {a : Bool} {W : ℝ}
    (past : FanAboveHumpEvenFarPast c w m n (Ph true) (2 ^ (i + 1)) a (i + 1) W) : W + fanAboveHumpEvenFarTurn K c b' w (i + 1) a ≤ 39 / 20 * fanStatesCost K c w m n := by
  have v0 : (0 : ℝ) ≤ 2 ^ i := by positivity
  have p1 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := pow_succ' _ _
  have r := fanAboveHumpEvenFar_near_rung h (show 2 * (i + 1) ≤ K by omega)
  have s := fun e => fanAboveHumpEvenFar_near_mid h e hK
  simp only [ite_true, one_mul] at s
  have A := s a
  have B := s (!a)
  rw [p1] at r
  have past' : FanAboveHumpEvenFarPast c w m n (fun o J => 2 * Ph true o J) (2 ^ i) a (i + 1) W := by
    obtain ⟨J, q1, q2⟩ := past
    refine ⟨J, q1, q2.trans (le_of_eq ?_)⟩
    rw [p1]; push_cast; ring
  have near : ∀ {r r' : ℤ}, (2 : ℝ) * r / 20 * 2 ^ i ≤ Ru (i + 1) → Ru (i + 1) ≤ (2 : ℝ) * r' / 20 * 2 ^ i → FanAboveHumpEvenFarNear (2 ^ i) (fanAboveHumpEvenFarMid r r') (fanAboveHumpEvenFarLinks c w a 0 (i + 1)) := by
    intro r r' q1 q2
    refine .cons ⟨by push_cast; exact q1, by push_cast; exact q2⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil)) <;> push_cast
    · linarith [A.1]
    · linarith [A.2]
    · linarith [B.1]
    · linarith [B.2]
  have fin : ∀ (e T : Bool) (W' : ℝ), (e == b') = T → (∃ J', St m n (i + 1 + 0 + 1) = (decide (0 < n (i + 1 + 0 + 1)) || J') ∧ W' + ((Tl true T (Od (m e (i + 1 + 0))) J' : ℤ) : ℝ) * 2 ^ i / 400 ≤ 39 / 20 * Gn (i + 1 + 0 + 1)) →
      W' - Si e (i + 1) + Go b' 0 (i + 1) e ≤ 39 / 20 * fanStatesCost K c w m n := by
    rintro e T W' rfl ⟨J', q1, q2⟩
    exact fanAboveHumpEvenFar_tail h u n2 m2 hK hi hx e q1 q2
  have hj : i + 1 + 0 < i + 2 := by omega
  have hy : i + 2 ≤ K := by omega
  have L : fanAboveHumpEvenFarLinks c w a 0 (i + 1) = [Ru (i + 1), Si a (i + 1), Si (!a) (i + 1)] := rfl
  have across : ∀ d : ℤ, 2 * Ru (i + 1) + Si a (i + 1) ≤ Ru (i + 1) + Si (!a) (i + 1) + (d : ℝ) / 400 * 2 ^ i → ∀ p ∈ [(([2, 1, 0] : List ℕ), (0 : ℤ)), ([1, 0, 1], d)],
      W + (2 * Ru (i + 1) + Si a (i + 1)) ≤ W + fanAboveHumpEvenFarPay (fanAboveHumpEvenFarLinks c w a 0 (i + 1)) p.1 + (p.2 : ℝ) * 2 ^ i / 400 := by
    intro d hd
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, L, fanAboveHumpEvenFarPay]
    constructor <;> push_cast <;> linarith
  have stay : ∀ d : ℤ, Ru (i + 1) + Si (!a) (i + 1) + -(d : ℝ) / 400 * 2 ^ i ≤ 2 * Ru (i + 1) + Si a (i + 1) → ∀ p ∈ [(([1, 0, 1] : List ℕ), (0 : ℤ)), ([2, 1, 0], d)],
      W + (Ru (i + 1) + Si (!a) (i + 1)) ≤ W + fanAboveHumpEvenFarPay (fanAboveHumpEvenFarLinks c w a 0 (i + 1)) p.1 + (p.2 : ℝ) * 2 ^ i / 400 := by
    intro d hd
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, L, fanAboveHumpEvenFarPay]
    constructor <;> push_cast <;> linarith
  have way : ∀ p ∈ [(([0, 1, 2] : List ℕ), (0 : ℤ))], W + (Si a (i + 1) + 2 * Si (!a) (i + 1)) ≤ W + fanAboveHumpEvenFarPay (fanAboveHumpEvenFarLinks c w a 0 (i + 1)) p.1 + (p.2 : ℝ) * 2 ^ i / 400 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, L, fanAboveHumpEvenFarPay]
    push_cast
    linarith
  unfold fanAboveHumpEvenFarTurn
  rw [p1]
  by_cases ab : a = b'
  · have bq := fanAboveHumpEvenFar_beq ab
    simp only [ite_eq_left ab]
    split_ifs with e1 e2
    · have P := fanAboveHumpEvenFar_price fanAboveHumpEvenFar_good_rung.1.1 u n2 m2 hy hx hj v0 (near (by push_cast; linarith [r.1]) (by push_cast; linarith)) past' (across (-2400) (by push_cast; linarith))
      have := fin a true _ bq.1 P
      linarith
    · have P := fanAboveHumpEvenFar_price fanAboveHumpEvenFar_good_rung.1.2 u n2 m2 hy hx hj v0 (near (by push_cast; linarith [r.1]) (by push_cast; linarith)) past' (stay 2400 (by push_cast; linarith))
      have := fin (!a) false _ bq.2 P
      linarith
    · have P := fanAboveHumpEvenFar_price fanAboveHumpEvenFar_good_detour.1 u n2 m2 hy hx hj v0 (near (by push_cast; linarith) (by push_cast; linarith [r.2])) past' way
      have := fin a true _ bq.1 P
      linarith
  · have bq := fanAboveHumpEvenFar_bne ab
    simp only [ite_eq_right ab]
    split_ifs with e1 e2
    · have P := fanAboveHumpEvenFar_price fanAboveHumpEvenFar_good_rung.2.1 u n2 m2 hy hx hj v0 (near (by push_cast; linarith [r.1]) (by push_cast; linarith)) past' (across 1600 (by push_cast; linarith))
      have := fin a false _ bq.1 P
      linarith
    · have P := fanAboveHumpEvenFar_price fanAboveHumpEvenFar_good_rung.2.2 u n2 m2 hy hx hj v0 (near (by push_cast; linarith [r.1]) (by push_cast; linarith)) past' (stay (-1600) (by push_cast; linarith))
      have := fin (!a) true _ bq.2 P
      linarith
    · have P := fanAboveHumpEvenFar_price fanAboveHumpEvenFar_good_detour.2 u n2 m2 hy hx hj v0 (near (by push_cast; linarith) (by push_cast; linarith [r.2])) past' way
      have := fin a false _ bq.1 P
      linarith

/-! ### The rules are online -/

variable {G : SimpleGraph V} {B : Finset V} {Ok : (Sym2 V → ℝ) → Prop} {p q v z : V}

/-- One link before a walk. -/
theorem fanAboveHumpEvenFar_cons {l : List V} (hp : BranchLink G B p q) (h : LooksWay G B q z l) :
    ∃ M, LooksWay G B p z M ∧ (∀ w, walkWeight w M = w s(p, q) + walkWeight w l) ∧ p ∈ M ∧ ∀ v ∈ l, v ∈ M := by
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair hp) h
  exact ⟨M, m1, fun w => by rw [m2, rungs_pair_weight], (m3 _).2 (Or.inl (by simp)), fun v hv => (m3 _).2 (Or.inr hv)⟩

theorem fanAboveHumpEvenFar_ends {l : List V} (h : LooksWay G B p q l) : p ∈ l ∧ q ∈ l := ⟨List.mem_of_mem_head? h.head, List.mem_of_mem_getLast? h.last⟩

/-- The nodes from a column on: the two nodes of this column, and the rest. -/
theorem fanAboveHumpEvenFar_split {j : ℕ} (e : Bool) (h : FanAboveHumpEvenFrom c K j v) : v = c e j ∨ v = c (!e) j ∨ FanAboveHumpEvenFrom c K (j + 1) v := by
  obtain ⟨e', k, h1, h2, rfl⟩ := h
  by_cases hk : k = j
  · subst hk
    cases e <;> cases e' <;> simp
  · exact Or.inr (Or.inr ⟨e', k, by omega, h2, rfl⟩)

theorem fanAboveHumpEvenFar_rung_back (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : w s(c (!a) j, c a j) = rungsRung c w j := by
  have := rungs_rung (c := c) w (!a) j
  rwa [Bool.not_not] at this
theorem fanAboveHumpEvenFar_side_back (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : w s(c a (j + 1), c a j) = rungsSide c w a j := congrArg w Sym2.eq_swap
theorem fanAboveHumpEvenFar_side_on (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : w s(c a j, c a (j + 1)) = rungsSide c w a j := rfl
theorem fanAboveHumpEvenFar_link_back (H : RungsLadder G B K c) (a : Bool) {j : ℕ} (hj : j ≤ K) : BranchLink G B (c (!a) j) (c a j) := by
  have := H.rung (!a) hj
  rwa [Bool.not_not] at this

/-- A plan from the side `a` of column `j`, all earlier columns finished. -/
def FanAboveHumpEvenFarAlone (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (q : V) (j : ℕ) (a : Bool) (F : (Sym2 V → ℝ) → ℝ) : Prop :=
  FanAboveEndPlan G B (fun _ => True) (c a j) q (fun v => v = c (!a) j ∨ FanAboveHumpEvenFrom c K (j + 1) v) F
/-- The same, if column `j` is crossed on a given walk (at `s`: the left loop) in place of the rung. -/
def FanAboveHumpEvenFarArrive (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (q : V) (j : ℕ) (a : Bool) (F : (Sym2 V → ℝ) → ℝ) : Prop :=
  ∀ (l : List V) (C : (Sym2 V → ℝ) → ℝ), LooksWay G B (c a j) (c (!a) j) l → (∀ w, walkWeight w l = C w) →
    FanAboveEndPlan G B (fun _ => True) (c a j) q (fun v => v ∈ l ∨ FanAboveHumpEvenFrom c K (j + 1) v) fun w => C w + F w - rungsRung c w j

theorem fanAboveHumpEvenFar_alone (H : RungsLadder G B K c) {j : ℕ} (hj : j ≤ K) {a : Bool} {F : (Sym2 V → ℝ) → ℝ} (h : FanAboveHumpEvenFarArrive G B K c q j a F) : FanAboveHumpEvenFarAlone G B K c q j a F :=
  (h _ _ (rungs_pair (H.rung a hj)) fun w => rungs_pair_weight w _ _).mono (fun _ h => h) (fun v hv => hv.imp (fun e => by simp [e]) id) fun w _ => by
    rw [rungs_rung (c := c) w a j]; linarith

/-- **One column of the rule is online.** -/
theorem fanAboveHumpEvenFar_step_plan (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) (a : Bool) {F : Bool → (Sym2 V → ℝ) → ℝ} (ih : ∀ e, FanAboveHumpEvenFarAlone G B K c q (j + 1) e (F e)) (D : ℝ) :
    FanAboveHumpEvenFarArrive G B K c q j a fun w => if rungsSide c w (!a) j ≤ rungsRung c w j + rungsSide c w a j + D then rungsRung c w j + rungsSide c w (!a) j + F (!a) w else 2 * rungsRung c w j + rungsSide c w a j + F a w := by
  intro l C l1 l2
  obtain ⟨at1, at2⟩ := fanAboveHumpEvenFar_ends l1
  have cover : ∀ (e : Bool) (P : List V), c e (j + 1) ∈ P → ∀ v, FanAboveHumpEvenFrom c K (j + 1) v → v ∈ P ∨ (v = c (!e) (j + 1) ∨ FanAboveHumpEvenFrom c K (j + 1 + 1) v) := fun e P hP v hv => by
    rcases fanAboveHumpEvenFar_split e hv with rfl | h
    exacts [Or.inl hP, Or.inr h]
  refine fanAboveEnd_after l1 (U₁ := FanAboveHumpEvenFrom c K (j + 1)) (fun ν => ?_) fun v hv => hv
  have seen : ∀ w : Sym2 V → ℝ, (True ∧ ∀ e, (∃ z ∈ l, z ∈ e) → w e = ν e) → rungsSide c w (!a) j = rungsSide c ν (!a) j ∧ rungsRung c w j = rungsRung c ν j ∧ rungsSide c w a j = rungsSide c ν a j :=
    fun w hw => ⟨hw.2 _ ⟨_, at2, by simp⟩, hw.2 _ ⟨_, at1, by cases a <;> simp⟩, hw.2 _ ⟨_, at1, by simp⟩⟩
  by_cases hν : rungsSide c ν (!a) j ≤ rungsRung c ν j + rungsSide c ν a j + D
  · refine fanAboveEnd_after (rungs_pair (H.side (!a) hj)) (fun μ => (ih (!a)).mono (fun _ _ => trivial) (fun _ h => h) fun w hw => ?_) (cover (!a) _ (by simp))
    obtain ⟨s1, s2, s3⟩ := seen w hw.1
    rw [← s1, ← s2, ← s3] at hν
    beta_reduce
    rw [ite_eq_left hν, l2, rungs_pair_weight]
    simp only [fanAboveHumpEvenFar_side_on w]
    linarith
  · obtain ⟨M, m1, m2, -, m4⟩ := fanAboveHumpEvenFar_cons (fanAboveHumpEvenFar_link_back H a hj.le) (rungs_pair (H.side a hj))
    refine fanAboveEnd_after m1 (fun μ => (ih a).mono (fun _ _ => trivial) (fun _ h => h) fun w hw => ?_) (cover a _ (m4 _ (by simp)))
    obtain ⟨s1, s2, s3⟩ := seen w hw.1
    rw [← s1, ← s2, ← s3] at hν
    beta_reduce
    rw [ite_eq_right hν, l2, m2, rungs_pair_weight]
    simp only [fanAboveHumpEvenFar_side_on w, fanAboveHumpEvenFar_rung_back w]
    linarith

/-- **Column by column is online.** -/
theorem fanAboveHumpEvenFar_run_plan (H : RungsLadder G B K c) (t : Bool) {F : (Sym2 V → ℝ) → ℕ → Bool → ℝ} {J : ℕ} (hJ : J ≤ K) (last : ∀ e, FanAboveHumpEvenFarAlone G B K c q J e fun w => F w J e) :
    ∀ k j e, j + k = J → FanAboveHumpEvenFarAlone G B K c q j e (fanAboveHumpEvenFarRun c t F k j e)
  | 0, j, e, hj => by
    obtain rfl : j = J := hj
    exact last e
  | k + 1, j, e, hj => fanAboveHumpEvenFar_alone H (by omega) (fanAboveHumpEvenFar_step_plan H (by omega) e (fun e' => fanAboveHumpEvenFar_run_plan H t hJ last k (j + 1) e' (by omega)) _)

/-- **The rule for the middle column is online**, the ladder read from its other end. -/
theorem fanAboveHumpEvenFar_turn_plan (H : RungsLadder G B K c) {j : ℕ} (hj : j + 1 ≤ K) (b' a : Bool) : FanAboveHumpEvenFarAlone G B K c (c b' (j + 1)) j a fun w => fanAboveHumpEvenFarTurn K c b' w j a := by
  have L0 : LooksWay G B (c a j) (c a j) [c a j] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ (by omega)⟩
  have w0 : ∀ w : Sym2 V → ℝ, walkWeight w [c a j] = 0 := fun w => by simp [walkWeight]
  obtain ⟨g, g1, g2, g3, g4⟩ := fanAboveHumpEven_go_walk H b' 0 j a (by omega)
  obtain ⟨g', k1, k2, k3, k4⟩ := fanAboveHumpEven_go_walk H b' 0 j (!a) (by omega)
  refine fanAboveEnd_after L0 (U₁ := fun v => v = c (!a) j ∨ FanAboveHumpEvenFrom c K (j + 1) v) (fun ν => ?_) fun v hv => Or.inr hv
  have seen : ∀ w : Sym2 V → ℝ, (True ∧ ∀ e, (∃ z ∈ [c a j], z ∈ e) → w e = ν e) → rungsRung c w j = rungsRung c ν j ∧ rungsSide c w a j = rungsSide c ν a j :=
    fun w hw => ⟨hw.2 _ ⟨_, List.mem_singleton_self _, by cases a <;> simp⟩, hw.2 _ ⟨_, List.mem_singleton_self _, by simp⟩⟩
  by_cases hν : rungsRung c ν j ≤ (if a = b' then 2 else 13 / 10) * 2 ^ j
  · refine fanAboveEnd_after (rungs_pair (H.rung a (by omega))) (U₁ := FanAboveHumpEvenFrom c K (j + 1)) (fun μ => ?_) fun v hv => hv.imp (fun e => by simp [e]) id
    have see : ∀ w : Sym2 V → ℝ, (∀ e, (∃ z ∈ [c a j, c (!a) j], z ∈ e) → w e = μ e) → rungsRung c w j = rungsRung c μ j ∧ rungsSide c w a j = rungsSide c μ a j ∧ rungsSide c w (!a) j = rungsSide c μ (!a) j :=
      fun w hw => ⟨hw _ ⟨c a j, by simp, by cases a <;> simp⟩, hw _ ⟨c a j, by simp, by simp⟩, hw _ ⟨c (!a) j, by simp, by simp⟩⟩
    by_cases hμ : rungsRung c μ j + rungsSide c μ a j ≤ rungsSide c μ (!a) j + (if a = b' then -3 else 2) * 2 ^ j
    · obtain ⟨M, m1, m2, m3, m4⟩ := fanAboveHumpEvenFar_cons (fanAboveHumpEvenFar_link_back H a (show j ≤ K by omega)) g1
      refine fanAboveEnd_fixed m1 (fun v ⟨e, k, h1, h2, h3⟩ => h3 ▸ m4 _ (g4 e k h1 h2)) fun w hw => ?_
      obtain ⟨s1, s2, s3⟩ := see w hw.2
      rw [← s1, ← s2, ← s3] at hμ
      rw [← (seen w hw.1).1] at hν
      rw [fanAboveHumpEvenFarTurn, ite_eq_left hν, ite_eq_left hμ, m2, g2, w0, rungs_pair_weight, rungs_rung (c := c) w a j]
      simp only [fanAboveHumpEvenFar_rung_back w]
      linarith
    · refine fanAboveEnd_fixed k1 (fun v ⟨e, k, h1, h2, h3⟩ => h3 ▸ k4 e k h1 h2) fun w hw => ?_
      obtain ⟨s1, s2, s3⟩ := see w hw.2
      rw [← s1, ← s2, ← s3] at hμ
      rw [← (seen w hw.1).1] at hν
      rw [fanAboveHumpEvenFarTurn, ite_eq_left hν, ite_eq_right hμ, k2, w0, rungs_pair_weight, rungs_rung (c := c) w a j]
      linarith
  · obtain ⟨M, m1, m2, m3, m4⟩ := fanAboveHumpEven_detour g1 (g4 (!a) (j + 1) le_rfl hj) (looks_symm (H.side (!a) (show j < K by omega)))
    refine fanAboveEnd_fixed m1 (fun v hv => ?_) fun w hw => ?_
    · rcases hv with rfl | ⟨e, k, h1, h2, rfl⟩
      exacts [m3, m4 _ (g4 e k h1 h2)]
    · rw [← (seen w hw).1] at hν
      rw [fanAboveHumpEvenFarTurn, ite_eq_right hν, m2, g2, w0]
      simp only [fanAboveHumpEvenFar_side_back w]
      linarith

/-- The cheapest of the three known ways is a walk. -/
theorem fanAboveHumpEvenFar_back_walk (H : RungsLadder G B K c) {i : ℕ} (hi : i + 2 ≤ K) (a : Bool) (μ : Sym2 V → ℝ) : ∃ l, LooksWay G B (c (!a) (i + 2)) (c a (i + 2)) l ∧
    ∀ w, rungsRung c w (i + 2) = rungsRung c μ (i + 2) → rungsSide c w (!a) (i + 1) = rungsSide c μ (!a) (i + 1) → rungsRung c w (i + 1) = rungsRung c μ (i + 1) → rungsSide c w a (i + 1) = rungsSide c μ a (i + 1) →
      rungsSide c w (!a) i = rungsSide c μ (!a) i → rungsRung c w i = rungsRung c μ i → rungsSide c w a i = rungsSide c μ a i → walkWeight w l = fanAboveHumpEvenFarBack c i a w := by
  have up := rungs_pair (H.side a (show i + 1 < K by omega))
  have down := looks_symm (H.side (!a) (show i + 1 < K by omega))
  rcases le_total (rungsRung c μ (i + 2)) (rungsSide c μ (!a) (i + 1) + min (rungsRung c μ (i + 1) + rungsSide c μ a (i + 1)) (rungsSide c μ (!a) i + rungsRung c μ i + rungsSide c μ a i + rungsSide c μ a (i + 1))) with h | h
  · refine ⟨_, rungs_pair (fanAboveHumpEvenFar_link_back H a hi), fun w e1 e2 e3 e4 e5 e6 e7 => ?_⟩
    rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7] at h
    rw [rungs_pair_weight, fanAboveHumpEvenFarBack, min_eq_left h]
    simp only [fanAboveHumpEvenFar_rung_back w]
  · rcases le_total (rungsRung c μ (i + 1) + rungsSide c μ a (i + 1)) (rungsSide c μ (!a) i + rungsRung c μ i + rungsSide c μ a i + rungsSide c μ a (i + 1)) with h' | h'
    · obtain ⟨M, m1, m2, -, -⟩ := fanAboveHumpEvenFar_cons (fanAboveHumpEvenFar_link_back H a (show i + 1 ≤ K by omega)) up
      obtain ⟨N, n1, n2, -, -⟩ := fanAboveHumpEvenFar_cons down m1
      refine ⟨N, n1, fun w e1 e2 e3 e4 e5 e6 e7 => ?_⟩
      rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7] at h
      rw [← e3, ← e4, ← e5, ← e6, ← e7] at h'
      rw [n2, m2, rungs_pair_weight, fanAboveHumpEvenFarBack, min_eq_right h, min_eq_left h']
      simp only [fanAboveHumpEvenFar_rung_back w, fanAboveHumpEvenFar_side_back w, fanAboveHumpEvenFar_side_on w]
    · obtain ⟨P, p1, p2, -, -⟩ := fanAboveHumpEvenFar_cons (H.side a (show i < K by omega)) up
      obtain ⟨M, m1, m2, -, -⟩ := fanAboveHumpEvenFar_cons (fanAboveHumpEvenFar_link_back H a (show i ≤ K by omega)) p1
      obtain ⟨Q, q1, q2, -, -⟩ := fanAboveHumpEvenFar_cons (looks_symm (H.side (!a) (show i < K by omega))) m1
      obtain ⟨N, n1, n2, -, -⟩ := fanAboveHumpEvenFar_cons down q1
      refine ⟨N, n1, fun w e1 e2 e3 e4 e5 e6 e7 => ?_⟩
      rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7] at h
      rw [← e3, ← e4, ← e5, ← e6, ← e7] at h'
      rw [n2, q2, m2, p2, rungs_pair_weight, fanAboveHumpEvenFarBack, min_eq_right h, min_eq_right h']
      simp only [fanAboveHumpEvenFar_rung_back w, fanAboveHumpEvenFar_side_back w, fanAboveHumpEvenFar_side_on w]
      ring

/-- **The rule for the last three columns is online.** -/
theorem fanAboveHumpEvenFar_end_plan (H : RungsLadder G B K c) {i : ℕ} (hi : i + 3 ≤ K) (b' a : Bool) : FanAboveHumpEvenFarArrive G B K c (c b' (i + 3)) i a fun w => fanAboveHumpEvenFarEnd K c b' w i a := by
  intro l C l1 l2
  obtain ⟨at1, at2⟩ := fanAboveHumpEvenFar_ends l1
  obtain ⟨g, g1, g2, g3, g4⟩ := fanAboveHumpEven_go_walk H b' 0 (i + 2) a (by omega)
  obtain ⟨g', k1, k2, k3, k4⟩ := fanAboveHumpEven_go_walk H b' 0 (i + 2) (!a) (by omega)
  have A0 := H.side a (show i < K by omega)
  have A1 := H.side a (show i + 1 < K by omega)
  have B0 := H.side (!a) (show i < K by omega)
  have B1 := H.side (!a) (show i + 1 < K by omega)
  refine fanAboveEnd_after (rungs_pair A0) (U₁ := fun v => v ∈ l ∨ FanAboveHumpEvenFrom c K (i + 1) v) (fun ν => ?_) fun v hv => Or.inr hv
  have seen : ∀ w : Sym2 V → ℝ, (True ∧ ∀ e, (∃ z ∈ [c a i, c a (i + 1)], z ∈ e) → w e = ν e) → (FanAboveHumpEvenFarOn c i b' a w ↔ FanAboveHumpEvenFarOn c i b' a ν) := fun w hw => by
    have s1 : rungsSide c w a (i + 1) = rungsSide c ν a (i + 1) := hw.2 _ ⟨c a (i + 1), by simp, by simp⟩
    have s2 : rungsRung c w (i + 1) = rungsRung c ν (i + 1) := hw.2 _ ⟨c a (i + 1), by simp, by cases a <;> simp⟩
    unfold FanAboveHumpEvenFarOn
    rw [s1, s2]
  by_cases hν : FanAboveHumpEvenFarOn c i b' a ν
  · obtain ⟨M1, a1, a2, a3, a4⟩ := fanAboveHumpEvenFar_cons B1 k1
    obtain ⟨M2, b1, b2, b3, b4⟩ := fanAboveHumpEvenFar_cons B0 a1
    obtain ⟨M3, c1, c2, c3⟩ := longRungs_glue l1 b1
    obtain ⟨M4, d1, d2, d3, d4⟩ := fanAboveHumpEvenFar_cons (looks_symm A0) c1
    obtain ⟨M5, e1, e2, e3, e4⟩ := fanAboveHumpEvenFar_cons (looks_symm A1) d1
    obtain ⟨M6, f1, f2, f3, f4⟩ := fanAboveHumpEvenFar_cons A1 e1
    have sub : ∀ v ∈ M3, v ∈ M6 := fun v hv => f4 _ (e4 _ (d4 _ hv))
    refine fanAboveEnd_fixed f1 (fun v hv => ?_) fun w hw => ?_
    · rcases hv with hv | hv
      · exact sub _ ((c3 _).2 (Or.inl hv))
      · rcases fanAboveHumpEvenFar_split a hv with rfl | rfl | hv
        · exact f3
        · exact sub _ ((c3 _).2 (Or.inr (b4 _ a3)))
        · rcases fanAboveHumpEvenFar_split a hv with rfl | rfl | ⟨e, k, h1, h2, rfl⟩
          · exact f4 _ e3
          · exact sub _ ((c3 _).2 (Or.inr (b4 _ (a4 _ k3))))
          · exact sub _ ((c3 _).2 (Or.inr (b4 _ (a4 _ (k4 e k h1 h2)))))
    · rw [← seen w hw] at hν
      beta_reduce
      rw [fanAboveHumpEvenFarEnd, ite_eq_left hν, f2, e2, d2, c2, b2, a2, k2, l2, rungs_pair_weight]
      simp only [fanAboveHumpEvenFar_side_back w, fanAboveHumpEvenFar_side_on w]
      linarith
  · obtain ⟨M2, b1, b2, b3, b4⟩ := fanAboveHumpEvenFar_cons B0 (rungs_pair B1)
    obtain ⟨M3, c1, c2, c3⟩ := longRungs_glue l1 b1
    obtain ⟨M4, d1, d2, d3, d4⟩ := fanAboveHumpEvenFar_cons (looks_symm A0) c1
    have m0 : c a i ∈ M4 := d4 _ ((c3 _).2 (Or.inl at1))
    have m0' : c (!a) i ∈ M4 := d4 _ ((c3 _).2 (Or.inl at2))
    have m1' : c (!a) (i + 1) ∈ M4 := d4 _ ((c3 _).2 (Or.inr (b4 _ (by simp))))
    have m2' : c (!a) (i + 2) ∈ M4 := d4 _ ((c3 _).2 (Or.inr (b4 _ (by simp))))
    refine fanAboveEnd_after d1 (U₁ := fun v => v = c a (i + 2) ∨ FanAboveHumpEvenFrom c K (i + 3) v) (fun μ => ?_) fun v hv => ?_
    · obtain ⟨r, r1, r2⟩ := fanAboveHumpEvenFar_back_walk H (show i + 2 ≤ K by omega) a μ
      refine fanAboveEnd_after r1 (U₁ := FanAboveHumpEvenFrom c K (i + 3)) (fun κ => ?_) fun v hv => hv.imp (fun e => by rw [e]; exact (fanAboveHumpEvenFar_ends r1).2) id
      have known : ∀ w : Sym2 V → ℝ, (∀ e, (∃ z ∈ M4, z ∈ e) → w e = μ e) → walkWeight w r = fanAboveHumpEvenFarBack c i a w ∧ fanAboveHumpEvenFarBack c i a w = fanAboveHumpEvenFarBack c i a μ ∧ rungsSide c w (!a) (i + 2) = rungsSide c μ (!a) (i + 2) ∧ fanAboveHumpEvenFarLast c i b' a w = fanAboveHumpEvenFarLast c i b' a μ := fun w hw => by
        have e1 : rungsRung c w (i + 2) = rungsRung c μ (i + 2) := hw _ ⟨_, m2', by cases a <;> simp⟩
        have e2 : rungsSide c w (!a) (i + 1) = rungsSide c μ (!a) (i + 1) := hw _ ⟨_, m1', by simp⟩
        have e3 : rungsRung c w (i + 1) = rungsRung c μ (i + 1) := hw _ ⟨_, m1', by cases a <;> simp⟩
        have e4 : rungsSide c w a (i + 1) = rungsSide c μ a (i + 1) := hw _ ⟨_, d3, by simp⟩
        have e5 : rungsSide c w (!a) i = rungsSide c μ (!a) i := hw _ ⟨_, m0', by simp⟩
        have e6 : rungsRung c w i = rungsRung c μ i := hw _ ⟨_, m0', by cases a <;> simp⟩
        have e7 : rungsSide c w a i = rungsSide c μ a i := hw _ ⟨_, m0, by simp⟩
        refine ⟨r2 w e1 e2 e3 e4 e5 e6 e7, ?_, hw _ ⟨_, m2', by simp⟩, ?_⟩
        · unfold fanAboveHumpEvenFarBack
          rw [e1, e2, e3, e4, e5, e6, e7]
        · unfold fanAboveHumpEvenFarLast
          rw [e1]
      have here : ∀ w : Sym2 V → ℝ, (∀ e, (∃ z ∈ r, z ∈ e) → w e = κ e) → rungsSide c w a (i + 2) = rungsSide c κ a (i + 2) := fun w hw => hw _ ⟨_, (fanAboveHumpEvenFar_ends r1).2, by simp⟩
      by_cases hκ : rungsSide c κ a (i + 2) ≤ fanAboveHumpEvenFarBack c i a μ + rungsSide c μ (!a) (i + 2) + fanAboveHumpEvenFarLast c i b' a μ * 2 ^ i
      · refine fanAboveEnd_fixed g1 (fun v ⟨e, k, h1, h2, h3⟩ => h3 ▸ g4 e k h1 h2) fun w hw => ?_
        obtain ⟨s1, s2, s3, s4⟩ := known w hw.1.2
        rw [← here w hw.2, ← s2, ← s3, ← s4] at hκ
        rw [← seen w hw.1.1] at hν
        beta_reduce
        rw [fanAboveHumpEvenFarEnd, ite_eq_right hν, ite_eq_left hκ, g2, s1, d2, c2, b2, l2, rungs_pair_weight, rungs_pair_weight]
        simp only [fanAboveHumpEvenFar_side_back w, fanAboveHumpEvenFar_side_on w]
        linarith
      · obtain ⟨N, n1, n2, n3⟩ := longRungs_glue (ladders_reverse r1) k1
        refine fanAboveEnd_fixed n1 (fun v ⟨e, k, h1, h2, h3⟩ => h3 ▸ (n3 _).2 (Or.inr (k4 e k h1 h2))) fun w hw => ?_
        obtain ⟨s1, s2, s3, s4⟩ := known w hw.1.2
        rw [← here w hw.2, ← s2, ← s3, ← s4] at hκ
        rw [← seen w hw.1.1] at hν
        beta_reduce
        rw [fanAboveHumpEvenFarEnd, ite_eq_right hν, ite_eq_right hκ, n2, looks_reverse, k2, s1, d2, c2, b2, l2, rungs_pair_weight, rungs_pair_weight]
        simp only [fanAboveHumpEvenFar_side_back w, fanAboveHumpEvenFar_side_on w]
        linarith
    · rcases hv with hv | hv
      · exact Or.inl (d4 _ ((c3 _).2 (Or.inl hv)))
      · rcases fanAboveHumpEvenFar_split a hv with rfl | rfl | hv
        · exact Or.inl d3
        · exact Or.inl m1'
        · rcases fanAboveHumpEvenFar_split a hv with rfl | rfl | hv
          exacts [Or.inr (Or.inl rfl), Or.inl m2', Or.inr (Or.inr hv)]

/-- **From `s` on**: the left loop in place of the first rung. -/
theorem fanAboveHumpEvenFar_from_start (H : RungsLadder G B K c) (hx : x ≤ K) (b : Bool) {F : (Sym2 V → ℝ) → ℝ} (h : FanAboveHumpEvenFarArrive G B K c q x b F) :
    FanAboveEndPlan G B (fun _ => True) (c b x) q (fun v => v ∈ B) fun w => Bef (rungsRung c w) (rungsSide c w) x + F w - rungsRung c w x := by
  obtain ⟨l, l1, l2, l3⟩ := fanAboveHumpTwo_around H hx b
  refine (h l _ l1 l2).mono (fun _ h => h) (fun v hv => ?_) fun _ _ => le_rfl
  rcases fanAboveHumpEven_node H x hv with ⟨e, j, h1, rfl⟩ | h
  exacts [Or.inl (l3 e j h1), Or.inr h]

/-! ### The plans -/

variable [DecidableEq V]

/-- **The plan**: even length `K = 2 M`; `t` in column `M + 1` and `s` in a column `≤ M - 2`, or `t` in column `M - 1` and `s` in a column `≥ M + 2`. -/
theorem fanAboveHumpEvenFar_plan {M : ℕ} (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : ∀ w, Ok w → FanAboveHumpAllNear false K c w) (hK : K = 2 * M) (hx : x ≤ K)
    (far : (x + 2 ≤ M ∧ y = M + 1) ∨ (M + 2 ≤ x ∧ y + 1 = M)) (b b' : Bool) : ∃ W, ModesPlan G Ok B (c b x) (c b' y) (39 / 20) W := by
  rcases far with ⟨h1, rfl⟩ | ⟨h1, h2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, M = x + k + 2 := ⟨M - x - 2, by omega⟩
    have P : FanAboveHumpEvenFarArrive G B K c (c b' (x + k + 3)) x b (fanAboveHumpEvenFarRun c false (fanAboveHumpEvenFarEnd K c b') k x b) := by
      cases k with
      | zero => exact fanAboveHumpEvenFar_end_plan H (by omega) b' b
      | succ k => exact fanAboveHumpEvenFar_step_plan H (by omega) b (fun e => fanAboveHumpEvenFar_run_plan H false (J := x + (k + 1)) (by omega) (fun e => fanAboveHumpEvenFar_alone H (by omega) (fanAboveHumpEvenFar_end_plan H (by omega) b' e)) k (x + 1) e (by omega)) _
    refine fanAboveHumpEqual_modes (fanAboveHumpEvenFar_from_start H hx b P) (fun v hv => hv) fun w hw Q hQ => ?_
    obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H hx (show x + k + 3 ≤ K by omega) hQ
    have R := fanAboveHumpEvenFar_run (h w hw) u n2 m2 (by omega) (J := x + k) (by omega) (by omega) (F := fanAboveHumpEvenFarEnd K c b')
      (fun a W past => fanAboveHumpEvenFar_end_le (h w hw) u n2 m2 (by omega) (by omega) past) k x b _ rfl le_rfl (fanAboveHumpEvenFar_start_past (h w hw) u n2 m2 (by omega) (by omega))
    linarith [mul_le_mul_of_nonneg_left (hc w (nn w hw)) (show (0 : ℝ) ≤ 39 / 20 by norm_num)]
  · obtain ⟨x', rfl, hx'⟩ : ∃ x', x = K - x' ∧ x' ≤ K := ⟨K - x, by omega, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, M = x' + k + 1 + 1 := ⟨M - x' - 2, by omega⟩
    obtain rfl : y = K - (x' + k + 1 + 2) := by omega
    have P := fanAboveHumpEvenFar_step_plan H.turn (show x' < K by omega) b (fun e => fanAboveHumpEvenFar_run_plan H.turn true (F := fanAboveHumpEvenFarTurn K (fun a j => c a (K - j)) b') (J := x' + k + 1 + 1) (by omega)
      (fun e => fanAboveHumpEvenFar_turn_plan H.turn (by omega) b' e) (k + 1) (x' + 1) e (by omega)) ((fanAboveHumpEvenFarOff true : ℝ) * 2 ^ x' / 400)
    refine fanAboveHumpEqual_modes (fanAboveHumpEvenFar_from_start H.turn hx' b P) (fun v hv => hv) fun w hw Q hQ => ?_
    obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H.turn hx' (show x' + k + 1 + 2 ≤ K by omega) hQ
    have near := fanAboveHumpAll_near_turn (h w hw)
    have R := fanAboveHumpEvenFar_run near u n2 m2 (by omega) (J := x' + k + 1 + 1) (by omega) (by omega) (F := fanAboveHumpEvenFarTurn K (fun a j => c a (K - j)) b')
      (fun a W past => fanAboveHumpEvenFar_turn_le near u n2 m2 (by omega) (by omega) (by omega) past) (k + 2) x' b _ (by omega) le_rfl (fanAboveHumpEvenFar_start_past near u n2 m2 (by omega) (by omega))
    unfold fanAboveHumpEvenFarRun at R
    linarith [mul_le_mul_of_nonneg_left (hc w (nn w hw)) (show (0 : ℝ) ≤ 39 / 20 by norm_num)]

/-- **Item (1): full-size links, any even `n ≥ 4`, `t` in column `n/2 - 1` or `n/2 + 1`, `s` farther out in the other half**: ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpEvenFar_start {n : ℕ} {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (far : (2 * y = n + 2 ∧ 2 * x + 4 ≤ n) ∨ (2 * y + 2 = n ∧ n + 4 ≤ 2 * x)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 :=
  fanAboveHumpCross_ratio h1 h2 b b' hx (by omega) (fun e => by rw [Prod.mk.injEq] at e; omega) fun _ _ _ _ H nn near => fanAboveHumpEvenFar_plan (M := n / 2) H nn near (by omega) hx (by omega) b b'

/-- **Together with `EstimatesFanAboveHumpEven`: even `n ≥ 4`, `s` and `t` in different halves, one of them in column `n/2 - 1` or `n/2 + 1`.** -/
theorem fanAboveHumpEvenFar_beside {n : ℕ} (hn : 4 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (halves : (2 * x < n ∧ n < 2 * y) ∨ (2 * y < n ∧ n < 2 * x))
    (beside : (2 * x + 2 = n ∨ 2 * x = n + 2) ∨ 2 * y + 2 = n ∨ 2 * y = n + 2) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  by_cases s : 2 * x + 2 = n ∨ 2 * x = n + 2
  · exact fanAboveHumpEven_start hn h1 h2 b b' hy (by omega)
  · exact fanAboveHumpEvenFar_start h1 h2 b b' hx (by omega)

/-- The same as `min ϑ 2 - 1/20`, for `2 < ϑ < 941/251`, where row E2 is open. -/
theorem fanAboveHumpEvenFar_start_below {n : ℕ} {θ : ℝ} (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (far : (2 * y = n + 2 ∧ 2 * x + 4 ≤ n) ∨ (2 * y + 2 = n ∧ n + 4 ≤ 2 * x)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ min θ 2 - 1 / 20 := by
  obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, -, k⟩ := fanAboveHumpEvenFar_start (by linarith) (by linarith) b b' hx far
  refine ⟨I, c, H, hv, h0, e1, e2, g1, g2, fun J hJ => ⟨(k J hJ).1, (k J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenFar
