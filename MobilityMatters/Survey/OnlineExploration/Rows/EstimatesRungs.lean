module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLadders

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with any number of rungs, `s` and `t` in one end column, ratio `(ϑ + √ϑ)/2`

Hub task #7534, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  This file gives a robot strategy on one more class of
graphs, not on all instances.  **Ladders with `s` and `t` in opposite end columns are not covered** (item (1) of the task, see the end).

## Results

A *ladder* (`RungsLadder`) has the columns `0, …, K` with two nodes each, joined by a rung; on both sides neighbouring columns are joined by a side link.  `K` is arbitrary.

1. **`s` and `t` the two nodes of one end column** (`rungsRule_ladder`): the ratio is at most `(ϑ + √ϑ)/2`, for every number of rungs, all announced intervals and every `ϑ`.
   This is `1.7072` at `ϑ = 2` and `1.4789` at `ϑ = 5/3`.  It is below `min(ϑ, 2)` for `1 < ϑ < 2.43` (`rungsRule_lt`), and by at least `3/16` for `5/3 ≤ ϑ ≤ 2`
   (`rungsRule_gain`).  **The gain depends on `ϑ` only, not on the number of rungs.**
2. **Round trips from a corner** (`RungsLadder.plan_closed`): the same ratio.  An instance has `s ≠ t`, so this case is a plan for a block.  It is used in **trees of blocks**
   (`rungsRule_tree`): every block is a single link, or a ladder that is entered at a corner and left in the same end column.
3. One algorithm, `rungsRule`, does this; on every instance its ratio is at most `ϑ` (`rungsRule_solves`).

## Offline: the outer cycle (`RungsOrder.offline`)

Number the nodes along the outer cycle and let `d` be the distance for the true weights.  No two links cross, so two ways whose ends alternate on the cycle have a common
node (`RungsOrder.cross`).  This gives two inequalities for the distances of four nodes (`RungsMetric.cut`, `RungsMetric.nest`).  With them, positions can be taken out of
a round trip one by one, the last one first (`RungsMetric.drop_last`): **every round trip through all nodes costs at least the sum of `d` over the outer cycle**.  This part holds
for every graph with such an order, not only for ladders.  In a ladder the distance along a side link is the link itself, or the other side link of the gap with the detours
`D` on the left and `C` on the right (`RungsLadder.dist_side`).  So a gap with the side links `x` and `y` costs `min (x + y) (2 min(x, y) + D + C)` (`rungsGap`).

## Online: the rule (`RungsLadder.main`)

The robot comes to a column at its first node.  It sees the side link `x` ahead and all rungs so far; let `l` be the least left detour with all hidden links at their lower ends.

* If `x ≤ √ϑ (l + Y + E)`, with the lower ends `Y` of the other side link and `E` of the detour on the right, it crosses `x`.  It explores everything on the right and comes
  back to the other side.  There it sees `y` and knows the right part.  It crosses `y` if `y ≤ C + x + l`; otherwise it takes the detour `C`, `x`, and the left detour.
* If `x` is dearer, it goes to the other node by the left detour first, crosses `y`, explores the right part from there, takes the right detour `C` (now known) and crosses `y` again.

Only the left detour can cost more than its estimate: by at most `(ϑ - 1) z`, where `z` is the lower weight of its hidden links.  The proof keeps a **credit**
`(ϑ - √ϑ)/2 · min(z, C)`, where `C` is the true distance on the right (`rungs_gap_around`, `rungs_gap_detour`, `rungs_gap_change`).  A hidden link enters the left detour only when its gap
is paid, and this gap costs at least the increase of the credit.  When a detour with hidden part `z` is taken, the credit pays for what the gap itself does not.

## Numerical search (before the proofs, not used in them; about 9 CPU-minutes)

Ladders with 2, 3 and 4 rungs, two weights `lo` and `ϑ lo` per link, local search over the lower ends and the choice of the weights.  The values are the worst instances found, so they are
not upper limits.

*`s` and `t` in one end column, the rule above* (also with `t = s`): at most `1.500` at `ϑ = 2` and `1.334` at `ϑ = 5/3`; proved are `1.7072` and `1.4789`.

*`s` and `t` in opposite end columns*: the rule "follow a shortest walk for the revealed weights and `σ lo` on the hidden links, and plan again at every node".

| `σ` | `ϑ = 2`, 2, 3, 4 rungs | `ϑ = 5/3`, 2, 3, 4 rungs | |
|---|---|---|---|
| `1` | 1.665, 2.068, 1.992 | 1.499, 1.851, 1.818 | fails: above `min(ϑ, 2)` |
| `ϑ` | 1.667, 1.898, 1.815 | 1.500, 1.609, 1.600 | below `min(ϑ, 2)` in the search |
| `√ϑ` | 1.586, 1.711, 1.667 | 1.451, 1.550, 1.476 | the best of the three; no proof |

Each entry is the larger value of `t` on the side of `s` and `t` on the other side.

## Status

| source | Lean | status |
|---|---|---|
| (none) two ways with alternating ends meet | `RungsOrder.cross` | PROVED (hypotheses: `RungsOrder`, `a < b < e < f < N`) |
| (none) a walk through all nodes costs at least the outer cycle | `RungsOrder.offline` | PROVED (hypotheses: `RungsOrder`, weights `≥ 0`) |
| (none) what an offline walk pays on a ladder | `RungsLadder.offline` | PROVED (hypotheses: `RungsLadder`, weights `≥ 0`, start at a corner, end in the same column) |
| (none) one gap: the online price with the credit | `rungs_gap_around`, `rungs_gap_detour`, `rungs_gap_change` | PROVED (hypotheses: the relations between the numbers of one gap, `t = √θ ≥ 1`) |
| (none) a plan followed by a way that depends on what was revealed | `rungs_after` | PROVED (hypotheses: the plan is online, the way depends only on revealed weights) |
| (none) the plan, column by column | `RungsLadder.main` | PROVED (hypotheses: `RungsLadder`, `1 ≤ θ`, lower ends `> 0`) |
| (none) plans with ratio `(θ + √θ)/2`, from a corner to the same column and round trips | `RungsLadder.plan_open`, `RungsLadder.plan_closed`, `RungsEnds.plan` | PROVED (hypotheses: `RungsLadder` or `RungsEnds`, `1 ≤ θ`, lower ends `> 0`) |
| (none) the same as a ratio of `rungsRule` | `rungsRule_ladder` | PROVED (hypothesis: `RungsEnds` between `s` and `t`) |
| (none) ratio below `min(ϑ, 2)` | `rungsRule_lt` | PROVED (hypotheses: `RungsEnds`, `1 < ϑ < 243/100`) |
| (none) ratio at most `min(ϑ, 2) - 3/16` | `rungsRule_gain` | PROVED (hypotheses: `RungsEnds`, `5/3 ≤ ϑ ≤ 2`) |
| (none) trees of blocks | `rungs_layout`, `rungsRule_tree` | PROVED (hypotheses: a layout `BranchTree` whose blocks are `RungsBlock`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `rungsRule` | `rungsRule_solves` | PROVED (no hypothesis: every instance) |
| (none) such instances exist for every number of rungs and `ϑ ≥ 1` | `rungsGraph_ladder`, `rungsKnown_vartheta` | PROVED |
| (none) ladders with `s` and `t` in opposite end columns, a gain that depends on `ϑ` only (item (1)) | none | NOT STATED: open |
| (none) ladders that force `min(ϑ, 2)` (item (3)) | none | NOT STATED: none found |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **`s` and `t` in opposite end columns** (item (1)).  The offline bound by the outer cycle is for round trips, or for ends that are neighbours on the outer cycle.  A walk between opposite
  ends uses the two side links of a gap an odd number of times together, so the gaps no longer separate in this way.
* `s` or `t` inside the ladder, and `s`, `t` in one column that is not an end column.
* `ϑ ≥ 2.44`: there `(ϑ + √ϑ)/2` is above `2`.  The best ratio on these ladders: the search found nothing above `(1 + ϑ)/2` for this rule, up to rounding (`1.334` at `ϑ = 5/3`).
* A lower bound for every strategy.  Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesRungs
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

/-! ## The ratio -/

/-- The ratio of the rule on ladders: `(θ + √θ)/2`. -/
noncomputable def rungsRatio (θ : ℝ) : ℝ := (θ + √θ) / 2

/-- The credit per unit of hidden weight on the left detour: `(θ - √θ)/2`. -/
noncomputable def rungsCredit (θ : ℝ) : ℝ := (θ - √θ) / 2

/-- The ratio is at least `1`. -/
theorem rungsRatio_ge {θ : ℝ} (hθ : 1 ≤ θ) : 1 ≤ rungsRatio θ := by
  have : 1 ≤ √θ := Real.one_le_sqrt.2 hθ
  unfold rungsRatio; linarith

/-- The credit is not negative. -/
theorem rungsCredit_nonneg {θ : ℝ} (hθ : 1 ≤ θ) : 0 ≤ rungsCredit θ := by
  have h1 : 1 ≤ √θ := Real.one_le_sqrt.2 hθ
  have h2 : √θ * √θ = θ := Real.mul_self_sqrt (by linarith)
  unfold rungsCredit; nlinarith

/-- The ratio is below `θ`, for `θ > 1`. -/
theorem rungsRatio_lt {θ : ℝ} (hθ : 1 < θ) : rungsRatio θ < θ := by
  have h1 : 1 < √θ := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have h2 : √θ * √θ = θ := Real.mul_self_sqrt (by linarith)
  unfold rungsRatio; nlinarith

/-- The ratio is below `2`, for `θ < 243/100`. -/
theorem rungsRatio_lt_two {θ : ℝ} (hθ : θ < 243 / 100) : rungsRatio θ < 2 := by
  have h : √θ < 157 / 100 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  unfold rungsRatio; linarith

/-! ## One column gap: the numbers -/

section Gap

variable {t x y Y z z' l D C E : ℝ}

/-- The first side link is crossed, and the other side link on the way back. -/
theorem rungs_gap_around (ht : 1 ≤ t) (hx : 0 ≤ x) (hY : 0 ≤ Y) (hy : Y ≤ y) (hz : 0 ≤ z) (hzl : z ≤ l) (hD : l ≤ D) (hE : 0 ≤ E) (hC : E ≤ C)
    (h1 : x ≤ t * (l + Y + E)) (h2 : y ≤ C + x + l) (hz' : z' ≤ z + Y) :
    x + y + (t ^ 2 - t) / 2 * min z' C ≤ (t ^ 2 + t) / 2 * min (x + y) (2 * min x y + D + C) + (t ^ 2 - t) / 2 * min z (x + y + C) := by
  have hc : 0 ≤ (t ^ 2 - t) / 2 := by nlinarith
  have k1 := min_le_left z' C
  have k2 := min_le_right z' C
  have a1 : min z' C ≤ min (x + y) (2 * min x y + D + C) + min z (x + y + C) := by
    rcases min_choice z (x + y + C) with h | h <;> rcases min_choice (x + y) (2 * min x y + D + C) with h' | h' <;> rcases min_choice x y with h'' | h'' <;>
      rw [h, h'] <;> (try rw [h'']) <;> linarith
  have a2 : x + y ≤ t * min (x + y) (2 * min x y + D + C) := by
    rcases min_choice (x + y) (2 * min x y + D + C) with h' | h'
    · rw [h']; nlinarith
    · rw [h']
      rcases min_choice x y with h'' | h'' <;> rw [h'']
      · nlinarith [mul_nonneg (sub_nonneg.2 ht) (by linarith : 0 ≤ 2 * x + D + C)]
      · nlinarith [mul_nonneg (sub_nonneg.2 ht) (by linarith : 0 ≤ y), mul_le_mul_of_nonneg_left (by linarith : l + Y + E ≤ D + y + C) (by linarith : 0 ≤ t)]
  nlinarith [mul_le_mul_of_nonneg_left a1 hc]

/-- The first side link is crossed, and on the way back the detour is taken. -/
theorem rungs_gap_detour (ht : 1 ≤ t) (hx : 0 ≤ x) (hz : 0 ≤ z) (hzl : z ≤ l) (hD : l ≤ D) (hC : 0 ≤ C) (h2 : C + x + l ≤ y) :
    2 * x + C + (l + (t ^ 2 - 1) * z) + (t ^ 2 - t) / 2 * min z' C ≤
      (t ^ 2 + t) / 2 * min (x + y) (2 * min x y + D + C) + (t ^ 2 - t) / 2 * min z (x + y + C) := by
  have hc : 0 ≤ (t ^ 2 - t) / 2 := by nlinarith
  have k2 := mul_le_mul_of_nonneg_left (min_le_right z' C) hc
  rw [min_eq_left (show z ≤ x + y + C by linarith)]
  have a1 : 2 * x + C + l ≤ min (x + y) (2 * min x y + D + C) := by
    rw [min_eq_left (show x ≤ y by linarith)]
    exact le_min (by linarith) (by linarith)
  have a2 := mul_le_mul_of_nonneg_left a1 (by nlinarith : 0 ≤ (t ^ 2 + t) / 2)
  have a3 := mul_nonneg (sub_nonneg.2 ht) hC
  have a4 : 0 ≤ (t ^ 2 + t) / 2 - 1 := by nlinarith
  nlinarith [mul_nonneg a4 hx, mul_nonneg a4 (sub_nonneg.2 hzl)]

/-- The first side link is dear: the robot changes sides first. -/
theorem rungs_gap_change (ht : 1 ≤ t) (hY : 0 ≤ Y) (hy : Y ≤ y) (hy' : y ≤ t ^ 2 * Y) (hz : 0 ≤ z) (hzl : z ≤ l) (hD : l ≤ D) (hE : 0 ≤ E) (hC : E ≤ C)
    (hC' : C ≤ t ^ 2 * E) (h1 : t * (l + Y + E) ≤ x) (hz' : z' ≤ z) :
    l + (t ^ 2 - 1) * z + 2 * y + C + (t ^ 2 - t) / 2 * min z' C ≤
      (t ^ 2 + t) / 2 * min (x + y) (2 * min x y + D + C) + (t ^ 2 - t) / 2 * min z (x + y + C) := by
  have hc : 0 ≤ (t ^ 2 - t) / 2 := by nlinarith
  have h0 : l + Y + E ≤ x := by nlinarith
  have hr : t ≤ (t ^ 2 + t) / 2 := by linarith
  have k1 := mul_le_mul_of_nonneg_left ((min_le_left z' C).trans hz') hc
  have k2 := mul_le_mul_of_nonneg_left (min_le_right z' C) hc
  rw [min_eq_left (show z ≤ x + y + C by linarith)]
  have hx : 0 ≤ x := by linarith
  have a1 : l + (t ^ 2 - 1) * z + 2 * y + C ≤ t * x + y := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ t)
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ t ^ 2 - 1) (sub_nonneg.2 hzl)]
  have a2 : y ≤ t * x := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ t)
    nlinarith [mul_nonneg (sq_nonneg t) (add_nonneg (hz.trans hzl) hE)]
  have a3 : 0 ≤ (t ^ 2 + t) / 2 - 1 := by nlinarith
  rcases min_choice (x + y) (2 * min x y + D + C) with h' | h'
  · rw [h']
    nlinarith [mul_le_mul_of_nonneg_right hr hx, mul_nonneg a3 (hY.trans hy)]
  · rw [h']
    rcases min_choice x y with h'' | h'' <;> rw [h'']
    · have a4 := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ 2 * x + D + C)
      nlinarith [mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ D + C)]
    · have a4 := mul_le_mul_of_nonneg_left (by linarith : 2 * y + l + C ≤ 2 * y + D + C) (by linarith : 0 ≤ (t ^ 2 + t) / 2)
      have a5 := mul_nonneg a3 (hY.trans hy)
      have a6 := mul_nonneg a3 (sub_nonneg.2 hzl)
      rcases le_total z C with h | h
      · nlinarith [mul_nonneg a3 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 ht) hz]
      · nlinarith [mul_nonneg (sub_nonneg.2 ht) (hE.trans hC)]

end Gap

/-! ## Ladders -/

section Ladder

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- **The block `B` is a ladder** with the columns `0, …, K`: the nodes `c false j` and `c true j` of a column are joined by a rung, and on both sides neighbouring
columns are joined by a side link.  `K` is arbitrary. -/
structure RungsLadder (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) : Prop where
  inj : ∀ a b i j, i ≤ K → j ≤ K → c a i = c b j → a = b ∧ i = j
  mem : ∀ x, x ∈ B ↔ ∃ a, ∃ j ≤ K, c a j = x
  link : ∀ x y, BranchLink G B x y ↔ (∃ a, ∃ j ≤ K, x = c a j ∧ y = c (!a) j) ∨ ∃ a, ∃ j < K, (x = c a j ∧ y = c a (j + 1)) ∨ (x = c a (j + 1) ∧ y = c a j)

/-- The weight of the side link from column `j` to column `j + 1` on the side `a`. -/
def rungsSide (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : ℝ := w s(c a j, c a (j + 1))

/-- The weight of the rung `j`. -/
def rungsRung (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (j : ℕ) : ℝ := w s(c false j, c true j)

/-- Both side links of a gap together. -/
def rungsBoth (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (j : ℕ) : ℝ := rungsSide c w false j + rungsSide c w true j

/-- The distance between the two nodes of column `j` in the columns `j, …, j + d`. -/
noncomputable def rungsRight (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℕ → ℕ → ℝ
  | 0, j => rungsRung c w j
  | d + 1, j => min (rungsRung c w j) (rungsBoth c w j + rungsRight c w d (j + 1))

/-- The distance between the two nodes of column `j` in the columns `0, …, j`. -/
noncomputable def rungsLeft (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℕ → ℝ
  | 0 => rungsRung c w 0
  | j + 1 => min (rungsRung c w (j + 1)) (rungsBoth c w j + rungsLeft c w j)

/-- The distance on the right, one column more. -/
theorem rungsRight_succ (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (d j : ℕ) :
    rungsRight c w (d + 1) j = min (rungsRung c w j) (rungsBoth c w j + rungsRight c w d (j + 1)) := rfl

/-- The offline price of a gap, with detour `D` on the left and `C` on the right. -/
noncomputable def rungsGap (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (j : ℕ) (D C : ℝ) : ℝ :=
  min (rungsBoth c w j) (2 * min (rungsSide c w false j) (rungsSide c w true j) + D + C)

/-- The offline price of the columns `j, …, j + d`, from one node of column `j` to the other one, if the left detour is `D`. -/
noncomputable def rungsPrice (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, D => D
  | d + 1, j, D => rungsGap c w j D (rungsRight c w d (j + 1)) + rungsPrice c w d (j + 1) (min (rungsRung c w (j + 1)) (rungsBoth c w j + D))

/-- The rung, from either side. -/
theorem rungs_rung (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : w s(c a j, c (!a) j) = rungsRung c w j := by
  cases a
  · rfl
  · exact congrArg w Sym2.eq_swap

/-- Both side links, from either side. -/
theorem rungs_both (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : rungsBoth c w j = rungsSide c w a j + rungsSide c w (!a) j := by
  cases a
  · rfl
  · exact add_comm _ _

/-- The price of a gap, from either side. -/
theorem rungs_gap (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) (D C : ℝ) :
    rungsGap c w j D C = min (rungsSide c w a j + rungsSide c w (!a) j) (2 * min (rungsSide c w a j) (rungsSide c w (!a) j) + D + C) := by
  unfold rungsGap
  rw [rungs_both w a]
  cases a
  · rfl
  · rw [min_comm (rungsSide c w false j)]; rfl

/-- The weight of a single step. -/
theorem rungs_pair_weight (w : Sym2 V → ℝ) (p q : V) : walkWeight w [p, q] = w s(p, q) := by simp [walkWeight]

/-- A single step is a way. -/
theorem rungs_pair {p q : V} (h : BranchLink G B p q) : LooksWay G B p q [p, q] :=
  ⟨rfl, rfl, List.isChain_pair.2 h, fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.2.1
    · rw [List.mem_singleton.1 hx]; exact h.2.2⟩

/-- The rung is a link. -/
theorem RungsLadder.rung (H : RungsLadder G B K c) (a : Bool) {j : ℕ} (hj : j ≤ K) : BranchLink G B (c a j) (c (!a) j) :=
  (H.link _ _).2 (Or.inl ⟨a, j, hj, rfl, rfl⟩)

/-- The side link is a link. -/
theorem RungsLadder.side (H : RungsLadder G B K c) (a : Bool) {j : ℕ} (hj : j < K) : BranchLink G B (c a j) (c a (j + 1)) :=
  (H.link _ _).2 (Or.inr ⟨a, j, hj, Or.inl ⟨rfl, rfl⟩⟩)

/-- The nodes are in the block. -/
theorem RungsLadder.node (H : RungsLadder G B K c) (a : Bool) {j : ℕ} (hj : j ≤ K) : c a j ∈ B := (H.mem _).2 ⟨a, j, hj, rfl⟩

/-! ### The shortest way on the right, when everything there is known -/

/-- The shortest way from `c a j` to the other node of the column in the columns `j, …, j + d`. -/
noncomputable def rungsBack (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℕ → ℕ → Bool → List V
  | 0, j, a => [c a j, c (!a) j]
  | d + 1, j, a => if rungsRung c w j ≤ rungsBoth c w j + rungsRight c w d (j + 1) then [c a j, c (!a) j] else
      [c a j, c a (j + 1)].dropLast ++ ((rungsBack c w d (j + 1) a).dropLast ++ [c (!a) (j + 1), c (!a) j])

/-- It is a way with the right weight. -/
theorem RungsLadder.back (H : RungsLadder G B K c) (w : Sym2 V → ℝ) (a : Bool) : ∀ d j, j + d ≤ K →
    LooksWay G B (c a j) (c (!a) j) (rungsBack c w d j a) ∧ walkWeight w (rungsBack c w d j a) = rungsRight c w d j
  | 0, j, h => ⟨rungs_pair (H.rung a h), by rw [rungsBack, rungs_pair_weight, rungs_rung w a]; rfl⟩
  | d + 1, j, h => by
    rw [rungsBack, rungsRight_succ]
    split_ifs with h1
    · exact ⟨rungs_pair (H.rung a (by omega)), by rw [rungs_pair_weight, rungs_rung w a, min_eq_left h1]⟩
    · obtain ⟨h2, h3⟩ := H.back w a d (j + 1) (by omega)
      have k1 := rungs_pair (H.side a (show j < K by omega))
      have k2 := rungs_pair (looks_symm (H.side (!a) (show j < K by omega)))
      have k3 := h2.glue k2
      refine ⟨k1.glue k3, ?_⟩
      rw [looks_glue_weight w k1.last k3.head, looks_glue_weight w h2.last k2.head, h3, rungs_pair_weight, rungs_pair_weight, min_eq_right (not_le.1 h1).le, rungs_both w a,
        Sym2.eq_swap (a := c (!a) (j + 1))]
      unfold rungsSide; ring

/-- The way depends only on the links that touch these columns. -/
theorem rungs_back_congr {w w' : Sym2 V → ℝ} : ∀ d j, (∀ b i, j ≤ i → i ≤ j + d → ∀ E, c b i ∈ E → w E = w' E) →
    rungsRight c w d j = rungsRight c w' d j ∧ ∀ a, rungsBack c w d j a = rungsBack c w' d j a
  | 0, j, h => ⟨h false j le_rfl le_rfl _ (by simp), fun _ => rfl⟩
  | d + 1, j, h => by
    obtain ⟨h1, h2⟩ := rungs_back_congr d (j + 1) fun b i hi hi' => h b i (by omega) (by omega)
    have h3 : rungsRung c w j = rungsRung c w' j := h false j le_rfl (by omega) _ (by simp)
    have h4 : rungsBoth c w j = rungsBoth c w' j :=
      congrArg₂ (· + ·) (h false j le_rfl (by omega) _ (by simp)) (h true j le_rfl (by omega) _ (by simp))
    refine ⟨by rw [rungsRight_succ, rungsRight_succ, h1, h3, h4], fun a => ?_⟩
    rw [rungsBack, rungsBack, h1, h2, h3, h4]

/-- **A plan followed by a way that depends only on what the plan has revealed.** -/
theorem rungs_after {p : V} {W T : (Sym2 V → ℝ) → List V} (hW : ModesOnline W) (hl : ∀ w, (W w).getLast? = some p) (hh : ∀ w, (T w).head? = some p)
    (h : ∀ w w', W w = W w' → (∀ E, (∃ x ∈ W w, x ∈ E) → w E = w' E) → T w = T w') : ModesOnline fun w => (W w).dropLast ++ T w := by
  have pre : ∀ w, W w <+: (W w).dropLast ++ T w := fun w => by
    obtain ⟨A, T', h1, -, h3⟩ := looks_glue (hl w) (hh w)
    rw [h3]; nth_rw 1 [h1]; exact ⟨T', by simp⟩
  intro w w'
  rcases hW w w' with h1 | ⟨q, E, h1, h2, h3, h4⟩
  · by_cases hall : ∀ E, (∃ x ∈ W w, x ∈ E) → w E = w' E
    · left; simp only [h w w' h1 hall, h1]
    · push Not at hall
      obtain ⟨E, h2, h3⟩ := hall
      exact Or.inr ⟨W w, E, pre w, (h1 ▸ List.prefix_rfl : W w <+: W w').trans (pre w'), h2, h3⟩
  · exact Or.inr ⟨q, E, h1.trans (pre w), h2.trans (pre w'), h3, h4⟩

/-! ### Weights inside the intervals -/

variable {lo w : Sym2 V → ℝ} {θ : ℝ}

/-- Side links and rungs of an admitted weight. -/
theorem RungsLadder.ok (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hw : ChordsOk G B lo θ w) :
    (∀ a j, j < K → 0 < rungsSide c lo a j ∧ rungsSide c lo a j ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ θ * rungsSide c lo a j) ∧
      ∀ j, j ≤ K → 0 < rungsRung c lo j ∧ rungsRung c lo j ≤ rungsRung c w j ∧ rungsRung c w j ≤ θ * rungsRung c lo j :=
  ⟨fun a _ hj => ⟨hlo _ _ (H.side a hj), hw _ _ (H.side a hj)⟩, fun _ hj => ⟨hlo _ _ (H.rung false hj), hw _ _ (H.rung false hj)⟩⟩

/-- The distance on the right lies in its interval. -/
theorem RungsLadder.right_ok (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hw : ChordsOk G B lo θ w) : ∀ d j, j + d ≤ K →
    0 ≤ rungsRight c lo d j ∧ rungsRight c lo d j ≤ rungsRight c w d j ∧ rungsRight c w d j ≤ θ * rungsRight c lo d j
  | 0, j, h => by
    obtain ⟨h1, h2, h3⟩ := (H.ok hlo hw).2 j h
    exact ⟨h1.le, h2, h3⟩
  | d + 1, j, h => by
    obtain ⟨h1, h2, h3⟩ := (H.ok hlo hw).2 j (by omega)
    obtain ⟨h4, h5, h6⟩ := H.right_ok hθ hlo hw d (j + 1) (by omega)
    obtain ⟨a1, a2, a3⟩ := (H.ok hlo hw).1 false j (by omega)
    obtain ⟨b1, b2, b3⟩ := (H.ok hlo hw).1 true j (by omega)
    rw [rungsRight_succ, rungsRight_succ]
    unfold rungsBoth
    refine ⟨le_min h1.le (by linarith), min_le_min h2 (by linarith), ?_⟩
    rw [mul_min_of_nonneg _ _ (by linarith)]
    exact min_le_min h3 (by linarith)

/-! ### The plan -/

/-- **A plan for the columns `j, …, j + d`** (all columns `≥ j` when `j + d = K`).  The robot is at the first node `c a j` of the column, sees the side link `x` ahead, and
knows a way `P` through the visited part to the other node; `l` is the lower estimate for `P` and `z` its hidden part; `D` is the true distance on the left.  The
robot visits all columns `≥ j` and ends at the other node of column `j`. -/
def RungsFrom (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (d j : ℕ) : Prop :=
  ∀ (a : Bool) (x l : ℝ) (P : List V), LooksWay G B (c a j) (c (!a) j) P →
    ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B (c a j) (c (!a) j) (W w)) ∧ ∀ w, (∀ b i, j ≤ i → i ≤ K → c b i ∈ W w) ∧
      (ChordsOk G B lo θ w → rungsSide c w a j = x → ∀ z D, 0 ≤ z → z ≤ l → l ≤ D → D ≤ rungsRung c w j → walkWeight w P ≤ l + (θ - 1) * z →
        walkWeight w (W w) ≤ rungsRatio θ * rungsPrice c w d j D + rungsCredit θ * min z (rungsRight c w d j))

/-- The first side link is not dear: cross it. -/
theorem RungsLadder.cross [DecidableEq V] (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {d j : ℕ} (hj : j + (d + 1) = K)
    (ih : RungsFrom G B K c lo θ d (j + 1)) {a : Bool} {x l : ℝ} {P : List V} (hP : LooksWay G B (c a j) (c (!a) j) P)
    (hflip : x ≤ √θ * (l + rungsSide c lo (!a) j + rungsRight c lo d (j + 1))) : ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B (c a j) (c (!a) j) (W w)) ∧ ∀ w, (∀ b i, j ≤ i → i ≤ K → c b i ∈ W w) ∧
      (ChordsOk G B lo θ w → rungsSide c w a j = x → ∀ z D, 0 ≤ z → z ≤ l → l ≤ D → D ≤ rungsRung c w j → walkWeight w P ≤ l + (θ - 1) * z →
        walkWeight w (W w) ≤ rungsRatio θ * rungsPrice c w (d + 1) j D + rungsCredit θ * min z (rungsRight c w (d + 1) j)) := by
  have ht : 1 ≤ √θ := Real.one_le_sqrt.2 hθ
  have ht2 : √θ ^ 2 = θ := Real.sq_sqrt (by linarith)
  have hjK : j < K := by omega
  have s1 := rungs_pair (H.side a hjK)
  have s2 := rungs_pair (H.side (!a) hjK)
  have r1 := rungs_pair (looks_symm (H.side a hjK))
  have r2 := rungs_pair (looks_symm (H.side (!a) hjK))
  have hback : ∀ (w : Sym2 V → ℝ) b, w s(c b (j + 1), c b j) = rungsSide c w b j := fun w b => congrArg w Sym2.eq_swap
  -- what the columns after `j` reveal
  have hcong : ∀ (W : (Sym2 V → ℝ) → List V), (∀ w b i, j + 1 ≤ i → i ≤ K → c b i ∈ W w) → ∀ w w', (∀ E, (∃ x ∈ W w, x ∈ E) → w E = w' E) →
      rungsRight c w d (j + 1) = rungsRight c w' d (j + 1) ∧ (∀ b, rungsBack c w d (j + 1) b = rungsBack c w' d (j + 1) b) ∧
        rungsSide c w (!a) j = rungsSide c w' (!a) j := fun W hc w w' h => by
    obtain ⟨h1, h2⟩ := rungs_back_congr (c := c) (w := w) (w' := w') d (j + 1) fun b i hi hi' E hE => h E ⟨_, hc w b i hi (by omega), hE⟩
    exact ⟨h1, h2, h _ ⟨_, hc w (!a) (j + 1) le_rfl (by omega), by simp⟩⟩
  refine looks_step (Good := fun w L => (∀ b i, j ≤ i → i ≤ K → c b i ∈ L) ∧
    (ChordsOk G B lo θ w → rungsSide c w a j = x → ∀ z D, 0 ≤ z → z ≤ l → l ≤ D → D ≤ rungsRung c w j → walkWeight w P ≤ l + (θ - 1) * z →
      walkWeight w L ≤ rungsRatio θ * rungsPrice c w (d + 1) j D + rungsCredit θ * min z (rungsRight c w (d + 1) j))) s1 (fun _ => 0) fun ν => ?_
  have hP' := r1.glue (hP.glue s2)
  let far := x + rungsSide c lo (!a) j + l
  let P' := if rungsRung c ν (j + 1) ≤ far then [c a (j + 1), c (!a) (j + 1)] else [c a (j + 1), c a j].dropLast ++ (P.dropLast ++ [c (!a) j, c (!a) (j + 1)])
  have hPw : LooksWay G B (c a (j + 1)) (c (!a) (j + 1)) P' := by
    simp only [P']; split_ifs
    · exact rungs_pair (H.rung a (by omega))
    · exact hP'
  obtain ⟨W, k1, k2, k3⟩ := ih a (rungsSide c ν a (j + 1)) (min (rungsRung c ν (j + 1)) far) P' hPw
  let T : (Sym2 V → ℝ) → List V := fun w => if rungsSide c w (!a) j ≤ rungsRight c w d (j + 1) + x + l then [c (!a) (j + 1), c (!a) j] else
    (rungsBack c w d (j + 1) (!a)).dropLast ++ ([c a (j + 1), c a j].dropLast ++ P)
  have hb : ∀ w, LooksWay G B (c (!a) (j + 1)) (c a (j + 1)) (rungsBack c w d (j + 1) (!a)) ∧ walkWeight w (rungsBack c w d (j + 1) (!a)) = rungsRight c w d (j + 1) :=
    fun w => by have := H.back w (!a) d (j + 1) (by omega); rwa [Bool.not_not] at this
  have hT : ∀ w, LooksWay G B (c (!a) (j + 1)) (c (!a) j) (T w) := fun w => by
    simp only [T]; split_ifs
    · exact r2
    · exact (hb w).1.glue (r1.glue hP)
  refine ⟨_, rungs_after k1 (fun w => (k2 w).last) (fun w => (hT w).head) fun w w' _ h => ?_, fun w => (k2 w).glue (hT w), fun w hν => ⟨fun b i h1 h2 => ?_, ?_⟩⟩
  · obtain ⟨e1, e2, e3⟩ := hcong W (fun w => (k3 w).1) w w' h
    simp only [T, e1, e2, e3]
  · rw [looks_glue_mem s1.last ((k2 w).glue (hT w)).head, looks_glue_mem (k2 w).last (hT w).head]
    rcases h1.eq_or_lt with rfl | h1
    · by_cases hb : b = a
      · rw [hb]; left; simp
      · rw [show b = !a by cases a <;> cases b <;> simp_all]; exact Or.inr (Or.inr (List.mem_of_mem_getLast? (hT w).last))
    · exact Or.inr (Or.inl ((k3 w).1 b i h1 h2))
  · intro hw hx z D hz hzl hD hR hPz
    have q1 : rungsSide c w a (j + 1) = rungsSide c ν a (j + 1) := by
      rw [← hν]; exact (looks_seen (x := c a (j + 1)) (by simp) (by simp)).symm
    have q2 : rungsRung c w (j + 1) = rungsRung c ν (j + 1) := by
      rw [← hν, ← rungs_rung _ a, ← rungs_rung _ a]; exact (looks_seen (x := c a (j + 1)) (by simp) (by simp)).symm
    obtain ⟨y1, y2, y3⟩ := (H.ok hlo hw).1 (!a) j hjK
    obtain ⟨x1, x2, -⟩ := (H.ok hlo hw).1 a j hjK
    obtain ⟨u1, u2, u3⟩ := H.right_ok hθ hlo hw d (j + 1) (by omega)
    obtain ⟨v1, v2, -⟩ := (H.ok hlo hw).2 (j + 1) (by omega)
    have hx0 : 0 ≤ x := by rw [← hx]; linarith
    -- the state at column `j + 1`
    obtain ⟨z', hz0, hz1, hz2, hz3⟩ : ∃ z', 0 ≤ z' ∧ z' ≤ min (rungsRung c ν (j + 1)) far ∧ z' ≤ z + rungsSide c lo (!a) j ∧
        walkWeight w P' ≤ min (rungsRung c ν (j + 1)) far + (θ - 1) * z' := by
      by_cases hr : rungsRung c ν (j + 1) ≤ far
      · refine ⟨0, le_rfl, le_min (by linarith) (by simp only [far]; linarith), by linarith, ?_⟩
        simp only [P', ite_eq_left hr]
        rw [min_eq_left hr, rungs_pair_weight, rungs_rung w a, q2]; linarith
      · refine ⟨z + rungsSide c lo (!a) j, by linarith, ?_, le_rfl, ?_⟩
        · rw [min_eq_right (not_le.1 hr).le]; simp only [far]; linarith
        · simp only [P', ite_eq_right hr]
          rw [min_eq_right (not_le.1 hr).le, looks_glue_weight w r1.last (hP.glue s2).head, looks_glue_weight w hP.last s2.head, rungs_pair_weight, rungs_pair_weight, hback w a, hx]
          have : w s(c (!a) j, c (!a) (j + 1)) = rungsSide c w (!a) j := rfl
          have e : (θ - 1) * (z + rungsSide c lo (!a) j) = (θ - 1) * z + (θ * rungsSide c lo (!a) j - rungsSide c lo (!a) j) := by ring
          rw [this, e]; simp only [far]; linarith
    have key := (k3 w).2 hw q1 z' (min (rungsRung c w (j + 1)) (rungsBoth c w j + D)) hz0 hz1
      (by rw [q2, rungs_both w a, hx]; exact min_le_min le_rfl (by simp only [far]; linarith)) (min_le_left _ _) hz3
    rw [looks_glue_weight w s1.last ((k2 w).glue (hT w)).head, looks_glue_weight w (k2 w).last (hT w).head, rungs_pair_weight]
    have e0 : w s(c a j, c a (j + 1)) = x := hx
    have e1 : min z (rungsRight c w (d + 1) j) = min z (x + rungsSide c w (!a) j + rungsRight c w d (j + 1)) := by
      rw [rungsRight_succ, ← min_assoc, min_eq_left (by linarith : z ≤ rungsRung c w j), rungs_both w a, hx]
    rw [e0, e1]
    show _ ≤ rungsRatio θ * (rungsGap c w j D (rungsRight c w d (j + 1)) + _) + _
    rw [rungs_gap w a, hx, mul_add]
    have hρ : rungsRatio θ = (√θ ^ 2 + √θ) / 2 := by rw [ht2]; rfl
    have hc : rungsCredit θ = (√θ ^ 2 - √θ) / 2 := by rw [ht2]; rfl
    by_cases hy : rungsSide c w (!a) j ≤ rungsRight c w d (j + 1) + x + l
    · have g := rungs_gap_around (z' := z') ht hx0 y1.le y2 hz hzl hD u1 u2 hflip hy hz2
      have eT : walkWeight w (T w) = rungsSide c w (!a) j := by simp only [T, ite_eq_left hy]; rw [rungs_pair_weight, hback w]
      rw [← hρ, ← hc] at g
      rw [eT]; linarith
    · have g := rungs_gap_detour (z' := z') ht hx0 hz hzl hD (u1.trans u2) (not_le.1 hy).le
      have eT : walkWeight w (T w) = rungsRight c w d (j + 1) + (x + walkWeight w P) := by
        simp only [T, ite_eq_right hy]
        rw [looks_glue_weight w (hb w).1.last (r1.glue hP).head, looks_glue_weight w r1.last hP.head, (hb w).2, rungs_pair_weight, hback w, hx]
      rw [← hρ, ← hc, ht2] at g
      rw [eT]; linarith

/-- The first side link is dear: change sides first. -/
theorem RungsLadder.change [DecidableEq V] (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {d j : ℕ} (hj : j + (d + 1) = K)
    (ih : RungsFrom G B K c lo θ d (j + 1)) {a : Bool} {x l : ℝ} {P : List V} (hP : LooksWay G B (c a j) (c (!a) j) P)
    (hflip' : √θ * (l + rungsSide c lo (!a) j + rungsRight c lo d (j + 1)) ≤ x) : ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B (c a j) (c (!a) j) (W w)) ∧ ∀ w, (∀ b i, j ≤ i → i ≤ K → c b i ∈ W w) ∧
      (ChordsOk G B lo θ w → rungsSide c w a j = x → ∀ z D, 0 ≤ z → z ≤ l → l ≤ D → D ≤ rungsRung c w j → walkWeight w P ≤ l + (θ - 1) * z →
        walkWeight w (W w) ≤ rungsRatio θ * rungsPrice c w (d + 1) j D + rungsCredit θ * min z (rungsRight c w (d + 1) j)) := by
  have ht : 1 ≤ √θ := Real.one_le_sqrt.2 hθ
  have ht2 : √θ ^ 2 = θ := Real.sq_sqrt (by linarith)
  have hjK : j < K := by omega
  have s1 := rungs_pair (H.side a hjK)
  have s2 := rungs_pair (H.side (!a) hjK)
  have r1 := rungs_pair (looks_symm (H.side a hjK))
  have r2 := rungs_pair (looks_symm (H.side (!a) hjK))
  have hback : ∀ (w : Sym2 V → ℝ) b, w s(c b (j + 1), c b j) = rungsSide c w b j := fun w b => congrArg w Sym2.eq_swap
  -- what the columns after `j` reveal
  have hcong : ∀ (W : (Sym2 V → ℝ) → List V), (∀ w b i, j + 1 ≤ i → i ≤ K → c b i ∈ W w) → ∀ w w', (∀ E, (∃ x ∈ W w, x ∈ E) → w E = w' E) →
      rungsRight c w d (j + 1) = rungsRight c w' d (j + 1) ∧ (∀ b, rungsBack c w d (j + 1) b = rungsBack c w' d (j + 1) b) ∧
        rungsSide c w (!a) j = rungsSide c w' (!a) j := fun W hc w w' h => by
    obtain ⟨h1, h2⟩ := rungs_back_congr (c := c) (w := w) (w' := w') d (j + 1) fun b i hi hi' E hE => h E ⟨_, hc w b i hi (by omega), hE⟩
    exact ⟨h1, h2, h _ ⟨_, hc w (!a) (j + 1) le_rfl (by omega), by simp⟩⟩
  have hl' := hP.glue s2
  refine looks_step (Good := fun w L => (∀ b i, j ≤ i → i ≤ K → c b i ∈ L) ∧
    (ChordsOk G B lo θ w → rungsSide c w a j = x → ∀ z D, 0 ≤ z → z ≤ l → l ≤ D → D ≤ rungsRung c w j → walkWeight w P ≤ l + (θ - 1) * z →
      walkWeight w L ≤ rungsRatio θ * rungsPrice c w (d + 1) j D + rungsCredit θ * min z (rungsRight c w (d + 1) j))) hl' (fun _ => 0) fun ν => ?_
  have hrev := ladders_reverse hP
  have hP' := r2.glue (hrev.glue s1)
  let far := x + rungsSide c ν (!a) j + l
  let P' := if rungsRung c ν (j + 1) ≤ far then [c (!a) (j + 1), c a (j + 1)] else [c (!a) (j + 1), c (!a) j].dropLast ++ (P.reverse.dropLast ++ [c a j, c a (j + 1)])
  have hrung := H.rung (!a) (show j + 1 ≤ K by omega)
  rw [Bool.not_not] at hrung
  have hPw : LooksWay G B (c (!a) (j + 1)) (c (!(!a)) (j + 1)) P' := by
    rw [Bool.not_not]
    simp only [P']; split_ifs
    · exact rungs_pair hrung
    · exact hP'
  obtain ⟨W, k1, k2, k3⟩ := ih (!a) (rungsSide c ν (!a) (j + 1)) (min (rungsRung c ν (j + 1)) far) P' hPw
  simp only [Bool.not_not] at k2
  let T : (Sym2 V → ℝ) → List V := fun w => (rungsBack c w d (j + 1) a).dropLast ++ [c (!a) (j + 1), c (!a) j]
  have hb := fun w => H.back w a d (j + 1) (by omega)
  have hT : ∀ w, LooksWay G B (c a (j + 1)) (c (!a) j) (T w) := fun w => (hb w).1.glue r2
  refine ⟨_, rungs_after k1 (fun w => (k2 w).last) (fun w => (hT w).head) fun w w' _ h => ?_, fun w => (k2 w).glue (hT w), fun w hν => ⟨fun b i h1 h2 => ?_, ?_⟩⟩
  · obtain ⟨-, e2, -⟩ := hcong W (fun w => (k3 w).1) w w' h
    simp only [T, e2]
  · rw [looks_glue_mem hl'.last ((k2 w).glue (hT w)).head, looks_glue_mem (k2 w).last (hT w).head, looks_glue_mem hP.last s2.head]
    rcases h1.eq_or_lt with rfl | h1
    · by_cases hb : b = a
      · rw [hb]; exact Or.inl (Or.inl (List.mem_of_mem_head? hP.head))
      · rw [show b = !a by cases a <;> cases b <;> simp_all]; exact Or.inl (Or.inr (by simp))
    · exact Or.inr (Or.inl ((k3 w).1 b i h1 h2))
  · intro hw hx z D hz hzl hD hR hPz
    have hin : c (!a) (j + 1) ∈ P.dropLast ++ [c (!a) j, c (!a) (j + 1)] := by simp
    have q1 : rungsSide c w (!a) (j + 1) = rungsSide c ν (!a) (j + 1) := by
      rw [← hν]; exact (looks_seen hin (by simp)).symm
    have q2 : rungsRung c w (j + 1) = rungsRung c ν (j + 1) := by
      rw [← hν, ← rungs_rung _ (!a), ← rungs_rung _ (!a)]; exact (looks_seen hin (by simp)).symm
    have q3 : rungsSide c w (!a) j = rungsSide c ν (!a) j := by
      rw [← hν]; exact (looks_seen hin (by simp)).symm
    obtain ⟨y1, y2, y3⟩ := (H.ok hlo hw).1 (!a) j hjK
    obtain ⟨x1, x2, -⟩ := (H.ok hlo hw).1 a j hjK
    obtain ⟨u1, u2, u3⟩ := H.right_ok hθ hlo hw d (j + 1) (by omega)
    obtain ⟨v1, v2, -⟩ := (H.ok hlo hw).2 (j + 1) (by omega)
    have hx0 : 0 ≤ x := by rw [← hx]; linarith
    obtain ⟨z', hz0, hz1, hz2, hz3⟩ : ∃ z', 0 ≤ z' ∧ z' ≤ min (rungsRung c ν (j + 1)) far ∧ z' ≤ z ∧
        walkWeight w P' ≤ min (rungsRung c ν (j + 1)) far + (θ - 1) * z' := by
      by_cases hr : rungsRung c ν (j + 1) ≤ far
      · refine ⟨0, le_rfl, le_min (by linarith) (by simp only [far]; linarith), by linarith, ?_⟩
        simp only [P', ite_eq_left hr]
        have e := rungs_rung (c := c) w (!a) (j + 1)
        rw [Bool.not_not] at e
        rw [min_eq_left hr, rungs_pair_weight, e, q2]; linarith
      · refine ⟨z, hz, ?_, le_rfl, ?_⟩
        · rw [min_eq_right (not_le.1 hr).le]; simp only [far]; linarith
        · simp only [P', ite_eq_right hr]
          rw [min_eq_right (not_le.1 hr).le, looks_glue_weight w r2.last (hrev.glue s1).head, looks_glue_weight w hrev.last s1.head, rungs_pair_weight, rungs_pair_weight, hback w,
            looks_reverse]
          have : w s(c a j, c a (j + 1)) = x := hx
          rw [this, q3]; simp only [far]; linarith
    have key := (k3 w).2 hw q1 z' (min (rungsRung c w (j + 1)) (rungsBoth c w j + D)) hz0 hz1
      (by rw [q2, rungs_both w a, hx, q3]; exact min_le_min le_rfl (by simp only [far]; linarith)) (min_le_left _ _) hz3
    rw [looks_glue_weight w hl'.last ((k2 w).glue (hT w)).head, looks_glue_weight w (k2 w).last (hT w).head, looks_glue_weight w hP.last s2.head, rungs_pair_weight]
    have e0 : w s(c (!a) j, c (!a) (j + 1)) = rungsSide c w (!a) j := rfl
    have e1 : min z (rungsRight c w (d + 1) j) = min z (x + rungsSide c w (!a) j + rungsRight c w d (j + 1)) := by
      rw [rungsRight_succ, ← min_assoc, min_eq_left (by linarith : z ≤ rungsRung c w j), rungs_both w a, hx]
    have eT : walkWeight w (T w) = rungsRight c w d (j + 1) + rungsSide c w (!a) j := by
      simp only [T]; rw [looks_glue_weight w (hb w).1.last r2.head, (hb w).2, rungs_pair_weight, hback w]
    rw [e0, e1, eT]
    show _ ≤ rungsRatio θ * (rungsGap c w j D (rungsRight c w d (j + 1)) + _) + _
    rw [rungs_gap w a, hx, mul_add]
    have hρ : rungsRatio θ = (√θ ^ 2 + √θ) / 2 := by rw [ht2]; rfl
    have hc : rungsCredit θ = (√θ ^ 2 - √θ) / 2 := by rw [ht2]; rfl
    have g := rungs_gap_change (z' := z') ht y1.le y2 (by rw [ht2]; exact y3) hz hzl hD u1 u2 (by rw [ht2]; exact u3) hflip' hz2
    rw [← hρ, ← hc, ht2] at g
    linarith

/-- **The plan**, by induction on the number of columns. -/
theorem RungsLadder.main [DecidableEq V] (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∀ d j, j + d = K →
    RungsFrom G B K c lo θ d j := by
  intro d
  induction d with
  | zero =>
    intro j hj a x l P hP
    refine ⟨fun _ => P, modes_online_const P, fun _ => hP, fun w => ⟨fun b i h1 h2 => ?_, fun _ _ z D hz hzl hD hR hw => ?_⟩⟩
    · obtain rfl : i = j := by omega
      by_cases hb : b = a
      · rw [hb]; exact List.mem_of_mem_head? hP.head
      · rw [show b = !a by cases a <;> cases b <;> simp_all]; exact List.mem_of_mem_getLast? hP.last
    · have h1 : min z (rungsRight c w 0 j) = z := min_eq_left (by unfold rungsRight; linarith)
      rw [h1]
      show _ ≤ rungsRatio θ * D + _
      have h2 := rungsRatio_ge hθ
      have h3 : rungsRatio θ + rungsCredit θ = θ := by unfold rungsRatio rungsCredit; ring
      nlinarith [mul_le_mul_of_nonneg_left (hzl.trans hD) (sub_nonneg.2 h2)]
  | succ d ih =>
    intro j hj a x l P hP
    rcases le_total x (√θ * (l + rungsSide c lo (!a) j + rungsRight c lo d (j + 1))) with h | h
    · exact H.cross hθ hlo hj (ih (j + 1) (by omega)) hP h
    · exact H.change hθ hlo hj (ih (j + 1) (by omega)) hP h

end Ladder

/-! ## Offline: a round trip costs at least the outer cycle of the shortest distances -/

section Order

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {w : Sym2 V → ℝ} {p q r p' q' : V}

/-- The least weight of a way from `p` to `q` in the block. -/
noncomputable def rungsDist (G : SimpleGraph V) (B : Finset V) (w : Sym2 V → ℝ) (p q : V) : ℝ := sInf {r | ∃ l, LooksWay G B p q l ∧ walkWeight w l = r}

/-- Every way is at least as long as the distance. -/
theorem rungsDist_le (hw : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) {l : List V} (h : LooksWay G B p q l) : rungsDist G B w p q ≤ walkWeight w l :=
  csInf_le ⟨0, by rintro _ ⟨l, hl, rfl⟩; exact walkWeight_nonneg hw l hl.chain⟩ ⟨l, h, rfl⟩

/-- A lower bound for all ways is a lower bound for the distance. -/
theorem rungsDist_ge {x : ℝ} (hne : ∃ l, LooksWay G B p q l) (h : ∀ l, LooksWay G B p q l → x ≤ walkWeight w l) : x ≤ rungsDist G B w p q := by
  obtain ⟨l, hl⟩ := hne
  exact le_csInf ⟨_, l, hl, rfl⟩ (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)

/-- A lower bound for all pairs of ways. -/
theorem rungsDist_two {x : ℝ} (h1 : ∃ l, LooksWay G B p q l) (h2 : ∃ l, LooksWay G B p' q' l)
    (h : ∀ l l', LooksWay G B p q l → LooksWay G B p' q' l' → x ≤ walkWeight w l + walkWeight w l') : x ≤ rungsDist G B w p q + rungsDist G B w p' q' := by
  have : x - rungsDist G B w p' q' ≤ rungsDist G B w p q := rungsDist_ge h1 fun l hl => by
    have : x - walkWeight w l ≤ rungsDist G B w p' q' := rungsDist_ge h2 fun l' hl' => by linarith [h l l' hl hl']
    linarith
  linarith

/-- A way is cut at one of its nodes. -/
theorem rungs_split {l : List V} (h : LooksWay G B p q l) (hr : r ∈ l) :
    ∃ l₁ l₂, LooksWay G B p r l₁ ∧ LooksWay G B r q l₂ ∧ walkWeight w l = walkWeight w l₁ + walkWeight w l₂ := by
  obtain ⟨A, T, rfl⟩ := List.append_of_mem hr
  have h1 := (modes_chain_mid _ _ _).1 h.chain
  refine ⟨A ++ [r], r :: T, ⟨?_, by simp, h1.1, fun v hv => h.sub v ?_⟩, ⟨rfl, ?_, h1.2, fun v hv => h.sub v (List.mem_append_right _ hv)⟩, modes_append_weight w A T r⟩
  · rw [← modes_head_mid A T [] r]; exact h.head
  · rcases List.mem_append.1 hv with hv | hv
    · exact List.mem_append_left _ hv
    · rw [List.mem_singleton.1 hv]; simp
  · rw [← modes_last_mid A]; exact h.last

/-- A walk that keeps a property from step to step. -/
theorem rungs_stay {R : V → V → Prop} {S : V → Prop} : ∀ l : List V, l.IsChain R → (∀ a b, a ∈ l → b ∈ l → R a b → S a → S b) → ∀ x, l.head? = some x → S x → ∀ v ∈ l, S v
  | [], _, _, _, _, _, v, hv => by simp at hv
  | [y], _, _, x, hx, hS, v, hv => by
    obtain rfl : y = x := by simpa using hx
    rw [List.mem_singleton.1 hv]; exact hS
  | y :: z :: l, hc, h, x, hx, hS, v, hv => by
    obtain rfl : y = x := by simpa using hx
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hS
    · exact rungs_stay (z :: l) hc.2 (fun a b ha hb => h a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)) z rfl
        (h y z (by simp) (by simp) hc.1 hS) v hv

/-- **An order of the nodes in which no two links cross**: `v 0, …, v (N - 1)`, as on the outer cycle of an outerplanar graph. -/
structure RungsOrder (G : SimpleGraph V) (B : Finset V) (N : ℕ) (v : ℕ → V) : Prop where
  inj : ∀ i j, i < N → j < N → v i = v j → i = j
  mem : ∀ x, x ∈ B ↔ ∃ i < N, v i = x
  planar : ∀ i j i' j', i < i' → i' < j → j < j' → j' < N → BranchLink G B (v i) (v j) → BranchLink G B (v i') (v j') → False
  way : ∀ x ∈ B, ∀ y ∈ B, ∃ l, LooksWay G B x y l

variable {N : ℕ} {v : ℕ → V}

/-- **Two ways whose ends alternate have a common node.** -/
theorem RungsOrder.cross (H : RungsOrder G B N v) {a b e f : ℕ} (h1 : a < b) (h2 : b < e) (h3 : e < f) (h4 : f < N) {P Q : List V}
    (hP : LooksWay G B (v a) (v e) P) (hQ : LooksWay G B (v b) (v f) Q) : ∃ x ∈ P, x ∈ Q := by
  by_contra hc
  push Not at hc
  have hpos : ∀ x, ∃ i, x ∈ B → i < N ∧ v i = x := fun x => by
    by_cases hx : x ∈ B
    · obtain ⟨i, hi⟩ := (H.mem x).1 hx; exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose pos hpos using hpos
  have hv : ∀ i < N, pos (v i) = i := fun i hi => by
    obtain ⟨k1, k2⟩ := hpos _ ((H.mem _).2 ⟨i, hi, rfl⟩)
    exact H.inj _ _ k1 hi k2
  have hlink : ∀ x y x' y', BranchLink G B x y → BranchLink G B x' y' → pos x < pos x' → pos x' < pos y → pos y < pos y' → False := fun x y x' y' l1 l2 k1 k2 k3 => by
    refine H.planar _ _ _ _ k1 k2 k3 (hpos _ l2.2.2).1 ?_ ?_
    · rwa [(hpos _ l1.2.1).2, (hpos _ l1.2.2).2]
    · rwa [(hpos _ l2.2.1).2, (hpos _ l2.2.2).2]
  have hneP : ∀ x ∈ P, ∀ y ∈ Q, pos x ≠ pos y := fun x hx y hy h => by
    have := (hpos _ (hP.sub x hx)).2
    rw [h, (hpos _ (hQ.sub y hy)).2] at this
    exact hc x hx (this ▸ hy)
  -- the way `P` stays on one side of every step of `Q`
  have side : ∀ s ∈ Q, ∀ t ∈ Q, BranchLink G B s t → pos s < pos t → ((pos s < a ∧ a < pos t) ↔ (pos s < e ∧ e < pos t)) := fun s hs t ht hst hlt => by
    have step : ∀ x y, x ∈ P → y ∈ P → BranchLink G B x y → (pos s < pos x ∧ pos x < pos t) → (pos s < pos y ∧ pos y < pos t) := fun x y hx hy hxy hin => by
      by_contra hout
      have n1 := hneP y hy s hs
      have n2 := hneP y hy t ht
      rcases Nat.lt_or_ge (pos y) (pos s) with k | k
      · exact hlink y x s t (looks_symm hxy) hst k hin.1 hin.2
      · exact hlink s t x y hst hxy hin.1 hin.2 (by omega)
    have ha := hv a (by omega)
    have he := hv e (by omega)
    have mem_e := List.mem_of_mem_getLast? hP.last
    constructor
    · intro k
      have := rungs_stay (S := fun x => pos s < pos x ∧ pos x < pos t) P hP.chain step _ hP.head (by rwa [ha]) _ mem_e
      rwa [he] at this
    · intro k
      by_contra hn
      have := rungs_stay (S := fun x => ¬ (pos s < pos x ∧ pos x < pos t)) P hP.chain (fun x y hx hy hxy h h' => h (step y x hy hx (looks_symm hxy) h')) _ hP.head
        (by rwa [ha]) _ mem_e
      rw [he] at this
      exact this k
  have ma := List.mem_of_mem_head? hP.head
  have me := List.mem_of_mem_getLast? hP.last
  have key := rungs_stay (S := fun x => a < pos x ∧ pos x < e) Q hQ.chain (fun s t hs ht hst hin => by
    by_contra hout
    have n1 := hneP _ ma t ht
    have n2 := hneP _ me t ht
    rw [hv a (by omega)] at n1
    rw [hv e (by omega)] at n2
    rcases Nat.lt_or_ge (pos t) a with k | k
    · have := side t ht s hs (looks_symm hst) (by omega); omega
    · have := side s hs t ht hst (by omega); omega) _ hQ.head (by rw [hv b (by omega)]; omega) _ (List.mem_of_mem_getLast? hQ.last)
  rw [hv f h4] at key
  omega

/-- **The properties of the distances that are used**: a metric on `0, …, N - 1` with the two crossing inequalities. -/
structure RungsMetric (N : ℕ) (d : ℕ → ℕ → ℝ) : Prop where
  self : ∀ i < N, d i i = 0
  symm : ∀ i j, i < N → j < N → d i j = d j i
  tri : ∀ i j k, i < N → j < N → k < N → d i k ≤ d i j + d j k
  cut : ∀ a b e f, a < b → b < e → e < f → f < N → d a b + d e f ≤ d a e + d b f
  nest : ∀ a b e f, a < b → b < e → e < f → f < N → d a f + d b e ≤ d a e + d b f

/-- The distances of an order without crossing links have these properties. -/
theorem RungsOrder.metric (H : RungsOrder G B N v) (hw : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) : RungsMetric N fun i j => rungsDist G B w (v i) (v j) := by
  have hB : ∀ i < N, v i ∈ B := fun i hi => (H.mem _).2 ⟨i, hi, rfl⟩
  have rev : ∀ x y, x ∈ B → y ∈ B → rungsDist G B w x y ≤ rungsDist G B w y x := fun x y hx hy =>
    rungsDist_ge (H.way y hy x hx) fun l hl => by rw [← looks_reverse w l]; exact rungsDist_le hw (ladders_reverse hl)
  have glue : ∀ {x y z l l'}, LooksWay G B x y l → LooksWay G B y z l' → rungsDist G B w x z ≤ walkWeight w l + walkWeight w l' := fun h1 h2 => by
    rw [← looks_glue_weight w h1.last h2.head]; exact rungsDist_le hw (h1.glue h2)
  refine ⟨fun i hi => le_antisymm ?_ ?_, fun i j hi hj => le_antisymm (rev _ _ (hB i hi) (hB j hj)) (rev _ _ (hB j hj) (hB i hi)), fun i j k hi hj hk => ?_,
    fun a b e f h1 h2 h3 h4 => ?_, fun a b e f h1 h2 h3 h4 => ?_⟩
  · exact (rungsDist_le hw (l := [v i]) ⟨rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact hB i hi⟩).trans_eq (by simp [walkWeight])
  · exact rungsDist_ge (H.way _ (hB i hi) _ (hB i hi)) fun l hl => walkWeight_nonneg hw l hl.chain
  · exact rungsDist_two (H.way _ (hB i hi) _ (hB j hj)) (H.way _ (hB j hj) _ (hB k hk)) fun l l' hl hl' => glue hl hl'
  all_goals
    refine rungsDist_two (H.way _ (hB a (by omega)) _ (hB e (by omega))) (H.way _ (hB b (by omega)) _ (hB f h4)) fun l l' hl hl' => ?_
    obtain ⟨x, hx, hx'⟩ := H.cross h1 h2 h3 h4 hl hl'
    obtain ⟨l₁, l₂, k1, k2, k3⟩ := rungs_split (w := w) hl hx
    obtain ⟨m₁, m₂, n1, n2, n3⟩ := rungs_split (w := w) hl' hx'
  · have a1 := glue k1 (ladders_reverse n1)
    have a2 := glue (ladders_reverse k2) n2
    rw [looks_reverse] at a1 a2
    linarith
  · have a1 := glue k1 n2
    have a2 := glue n1 k2
    linarith

/-- The length of a list of positions. -/
def rungsLen (d : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | a :: b :: l => d a b + rungsLen d (b :: l)
  | _ => 0

variable {d : ℕ → ℕ → ℝ}

/-- Distances are not negative. -/
theorem RungsMetric.nonneg (H : RungsMetric N d) {i j : ℕ} (hi : i < N) (hj : j < N) : 0 ≤ d i j := by
  have h1 := H.tri i j i hi hj hi
  rw [H.self i hi, H.symm j i hj hi] at h1
  linarith

/-- A shorter start. -/
theorem RungsMetric.start (H : RungsMetric N d) {x q : ℕ} (hx : x < N) (hq : q < N) : ∀ L : List ℕ, (∀ i ∈ L, i < N) → rungsLen d (x :: L) ≤ d x q + rungsLen d (q :: L)
  | [], _ => by simpa [rungsLen] using H.nonneg hx hq
  | r :: L, h => by
    have := H.tri x q r hx hq (h r (by simp))
    simp only [rungsLen]; linarith

/-- Leaving out positions makes a list no longer. -/
theorem RungsMetric.filter (H : RungsMetric N d) (m : ℕ) : ∀ (L : List ℕ) (x : ℕ), x < N → (∀ i ∈ L, i < N) →
    rungsLen d (x :: L.filter (· ≤ m)) ≤ rungsLen d (x :: L)
  | [], _, _, _ => le_rfl
  | q :: L, x, hx, h => by
    have hq := h q (by simp)
    have hL : ∀ i ∈ L, i < N := fun i hi => h i (List.mem_cons_of_mem _ hi)
    by_cases hqm : q ≤ m
    · rw [List.filter_cons_of_pos (by simpa using hqm)]
      have := H.filter m L q hq hL
      simp only [rungsLen]; linarith
    · rw [List.filter_cons_of_neg (by simpa using hqm)]
      exact (H.filter m L x hx hL).trans (H.start hx hq L hL)

/-- What the last position costs. -/
theorem RungsMetric.gain (H : RungsMetric N d) {m p q : ℕ} (hm : m + 1 < N) (hp : p ≤ m) (hq : q ≤ m) :
    d p q + (d m (m + 1) + d (m + 1) 0 - d m 0) ≤ d p (m + 1) + d (m + 1) q := by
  have key : ∀ p q, p ≤ q → q ≤ m → d p q + (d m (m + 1) + d (m + 1) 0 - d m 0) ≤ d p (m + 1) + d (m + 1) q := by
    intro p q hpq hq
    have a1 : d p q + d m (m + 1) ≤ d p m + d q (m + 1) := by
      rcases hq.eq_or_lt with rfl | hq'
      · exact le_rfl
      rcases hpq.eq_or_lt with rfl | hpq'
      · rw [H.self p (by omega), H.symm p m (by omega) (by omega)]
        linarith [H.tri m p (m + 1) (by omega) (by omega) hm]
      · exact H.cut p q m (m + 1) hpq' hq' (by omega) hm
    have a2 : d 0 (m + 1) + d p m ≤ d 0 m + d p (m + 1) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp'
      · linarith
      rcases (hpq.trans hq).eq_or_lt with rfl | hpm
      · rw [H.self p (by omega)]
        linarith [H.tri 0 p (p + 1) (by omega) (by omega) hm]
      · exact H.nest 0 p m (m + 1) hp' hpm (by omega) hm
    rw [H.symm (m + 1) 0 hm (by omega), H.symm m 0 (by omega) (by omega), H.symm (m + 1) q hm (by omega)]
    linarith
  rcases le_total p q with h | h
  · exact key p q h hq
  · have := key q p h hp
    rw [H.symm p q (by omega) (by omega), H.symm p (m + 1) (by omega) hm, H.symm (m + 1) q hm (by omega)]
    linarith

/-- Leaving out the last position, when the walk is there. -/
theorem RungsMetric.at_last (H : RungsMetric N d) {m : ℕ} (hm : m + 1 < N) : ∀ (L : List ℕ) (p : ℕ), p ≤ m → (∀ i ∈ L, i ≤ m + 1) → ((m + 1) :: L).getLast? = some 0 →
    rungsLen d (p :: L.filter (· ≤ m)) + (d m (m + 1) + d (m + 1) 0 - d m 0) ≤ d p (m + 1) + rungsLen d ((m + 1) :: L)
  | [], _, _, _, h => by simp at h
  | q :: L, p, hp, h, hl => by
    have hL : ∀ i ∈ L, i ≤ m + 1 := fun i hi => h i (List.mem_cons_of_mem _ hi)
    rw [List.getLast?_cons_cons] at hl
    by_cases hqm : q ≤ m
    · rw [List.filter_cons_of_pos (by simpa using hqm)]
      have a1 := H.filter m L q (by omega) fun i hi => by have := hL i hi; omega
      have a2 := H.gain hm hp hqm
      simp only [rungsLen]; linarith
    · obtain rfl : q = m + 1 := by have := h q (by simp); omega
      rw [List.filter_cons_of_neg (by simp)]
      have a1 := H.at_last hm L p hp hL hl
      simp only [rungsLen]; rw [H.self (m + 1) hm]; linarith

/-- Leaving out the last position, when the walk visits it later. -/
theorem RungsMetric.drop_last (H : RungsMetric N d) {m : ℕ} (hm : m + 1 < N) : ∀ (L : List ℕ) (x : ℕ), x ≤ m → (∀ i ∈ L, i ≤ m + 1) → m + 1 ∈ L → (x :: L).getLast? = some 0 →
    rungsLen d (x :: L.filter (· ≤ m)) + (d m (m + 1) + d (m + 1) 0 - d m 0) ≤ rungsLen d (x :: L)
  | [], _, _, _, h, _ => by simp at h
  | q :: L, x, hx, h, hin, hl => by
    have hL : ∀ i ∈ L, i ≤ m + 1 := fun i hi => h i (List.mem_cons_of_mem _ hi)
    rw [List.getLast?_cons_cons] at hl
    by_cases hqm : q ≤ m
    · rw [List.filter_cons_of_pos (by simpa using hqm)]
      have := H.drop_last hm L q hqm hL ((List.mem_cons.1 hin).resolve_left (by omega)) hl
      simp only [rungsLen]; linarith
    · obtain rfl : q = m + 1 := by have := h q (by simp); omega
      rw [List.filter_cons_of_neg (by simp)]
      exact H.at_last hm L x hx hL hl

/-- **A round trip through all positions is at least as long as the round trip in order.** -/
theorem RungsMetric.round (H : RungsMetric N d) : ∀ n < N, ∀ L : List ℕ, (∀ i ∈ L, i ≤ n) → (∀ i ≤ n, i ∈ 0 :: L) → (0 :: L).getLast? = some 0 →
    ∑ i ∈ Finset.range n, d i (i + 1) + d n 0 ≤ rungsLen d (0 :: L) := by
  intro n
  induction n with
  | zero =>
    intro hn L h _ _
    have : ∀ L : List ℕ, (∀ i ∈ L, i ≤ 0) → rungsLen d (0 :: L) = 0 := fun L => by
      induction L with
      | nil => intro _; rfl
      | cons a L ih =>
        intro h
        obtain rfl : a = 0 := by have := h a (by simp); omega
        simp only [rungsLen]
        rw [ih fun i hi => h i (List.mem_cons_of_mem _ hi), H.self 0 hn, add_zero]
    rw [this L h, H.self 0 hn]; simp
  | succ m ih =>
    intro hn L h hall hl
    have h1 := H.drop_last hn L 0 (Nat.zero_le _) h ((List.mem_cons.1 (hall (m + 1) le_rfl)).resolve_left (by omega)) hl
    have h2 := ih (by omega) (L.filter (· ≤ m)) (fun i hi => by simpa using (List.mem_filter.1 hi).2) (fun i hi => by
      rcases List.mem_cons.1 (hall i (by omega)) with h | h
      · exact List.mem_cons.2 (Or.inl h)
      · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h, by simpa using hi⟩)) (by
      obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 hl
      cases A with
      | nil => obtain rfl : L = [] := by simpa using hA
               rfl
      | cons a A =>
        obtain rfl : L = A ++ [0] := (List.cons.inj hA).2
        rw [List.filter_append, List.filter_cons_of_pos (by simp), List.filter_nil]
        exact List.getLast?_eq_some_iff.2 ⟨0 :: A.filter (· ≤ m), rfl⟩)
    rw [Finset.sum_range_succ]
    linarith

/-- One more position at the end of a list. -/
theorem rungsLen_concat (d : ℕ → ℕ → ℝ) {q : ℕ} (r : ℕ) : ∀ L : List ℕ, L.getLast? = some q → rungsLen d (L ++ [r]) = rungsLen d L + d q r
  | [], h => by simp at h
  | [a], h => by
    obtain rfl : a = q := by simpa using h
    simp [rungsLen]
  | a :: b :: L, h => by
    rw [List.getLast?_cons_cons] at h
    have := rungsLen_concat d r (b :: L) h
    simp only [List.cons_append, rungsLen] at this ⊢
    rw [this]; ring

/-- **The offline bound.**  A walk through all nodes from `v 0` back to `v 0` costs at least the sum of the distances along the order, with the way back; a walk from `v 0`
to the last node costs at least the sum without the way back. -/
theorem RungsOrder.offline {n : ℕ} (H : RungsOrder G B (n + 1) v) (hw : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) {P : List V} :
    (ModesTour G B (v 0) (v 0) P → ∑ i ∈ Finset.range n, rungsDist G B w (v i) (v (i + 1)) + rungsDist G B w (v n) (v 0) ≤ walkWeight w P) ∧
      (ModesTour G B (v 0) (v n) P → ∑ i ∈ Finset.range n, rungsDist G B w (v i) (v (i + 1)) ≤ walkWeight w P) := by
  have hpos : ∀ x, ∃ i, x ∈ B → i < n + 1 ∧ v i = x := fun x => by
    by_cases hx : x ∈ B
    · obtain ⟨i, hi⟩ := (H.mem x).1 hx; exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose pos hpos using hpos
  have hv : ∀ i < n + 1, pos (v i) = i := fun i hi => by
    obtain ⟨k1, k2⟩ := hpos _ ((H.mem _).2 ⟨i, hi, rfl⟩)
    exact H.inj _ _ k1 hi k2
  have M := H.metric hw
  set d : ℕ → ℕ → ℝ := fun i j => rungsDist G B w (v i) (v j) with hd
  have hlen : ∀ l : List V, l.IsChain (BranchLink G B) → rungsLen d (l.map pos) ≤ walkWeight w l := fun l => by
    induction l with
    | nil => intro _; simp [rungsLen, walkWeight]
    | cons a l ih =>
      cases l with
      | nil => intro _; simp [rungsLen, walkWeight]
      | cons b l =>
        intro h
        rw [List.isChain_cons_cons] at h
        have h1 : d (pos a) (pos b) ≤ w s(a, b) := by
          simp only [hd]; rw [(hpos a h.1.2.1).2, (hpos b h.1.2.2).2]
          exact (rungsDist_le hw (rungs_pair h.1)).trans_eq (rungs_pair_weight _ _ _)
        have h2 := ih h.2
        simp only [List.map_cons, rungsLen, walkWeight] at h2 ⊢
        linarith
  have core : ∀ {e : V} {L : List ℕ}, ModesTour G B (v 0) e P → P.map pos ++ L = 0 :: (P.tail.map pos ++ L) := fun {e L} hP => by
    cases P with
    | nil => have := hP.head; simp at this
    | cons a P =>
      obtain rfl : a = v 0 := by simpa using hP.head
      simp [hv 0 (by omega)]
  have hle : ∀ {e : V}, ModesTour G B (v 0) e P → ∀ i ∈ P.map pos, i ≤ n := fun hP i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    have := (hpos x ((hP.mem x).1 hx)).1; omega
  have hall : ∀ {e : V}, ModesTour G B (v 0) e P → ∀ i ≤ n, i ∈ P.map pos := fun hP i hi =>
    List.mem_map.2 ⟨v i, (hP.mem _).2 ((H.mem _).2 ⟨i, by omega, rfl⟩), hv i (by omega)⟩
  constructor
  · intro hP
    have e := core (L := []) hP
    rw [List.append_nil, List.append_nil] at e
    refine le_trans ?_ (hlen P hP.chain)
    have h1 := hle hP
    have h2 := hall hP
    have h3 : (P.map pos).getLast? = some 0 := by rw [List.getLast?_map, hP.last]; simp [hv 0 (by omega)]
    rw [e] at h1 h2 h3 ⊢
    exact M.round n (by omega) _ (fun i hi => h1 i (List.mem_cons_of_mem _ hi)) h2 h3
  · intro hP
    have e := core (L := [0]) hP
    have h1 := hle hP
    have h2 := hall hP
    have h3 : (P.map pos).getLast? = some n := by rw [List.getLast?_map, hP.last]; simp [hv n (by omega)]
    have h4 := rungsLen_concat d 0 _ h3
    have h5 := M.round n (by omega) (P.tail.map pos ++ [0]) (fun i hi => by
      have : i ∈ P.map pos ++ [0] := by rw [e]; exact List.mem_cons_of_mem _ hi
      rcases List.mem_append.1 this with h | h
      · exact h1 i h
      · rw [List.mem_singleton.1 h]; exact Nat.zero_le _) (fun i hi => by rw [← e]; exact List.mem_append_left _ (h2 i hi)) (by rw [← e]; simp)
    rw [← e, h4] at h5
    have h6 := hlen P hP.chain
    linarith

end Order

/-! ## The outer cycle of a ladder -/

section Outer

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ}

/-- The nodes of the ladder along its outer cycle: first the side `a`, then the other side backwards. -/
def rungsOuter (K : ℕ) (c : Bool → ℕ → V) (a : Bool) (i : ℕ) : V := if i ≤ K then c a i else c (!a) (2 * K + 1 - i)

/-- A link of the ladder, by the places of its ends. -/
theorem RungsLadder.link_cases (H : RungsLadder G B K c) {b b' : Bool} {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) (h : BranchLink G B (c b i) (c b' j)) :
    (b' = !b ∧ i = j) ∨ (b = b' ∧ (j = i + 1 ∨ i = j + 1)) := by
  rcases (H.link _ _).1 h with ⟨a, k, hk, h1, h2⟩ | ⟨a, k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hi hk h1
    obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj hk h2
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hi hk.le h1
    obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj hk h2
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hi hk h1
    obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hj hk.le h2
    exact Or.inr ⟨rfl, Or.inr rfl⟩

/-- Every node has a way to the first corner. -/
theorem RungsLadder.to_corner (H : RungsLadder G B K c) (b : Bool) : ∀ j ≤ K, ∃ l, LooksWay G B (c b j) (c false 0) l
  | 0, h => by
    cases b
    · exact ⟨[c false 0], rfl, rfl, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.1 hx]; exact H.node false h⟩
    · exact ⟨_, rungs_pair (H.rung true h)⟩
  | j + 1, h => by
    obtain ⟨l, hl⟩ := H.to_corner b j (by omega)
    exact ⟨_, (rungs_pair (looks_symm (H.side b (show j < K by omega)))).glue hl⟩

/-- **The outer cycle is an order without crossing links.** -/
theorem RungsLadder.order (H : RungsLadder G B K c) (a : Bool) : RungsOrder G B (2 * K + 1 + 1) (rungsOuter K c a) := by
  have hna : a ≠ !a := by cases a <;> simp
  have hlink : ∀ i j, i < j → j < 2 * K + 1 + 1 → BranchLink G B (rungsOuter K c a i) (rungsOuter K c a j) → i + j = 2 * K + 1 ∨ j = i + 1 := fun i j hij hj h => by
    unfold rungsOuter at h
    split_ifs at h with h1 h2 h2
    · rcases H.link_cases h1 h2 h with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact absurd h3 hna
      · omega
    · rcases H.link_cases h1 (by omega) h with ⟨-, h3⟩ | ⟨h3, -⟩
      · omega
      · exact absurd h3 hna
    · omega
    · rcases H.link_cases (by omega) (by omega) h with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact absurd h3 (by cases a <;> simp)
      · omega
  refine ⟨fun i j hi hj h => ?_, fun x => ⟨fun hx => ?_, ?_⟩, fun i j i' j' h1 h2 h3 h4 l1 l2 => ?_, fun x hx y hy => ?_⟩
  · unfold rungsOuter at h
    split_ifs at h with h1 h2 h2
    · exact (H.inj _ _ _ _ h1 h2 h).2
    · exact absurd (H.inj _ _ _ _ h1 (by omega) h).1 hna
    · exact absurd (H.inj _ _ _ _ (by omega) h2 h).1.symm hna
    · have := (H.inj _ _ _ _ (by omega) (by omega) h).2; omega
  · obtain ⟨b, j, hj, rfl⟩ := (H.mem x).1 hx
    by_cases hb : b = a
    · exact ⟨j, by omega, by rw [rungsOuter, ite_eq_left hj, hb]⟩
    · exact ⟨2 * K + 1 - j, by omega, by
        rw [rungsOuter, ite_eq_right (by omega), show 2 * K + 1 - (2 * K + 1 - j) = j by omega, show b = !a by cases a <;> cases b <;> simp_all]⟩
  · rintro ⟨i, hi, rfl⟩
    unfold rungsOuter
    split_ifs with h
    · exact H.node a h
    · exact H.node (!a) (by omega)
  · have := hlink i j (by omega) (by omega) l1
    have := hlink i' j' (by omega) h4 l2
    omega
  · obtain ⟨b, j, hj, rfl⟩ := (H.mem x).1 hx
    obtain ⟨b', j', hj', rfl⟩ := (H.mem y).1 hy
    obtain ⟨l, hl⟩ := H.to_corner b j hj
    obtain ⟨l', hl'⟩ := H.to_corner b' j' hj'
    exact ⟨_, hl.glue (ladders_reverse hl')⟩

/-! ### Lower bounds for the distances -/

/-- A function that changes by at most the weight along every link bounds all ways from below. -/
theorem rungs_potential {f : V → ℝ} (hf : ∀ a b, BranchLink G B a b → |f a - f b| ≤ w s(a, b)) : ∀ (l : List V) (p q : V), LooksWay G B p q l → f q - f p ≤ walkWeight w l
  | [], _, _, h => by have := h.head; simp at this
  | [a], p, q, h => by
    obtain rfl : a = p := by simpa using h.head
    obtain rfl : a = q := by simpa using h.last
    simp [walkWeight]
  | a :: b :: l, p, q, h => by
    obtain rfl : a = p := by simpa using h.head
    have hc := List.isChain_cons_cons.1 h.chain
    have h1 := rungs_potential hf (b :: l) b q ⟨rfl, by rw [← h.last, List.getLast?_cons_cons], hc.2, fun x hx => h.sub x (List.mem_cons_of_mem _ hx)⟩
    have h2 := (abs_le.1 (hf a b hc.1)).1
    simp only [walkWeight]; linarith

/-- The same for a ladder, with the values `g` on the side `a` and `h` on the other side. -/
theorem RungsLadder.low (H : RungsLadder G B K c) (a : Bool) {g h : ℕ → ℝ}
    (h1 : ∀ i < K, |g i - g (i + 1)| ≤ rungsSide c w a i ∧ |h i - h (i + 1)| ≤ rungsSide c w (!a) i) (h2 : ∀ i ≤ K, |g i - h i| ≤ rungsRung c w i) :
    ∃ f : V → ℝ, (∀ i ≤ K, f (c a i) = g i ∧ f (c (!a) i) = h i) ∧ ∀ l p q, LooksWay G B p q l → f q - f p ≤ walkWeight w l := by
  classical
  have hna : a ≠ !a := by cases a <;> simp
  have hex : ∀ x, ∃ r : ℝ, ∀ i ≤ K, (c a i = x → r = g i) ∧ (c (!a) i = x → r = h i) := fun x => by
    by_cases k1 : ∃ i ≤ K, c a i = x
    · obtain ⟨i, hi, rfl⟩ := k1
      exact ⟨g i, fun j hj => ⟨fun e => by rw [(H.inj _ _ _ _ hj hi e).2], fun e => absurd (H.inj _ _ _ _ hj hi e).1.symm hna⟩⟩
    by_cases k2 : ∃ i ≤ K, c (!a) i = x
    · obtain ⟨i, hi, rfl⟩ := k2
      exact ⟨h i, fun j hj => ⟨fun e => absurd (H.inj _ _ _ _ hj hi e).1 hna, fun e => by rw [(H.inj _ _ _ _ hj hi e).2]⟩⟩
    · exact ⟨0, fun j hj => ⟨fun e => absurd ⟨j, hj, e⟩ k1, fun e => absurd ⟨j, hj, e⟩ k2⟩⟩
  choose f hf using hex
  have hfa : ∀ i ≤ K, f (c a i) = g i := fun i hi => (hf _ i hi).1 rfl
  have hfb : ∀ i ≤ K, f (c (!a) i) = h i := fun i hi => (hf _ i hi).2 rfl
  have side : ∀ b, ∀ i < K, |f (c b i) - f (c b (i + 1))| ≤ rungsSide c w b i := fun b i hi => by
    by_cases hb : b = a
    · rw [hb, hfa i hi.le, hfa (i + 1) hi]; exact (h1 i hi).1
    · rw [show b = !a by cases a <;> cases b <;> simp_all, hfb i hi.le, hfb (i + 1) hi]; exact (h1 i hi).2
  refine ⟨f, fun i hi => ⟨hfa i hi, hfb i hi⟩, rungs_potential fun x y hxy => ?_⟩
  rcases (H.link x y).1 hxy with ⟨b, j, hj, rfl, rfl⟩ | ⟨b, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [rungs_rung w b]
    by_cases hb : b = a
    · rw [hb, hfa j hj, hfb j hj]; exact h2 j hj
    · rw [show b = !a by cases a <;> cases b <;> simp_all, Bool.not_not, hfa j hj, hfb j hj, abs_sub_comm]; exact h2 j hj
  · exact side b j hj
  · rw [abs_sub_comm, Sym2.eq_swap]; exact side b j hj

/-- One gap: the difference `u` is split. -/
theorem rungs_share {x y D u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hD : 0 ≤ D) (h : u ≤ x + y + D) :
    ∃ e u', 0 ≤ u' ∧ u' ≤ D ∧ |e - 0| ≤ x ∧ |e + u' - u| ≤ y := by
  have h1 : u - min u D ≤ x + y := by rcases min_choice u D with h | h <;> rw [h] <;> linarith
  have h2 : 0 ≤ u - min u D := sub_nonneg.2 (min_le_left _ _)
  refine ⟨min (u - min u D) x, min u D, le_min hu hD, min_le_right _ _, ?_, ?_⟩
  · rw [sub_zero, abs_of_nonneg (le_min h2 hx)]; exact min_le_right _ _
  · rw [abs_le]
    rcases min_choice (u - min u D) x with h | h
    · rw [h]; exact ⟨by linarith, by linarith [min_le_left (u - min u D) x]⟩
    · rw [h]; have := min_le_left (u - min u D) x; rw [h] at this; exact ⟨by linarith, by linarith⟩

variable (hS : ∀ a j, j < K → 0 ≤ rungsSide c w a j) (hR : ∀ j ≤ K, 0 ≤ rungsRung c w j)
include hS hR

/-- The distances on the left are not negative. -/
theorem rungsLeft_nonneg : ∀ j ≤ K, 0 ≤ rungsLeft c w j
  | 0, h => hR 0 h
  | j + 1, h => le_min (hR _ h) (add_nonneg (add_nonneg (hS _ j h) (hS _ j h)) (rungsLeft_nonneg j (by omega)))

/-- The distances on the right are not negative. -/
theorem rungsRight_nonneg : ∀ d j, j + d ≤ K → 0 ≤ rungsRight c w d j
  | 0, j, h => hR j h
  | d + 1, j, h => le_min (hR _ (by omega)) (add_nonneg (add_nonneg (hS _ j (by omega)) (hS _ j (by omega))) (rungsRight_nonneg d (j + 1) (by omega)))

/-- Values on the columns `≤ j` with a given difference in column `j`. -/
theorem rungs_left_values (a : Bool) : ∀ j ≤ K, ∀ u, 0 ≤ u → u ≤ rungsLeft c w j → ∃ g h : ℕ → ℝ, g j = 0 ∧ h j = u ∧
    (∀ i < j, |g i - g (i + 1)| ≤ rungsSide c w a i ∧ |h i - h (i + 1)| ≤ rungsSide c w (!a) i) ∧ ∀ i ≤ j, |g i - h i| ≤ rungsRung c w i
  | 0, _, u, hu, h => ⟨fun _ => 0, fun _ => u, rfl, rfl, fun i hi => by omega, fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [zero_sub, abs_neg, abs_of_nonneg hu]; exact h⟩
  | j + 1, hj, u, hu, h => by
    have hb := rungs_both (c := c) w a j
    have h1 : u ≤ rungsSide c w a j + rungsSide c w (!a) j + rungsLeft c w j := by rw [← hb]; exact h.trans (min_le_right _ _)
    obtain ⟨e, u', k1, k2, k3, k4⟩ := rungs_share (hS a j hj) (hS (!a) j hj) hu (rungsLeft_nonneg hS hR j (by omega)) h1
    obtain ⟨g, h', g1, g2, g3, g4⟩ := rungs_left_values a j (by omega) u' k1 k2
    refine ⟨fun i => if i ≤ j then g i + e else 0, fun i => if i ≤ j then h' i + e else u, by simp, by simp, fun i hi => ?_, fun i hi => ?_⟩
    · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi'
      · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, g1, g2]
        exact ⟨by simpa using k3, by rwa [add_comm u']⟩
      · simp only [hi'.le, Nat.succ_le_of_lt hi', ite_true, add_sub_add_right_eq_sub]
        exact g3 i hi'
    · rcases hi.eq_or_lt with rfl | hi'
      · simp only [Nat.not_succ_le_self, ite_false]
        rw [zero_sub, abs_neg, abs_of_nonneg hu]; exact h.trans (min_le_left _ _)
      · simp only [Nat.lt_succ_iff.1 hi', ite_true, add_sub_add_right_eq_sub]
        exact g4 i (Nat.lt_succ_iff.1 hi')

/-- Values on the columns `≥ j` with a given difference in column `j`. -/
theorem rungs_right_values (a : Bool) : ∀ d j, j + d = K → ∀ u, 0 ≤ u → u ≤ rungsRight c w d j → ∃ g h : ℕ → ℝ, g j = 0 ∧ h j = u ∧
    (∀ i, j ≤ i → i < K → |g i - g (i + 1)| ≤ rungsSide c w a i ∧ |h i - h (i + 1)| ≤ rungsSide c w (!a) i) ∧ ∀ i, j ≤ i → i ≤ K → |g i - h i| ≤ rungsRung c w i
  | 0, j, hj, u, hu, h => ⟨fun _ => 0, fun _ => u, rfl, rfl, fun i _ hi => by omega, fun i hi hi' => by
      obtain rfl : i = j := by omega
      rw [zero_sub, abs_neg, abs_of_nonneg hu]; exact h⟩
  | d + 1, j, hj, u, hu, h => by
    have hb := rungs_both (c := c) w a j
    have hjK : j < K := by omega
    have h1 : u ≤ rungsSide c w a j + rungsSide c w (!a) j + rungsRight c w d (j + 1) := by rw [← hb]; exact h.trans (min_le_right _ _)
    obtain ⟨e, u', k1, k2, k3, k4⟩ := rungs_share (hS a j hjK) (hS (!a) j hjK) hu (rungsRight_nonneg hS hR d (j + 1) (by omega)) h1
    obtain ⟨g, h', g1, g2, g3, g4⟩ := rungs_right_values a d (j + 1) (by omega) u' k1 k2
    refine ⟨fun i => if j + 1 ≤ i then g i + e else 0, fun i => if j + 1 ≤ i then h' i + e else u, by simp, by simp, fun i hi hi' => ?_, fun i hi hi' => ?_⟩
    · rcases hi.eq_or_lt with rfl | hi''
      · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, g1, g2]
        exact ⟨by rw [abs_sub_comm]; simpa using k3, by rw [abs_sub_comm]; rwa [add_comm u']⟩
      · simp only [show j + 1 ≤ i from hi'', show j + 1 ≤ i + 1 by omega, ite_true, add_sub_add_right_eq_sub]
        exact g3 i hi'' hi'
    · rcases hi.eq_or_lt with rfl | hi''
      · simp only [Nat.not_succ_le_self, ite_false]
        rw [zero_sub, abs_neg, abs_of_nonneg hu]; exact h.trans (min_le_left _ _)
      · simp only [show j + 1 ≤ i from hi'', ite_true, add_sub_add_right_eq_sub]
        exact g4 i hi'' hi'

/-- **The distance along a side link**: the link, or the other side link with both detours. -/
theorem RungsLadder.dist_side (H : RungsLadder G B K c) (a : Bool) {d j : ℕ} (hj : j + 1 + d = K) :
    min (rungsSide c w a j) (rungsSide c w (!a) j + rungsLeft c w j + rungsRight c w d (j + 1)) ≤ rungsDist G B w (c a j) (c a (j + 1)) := by
  have hx := hS a j (by omega)
  have hy := hS (!a) j (by omega)
  have hD := rungsLeft_nonneg hS hR j (by omega)
  have hC := rungsRight_nonneg hS hR d (j + 1) (by omega)
  set x := rungsSide c w a j
  set y := rungsSide c w (!a) j
  set D := rungsLeft c w j
  set C := rungsRight c w d (j + 1)
  set v := min x (y + D + C) with hv
  have hv0 : 0 ≤ v := le_min hx (by linarith)
  have hv1 : v ≤ x := min_le_left _ _
  have hv2 : v ≤ y + D + C := min_le_right _ _
  have hu0 : 0 ≤ v - min v D := sub_nonneg.2 (min_le_left _ _)
  have h3 : v - min v D - min (v - min v D) C ≤ y := by
    rcases min_choice v D with h | h <;> rw [h] <;> rcases min_choice (v - v) C with h' | h' <;> rcases min_choice (v - D) C with h'' | h'' <;> (try rw [h']) <;> (try rw [h'']) <;> linarith
  obtain ⟨g, h, g1, g2, g3, g4⟩ := rungs_left_values hS hR a j (by omega) (min v D) (le_min hv0 hD) (min_le_right _ _)
  obtain ⟨g', h', g1', g2', g3', g4'⟩ := rungs_right_values hS hR (!a) d (j + 1) hj (min (v - min v D) C) (le_min hu0 hC) (min_le_right _ _)
  rw [Bool.not_not] at g3'
  have h4 : 0 ≤ v - min v D - min (v - min v D) C := sub_nonneg.2 (min_le_left _ _)
  -- the values on the right start from the other side
  obtain ⟨f, f1, f2⟩ := H.low (w := w) a (g := fun i => if i ≤ j then g i else v - min (v - min v D) C + h' i) (h := fun i => if i ≤ j then h i else v - min (v - min v D) C + g' i)
    (fun i hi => by
      rcases Nat.lt_trichotomy i j with h | rfl | h
      · simp only [h.le, Nat.succ_le_of_lt h, ite_true]; exact g3 i h
      · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, g1, g2, g1', g2']
        constructor
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
      · simp only [show ¬ i ≤ j by omega, show ¬ i + 1 ≤ j by omega, ite_false, add_sub_add_left_eq_sub]
        exact (g3' i h hi).symm)
    (fun i hi => by
      by_cases h : i ≤ j
      · simp only [h, ite_true]; exact g4 i h
      · simp only [h, ite_false, add_sub_add_left_eq_sub]; rw [abs_sub_comm]; exact g4' i (by omega) hi)
  have B1 := H.node a (show j ≤ K by omega)
  have B2 := H.node a (show j + 1 ≤ K by omega)
  refine rungsDist_ge ((H.order a).way _ B1 _ B2) fun l hl => ?_
  have := f2 l _ _ hl
  rw [(f1 j (by omega)).1, (f1 (j + 1) (by omega)).1] at this
  simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, g1, g2'] at this
  linarith

/-- The distance along the last rung. -/
theorem RungsLadder.dist_last (H : RungsLadder G B K c) (a : Bool) : rungsLeft c w K ≤ rungsDist G B w (c a K) (c (!a) K) := by
  obtain ⟨g, h, g1, g2, g3, g4⟩ := rungs_left_values hS hR a K le_rfl _ (rungsLeft_nonneg hS hR K le_rfl) le_rfl
  obtain ⟨f, f1, f2⟩ := H.low (w := w) a g3 g4
  refine rungsDist_ge ((H.order a).way _ (H.node a le_rfl) _ (H.node (!a) le_rfl)) fun l hl => ?_
  have := f2 l _ _ hl
  rw [(f1 K le_rfl).1, (f1 K le_rfl).2, g1, g2] at this
  linarith

/-- The distance along the first rung. -/
theorem RungsLadder.dist_first (H : RungsLadder G B K c) (a : Bool) : rungsRight c w K 0 ≤ rungsDist G B w (c (!a) 0) (c a 0) := by
  obtain ⟨g, h, g1, g2, g3, g4⟩ := rungs_right_values hS hR (!a) K 0 (by omega) _ (rungsRight_nonneg hS hR K 0 (by omega)) le_rfl
  obtain ⟨f, f1, f2⟩ := H.low (w := w) (!a) (fun i hi => g3 i (Nat.zero_le _) hi) (fun i hi => g4 i (Nat.zero_le _) hi)
  refine rungsDist_ge ((H.order a).way _ (H.node (!a) (Nat.zero_le _)) _ (H.node a (Nat.zero_le _))) fun l hl => ?_
  have := f2 l _ _ hl
  have h0 := f1 0 (Nat.zero_le _)
  rw [Bool.not_not] at h0
  rw [h0.1, h0.2, g1, g2] at this
  linarith

/-- The price of the columns from `j` on is at most the sum of the distances along the outer cycle there. -/
theorem RungsLadder.price_le (H : RungsLadder G B K c) (a : Bool) : ∀ d j, j + d = K → rungsPrice c w d j (rungsLeft c w j) ≤
    ∑ i ∈ Finset.Ico j K, (rungsDist G B w (c a i) (c a (i + 1)) + rungsDist G B w (c (!a) i) (c (!a) (i + 1))) + rungsDist G B w (c a K) (c (!a) K)
  | 0, j, h => by
    obtain rfl : j = K := by omega
    simpa [rungsPrice] using H.dist_last hS hR a
  | d + 1, j, h => by
    have h1 := H.price_le a d (j + 1) (by omega)
    have h2 := H.dist_side hS hR a (show j + 1 + d = K by omega)
    have h3 := H.dist_side hS hR (!a) (show j + 1 + d = K by omega)
    rw [Bool.not_not] at h3
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < K)]
    have hx := hS a j (by omega)
    have hy := hS (!a) j (by omega)
    have hD := rungsLeft_nonneg hS hR j (by omega)
    have hC := rungsRight_nonneg hS hR d (j + 1) (by omega)
    have h4 : rungsGap c w j (rungsLeft c w j) (rungsRight c w d (j + 1)) ≤
        rungsDist G B w (c a j) (c a (j + 1)) + rungsDist G B w (c (!a) j) (c (!a) (j + 1)) := by
      rw [rungs_gap w a]
      refine le_trans ?_ (add_le_add h2 h3)
      generalize rungsSide c w a j = x at *
      generalize rungsSide c w (!a) j = y at *
      generalize rungsLeft c w j = D at *
      generalize rungsRight c w d (j + 1) = C at *
      have m1 := min_le_left x y
      have m2 := min_le_right x y
      rcases min_choice x (y + D + C) with k1 | k1 <;> rcases min_choice y (x + D + C) with k2 | k2 <;> rw [k1, k2]
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_left _ _).trans (by linarith)
    show rungsGap c w j _ _ + rungsPrice c w d (j + 1) (rungsLeft c w (j + 1)) ≤ _
    linarith

/-- **The offline price.**  Every walk through the ladder from a corner to the other node of the same end column costs at least `rungsPrice`; every round trip from the corner
costs at least `rungsPrice` and the distance `rungsRight` between the two nodes of the column. -/
theorem RungsLadder.offline (H : RungsLadder G B K c) (hw : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) (a : Bool) {P : List V} :
    (ModesTour G B (c a 0) (c a 0) P → rungsPrice c w K 0 (rungsRung c w 0) + rungsRight c w K 0 ≤ walkWeight w P) ∧
      (ModesTour G B (c a 0) (c (!a) 0) P → rungsPrice c w K 0 (rungsRung c w 0) ≤ walkWeight w P) := by
  have h1 := H.price_le hS hR a K 0 (by omega)
  have h2 := H.dist_first hS hR a
  have v0 : rungsOuter K c a 0 = c a 0 := ite_eq_left (Nat.zero_le _)
  have vn : rungsOuter K c a (2 * K + 1) = c (!a) 0 := by rw [rungsOuter, ite_eq_right (by omega), Nat.sub_self]
  have hsum : ∑ i ∈ Finset.range (2 * K + 1), rungsDist G B w (rungsOuter K c a i) (rungsOuter K c a (i + 1)) =
      ∑ i ∈ Finset.Ico 0 K, (rungsDist G B w (c a i) (c a (i + 1)) + rungsDist G B w (c (!a) i) (c (!a) (i + 1))) + rungsDist G B w (c a K) (c (!a) K) := by
    rw [show 2 * K + 1 = K + 1 + K by omega, Finset.sum_range_add, Finset.sum_range_succ, ← Finset.range_eq_Ico, Finset.sum_add_distrib]
    have e1 : ∑ i ∈ Finset.range K, rungsDist G B w (rungsOuter K c a i) (rungsOuter K c a (i + 1)) = ∑ i ∈ Finset.range K, rungsDist G B w (c a i) (c a (i + 1)) :=
      Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.1 hi
        rw [rungsOuter, rungsOuter, ite_eq_left (by omega), ite_eq_left (by omega)]
    have e2 : rungsDist G B w (rungsOuter K c a K) (rungsOuter K c a (K + 1)) = rungsDist G B w (c a K) (c (!a) K) := by
      rw [rungsOuter, rungsOuter, ite_eq_left le_rfl, ite_eq_right (by omega), show 2 * K + 1 - (K + 1) = K by omega]
    have e3 : ∑ i ∈ Finset.range K, rungsDist G B w (rungsOuter K c a (K + 1 + i)) (rungsOuter K c a (K + 1 + i + 1)) =
        ∑ i ∈ Finset.range K, rungsDist G B w (c (!a) i) (c (!a) (i + 1)) := by
      rw [← Finset.sum_range_reflect (fun i => rungsDist G B w (c (!a) i) (c (!a) (i + 1)))]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [rungsOuter, rungsOuter, ite_eq_right (by omega), ite_eq_right (by omega), show 2 * K + 1 - (K + 1 + i) = K - 1 - i + 1 by omega,
        show 2 * K + 1 - (K + 1 + i + 1) = K - 1 - i by omega]
      have B1 := H.node (!a) (show K - 1 - i + 1 ≤ K by omega)
      have B2 := H.node (!a) (show K - 1 - i ≤ K by omega)
      obtain ⟨p, hp, ep⟩ := ((H.order a).mem _).1 B1
      obtain ⟨q, hq, eq⟩ := ((H.order a).mem _).1 B2
      rw [← ep, ← eq]
      exact ((H.order a).metric hw).symm p q hp hq
    rw [e1, e2, e3]; ring
  obtain ⟨k1, k2⟩ := (H.order a).offline hw (P := P)
  rw [v0, vn, hsum] at k1
  rw [v0, vn, hsum] at k2
  exact ⟨fun h => by have := k1 h; exact (add_le_add h1 h2).trans this, fun h => h1.trans (k2 h)⟩

end Outer

/-! ## The plan for a ladder, from a corner -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- The plan for the whole ladder, with what it visits and what it costs. -/
theorem RungsLadder.whole (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a : Bool) :
    ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B (c a 0) (c (!a) 0) (W w)) ∧ ∀ w, (∀ b i, i ≤ K → c b i ∈ W w) ∧
      (ChordsOk G B lo θ w → walkWeight w (W w) ≤ rungsRatio θ * rungsPrice c w K 0 (rungsRung c w 0)) := by
  have hs : LooksWay G B (c a 0) (c a 0) [c a 0] := ⟨rfl, rfl, List.isChain_singleton _, fun x hx => by
    rw [List.mem_singleton.1 hx]; exact H.node a (Nat.zero_le _)⟩
  refine looks_step (Good := fun w L => (∀ b i, i ≤ K → c b i ∈ L) ∧
    (ChordsOk G B lo θ w → walkWeight w L ≤ rungsRatio θ * rungsPrice c w K 0 (rungsRung c w 0))) hs (fun _ => 0) fun ν => ?_
  obtain ⟨W, k1, k2, k3⟩ := H.main hθ hlo K 0 (by omega) a (rungsSide c ν a 0) (rungsRung c ν 0) _ (rungs_pair (H.rung a (Nat.zero_le _)))
  refine ⟨W, k1, k2, fun w hν => ⟨fun b i hi => (k3 w).1 b i (Nat.zero_le _) hi, fun hw => ?_⟩⟩
  have q1 : rungsSide c w a 0 = rungsSide c ν a 0 := by
    rw [← hν]; exact (looks_seen (x := c a 0) (by simp) (by simp)).symm
  have q2 : rungsRung c w 0 = rungsRung c ν 0 := by
    rw [← hν, ← rungs_rung _ a, ← rungs_rung _ a]; exact (looks_seen (x := c a 0) (by simp) (by simp)).symm
  obtain ⟨h1, h2, -⟩ := (H.ok hlo hw).2 0 (Nat.zero_le _)
  obtain ⟨h3, h4, -⟩ := H.right_ok hθ hlo hw K 0 (by omega)
  have := (k3 w).2 hw q1 0 (rungsRung c w 0) le_rfl (by linarith) q2.ge le_rfl (by rw [rungs_pair_weight, rungs_rung w a, q2]; linarith)
  rw [min_eq_left (h3.trans h4), mul_zero, add_zero] at this
  exact this

/-- **From a corner to the other node of the same end column**: a plan with ratio `(θ + √θ)/2`, for every number of rungs. -/
theorem RungsLadder.plan_open (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a 0) (c (!a) 0) (rungsRatio θ) W := by
  obtain ⟨W, k1, k2, k3⟩ := H.whole hθ hlo a
  refine ⟨W, k1, fun w => (k2 w).tour fun v hv => ?_, fun w hw P hP => ((k3 w).2 hw).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [rungsRatio_ge hθ]))⟩
  · obtain ⟨b, j, hj, rfl⟩ := (H.mem v).1 hv
    exact (k3 w).1 b j hj
  · exact (H.offline (fun a j hj => (((H.ok hlo hw).1 a j hj).1.trans_le ((H.ok hlo hw).1 a j hj).2.1).le)
      (fun j hj => (((H.ok hlo hw).2 j hj).1.trans_le ((H.ok hlo hw).2 j hj).2.1).le) (fun a b hab => ((hlo a b hab).trans_le (hw a b hab).1).le) a).2 hP

/-- **A round trip from a corner**: a plan with ratio `(θ + √θ)/2`, for every number of rungs. -/
theorem RungsLadder.plan_closed (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a 0) (c a 0) (rungsRatio θ) W := by
  obtain ⟨W, k1, k2, k3⟩ := H.whole hθ hlo a
  have hb := fun w => H.back w (!a) K 0 (by omega)
  simp only [Bool.not_not] at hb
  refine ⟨_, rungs_after k1 (fun w => (k2 w).last) (fun w => (hb w).1.head) fun w w' _ h => ?_, fun w => ((k2 w).glue (hb w).1).tour fun v hv => ?_, fun w hw P hP => ?_⟩
  · exact (rungs_back_congr K 0 fun b i _ hi E hE => h E ⟨_, (k3 w).1 b i (by omega), hE⟩).2 (!a)
  · obtain ⟨b, j, hj, rfl⟩ := (H.mem v).1 hv
    exact (looks_glue_mem (k2 w).last (hb w).1.head _).2 (Or.inl ((k3 w).1 b j hj))
  · have h1 := (H.offline (fun a j hj => (((H.ok hlo hw).1 a j hj).1.trans_le ((H.ok hlo hw).1 a j hj).2.1).le)
      (fun j hj => (((H.ok hlo hw).2 j hj).1.trans_le ((H.ok hlo hw).2 j hj).2.1).le) (fun a b hab => ((hlo a b hab).trans_le (hw a b hab).1).le) a).1 hP
    obtain ⟨h3, h4, -⟩ := H.right_ok hθ hlo hw K 0 (by omega)
    have h5 := (k3 w).2 hw
    have h6 := rungsRatio_ge hθ
    rw [looks_glue_weight w (k2 w).last (hb w).1.head, (hb w).2]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ rungsRatio θ), mul_nonneg (sub_nonneg.2 h6) (h3.trans h4)]

omit [DecidableEq V] in
/-- The ladder, read from its other end. -/
theorem RungsLadder.turn (H : RungsLadder G B K c) : RungsLadder G B K fun a j => c a (K - j) := by
  refine ⟨fun a b i j hi hj h => ?_, fun x => ?_, fun x y => ?_⟩
  · obtain ⟨h1, h2⟩ := H.inj _ _ _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) h
    exact ⟨h1, by omega⟩
  · rw [H.mem]
    exact ⟨fun ⟨a, j, hj, h⟩ => ⟨a, K - j, Nat.sub_le _ _, by rwa [show K - (K - j) = j by omega]⟩, fun ⟨a, j, hj, h⟩ => ⟨a, K - j, Nat.sub_le _ _, h⟩⟩
  · rw [H.link]
    refine or_congr ⟨fun ⟨a, j, hj, h⟩ => ⟨a, K - j, Nat.sub_le _ _, by rwa [show K - (K - j) = j by omega]⟩, fun ⟨a, j, hj, h⟩ => ⟨a, K - j, Nat.sub_le _ _, h⟩⟩
      ⟨fun ⟨a, j, hj, h⟩ => ⟨a, K - (j + 1), by omega, ?_⟩, fun ⟨a, j, hj, h⟩ => ⟨a, K - (j + 1), by omega, ?_⟩⟩
    · rw [show K - (K - (j + 1)) = j + 1 by omega, show K - (K - (j + 1) + 1) = j by omega]; exact h.symm
    · rw [show K - (j + 1) + 1 = K - j by omega]; exact h.symm

/-- **The block is a ladder with the entry `g` at a corner and the exit `e` in the same end column**: the same node or the other node of this column. -/
def RungsEnds (G : SimpleGraph V) (B : Finset V) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (a : Bool), RungsLadder G B K c ∧ ((g = c a 0 ∧ (e = c a 0 ∨ e = c (!a) 0)) ∨ (g = c a K ∧ (e = c a K ∨ e = c (!a) K)))

/-- The plan for all four corners. -/
theorem RungsEnds.plan {g e : V} (h : RungsEnds G B g e) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (rungsRatio θ) W := by
  obtain ⟨K, c, a, H, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ := h
  · exact H.plan_closed hθ hlo a
  · exact H.plan_open hθ hlo a
  · exact H.turn.plan_closed hθ hlo a
  · exact H.turn.plan_open hθ hlo a

end Plan

/-! ## All instances: one rule -/

section Rule

variable {K : Known}

/-- **A ladder with `s` and `t` in one end column** has a plan with ratio `(ϑ + √ϑ)/2`. -/
theorem rungs_global (h : RungsEnds K.G Finset.univ K.s K.t) : ∃ W, ModesGlobal K (rungsRatio K.vartheta) W := by
  obtain ⟨W, hW⟩ := h.plan (lo := K.lo) (chords_one_le K) fun a b hab => K.lo_pos _ hab.1
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  refine ⟨W, hW.online, fun w => ?_, fun w hw P hP => hW.cost w (fun a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul K hab.1)⟩) P
    ⟨hP.1, hP.2.1, by rw [hR]; exact hP.2.2.1, fun v => by simp [hP.2.2.2 v]⟩⟩
  have := hW.tour w
  exact ⟨this.head, this.last, hR ▸ this.chain, fun v => (this.mem v).2 (Finset.mem_univ v)⟩

/-- **A good block**: a single link or at most one node, or a ladder that is entered at a corner and left in the same end column. -/
def RungsBlock (G : SimpleGraph (Fin K.n)) (B : Finset (Fin K.n)) (g e : Fin K.n) : Prop :=
  ((∃ a b, G.Adj a b ∧ B = {a, b}) ∨ B.card ≤ 1) ∨ RungsEnds G B g e

/-- **Trees of good blocks** have a plan with the same ratio. -/
theorem rungs_layout {C : BranchLayout K.n} (hC : BranchTree K C) (h : ∀ j, RungsBlock (K := K) K.G (C.block j) (C.gate j) (C.exit K.s K.t j)) :
    ∃ W, ModesGlobal K (rungsRatio K.vartheta) W := by
  have hθ := chords_one_le K
  have hβ := rungsRatio_ge hθ
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  rcases h j with hs | hl
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · obtain ⟨W, hW⟩ := hl.plan (lo := K.lo) hθ fun a b hab => K.lo_pos _ hab.1
    exact ⟨W, hW.online, hW.tour, fun w hw => hW.cost w fun a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul K hab.1)⟩⟩

open Classical in
/-- **The rule**: follow a plan with ratio `(ϑ + √ϑ)/2` if there is one, otherwise `laddersRule`. -/
noncomputable def rungsRule : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (rungsRatio K.vartheta) W then modesFollow K (Classical.choose h) v else laddersRule.next K v

variable {I : Instance}

/-- With such a plan the rule has at most its ratio. -/
theorem rungsRule_of_plan (h : ∃ W, ModesGlobal I.known (rungsRatio I.known.vartheta) W) :
    Solves rungsRule I ∧ ratio rungsRule I ≤ (I.known.vartheta + √I.known.vartheta) / 2 := by
  have hW := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := modes_follow (A := rungsRule) hW.online (hW.tour I.w) fun v => by
    simp only [rungsRule]; exact dite_eq_left h
  exact ⟨h1, lowTheta_ratio_of_tours (β := rungsRatio I.known.vartheta) (by linarith [rungsRatio_ge (chords_one_le I.known)]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **The rule explores every instance, with ratio at most `ϑ`.** -/
theorem rungsRule_solves (I : Instance) : Solves rungsRule I ∧ ratio rungsRule I ≤ I.known.vartheta := by
  by_cases h : ∃ W, ModesGlobal I.known (rungsRatio I.known.vartheta) W
  · refine ⟨(rungsRule_of_plan h).1, (rungsRule_of_plan h).2.trans ?_⟩
    rcases (chords_one_le I.known).eq_or_lt with h1 | h1
    · rw [← h1]; norm_num
    · exact (rungsRatio_lt h1).le
  · have hr : run rungsRule I = run laddersRule I := lowTheta_run_eq fun v => by
      simp only [rungsRule]; exact dite_eq_right h
    exact ⟨(lowTheta_same hr).1.2 (laddersRule_solves I).1, by rw [(lowTheta_same hr).2]; exact (laddersRule_solves I).2⟩

/-- **Ladders with any number of rungs, `s` and `t` in one end column**: the ratio is at most `(ϑ + √ϑ)/2`, for every `ϑ`. -/
theorem rungsRule_ladder (h : RungsEnds I.known.G Finset.univ I.known.s I.known.t) : ratio rungsRule I ≤ (I.known.vartheta + √I.known.vartheta) / 2 :=
  (rungsRule_of_plan (rungs_global h)).2

/-- Trees of single links and ladders, each ladder entered at a corner and left in the same end column (at the same node or the other one): the same ratio. -/
theorem rungsRule_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C)
    (h : ∀ j, RungsBlock (K := I.known) I.known.G (C.block j) (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio rungsRule I ≤ (I.known.vartheta + √I.known.vartheta) / 2 := (rungsRule_of_plan (rungs_layout hC h)).2

/-- The bound is below `min(θ, 2)` for `1 < θ < 243/100`. -/
theorem rungsRatio_min {θ : ℝ} (h1 : 1 < θ) (h2 : θ < 243 / 100) : (θ + √θ) / 2 < min θ 2 := lt_min (rungsRatio_lt h1) (rungsRatio_lt_two h2)

/-- The ratio on these ladders is below `min(ϑ, 2)` for `1 < ϑ < 243/100`. -/
theorem rungsRule_lt (h : RungsEnds I.known.G Finset.univ I.known.s I.known.t) (h1 : 1 < I.known.vartheta) (h2 : I.known.vartheta < 243 / 100) :
    ratio rungsRule I < min I.known.vartheta 2 := (rungsRule_ladder h).trans_lt (rungsRatio_min h1 h2)

/-- At least `3/16` below `min(ϑ, 2)` for `5/3 ≤ ϑ ≤ 2`, whatever the number of rungs. -/
theorem rungsRule_gain (h : RungsEnds I.known.G Finset.univ I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio rungsRule I ≤ min I.known.vartheta 2 - 3 / 16 := by
  have h3 : √I.known.vartheta ≤ I.known.vartheta - 3 / 8 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [min_eq_left h2]
  linarith [rungsRule_ladder h]

end Rule

/-! ## The instances exist, for every number of rungs -/

section Book

variable (K : ℕ)

/-- The node of column `j` on the side `a`. -/
def rungsNode (a : Bool) (j : ℕ) : Fin (2 * (K + 1)) := Fin.ofNat _ (2 * j + a.toNat)

variable {K}

/-- The value of a node. -/
theorem rungsNode_val (a : Bool) {j : ℕ} (hj : j ≤ K) : (rungsNode K a j).val = 2 * j + a.toNat := by
  refine Nat.mod_eq_of_lt ?_
  cases a <;> simp <;> omega

/-- Different places have different nodes. -/
theorem rungsNode_inj {a b : Bool} {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) (h : rungsNode K a i = rungsNode K b j) : a = b ∧ i = j := by
  have h := congrArg Fin.val h
  rw [rungsNode_val a hi, rungsNode_val b hj] at h
  cases a <;> cases b <;> simp at h ⊢ <;> omega

variable (K)

/-- **The ladder with `K + 1` rungs.** -/
def rungsGraph : SimpleGraph (Fin (2 * (K + 1))) where
  Adj x y := (∃ a, ∃ j ≤ K, x = rungsNode K a j ∧ y = rungsNode K (!a) j) ∨
    ∃ a, ∃ j < K, (x = rungsNode K a j ∧ y = rungsNode K a (j + 1)) ∨ (x = rungsNode K a (j + 1) ∧ y = rungsNode K a j)
  symm := ⟨fun x y h => by
    rcases h with ⟨a, j, hj, h1, h2⟩ | ⟨a, j, hj, h⟩
    · exact Or.inl ⟨!a, j, hj, h2, by rw [Bool.not_not]; exact h1⟩
    · exact Or.inr ⟨a, j, hj, h.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨a, j, hj, h1, h2⟩ | ⟨a, j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have := (rungsNode_inj hj hj (h1.symm.trans h2)).1; cases a <;> simp at this
    · have := (rungsNode_inj hj.le hj (h1.symm.trans h2)).2; omega
    · have := (rungsNode_inj hj hj.le (h1.symm.trans h2)).2; omega⟩

/-- It is a ladder. -/
theorem rungsGraph_ladder : RungsLadder (rungsGraph K) Finset.univ K (rungsNode K) where
  inj _ _ _ _ hi hj h := rungsNode_inj hi hj h
  mem x := ⟨fun _ => by
    have hx := x.2
    refine ⟨decide (x.val % 2 = 1), x.val / 2, by omega, Fin.ext ?_⟩
    rw [rungsNode_val _ (by omega)]
    by_cases h : x.val % 2 = 1
    · simp [h]; omega
    · simp [h]; omega, fun _ => Finset.mem_univ x⟩
  link x y := ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ x, Finset.mem_univ y⟩⟩

/-- The ladder is connected. -/
theorem rungsGraph_connected : (rungsGraph K).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨rungsNode K false 0, fun x => ?_⟩
  obtain ⟨a, j, hj, rfl⟩ := ((rungsGraph_ladder K).mem x).1 (Finset.mem_univ x)
  induction j with
  | zero =>
    cases a
    · rfl
    · exact ((rungsGraph_ladder K).rung false (Nat.zero_le _)).1.reachable
  | succ j ih => exact (ih (by omega)).trans ((rungsGraph_ladder K).side a (show j < K by omega)).1.reachable

/-- The ladder with `K + 1` rungs, `s` and `t` the two nodes of the first column, and the interval `[1, θ]` on every link. -/
noncomputable def rungsKnown (θ : ℝ) (hθ : 1 ≤ θ) : Known where
  n := 2 * (K + 1)
  G := rungsGraph K
  connected := rungsGraph_connected K
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := rungsNode K false 0
  t := rungsNode K true 0
  s_ne_t := fun h => by have := (rungsNode_inj (Nat.zero_le _) (Nat.zero_le _) h).1; simp at this

/-- **Non-vacuity**: for every number of rungs and every `θ ≥ 1` there is such an instance with `ϑ = θ`. -/
theorem rungsKnown_vartheta (θ : ℝ) (hθ : 1 ≤ θ) : (rungsKnown K θ hθ).vartheta = θ ∧
    RungsEnds (rungsKnown K θ hθ).G Finset.univ (rungsKnown K θ hθ).s (rungsKnown K θ hθ).t := by
  refine ⟨?_, K, rungsNode K, false, rungsGraph_ladder K, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  have : Nonempty (rungsKnown K θ hθ).G.edgeSet := ⟨⟨s(_, _), ((rungsGraph_ladder K).rung false (Nat.zero_le _)).1⟩⟩
  have h1 : ∀ e : (rungsKnown K θ hθ).G.edgeSet, (rungsKnown K θ hθ).hi e / (rungsKnown K θ hθ).lo e = θ := fun _ => div_one θ
  simp only [Known.vartheta, h1, ciSup_const]

end Book

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesRungs
