module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanShared
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with light rungs and any number of changes of the short side between `s` and `t`

Hub task #7740 (continues `EstimatesFanShared`, #7733), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
The task asks for one gain on ladders whose longer side links between `s` and `t` have one size, up to a factor `M`, while the rungs there have this size or are light.
**This is reached for the ladders of `fanShared_apart` (item (1)), for light rungs whose sum is a small part of the tour (item (2)), and for light rungs with any sum if they have a bounded number of sizes (a part of item (3)).**  It is open for light rungs of unboundedly many sizes whose sum is not small.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *change* is a column where the shorter side link moves to the other side.  `5/3 ≤ ϑ ≤ 2`.
Between the columns of `s` and `t` the longer side link of each gap has its lower end in `[D, M D]`, for any `D > 0` and a natural number `M ≥ 1`, and no rung is dearer than `M D`.  A rung is *light* if it is cheaper than `D`.  Let `δ = 10^-(311808 M + 3703)`.
In each result nothing is asked of the shorter side links there, of the number of changes and columns, or of the ladder before and behind these columns.

1. **The window** (`fanLight_ratio`): the rungs strictly between `s` and `t` with a price between `δ D` and `D` cost together at most the part `δ` of each tour.  Then the ratio is at most `min(ϑ, 2) - 10^-(311808 M + 3880)`.  Rungs up to `δ D` may have any number and any sum.
   Two cases: all light rungs together cost at most the part `δ` of each tour (`fanLight_ratio_sum`, item (2)); each light rung is at most `δ D` (`fanLight_ratio_any`).
2. **`k` sizes** (`fanLight_ratio_sizes`): each light rung strictly between `s` and `t` lies in `[a, M a]` for one of at most `k` numbers `a`.  Then there is a gain that depends on `M` and `k` only (`10^-fanLightSizesExp M k M`).
   The numbers `a`, their order along the ladder and the number of light rungs are arbitrary.  `fanLight_example` gives the instances.
3. **The ladders of `fanShared_apart`** (`fanLight_apart`, item (1)): rungs `ε` and `1` in turn.  One gain for every `0 < ε < 1` and every number of columns (`k = 1`, `M = 1`).

## Proof

*The robot.*  It cuts the ladder at the light rungs.  Between a light column `p` and the next light column `q > p + 1` all rungs are heavy, so the columns `p, …, q` are a ladder of the class of #7733 with both ends in its end columns.  There the robot uses the plan `fanShared_plan`, with ratio `ϑ - g`, `g = 10^-(311808 M + 3700)`, for any number of changes (`fanLight_heavy`).
From a light column to a light column next to it, it takes the short link and visits both nodes over the rung (`fanLight_light`).  The first and the last part contain the ladder before `s` and behind `t` (`fanLight_first`, `fanLight_walk`).

*The offline walk.*  A tour of the whole ladder is folded to the columns `p, …, q`: the columns before `p` go to one node of column `p`, those behind `q` to one node of column `q` (`fanLight_fold`).
This costs the rungs `p` and `q`, once for each use of one side link next to them.  A walk of least price uses each link at most twice (`fanLight_twice`).

*The loss* is a constant number of light rungs for each part.  Each time the offline walk pays `D` nearby: next to a heavy rung (`fanLight_inner_heavy`), or because it uses a long link where the robot uses the light rung (`fanLight_inner`).
So rungs up to `δ D` lose a part `δ` of the tour in all, and those in the window lose their sum (`fanLight_total`).  With `δ = g / 1000` a part of `g` is left.  Short links that are not light: `fanSides_gain`.  At most one column between `s` and `t`: `fanMany_plan`.

*`k` sizes* (`fanLight_sizes_plan`).  If no rung is in the window, result 1 applies.  Otherwise one of the sizes meets the window, so all its rungs are at least `δ D / M`; they are counted as heavy, with this new `D` and with `M` larger by the same factor, and `k - 1` sizes are left.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0` on the links, `M ≥ 1`, `D > 0`.  "The class" (`FanLightSizes`) means: between the columns `x` and `y` of the ends the longer side links lie in `[D, M D]` and the rungs are at most `M D`.  `FanLightRun` is ladder data, the class, `x < y ≤ K` and `δ > 0`.

| source | Lean | status |
|---|---|---|
| (none) what a walk pays up to a column | `fanLight_pay_succ`, `fanLight_pay_zero`, `fanLight_pay_all` | PROVED (no hypothesis; for `_all` a ladder and a tour) |
| (none) **a tour folded to some columns** | `fanLight_fold` | PROVED (hypotheses: `RungsLadder`, prices `> 0`, `p ≤ k ≤ K`, a tour with ends in the ladder) |
| (none) each link at most twice | `fanLight_twice` | PROVED (hypotheses: prices `> 0`, a tour of least price, a link; any graph) |
| (none) one more part of a walk | `FanLightSt.then` | PROVED (hypotheses: such a way, an online way for the next columns, the bounds add up) |
| (none) prices | `fanLight_pos`, `fanLight_nonneg`, `fanLight_gap_ge`, `fanLight_small`, `fanLight_win`, `fanLight_win_nonneg`, `fanLight_loss`, `fanLight_pass`, `fanLight_base` | PROVED (hypotheses: prices `> 0` and true weights in the intervals where weights occur; `_gap_ge`: a used side link; `_small`: numbers with the inequalities; `_win`, `_win_nonneg`: `δ D ≥ 0`, for the first a light rung behind column `x`; `_loss`, `_pass`: `FanLightRun`, a column before `y`, for the second a light one behind `x` and at most two passages; `_base`: `5/3 ≤ θ ≤ 2`) |
| (none) what a tour pays at an inner column | `fanLight_inner`, `fanLight_inner_heavy` | PROVED (hypotheses: `RungsLadder`, lower ends `> 0`, true weights in the intervals, longer links at least `D`, a tour, a column strictly between the ends; for the second a rung of at least `D`) |
| (none) both nodes of a column | `fanLight_serve` | PROVED (hypotheses: `RungsLadder`, the column in the ladder) |
| (none) the plan of #7733 on some columns | `fanLight_piece` | PROVED (hypotheses: ladder data, the class, `x ≤ y ≤ K`, `p ≤ i ≤ j ≤ k ≤ K`, `x ≤ i`, `j ≤ y`, rungs strictly between `i` and `j` at least `D`, the fold sends the ends to nodes of the columns `i` and `j`) |
| (none) the loss grows | `fanLight_err_step`, `fanLight_err_le` | PROVED (hypotheses: `FanLightRun`, true weights in the intervals, the order of the columns) |
| (none) the first part, one light column, one heavy stretch | `fanLight_first`, `fanLight_light`, `fanLight_heavy` | PROVED (hypotheses: `FanLightRun`, the columns strictly between `x` and `y`, their rungs light, the rungs strictly between them at least `D`; for the last two a walk that is done with the columns before) |
| (none) every light column, the whole walk | `fanLight_reach`, `fanLight_walk` | PROVED (hypotheses: `FanLightRun`; a light column strictly between the ends; for the second also `x + 3 ≤ y`) |
| (none) the loss in all | `fanLight_total` | PROVED (hypotheses: `FanLightRun`, true weights in the intervals, a tour, the rungs in the window and the short links each at most the part `δ` of it) |
| (none) **the plan with a window** | `fanLight_right_plan`, `fanLight_plan` | PROVED (hypotheses: ladder data, both ends in the ladder, the class, the rungs in the window at most the part `δ` of each tour; for the first `x ≤ y`) |
| (none) **the plan for `k` sizes** | `fanLight_sizes_plan`, `fanLight_sizes_ge` | PROVED (hypotheses: ladder data, both ends in the ladder, the class, `M₀ ≥ 1`, each rung strictly between at least `D` or in `[a, M₀ a]` for one of at most `k` numbers; the second has no hypothesis) |
| (none) the shorter sides, an exponent | `fanLight_sides`, `fanLight_exp_lt` | PROVED (hypotheses: the bounds of the class for the longer link of each gap and the rungs; an exponent `≥ 1`) |
| (none) **the ratio with a window** | `fanLight_ratio` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, `D > 0`, `M ≥ 1`, the class between the columns of `s` and `t`, the rungs in the window at most the part `δ` of each tour) |
| (none) **the ratio, light rungs with a small sum** (item (2)) | `fanLight_ratio_sum` | PROVED (hypotheses: as before, with all light rungs strictly between `s` and `t` in place of those in the window) |
| (none) the ratio, very light rungs with any sum | `fanLight_ratio_any` | PROVED (hypotheses: as before, with each rung strictly between at least `D` or at most `δ D` in place of the sum) |
| (none) **the ratio, `k` sizes of light rungs** (part of item (3)) | `fanLight_ratio_sizes` | PROVED (hypotheses: as before, with each rung strictly between at least `D` or in `[a, M a]` for one of at most `k` numbers in place of the sum) |
| (none) the instances | `fanLight_example` | PROVED (hypotheses: all rungs and side links `> 0`, `5/3 ≤ θ ≤ 2`, two different nodes, `D > 0`, `M ≥ 1`, prices as before) |
| (none) **the ladders of `fanShared_apart`** (item (1)) | `fanLight_apart` | PROVED (hypotheses: `n ≥ 1`, `0 < ε < 1`, `5/3 ≤ θ ≤ 2`) |
| (none) one gain for light rungs of any sizes and any sum (rest of item (3)) | none | NOT STATED: open, see below |
| (none) a family of such ladders on which the gain of every plan tends to `0` | none | NOT STATED: none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Light rungs of unboundedly many sizes whose sum is not small**, with the longer side links in `[D, M D]`.  The gain here falls with the number `k` of sizes.  A ladder outside all results needs, for each `M`, more and more sizes, each inside the window that belongs to the size before.
   There the robot loses a constant number of rungs at each cut, which is as much as `fanShared_plan` gains between two cuts.
2. **Longer side links of very different sizes** between `s` and `t`, and rungs there that are dearer than `M D`.  The gain falls with `M`.
3. The cases of earlier files stay as they are: a bounded number of changes between `s` and `t` (`fanMany_ratio`), ends near to each other (`fanEnds_ratio_near`), at most two heavy changes in the ladder and light ones (`fanApart_ratio`), and the classes of `EstimatesFanHubs` and `EstimatesFanForce`.
4. `ϑ > 2` and `ϑ < 5/3`; graphs that are not ladders (only `fanLight_twice` and `FanLightSt.then` hold in any graph); randomised algorithms; lower bounds.

The constants are not optimised; the gain of result 2 is a tower of height `k`.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLight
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

/-! ## A tour folded to some of the columns -/

section Fold

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {g e : V} {Z : List V} {x y p k : ℕ}

/-- What the walk `Z` pays for the rung `i`. -/
def fanLightRung (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (Z : List V) (i : ℕ) : ℝ := (longRungsUse c Z (none, i) : ℝ) * rungsRung c w i

/-- What the walk `Z` pays for the two side links of gap `i`. -/
def fanLightGap (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (Z : List V) (i : ℕ) : ℝ :=
  (longRungsUse c Z (some false, i) : ℝ) * rungsSide c w false i + (longRungsUse c Z (some true, i) : ℝ) * rungsSide c w true i

/-- **What the walk `Z` pays up to column `m`**, with the rung of this column. -/
def fanLightPay (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (Z : List V) (m : ℕ) : ℝ := ∑ i ∈ Finset.range (m + 1), fanLightRung c w Z i + ∑ i ∈ Finset.range m, fanLightGap c w Z i

/-- One more column. -/
theorem fanLight_pay_succ (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (Z : List V) (m : ℕ) : fanLightPay c w Z (m + 1) = fanLightPay c w Z m + fanLightRung c w Z (m + 1) + fanLightGap c w Z m := by
  unfold fanLightPay
  rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ (fun i => fanLightGap c w Z i) m]; ring

/-- Column `0`. -/
theorem fanLight_pay_zero (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (Z : List V) : fanLightPay c w Z 0 = fanLightRung c w Z 0 := by simp [fanLightPay]

/-- All columns. -/
theorem fanLight_pay_all (H : RungsLadder G B K c) (hZ : ModesTour G B g e Z) : fanLightPay c w Z K = walkWeight w Z := (longRungs_weight H w hZ).symm

/-- The fold: the columns before `p` go to one node of column `p`, those behind `k` to one node of column `k`. -/
def fanLightPos (c : Bool → ℕ → V) (p k : ℕ) (τ τ' : Bool) (a : Bool) (j : ℕ) : V := if j < p then c τ p else if k < j then c τ' k else c a j

/-- The price list of the fold. -/
def fanLightList (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (p k : ℕ) (τ τ' : Bool) : Option Bool × ℕ → ℝ
  | (none, j) => if p ≤ j ∧ j ≤ k then rungsRung c w j else 0
  | (some a, j) => (if p ≤ j ∧ j < k then rungsSide c w a j else 0) + (if j + 1 = p ∧ a = !τ then rungsRung c w p else 0) + (if j = k ∧ a = !τ' then rungsRung c w k else 0)

/-- **A tour of the ladder, folded to the columns `p, …, k`.**  It pays there what the tour pays there, and the rung of column `p` for each use of the link before it on the side `!τ`, and the rung of column `k` for each use of the link behind it on the side `!τ'`. -/
theorem fanLight_fold (H : RungsLadder G B K c) (hw : ∀ a b, BranchLink G B a b → 0 < w s(a, b)) (hpk : p ≤ k) (hk : k ≤ K) (hx : x ≤ K) (hy : y ≤ K) {b b' : Bool} (hZ : ModesTour G B (c b x) (c b' y) Z) (τ τ' : Bool) :
    ∃ Z', ModesTour G (fanGateBlock c p (k - p)) (fanLightPos c p k τ τ' b x) (fanLightPos c p k τ τ' b' y) Z' ∧
      walkWeight w Z' ≤ fanLightPay c w Z k - fanLightPay c w Z p + fanLightRung c w Z p + (if 0 < p then (longRungsUse c Z (some (!τ), p - 1) : ℝ) * rungsRung c w p else 0) + (if k < K then (longRungsUse c Z (some (!τ'), k) : ℝ) * rungsRung c w k else 0) := by
  obtain ⟨π, hπ⟩ := fanShared_extend H (fanLightPos c p k τ τ')
  obtain ⟨ψ, hψ⟩ := longRungs_extend H (fanLightList c w p k τ τ')
  have pr : ∀ i ≤ K, 0 < rungsRung c w i := fun i hi => hw _ _ (H.rung false hi)
  have ps : ∀ a, ∀ i < K, 0 < rungsSide c w a i := fun a i hi => hw _ _ (H.side a hi)
  have ψr : ∀ j ≤ K, rungsRung c ψ j = if p ≤ j ∧ j ≤ k then rungsRung c w j else 0 := fun j hj => hψ (none, j) (opposite_links.2 ⟨hj, Or.inl rfl⟩)
  have ψs : ∀ a, ∀ j < K, rungsSide c ψ a j = (if p ≤ j ∧ j < k then rungsSide c w a j else 0) + (if j + 1 = p ∧ a = !τ then rungsRung c w p else 0) + (if j = k ∧ a = !τ' then rungsRung c w k else 0) :=
    fun a j hj => hψ (some a, j) (opposite_links.2 ⟨hj.le, Or.inr hj⟩)
  have node : ∀ a j, p ≤ j → j ≤ k → c a j ∈ fanGateBlock c p (k - p) := fun a j h1 h2 => fanGate_mem.2 ⟨a, j - p, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  have inB : ∀ a j, fanLightPos c p k τ τ' a j ∈ fanGateBlock c p (k - p) := fun a j => by
    unfold fanLightPos
    split_ifs
    · exact node _ _ le_rfl hpk
    · exact node _ _ hpk le_rfl
    · exact node _ _ (by omega) (by omega)
  let S : V → V → Prop := fun u v => (π u = π v ∧ 0 ≤ ψ s(u, v)) ∨ (BranchLink G (fanGateBlock c p (k - p)) (π u) (π v) ∧ w s(π u, π v) ≤ ψ s(u, v))
  have Ssymm : ∀ u v, S u v → S v u := fun u v h => by
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h.symm, by rw [Sym2.eq_swap]; exact h'⟩
    · exact Or.inr ⟨looks_symm h, by rw [Sym2.eq_swap, Sym2.eq_swap (a := v)]; exact h'⟩
  have rlink : ∀ a j, p ≤ j → j ≤ k → BranchLink G (fanGateBlock c p (k - p)) (c a j) (c (!a) j) := fun a j h1 h2 => ⟨(H.rung a (by omega)).1, node _ _ h1 h2, node _ _ h1 h2⟩
  have Srung : ∀ a j, j ≤ K → S (c a j) (c (!a) j) := fun a j hj => by
    change (π _ = π _ ∧ _) ∨ (BranchLink _ _ (π _) (π _) ∧ w s(π _, π _) ≤ _)
    rw [hπ _ _ hj, hπ _ _ hj, rungs_rung ψ, ψr j hj]
    unfold fanLightPos
    by_cases h1 : j < p
    · left; simp only [ite_eq_left h1, true_and]; split_ifs; exacts [(pr j hj).le, le_rfl]
    by_cases h2 : k < j
    · left; simp only [ite_eq_right h1, ite_eq_left h2, true_and]; split_ifs; exacts [(pr j hj).le, le_rfl]
    right
    simp only [ite_eq_right h1, ite_eq_right h2]
    rw [ite_eq_left ⟨not_lt.1 h1, not_lt.1 h2⟩, rungs_rung w]
    exact ⟨rlink a j (not_lt.1 h1) (not_lt.1 h2), le_rfl⟩
  have Sside : ∀ a j, j < K → S (c a j) (c a (j + 1)) := fun a j hj => by
    have n1 : 0 ≤ if p ≤ j ∧ j < k then rungsSide c w a j else 0 := by split_ifs; exacts [(ps a j hj).le, le_rfl]
    have n2 : 0 ≤ if j + 1 = p ∧ a = !τ then rungsRung c w p else 0 := by split_ifs; exacts [(pr p (by omega)).le, le_rfl]
    have n3 : 0 ≤ if j = k ∧ a = !τ' then rungsRung c w k else 0 := by split_ifs; exacts [(pr k hk).le, le_rfl]
    have e0 : ψ s(c a j, c a (j + 1)) = _ := ψs a j hj
    change (π _ = π _ ∧ _) ∨ (BranchLink _ _ (π _) (π _) ∧ w s(π _, π _) ≤ _)
    rw [hπ _ _ hj.le, hπ _ _ hj, e0]
    unfold fanLightPos
    by_cases h1 : j + 1 < p
    · left; rw [ite_eq_left (show j < p by omega), ite_eq_left h1]; exact ⟨rfl, by linarith⟩
    by_cases h2 : j + 1 = p
    · subst h2
      rw [ite_eq_left (Nat.lt_succ_self j), ite_eq_right h1, ite_eq_right (show ¬ k < j + 1 by omega)]
      by_cases ha : a = τ
      · left; exact ⟨by rw [ha], by linarith⟩
      · obtain rfl : a = !τ := by revert ha; cases a <;> cases τ <;> simp
        right
        refine ⟨rlink τ (j + 1) le_rfl hpk, ?_⟩
        have h6 := rungs_rung (c := c) w τ (j + 1)
        rw [ite_eq_left (show j + 1 = j + 1 ∧ (!τ) = !τ from ⟨rfl, rfl⟩)] at n2 ⊢
        linarith
    by_cases h3 : j < k
    · right
      rw [ite_eq_right (show ¬ j < p by omega), ite_eq_right (show ¬ k < j by omega), ite_eq_right h1, ite_eq_right (show ¬ k < j + 1 by omega)]
      refine ⟨⟨(H.side a hj).1, node _ _ (by omega) (by omega), node _ _ (by omega) (by omega)⟩, ?_⟩
      rw [ite_eq_left (show p ≤ j ∧ j < k from ⟨by omega, h3⟩)]
      change rungsSide c w a j ≤ _
      linarith
    by_cases h4 : j = k
    · subst h4
      rw [ite_eq_right (show ¬ j < p by omega), ite_eq_right (lt_irrefl j), ite_eq_right h1, ite_eq_left (Nat.lt_succ_self j)]
      by_cases ha : a = τ'
      · left; exact ⟨by rw [ha], by linarith⟩
      · obtain rfl : a = !τ' := by revert ha; cases a <;> cases τ' <;> simp
        right
        have h5 := rlink (!τ') j hpk le_rfl
        have h6 := rungs_rung (c := c) w (!τ') j
        rw [Bool.not_not] at h5 h6
        refine ⟨h5, ?_⟩
        rw [h6, ite_eq_left (show j = j ∧ (!τ') = !τ' from ⟨rfl, rfl⟩)]
        linarith
    · left
      rw [ite_eq_right (show ¬ j < p by omega), ite_eq_left (show k < j by omega), ite_eq_right h1, ite_eq_left (show k < j + 1 by omega)]
      exact ⟨rfl, by linarith⟩
  have Sall : ∀ u v, BranchLink G B u v → S u v := fun u v h => by
    rcases (H.link _ _).1 h with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Srung a j hj
    · exact Sside a j hj
    · exact Ssymm _ _ (Sside a j hj)
  have πB : ∀ v ∈ B, π v ∈ fanGateBlock c p (k - p) := fun v hv => by
    obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rw [hπ _ _ hj]; exact inB a j
  -- the folded walk
  obtain ⟨u, l, rfl⟩ : ∃ u l, Z = u :: l := by
    cases Z with
    | nil => exact absurd hZ.head (by simp)
    | cons u l => exact ⟨u, l, rfl⟩
  obtain rfl : u = c b x := by simpa using hZ.head
  obtain ⟨Z', z1, z2, z3⟩ := fanChange_fold (B := fanGateBlock c p (k - p)) (G := G) (lo := w) (ψ := fun E => 1 * w E + (-1) * ψ E) (p := π) l (c b x) (hZ.chain.imp fun u v h => ⟨πB v h.2.2, by
    rcases Sall u v h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by linarith⟩
    · exact Or.inr ⟨h1, by linarith⟩⟩) hZ.last (πB _ (H.node b hx))
  rw [hπ _ _ hx, hπ _ _ hy] at z1
  rw [fanLadders_lin] at z2
  refine ⟨Z', z1.tour fun v hv => ?_, ?_⟩
  · obtain ⟨a, i, hi, rfl⟩ := fanGate_mem.1 hv
    have h1 := z3 _ ((hZ.mem _).2 (H.node a (show p + i ≤ K by omega)))
    rw [hπ _ _ (by omega)] at h1
    unfold fanLightPos at h1
    rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at h1
  · have z4 : walkWeight w Z' ≤ walkWeight ψ (c b x :: l) := by linarith
    refine z4.trans (le_of_eq ?_)
    generalize (c b x :: l) = Z at hZ
    rw [longRungs_weight H ψ hZ]
    have s1 : ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * rungsRung c ψ i = ∑ i ∈ Finset.range (k + 1), fanLightRung c w Z i - ∑ i ∈ Finset.range p, fanLightRung c w Z i := by
      rw [← Finset.sum_Ico_eq_sub _ (show p ≤ k + 1 by omega)]
      have : Finset.Ico p (k + 1) = (Finset.range (K + 1)).filter fun i => p ≤ i ∧ i ≤ k := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ψr i (by have := Finset.mem_range.1 hi; omega)]
      split_ifs <;> simp [fanLightRung]
    have s2 : ∑ i ∈ Finset.range K, ((longRungsUse c Z (some false, i) : ℝ) * rungsSide c ψ false i + (longRungsUse c Z (some true, i) : ℝ) * rungsSide c ψ true i) =
        (∑ i ∈ Finset.range k, fanLightGap c w Z i - ∑ i ∈ Finset.range p, fanLightGap c w Z i) + (if 0 < p then (longRungsUse c Z (some (!τ), p - 1) : ℝ) * rungsRung c w p else 0) + (if k < K then (longRungsUse c Z (some (!τ'), k) : ℝ) * rungsRung c w k else 0) := by
      rw [Finset.sum_congr rfl (g := fun i => ((if p ≤ i ∧ i < k then fanLightGap c w Z i else 0) + (if i + 1 = p then (longRungsUse c Z (some (!τ), i) : ℝ) * rungsRung c w p else 0)) + (if i = k then (longRungsUse c Z (some (!τ'), i) : ℝ) * rungsRung c w k else 0)) fun i hi => by
        rw [ψs _ i (Finset.mem_range.1 hi), ψs _ i (Finset.mem_range.1 hi)]
        unfold fanLightGap
        cases τ <;> cases τ' <;> simp only [Bool.not_false, Bool.not_true, and_true, and_false, reduceCtorEq, ite_false] <;> split_ifs <;> ring, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [← Finset.sum_Ico_eq_sub _ hpk]
          have : Finset.Ico p k = (Finset.range K).filter fun i => p ≤ i ∧ i < k := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
          rw [this, Finset.sum_filter]
        · rcases p with _ | p
          · simp
          · simp only [Nat.add_right_cancel_iff, Nat.add_sub_cancel, Nat.succ_pos, ite_true]
            rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
      · rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]
    rw [s1, s2]
    unfold fanLightPay
    rw [Finset.sum_range_succ _ p]
    ring

/-- **A walk of least price uses each link at most twice.** -/
theorem fanLight_twice (hw : ∀ a b, BranchLink G B a b → 0 < w s(a, b)) (hZ : ModesTour G B g e Z) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight w Z ≤ walkWeight w Q) {u v : V} (h : BranchLink G B u v) : (modesUse s(u, v) Z : ℝ) ≤ 2 := by
  have h1 := looks_twice hw hZ hmin (D := {s(u, v)}) (Finset.singleton_subset_iff.2 (chordsLinks_mk.2 h)) (h := fun _ => (1 : ℝ)) fun _ _ => zero_le_one
  have h2 := looks_use_weight {s(u, v)} (fun _ => (1 : ℝ)) Z
  rw [h2] at h1
  simpa using h1

end Fold

/-! ## From one light rung to the next -/

section Steps

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ β δ D M : ℝ} {g e v v' : V} {Z : List V} {f : ℕ → Bool} {x y p q n n' : ℕ} {b b' : Bool}

/-- **The class between the columns `x ≤ y`**: `f j` is a side with the shorter link in gap `j`, the longer links lie in `[D, M D]`, and no rung is dearer than `M D`. -/
structure FanLightSizes (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (x y : ℕ) (D M : ℝ) : Prop where
  short : ∀ j, x ≤ j → j < y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j
  long : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j ∧ rungsSide c lo (!f j) j ≤ M * D
  rung_le : ∀ j, x ≤ j → j ≤ y → rungsRung c lo j ≤ M * D

/-- The rung `j`, if it is **in the window**: strictly behind column `x`, dearer than `δ D` and cheaper than `D`. -/
noncomputable def fanLightWin (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (x : ℕ) (δ D : ℝ) (j : ℕ) : ℝ := if x < j ∧ δ * D < rungsRung c lo j ∧ rungsRung c lo j < D then rungsRung c lo j else 0

/-- What the walk `Z` pays next to column `j`. -/
def fanLightNear (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (Z : List V) (j : ℕ) : ℝ := fanLightGap c w Z (j - 1) + fanLightRung c w Z j + fanLightGap c w Z j

/-- The loss at column `j`. -/
noncomputable def fanLightLoss (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (x : ℕ) (δ D : ℝ) (w : Sym2 V → ℝ) (Z : List V) (j : ℕ) : ℝ := δ * fanLightNear c w Z j + fanLightWin c lo x δ D j + fanLightWin c lo x δ D (j - 1)

/-- The loss up to column `m`. -/
noncomputable def fanLightErr (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (x : ℕ) (δ D : ℝ) (w : Sym2 V → ℝ) (Z : List V) (m : ℕ) : ℝ :=
  64 * ∑ j ∈ Finset.Ico (x + 1) (m + 1), fanLightLoss c lo x δ D w Z j + 2 * ∑ j ∈ Finset.Ico x m, rungsSide c lo (f j) j

/-- **An online way** from `g` to `v` through all nodes of the columns up to `n`.  Its price is at most `C`, a bound that may use the weights and any offline tour of least price. -/
def FanLightSt (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (g e v : V) (n : ℕ) (C : (Sym2 V → ℝ) → List V → ℝ) : Prop :=
  ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B g v (W w)) ∧ (∀ w a j, j ≤ n → c a j ∈ W w) ∧
    ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → (∀ Q, ModesTour G B g e Q → walkWeight w Z ≤ walkWeight w Q) → walkWeight w (W w) ≤ C w Z

/-- One more part. -/
theorem FanLightSt.then {C C₁ C' : (Sym2 V → ℝ) → List V → ℝ} (h : FanLightSt G B c lo θ g e v n C)
    (h' : ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B v v' (W w)) ∧ (∀ w a j, n < j → j ≤ n' → c a j ∈ W w) ∧
      ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → (∀ Q, ModesTour G B g e Q → walkWeight w Z ≤ walkWeight w Q) → walkWeight w (W w) ≤ C₁ w Z)
    (hC : ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → (∀ Q, ModesTour G B g e Q → walkWeight w Z ≤ walkWeight w Q) → C w Z + C₁ w Z ≤ C' w Z) : FanLightSt G B c lo θ g e v' n' C' := by
  obtain ⟨W, w1, w2, w3, w4⟩ := h
  obtain ⟨T, t1, t2, t3, t4⟩ := h'
  obtain ⟨N, n1, n2, n3, n4⟩ := fanGate_then w1 w2 t1 t2
  refine ⟨N, n1, n2, fun w a j hj => (n4 w _).2 ?_, fun w hw Z hZ hmin => ?_⟩
  · by_cases h : j ≤ n
    · exact Or.inl (w3 w a j h)
    · exact Or.inr (t3 w a j (not_le.1 h) hj)
  · rw [n3]
    linarith [w4 w hw Z hZ hmin, t4 w hw Z hZ hmin, hC w hw Z hZ hmin]

omit [DecidableEq V] in
/-- True weights are positive. -/
theorem fanLight_pos (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hw : ChordsOk G B lo θ w) : ∀ a b, BranchLink G B a b → 0 < w s(a, b) := fun a b h => (hlo a b h).trans_le (hw a b h).1

/-- No price is negative. -/
theorem fanLight_nonneg (H : RungsLadder G B K c) (hw : ∀ a b, BranchLink G B a b → 0 < w s(a, b)) (Z : List V) : (∀ i ≤ K, 0 ≤ fanLightRung c w Z i) ∧ ∀ i < K, 0 ≤ fanLightGap c w Z i :=
  ⟨fun _ hi => mul_nonneg (Nat.cast_nonneg _) (hw _ _ (H.rung false hi)).le, fun _ hi => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _ _ (H.side false hi)).le) (mul_nonneg (Nat.cast_nonneg _) (hw _ _ (H.side true hi)).le)⟩

/-- A used side link is paid. -/
theorem fanLight_gap_ge (H : RungsLadder G B K c) (hw : ∀ a b, BranchLink G B a b → 0 < w s(a, b)) {a : Bool} {i : ℕ} (hi : i < K) (h : longRungsUse c Z (some a, i) ≠ 0) : rungsSide c w a i ≤ fanLightGap c w Z i := by
  have p : ∀ a, 0 < rungsSide c w a i := fun a => hw _ _ (H.side a hi)
  have h1 : (1 : ℝ) ≤ longRungsUse c Z (some a, i) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  have h2 := le_mul_of_one_le_left (p a).le h1
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (longRungsUse c Z (some false, i))) (p false).le
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (longRungsUse c Z (some true, i))) (p true).le
  unfold fanLightGap
  cases a <;> linarith

/-- **At an inner column** a tour crosses the rung, twice if the short side does not change there; or it uses a long link next to the column. -/
theorem fanLight_inner (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hw : ChordsOk G B lo θ w) (hy : y ≤ K) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j) (hZ : ModesTour G B (c b x) (c b' y) Z)
    {i : ℕ} (h1 : x ≤ i) (h2 : i + 1 < y) : (if f i = f (i + 1) then 2 else 1) ≤ longRungsUse c Z (none, i + 1) ∨ D ≤ fanLightNear c w Z (i + 1) := by
  have w0 := fanLight_pos hlo hw
  obtain ⟨n1, n2⟩ := fanLight_nonneg H w0 Z
  have m1 := n1 (i + 1) (by omega)
  have m2 := n2 i (by omega)
  have m3 := n2 (i + 1) (by omega)
  unfold fanLightNear
  rw [Nat.add_sub_cancel]
  by_cases u1 : longRungsUse c Z (some (!f i), i) = 0
  swap
  · have := fanLight_gap_ge H w0 (by omega) u1
    have := (hw _ _ (H.side (!f i) (show i < K by omega))).1
    have := hl i h1 (by omega)
    simp only [rungsSide] at *
    right; linarith
  by_cases u2 : longRungsUse c Z (some (!f (i + 1)), i + 1) = 0
  swap
  · have := fanLight_gap_ge H w0 (by omega) u2
    have := (hw _ _ (H.side (!f (i + 1)) (show i + 1 < K by omega))).1
    have := hl (i + 1) (by omega) h2
    simp only [rungsSide] at *
    right; linarith
  left
  split_ifs with hf
  · obtain ⟨a1, a2⟩ := fanShared_node H (by omega) hy hZ (!f i) (j := i) (by omega) (by omega) (by omega)
    rw [← hf] at u2
    omega
  · have a1 := fanShared_change H (j := i) hy hZ (f i) (by omega) h2
    have e1 : (!f (i + 1)) = f i := by revert hf; cases f i <;> cases f (i + 1) <;> simp
    rw [e1] at u2
    omega

/-- **At a heavy rung** a tour pays at least `D`. -/
theorem fanLight_inner_heavy (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hw : ChordsOk G B lo θ w) (hy : y ≤ K) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j) (hZ : ModesTour G B (c b x) (c b' y) Z)
    {j : ℕ} (h1 : x < j) (h2 : j < y) (hr : D ≤ rungsRung c lo j) : D ≤ fanLightNear c w Z j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rcases fanLight_inner H hlo hw hy hl hZ (by omega : x ≤ i) h2 with h | h
  · have w0 := fanLight_pos hlo hw
    obtain ⟨-, n2⟩ := fanLight_nonneg H w0 Z
    have m2 := n2 i (by omega)
    have m3 := n2 (i + 1) (by omega)
    have h3 : (1 : ℝ) ≤ longRungsUse c Z (none, i + 1) := by
      have : 1 ≤ longRungsUse c Z (none, i + 1) := le_trans (by split_ifs <;> omega) h
      exact_mod_cast this
    have h4 : rungsRung c lo (i + 1) ≤ rungsRung c w (i + 1) := (hw _ _ (H.rung false (show i + 1 ≤ K by omega))).1
    have h5 := le_mul_of_one_le_left (show 0 ≤ rungsRung c w (i + 1) from (w0 _ _ (H.rung false (show i + 1 ≤ K by omega))).le) h3
    unfold fanLightNear fanLightRung
    rw [Nat.add_sub_cancel]
    linarith
  · exact h

omit [DecidableEq V] in
/-- **Both nodes of a column** are visited for one passage of the rung, or for two if the walk goes on from the same side. -/
theorem fanLight_serve (H : RungsLadder G B K c) {j : ℕ} (hj : j ≤ K) (a a' : Bool) : ∃ T, LooksWay G B (c a j) (c a' j) T ∧ (∀ d, c d j ∈ T) ∧ ∀ w, walkWeight w T = (if a = a' then 2 else 1) * rungsRung c w j := by
  by_cases h : a = a'
  · subst h
    obtain ⟨T, t1, t2, t3⟩ := longRungs_glue (rungs_pair (H.rung a hj)) (rungs_pair (looks_symm (H.rung a hj)))
    refine ⟨T, t1, fun d => (t3 _).2 (Or.inl ?_), fun w => ?_⟩
    · cases a <;> cases d <;> simp
    · rw [t2, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c (!a) j), rungs_rung w, ite_eq_left rfl]; ring
  · obtain rfl : a' = !a := by revert h; cases a <;> cases a' <;> simp
    refine ⟨_, rungs_pair (H.rung a hj), fun d => ?_, fun w => ?_⟩
    · cases a <;> cases d <;> simp
    · rw [rungs_pair_weight, rungs_rung w, ite_eq_right h, one_mul]

/-- **The plan of #7733 on the columns `p, …, k`**, against a tour of the whole ladder. -/
theorem fanLight_piece [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {M : ℕ} (hM : 1 ≤ M) (hD : 0 < D) (d : FanLightSizes c lo f x y D M) (hxy : x ≤ y) (hy : y ≤ K)
    {i j k : ℕ} (hpi : p ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ K) (hxi : x ≤ i) (hjy : j ≤ y) (hr : ∀ m, i < m → m < j → D ≤ rungsRung c lo m) {τ τ' a a' : Bool}
    (e1 : fanLightPos c p k τ τ' b x = c a i) (e2 : fanLightPos c p k τ τ' b' y = c a' j) : ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B (c a i) (c a' j) (W w)) ∧ (∀ w a m, p ≤ m → m ≤ k → c a m ∈ W w) ∧
      ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c b x) (c b' y) Z → (∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight w Z ≤ walkWeight w Q) → walkWeight w (W w) ≤ (θ - 1 / 10 ^ (1218 * (256 * M) + 3700)) *
        (fanLightPay c w Z k - fanLightPay c w Z p + fanLightRung c w Z p + (if 0 < p then (longRungsUse c Z (some (!τ), p - 1) : ℝ) * rungsRung c w p else 0) + (if k < K then (longRungsUse c Z (some (!τ'), k) : ℝ) * rungsRung c w k else 0)) := by
  have hpk : p ≤ k := by omega
  have sub : fanGateBlock c p (k - p) ⊆ B := fanGate_sub H (by omega)
  have lift : ∀ {a b}, BranchLink G (fanGateBlock c p (k - p)) a b → BranchLink G B a b := fun h => ⟨h.1, sub h.2.1, sub h.2.2⟩
  have m1 : min (i - p) (j - p) = i - p := min_eq_left (by omega)
  have m2 : max (i - p) (j - p) = j - p := max_eq_right (by omega)
  have ev : FanSharedEven (fun a m => c a (p + m)) lo (fun m => f (p + m)) (i - p) (j - p) D M := by
    refine ⟨fun m a1 a2 => ?_, fun m a1 a2 => ?_, fun m a1 a2 => ?_, fun m a1 a2 => ?_⟩ <;> rw [m1] at a1 <;> rw [m2] at a2
    · exact d.short (p + m) (by omega) (by omega)
    · exact d.long (p + m) (by omega) (by omega)
    · exact hr (p + m) (by omega) (by omega)
    · exact d.rung_le (p + m) (by omega) (by omega)
  obtain ⟨W, w1, w2, w3⟩ := fanShared_plan (fanGate_block H (show p + (k - p) ≤ K by omega)) h1 h2 (fun a b h => hlo a b (lift h)) hM (x := i - p) (y := j - p) (by omega) (by omega) hD ev a a'
  simp only [Nat.add_sub_cancel' hpi, Nat.add_sub_cancel' (hpi.trans hij)] at w2 w3
  refine ⟨W, w1, fun w => fanGate_lift sub (looks_way (w2 w)), fun w a m a1 a2 => ((w2 w).mem _).2 (fanGate_mem.2 ⟨a, m - p, by omega, by rw [Nat.add_sub_cancel' a1]⟩), fun w hw Z hZ hmin => ?_⟩
  obtain ⟨Z', z1, z2⟩ := fanLight_fold H (fanLight_pos hlo hw) hpk hk (hxy.trans hy) hy hZ τ τ'
  rw [e1, e2] at z1
  have g1 : (1 : ℝ) / 10 ^ (1218 * (256 * M) + 3700) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  exact (w3 w (fun a b h => hw a b (lift h)) Z' z1).trans (mul_le_mul_of_nonneg_left z2 (sub_nonneg.2 (g1.trans (by linarith only [h1]))))

/-- A light rung costs little: `u ≤ 2` passages at the true price. -/
theorem fanLight_small {u r ρ W : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2) (hr0 : 0 ≤ r) (h1 : ρ ≤ 2 * r) (h2 : r ≤ W) : u * ρ ≤ 4 * W := by
  have a1 := mul_le_mul_of_nonneg_left h1 hu0
  have a2 := mul_le_mul_of_nonneg_right hu (show 0 ≤ 2 * r by linarith)
  linarith

omit [DecidableEq V] in
/-- **A light rung** costs at most `δ D`, or is in the window. -/
theorem fanLight_win (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (hδ : 0 ≤ δ * D) {j : ℕ} (hj : x < j) (h : rungsRung c lo j < D) : rungsRung c lo j ≤ δ * D + fanLightWin c lo x δ D j := by
  unfold fanLightWin
  by_cases h1 : δ * D < rungsRung c lo j
  · rw [ite_eq_left ⟨hj, h1, h⟩]; linarith
  · rw [ite_eq_right fun h' => h1 h'.2.1]; linarith

end Steps

section Walk

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ δ D : ℝ} {M : ℕ} {Z : List V} {f : ℕ → Bool} {x y p q m : ℕ} {b b' : Bool}

/-- The ratio of the plan of #7733. -/
noncomputable def fanLightBase (θ : ℝ) (M : ℕ) : ℝ := θ - 1 / 10 ^ (1218 * (256 * M) + 3700)

/-- What is given from here on: a ladder, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, the class between the columns `x < y`, and `δ > 0`. -/
structure FanLightRun (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ δ D : ℝ) (M : ℕ) (f : ℕ → Bool) (x y : ℕ) : Prop where
  ladder : RungsLadder G B K c
  low : 5 / 3 ≤ θ
  high : θ ≤ 2
  pos : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)
  one : 1 ≤ M
  size : 0 < D
  sizes : FanLightSizes c lo f x y D M
  lt : x < y
  col : y ≤ K
  part : 0 < δ

omit [Fintype V] [DecidableEq V] in
/-- The ratio lies between `1` and `2`. -/
theorem fanLight_base (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (M : ℕ) : 1 ≤ fanLightBase θ M ∧ fanLightBase θ M ≤ 2 := by
  have g1 : (1 : ℝ) / 10 ^ (1218 * (256 * M) + 3700) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have g0 : (0 : ℝ) < 1 / 10 ^ (1218 * (256 * M) + 3700) := by positivity
  unfold fanLightBase
  generalize (1 : ℝ) / 10 ^ (1218 * (256 * M) + 3700) = γ at g0 g1 ⊢
  constructor <;> linarith

omit [Fintype V] [DecidableEq V] in
/-- The window is not negative. -/
theorem fanLight_win_nonneg (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (hδ : 0 ≤ δ * D) (j : ℕ) : 0 ≤ fanLightWin c lo x δ D j := by
  unfold fanLightWin
  split_ifs with h
  · linarith [h.2.1]
  · exact le_rfl

omit [Fintype V] in
/-- The parts of the loss are not negative. -/
theorem fanLight_loss (R : FanLightRun G B K c lo θ δ D M f x y) (hw : ChordsOk G B lo θ w) (Z : List V) {j : ℕ} (hj : j < y) (hj0 : 0 < j) : 0 ≤ fanLightNear c w Z j ∧ δ * fanLightNear c w Z j + fanLightWin c lo x δ D j + fanLightWin c lo x δ D (j - 1) = fanLightLoss c lo x δ D w Z j ∧ 0 ≤ fanLightLoss c lo x δ D w Z j := by
  obtain ⟨n1, n2⟩ := fanLight_nonneg R.ladder (fanLight_pos R.pos hw) Z
  have hy := R.col
  have d0 : 0 ≤ δ * D := (mul_pos R.part R.size).le
  have h0 : 0 ≤ fanLightNear c w Z j := add_nonneg (add_nonneg (n2 _ (by omega)) (n1 _ (by omega))) (n2 _ (by omega))
  exact ⟨h0, rfl, add_nonneg (add_nonneg (mul_nonneg R.part.le h0) (fanLight_win_nonneg c lo d0 _)) (fanLight_win_nonneg c lo d0 _)⟩

omit [Fintype V] in
/-- **The loss grows**, by the loss at the new columns and the short links on the way. -/
theorem fanLight_err_step (R : FanLightRun G B K c lo θ δ D M f x y) (hw : ChordsOk G B lo θ w) (Z : List V) (hx : x ≤ p) (hpq : p < q) (hq : q < y) :
    fanLightErr c lo f x δ D w Z p + 64 * (fanLightLoss c lo x δ D w Z (p + 1) + if p + 1 < q then fanLightLoss c lo x δ D w Z q else 0) + 2 * rungsSide c lo (f p) p ≤ fanLightErr c lo f x δ D w Z q := by
  have hy := R.col
  have L0 : ∀ j ∈ Finset.Ico (p + 1) (q + 1), 0 ≤ fanLightLoss c lo x δ D w Z j := fun j hj => by
    have := Finset.mem_Ico.1 hj
    exact (fanLight_loss R hw Z (by omega) (by omega)).2.2
  have S0 : ∀ j ∈ Finset.Ico p q, 0 ≤ rungsSide c lo (f j) j := fun j hj => (R.pos _ _ (R.ladder.side _ (by have := Finset.mem_Ico.1 hj; omega))).le
  have a1 := Finset.sum_Ico_consecutive (fun j => fanLightLoss c lo x δ D w Z j) (show x + 1 ≤ p + 1 by omega) (show p + 1 ≤ q + 1 by omega)
  have a2 := Finset.sum_Ico_consecutive (fun j => rungsSide c lo (f j) j) hx hpq.le
  have a3 := Finset.single_le_sum S0 (Finset.mem_Ico.2 ⟨le_rfl, hpq⟩)
  have a4 : fanLightLoss c lo x δ D w Z (p + 1) + (if p + 1 < q then fanLightLoss c lo x δ D w Z q else 0) ≤ ∑ j ∈ Finset.Ico (p + 1) (q + 1), fanLightLoss c lo x δ D w Z j := by
    split_ifs with h
    · have hs : ({p + 1, q} : Finset ℕ) ⊆ Finset.Ico (p + 1) (q + 1) := fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_Ico]; omega
      have := Finset.sum_le_sum_of_subset_of_nonneg hs fun j hj _ => L0 j hj
      rwa [Finset.sum_pair (by omega)] at this
    · rw [add_zero]
      exact Finset.single_le_sum L0 (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  unfold fanLightErr
  rw [← a1, ← a2]
  linarith

omit [Fintype V] [DecidableEq V] in
/-- **Passages of a light rung**: at most two, at the true price. -/
theorem fanLight_pass (R : FanLightRun G B K c lo θ δ D M f x y) (hw : ChordsOk G B lo θ w) (h1 : x < p) (h2 : p < y) (hp : rungsRung c lo p < D) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2) : u * rungsRung c w p ≤ 4 * (δ * D + fanLightWin c lo x δ D p) := by
  have hy := R.col
  have hr := R.ladder.rung false (show p ≤ K by omega)
  have r0 : 0 < rungsRung c lo p := R.pos _ _ hr
  have r1 : rungsRung c w p ≤ θ * rungsRung c lo p := (hw _ _ hr).2
  exact fanLight_small hu0 hu r0.le (r1.trans (mul_le_mul_of_nonneg_right R.high r0.le)) (fanLight_win c lo (mul_pos R.part R.size).le h1 hp)

/-- The bound for a walk that is done with the columns up to `m`. -/
noncomputable def fanLightCost (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (M : ℕ) (f : ℕ → Bool) (x : ℕ) (δ D : ℝ) (m : ℕ) (w : Sym2 V → ℝ) (Z : List V) : ℝ :=
  fanLightBase θ M * fanLightPay c w Z m + fanLightErr c lo f x δ D w Z m

/-- **The first part**: up to the first light column `p`. -/
theorem fanLight_first (R : FanLightRun G B K c lo θ δ D M f x y) (h1 : x < p) (h2 : p < y) (hp : rungsRung c lo p < D) (hr : ∀ j, x < j → j < p → D ≤ rungsRung c lo j) :
    FanLightSt G B c lo θ (c b x) (c b' y) (c (f p) p) p (fanLightCost c lo θ M f x δ D p) := by
  have hy := R.col
  obtain ⟨W, w1, w2, w3, w4⟩ := fanLight_piece R.ladder R.low R.high R.pos R.one R.size R.sizes R.lt.le R.col (p := 0) (i := x) (j := p) (k := p) (τ := false) (τ' := f p) (a := b) (a' := f p) (b := b) (b' := b')
    (Nat.zero_le _) h1.le le_rfl (by omega) le_rfl h2.le hr (by unfold fanLightPos; rw [ite_eq_right (by omega), ite_eq_right (by omega)]) (by unfold fanLightPos; rw [ite_eq_right (by omega), ite_eq_left h2])
  refine ⟨W, w1, w2, fun w a j hj => w3 w a j (Nat.zero_le _) hj, fun w hw Z hZ hmin => (w4 w hw Z hZ hmin).trans ?_⟩
  obtain ⟨b1, b2⟩ := fanLight_base R.low R.high M
  rw [ite_eq_right (lt_irrefl 0), ite_eq_left (show p < K by omega), fanLight_pay_zero]
  change fanLightBase θ M * _ ≤ _
  unfold fanLightCost
  obtain ⟨l1, l2, l3⟩ := fanLight_loss R hw Z h2 (by omega)
  have d0 : 0 ≤ δ * D := (mul_pos R.part R.size).le
  have k1 := fanLight_win_nonneg (x := x) c lo d0 p
  have k2 := fanLight_win_nonneg (x := x) c lo d0 (p - 1)
  have e1 : 64 * fanLightLoss c lo x δ D w Z p ≤ fanLightErr c lo f x δ D w Z p := by
    have s1 : fanLightLoss c lo x δ D w Z p ≤ ∑ j ∈ Finset.Ico (x + 1) (p + 1), fanLightLoss c lo x δ D w Z j := Finset.single_le_sum (fun j hj => by
      have := Finset.mem_Ico.1 hj
      exact (fanLight_loss R hw Z (by omega) (by omega)).2.2) (Finset.mem_Ico.2 ⟨h1, Nat.lt_succ_self p⟩)
    have s2 : 0 ≤ ∑ j ∈ Finset.Ico x p, rungsSide c lo (f j) j := Finset.sum_nonneg fun j hj => (R.pos _ _ (R.ladder.side _ (by have := Finset.mem_Ico.1 hj; omega))).le
    unfold fanLightErr; linarith
  have key : (longRungsUse c Z (some (!f p), p) : ℝ) * rungsRung c w p ≤ 4 * (δ * fanLightNear c w Z p + fanLightWin c lo x δ D p) := by
    by_cases h : longRungsUse c Z (some (!f p), p) = 0
    · rw [h, Nat.cast_zero, zero_mul]; linarith [mul_nonneg R.part.le l1]
    · have a1 := fanLight_pass R hw h1 h2 hp (Nat.cast_nonneg _) (fanLight_twice (fanLight_pos R.pos hw) hZ hmin (R.ladder.side (!f p) (show p < K by omega)))
      have w0 := fanLight_pos R.pos hw
      have a2 := fanLight_gap_ge R.ladder w0 (by omega) h
      have a3 : rungsSide c lo (!f p) p ≤ rungsSide c w (!f p) p := (hw _ _ (R.ladder.side (!f p) (show p < K by omega))).1
      have a4 := (R.sizes.long p h1.le h2).1
      obtain ⟨n1, n2⟩ := fanLight_nonneg R.ladder w0 Z
      have a5 : D ≤ fanLightNear c w Z p := by
        have := n1 p (by omega); have := n2 (p - 1) (by omega)
        unfold fanLightNear; linarith
      have a6 := mul_le_mul_of_nonneg_left a5 R.part.le
      exact a1.trans (by linarith)
  have k3 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ fanLightBase θ M)
  have k4 := mul_le_mul_of_nonneg_right b2 (show 0 ≤ 4 * (δ * fanLightNear c w Z p + fanLightWin c lo x δ D p) by linarith [mul_nonneg R.part.le l1])
  have e2 : ∀ P R₀ T : ℝ, fanLightBase θ M * (P - R₀ + R₀ + 0 + T) = fanLightBase θ M * P + fanLightBase θ M * T := fun P R₀ T => by ring
  rw [e2]
  linarith [mul_nonneg R.part.le l1]

omit [Fintype V] in
/-- **One light column more.** -/
theorem fanLight_light (R : FanLightRun G B K c lo θ δ D M f x y) (h1 : x < p) (h2 : p + 1 < y) (hp : rungsRung c lo (p + 1) < D) (h : FanLightSt G B c lo θ (c b x) (c b' y) (c (f p) p) p (fanLightCost c lo θ M f x δ D p)) :
    FanLightSt G B c lo θ (c b x) (c b' y) (c (f (p + 1)) (p + 1)) (p + 1) (fanLightCost c lo θ M f x δ D (p + 1)) := by
  have hy := R.col
  have hs := R.ladder.side (f p) (show p < K by omega)
  obtain ⟨T, t1, t2, t3⟩ := fanLight_serve R.ladder (show p + 1 ≤ K by omega) (f p) (f (p + 1))
  obtain ⟨N, n1, n2, n3⟩ := longRungs_glue (rungs_pair hs) t1
  refine h.then (C₁ := fun w _ => walkWeight w N) ⟨fun _ => N, modes_online_const N, fun _ => n1, fun w a j j1 j2 => ?_, fun w _ Z _ _ => le_rfl⟩ fun w hw Z hZ hmin => ?_
  · obtain rfl : j = p + 1 := by omega
    exact (n3 _).2 (Or.inr (t2 a))
  obtain ⟨b1, b2⟩ := fanLight_base R.low R.high M
  have w0 := fanLight_pos R.pos hw
  obtain ⟨m1, m2⟩ := fanLight_nonneg R.ladder w0 Z
  have g0 := m2 p (by omega)
  have g1 := m1 (p + 1) (by omega)
  have st := fanLight_err_step R hw Z h1.le (Nat.lt_succ_self p) h2
  rw [ite_eq_right (lt_irrefl _), add_zero] at st
  obtain ⟨l1, l2, l3⟩ := fanLight_loss R hw Z h2 (by omega)
  have d0 : 0 ≤ δ * D := (mul_pos R.part R.size).le
  have k1 := fanLight_win_nonneg (x := x) c lo d0 (p + 1)
  have k2 := fanLight_win_nonneg (x := x) c lo d0 (p + 1 - 1)
  have s0 : 0 < rungsSide c lo (f p) p := R.pos _ _ hs
  have s1 : walkWeight w [c (f p) p, c (f p) (p + 1)] ≤ 2 * rungsSide c lo (f p) p := by
    rw [rungs_pair_weight]
    exact (hw _ _ hs).2.trans (mul_le_mul_of_nonneg_right R.high s0.le)
  have r0 : 0 < rungsRung c w (p + 1) := w0 _ _ (R.ladder.rung false (by omega))
  have key : (if f p = f (p + 1) then 2 else 1 : ℝ) * rungsRung c w (p + 1) ≤ fanLightRung c w Z (p + 1) + 4 * (δ * fanLightNear c w Z (p + 1) + fanLightWin c lo x δ D (p + 1)) := by
    rcases fanLight_inner R.ladder R.pos hw hy (fun j j1 j2 => (R.sizes.long j j1 j2).1) hZ h1.le h2 with h | h
    · have : (if f p = f (p + 1) then 2 else 1 : ℝ) ≤ longRungsUse c Z (none, p + 1) := by
        have h' : (((if f p = f (p + 1) then 2 else 1 : ℕ)) : ℝ) ≤ longRungsUse c Z (none, p + 1) := by exact_mod_cast h
        refine le_trans (le_of_eq ?_) h'
        split_ifs <;> simp
      have := mul_le_mul_of_nonneg_right this r0.le
      unfold fanLightRung
      linarith [mul_nonneg R.part.le l1]
    · have a1 := fanLight_pass R hw (by omega) h2 hp (u := if f p = f (p + 1) then 2 else 1) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      have a6 := mul_le_mul_of_nonneg_left h R.part.le
      linarith
  have g2 := mul_le_mul_of_nonneg_right b1 (add_nonneg g1 g0)
  unfold fanLightCost
  rw [n2, t3, fanLight_pay_succ]
  have e2 : ∀ P R₀ T : ℝ, fanLightBase θ M * (P + R₀ + T) = fanLightBase θ M * P + fanLightBase θ M * (R₀ + T) := fun P R₀ T => by ring
  rw [e2]
  linarith [mul_nonneg R.part.le l1]

/-- **One stretch of heavy rungs**, from the light column `p` to the next light column `q`. -/
theorem fanLight_heavy (R : FanLightRun G B K c lo θ δ D M f x y) (h1 : x < p) (hpq : p + 1 < q) (h2 : q < y) (hp : rungsRung c lo p < D) (hq : rungsRung c lo q < D) (hr : ∀ j, p < j → j < q → D ≤ rungsRung c lo j)
    (h : FanLightSt G B c lo θ (c b x) (c b' y) (c (f p) p) p (fanLightCost c lo θ M f x δ D p)) : FanLightSt G B c lo θ (c b x) (c b' y) (c (f q) q) q (fanLightCost c lo θ M f x δ D q) := by
  have hy := R.col
  obtain ⟨W, w1, w2, w3, w4⟩ := fanLight_piece R.ladder R.low R.high R.pos R.one R.size R.sizes R.lt.le R.col (p := p) (i := p) (j := q) (k := q) (τ := f p) (τ' := f q) (a := f p) (a' := f q) (b := b) (b' := b')
    le_rfl (by omega) le_rfl (by omega) h1.le h2.le hr (by unfold fanLightPos; rw [ite_eq_left h1]) (by unfold fanLightPos; rw [ite_eq_right (by omega), ite_eq_left h2])
  refine h.then ⟨W, w1, w2, fun w a j j1 j2 => w3 w a j j1.le j2, w4⟩ fun w hw Z hZ hmin => ?_
  obtain ⟨b1, b2⟩ := fanLight_base R.low R.high M
  have w0 := fanLight_pos R.pos hw
  have two : ∀ {u v}, BranchLink G B u v → (modesUse s(u, v) Z : ℝ) ≤ 2 := fun h => fanLight_twice w0 hZ hmin h
  have st := fanLight_err_step R hw Z h1.le (show p < q by omega) h2
  rw [ite_eq_left hpq] at st
  obtain ⟨l1, l2, l3⟩ := fanLight_loss R hw Z (show p + 1 < y by omega) (by omega)
  obtain ⟨l4, l5, l6⟩ := fanLight_loss R hw Z h2 (by omega)
  have d0 : 0 ≤ δ * D := (mul_pos R.part R.size).le
  have k := fun j => fanLight_win_nonneg (x := x) c lo d0 j
  have k1 := k p; have k2 := k q; have k3 := k (p + 1); have k4 := k (q - 1)
  rw [Nat.add_sub_cancel] at l2
  have a1 := fanLight_pass R hw h1 (by omega) hp (Nat.cast_nonneg _) (two (R.ladder.rung false (show p ≤ K by omega)))
  have a2 := fanLight_pass R hw h1 (by omega) hp (Nat.cast_nonneg _) (two (R.ladder.side (!f p) (show p - 1 < K by omega)))
  have a3 := fanLight_pass R hw (by omega) h2 hq (Nat.cast_nonneg _) (two (R.ladder.side (!f q) (show q < K by omega)))
  have a5 := fanLight_inner_heavy R.ladder R.pos hw hy (fun j j1 j2 => (R.sizes.long j j1 j2).1) hZ (show x < p + 1 by omega) (by omega) (hr (p + 1) (by omega) hpq)
  have a6 := mul_le_mul_of_nonneg_left a5 R.part.le
  have a7 := mul_nonneg R.part.le l4
  have s0 : 0 < rungsSide c lo (f p) p := R.pos _ _ (R.ladder.side _ (by omega))
  rw [ite_eq_left (show 0 < p by omega), ite_eq_left (show q < K by omega)]
  change fanLightCost c lo θ M f x δ D p w Z + fanLightBase θ M * _ ≤ _
  have a4 : fanLightRung c w Z p + (longRungsUse c Z (some (!f p), p - 1) : ℝ) * rungsRung c w p + (longRungsUse c Z (some (!f q), q) : ℝ) * rungsRung c w q ≤ 12 * (δ * D) + 8 * fanLightWin c lo x δ D p + 4 * fanLightWin c lo x δ D q := by
    have : fanLightRung c w Z p ≤ 4 * (δ * D + fanLightWin c lo x δ D p) := a1
    simp only [longRungsUse, oppositeEdge, oppositeTail, oppositeHead] at *
    linarith
  have k5 := mul_le_mul_of_nonneg_left a4 (by linarith : 0 ≤ fanLightBase θ M)
  have k6 := mul_le_mul_of_nonneg_right b2 (show 0 ≤ 12 * (δ * D) + 8 * fanLightWin c lo x δ D p + 4 * fanLightWin c lo x δ D q by linarith)
  unfold fanLightCost
  have e2 : ∀ P Q R₀ T T' : ℝ, fanLightBase θ M * (Q - P + R₀ + T + T') = fanLightBase θ M * Q - fanLightBase θ M * P + fanLightBase θ M * (R₀ + T + T') := fun P Q R₀ T T' => by ring
  rw [e2]
  linarith

/-- **Every light column is reached.** -/
theorem fanLight_reach (R : FanLightRun G B K c lo θ δ D M f x y) (b b' : Bool) : ∀ p, x < p → p < y → rungsRung c lo p < D → FanLightSt G B c lo θ (c b x) (c b' y) (c (f p) p) p (fanLightCost c lo θ M f x δ D p) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro h1 h2 hp
    by_cases h : ∃ q, x < q ∧ q < p ∧ rungsRung c lo q < D
    · -- the last light column before `p`
      obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image ((Finset.Ico (x + 1) p).filter fun q => rungsRung c lo q < D) id (by
        obtain ⟨q, q1, q2, q3⟩ := h
        exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨q1, q2⟩, q3⟩⟩)
      obtain ⟨q1, q3⟩ := Finset.mem_filter.1 hq
      have q1 := Finset.mem_Ico.1 q1
      have hr : ∀ j, q < j → j < p → D ≤ rungsRung c lo j := fun j j1 j2 => by
        by_contra hc
        have := hmax j (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, j2⟩, not_le.1 hc⟩)
        simp only [id] at this; omega
      have s := ih q q1.2 q1.1 (by omega) q3
      by_cases hqp : q + 1 = p
      · subst hqp; exact fanLight_light R q1.1 h2 hp s
      · exact fanLight_heavy R q1.1 (by omega) h2 q3 hp hr s
    · exact fanLight_first R h1 h2 hp fun j j1 j2 => not_lt.1 fun hc => h ⟨j, j1, j2, hc⟩

end Walk

/-! ## The plan -/

section Plan

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ δ D : ℝ} {M : ℕ} {Z : List V} {f : ℕ → Bool} {x y p : ℕ} {b b' : Bool}

/-- **The bound for the whole walk.** -/
noncomputable def fanLightWhole (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (M : ℕ) (f : ℕ → Bool) (x y : ℕ) (δ D : ℝ) (w : Sym2 V → ℝ) (Z : List V) : ℝ :=
  fanLightBase θ M * walkWeight w Z + 64 * ∑ j ∈ Finset.Ico (x + 1) y, fanLightLoss c lo x δ D w Z j + 2 * ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j + 16 * (δ * ∑ j ∈ Finset.Ico (x + 1) y, fanLightNear c w Z j + ∑ j ∈ Finset.Ico (x + 1) y, fanLightWin c lo x δ D j)

omit [Fintype V] in
/-- The loss up to a column before `y`. -/
theorem fanLight_err_le (R : FanLightRun G B K c lo θ δ D M f x y) (hw : ChordsOk G B lo θ w) (Z : List V) (hp : p < y) :
    fanLightErr c lo f x δ D w Z p ≤ 64 * ∑ j ∈ Finset.Ico (x + 1) y, fanLightLoss c lo x δ D w Z j + 2 * ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j := by
  have hy := R.col
  have a1 : ∑ j ∈ Finset.Ico (x + 1) (p + 1), fanLightLoss c lo x δ D w Z j ≤ ∑ j ∈ Finset.Ico (x + 1) y, fanLightLoss c lo x δ D w Z j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega)) fun j hj _ => (fanLight_loss R hw Z (Finset.mem_Ico.1 hj).2 (by have := Finset.mem_Ico.1 hj; omega)).2.2
  have a2 : ∑ j ∈ Finset.Ico x p, rungsSide c lo (f j) j ≤ ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hp.le) fun j hj _ => (R.pos _ _ (R.ladder.side _ (by have := Finset.mem_Ico.1 hj; omega))).le
  unfold fanLightErr; linarith

/-- **The whole walk**, if some rung strictly between the ends is light, and there are at least two columns between them. -/
theorem fanLight_walk (R : FanLightRun G B K c lo θ δ D M f x y) (b b' : Bool) (h3 : x + 3 ≤ y) (hz : ∃ z, x < z ∧ z < y ∧ rungsRung c lo z < D) : FanLightSt G B c lo θ (c b x) (c b' y) (c b' y) K (fanLightWhole c lo θ M f x y δ D) := by
  have hy := R.col
  obtain ⟨g1, g2⟩ := fanLight_base R.low R.high M
  have d0 : 0 ≤ δ * D := (mul_pos R.part R.size).le
  have kw := fun j => fanLight_win_nonneg (x := x) c lo d0 j
  -- the parts of the bound
  have near0 : ∀ {w}, ChordsOk G B lo θ w → ∀ Z, ∀ j ∈ Finset.Ico (x + 1) y, 0 ≤ fanLightNear c w Z j := fun hw Z j hj => (fanLight_loss R hw Z (Finset.mem_Ico.1 hj).2 (by have := Finset.mem_Ico.1 hj; omega)).1
  have win1 : ∀ {j}, x < j → j < y → fanLightWin c lo x δ D j ≤ ∑ j ∈ Finset.Ico (x + 1) y, fanLightWin c lo x δ D j := fun h1 h2 => Finset.single_le_sum (fun j _ => kw j) (Finset.mem_Ico.2 ⟨h1, h2⟩)
  by_cases hh : ∃ h, x < h ∧ h < y ∧ D ≤ rungsRung c lo h
  · -- a heavy rung: the last part starts at the last light column
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image ((Finset.Ico (x + 1) y).filter fun q => rungsRung c lo q < D) id (by
      obtain ⟨q, q1, q2, q3⟩ := hz
      exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨q1, q2⟩, q3⟩⟩)
    obtain ⟨p1, p3⟩ := Finset.mem_filter.1 hp
    have p1 := Finset.mem_Ico.1 p1
    have hr : ∀ j, p < j → j < y → D ≤ rungsRung c lo j := fun j j1 j2 => by
      by_contra hc
      have := hmax j (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, j2⟩, not_le.1 hc⟩)
      simp only [id] at this; omega
    obtain ⟨W, w1, w2, w3, w4⟩ := fanLight_piece R.ladder R.low R.high R.pos R.one R.size R.sizes R.lt.le R.col (p := p) (i := p) (j := y) (k := K) (τ := f p) (τ' := false) (a := f p) (a' := b') (b := b) (b' := b')
      le_rfl p1.2.le hy le_rfl (by omega) le_rfl hr (by unfold fanLightPos; rw [ite_eq_left (by omega)]) (by unfold fanLightPos; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    refine (fanLight_reach R b b' p p1.1 p1.2 p3).then ⟨W, w1, w2, fun w a j j1 j2 => w3 w a j j1.le j2, w4⟩ fun w hw Z hZ hmin => ?_
    have w0 := fanLight_pos R.pos hw
    have two : ∀ {u v}, BranchLink G B u v → (modesUse s(u, v) Z : ℝ) ≤ 2 := fun h => fanLight_twice w0 hZ hmin h
    have a1 : fanLightRung c w Z p ≤ 4 * (δ * D + fanLightWin c lo x δ D p) := fanLight_pass R hw p1.1 p1.2 p3 (Nat.cast_nonneg _) (two (R.ladder.rung false (show p ≤ K by omega)))
    have a2 : (longRungsUse c Z (some (!f p), p - 1) : ℝ) * rungsRung c w p ≤ 4 * (δ * D + fanLightWin c lo x δ D p) := fanLight_pass R hw p1.1 p1.2 p3 (Nat.cast_nonneg _) (two (R.ladder.side (!f p) (show p - 1 < K by omega)))
    obtain ⟨h, h1, h2, h4⟩ := hh
    have a3 := fanLight_inner_heavy R.ladder R.pos hw hy (fun j j1 j2 => (R.sizes.long j j1 j2).1) hZ h1 h2 h4
    have a4 := Finset.single_le_sum (near0 hw Z) (Finset.mem_Ico.2 ⟨h1, h2⟩)
    have a5 := mul_le_mul_of_nonneg_left (a3.trans a4) R.part.le
    have a6 := win1 p1.1 p1.2
    have a7 := fanLight_err_le R hw Z p1.2
    have k1 := kw p
    rw [ite_eq_left (show 0 < p by omega), ite_eq_right (lt_irrefl K), fanLight_pay_all R.ladder hZ]
    change fanLightCost c lo θ M f x δ D p w Z + fanLightBase θ M * _ ≤ _
    have k5 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by linarith : 0 ≤ fanLightBase θ M)
    have k6 := mul_le_mul_of_nonneg_right g2 (show 0 ≤ 4 * (δ * D + fanLightWin c lo x δ D p) + 4 * (δ * D + fanLightWin c lo x δ D p) by linarith)
    unfold fanLightCost fanLightWhole
    have e2 : ∀ P Q R₀ T : ℝ, fanLightBase θ M * (Q - P + R₀ + T + 0) = fanLightBase θ M * Q - fanLightBase θ M * P + fanLightBase θ M * (R₀ + T) := fun P Q R₀ T => by ring
    rw [e2]
    linarith
  · -- only light rungs: the last part starts one column before `y`, and its rung is paid there
    have hl : ∀ j, x < j → j < y → rungsRung c lo j < D := fun j j1 j2 => not_le.1 fun hc => hh ⟨j, j1, j2, hc⟩
    obtain ⟨q, hq⟩ : ∃ q, y = q + 2 := ⟨y - 2, by omega⟩
    have hs := R.ladder.side (f q) (show q < K by omega)
    obtain ⟨W, w1, w2, w3, w4⟩ := fanLight_piece R.ladder R.low R.high R.pos R.one R.size R.sizes R.lt.le R.col (p := q + 1) (i := q + 1) (j := y) (k := K) (τ := f q) (τ' := false) (a := f q) (a' := b') (b := b) (b' := b')
      le_rfl (by omega) hy le_rfl (by omega) le_rfl (fun m m1 m2 => by omega) (by unfold fanLightPos; rw [ite_eq_left (by omega)]) (by unfold fanLightPos; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have s := fanLight_reach R b b' q (by omega) (by omega) (hl q (by omega) (by omega))
    refine (s.then (n' := q) (C' := fun w Z => fanLightCost c lo θ M f x δ D q w Z + 2 * rungsSide c lo (f q) q) ⟨fun _ => _, modes_online_const _, fun _ => rungs_pair hs, fun w a j j1 j2 => by omega, fun w _ Z _ _ => le_rfl⟩ fun w hw Z hZ hmin => ?_).then
      ⟨W, w1, w2, fun w a j j1 j2 => w3 w a j j1 j2, w4⟩ fun w hw Z hZ hmin => ?_
    · rw [rungs_pair_weight]
      have := (hw _ _ hs).2.trans (mul_le_mul_of_nonneg_right R.high (R.pos _ _ hs).le)
      unfold rungsSide; linarith
    have w0 := fanLight_pos R.pos hw
    have q1 : q + 1 < y := by omega
    obtain ⟨n1, n2⟩ := fanLight_nonneg R.ladder w0 Z
    obtain ⟨l1, l2, l3⟩ := fanLight_loss R hw Z q1 (by omega)
    have st := fanLight_err_step R hw Z (show x ≤ q by omega) (Nat.lt_succ_self q) q1
    rw [ite_eq_right (lt_irrefl _), add_zero] at st
    have k1 := kw (q + 1); have k2 := kw (q + 1 - 1)
    have key : (longRungsUse c Z (some (!f q), q) : ℝ) * rungsRung c w (q + 1) ≤ 4 * (δ * fanLightNear c w Z (q + 1) + fanLightWin c lo x δ D (q + 1)) := by
      by_cases h : longRungsUse c Z (some (!f q), q) = 0
      · rw [h, Nat.cast_zero, zero_mul]; linarith [mul_nonneg R.part.le l1]
      · have hs' := R.ladder.side (!f q) (show q < K by omega)
        have a1 := fanLight_pass R hw (by omega) q1 (hl _ (by omega) q1) (Nat.cast_nonneg _) (fanLight_twice w0 hZ hmin hs')
        have a2 := fanLight_gap_ge R.ladder w0 (by omega) h
        have a3 : rungsSide c lo (!f q) q ≤ rungsSide c w (!f q) q := (hw _ _ hs').1
        have a4 := (R.sizes.long q (by omega) (by omega)).1
        have a5 : D ≤ fanLightNear c w Z (q + 1) := by
          have := n1 (q + 1) (by omega); have := n2 (q + 1) (by omega)
          unfold fanLightNear; rw [Nat.add_sub_cancel]; linarith
        have a6 := mul_le_mul_of_nonneg_left a5 R.part.le
        exact a1.trans (by linarith)
    have a7 := fanLight_err_le R hw Z q1
    have a8 := mul_nonneg R.part.le (Finset.sum_nonneg (near0 hw Z))
    have a9 : 0 ≤ ∑ j ∈ Finset.Ico (x + 1) y, fanLightWin c lo x δ D j := Finset.sum_nonneg fun j _ => kw j
    have g0 := n2 q (by omega)
    rw [ite_eq_left (Nat.succ_pos q), ite_eq_right (lt_irrefl K), fanLight_pay_all R.ladder hZ, Nat.add_sub_cancel, fanLight_pay_succ]
    change _ + fanLightBase θ M * _ ≤ _
    have k5 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ fanLightBase θ M)
    have k6 := mul_le_mul_of_nonneg_right g2 (show 0 ≤ 4 * (δ * fanLightNear c w Z (q + 1) + fanLightWin c lo x δ D (q + 1)) by linarith [mul_nonneg R.part.le l1])
    have k7 := mul_nonneg (by linarith : 0 ≤ fanLightBase θ M) g0
    unfold fanLightCost fanLightWhole
    have e2 : ∀ P Q R₀ S T : ℝ, fanLightBase θ M * (Q - (P + R₀ + S) + R₀ + T + 0) = fanLightBase θ M * Q - fanLightBase θ M * P - fanLightBase θ M * S + fanLightBase θ M * T := fun P Q R₀ S T => by ring
    rw [e2]
    linarith

omit [Fintype V] in
/-- **What is lost in all.** -/
theorem fanLight_total (R : FanLightRun G B K c lo θ δ D M f x y) (hw : ChordsOk G B lo θ w) {g e : V} (hZ : ModesTour G B g e Z) (h1 : ∑ j ∈ Finset.Ico (x + 1) y, fanLightWin c lo x δ D j ≤ δ * walkWeight lo Z) (h2 : ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j ≤ δ * walkWeight lo Z) :
    fanLightWhole c lo θ M f x y δ D w Z ≤ (fanLightBase θ M + 400 * δ) * walkWeight w Z := by
  have hy := R.col
  have d0 : 0 ≤ δ * D := (mul_pos R.part R.size).le
  have kw := fun j => fanLight_win_nonneg (x := x) c lo d0 j
  obtain ⟨n1, n2⟩ := fanLight_nonneg R.ladder (fanLight_pos R.pos hw) Z
  have a0 : walkWeight lo Z ≤ walkWeight w Z := by
    have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
    rwa [one_mul] at this
  have a1 := mul_le_mul_of_nonneg_left a0 R.part.le
  have s1 : ∑ j ∈ Finset.Ico (x + 1) y, fanLightWin c lo x δ D (j - 1) ≤ ∑ j ∈ Finset.Ico (x + 1) y, fanLightWin c lo x δ D j := by
    refine (fanShared_shift fun j _ _ => kw j).trans (le_of_eq ?_)
    rw [Finset.sum_eq_sum_Ico_succ_bot R.lt]
    have : fanLightWin c lo x δ D x = 0 := ite_eq_right fun h => absurd h.1 (lt_irrefl x)
    rw [this, zero_add]
  have s2 : ∑ j ∈ Finset.Ico (x + 1) y, fanLightNear c w Z j ≤ 2 * walkWeight w Z := by
    rw [← fanLight_pay_all R.ladder hZ]
    unfold fanLightNear fanLightPay
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have b1 := fanShared_shift (x := x) (y := y) (F := fun j => fanLightGap c w Z j) fun j _ j2 => n2 j (by omega)
    have b2 : ∑ j ∈ Finset.Ico x y, fanLightGap c w Z j ≤ ∑ j ∈ Finset.range K, fanLightGap c w Z j :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => n2 j (Finset.mem_range.1 hj)
    have b3 : ∑ j ∈ Finset.Ico (x + 1) y, fanLightGap c w Z j ≤ ∑ j ∈ Finset.range K, fanLightGap c w Z j :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => n2 j (Finset.mem_range.1 hj)
    have b4 : ∑ j ∈ Finset.Ico (x + 1) y, fanLightRung c w Z j ≤ ∑ j ∈ Finset.range (K + 1), fanLightRung c w Z j :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => n1 j (by have := Finset.mem_range.1 hj; omega)
    have b5 : 0 ≤ ∑ j ∈ Finset.range (K + 1), fanLightRung c w Z j := Finset.sum_nonneg fun j hj => n1 j (by have := Finset.mem_range.1 hj; omega)
    linarith
  have s3 := mul_le_mul_of_nonneg_left s2 R.part.le
  have s4 : ∑ j ∈ Finset.Ico (x + 1) y, fanLightLoss c lo x δ D w Z j = δ * ∑ j ∈ Finset.Ico (x + 1) y, fanLightNear c w Z j + ∑ j ∈ Finset.Ico (x + 1) y, fanLightWin c lo x δ D j + ∑ j ∈ Finset.Ico (x + 1) y, fanLightWin c lo x δ D (j - 1) := by
    unfold fanLightLoss
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have s5 : 0 ≤ δ * walkWeight w Z := mul_nonneg R.part.le (fanLadders_nonneg (fanLight_pos R.pos hw) hZ.chain)
  unfold fanLightWhole
  rw [s4, add_mul]
  linarith

/-- The exponent of the ratio of #7733. -/
def fanLightExp (M : ℕ) : ℕ := 1218 * (256 * M) + 3700

/-- **The plan, `s` before `t`.**  The rungs strictly between the columns `x` and `y` that are cheaper than `D` and dearer than `δ D` cost together at most the part `δ` of each tour. -/
theorem fanLight_right_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : 1 ≤ M) (hxy : x ≤ y) (hy : y ≤ K) (hD : 0 < D) (d : FanLightSizes c lo f x y D M) (b b' : Bool)
    (hwin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → ∑ j ∈ (Finset.Ico (x + 1) y).filter (fun j => 1 / 10 ^ (fanLightExp M + 3) * D < rungsRung c lo j ∧ rungsRung c lo j < D), rungsRung c lo j ≤ 1 / 10 ^ (fanLightExp M + 3) * walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (fanLightExp M + 180)) W := by
  have m1 : min x y = x := min_eq_left hxy
  have m2 : max x y = y := max_eq_right hxy
  have big : ∀ n, n ≤ fanLightExp M + 180 → (1 : ℝ) / 10 ^ (fanLightExp M + 180) ≤ 1 / 10 ^ n := fun n hn => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  by_cases h3 : y ≤ x + 2
  · -- at most one column between the ends
    refine fanWays_mono hlo (sub_le_sub_left (big _ (by unfold fanLightExp; omega)) θ) (fanMany_plan H h1 h2 hlo 1 (hxy.trans hy) hy b b' f (fun j j1 j2 => d.short j (m1 ▸ j1) (m2 ▸ j2)) ?_)
    refine (Finset.card_filter_le _ _).trans ?_
    rw [m1, m2, Nat.card_Ico]; omega
  by_cases hz : ∃ z, x < z ∧ z < y ∧ rungsRung c lo z < D
  swap
  · -- no light rung
    refine fanWays_mono hlo (sub_le_sub_left (big _ (Nat.le_add_right _ _)) θ) (fanShared_plan H h1 h2 hlo hM (hxy.trans hy) hy hD (f := f) ⟨fun j j1 j2 => d.short j (m1 ▸ j1) (m2 ▸ j2), fun j j1 j2 => d.long j (m1 ▸ j1) (m2 ▸ j2), fun j j1 j2 => ?_, fun j j1 j2 => d.rung_le j (m1 ▸ j1) (m2 ▸ j2)⟩ b b')
    exact not_lt.1 fun hc => hz ⟨j, m1 ▸ j1, m2 ▸ j2, hc⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 10 ^ fanLightExp M := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hY]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 10 ^ (fanLightExp M + 3) := ⟨_, rfl⟩
  have δY : δ = 1 / (1000 * Y) := by rw [hδ, hY, pow_add]; congr 1; ring
  have δ0 : 0 < δ := by rw [hδ]; positivity
  rw [← hδ] at hwin
  have R : FanLightRun G B K c lo θ δ D M f x y := ⟨H, h1, h2, hlo, hM, hD, d, by omega, hy, δ0⟩
  have hT := fanGate_tour H b b' (hxy.trans hy) hy
  by_cases hS : ∀ Q, ModesTour G B (c b x) (c b' y) Q → ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j ≤ δ * walkWeight lo Q
  · -- the short links are light
    obtain ⟨W, w1, w2, w3, w4⟩ := fanLight_walk R b b' (by omega) hz
    refine ⟨W, w1, fun w => (w2 w).tour fun v hv => ?_, fun w hw P hP => ?_⟩
    · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
      exact w3 w a j hj
    obtain ⟨Z, hZ, hmin⟩ := chords_shortest ⟨P, hP⟩ (fanLight_pos hlo hw)
    have e1 : ∑ j ∈ Finset.Ico (x + 1) y, fanLightWin c lo x δ D j ≤ δ * walkWeight lo Z := by
      refine le_trans (le_of_eq ?_) (hwin Z hZ)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : x < j := (Finset.mem_Ico.1 hj).1
      unfold fanLightWin
      simp only [hj, true_and]
    have a1 := (w4 w hw Z hZ hmin).trans (fanLight_total R hw hZ e1 (hS Z hZ))
    have a2 : fanLightBase θ M + 400 * δ ≤ θ - 1 / 10 ^ (fanLightExp M + 180) := by
      have b1 : fanLightBase θ M = θ - 1 / Y := by rw [hY]; rfl
      have b2 : 400 * δ = 2 / 5 * (1 / Y) := by rw [δY]; field_simp; norm_num
      have b3 : (1 : ℝ) / 10 ^ (fanLightExp M + 180) ≤ 1 / 10 * (1 / Y) := by
        rw [one_div_mul_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [hY, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have b4 : 0 < 1 / Y := by positivity
      linarith
    have a3 := fanLadders_nonneg (fanLight_pos hlo hw) hZ.chain
    have a4 : 0 ≤ θ - 1 / 10 ^ (fanLightExp M + 180) := by linarith [(fanLight_base h1 h2 M).1]
    exact (a1.trans (mul_le_mul_of_nonneg_right a2 a3)).trans (mul_le_mul_of_nonneg_left (hmin P hP) a4)
  · -- the short links are not light
    push Not at hS
    obtain ⟨Q, hQ, hS⟩ := hS
    set S' := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hS'
    have ps : ∀ a, ∀ i < K, 0 < rungsSide c lo a i := fun a i hi => hlo _ _ (H.side a hi)
    have b1 : ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j ≤ S' := by
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico x y) (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => le_min (ps _ j (Finset.mem_range.1 hj)).le (ps _ j (Finset.mem_range.1 hj)).le)
      have hj := Finset.mem_Ico.1 hj
      have := d.short j hj.1 hj.2
      refine le_min ?_ ?_ <;> revert this <;> cases f j <;> simp
    have Y1 : 1 ≤ Y := by rw [hY]; exact one_le_pow₀ (by norm_num)
    refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanWays_of_gain (C := 1000 * Y * (3 * 10 ^ 175)) h2 (by linarith) hlo ?_ hQ (γ := S' / (3 * 10 ^ 175)) ?_ (fanSides_gain H h1 h2 hlo (H.node b (hxy.trans hy)) (H.node b' hy)))
    · refine one_div_le_one_div_of_le (by positivity) ?_
      rw [pow_add, ← hY]
      have : 2 * (1000 * Y * (3 * 10 ^ 175)) = Y * (6000 * 10 ^ 175) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by norm_num) Y0.le
    · nlinarith [one_le_pow₀ (n := 175) (show (1 : ℝ) ≤ 10 by norm_num)]
    · have e3 : 1000 * Y * (3 * 10 ^ 175) * (S' / (3 * 10 ^ 175)) = 1000 * Y * S' := by field_simp
      rw [e3]
      have h4 := mul_le_mul_of_nonneg_left (hS.le.trans b1) (show 0 ≤ 1000 * Y by positivity)
      have e4 : 1000 * Y * (δ * walkWeight lo Q) = walkWeight lo Q := by rw [δY]; field_simp
      linarith

end Plan

section Sizes

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ D : ℝ} {M : ℕ} {f : ℕ → Bool} {x y : ℕ}

/-- **The plan, for any order of `s` and `t`.** -/
theorem fanLight_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : 1 ≤ M) (hx : x ≤ K) (hy : y ≤ K) (hD : 0 < D) (d : FanLightSizes c lo f (min x y) (max x y) D M) (b b' : Bool)
    (hwin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → ∑ j ∈ (Finset.Ico (min x y + 1) (max x y)).filter (fun j => 1 / 10 ^ (fanLightExp M + 3) * D < rungsRung c lo j ∧ rungsRung c lo j < D), rungsRung c lo j ≤ 1 / 10 ^ (fanLightExp M + 3) * walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (fanLightExp M + 180)) W := by
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy] at d hwin
    exact fanLight_right_plan H h1 h2 hlo hM hxy hy hD d b b' hwin
  · rw [min_eq_right hxy, max_eq_left hxy] at d hwin
    have t : FanLightSizes (fun a j => c a (K - j)) lo (fun j => f (K - 1 - j)) (K - x) (K - y) D M := by
      obtain ⟨q1, q2, q3⟩ := d
      refine ⟨fun j j1 j2 => ?_, fun j j1 j2 => ?_, fun j j1 j2 => ?_⟩
      · rw [fanApart_turned_side c lo _ (by omega), fanApart_turned_side c lo _ (by omega)]; exact q1 _ (by omega) (by omega)
      · rw [fanApart_turned_side c lo _ (by omega)]; exact q2 _ (by omega) (by omega)
      · exact q3 (K - j) (by omega) (by omega)
    have := fanLight_right_plan H.turn h1 h2 hlo hM (show K - x ≤ K - y by omega) (Nat.sub_le _ _) hD t b b' (by
      simp only [Nat.sub_sub_self hx, Nat.sub_sub_self hy]
      refine fun Q hQ => le_trans (le_of_eq ?_) (hwin Q hQ)
      refine Finset.sum_nbij' (fun j => K - j) (fun j => K - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j _ => rfl
      · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hj
        have := Finset.mem_Ico.1 a1
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, a2⟩
      · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hj
        have := Finset.mem_Ico.1 a1
        refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
        have e : rungsRung (fun a j => c a (K - j)) lo (K - j) = rungsRung c lo j := by
          change rungsRung c lo (K - (K - j)) = _
          rw [Nat.sub_sub_self (by omega)]
        rw [e]; exact a2
      · have := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
        exact Nat.sub_sub_self (by omega)
      · have := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
        exact Nat.sub_sub_self (by omega))
    simpa only [Nat.sub_sub_self hx, Nat.sub_sub_self hy] using this

/-- **The exponent for `k` sizes of light rungs**, each up to the factor `M₀`. -/
def fanLightSizesExp (M₀ : ℕ) : ℕ → ℕ → ℕ
  | 0, M => fanLightExp M + 180
  | k + 1, M => max (fanLightExp M + 180) (fanLightSizesExp M₀ k (M * M₀ * 10 ^ (fanLightExp M + 3)))

/-- It is at least the exponent without light rungs. -/
theorem fanLight_sizes_ge (M₀ k M : ℕ) : fanLightExp M + 180 ≤ fanLightSizesExp M₀ k M := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_left _ _

/-- **The plan for `k` sizes of light rungs.**  Each rung strictly between the ends is at least `D`, or lies in `[a, M₀ a]` for one of at most `k` numbers `a`.
If no rung is in the window, `fanLight_plan` applies.  Otherwise the size of such a rung is joined to the heavy links, with a smaller `D` and a larger `M`. -/
theorem fanLight_sizes_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) {M₀ : ℕ} (hM₀ : 1 ≤ M₀) : ∀ (k M : ℕ) (D : ℝ) (A : Finset ℝ), A.card ≤ k → 1 ≤ M → 0 < D →
    FanLightSizes c lo f (min x y) (max x y) D M → (∀ j, min x y < j → j < max x y → D ≤ rungsRung c lo j ∨ ∃ a ∈ A, a ≤ rungsRung c lo j ∧ rungsRung c lo j ≤ M₀ * a) →
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ fanLightSizesExp M₀ k M) W := by
  classical
  intro k
  induction k with
  | zero =>
    intro M D A hA hM hD d hr
    refine fanLight_plan H h1 h2 hlo hM hx hy hD d b b' fun Q hQ => ?_
    rw [Finset.sum_eq_zero fun j hj => ?_]
    · exact mul_nonneg (by positivity) (fanLadders_nonneg hlo hQ.chain)
    · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hj
      have a1 := Finset.mem_Ico.1 a1
      rcases hr j a1.1 a1.2 with h | ⟨a, ha, -⟩
      · exact absurd a2.2 (not_lt.2 h)
      · rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hA)] at ha
        exact absurd ha (Finset.notMem_empty _)
  | succ k ih =>
    intro M D A hA hM hD d hr
    have p0 : (0 : ℝ) < 10 ^ (fanLightExp M + 3) := by positivity
    by_cases hw : ∃ j, min x y < j ∧ j < max x y ∧ 1 / 10 ^ (fanLightExp M + 3) * D < rungsRung c lo j ∧ rungsRung c lo j < D
    · obtain ⟨j, j1, j2, j3, j4⟩ := hw
      obtain ⟨a, ha, a1, a2⟩ := (hr j j1 j2).resolve_left (not_le.2 j4)
      have m0 : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
      have m1 : (0 : ℝ) < M₀ := by linarith
      obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = 1 / 10 ^ (fanLightExp M + 3) * D / M₀ := ⟨_, rfl⟩
      have D0 : 0 < D' := by rw [hD']; positivity
      have aD : D' ≤ a := by rw [hD', div_le_iff₀ m1]; linarith
      have DD : D' ≤ D := by
        rw [hD', div_le_iff₀ m1]
        have : 1 / 10 ^ (fanLightExp M + 3) * D ≤ 1 * D := mul_le_mul_of_nonneg_right (by rw [div_le_one p0]; exact one_le_pow₀ (by norm_num)) hD.le
        nlinarith
      have e1 : ((M * M₀ * 10 ^ (fanLightExp M + 3) : ℕ) : ℝ) * D' = M * D := by
        rw [hD']; push_cast; field_simp
      have hM' : 1 ≤ M * M₀ * 10 ^ (fanLightExp M + 3) := Nat.mul_pos (Nat.mul_pos hM hM₀) (by positivity)
      refine fanWays_mono hlo (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))) θ)
        (ih (M * M₀ * 10 ^ (fanLightExp M + 3)) D' (A.erase a) (by rw [Finset.card_erase_of_mem ha]; omega) hM' D0 ⟨d.short, fun i i1 i2 => ?_, fun i i1 i2 => ?_⟩ fun i i1 i2 => ?_)
      · rw [e1]; exact ⟨DD.trans (d.long i i1 i2).1, (d.long i i1 i2).2⟩
      · rw [e1]; exact d.rung_le i i1 i2
      · rcases hr i i1 i2 with h | ⟨a', ha', a3, a4⟩
        · exact Or.inl (DD.trans h)
        · by_cases h : a' = a
          · exact Or.inl (aD.trans (h ▸ a3))
          · exact Or.inr ⟨a', Finset.mem_erase.2 ⟨h, ha'⟩, a3, a4⟩
    · refine fanWays_mono hlo (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))) θ) (fanLight_plan H h1 h2 hlo hM hx hy hD d b b' fun Q hQ => ?_)
      rw [Finset.sum_eq_zero fun j hj => ?_]
      · exact mul_nonneg (by positivity) (fanLadders_nonneg hlo hQ.chain)
      · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hj
        have a1 := Finset.mem_Ico.1 a1
        exact absurd ⟨j, a1.1, a1.2, a2⟩ hw

end Sizes

/-! ## The ratio -/

section Ratio

variable {I : Instance} {K : ℕ} {c : Bool → ℕ → Fin I.known.n} {x y : ℕ} {D : ℝ} {M : ℕ}

/-- The sides with the shorter links. -/
theorem fanLight_sides {n : ℕ} {c : Bool → ℕ → Fin n} {lo : Sym2 (Fin n) → ℝ} {i k : ℕ} {D M : ℝ} (hl : ∀ j, i ≤ j → j < k → D ≤ max (rungsSide c lo false j) (rungsSide c lo true j) ∧ max (rungsSide c lo false j) (rungsSide c lo true j) ≤ M * D)
    (hr : ∀ j, i ≤ j → j ≤ k → rungsRung c lo j ≤ M * D) : FanLightSizes c lo (fun j => decide (rungsSide c lo true j ≤ rungsSide c lo false j)) i k D M := by
  have side : ∀ j, rungsSide c lo (decide (rungsSide c lo true j ≤ rungsSide c lo false j)) j ≤ rungsSide c lo (!decide (rungsSide c lo true j ≤ rungsSide c lo false j)) j ∧
      rungsSide c lo (!decide (rungsSide c lo true j ≤ rungsSide c lo false j)) j = max (rungsSide c lo false j) (rungsSide c lo true j) := fun j => by
    by_cases h : rungsSide c lo true j ≤ rungsSide c lo false j
    · simp only [h, decide_true, Bool.not_true, max_eq_left, and_self]
    · have h' := (not_le.1 h).le
      simp only [h, decide_false, Bool.not_false, max_eq_right h', h', and_self]
  exact ⟨fun j _ _ => (side j).1, fun j j1 j2 => by rw [(side j).2]; exact hl j j1 j2, hr⟩

/-- From an exponent to the number the rule needs. -/
theorem fanLight_exp_lt {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) / 10 ^ n < 1 := by
  rw [div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) (by omega)

/-- **Light rungs, any number of changes between `s` and `t`, one constant.**  Between the columns `x` of `s` and `y` of `t` the longer side links lie in `[D, M D]` and the rungs are at most `M D`.
A rung strictly between them is *in the window* if it is cheaper than `D` and dearer than `δ D`, with `δ = 10^-(311808 M + 3703)`.  The rungs in the window cost together at most the part `δ` of each tour.
Then the ratio is at most `min(ϑ, 2) - 10^-(311808 M + 3880)`.  Nothing is asked of the number and the sum of the rungs up to `δ D`, of the shorter side links, and of the ladder before and behind these columns. -/
theorem fanLight_ratio (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (hD : 0 < D) (hM : 1 ≤ M)
    (hl : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ∧ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ≤ M * D)
    (hr : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c I.known.lo j ≤ M * D)
    (hwin : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → ∑ j ∈ (Finset.Ico (min x y + 1) (max x y)).filter (fun j => 1 / 10 ^ (fanLightExp M + 3) * D < rungsRung c I.known.lo j ∧ rungsRung c I.known.lo j < D), rungsRung c I.known.lo j ≤ 1 / 10 ^ (fanLightExp M + 3) * walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ (fanLightExp M + 180))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (fanLightExp M + 180) := by
  refine fanManyGates_rule h2 (fanLight_exp_lt (by omega)) ?_
  rw [hg, he] at hwin ⊢
  exact fanLight_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hM hx hy hD (fanLight_sides hl hr) b b' hwin

/-- **The light rungs together cost a small part of the tour** (item (2)): the rungs strictly between `s` and `t` that are cheaper than `D` cost together at most the part `10^-(311808 M + 3703)` of each tour. -/
theorem fanLight_ratio_sum (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (hD : 0 < D) (hM : 1 ≤ M)
    (hl : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ∧ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ≤ M * D)
    (hr : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c I.known.lo j ≤ M * D)
    (hsum : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → ∑ j ∈ (Finset.Ico (min x y + 1) (max x y)).filter (fun j => rungsRung c I.known.lo j < D), rungsRung c I.known.lo j ≤ 1 / 10 ^ (fanLightExp M + 3) * walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ (fanLightExp M + 180))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (fanLightExp M + 180) := by
  refine fanLight_ratio H hx hy b b' hg he hD hM hl hr (fun Q hQ => le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => ?_) (hsum Q hQ)) h1 h2
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨a1, a2.2⟩
  · have := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
    have : max x y ≤ K := max_le hx hy
    exact (I.known.lo_pos _ (H.rung false (show j ≤ K by omega)).1).le

/-- **Very light rungs, with any sum** (item (3) for these sizes): each rung strictly between `s` and `t` is at least `D`, or at most `10^-(311808 M + 3703) D`. -/
theorem fanLight_ratio_any (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (hD : 0 < D) (hM : 1 ≤ M)
    (hl : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ∧ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ≤ M * D)
    (hr : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c I.known.lo j ≤ M * D)
    (hj : ∀ j, min x y < j → j < max x y → D ≤ rungsRung c I.known.lo j ∨ rungsRung c I.known.lo j ≤ 1 / 10 ^ (fanLightExp M + 3) * D)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ (fanLightExp M + 180))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (fanLightExp M + 180) := by
  refine fanLight_ratio H hx hy b b' hg he hD hM hl hr (fun Q hQ => ?_) h1 h2
  rw [Finset.sum_eq_zero fun j h => ?_]
  · exact mul_nonneg (by positivity) (fanLadders_nonneg (fun a b hab => I.known.lo_pos _ hab.1) hQ.chain)
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 h
    have a1 := Finset.mem_Ico.1 a1
    rcases hj j a1.1 a1.2 with h | h
    · exact absurd a2.2 (not_lt.2 h)
    · exact absurd a2.1 (not_lt.2 h)

/-- **`k` sizes of light rungs** (item (3) for a bounded number of sizes): each rung strictly between `s` and `t` is at least `D`, or lies in `[a, M a]` for one of at most `k` numbers `a`.  The gain depends on `M` and `k` only: not on the numbers `a`, on their order along the ladder, nor on the number of changes and light rungs. -/
theorem fanLight_ratio_sizes (H : RungsLadder I.known.G Finset.univ K c) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (hD : 0 < D) (hM : 1 ≤ M)
    (hl : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ∧ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ≤ M * D)
    (hr : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c I.known.lo j ≤ M * D) {k : ℕ} (A : Finset ℝ) (hA : A.card ≤ k)
    (hj : ∀ j, min x y < j → j < max x y → D ≤ rungsRung c I.known.lo j ∨ ∃ a ∈ A, a ≤ rungsRung c I.known.lo j ∧ rungsRung c I.known.lo j ≤ M * a)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ fanLightSizesExp M k M)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ fanLightSizesExp M k M := by
  refine fanManyGates_rule h2 (fanLight_exp_lt (le_trans (by omega) (fanLight_sizes_ge M k M))) ?_
  rw [hg, he]
  exact fanLight_sizes_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hx hy b b' hM k M D A hA hM hD (fanLight_sides hl hr) hj

/-- **The instances**: `n` gaps, any rungs `r > 0` and side links `α`, `β > 0`; `s` and `t` are any two different nodes.  Between their columns the longer side links lie in `[D, M D]`, the rungs are at most `M D`, and those strictly between are at least `D` or lie in `[a, M a]` for one of at most `k` numbers `a`. -/
theorem fanLight_example {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) {D : ℝ} (hD : 0 < D) {M : ℕ} (hM : 1 ≤ M)
    (h3 : ∀ j, min x y ≤ j → j < max x y → D ≤ max (α j) (β j) ∧ max (α j) (β j) ≤ M * D) (h4 : ∀ j, min x y ≤ j → j ≤ max x y → r j ≤ M * D) {k : ℕ} (A : Finset ℝ) (hA : A.card ≤ k)
    (h5 : ∀ j, min x y < j → j < max x y → D ≤ r j ∨ ∃ a ∈ A, a ≤ r j ∧ r j ≤ M * a) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c b x ∧ I.t = c b' y ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ fanLightSizesExp M k M)) J ≤ min θ 2 - 1 / 10 ^ fanLightSizesExp M k M := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) hr hα hβ (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have hmax : max x y ≤ n := max_le hx hy
  have := fanLight_ratio_sizes (I := ⟨_, w, h'⟩) H hx hy b b' g1 g2 hD hM (fun j j1 j2 => by
    change D ≤ max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j) ∧ max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j) ≤ M * D
    rw [e2 j (by omega), e3 j (by omega)]; exact h3 j j1 j2) (fun j j1 j2 => by
    change rungsRung c I'.lo j ≤ M * D
    rw [e1 j (by omega)]; exact h4 j j1 j2) A hA (fun j j1 j2 => by
    change D ≤ rungsRung c I'.lo j ∨ ∃ a ∈ A, a ≤ rungsRung c I'.lo j ∧ rungsRung c I'.lo j ≤ M * a
    rw [e1 j (by omega)]; exact h5 j j1 j2) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

/-- **The ladders of `fanShared_apart`, one constant** (item (1)): rungs `ε` and `1` in turn, long links `1`, short links `ε`, a change of the short side in every column, `s` and `t` in the first and the last column.
The ratio is at most `min(θ, 2) - 10^-fanLightSizesExp 1 1 1`, for every number `2 n` of gaps and every `0 < ε < 1`. -/
theorem fanLight_apart {n : ℕ} (hn : 1 ≤ n) {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (2 * n) c ∧ I.vartheta = θ ∧ (∀ i ≤ 2 * n, rungsRung c I.lo i = if i % 2 = 0 then ε else 1) ∧ (∀ j < 2 * n, rungsSide c I.lo true j = if j % 2 = 0 then 1 else ε) ∧
      (∀ j < 2 * n, rungsSide c I.lo false j = if j % 2 = 0 then ε else 1) ∧ I.s = c true 0 ∧ I.t = c true (2 * n) ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ fanLightSizesExp 1 1 1)) J ≤ min θ 2 - 1 / 10 ^ fanLightSizesExp 1 1 1 := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2, -⟩ := fanShared_apart hn hε hε1 (by linarith : 1 ≤ θ)
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have m1 : min 0 (2 * n) = 0 := Nat.zero_min _
  have m2 : max 0 (2 * n) = 2 * n := Nat.zero_max _
  have := fanLight_ratio_sizes (I := ⟨_, w, h'⟩) (D := 1) (M := 1) H (Nat.zero_le _) le_rfl true true g1 g2 one_pos le_rfl (fun j _ j2 => by
    change (1 : ℝ) ≤ max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j) ∧ max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j) ≤ _
    rw [m2] at j2
    rw [e2 j j2, e3 j j2]
    split_ifs
    · rw [max_eq_right hε1.le]; norm_num
    · rw [max_eq_left hε1.le]; norm_num) (fun j _ j2 => by
    change rungsRung c I'.lo j ≤ _
    rw [m2] at j2
    rw [e1 j j2]
    split_ifs <;> norm_num
    exact hε1.le) (k := 1) {ε} (by simp) (fun j _ j2 => by
    change 1 ≤ rungsRung c I'.lo j ∨ ∃ a ∈ ({ε} : Finset ℝ), a ≤ rungsRung c I'.lo j ∧ rungsRung c I'.lo j ≤ _
    rw [m2] at j2
    rw [e1 j j2.le]
    split_ifs
    · exact Or.inr ⟨ε, Finset.mem_singleton_self ε, le_rfl, by norm_num⟩
    · exact Or.inl le_rfl) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLight
