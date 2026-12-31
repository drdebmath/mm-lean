module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpShort
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with links and rungs `2 ^ min(j, n - j)`, a little above `ϑ = 3`, and one gap with a side link of any size

Hub task #7930 (continues `EstimatesFanAboveHumpShort`, #7902), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (1) of the task** (full-size links, `3 < ϑ < 941/251`) is proved only for the short range `3 < ϑ ≤ 5997/1990 = 3.0135…` (Result 2), by a general lemma and not by a new rule for ladders.
**Item (2)** (one side link per gap shorter than `ϑ/3` times its size) is proved for every size of the shorter link **for one gap** (`n = 1`), the case in which the rule of #7885 fails (Result 4); for every length only down to `1990/5997 ϑ` times the size, that is `ϑ/3.0135…` (Result 3).

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.

1. **Wider intervals cost at most their factor** (`fanAboveHumpEqual_widen`), in any graph, for any two nodes: a plan with ratio `β` for all weights in `[lo, hi]` gives a plan with ratio `L β` for all weights in `[lo, L hi]`, `L ≥ 1`.  The robot follows the old plan as if a weight `x` were `max (x / L) lo`.
2. `fanAboveHumpEqual_above`: all lower ends equal to the sizes, `2 < ϑ ≤ 5997/1990`, any `n ≥ 1`, `s ≠ t`: ratio at most `1999/1000 = min(ϑ, 2) - 1/1000`.  General form: `fanAboveHumpEqual_ratio`, with `κ ϑ ≤ 3 L` and ratio `199/100 L`.
3. `fanAboveHumpEqual_second`: the same if in each gap one side link, on any side, has a lower end between `1990/5997 ϑ` times the size and the size.
4. `fanAboveHumpEqual_one`: one gap (`n = 1`, a cycle of four nodes), rungs and one side link with the lower end `1`, the other side link with **any** lower end in `(0, 1]`, `1 ≤ ϑ ≤ 15/4`, `s ≠ t`: ratio at most `19/10`.  This contains all `56/25 < ϑ ≤ 3` and all `ϑ < 941/251`.

## The rule for one gap

Let `a`, `d` be the two other nodes; the links `sa`, `at`, `sd`, `dt` have the weights `x₁`, `x₂`, `y₁`, `y₂`.

* **`s` and `t` are neighbours**: walk over the three other links (`fanAboveHumpEqual_beside`).
* **`s` and `t` are opposite, the short link is at `s`** (`fanAboveHumpEqual_near`): take the cheaper link at `s`, say to `a`; go back over `s` to `d`; from `d` go to `t` over the link `dt` or back over `s` and `a`, whichever is cheaper.
* **`s` and `t` are opposite, the short link is at `t`**, say `at` (`fanAboveHumpEqual_far`): if `3/2 x₁ < y₁`, go over `a` to `t`, and visit `d` from there, on the cheaper way.  If not, go to `d`; if `y₂ + 2 ≤ 2 x₁`, go on to `t` and visit `a` from there, on the cheaper way; if not, go back over `s` to `a`, and to `t` on the cheaper way.

On the failing instance of #7885 (`s = (true, 1)`, `t = (false, 0)`, rungs `1` and `2.55`, side links `0.625` and `1`; that rule pays `7.1`) let the short link be at `t`: then `x₁ = 2.55`, `x₂ = 0.625`, `y₁ = y₂ = 1`, and this rule walks `s`, `d`, `t`, `a`, `t` and pays `3.25`, the price of the best tour.

## Proof

*Result 1.*  If two weight functions differ on each link by at most the factor `L`, so do the prices of each walk (`fanAboveHumpEqual_weight`).  The changed weights are a function of the seen ones, link by link, so the plan stays online (`fanAboveHumpEqual_transfer`).
*Results 2, 3.*  Result 1 with the plan of `fanAboveHumpShort_any` and `L = 1999/1990`.
*Result 4.*  The parities and the connectedness of the passages of a tour (`fanAboveHump_use`) leave four kinds of tours for each pair `s`, `t` (`FanAboveHumpEqualLeast`, `FanAboveHumpEqualRound`).  In each case of the rule the bound is a linear inequality in the four weights.  The plan is put together from walks with `fanAboveEnd_after`.

## By computation (no theorem rests on this)

Local Python, less than one CPU-minute for all searches of this task: the thresholds of the rule for one gap were found on a grid of weights at `ϑ = 15/4`, and each case was checked by a linear program before the proof was written.  No search for longer ladders was made.

## Status

"Ladder" means `RungsLadder`; "tour" means `ModesTour`; "plan" means `ModesPlan` or `FanAboveEndPlan`.

| source | Lean | status |
|---|---|---|
| (none) prices under two weight functions | `fanAboveHumpEqual_weight` | PROVED (hypotheses: `w ≤ L v` on the links of the walk) |
| (none) a plan followed with changed weights | `fanAboveHumpEqual_transfer` | PROVED (hypotheses: a plan with ratio `β ≥ 0`, `L ≥ 0`, changed weights allowed, at most the true ones and at least `1/L` of them on the links) |
| (none) **wider intervals, any graph** | `fanAboveHumpEqual_widen` | PROVED (hypotheses: a plan with ratio `β ≥ 0` for `[lo, hi]`, `L ≥ 1`, on the links `0 ≤ lo ≤ hi` and `hi' ≤ L hi`) |
| (none) **the ratio for every length** | `fanAboveHumpEqual_ratio` | PROVED (hypotheses: `n ≥ 1`, `μ > 0`, `θ ≥ 1`, `L ≥ 1`, `κ ≤ 3`, `κ θ ≤ 3 L`, lower ends of all rungs and of both side links in `[μ, κ μ]` times their sizes, `x, y ≤ n`, two different nodes) |
| (none) **full-size links, `2 < ϑ ≤ 5997/1990`** (item (1), a part) | `fanAboveHumpEqual_above` | PROVED (hypotheses: `n ≥ 1`, `2 < θ ≤ 5997/1990`, `x, y ≤ n`, two different nodes) |
| (none) second links a little below `ϑ/3` (item (2), a part) | `fanAboveHumpEqual_second` | PROVED (hypotheses: `n ≥ 1`, `2 < θ ≤ 5997/1990`, rungs and one side link equal to their sizes, the other one in `[1990/5997 θ, 1]` times the size, `x, y ≤ n`, two different nodes) |
| (none) prices of the rule and of tours for one gap | `fanAboveHumpEqualOver`, `fanAboveHumpEqualBack`, `fanAboveHumpEqualPay`, `FanAboveHumpEqualLeast`, `FanAboveHumpEqualRound` | DEFINED |
| (none) the rule against a tour, numbers | `fanAboveHumpEqual_near`, `fanAboveHumpEqual_far`, `fanAboveHumpEqual_beside` | PROVED (hypotheses: weights at most `15/4`, all at least `1` except one that is `≥ 0`: `y₁`, `x₂`, or any one; the price of a tour as in the two definitions; for the last one no upper bound of the link `st`) |
| (none) passages with given parities, numbers | `fanAboveHumpEqual_least`, `fanAboveHumpEqual_round` | PROVED (hypotheses: at most two passages of each link, parities, no two unused links as stated, weights `≥ 0`; for the first one only `x₂`, `y₂ ≥ 0`) |
| (none) parts of the plan on a cycle of four nodes | `fanAboveHumpEqual_over`, `fanAboveHumpEqual_back`, `fanAboveHumpEqual_first`, `fanAboveHumpEqual_square` | PROVED (hypotheses: the four links; for the first one the weight of the link `pd` is known; any conditions `S`, `D`, `D'`) |
| (none) tours of the ladder with one gap | `fanAboveHumpEqual_passages`, `fanAboveHumpEqual_cost`, `fanAboveHumpEqual_nonneg`, `fanAboveHumpEqual_opposite`, `fanAboveHumpEqual_column`, `fanAboveHumpEqual_row` | PROVED (hypotheses: passages of a tour; `x + y = 1`; ladder with one gap, weights `≥ 0`; for the last three also a tour) |
| (none) links and nodes of this ladder; from price to ratio | `fanAboveHumpEqual_side`, `fanAboveHumpEqual_nodes`, `fanAboveHumpEqual_modes` | PROVED (hypotheses: ladder with one gap, `x + y = 1`; for the last one a plan through all nodes whose price is at most `β` times each tour) |
| (none) **the plan for one gap** | `fanAboveHumpEqual_one_plan` | PROVED (hypotheses: ladder with one gap, weights `≥ 0`, rungs in `[1, 15/4]`, both side links in `[0, 15/4]`, the one on the side `!h` at least `1`, `x, y ≤ 1`, two different nodes) |
| (none) **one gap, second link of any size** (item (2), `n = 1`) | `fanAboveHumpEqual_one` | PROVED (hypotheses: `1 ≤ θ ≤ 15/4`, `0 < l ≤ 1`, `x, y ≤ 1`, two different nodes) |
| (none) full-size links, `5997/1990 < ϑ < 941/251` (rest of item (1)) | none | NOT STATED: no rule proved, and no lower bound |
| (none) `n ≥ 2`, second links below `1990/5997 ϑ` times the size (rest of item (2)) | none | NOT STATED: no rule proved, and no lower bound |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **`5997/1990 < ϑ < 941/251` for these ladders with `n ≥ 2`**, also with full-size side links: no rule for all lengths, and no lower bound.  Result 1 cannot reach much further from `ϑ = 3`: with the ratio `199/100` there the factor `L` must stay below `200/199`.
2. **A second side link shorter than `1990/5997 ϑ` times its size, for `56/25 < ϑ < 941/251` and `n ≥ 2`**; for `ϑ > 5997/1990` a second link shorter than its size at all.  The rule for one gap is not extended to longer ladders.
3. **Lower ends that differ by more than the factor `3.0135…/ϑ`** relative to the sizes, on rungs or side links, for `n ≥ 2`; for `n = 1` two or more links with a lower end below `1`, or lower ends above `1`.
4. **A lower bound for every rule** at some `ϑ < 941/251`.
5. **Whether a fixed walk is enough** for equal side links and `ϑ > 56/25`: not known here.
6. **Factors other than `2`** (`q ^ min(j, n - j)`, `q ≠ 2`), except that Result 1 applies to any plan.
7. The case `s = t`, and the ladder with one column (`n = 0`).
8. The constants `1999/1000` and `19/10` are not optimised.
9. The growing ladder; graphs that are not ladders, except for Result 1; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEqual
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

/-! ## A plan for a wider interval, in any graph -/

section Widen

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {g e : V} {β L : ℝ} {W : (Sym2 V → ℝ) → List V} {Ok Ok' : (Sym2 V → ℝ) → Prop}

/-- Prices of a walk under two weight functions that differ on its links by at most the factor `L`. -/
theorem fanAboveHumpEqual_weight {R : V → V → Prop} {v w : Sym2 V → ℝ} (h : ∀ x y, R x y → w s(x, y) ≤ L * v s(x, y)) : ∀ l : List V, l.IsChain R → walkWeight w l ≤ L * walkWeight v l
  | [], _ => by simp [walkWeight]
  | [_], _ => by simp [walkWeight]
  | x :: y :: l, hl => by
    rw [List.isChain_cons_cons] at hl
    have a1 := h x y hl.1
    have a2 := fanAboveHumpEqual_weight h (y :: l) hl.2
    simp only [walkWeight]
    linarith

/-- **The robot treats every weight it sees as another one**: if `φ E (w E)` is at most `w E` and at least `w E / L`, and a plan has ratio `β` for the changed weights, then the same plan, followed with the changed weights, has ratio `L β` for the true ones. -/
theorem fanAboveHumpEqual_transfer (hW : ModesPlan G Ok B g e β W) (β0 : 0 ≤ β) (L0 : 0 ≤ L) (φ : Sym2 V → ℝ → ℝ)
    (h : ∀ w, Ok' w → Ok (fun E => φ E (w E)) ∧ ∀ x y, BranchLink G B x y → φ s(x, y) (w s(x, y)) ≤ w s(x, y) ∧ w s(x, y) ≤ L * φ s(x, y) (w s(x, y))) :
    ModesPlan G Ok' B g e (L * β) fun w => W fun E => φ E (w E) := by
  refine ⟨fun w w' => ?_, fun w => hW.tour _, fun w hw P hP => ?_⟩
  · rcases hW.online (fun E => φ E (w E)) (fun E => φ E (w' E)) with a | ⟨p, E, a1, a2, a3, a4⟩
    · exact Or.inl a
    · exact Or.inr ⟨p, E, a1, a2, a3, fun k => a4 (congrArg (φ E) k)⟩
  · obtain ⟨h1, h2⟩ := h w hw
    have a1 := fanAboveHumpEqual_weight (L := L) (v := fun E => φ E (w E)) (w := w) (fun x y hxy => (h2 x y hxy).2) _ (hW.tour fun E => φ E (w E)).chain
    have a2 := mul_le_mul_of_nonneg_left (hW.cost _ h1 P hP) L0
    have a3 := fanAboveHumpEqual_weight (L := 1) (v := w) (w := fun E => φ E (w E)) (fun x y hxy => by rw [one_mul]; exact (h2 x y hxy).1) P hP.chain
    rw [one_mul] at a3
    have a4 := mul_le_mul_of_nonneg_left a3 (mul_nonneg L0 β0)
    rw [← mul_assoc] at a2
    exact a1.trans (a2.trans a4)

/-- **Wider intervals cost at most their factor**, in any graph: a plan with ratio `β` for all weights in `[lo, hi]` gives one with ratio `L β` for all weights in `[lo, hi']`, `hi' ≤ L hi`.  The robot treats a weight `x` as `max (x / L) lo`. -/
theorem fanAboveHumpEqual_widen {lo hi hi' : Sym2 V → ℝ} (β0 : 0 ≤ β) (L1 : 1 ≤ L) (h0 : ∀ x y, BranchLink G B x y → 0 ≤ lo s(x, y)) (h1 : ∀ x y, BranchLink G B x y → lo s(x, y) ≤ hi s(x, y) ∧ hi' s(x, y) ≤ L * hi s(x, y))
    (hW : ModesPlan G (fun w => ∀ x y, BranchLink G B x y → lo s(x, y) ≤ w s(x, y) ∧ w s(x, y) ≤ hi s(x, y)) B g e β W) :
    ∃ W', ModesPlan G (fun w => ∀ x y, BranchLink G B x y → lo s(x, y) ≤ w s(x, y) ∧ w s(x, y) ≤ hi' s(x, y)) B g e (L * β) W' := by
  have L0 : 0 < L := by linarith
  refine ⟨_, fanAboveHumpEqual_transfer hW β0 L0.le (fun E x => max (x / L) (lo E)) fun w hw => ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩⟩
  · have k : w s(x, y) / L ≤ hi s(x, y) := by
      rw [div_le_iff₀ L0, mul_comm]
      exact (hw x y hxy).2.trans (h1 x y hxy).2
    exact ⟨le_max_right _ _, max_le k (h1 x y hxy).1⟩
  · have k : w s(x, y) / L ≤ w s(x, y) := div_le_self ((h0 x y hxy).trans (hw x y hxy).1) L1
    have a := mul_le_mul_of_nonneg_left (le_max_left (w s(x, y) / L) (lo s(x, y))) L0.le
    have e : L * (w s(x, y) / L) = w s(x, y) := by field_simp
    rw [e] at a
    exact ⟨max_le k (hw x y hxy).1, a⟩

end Widen

/-! ## Every length, a little above `ϑ = 3` -/

section Length

/-- **The ratio for every length, `κ θ ≤ 3 L`**: as `fanAboveHumpShort_ratio`, with the ratio `199/100 L`. -/
theorem fanAboveHumpEqual_ratio {n : ℕ} (hn : 0 < n) {μ κ θ L : ℝ} (μ0 : 0 < μ) (h1 : 1 ≤ θ) (L1 : 1 ≤ L) (hκ : κ ≤ 3) (h2 : κ * θ ≤ 3 * L) {r α β : ℕ → ℝ} (hr : ∀ i, μ * 2 ^ min i (n - i) ≤ r i ∧ r i ≤ κ * (μ * 2 ^ min i (n - i)))
    (hα : ∀ j, μ * 2 ^ min j (n - j) ≤ α j ∧ α j ≤ κ * (μ * 2 ^ min j (n - j))) (hβ : ∀ j, μ * 2 ^ min j (n - j) ≤ β j ∧ β j ≤ κ * (μ * 2 ^ min j (n - j))) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (L * (199 / 100))) J ∧ ratio (fanAboveLastRule (L * (199 / 100))) J ≤ L * (199 / 100) := by
  have L0 : 0 < L := by linarith
  have pp : ∀ j : ℕ, (0 : ℝ) < μ * 2 ^ min j (n - j) := fun j => by positivity
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) (fun i => (pp i).trans_le (hr i).1) (fun i => (pp i).trans_le (hα i).1) (fun i => (pp i).trans_le (hβ i).1) h1 hx hy hne
  refine ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have pos : ∀ u v, BranchLink I'.G Finset.univ u v → 0 < I'.lo s(u, v) := fun u v huv => I'.lo_pos _ huv.1
  obtain ⟨hi, hhi'⟩ : ∃ hi : Sym2 (Fin I'.n) → ℝ, ∀ e, hi e = max (I'.lo e) (θ / L * I'.lo e) := ⟨_, fun _ => rfl⟩
  have up : ∀ {l v : ℝ} (j : ℕ), μ * 2 ^ min j (n - j) ≤ l ∧ l ≤ κ * (μ * 2 ^ min j (n - j)) → l ≤ v ∧ v ≤ max l (θ / L * l) → μ * 2 ^ min j (n - j) ≤ v ∧ v ≤ 3 * (μ * 2 ^ min j (n - j)) := fun {l v} j hl hv => by
    have t0 : 0 ≤ θ / L := div_nonneg (by linarith) L0.le
    have a1 := mul_le_mul_of_nonneg_left hl.2 t0
    have a2 : θ / L * κ ≤ 3 := by rw [div_mul_eq_mul_div, div_le_iff₀ L0]; linarith
    have a3 := mul_le_mul_of_nonneg_right a2 (pp j).le
    rw [mul_assoc] at a3
    exact ⟨hl.1.trans hv.1, hv.2.trans (max_le (hl.2.trans (mul_le_mul_of_nonneg_right hκ (pp j).le)) (a1.trans a3))⟩
  have near : ∀ w : Sym2 (Fin I'.n) → ℝ, (∀ u v, BranchLink I'.G Finset.univ u v → I'.lo s(u, v) ≤ w s(u, v) ∧ w s(u, v) ≤ hi s(u, v)) → FanAboveHumpShortNear false μ n c w := fun w hw => by
    refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
    · have := hw _ _ (H.rung false hi)
      rw [hhi'] at this
      exact up i (hr i) (by rw [← e1 i hi]; exact this)
    · have := hw _ _ (H.side a hj)
      rw [hhi'] at this
      cases a
      · exact up j (hα j) (by rw [← e3 j hj]; exact this)
      · exact up j (hβ j) (by rw [← e2 j hj]; exact this)
  have wide : ∀ u v, BranchLink I'.G Finset.univ u v → I'.lo s(u, v) ≤ hi s(u, v) ∧ I'.hi s(u, v) ≤ L * hi s(u, v) := fun u v _ => by
    rw [hhi, hhi']
    have a := mul_le_mul_of_nonneg_left (le_max_right (I'.lo s(u, v)) (θ / L * I'.lo s(u, v))) L0.le
    have k : L * (θ / L * I'.lo s(u, v)) = θ * I'.lo s(u, v) := by field_simp
    rw [k] at a
    exact ⟨le_max_left _ _, a⟩
  obtain ⟨W, hW⟩ := fanAboveHumpShort_any (b := b) (b' := b') μ0.le H hn (fun w hw u v huv => (pos u v huv).le.trans (hw u v huv).1) near hx hy hne
  obtain ⟨W', hW'⟩ := fanAboveHumpEqual_widen (L := L) (hi' := I'.hi) (by norm_num) L1 (fun u v huv => (pos u v huv).le) wide hW
  rw [← g1, ← g2] at hW'
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by positivity) ⟨W', opposite_global le_rfl hW' fun w hw u v huv => hw _ huv.1⟩

/-- **Full-size links, `2 < ϑ ≤ 5997/1990`** (`3.0135…`), so also for `ϑ` a little above `3`: ratio at most `min θ 2 - 1/1000` for every length. -/
theorem fanAboveHumpEqual_above {n : ℕ} (hn : 0 < n) {θ : ℝ} (h1 : 2 < θ) (h2 : θ ≤ 5997 / 1990) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  have p : ∀ j : ℕ, (1 : ℝ) * 2 ^ min j (n - j) ≤ 2 ^ min j (n - j) ∧ (2 : ℝ) ^ min j (n - j) ≤ 1 * (1 * 2 ^ min j (n - j)) := fun j => ⟨by rw [one_mul], by rw [one_mul, one_mul]⟩
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2, h⟩ := fanAboveHumpEqual_ratio (L := 1999 / 1990) hn one_pos (by linarith) (by norm_num) (by norm_num) (by linarith) p p p b b' hx hy hne
  rw [show (1999 / 1990 * (199 / 100) : ℝ) = 1999 / 1000 by norm_num] at h
  refine ⟨I, c, H, hv, hhi, e1, fun a j hj => ?_, g1, g2, fun J hJ => ⟨(h J hJ).1, (h J hJ).2.trans ?_⟩⟩
  · cases a; exacts [e3 j hj, e2 j hj]
  · rw [min_eq_right h1.le]; norm_num

/-- **Second links a little below `θ / 3` times the size**: as `fanAboveHumpShort_second`, for lower ends between `1990/5997 θ` times the size and the size, `2 < θ ≤ 5997/1990`, with ratio at most `min θ 2 - 1/1000`. -/
theorem fanAboveHumpEqual_second {n : ℕ} (hn : 0 < n) {θ : ℝ} (h1 : 2 < θ) (h2 : θ ≤ 5997 / 1990) (h : ℕ → Bool) {l : ℕ → ℝ} (hl : ∀ j, 1990 / 5997 * θ * 2 ^ min j (n - j) ≤ l j ∧ l j ≤ 2 ^ min j (n - j)) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ j < n, rungsSide c I.lo (h j) j = l j ∧ rungsSide c I.lo (!h j) j = 2 ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (1999 / 1000)) J ∧ ratio (fanAboveLastRule (1999 / 1000)) J ≤ min θ 2 - 1 / 1000 := by
  have θ0 : 0 < θ := by linarith
  have q : ∀ j : ℕ, (0 : ℝ) < 2 ^ min j (n - j) := fun j => by positivity
  have k : 5997 / 1990 / θ * (1990 / 5997 * θ) = 1 := by field_simp
  have k' : 5997 / 1990 / θ * θ = 5997 / 1990 := by field_simp
  have k3 : 5997 / 1990 / θ ≤ 3 := by rw [div_le_iff₀ θ0]; linarith
  have up : ∀ {v : ℝ} (j : ℕ), v ≤ 2 ^ min j (n - j) → v ≤ 5997 / 1990 / θ * (1990 / 5997 * θ * 2 ^ min j (n - j)) := fun j hv => by rw [← mul_assoc, k, one_mul]; exact hv
  have full : ∀ j : ℕ, 1990 / 5997 * θ * 2 ^ min j (n - j) ≤ (2 : ℝ) ^ min j (n - j) ∧ (2 : ℝ) ^ min j (n - j) ≤ 5997 / 1990 / θ * (1990 / 5997 * θ * 2 ^ min j (n - j)) := fun j =>
    ⟨mul_le_of_le_one_left (q j).le (by linarith), up j le_rfl⟩
  have side : ∀ a j, 1990 / 5997 * θ * 2 ^ min j (n - j) ≤ (if h j = a then l j else 2 ^ min j (n - j)) ∧ (if h j = a then l j else 2 ^ min j (n - j)) ≤ 5997 / 1990 / θ * (1990 / 5997 * θ * 2 ^ min j (n - j)) := fun a j => by
    split_ifs
    exacts [⟨(hl j).1, up j (hl j).2⟩, full j]
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2, h'⟩ := fanAboveHumpEqual_ratio (θ := θ) (L := 1999 / 1990) hn (by linarith : (0 : ℝ) < 1990 / 5997 * θ) (by linarith) (by norm_num) k3 (by rw [k']; norm_num) full (side false) (side true) b b' hx hy hne
  rw [show (1999 / 1990 * (199 / 100) : ℝ) = 1999 / 1000 by norm_num] at h'
  refine ⟨I, c, H, hv, hhi, e1, fun j hj => ?_, g1, g2, fun J hJ => ⟨(h' J hJ).1, (h' J hJ).2.trans ?_⟩⟩
  · have a1 := e2 j hj
    have a2 := e3 j hj
    cases e : h j <;> simp only [e, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at a1 a2 ⊢
    exacts [⟨a2, a1⟩, ⟨a1, a2⟩]
  · rw [min_eq_right h1.le]; norm_num

end Length

/-! ## One gap: the numbers -/

section Numbers

/-- `s`, `a`, `t` and then `d`: what the robot pays if it goes on from `a` to `t`.  The links `sa`, `at`, `sd`, `dt` have the weights `x₁`, `x₂`, `y₁`, `y₂`. -/
noncomputable def fanAboveHumpEqualOver (x₁ x₂ y₁ y₂ : ℝ) : ℝ := x₁ + x₂ + min (2 * y₂) (x₁ + x₂ + y₁ + y₂)

/-- `s`, `a`, back to `s`, `d`: what the robot pays if it turns at `a`. -/
noncomputable def fanAboveHumpEqualBack (x₁ x₂ y₁ y₂ : ℝ) : ℝ := 2 * x₁ + y₁ + min y₂ (y₁ + x₁ + x₂)

open Classical in
/-- **The price of a rule**: `S` decides the first link, `D` or `D'` whether the robot goes on to `t`. -/
noncomputable def fanAboveHumpEqualPay (S : ℝ → ℝ → Prop) (D D' : ℝ → ℝ → ℝ → Prop) (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  if S x₁ y₁ then (if D x₁ x₂ y₁ then fanAboveHumpEqualOver x₁ x₂ y₁ y₂ else fanAboveHumpEqualBack x₁ x₂ y₁ y₂)
  else if D' y₁ y₂ x₁ then fanAboveHumpEqualOver y₁ y₂ x₁ x₂ else fanAboveHumpEqualBack y₁ y₂ x₁ x₂

/-- What every tour from `s` to the opposite node `t` pays. -/
def FanAboveHumpEqualLeast (x₁ x₂ y₁ y₂ Q : ℝ) : Prop := y₁ + y₂ + 2 * x₁ ≤ Q ∨ y₁ + y₂ + 2 * x₂ ≤ Q ∨ x₁ + x₂ + 2 * y₁ ≤ Q ∨ x₁ + x₂ + 2 * y₂ ≤ Q

/-- What every tour between the ends of the link `z` pays, if the other links are `p`, `q`, `r` in this order. -/
def FanAboveHumpEqualRound (z p q r Q : ℝ) : Prop := p + q + r ≤ Q ∨ z + 2 * (p + q) ≤ Q ∨ z + 2 * (q + r) ≤ Q ∨ z + 2 * (p + r) ≤ Q

variable {x₁ x₂ y₁ y₂ z p q r Q : ℝ}

/-- **The short link is at `s`**: the cheaper link first, and always back. -/
theorem fanAboveHumpEqual_near (a1 : 1 ≤ x₁ ∧ x₁ ≤ 15 / 4) (a2 : 1 ≤ x₂ ∧ x₂ ≤ 15 / 4) (b1 : 0 ≤ y₁ ∧ y₁ ≤ 15 / 4) (b2 : 1 ≤ y₂ ∧ y₂ ≤ 15 / 4) (o : FanAboveHumpEqualLeast x₁ x₂ y₁ y₂ Q) :
    fanAboveHumpEqualPay (fun x y => x ≤ y) (fun _ _ _ => False) (fun _ _ _ => False) x₁ x₂ y₁ y₂ ≤ 19 / 10 * Q := by
  obtain ⟨a1, a1'⟩ := a1
  obtain ⟨a2, a2'⟩ := a2
  obtain ⟨b1, b1'⟩ := b1
  obtain ⟨b2, b2'⟩ := b2
  unfold fanAboveHumpEqualPay fanAboveHumpEqualBack
  beta_reduce
  by_cases c : x₁ ≤ y₁
  · rw [ite_eq_left c, ite_eq_right not_false]
    have m1 := min_le_left y₂ (y₁ + x₁ + x₂)
    have m2 := min_le_right y₂ (y₁ + x₁ + x₂)
    rcases o with o | o | o | o <;> linarith
  · rw [ite_eq_right c, ite_eq_right not_false]
    rw [not_le] at c
    have m1 := min_le_left x₂ (x₁ + y₁ + y₂)
    have m2 := min_le_right x₂ (x₁ + y₁ + y₂)
    rcases o with o | o | o | o <;> linarith

/-- **The short link is at `t`**, behind `a`: to `a` and on if `3/2 x₁ < y₁`; if not, to `d`, and from there on to `t` if `y₂ + 2 ≤ 2 x₁`, otherwise back. -/
theorem fanAboveHumpEqual_far (a1 : 1 ≤ x₁ ∧ x₁ ≤ 15 / 4) (a2 : 0 ≤ x₂ ∧ x₂ ≤ 15 / 4) (b1 : 1 ≤ y₁ ∧ y₁ ≤ 15 / 4) (b2 : 1 ≤ y₂ ∧ y₂ ≤ 15 / 4) (o : FanAboveHumpEqualLeast x₁ x₂ y₁ y₂ Q) :
    fanAboveHumpEqualPay (fun x y => 3 / 2 * x < y) (fun _ _ _ => True) (fun _ y' x => y' + 2 ≤ 2 * x) x₁ x₂ y₁ y₂ ≤ 19 / 10 * Q := by
  obtain ⟨a1, a1'⟩ := a1
  obtain ⟨a2, a2'⟩ := a2
  obtain ⟨b1, b1'⟩ := b1
  obtain ⟨b2, b2'⟩ := b2
  unfold fanAboveHumpEqualPay
  beta_reduce
  by_cases c : 3 / 2 * x₁ < y₁
  · rw [ite_eq_left c, ite_eq_left trivial]
    unfold fanAboveHumpEqualOver
    have m1 := min_le_left (2 * y₂) (x₁ + x₂ + y₁ + y₂)
    have m2 := min_le_right (2 * y₂) (x₁ + x₂ + y₁ + y₂)
    rcases o with o | o | o | o <;> linarith
  · rw [ite_eq_right c]
    rw [not_lt] at c
    by_cases k : y₂ + 2 ≤ 2 * x₁
    · rw [ite_eq_left k]
      unfold fanAboveHumpEqualOver
      have m1 := min_le_left (2 * x₂) (y₁ + y₂ + x₁ + x₂)
      have m2 := min_le_right (2 * x₂) (y₁ + y₂ + x₁ + x₂)
      rcases o with o | o | o | o <;> linarith
    · rw [ite_eq_right k]
      rw [not_le] at k
      unfold fanAboveHumpEqualBack
      have m1 := min_le_left x₂ (x₁ + y₁ + y₂)
      have m2 := min_le_right x₂ (x₁ + y₁ + y₂)
      rcases o with o | o | o | o <;> linarith

/-- **`s` and `t` are neighbours**: the walk over the three other links, if at most one of the four links is below `1`. -/
theorem fanAboveHumpEqual_beside (z0 : 0 ≤ z) (p0 : 0 ≤ p ∧ p ≤ 15 / 4) (q0 : 0 ≤ q ∧ q ≤ 15 / 4) (r0 : 0 ≤ r ∧ r ≤ 15 / 4) (h : (1 ≤ z ∧ 1 ≤ p ∧ 1 ≤ q) ∨ (1 ≤ z ∧ 1 ≤ q ∧ 1 ≤ r) ∨ (1 ≤ z ∧ 1 ≤ p ∧ 1 ≤ r) ∨ (1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r)) (o : FanAboveHumpEqualRound z p q r Q) :
    p + q + r ≤ 19 / 10 * Q := by
  obtain ⟨p0, p1⟩ := p0
  obtain ⟨q0, q1⟩ := q0
  obtain ⟨r0, r1⟩ := r0
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases o with o | o | o | o <;> linarith

/-- Passages with the parities of a tour between opposite nodes. -/
theorem fanAboveHumpEqual_least {i₁ i₂ j₁ j₂ : ℕ} (h1 : i₁ ≤ 2) (h2 : i₂ ≤ 2) (h3 : j₁ ≤ 2) (h4 : j₂ ≤ 2) (p1 : (i₁ + i₂) % 2 = 0) (p2 : (j₁ + j₂) % 2 = 0) (p3 : (i₁ + j₁) % 2 = 1) (z1 : i₁ + i₂ ≠ 0) (z2 : j₁ + j₂ ≠ 0)
    (a2 : 0 ≤ x₂) (b2 : 0 ≤ y₂) (h : (i₁ : ℝ) * x₁ + i₂ * x₂ + j₁ * y₁ + j₂ * y₂ ≤ Q) : FanAboveHumpEqualLeast x₁ x₂ y₁ y₂ Q := by
  unfold FanAboveHumpEqualLeast
  interval_cases i₁ <;> interval_cases i₂ <;> first | omega | skip
  all_goals interval_cases j₁ <;> interval_cases j₂ <;> first | omega | skip
  all_goals push_cast at h
  all_goals first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Passages with the parities of a tour between neighbours. -/
theorem fanAboveHumpEqual_round {k i j l : ℕ} (h1 : k ≤ 2) (h2 : i ≤ 2) (h3 : j ≤ 2) (h4 : l ≤ 2) (p1 : (i + j) % 2 = 0) (p2 : (j + l) % 2 = 0) (p3 : (k + i) % 2 = 1) (z1 : i + j ≠ 0) (z2 : j + l ≠ 0) (z3 : i + l ≠ 0)
    (a1 : 0 ≤ z) (a2 : 0 ≤ p) (b1 : 0 ≤ q) (b2 : 0 ≤ r) (h : (k : ℝ) * z + i * p + j * q + l * r ≤ Q) : FanAboveHumpEqualRound z p q r Q := by
  unfold FanAboveHumpEqualRound
  interval_cases i <;> interval_cases j <;> first | omega | skip
  all_goals interval_cases l <;> interval_cases k <;> first | omega | skip
  all_goals push_cast at h
  all_goals first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))

end Numbers

/-! ## One gap: the plans -/

section Square

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {p a q d : V} {Kn : (Sym2 V → ℝ) → Prop}

/-- **On to `t`** from `a`, when the other link at `s` is known. -/
theorem fanAboveHumpEqual_over (h1 : BranchLink G B p a) (h2 : BranchLink G B a q) (h3 : BranchLink G B p d) (h4 : BranchLink G B d q) {η : ℝ} (hη : ∀ w, Kn w → w s(p, d) = η) :
    FanAboveEndPlan G B Kn a q (fun v => v = q ∨ v = d) fun w => w s(a, q) + min (2 * w s(d, q)) (w s(p, a) + w s(a, q) + w s(p, d) + w s(d, q)) := by
  have L1 : LooksWay G B q q [q, d, q] := (rungs_pair (looks_symm h4)).glue (rungs_pair h4)
  have L2 : LooksWay G B q q [q, a, p, d, q] := (rungs_pair (looks_symm h2)).glue ((rungs_pair (looks_symm h1)).glue ((rungs_pair h3).glue (rungs_pair h4)))
  refine fanAboveEnd_after (rungs_pair h2) (U₁ := fun v => v = q ∨ v = d) (fun ν => ?_) fun v hv => Or.inr hv
  have seen : ∀ w : Sym2 V → ℝ, (Kn w ∧ ∀ e, (∃ x ∈ [a, q], x ∈ e) → w e = ν e) → w s(p, a) = ν s(p, a) ∧ w s(a, q) = ν s(a, q) ∧ w s(d, q) = ν s(d, q) ∧ w s(p, d) = η := fun w hw =>
    ⟨hw.2 _ ⟨a, by simp, by simp⟩, hw.2 _ ⟨a, by simp, by simp⟩, hw.2 _ ⟨q, by simp, by simp⟩, hη w hw.1⟩
  by_cases c : 2 * ν s(d, q) ≤ ν s(p, a) + ν s(a, q) + η + ν s(d, q)
  · refine fanAboveEnd_fixed L1 (fun v hv => by rcases hv with rfl | rfl <;> simp) fun w hw => ?_
    obtain ⟨e1, e2, e3, e4⟩ := seen w hw
    have m : min (2 * w s(d, q)) (w s(p, a) + w s(a, q) + w s(p, d) + w s(d, q)) = 2 * w s(d, q) := min_eq_left (by rw [e1, e2, e3, e4]; exact c)
    have s1 : w s(q, d) = w s(d, q) := congrArg w Sym2.eq_swap
    have t : walkWeight w [q, d, q] = w s(q, d) + w s(d, q) := by simp [walkWeight]
    rw [t, rungs_pair_weight, m, s1]; linarith
  · refine fanAboveEnd_fixed L2 (fun v hv => by rcases hv with rfl | rfl <;> simp) fun w hw => ?_
    obtain ⟨e1, e2, e3, e4⟩ := seen w hw
    have m : min (2 * w s(d, q)) (w s(p, a) + w s(a, q) + w s(p, d) + w s(d, q)) = w s(p, a) + w s(a, q) + w s(p, d) + w s(d, q) := min_eq_right (by rw [e1, e2, e3, e4]; exact (not_le.1 c).le)
    have s1 : w s(q, a) = w s(a, q) := congrArg w Sym2.eq_swap
    have s2 : w s(a, p) = w s(p, a) := congrArg w Sym2.eq_swap
    have t : walkWeight w [q, a, p, d, q] = w s(q, a) + (w s(a, p) + (w s(p, d) + w s(d, q))) := by simp [walkWeight]
    rw [t, rungs_pair_weight, m, s1, s2]; linarith

/-- **Back** from `a` over `s` to `d`, and then the cheaper way to `t`. -/
theorem fanAboveHumpEqual_back (h1 : BranchLink G B p a) (h2 : BranchLink G B a q) (h3 : BranchLink G B p d) (h4 : BranchLink G B d q) :
    FanAboveEndPlan G B Kn a q (fun v => v = q ∨ v = d) fun w => w s(p, a) + w s(p, d) + min (w s(d, q)) (w s(p, d) + w s(p, a) + w s(a, q)) := by
  have L0 : LooksWay G B a d [a, p, d] := (rungs_pair (looks_symm h1)).glue (rungs_pair h3)
  have L2 : LooksWay G B d q [d, p, a, q] := (rungs_pair (looks_symm h3)).glue ((rungs_pair h1).glue (rungs_pair h2))
  have t0 : ∀ w : Sym2 V → ℝ, walkWeight w [a, p, d] = w s(p, a) + w s(p, d) := fun w => by
    have s2 : w s(a, p) = w s(p, a) := congrArg w Sym2.eq_swap
    have t : walkWeight w [a, p, d] = w s(a, p) + w s(p, d) := by simp [walkWeight]
    rw [t, s2]
  refine fanAboveEnd_after L0 (U₁ := fun v => v = q) (fun ν => ?_) fun v hv => by rcases hv with rfl | rfl <;> simp
  have seen : ∀ w : Sym2 V → ℝ, (Kn w ∧ ∀ e, (∃ x ∈ [a, p, d], x ∈ e) → w e = ν e) → w s(p, a) = ν s(p, a) ∧ w s(a, q) = ν s(a, q) ∧ w s(d, q) = ν s(d, q) ∧ w s(p, d) = ν s(p, d) := fun w hw =>
    ⟨hw.2 _ ⟨a, by simp, by simp⟩, hw.2 _ ⟨a, by simp, by simp⟩, hw.2 _ ⟨d, by simp, by simp⟩, hw.2 _ ⟨p, by simp, by simp⟩⟩
  by_cases c : ν s(d, q) ≤ ν s(p, d) + ν s(p, a) + ν s(a, q)
  · refine fanAboveEnd_fixed (rungs_pair h4) (fun v hv => by rcases hv with rfl; simp) fun w hw => ?_
    obtain ⟨e1, e2, e3, e4⟩ := seen w hw
    have m : min (w s(d, q)) (w s(p, d) + w s(p, a) + w s(a, q)) = w s(d, q) := min_eq_left (by rw [e1, e2, e3, e4]; exact c)
    rw [t0, rungs_pair_weight, m]; linarith
  · refine fanAboveEnd_fixed L2 (fun v hv => by rcases hv with rfl; simp) fun w hw => ?_
    obtain ⟨e1, e2, e3, e4⟩ := seen w hw
    have m : min (w s(d, q)) (w s(p, d) + w s(p, a) + w s(a, q)) = w s(p, d) + w s(p, a) + w s(a, q) := min_eq_right (by rw [e1, e2, e3, e4]; exact (not_le.1 c).le)
    have s1 : w s(d, p) = w s(p, d) := congrArg w Sym2.eq_swap
    have t : walkWeight w [d, p, a, q] = w s(d, p) + (w s(p, a) + w s(a, q)) := by simp [walkWeight]
    rw [t0, t, m, s1]; linarith

open Classical in
/-- First to `a`, then on or back. -/
theorem fanAboveHumpEqual_first (h1 : BranchLink G B p a) (h2 : BranchLink G B a q) (h3 : BranchLink G B p d) (h4 : BranchLink G B d q) (D : ℝ → ℝ → ℝ → Prop) :
    FanAboveEndPlan G B Kn p q (fun v => v = p ∨ v = a ∨ v = q ∨ v = d) fun w => if D (w s(p, a)) (w s(a, q)) (w s(p, d)) then fanAboveHumpEqualOver (w s(p, a)) (w s(a, q)) (w s(p, d)) (w s(d, q)) else fanAboveHumpEqualBack (w s(p, a)) (w s(a, q)) (w s(p, d)) (w s(d, q)) := by
  refine fanAboveEnd_after (rungs_pair h1) (U₁ := fun v => v = q ∨ v = d) (fun ν => ?_) fun v hv => by
    rcases hv with rfl | rfl | hv
    exacts [Or.inl (by simp), Or.inl (by simp), Or.inr hv]
  have seen : ∀ w : Sym2 V → ℝ, (Kn w ∧ ∀ e, (∃ x ∈ [p, a], x ∈ e) → w e = ν e) → w s(p, a) = ν s(p, a) ∧ w s(a, q) = ν s(a, q) ∧ w s(p, d) = ν s(p, d) := fun w hw =>
    ⟨hw.2 _ ⟨a, by simp, by simp⟩, hw.2 _ ⟨a, by simp, by simp⟩, hw.2 _ ⟨p, by simp, by simp⟩⟩
  by_cases c : D (ν s(p, a)) (ν s(a, q)) (ν s(p, d))
  · refine (fanAboveHumpEqual_over h1 h2 h3 h4 (η := ν s(p, d)) fun w hw => (seen w hw).2.2).mono (fun w hw => hw) (fun v hv => hv) fun w hw => ?_
    obtain ⟨e1, e2, e3⟩ := seen w hw
    have c' : D (w s(p, a)) (w s(a, q)) (w s(p, d)) := by rw [e1, e2, e3]; exact c
    rw [ite_eq_left c', rungs_pair_weight]
    unfold fanAboveHumpEqualOver
    linarith
  · refine (fanAboveHumpEqual_back h1 h2 h3 h4).mono (fun w hw => hw) (fun v hv => hv) fun w hw => ?_
    obtain ⟨e1, e2, e3⟩ := seen w hw
    have c' : ¬ D (w s(p, a)) (w s(a, q)) (w s(p, d)) := by rw [e1, e2, e3]; exact c
    rw [ite_eq_right c', rungs_pair_weight]
    unfold fanAboveHumpEqualBack
    linarith

/-- **The rule between opposite nodes `p`, `q`** of a cycle `p a q d`, as a plan. -/
theorem fanAboveHumpEqual_square (h1 : BranchLink G B p a) (h2 : BranchLink G B a q) (h3 : BranchLink G B p d) (h4 : BranchLink G B d q) (S : ℝ → ℝ → Prop) (D D' : ℝ → ℝ → ℝ → Prop) :
    FanAboveEndPlan G B Kn p q (fun v => v = p ∨ v = a ∨ v = q ∨ v = d) fun w => fanAboveHumpEqualPay S D D' (w s(p, a)) (w s(a, q)) (w s(p, d)) (w s(d, q)) := by
  have L : LooksWay G B p p [p] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact h1.2.1⟩
  have t : ∀ w : Sym2 V → ℝ, walkWeight w [p] = 0 := fun w => by simp [walkWeight]
  refine fanAboveEnd_after L (U₁ := fun v => v = p ∨ v = a ∨ v = q ∨ v = d) (fun ν => ?_) fun v hv => Or.inr hv
  have seen : ∀ w : Sym2 V → ℝ, (Kn w ∧ ∀ e, (∃ x ∈ [p], x ∈ e) → w e = ν e) → w s(p, a) = ν s(p, a) ∧ w s(p, d) = ν s(p, d) := fun w hw =>
    ⟨hw.2 _ ⟨p, by simp, by simp⟩, hw.2 _ ⟨p, by simp, by simp⟩⟩
  by_cases c : S (ν s(p, a)) (ν s(p, d))
  · refine (fanAboveHumpEqual_first h1 h2 h3 h4 D).mono (fun w hw => hw) (fun v hv => hv) fun w hw => le_of_eq ?_
    obtain ⟨e1, e2⟩ := seen w hw
    have c' : S (w s(p, a)) (w s(p, d)) := by rw [e1, e2]; exact c
    unfold fanAboveHumpEqualPay
    rw [t, sub_zero, ite_eq_left c']
  · refine (fanAboveHumpEqual_first h3 h4 h1 h2 D').mono (fun w hw => hw) (fun v hv => by tauto) fun w hw => le_of_eq ?_
    obtain ⟨e1, e2⟩ := seen w hw
    have c' : ¬ S (w s(p, a)) (w s(p, d)) := by rw [e1, e2]; exact c
    unfold fanAboveHumpEqualPay
    rw [t, sub_zero, ite_eq_right c']

end Square

/-! ## One gap: the tours -/

section Tours

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {b b' h : Bool} {x y : ℕ} {w : Sym2 V → ℝ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {s t : Bool × ℕ} {Q : List V} {Ok : (Sym2 V → ℝ) → Prop}

/-- **The passages of a tour of the ladder with one gap**: no node is left out, the two rungs or the two side links are not both unused, and the parities. -/
theorem fanAboveHumpEqual_passages (u : FanAboveHumpUse 1 s t m n) : n 0 + n 1 ≠ 0 ∧ m false 0 + m true 0 ≠ 0 ∧ (∀ a, ∀ i ≤ 1, n i + m a 0 ≠ 0) ∧ ∀ a, ∀ i ≤ 1, (n i + m a 0 + (if (a, i) = s then 1 else 0) + if (a, i) = t then 1 else 0) % 2 = 0 := by
  have o : ∀ a, m a 1 = 0 := fun a => by
    by_contra k
    exact absurd (u.inside.1 a 1 k) (by omega)
  have j0 : ∀ a j, m a j ≠ 0 → j = 0 := fun a j k => by
    have := u.inside.1 a j k
    omega
  refine ⟨fun k => ?_, fun k => ?_, fun a i hi k => ?_, fun a i hi => ?_⟩
  · have cl : FanStatesClosed m n (fun a _ => a = true) := ⟨fun _ _ _ => Iff.rfl, fun i hi => by
      exfalso
      have h1 := u.inside.2 i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega⟩
    have r : false = true := (u.all _ cl false 0 true 0 (by omega) (by omega)).2 rfl
    exact Bool.false_ne_true r
  · have cl : FanStatesClosed m n (fun _ i => i = 0) := ⟨fun a j hj => by
      exfalso
      obtain rfl := j0 a j hj
      cases a <;> omega, fun _ _ => Iff.rfl⟩
    have r : (1 : ℕ) = 0 := (u.all _ cl false 0 false 1 (by omega) (by omega)).1 rfl
    omega
  · have cl : FanStatesClosed m n (fun a' i' => a' = a ∧ i' = i) := ⟨fun a' j hj => by
      obtain rfl := j0 a' j hj
      constructor <;> (rintro ⟨rfl, -⟩; exfalso; omega), fun i' hi' => by
      constructor <;> (rintro ⟨-, rfl⟩; exfalso; omega)⟩
    have r : (!a) = a ∧ i = i := (u.all _ cl a i (!a) i hi hi).1 ⟨rfl, rfl⟩
    cases a <;> simp at r
  · have k := Nat.even_iff.1 (u.even (a, i))
    have k' : fanStatesDeg m n (a, i) = n i + m a 0 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [fanStatesDeg, o]
    rw [k'] at k
    exact k

omit [DecidableEq V] in
/-- The price of the passages. -/
theorem fanAboveHumpEqual_cost (hxy : x + y = 1) (b : Bool) : fanStatesCost 1 c w m n = m b 0 * rungsSide c w b 0 + m (!b) 0 * rungsSide c w (!b) 0 + n x * rungsRung c w x + n y * rungsRung c w y := by
  unfold fanStatesCost
  rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;> simp only [Bool.not_true, Bool.not_false] <;> ring

omit [DecidableEq V] in
/-- The four weights are not negative. -/
theorem fanAboveHumpEqual_nonneg (H : RungsLadder G B 1 c) (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) : (∀ i ≤ 1, 0 ≤ rungsRung c w i) ∧ ∀ a, 0 ≤ rungsSide c w a 0 :=
  ⟨fun _ hi => nn _ _ (H.rung false hi), fun a => nn _ _ (H.side a one_pos)⟩

/-- **Tours between opposite nodes.** -/
theorem fanAboveHumpEqual_opposite (H : RungsLadder G B 1 c) (hxy : x + y = 1) (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hQ : ModesTour G B (c b x) (c (!b) y) Q) :
    FanAboveHumpEqualLeast (rungsRung c w x) (rungsSide c w (!b) 0) (rungsSide c w b 0) (rungsRung c w y) (walkWeight w Q) := by
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H (by omega) (by omega) hQ
  obtain ⟨-, -, z3, z4⟩ := fanAboveHumpEqual_passages u
  have cost := hc w nn
  rw [fanAboveHumpEqual_cost hxy b] at cost
  obtain ⟨r0, s0⟩ := fanAboveHumpEqual_nonneg H nn
  have q1 := z4 (!b) x (by omega)
  have q2 := z4 b y (by omega)
  have q3 := z4 b x (by omega)
  have z5 := z3 b y (by omega)
  have p : (n x + m (!b) 0) % 2 = 0 ∧ (m b 0 + n y) % 2 = 0 ∧ (n x + m b 0) % 2 = 1 := by
    rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;> simp at q1 q2 q3 ⊢ <;> omega
  exact fanAboveHumpEqual_least (n2 x) (m2 _ 0) (m2 _ 0) (n2 y) p.1 p.2.1 p.2.2 (z3 (!b) x (by omega)) (by omega) (s0 _) (r0 y (by omega)) (by linarith)

/-- **Tours between the two nodes of a column.** -/
theorem fanAboveHumpEqual_column (H : RungsLadder G B 1 c) (hxy : x + y = 1) (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hQ : ModesTour G B (c b x) (c (!b) x) Q) :
    FanAboveHumpEqualRound (rungsRung c w x) (rungsSide c w b 0) (rungsRung c w y) (rungsSide c w (!b) 0) (walkWeight w Q) := by
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H (by omega) (by omega) hQ
  obtain ⟨-, z2, z3, z4⟩ := fanAboveHumpEqual_passages u
  have cost := hc w nn
  rw [fanAboveHumpEqual_cost hxy b] at cost
  obtain ⟨r0, s0⟩ := fanAboveHumpEqual_nonneg H nn
  have q1 := z4 (!b) y (by omega)
  have q2 := z4 b y (by omega)
  have q3 := z4 b x (by omega)
  have z5 := z3 b y (by omega)
  have z7 : m b 0 + m (!b) 0 ≠ 0 := by cases b <;> simp only [Bool.not_true, Bool.not_false] <;> omega
  have p : (m b 0 + n y) % 2 = 0 ∧ (n y + m (!b) 0) % 2 = 0 ∧ (n x + m b 0) % 2 = 1 := by
    rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;> simp at q1 q2 q3 ⊢ <;> omega
  exact fanAboveHumpEqual_round (n2 x) (m2 _ 0) (n2 y) (m2 _ 0) p.1 p.2.1 p.2.2 (by omega) (z3 (!b) y (by omega)) z7 (r0 x (by omega)) (s0 _) (r0 y (by omega)) (s0 _) (by linarith)

/-- **Tours between the two nodes of a side.** -/
theorem fanAboveHumpEqual_row (H : RungsLadder G B 1 c) (hxy : x + y = 1) (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hQ : ModesTour G B (c b x) (c b y) Q) :
    FanAboveHumpEqualRound (rungsSide c w b 0) (rungsRung c w x) (rungsSide c w (!b) 0) (rungsRung c w y) (walkWeight w Q) := by
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H (by omega) (by omega) hQ
  obtain ⟨z1, -, z3, z4⟩ := fanAboveHumpEqual_passages u
  have cost := hc w nn
  rw [fanAboveHumpEqual_cost hxy b] at cost
  obtain ⟨r0, s0⟩ := fanAboveHumpEqual_nonneg H nn
  have q1 := z4 (!b) x (by omega)
  have q2 := z4 (!b) y (by omega)
  have q3 := z4 b x (by omega)
  have z5 := z3 (!b) y (by omega)
  have z7 : n x + n y ≠ 0 := by rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have p : (n x + m (!b) 0) % 2 = 0 ∧ (m (!b) 0 + n y) % 2 = 0 ∧ (m b 0 + n x) % 2 = 1 := by
    rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;> simp at q1 q2 q3 ⊢ <;> omega
  exact fanAboveHumpEqual_round (m2 _ 0) (n2 x) (m2 _ 0) (n2 y) p.1 p.2.1 p.2.2 (z3 (!b) x (by omega)) (by omega) z7 (s0 _) (r0 x (by omega)) (s0 _) (r0 y (by omega)) (by linarith)

omit [DecidableEq V] in
/-- The side link between the two columns, from either end, and its weight. -/
theorem fanAboveHumpEqual_side (H : RungsLadder G B 1 c) (hxy : x + y = 1) (a : Bool) : BranchLink G B (c a x) (c a y) ∧ ∀ w : Sym2 V → ℝ, w s(c a x, c a y) = rungsSide c w a 0 := by
  rcases (show x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨H.side a one_pos, fun _ => rfl⟩
  · exact ⟨looks_symm (H.side a one_pos), fun w => congrArg w Sym2.eq_swap⟩

omit [DecidableEq V] in
/-- The four nodes. -/
theorem fanAboveHumpEqual_nodes (H : RungsLadder G B 1 c) (hxy : x + y = 1) (b : Bool) {v : V} (hv : v ∈ B) : v = c b x ∨ v = c (!b) x ∨ v = c (!b) y ∨ v = c b y := by
  obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
  have h1 : a = b ∨ a = !b := by cases a <;> cases b <;> simp
  have h2 : j = x ∨ j = y := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp

omit [DecidableEq V] in
/-- A plan with a price is a plan with a ratio. -/
theorem fanAboveHumpEqual_modes {p q : V} {U : V → Prop} {C : (Sym2 V → ℝ) → ℝ} {β : ℝ} (P : FanAboveEndPlan G B (fun _ => True) p q U C) (hU : ∀ v ∈ B, U v) (hC : ∀ w, Ok w → ∀ Q, ModesTour G B p q Q → C w ≤ β * walkWeight w Q) : ∃ W, ModesPlan G Ok B p q β W := by
  obtain ⟨W, w1, w2⟩ := P
  exact ⟨W, w1, fun w => (w2 w).1.tour fun v hv => (w2 w).2.1 v (hU v hv), fun w hw Q hQ => ((w2 w).2.2 trivial).trans (hC w hw Q hQ)⟩

/-- **The plan for one gap**: rungs and the side link on the side `!h` between `1` and `15/4`, the side link on the side `h` between `0` and `15/4`; `s`, `t` any two different nodes; ratio at most `19/10`. -/
theorem fanAboveHumpEqual_one_plan (H : RungsLadder G B 1 c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h1 : ∀ w, Ok w → ∀ i ≤ 1, 1 ≤ rungsRung c w i ∧ rungsRung c w i ≤ 15 / 4) (h2 : ∀ w, Ok w → ∀ a, 0 ≤ rungsSide c w a 0 ∧ rungsSide c w a 0 ≤ 15 / 4) (h3 : ∀ w, Ok w → ∀ a, a ≠ h → 1 ≤ rungsSide c w a 0)
    (hx : x ≤ 1) (hy : y ≤ 1) (hne : (b, x) ≠ (b', y)) : ∃ W, ModesPlan G Ok B (c b x) (c b' y) (19 / 10) W := by
  have hb : b' = b ∨ b' = !b := by cases b <;> cases b' <;> simp
  have hh : ∀ a : Bool, a ≠ h ∨ (!a) ≠ h := fun a => by cases a <;> cases h <;> simp
  by_cases e : x = y
  · -- one column
    subst e
    have hb' : b' = !b := by
      rcases hb with hb | hb
      · exact absurd (by rw [hb]) hne
      · exact hb
    rw [hb']
    obtain ⟨z, hz⟩ : ∃ z, x + z = 1 := ⟨1 - x, by omega⟩
    have hz1 : z ≤ 1 := by omega
    obtain ⟨l1, v1⟩ := fanAboveHumpEqual_side H hz b
    obtain ⟨l3, v3⟩ := fanAboveHumpEqual_side H (show z + x = 1 by omega) (!b)
    have L : LooksWay G B (c b x) (c (!b) x) [c b x, c b z, c (!b) z, c (!b) x] := (rungs_pair l1).glue ((rungs_pair (H.rung b hz1)).glue (rungs_pair l3))
    refine fanAboveHumpEqual_modes (fanAboveEnd_fixed (Kn := fun _ => True) (U := fun v => v ∈ B) (C := fun w => walkWeight w [c b x, c b z, c (!b) z, c (!b) x]) L (fun v hv => ?_) fun w _ => le_rfl) (fun v hv => hv) fun w hw Q hQ => ?_
    · rcases fanAboveHumpEqual_nodes H hz b hv with k | k | k | k <;> rw [k] <;> simp
    · have t : walkWeight w [c b x, c b z, c (!b) z, c (!b) x] = rungsSide c w b 0 + rungsRung c w z + rungsSide c w (!b) 0 := by
        rw [← v1 w, ← v3 w, ← rungs_rung (c := c) w b z]; simp [walkWeight, add_assoc]
      have r1 := h1 w hw x hx
      have r2 := h1 w hw z hz1
      rw [t]
      refine fanAboveHumpEqual_beside (by linarith [r1.1]) (h2 w hw b) ⟨by linarith [r2.1], r2.2⟩ (h2 w hw _) ?_ (fanAboveHumpEqual_column H hz (nn w hw) hQ)
      rcases hh b with k | k
      · exact Or.inl ⟨r1.1, h3 w hw _ k, r2.1⟩
      · exact Or.inr (Or.inl ⟨r1.1, r2.1, h3 w hw _ k⟩)
  have hxy : x + y = 1 := by omega
  obtain ⟨l1, v1⟩ := fanAboveHumpEqual_side H hxy b
  obtain ⟨l2, v2⟩ := fanAboveHumpEqual_side H hxy (!b)
  rcases hb with hb | hb
  · -- one side
    rw [hb]
    have L : LooksWay G B (c b x) (c b y) [c b x, c (!b) x, c (!b) y, c b y] := (rungs_pair (H.rung b hx)).glue ((rungs_pair l2).glue (rungs_pair (looks_symm (H.rung b hy))))
    refine fanAboveHumpEqual_modes (fanAboveEnd_fixed (Kn := fun _ => True) (U := fun v => v ∈ B) (C := fun w => walkWeight w [c b x, c (!b) x, c (!b) y, c b y]) L (fun v hv => ?_) fun w _ => le_rfl) (fun v hv => hv) fun w hw Q hQ => ?_
    · rcases fanAboveHumpEqual_nodes H hxy b hv with k | k | k | k <;> rw [k] <;> simp
    · have s1 : w s(c (!b) y, c b y) = rungsRung c w y := by rw [← rungs_rung (c := c) w b y]; exact congrArg w Sym2.eq_swap
      have t : walkWeight w [c b x, c (!b) x, c (!b) y, c b y] = rungsRung c w x + rungsSide c w (!b) 0 + rungsRung c w y := by
        rw [← v2 w, ← s1, ← rungs_rung (c := c) w b x]; simp [walkWeight, add_assoc]
      have r1 := h1 w hw x hx
      have r2 := h1 w hw y hy
      rw [t]
      refine fanAboveHumpEqual_beside (h2 w hw b).1 ⟨by linarith [r1.1], r1.2⟩ (h2 w hw _) ⟨by linarith [r2.1], r2.2⟩ ?_ (fanAboveHumpEqual_row H hxy (nn w hw) hQ)
      rcases hh b with k | k
      · exact Or.inr (Or.inr (Or.inl ⟨h3 w hw _ k, r1.1, r2.1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨r1.1, h3 w hw _ k, r2.1⟩))
  · -- opposite nodes
    rw [hb]
    have all : ∀ v ∈ B, v = c b x ∨ v = c (!b) x ∨ v = c (!b) y ∨ v = c b y := fun v hv => fanAboveHumpEqual_nodes H hxy b hv
    rcases hh b with k | k
    · -- the short link, if any, is at `t`
      refine fanAboveHumpEqual_modes (fanAboveHumpEqual_square (H.rung b hx) l2 l1 (H.rung b hy) (fun x y => 3 / 2 * x < y) (fun _ _ _ => True) fun _ y' x => y' + 2 ≤ 2 * x) all fun w hw Q hQ => ?_
      rw [v1 w, v2 w, rungs_rung (c := c) w b x, rungs_rung (c := c) w b y]
      exact fanAboveHumpEqual_far (h1 w hw x hx) (h2 w hw _) ⟨h3 w hw _ k, (h2 w hw _).2⟩ (h1 w hw y hy) (fanAboveHumpEqual_opposite H hxy (nn w hw) hQ)
    · -- it is at `s`
      refine fanAboveHumpEqual_modes (fanAboveHumpEqual_square (H.rung b hx) l2 l1 (H.rung b hy) (fun x y => x ≤ y) (fun _ _ _ => False) fun _ _ _ => False) all fun w hw Q hQ => ?_
      rw [v1 w, v2 w, rungs_rung (c := c) w b x, rungs_rung (c := c) w b y]
      exact fanAboveHumpEqual_near (h1 w hw x hx) ⟨h3 w hw _ k, (h2 w hw _).2⟩ (h2 w hw _) (h1 w hw y hy) (fanAboveHumpEqual_opposite H hxy (nn w hw) hQ)

end Tours

/-! ## One gap: the ratio -/

/-- **One gap, a second side link of any size** (`n = 1`): rungs and one side link have the lower end `1`, the other one, on the side `h`, any lower end `l` in `(0, 1]`; `1 ≤ θ ≤ 15/4`; `s` and `t` any two different nodes.  One rule has ratio at most `19/10` on all weights. -/
theorem fanAboveHumpEqual_one {θ l : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (l0 : 0 < l) (l1 : l ≤ 1) (h b b' : Bool) {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ 1 c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ 1, rungsRung c I.lo i = 1) ∧ rungsSide c I.lo h 0 = l ∧ rungsSide c I.lo (!h) 0 = 1 ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (19 / 10)) J ∧ ratio (fanAboveLastRule (19 / 10)) J ≤ 19 / 10 := by
  have pos : ∀ a : Bool, (0 : ℝ) < if h = a then l else 1 := fun a => by split_ifs; exacts [l0, one_pos]
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := 1) (r := fun _ => 1) (α := fun _ => if h = false then l else 1) (β := fun _ => if h = true then l else 1) (fun _ => one_pos) (fun _ => pos false) (fun _ => pos true) h1 hx hy hne
  have side : ∀ a, rungsSide c I.lo a 0 = if h = a then l else 1 := fun a => by
    cases a
    exacts [e3 0 one_pos, e2 0 one_pos]
  have other : ¬ h = !h := by cases h <;> simp
  refine ⟨I, c, H, hv, hhi, e1, by rw [side, ite_eq_left (show h = h from rfl)], by rw [side, ite_eq_right other], g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  obtain ⟨W, hW⟩ := fanAboveHumpEqual_one_plan (h := h) (b := b) (b' := b') (Ok := fun w => ∀ e ∈ I'.G.edgeSet, I'.lo e ≤ w e ∧ w e ≤ I'.hi e) H (fun w hw u v huv => (I'.lo_pos _ huv.1).le.trans (hw _ huv.1).1) (fun w hw i hi => by
      have a : I'.lo s(c false i, c true i) ≤ rungsRung c w i ∧ rungsRung c w i ≤ I'.hi s(c false i, c true i) := hw _ (H.rung false hi).1
      have a' : I'.lo s(c false i, c true i) = 1 := e1 i hi
      rw [hhi, a'] at a
      exact ⟨a.1, by linarith [a.2]⟩) (fun w hw a => by
      have k : I'.lo s(c a 0, c a (0 + 1)) ≤ rungsSide c w a 0 ∧ rungsSide c w a 0 ≤ I'.hi s(c a 0, c a (0 + 1)) := hw _ (H.side a one_pos).1
      have k' : I'.lo s(c a 0, c a (0 + 1)) = if h = a then l else 1 := side a
      have k1 := pos a
      have k2 : (if h = a then l else 1) ≤ 1 := by split_ifs; exacts [l1, le_rfl]
      rw [hhi, k'] at k
      exact ⟨k1.le.trans k.1, k.2.trans ((mul_le_mul h2 k2 k1.le (by norm_num)).trans (by norm_num))⟩) (fun w hw a ha => by
      have k : I'.lo s(c a 0, c a (0 + 1)) ≤ rungsSide c w a 0 := (hw _ (H.side a one_pos).1).1
      have k' : I'.lo s(c a 0, c a (0 + 1)) = if h = a then l else 1 := side a
      rw [k', ite_eq_right (Ne.symm ha)] at k
      exact k) hx hy hne
  rw [← g1, ← g2] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨W, opposite_global le_rfl hW fun w hw => hw⟩

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEqual
