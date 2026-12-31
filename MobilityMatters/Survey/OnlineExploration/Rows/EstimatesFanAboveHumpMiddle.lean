module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpFactor
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpAll
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs and side links `q ^ min(j, n - j)`, odd `n ≥ 3`, every real `q ≥ 103`, any two nodes, ratio `39/20` for all `ϑ ≤ 15/4`

Hub task #8094 (continues `EstimatesFanAboveHumpFactor`, #8075), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).
**Item (3) of the task** (odd `n`, large `q`, two gaps of the same size) **is proved in full**, for all odd `n ≥ 3`, all `s ≠ t`, with one constant, `39/20`.
**Items (1) and (2)** (even `n`, factors `2 < q < 37`) **are not treated.**

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  Upper ends are `ϑ` times the lower ends.

* `fanAboveHumpMiddle_all_pairs`: rungs and side links `q ^ min(j, n - j)`, `n ≥ 3` odd, `q ≥ 103`, `1 ≤ ϑ ≤ 15/4`: ratio at most `39/20`.
* `fanAboveHumpMiddle_all_pairs_below`: for `2 < ϑ < 941/251` this bound is `min(ϑ, 2) - 1/20`.
* `fanAboveHumpMiddle_shapes`: the same if only the sizes that matter are fixed: `n = 2 M + 1`, the side links of the gaps `M` and `M + 1` and the rung of column `M + 1` have the size `q ^ M`, the other side links any size in `(0, q ^ min(j, n - j)]`, the rungs of the columns `0` and `n` at most `1`, all other rungs anything; `27 ϑ ≤ q - 1`.
* `fanAboveHumpMiddle_plan`: any ladder with two heavy gaps next to each other, not only in the middle.

## The rule

Let `n = 2 M + 1`.  The ladder has four *zones*: `A`, the columns `0, …, M`; `B`, the columns `M + 2, …, n`; and the two nodes `P`, `P'` of column `M + 1`.  Five heavy links join them: `A P`, `A P'`, `P P'`, `P B`, `P' B`, all between `D = q ^ M` and `15/4 D`.  In a zone the robot always walks round, so that it visits the whole zone and can leave anywhere; this costs at most `D / 3`.

* `s, t` in `A`: `A P B`, then the cheaper of `B P' A` and `B P' P A`.
* `s` in `A`, `t = P`: `A P' B`, then the cheaper of `B P` and `B P' P`.
* `s` in `A`, `t` in `B`: from `A` over the cheaper link, say to `P`; then to `P'` over the rung or through `A`, whichever is cheaper; then the cheapest of `P' B`, `P' P B`, `P' A P B`.
* `s = P`, `t` in `A`: `P B P'`, then the cheaper of `P' A` and `P' P A`.
* `s = P`, `t = P'`, if `A P` is not dearer than `P B`: if the rung is not dearer than `A P`, then `P A P'` and the cheapest of `P' B P'`, `P' B P P'`, `P' P B P P'`; otherwise `P A P B P'`.
* All other pairs: read the ladder from its other end.

In the first, second and fourth case the bound `39/20` already holds for the first of the two ways (the inequalities do not use the comparison); the rule takes the cheaper one all the same.

## Proof

A tour is read as the numbers of passages (0, 1 or 2) of the five heavy links; they have the right parity at each zone, and join the zones (`fanAboveHumpMiddle_tour`).  For each such choice of numbers the bound is a linear inequality in the five weights (`fanAboveHumpMiddle_num_*`).  All these are proofs; nothing rests on a computation.

## By computation (no theorem rests on this)

Local Python programs, about 4 CPU-minutes: on the heavy links alone, with 12 values per link, the rules above stay at or below `1.82`; the exact game on the four zones, with 6 values per link, has the value `1.5` at most.

## Status

"Ladder" means `RungsLadder` with the columns `0, …, K` and `M + 2 ≤ K`; "admitted" means `FanAboveHumpMiddleOk`: weights `≥ 0`, the five heavy links in `[D, 15/4 D]`, nine times the way round each side at most `D`.

| source | Lean | status |
|---|---|---|
| (none) zones, their nodes, heavy links, prices and visits of a list of zones | `FanAboveHumpMiddleZone`, `fanAboveHumpMiddleIn`, `…Heavy`, `…Next`, `…Price`, `…Count`, `…Visits`, `…Chain`, `…Last` | DEFINED |
| (none) admitted weights; known weights; the cheapest tour | `FanAboveHumpMiddleOk`, `fanAboveHumpMiddleKnown`, `fanAboveHumpMiddleOpt` | DEFINED |
| (none) one visit of a zone; the link between two zones; a walk along a list of zones | `fanAboveHumpMiddle_visit`, `…_link`, `…_path` | PROVED (hypotheses: ladder, the nodes are in the zones; zones next to each other for the last two; the prices for admitted weights) |
| (none) each node is in a zone | `fanAboveHumpMiddle_cover` | PROVED (hypotheses: ladder, a node of the block) |
| (none) a stage of a plan; the last stage | `fanAboveHumpMiddle_go`, `…_fin` | PROVED (CONDITIONAL: a plan for the rest, for the first; the price, for the second; also ladder, admitted weights, a list of zones next to each other, the nodes still to be visited) |
| (none) the same prices for the same weights | `fanAboveHumpMiddle_price_eq`, `…_known_A`, `…_known_B`, `…_known_P` | PROVED (hypotheses: the five weights agree; the zone is known) |
| (none) sets of zones that no used link leaves | `fanAboveHumpMiddle_cut` | PROVED (hypotheses: passages of a tour, no used heavy link leads out) |
| (none) **a tour as passages of the heavy links** | `fanAboveHumpMiddle_tour` | PROVED (hypotheses: ladder, admitted, `x, y ≤ K`, a tour) |
| (none) **the inequalities** | `fanAboveHumpMiddle_num_AA`, `…_AP`, `…_AB`, `…_PA`, `…_PQ`, `…_PR` | PROVED (hypotheses: weights in `[D, 15/4 D]`, numbers at most 2 with parity and cuts; the choices of the rule: `e ≤ e'` for `…_AB`; `e ≤ f` and `r ≤ e` for `…_PQ`; `e ≤ f` and `e ≤ r` for `…_PR`) |
| (none) the cheapest tour: bounds; tours exist | `fanAboveHumpMiddle_opt_ge`, `…_nonneg`, `…_exists` | PROVED (hypotheses: a tour exists and the bound for each tour; weights `≥ 0`; ladder and a list of zones with all zones) |
| (none) **the five cases** | `fanAboveHumpMiddle_AA`, `…_AP`, `…_AB`, `…_PA`, `…_PQ`, `…_PR`, `…_PP` | PROVED (hypotheses: ladder, admitted, `x`, `y` in the zones of the name; the comparisons of the rule for `…_PQ`, `…_PR`) |
| (none) the ladder from its other end | `fanAboveHumpMiddle_turn_side`, `…_turn_ok` | PROVED (hypotheses: `j < K`; admitted, `M + 2 ≤ K`) |
| (none) **two heavy gaps, any two nodes** | `fanAboveHumpMiddle_plan` | PROVED (hypotheses: ladder, admitted, `x, y ≤ K`, two different nodes) |
| (none) **any light sizes** | `fanAboveHumpMiddle_shapes` | PROVED (hypotheses: `1 ≤ M`, `n = 2 M + 1`, `1 ≤ θ ≤ 15/4`, `27 θ ≤ q - 1`, lower ends `> 0` with the bounds stated above, `x, y ≤ n`, two different nodes) |
| (none) **item (3)** | `fanAboveHumpMiddle_all_pairs` | PROVED (hypotheses: `3 ≤ n` odd, `q ≥ 103`, `1 ≤ θ ≤ 15/4`, `x, y ≤ n`, two different nodes) |
| (none) the same as `min θ 2 - 1/20` | `fanAboveHumpMiddle_all_pairs_below` | PROVED (hypotheses: `3 ≤ n` odd, `q ≥ 103`, `2 < θ < 941/251`, `x, y ≤ n`, two different nodes) |
| (none) items (1), (2), and a family that forces `2` | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

1. **Items (1) and (2): even `n` and `2 < q < 37`** at `ϑ = 15/4`; `EstimatesFanAboveHumpFactor` has `q ≥ 37`, `EstimatesFanAboveHumpEvenBoth` has `q = 2`, `EstimatesFanAboveHumpFar` has `51/50 ≤ q ≤ 10` for `ϑ` slightly above `2`.
2. **Odd `n ≥ 3` and `q < 103`**, unless another file has it (`q = 2`; `51/50 ≤ q ≤ 10` for `ϑ` slightly above `2`).  The number `103` is not optimised.
3. `n = 1` (a cycle of four links), and `n = 0`.
4. `ϑ > 15/4`.
5. Heavy links of different sizes, or shorter than `q ^ M`; other rungs in column `M + 1`.
6. A lower bound for every rule at some `ϑ < 941/251`, or a family that forces ratios near `2`.
7. The case `s = t`.
8. Graphs that are not ladders; randomised algorithms; row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpMiddle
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpAll
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpFactor

/-! ### Zones -/

/-- **The four zones**: the columns before the middle column, those behind it, and its two nodes. -/
inductive FanAboveHumpMiddleZone | A | B | P (a : Bool)
  deriving DecidableEq

local notation "Zo" => FanAboveHumpMiddleZone

section Walks

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K M : ℕ} {c : Bool → ℕ → V} {D : ℝ} {x y : ℕ} {w ν : Sym2 V → ℝ}

/-- The nodes of a zone; the middle column is `M + 1`. -/
def fanAboveHumpMiddleIn (c : Bool → ℕ → V) (K M : ℕ) : Zo → V → Prop
  | .A, v => ∃ a, ∃ j ≤ M, v = c a j
  | .B, v => ∃ a j, M + 1 < j ∧ j ≤ K ∧ v = c a j
  | .P a, v => v = c a (M + 1)
/-- Zones next to each other. -/
def fanAboveHumpMiddleNext : Zo → Zo → Bool
  | .A, .P _ => true
  | .P _, .A => true
  | .B, .P _ => true
  | .P _, .B => true
  | .P a, .P b => b == !a
  | _, _ => false
/-- The weight of the heavy link between two zones. -/
def fanAboveHumpMiddleHeavy (c : Bool → ℕ → V) (M : ℕ) (w : Sym2 V → ℝ) : Zo → Zo → ℝ
  | .A, .P a => rungsSide c w a M
  | .P a, .A => rungsSide c w a M
  | .B, .P a => rungsSide c w a (M + 1)
  | .P a, .B => rungsSide c w a (M + 1)
  | .P _, .P _ => rungsRung c w (M + 1)
  | _, _ => 0
/-- Heavy links of a walk that begins in the zone `z` and goes on along the list. -/
def fanAboveHumpMiddlePrice (c : Bool → ℕ → V) (M : ℕ) (w : Sym2 V → ℝ) : Zo → List Zo → ℝ
  | _, [] => 0
  | z, z' :: l => fanAboveHumpMiddleHeavy c M w z z' + fanAboveHumpMiddlePrice c M w z' l
/-- A visit of `A` or `B` counts, a visit of a middle node does not. -/
def fanAboveHumpMiddleCount : Zo → ℝ
  | .P _ => 0
  | _ => 1
/-- Number of visits of `A` and `B`. -/
def fanAboveHumpMiddleVisits : Zo → List Zo → ℝ
  | z, [] => fanAboveHumpMiddleCount z
  | z, z' :: l => fanAboveHumpMiddleCount z + fanAboveHumpMiddleVisits z' l
/-- All zones of the list are next to each other. -/
def fanAboveHumpMiddleChain : Zo → List Zo → Bool
  | _, [] => true
  | z, z' :: l => fanAboveHumpMiddleNext z z' && fanAboveHumpMiddleChain z' l
/-- The last zone. -/
def fanAboveHumpMiddleLast : Zo → List Zo → Zo
  | z, [] => z
  | _, z' :: l => fanAboveHumpMiddleLast z' l

local notation "In" => fanAboveHumpMiddleIn c K M
local notation "Pr" => fanAboveHumpMiddlePrice c M
local notation "Vi" => fanAboveHumpMiddleVisits

/-- **Admitted weights**: the five heavy links between `D` and `15/4 D`, the ways round both sides light. -/
structure FanAboveHumpMiddleOk (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (K M : ℕ) (D : ℝ) (w : Sym2 V → ℝ) : Prop where
  pos : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)
  size : 0 ≤ D
  left : 9 * fanAboveHumpFactorLeft c M w ≤ D
  right : 9 * fanAboveHumpFactorRight c K (M + 1) w ≤ D
  near : ∀ a, D ≤ rungsSide c w a M ∧ rungsSide c w a M ≤ 15 / 4 * D
  far : ∀ a, D ≤ rungsSide c w a (M + 1) ∧ rungsSide c w a (M + 1) ≤ 15 / 4 * D
  rung : D ≤ rungsRung c w (M + 1) ∧ rungsRung c w (M + 1) ≤ 15 / 4 * D

local notation "Okw" => FanAboveHumpMiddleOk G B c K M D

/-- **One visit of a zone**, from any node to any other, through all its nodes. -/
theorem fanAboveHumpMiddle_visit (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (z : Zo) {u v : V} (hu : In z u) (hv : In z v) :
    ∃ l, LooksWay G B u v l ∧ (∀ w, Okw w → walkWeight w l ≤ fanAboveHumpMiddleCount z * (D / 3)) ∧ ∀ v', In z v' → v' ∈ l := by
  cases z with
  | A =>
    obtain ⟨a, i, hi, rfl⟩ := hu
    obtain ⟨a', j, hj, rfl⟩ := hv
    obtain ⟨l1, a1, a2⟩ := fanAboveHumpFactor_to_left H a a (show M ≤ K by omega) hi
    obtain ⟨l2, b1, b2, b3⟩ := fanAboveHumpFactor_round_left H a (show M ≤ K by omega)
    obtain ⟨l3, d1, d2⟩ := fanAboveHumpFactor_to_left H (!a) a' (show M ≤ K by omega) hj
    obtain ⟨l4, e1, e2, e3⟩ := longRungs_glue (ladders_reverse a1) b1
    obtain ⟨l5, f1, f2, f3⟩ := longRungs_glue e1 d1
    refine ⟨l5, f1, fun w hw => ?_, ?_⟩
    · rw [f2, e2, looks_reverse, b2]
      have := hw.left
      have := a2 w hw.pos
      have := d2 w hw.pos
      simp only [fanAboveHumpMiddleCount]
      linarith
    · rintro v' ⟨e, j', hj', rfl⟩
      exact (f3 _).2 (Or.inl ((e3 _).2 (Or.inr (b3 e j' hj'))))
  | B =>
    obtain ⟨a, i, hi, hi', rfl⟩ := hu
    obtain ⟨a', j, hj, hj', rfl⟩ := hv
    obtain ⟨l1, a1, a2⟩ := fanAboveHumpFactor_to_right H a a hi hi'
    obtain ⟨l2, b1, b2, b3⟩ := fanAboveHumpFactor_round_right H a (show M + 1 < K by omega)
    obtain ⟨l3, d1, d2⟩ := fanAboveHumpFactor_to_right H (!a) a' hj hj'
    obtain ⟨l4, e1, e2, e3⟩ := longRungs_glue (ladders_reverse a1) b1
    obtain ⟨l5, f1, f2, f3⟩ := longRungs_glue e1 d1
    refine ⟨l5, f1, fun w hw => ?_, ?_⟩
    · rw [f2, e2, looks_reverse, b2]
      have := hw.right
      have := a2 w hw.pos
      have := d2 w hw.pos
      simp only [fanAboveHumpMiddleCount]
      linarith
    · rintro v' ⟨e, j', h1, h2, rfl⟩
      exact (f3 _).2 (Or.inl ((e3 _).2 (Or.inr (b3 e j' h1 h2))))
  | P a =>
    have hu : u = c a (M + 1) := hu
    have hv : v = c a (M + 1) := hv
    subst hu; subst hv
    refine ⟨[c a (M + 1)], ⟨rfl, rfl, List.isChain_singleton _, fun v hv => ?_⟩, fun w _ => ?_, fun v' hv' => ?_⟩
    · rw [List.mem_singleton.1 hv]; exact H.node _ (by omega)
    · simp [walkWeight, fanAboveHumpMiddleCount]
    · have : v' = c a (M + 1) := hv'
      simp [this]

/-- **The heavy link between two zones.** -/
theorem fanAboveHumpMiddle_link (H : RungsLadder G B K c) (hK : M + 2 ≤ K) : ∀ z z' : Zo, fanAboveHumpMiddleNext z z' = true →
    ∃ u v, In z u ∧ In z' v ∧ BranchLink G B u v ∧ ∀ w : Sym2 V → ℝ, w s(u, v) = fanAboveHumpMiddleHeavy c M w z z'
  | .A, .P a, _ => ⟨c a M, c a (M + 1), ⟨a, M, le_rfl, rfl⟩, rfl, H.side a (by omega), fun _ => rfl⟩
  | .P a, .A, _ => ⟨c a (M + 1), c a M, rfl, ⟨a, M, le_rfl, rfl⟩, looks_symm (H.side a (by omega)), fun w => congrArg w Sym2.eq_swap⟩
  | .P a, .B, _ => ⟨c a (M + 1), c a (M + 1 + 1), rfl, ⟨a, M + 1 + 1, by omega, by omega, rfl⟩, H.side a (by omega), fun _ => rfl⟩
  | .B, .P a, _ => ⟨c a (M + 1 + 1), c a (M + 1), ⟨a, M + 1 + 1, by omega, by omega, rfl⟩, rfl, looks_symm (H.side a (by omega)), fun w => congrArg w Sym2.eq_swap⟩
  | .P a, .P b, h => by
    obtain rfl : b = !a := by simpa [fanAboveHumpMiddleNext] using h
    exact ⟨c a (M + 1), c (!a) (M + 1), rfl, rfl, H.rung a (by omega), fun w => rungs_rung w a _⟩
  | .A, .A, h => by simp [fanAboveHumpMiddleNext] at h
  | .A, .B, h => by simp [fanAboveHumpMiddleNext] at h
  | .B, .A, h => by simp [fanAboveHumpMiddleNext] at h
  | .B, .B, h => by simp [fanAboveHumpMiddleNext] at h

/-- **A walk along a list of zones**, through all their nodes. -/
theorem fanAboveHumpMiddle_path (H : RungsLadder G B K c) (hK : M + 2 ≤ K) : ∀ (l : List Zo) (z : Zo), fanAboveHumpMiddleChain z l = true → ∀ u v, In z u → In (fanAboveHumpMiddleLast z l) v →
    ∃ L, LooksWay G B u v L ∧ (∀ w, Okw w → walkWeight w L ≤ Pr w z l + Vi z l * (D / 3)) ∧ ∀ z' ∈ z :: l, ∀ v', In z' v' → v' ∈ L
  | [], z, _, u, v, hu, hv => by
    obtain ⟨L, a1, a2, a3⟩ := fanAboveHumpMiddle_visit (D := D) H hK z hu hv
    refine ⟨L, a1, fun w hw => ?_, fun z' hz => ?_⟩
    · have := a2 w hw
      simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleVisits]
      linarith
    · rw [List.mem_singleton.1 hz]; exact a3
  | z' :: l, z, ok, u, v, hu, hv => by
    simp only [fanAboveHumpMiddleChain, Bool.and_eq_true] at ok
    obtain ⟨p, q, h1, h2, h3, h4⟩ := fanAboveHumpMiddle_link H hK z z' ok.1
    obtain ⟨L1, a1, a2, a3⟩ := fanAboveHumpMiddle_visit (D := D) H hK z hu h1
    obtain ⟨L2, b1, b2, b3⟩ := fanAboveHumpMiddle_path H hK l z' ok.2 q v h2 hv
    obtain ⟨L3, d1, d2, d3⟩ := longRungs_glue a1 (rungs_pair h3)
    obtain ⟨L4, e1, e2, e3⟩ := longRungs_glue d1 b1
    refine ⟨L4, e1, fun w hw => ?_, fun z'' hz v' hv' => ?_⟩
    · have := a2 w hw
      have := b2 w hw
      have h5 := h4 w
      rw [e2, d2, rungs_pair_weight, h5]
      simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleVisits]
      linarith
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact (e3 _).2 (Or.inl ((d3 _).2 (Or.inl (a3 v' hv'))))
      · exact (e3 _).2 (Or.inr (b3 z'' hz v' hv'))

/-- Each node is in a zone. -/
theorem fanAboveHumpMiddle_cover (H : RungsLadder G B K c) (p : Bool) {v : V} (hv : v ∈ B) : ∃ z ∈ [FanAboveHumpMiddleZone.A, .P p, .P (!p), .B], In z v := by
  obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
  rcases lt_trichotomy j (M + 1) with h | rfl | h
  · exact ⟨.A, by simp, a, j, by omega, rfl⟩
  · by_cases e : a = p
    · exact ⟨.P p, by simp, by rw [e]; rfl⟩
    · exact ⟨.P (!p), by simp, by rw [show a = !p by revert e; cases a <;> cases p <;> simp]; rfl⟩
  · exact ⟨.B, by simp, a, j, h, hj, rfl⟩

/-! ### Plans in stages -/

/-- All weights at the nodes of the zone `z` are known: they are those of `ν`. -/
def fanAboveHumpMiddleKnown (c : Bool → ℕ → V) (K M : ℕ) (ν w : Sym2 V → ℝ) (z : Zo) : Prop := ∀ v, fanAboveHumpMiddleIn c K M z v → ∀ e, v ∈ e → w e = ν e

theorem fanAboveHumpMiddle_known_A (h : fanAboveHumpMiddleKnown c K M ν w .A) (a : Bool) : rungsSide c w a M = rungsSide c ν a M :=
  h _ ⟨a, M, le_rfl, rfl⟩ _ (by simp)
theorem fanAboveHumpMiddle_known_B (hK : M + 2 ≤ K) (h : fanAboveHumpMiddleKnown c K M ν w .B) (a : Bool) : rungsSide c w a (M + 1) = rungsSide c ν a (M + 1) :=
  h (c a (M + 1 + 1)) ⟨a, M + 1 + 1, by omega, by omega, rfl⟩ _ (by simp)
theorem fanAboveHumpMiddle_known_P {a : Bool} (h : fanAboveHumpMiddleKnown c K M ν w (.P a)) :
    rungsSide c w a M = rungsSide c ν a M ∧ rungsSide c w a (M + 1) = rungsSide c ν a (M + 1) ∧ rungsRung c w (M + 1) = rungsRung c ν (M + 1) :=
  ⟨h _ rfl _ (by simp), h _ rfl _ (by simp), h _ rfl _ (by cases a <;> simp)⟩

theorem fanAboveHumpMiddle_price_eq (h1 : ∀ a, rungsSide c w a M = rungsSide c ν a M) (h2 : ∀ a, rungsSide c w a (M + 1) = rungsSide c ν a (M + 1)) (h3 : rungsRung c w (M + 1) = rungsRung c ν (M + 1)) :
    ∀ (l : List Zo) (z : Zo), Pr w z l = Pr ν z l
  | [], _ => rfl
  | z' :: l, z => by
    simp only [fanAboveHumpMiddlePrice]
    rw [fanAboveHumpMiddle_price_eq h1 h2 h3 l z']
    cases z <;> cases z' <;> simp only [fanAboveHumpMiddleHeavy, h1, h2, h3]

variable {Kn : (Sym2 V → ℝ) → Prop} {C : (Sym2 V → ℝ) → ℝ} {s t v₁ : V}

/-- **One stage**: a walk along a list of zones, then a plan that may depend on all weights seen there. -/
theorem fanAboveHumpMiddle_go (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (z : Zo) (l : List Zo) (ok : fanAboveHumpMiddleChain z l = true) (hs : In z s) (hv : In (fanAboveHumpMiddleLast z l) v₁) {U U₁ : V → Prop}
    (hU : ∀ v, U v → (∃ z' ∈ z :: l, In z' v) ∨ U₁ v)
    (h : ∀ ν, FanAboveEndPlan G B (fun w => Kn w ∧ ∀ z' ∈ z :: l, fanAboveHumpMiddleKnown c K M ν w z') v₁ t U₁ fun w => C w - Pr w z l - Vi z l * (D / 3)) : FanAboveEndPlan G B Kn s t U C := by
  obtain ⟨L, a1, a2, a3⟩ := fanAboveHumpMiddle_path (D := D) H hK l z ok s v₁ hs hv
  refine fanAboveEnd_after a1 (fun ν => (h ν).mono (fun w hw => ⟨hw.1, fun z' hz v hv e he => hw.2 e ⟨v, a3 z' hz v hv, he⟩⟩) (fun _ h => h) fun w hw => ?_) fun v hv => (hU v hv).imp (fun ⟨z', hz, h⟩ => a3 z' hz v h) id
  have := a2 w (hKn w hw.1)
  linarith

/-- **The last stage.** -/
theorem fanAboveHumpMiddle_fin (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (z : Zo) (l : List Zo) (ok : fanAboveHumpMiddleChain z l = true) (hs : In z s) (ht : In (fanAboveHumpMiddleLast z l) t) {U : V → Prop}
    (hU : ∀ v, U v → ∃ z' ∈ z :: l, In z' v) (hC : ∀ w, Kn w → Pr w z l + Vi z l * (D / 3) ≤ C w) : FanAboveEndPlan G B Kn s t U C := by
  obtain ⟨L, a1, a2, a3⟩ := fanAboveHumpMiddle_path (D := D) H hK l z ok s t hs ht
  exact fanAboveEnd_fixed a1 (fun v hv => by obtain ⟨z', hz, h⟩ := hU v hv; exact a3 z' hz v h) fun w hw => (a2 w (hKn w hw)).trans (hC w hw)

/-- The nodes of a list of zones. -/
def fanAboveHumpMiddleZones (c : Bool → ℕ → V) (K M : ℕ) (Z : List Zo) (v : V) : Prop := ∃ z ∈ Z, fanAboveHumpMiddleIn c K M z v

local notation "Zs" => fanAboveHumpMiddleZones c K M

theorem fanAboveHumpMiddle_zones {Z L Z₁ : List Zo} (h : ∀ z ∈ Z, z ∈ L ∨ z ∈ Z₁) (v : V) : Zs Z v → (∃ z' ∈ L, In z' v) ∨ Zs Z₁ v := by
  rintro ⟨z, hz, h'⟩
  exact (h z hz).imp (fun h => ⟨z, h, h'⟩) fun h => ⟨z, h, h'⟩

/-! ### A tour, as passages of the heavy links -/

/-- **No set of zones is closed.** -/
theorem fanAboveHumpMiddle_cut {b b' : Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} (u : FanAboveHumpUse K (b, x) (b', y) m n) (hK : M + 2 ≤ K) (α β : Prop) (π : Bool → Prop) (h1 : ∀ a, m a M ≠ 0 → (α ↔ π a)) (h2 : ∀ a, m a (M + 1) ≠ 0 → (π a ↔ β))
    (h3 : n (M + 1) ≠ 0 → (π false ↔ π true)) : (∀ a, α ↔ π a) ∧ (α ↔ β) := by
  obtain ⟨U, hU⟩ : ∃ U : Bool → ℕ → Prop, ∀ a i, U a i ↔ (i ≤ M ∧ α) ∨ (i = M + 1 ∧ π a) ∨ (M + 1 < i ∧ β) := ⟨_, fun _ _ => Iff.rfl⟩
  have u1 : ∀ a i, i ≤ M → (U a i ↔ α) := fun a i h => by
    rw [hU]; simp [h, show i ≠ M + 1 by omega, show ¬ M + 1 < i by omega]
  have u2 : ∀ a, U a (M + 1) ↔ π a := fun a => by rw [hU]; simp
  have u3 : ∀ a i, M + 1 < i → (U a i ↔ β) := fun a i h => by
    rw [hU]; simp [h, show i ≠ M + 1 by omega, show ¬ i ≤ M by omega]
  have cl : FanStatesClosed m n U := by
    refine ⟨fun a j hj => ?_, fun i hi => ?_⟩
    · rcases lt_trichotomy j M with h | rfl | h
      · rw [u1 a j h.le, u1 a (j + 1) h]
      · rw [u1 a j le_rfl, u2]; exact h1 a hj
      · by_cases e : j = M + 1
        · subst e; rw [u2, u3 a _ (by omega)]; exact h2 a hj
        · rw [u3 a j (by omega), u3 a _ (by omega)]
    · rcases lt_trichotomy i (M + 1) with h | rfl | h
      · rw [u1 _ i (by omega), u1 _ i (by omega)]
      · rw [u2, u2]; exact h3 hi
      · rw [u3 _ i h, u3 _ i h]
  refine ⟨fun a => ?_, ?_⟩
  · have := u.all U cl false 0 a (M + 1) (by omega) (by omega)
    rwa [u1 _ 0 (by omega), u2] at this
  · have := u.all U cl false 0 false (M + 2) (by omega) (by omega)
    rwa [u1 _ 0 (by omega), u3 _ _ (by omega)] at this

/-- **A tour as passages of the five heavy links**: at most two each, with the right parity, and no set of zones is cut off. -/
theorem fanAboveHumpMiddle_tour (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hw : Okw w) {b b' : Bool} (hx : x ≤ K) (hy : y ≤ K) {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) (p : Bool) :
    ∃ k k' l l' n : ℕ, (k ≤ 2 ∧ k' ≤ 2 ∧ l ≤ 2 ∧ l' ≤ 2 ∧ n ≤ 2) ∧
      (k + k' + (if x ≤ M then 1 else 0) + if y ≤ M then 1 else 0) % 2 = 0 ∧ (n + k + l + (if p = b ∧ M + 1 = x then 1 else 0) + if p = b' ∧ M + 1 = y then 1 else 0) % 2 = 0 ∧
      (n + k' + l' + (if (!p) = b ∧ M + 1 = x then 1 else 0) + if (!p) = b' ∧ M + 1 = y then 1 else 0) % 2 = 0 ∧
      (1 ≤ k + k' ∧ 1 ≤ l + l' ∧ 1 ≤ k + l + n ∧ 1 ≤ k' + l' + n ∧ 1 ≤ k' + n + l ∧ 1 ≤ k + n + l') ∧
      k * rungsSide c w p M + k' * rungsSide c w (!p) M + n * rungsRung c w (M + 1) + l * rungsSide c w p (M + 1) + l' * rungsSide c w (!p) (M + 1) ≤ walkWeight w Q := by
  classical
  obtain ⟨m, n, u, n2, m2, hc⟩ := fanAboveHump_use H hx hy hQ
  have both : ∀ {j}, m p j = 0 → m (!p) j = 0 → ∀ a, m a j = 0 := fun {j} h h' a => by cases a <;> cases p <;> simp_all
  refine ⟨m p M, m (!p) M, m p (M + 1), m (!p) (M + 1), n (M + 1), ⟨m2 _ _, m2 _ _, m2 _ _, m2 _ _, n2 _⟩, ?_, fanAboveHumpAll_par u p M, fanAboveHumpAll_par u (!p) M, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have g := fanAboveHumpAll_gap_par u M
    cases p
    · exact g
    · rw [add_comm (m false M)] at g; exact g
  · by_contra h
    have z := both (j := M) (by omega) (by omega)
    have := (fanAboveHumpMiddle_cut u hK True False (fun _ => False) (fun a ha => absurd (z a) ha) (fun _ _ => Iff.rfl) fun _ => Iff.rfl).2
    simp at this
  · by_contra h
    have z := both (j := M + 1) (by omega) (by omega)
    have := (fanAboveHumpMiddle_cut u hK True False (fun _ => True) (fun _ _ => Iff.rfl) (fun a ha => absurd (z a) ha) fun _ => Iff.rfl).2
    simp at this
  · by_contra h
    have z1 : m p M = 0 := by omega
    have z2 : m p (M + 1) = 0 := by omega
    have := (fanAboveHumpMiddle_cut u hK False False (fun a => a = p) (fun a ha => ⟨False.elim, fun e => ha (e ▸ z1)⟩) (fun a ha => ⟨fun e => ha (e ▸ z2), False.elim⟩) fun hn => absurd (show n (M + 1) = 0 by omega) hn).1 p
    simp at this
  · by_contra h
    have z1 : m (!p) M = 0 := by omega
    have z2 : m (!p) (M + 1) = 0 := by omega
    have := (fanAboveHumpMiddle_cut u hK False False (fun a => a = !p) (fun a ha => ⟨False.elim, fun e => ha (e ▸ z1)⟩) (fun a ha => ⟨fun e => ha (e ▸ z2), False.elim⟩) fun hn => absurd (show n (M + 1) = 0 by omega) hn).1 (!p)
    simp at this
  · by_contra h
    have z1 : m (!p) M = 0 := by omega
    have z2 : m p (M + 1) = 0 := by omega
    have := (fanAboveHumpMiddle_cut u hK True False (fun a => a = p) (fun a ha => ⟨fun _ => by by_contra e; exact ha (by rw [show a = !p by revert e; cases a <;> cases p <;> simp]; exact z1), fun _ => trivial⟩)
      (fun a ha => ⟨fun e => ha (e ▸ z2), False.elim⟩) fun hn => absurd (show n (M + 1) = 0 by omega) hn).2
    simp at this
  · by_contra h
    have z1 : m p M = 0 := by omega
    have z2 : m (!p) (M + 1) = 0 := by omega
    have := (fanAboveHumpMiddle_cut u hK True False (fun a => a = !p) (fun a ha => ⟨fun _ => by by_contra e; exact ha (by rw [show a = p by revert e; cases a <;> cases p <;> simp]; exact z1), fun _ => trivial⟩)
      (fun a ha => ⟨fun e => ha (e ▸ z2), False.elim⟩) fun hn => absurd (show n (M + 1) = 0 by omega) hn).2
    simp at this
  · refine le_trans ?_ (hc w hw.pos)
    have A1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) (s := {M, M + 1}) (t := Finset.range K)
      (fun j hj => by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; exact Finset.mem_range.2 (by omega))
      (fun j hj _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw.pos _ _ (H.side false (Finset.mem_range.1 hj)))) (mul_nonneg (Nat.cast_nonneg _) (hw.pos _ _ (H.side true (Finset.mem_range.1 hj)))))
    rw [Finset.sum_pair (by omega)] at A1
    have A2 := Finset.single_le_sum (f := fun i => (n i : ℝ) * rungsRung c w i) (s := Finset.range (K + 1)) (fun i hi => mul_nonneg (Nat.cast_nonneg _) (hw.pos _ _ (H.rung false (by have := Finset.mem_range.1 hi; omega))))
      (Finset.mem_range.2 (show M + 1 < K + 1 by omega))
    unfold fanStatesCost
    cases p <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

end Walks

/-! ### The inequalities

`e`, `e'` are the links from `A` to `P`, `P'`; `f`, `f'` those from `P`, `P'` to `B`; `r` is the rung between `P` and `P'`; `k, k', l, l', n` are the passages of a tour, and `T` is its price. -/

section Numbers

variable {D e e' r f f' T Y Z : ℝ} {k k' l l' n : ℕ}

set_option maxHeartbeats 1600000 in
theorem fanAboveHumpMiddle_num_AA (he : D ≤ e ∧ e ≤ 15 / 4 * D) (he' : D ≤ e' ∧ e' ≤ 15 / 4 * D) (hr : D ≤ r ∧ r ≤ 15 / 4 * D) (hf : D ≤ f ∧ f ≤ 15 / 4 * D) (hf' : D ≤ f' ∧ f' ≤ 15 / 4 * D)
    (h2 : k ≤ 2 ∧ k' ≤ 2 ∧ l ≤ 2 ∧ l' ≤ 2 ∧ n ≤ 2) (p1 : (k + k') % 2 = 0) (p2 : (n + k + l) % 2 = 0) (p3 : (n + k' + l') % 2 = 0)
    (cu : 1 ≤ k + k' ∧ 1 ≤ l + l' ∧ 1 ≤ k + l + n ∧ 1 ≤ k' + l' + n ∧ 1 ≤ k' + n + l ∧ 1 ≤ k + n + l') (hT : k * e + k' * e' + n * r + l * f + l' * f' ≤ T)
    (z1 : Z ≤ f' + e') (_z2 : Z ≤ f' + (r + e)) : e + f + Z + 4 * (D / 3) ≤ 39 / 20 * T := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := h2
  interval_cases k <;> interval_cases k' <;> (try omega) <;> interval_cases n <;> interval_cases l <;> (try omega) <;> interval_cases l' <;> first
    | omega
    | (simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hT; linarith [he.1, he.2, he'.1, he'.2, hr.1, hr.2, hf.1, hf.2, hf'.1, hf'.2])

set_option maxHeartbeats 1600000 in
theorem fanAboveHumpMiddle_num_AP (he : D ≤ e ∧ e ≤ 15 / 4 * D) (he' : D ≤ e' ∧ e' ≤ 15 / 4 * D) (hr : D ≤ r ∧ r ≤ 15 / 4 * D) (hf : D ≤ f ∧ f ≤ 15 / 4 * D) (hf' : D ≤ f' ∧ f' ≤ 15 / 4 * D)
    (h2 : k ≤ 2 ∧ k' ≤ 2 ∧ l ≤ 2 ∧ l' ≤ 2 ∧ n ≤ 2) (p1 : (k + k') % 2 = 1) (p2 : (n + k + l) % 2 = 1) (p3 : (n + k' + l') % 2 = 0)
    (cu : 1 ≤ k + k' ∧ 1 ≤ l + l' ∧ 1 ≤ k + l + n ∧ 1 ≤ k' + l' + n ∧ 1 ≤ k' + n + l ∧ 1 ≤ k + n + l') (hT : k * e + k' * e' + n * r + l * f + l' * f' ≤ T)
    (z1 : Z ≤ f) (_z2 : Z ≤ f' + r) : e' + f' + Z + 3 * (D / 3) ≤ 39 / 20 * T := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := h2
  interval_cases k <;> interval_cases k' <;> (try omega) <;> interval_cases n <;> interval_cases l <;> (try omega) <;> interval_cases l' <;> first
    | omega
    | (simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hT; linarith [he.1, he.2, he'.1, he'.2, hr.1, hr.2, hf.1, hf.2, hf'.1, hf'.2])

set_option maxHeartbeats 1600000 in
theorem fanAboveHumpMiddle_num_AB (he : D ≤ e ∧ e ≤ 15 / 4 * D) (he' : D ≤ e' ∧ e' ≤ 15 / 4 * D) (hr : D ≤ r ∧ r ≤ 15 / 4 * D) (hf : D ≤ f ∧ f ≤ 15 / 4 * D) (hf' : D ≤ f' ∧ f' ≤ 15 / 4 * D)
    (h2 : k ≤ 2 ∧ k' ≤ 2 ∧ l ≤ 2 ∧ l' ≤ 2 ∧ n ≤ 2) (p1 : (k + k') % 2 = 1) (p2 : (n + k + l) % 2 = 0) (p3 : (n + k' + l') % 2 = 0)
    (cu : 1 ≤ k + k' ∧ 1 ≤ l + l' ∧ 1 ≤ k + l + n ∧ 1 ≤ k' + l' + n ∧ 1 ≤ k' + n + l ∧ 1 ≤ k + n + l') (hT : k * e + k' * e' + n * r + l * f + l' * f' ≤ T)
    (ee : e ≤ e') (y1 : Y ≤ r) (y2 : Y ≤ e + e') (z1 : Z ≤ f') (z2 : Z ≤ r + f) (z3 : Z ≤ e' + (e + f)) : e + Y + Z + 5 * (D / 3) ≤ 39 / 20 * T := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := h2
  interval_cases k <;> interval_cases k' <;> (try omega) <;> interval_cases n <;> interval_cases l <;> (try omega) <;> interval_cases l' <;> first
    | omega
    | (simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hT; linarith [he.1, he.2, he'.1, he'.2, hr.1, hr.2, hf.1, hf.2, hf'.1, hf'.2])

set_option maxHeartbeats 1600000 in
theorem fanAboveHumpMiddle_num_PA (he : D ≤ e ∧ e ≤ 15 / 4 * D) (he' : D ≤ e' ∧ e' ≤ 15 / 4 * D) (hr : D ≤ r ∧ r ≤ 15 / 4 * D) (hf : D ≤ f ∧ f ≤ 15 / 4 * D) (hf' : D ≤ f' ∧ f' ≤ 15 / 4 * D)
    (h2 : k ≤ 2 ∧ k' ≤ 2 ∧ l ≤ 2 ∧ l' ≤ 2 ∧ n ≤ 2) (p1 : (k + k') % 2 = 1) (p2 : (n + k + l) % 2 = 1) (p3 : (n + k' + l') % 2 = 0)
    (cu : 1 ≤ k + k' ∧ 1 ≤ l + l' ∧ 1 ≤ k + l + n ∧ 1 ≤ k' + l' + n ∧ 1 ≤ k' + n + l ∧ 1 ≤ k + n + l') (hT : k * e + k' * e' + n * r + l * f + l' * f' ≤ T)
    (z1 : Z ≤ e') (_z2 : Z ≤ r + e) : f + f' + Z + 2 * (D / 3) ≤ 39 / 20 * T := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := h2
  interval_cases k <;> interval_cases k' <;> (try omega) <;> interval_cases n <;> interval_cases l <;> (try omega) <;> interval_cases l' <;> first
    | omega
    | (simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hT; linarith [he.1, he.2, he'.1, he'.2, hr.1, hr.2, hf.1, hf.2, hf'.1, hf'.2])

set_option maxHeartbeats 1600000 in
theorem fanAboveHumpMiddle_num_PQ (he : D ≤ e ∧ e ≤ 15 / 4 * D) (he' : D ≤ e' ∧ e' ≤ 15 / 4 * D) (hr : D ≤ r ∧ r ≤ 15 / 4 * D) (hf : D ≤ f ∧ f ≤ 15 / 4 * D) (hf' : D ≤ f' ∧ f' ≤ 15 / 4 * D)
    (h2 : k ≤ 2 ∧ k' ≤ 2 ∧ l ≤ 2 ∧ l' ≤ 2 ∧ n ≤ 2) (p1 : (k + k') % 2 = 0) (p2 : (n + k + l) % 2 = 1) (p3 : (n + k' + l') % 2 = 1)
    (cu : 1 ≤ k + k' ∧ 1 ≤ l + l' ∧ 1 ≤ k + l + n ∧ 1 ≤ k' + l' + n ∧ 1 ≤ k' + n + l ∧ 1 ≤ k + n + l') (hT : k * e + k' * e' + n * r + l * f + l' * f' ≤ T)
    (ef : e ≤ f) (re : r ≤ e) (z1 : Z ≤ f' + f') (z2 : Z ≤ f' + (f + r)) (z3 : Z ≤ r + (f + (f + r))) : e + e' + Z + 2 * (D / 3) ≤ 39 / 20 * T := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := h2
  interval_cases k <;> interval_cases k' <;> (try omega) <;> interval_cases n <;> interval_cases l <;> (try omega) <;> interval_cases l' <;> first
    | omega
    | (simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hT; linarith [he.1, he.2, he'.1, he'.2, hr.1, hr.2, hf.1, hf.2, hf'.1, hf'.2])

set_option maxHeartbeats 1600000 in
theorem fanAboveHumpMiddle_num_PR (he : D ≤ e ∧ e ≤ 15 / 4 * D) (he' : D ≤ e' ∧ e' ≤ 15 / 4 * D) (hr : D ≤ r ∧ r ≤ 15 / 4 * D) (hf : D ≤ f ∧ f ≤ 15 / 4 * D) (hf' : D ≤ f' ∧ f' ≤ 15 / 4 * D)
    (h2 : k ≤ 2 ∧ k' ≤ 2 ∧ l ≤ 2 ∧ l' ≤ 2 ∧ n ≤ 2) (p1 : (k + k') % 2 = 0) (p2 : (n + k + l) % 2 = 1) (p3 : (n + k' + l') % 2 = 1)
    (cu : 1 ≤ k + k' ∧ 1 ≤ l + l' ∧ 1 ≤ k + l + n ∧ 1 ≤ k' + l' + n ∧ 1 ≤ k' + n + l ∧ 1 ≤ k + n + l') (hT : k * e + k' * e' + n * r + l * f + l' * f' ≤ T)
    (ef : e ≤ f) (re : e ≤ r) : e + (e + (f + f')) + 2 * (D / 3) ≤ 39 / 20 * T := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := h2
  interval_cases k <;> interval_cases k' <;> (try omega) <;> interval_cases n <;> interval_cases l <;> (try omega) <;> interval_cases l' <;> first
    | omega
    | (simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hT; linarith [he.1, he.2, he'.1, he'.2, hr.1, hr.2, hf.1, hf.2, hf'.1, hf'.2])

/-- One of three numbers is the least. -/
theorem fanAboveHumpMiddle_least (a b c : ℝ) : (a ≤ b ∧ a ≤ c) ∨ (b ≤ a ∧ b ≤ c) ∨ (c ≤ a ∧ c ≤ b) := by
  rcases le_total a b with h | h <;> rcases le_total a c with h' | h' <;> rcases le_total b c with h'' | h''
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

end Numbers

/-! ### The rule -/

section Rule

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K M : ℕ} {c : Bool → ℕ → V} {D : ℝ} {x y : ℕ} {w ν : Sym2 V → ℝ} {s t : V} {Kn : (Sym2 V → ℝ) → Prop} {b b' : Bool}

local notation "Okw" => FanAboveHumpMiddleOk G B c K M D

/-- The price of the cheapest tour. -/
noncomputable def fanAboveHumpMiddleOpt (G : SimpleGraph V) (B : Finset V) (s t : V) (w : Sym2 V → ℝ) : ℝ := sInf (walkWeight w '' {Q | ModesTour G B s t Q})

theorem fanAboveHumpMiddle_opt_ge {X : ℝ} (ne : ∃ Q, ModesTour G B s t Q) (h : ∀ Q, ModesTour G B s t Q → X ≤ 39 / 20 * walkWeight w Q) : X ≤ 39 / 20 * fanAboveHumpMiddleOpt G B s t w := by
  obtain ⟨Q₀, h₀⟩ := ne
  have : 20 / 39 * X ≤ fanAboveHumpMiddleOpt G B s t w := le_csInf ⟨_, Q₀, h₀, rfl⟩ (by rintro _ ⟨Q, hQ, rfl⟩; linarith [h Q hQ])
  linarith

theorem fanAboveHumpMiddle_nonneg (h0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) {Q : List V} (hQ : ModesTour G B s t Q) : 0 ≤ walkWeight w Q := by
  cases Q with
  | nil => simp [walkWeight]
  | cons a l => exact (fanAboveHumpFactor_cross (S := fun _ => True) (D := 0) h0 (fun _ _ _ => Or.inl Iff.rfl) l a t hQ.chain hQ.last).1

/-- A list with all zones gives a tour. -/
theorem fanAboveHumpMiddle_exists (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (p : Bool) (z : Zo) (l : List Zo) (ok : fanAboveHumpMiddleChain z l = true) (hs : fanAboveHumpMiddleIn c K M z s) (ht : fanAboveHumpMiddleIn c K M (fanAboveHumpMiddleLast z l) t)
    (all : ∀ z' ∈ [FanAboveHumpMiddleZone.A, .P p, .P (!p), .B], z' ∈ z :: l) : ∃ Q, ModesTour G B s t Q := by
  obtain ⟨L, a1, -, a3⟩ := fanAboveHumpMiddle_path (D := 0) H hK l z ok s t hs ht
  exact ⟨L, a1.tour fun v hv => by obtain ⟨z', hz, h⟩ := fanAboveHumpMiddle_cover H p hv; exact a3 z' (all z' hz) v h⟩

local notation "Goal" => fun s t => FanAboveEndPlan G B Kn s t (fun v => v ∈ B) fun w => 39 / 20 * fanAboveHumpMiddleOpt G B s t w

/-- `s` and `t` before the middle column. -/
theorem fanAboveHumpMiddle_AA (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (hx : x ≤ M) (hy : y ≤ M) : Goal (c b x) (c b' y) := by
  have ne := fanAboveHumpMiddle_exists H hK false (s := c b x) (t := c b' y) .A [.P false, .B, .P true, .A] rfl ⟨b, x, hx, rfl⟩ ⟨b', y, hy, rfl⟩ (by decide)
  refine fanAboveHumpMiddle_go (U₁ := fanAboveHumpMiddleZones c K M [.P true]) (v₁ := c false (M + 2)) H hK hKn .A [.P false, .B] rfl ⟨b, x, hx, rfl⟩ ⟨false, M + 2, by omega, by omega, rfl⟩ (fun v hv => fanAboveHumpMiddle_zones (by decide) v (fanAboveHumpMiddle_cover H false hv)) fun ν => ?_
  have key : ∀ w, (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A, .P false, .B], fanAboveHumpMiddleKnown c K M ν w z') → (∀ l z, fanAboveHumpMiddlePrice c M w z l = fanAboveHumpMiddlePrice c M ν z l) ∧
      ∀ Z, Z ≤ rungsSide c w true (M + 1) + rungsSide c w true M → Z ≤ rungsSide c w true (M + 1) + (rungsRung c w (M + 1) + rungsSide c w false M) →
        rungsSide c w false M + rungsSide c w false (M + 1) + Z + 4 * (D / 3) ≤ 39 / 20 * fanAboveHumpMiddleOpt G B (c b x) (c b' y) w := fun w hw => by
    have ok := hKn w hw.1
    refine ⟨fanAboveHumpMiddle_price_eq (fanAboveHumpMiddle_known_A (hw.2 .A (by simp))) (fanAboveHumpMiddle_known_B hK (hw.2 .B (by simp))) (fanAboveHumpMiddle_known_P (hw.2 (.P false) (by simp))).2.2, fun Z z1 z2 => fanAboveHumpMiddle_opt_ge ne fun Q hQ => ?_⟩
    obtain ⟨k, k', l, l', n, h2, p1, p2, p3, cu, hT⟩ := fanAboveHumpMiddle_tour H hK ok (by omega) (by omega) hQ false
    simp only [hx, hy, show ¬ M + 1 = x by omega, show ¬ M + 1 = y by omega, and_false, ite_true, ite_false] at p1 p2 p3
    exact fanAboveHumpMiddle_num_AA (ok.near _) (ok.near _) ok.rung (ok.far _) (ok.far _) h2 (by omega) (by omega) (by omega) cu hT z1 z2
  have hKn' : ∀ w, (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A, .P false, .B], fanAboveHumpMiddleKnown c K M ν w z') → Okw w := fun w hw => hKn w hw.1
  rcases le_total (fanAboveHumpMiddlePrice c M ν .B [.P true, .A]) (fanAboveHumpMiddlePrice c M ν .B [.P true, .P false, .A]) with h | h
  · refine fanAboveHumpMiddle_fin H hK hKn' .B [.P true, .A] rfl ⟨false, M + 2, by omega, by omega, rfl⟩ ⟨b', y, hy, rfl⟩ (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
    obtain ⟨k1, k2⟩ := key w hw
    rw [← k1, ← k1] at h
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h ⊢
    have := k2 (rungsSide c w true (M + 1) + rungsSide c w true M) le_rfl (by linarith)
    linarith
  · refine fanAboveHumpMiddle_fin H hK hKn' .B [.P true, .P false, .A] rfl ⟨false, M + 2, by omega, by omega, rfl⟩ ⟨b', y, hy, rfl⟩ (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
    obtain ⟨k1, k2⟩ := key w hw
    rw [← k1, ← k1] at h
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h ⊢
    have := k2 (rungsSide c w true (M + 1) + (rungsRung c w (M + 1) + rungsSide c w false M)) (by linarith) le_rfl
    linarith

/-- `s` before the middle column, `t` in it. -/
theorem fanAboveHumpMiddle_AP (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (hx : x ≤ M) (p : Bool) : Goal (c b x) (c p (M + 1)) := by
  have ne := fanAboveHumpMiddle_exists H hK p (s := c b x) (t := c p (M + 1)) .A [.P (!p), .B, .P p] rfl ⟨b, x, hx, rfl⟩ rfl (by cases p <;> decide)
  refine fanAboveHumpMiddle_go (U₁ := fanAboveHumpMiddleZones c K M [.P p]) (v₁ := c false (M + 2)) H hK hKn .A [.P (!p), .B] rfl ⟨b, x, hx, rfl⟩ ⟨false, M + 2, by omega, by omega, rfl⟩ (fun v hv => fanAboveHumpMiddle_zones (by cases p <;> decide) v (fanAboveHumpMiddle_cover H p hv)) fun ν => ?_
  have key : ∀ w, (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A, .P (!p), .B], fanAboveHumpMiddleKnown c K M ν w z') → (∀ l z, fanAboveHumpMiddlePrice c M w z l = fanAboveHumpMiddlePrice c M ν z l) ∧
      ∀ Z, Z ≤ rungsSide c w p (M + 1) → Z ≤ rungsSide c w (!p) (M + 1) + rungsRung c w (M + 1) →
        rungsSide c w (!p) M + rungsSide c w (!p) (M + 1) + Z + 3 * (D / 3) ≤ 39 / 20 * fanAboveHumpMiddleOpt G B (c b x) (c p (M + 1)) w := fun w hw => by
    have ok := hKn w hw.1
    refine ⟨fanAboveHumpMiddle_price_eq (fanAboveHumpMiddle_known_A (hw.2 .A (by simp))) (fanAboveHumpMiddle_known_B hK (hw.2 .B (by simp))) (fanAboveHumpMiddle_known_P (hw.2 (.P (!p)) (by simp))).2.2, fun Z z1 z2 => fanAboveHumpMiddle_opt_ge ne fun Q hQ => ?_⟩
    obtain ⟨k, k', l, l', n, h2, p1, p2, p3, cu, hT⟩ := fanAboveHumpMiddle_tour H hK ok (by omega) (by omega) hQ p
    simp only [hx, show ¬ M + 1 = x by omega, show ¬ M + 1 ≤ M by omega, show ¬ (!p) = p by cases p <;> simp, and_false, and_true, ite_true, ite_false] at p1 p2 p3
    exact fanAboveHumpMiddle_num_AP (ok.near _) (ok.near _) ok.rung (ok.far _) (ok.far _) h2 (by omega) (by omega) (by omega) cu hT z1 z2
  have hKn' : ∀ w, (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A, .P (!p), .B], fanAboveHumpMiddleKnown c K M ν w z') → Okw w := fun w hw => hKn w hw.1
  rcases le_total (fanAboveHumpMiddlePrice c M ν .B [.P p]) (fanAboveHumpMiddlePrice c M ν .B [.P (!p), .P p]) with h | h
  · refine fanAboveHumpMiddle_fin H hK hKn' .B [.P p] rfl ⟨false, M + 2, by omega, by omega, rfl⟩ rfl (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
    obtain ⟨k1, k2⟩ := key w hw
    rw [← k1, ← k1] at h
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h ⊢
    have := k2 (rungsSide c w p (M + 1)) le_rfl (by linarith)
    linarith
  · refine fanAboveHumpMiddle_fin H hK hKn' .B [.P (!p), .P p] (by cases p <;> rfl) ⟨false, M + 2, by omega, by omega, rfl⟩ rfl (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
    obtain ⟨k1, k2⟩ := key w hw
    rw [← k1, ← k1] at h
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h ⊢
    have := k2 (rungsSide c w (!p) (M + 1) + rungsRung c w (M + 1)) (by linarith) le_rfl
    linarith

/-- `s` in the middle column, `t` before it. -/
theorem fanAboveHumpMiddle_PA (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (p : Bool) (hy : y ≤ M) : Goal (c p (M + 1)) (c b' y) := by
  have ne := fanAboveHumpMiddle_exists H hK p (s := c p (M + 1)) (t := c b' y) (.P p) [.B, .P (!p), .A] rfl rfl ⟨b', y, hy, rfl⟩ (by cases p <;> decide)
  refine fanAboveHumpMiddle_go (U₁ := fanAboveHumpMiddleZones c K M [.A]) (v₁ := c (!p) (M + 1)) H hK hKn (.P p) [.B, .P (!p)] rfl rfl rfl (fun v hv => fanAboveHumpMiddle_zones (by cases p <;> decide) v (fanAboveHumpMiddle_cover H p hv)) fun ν => ?_
  have key : ∀ w, (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.P p, .B, .P (!p)], fanAboveHumpMiddleKnown c K M ν w z') → (∀ l z, fanAboveHumpMiddlePrice c M w z l = fanAboveHumpMiddlePrice c M ν z l) ∧
      ∀ Z, Z ≤ rungsSide c w (!p) M → Z ≤ rungsRung c w (M + 1) + rungsSide c w p M →
        rungsSide c w p (M + 1) + rungsSide c w (!p) (M + 1) + Z + 2 * (D / 3) ≤ 39 / 20 * fanAboveHumpMiddleOpt G B (c p (M + 1)) (c b' y) w := fun w hw => by
    have ok := hKn w hw.1
    have q1 := fanAboveHumpMiddle_known_P (hw.2 (.P p) (by simp))
    have q2 := fanAboveHumpMiddle_known_P (hw.2 (.P (!p)) (by simp))
    refine ⟨fanAboveHumpMiddle_price_eq (fun a => ?_) (fanAboveHumpMiddle_known_B hK (hw.2 .B (by simp))) q1.2.2, fun Z z1 z2 => fanAboveHumpMiddle_opt_ge ne fun Q hQ => ?_⟩
    · by_cases e : a = p
      · rw [e]; exact q1.1
      · rw [show a = !p by revert e; cases a <;> cases p <;> simp]; exact q2.1
    obtain ⟨k, k', l, l', n, h2, p1, p2, p3, cu, hT⟩ := fanAboveHumpMiddle_tour H hK ok (by omega) (by omega) hQ p
    simp only [hy, show ¬ M + 1 = y by omega, show ¬ M + 1 ≤ M by omega, show ¬ (!p) = p by cases p <;> simp, and_false, and_true, ite_true, ite_false] at p1 p2 p3
    exact fanAboveHumpMiddle_num_PA (ok.near _) (ok.near _) ok.rung (ok.far _) (ok.far _) h2 (by omega) (by omega) (by omega) cu hT z1 z2
  have hKn' : ∀ w, (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.P p, .B, .P (!p)], fanAboveHumpMiddleKnown c K M ν w z') → Okw w := fun w hw => hKn w hw.1
  rcases le_total (fanAboveHumpMiddlePrice c M ν (.P (!p)) [.A]) (fanAboveHumpMiddlePrice c M ν (.P (!p)) [.P p, .A]) with h | h
  · refine fanAboveHumpMiddle_fin H hK hKn' (.P (!p)) [.A] rfl rfl ⟨b', y, hy, rfl⟩ (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
    obtain ⟨k1, k2⟩ := key w hw
    rw [← k1, ← k1] at h
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h ⊢
    have := k2 (rungsSide c w (!p) M) le_rfl (by linarith)
    linarith
  · refine fanAboveHumpMiddle_fin H hK hKn' (.P (!p)) [.P p, .A] (by cases p <;> rfl) rfl ⟨b', y, hy, rfl⟩ (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
    obtain ⟨k1, k2⟩ := key w hw
    rw [← k1, ← k1] at h
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h ⊢
    have := k2 (rungsRung c w (M + 1) + rungsSide c w p M) (by linarith) le_rfl
    linarith

/-- `s` before the middle column, `t` behind it. -/
theorem fanAboveHumpMiddle_AB (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (hx : x ≤ M) (hy : M + 1 < y) (hy' : y ≤ K) : Goal (c b x) (c b' y) := by
  have ne := fanAboveHumpMiddle_exists H hK false (s := c b x) (t := c b' y) .A [.P false, .P true, .B] rfl ⟨b, x, hx, rfl⟩ ⟨b', y, hy, hy', rfl⟩ (by decide)
  refine fanAboveHumpMiddle_go (U₁ := fanAboveHumpMiddleZones c K M [.P false, .P true, .B]) (v₁ := c false M) H hK hKn .A [] rfl ⟨b, x, hx, rfl⟩ ⟨false, M, le_rfl, rfl⟩ (fun v hv => fanAboveHumpMiddle_zones (by decide) v (fanAboveHumpMiddle_cover H false hv)) fun ν₁ => ?_
  obtain ⟨p, hp⟩ : ∃ p, rungsSide c ν₁ p M ≤ rungsSide c ν₁ (!p) M := by
    rcases le_total (rungsSide c ν₁ false M) (rungsSide c ν₁ true M) with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  refine fanAboveHumpMiddle_go (U₁ := fanAboveHumpMiddleZones c K M [.P (!p), .B]) (v₁ := c p (M + 1)) H hK (fun w hw => hKn w hw.1) .A [.P p] rfl ⟨false, M, le_rfl, rfl⟩ rfl (fun v hv => fanAboveHumpMiddle_zones (by cases p <;> decide) v hv) fun ν₂ => ?_
  -- the last two stages, for each way `l₀` from one middle node to the other
  have rest : ∀ l₀ : List Zo, fanAboveHumpMiddleChain (.P p) l₀ = true → fanAboveHumpMiddleLast (.P p) l₀ = .P (!p) → fanAboveHumpMiddleVisits (.P p) l₀ ≤ 1 →
      (∀ w, (∀ a, rungsSide c w a M = rungsSide c ν₂ a M) → rungsRung c w (M + 1) = rungsRung c ν₂ (M + 1) → fanAboveHumpMiddlePrice c M w (.P p) l₀ ≤ rungsRung c w (M + 1) ∧ fanAboveHumpMiddlePrice c M w (.P p) l₀ ≤ rungsSide c w p M + rungsSide c w (!p) M) →
      FanAboveEndPlan G B (fun w => (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A], fanAboveHumpMiddleKnown c K M ν₁ w z') ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A, .P p], fanAboveHumpMiddleKnown c K M ν₂ w z') (c p (M + 1)) (c b' y) (fanAboveHumpMiddleZones c K M [.P (!p), .B])
        fun w => 39 / 20 * fanAboveHumpMiddleOpt G B (c b x) (c b' y) w - fanAboveHumpMiddlePrice c M w .A [] - fanAboveHumpMiddleVisits .A [] * (D / 3) - fanAboveHumpMiddlePrice c M w .A [.P p] - fanAboveHumpMiddleVisits .A [.P p] * (D / 3) := by
    intro l₀ o1 o2 o3 o4
    have last : ∀ (l : List Zo) (z : Zo), fanAboveHumpMiddleLast z l ∈ z :: l := fun l => by
      induction l with
      | nil => intro z; simp [fanAboveHumpMiddleLast]
      | cons z' l ih => intro z; exact List.mem_cons_of_mem _ (ih z')
    have mem : FanAboveHumpMiddleZone.P (!p) ∈ FanAboveHumpMiddleZone.P p :: l₀ := o2 ▸ last l₀ (.P p)
    refine fanAboveHumpMiddle_go (U₁ := fanAboveHumpMiddleZones c K M [.B]) (v₁ := c (!p) (M + 1)) H hK (fun w hw => hKn w hw.1.1) (.P p) l₀ o1 rfl (by rw [o2]; rfl) (fun v hv => fanAboveHumpMiddle_zones (fun z hz => ?_) v hv) fun ν => ?_
    · rcases List.mem_cons.1 hz with rfl | hz
      exacts [Or.inl mem, Or.inr hz]
    have hKn' : ∀ w, (((Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A], fanAboveHumpMiddleKnown c K M ν₁ w z') ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A, .P p], fanAboveHumpMiddleKnown c K M ν₂ w z') ∧ ∀ z' ∈ FanAboveHumpMiddleZone.P p :: l₀, fanAboveHumpMiddleKnown c K M ν w z') → Okw w := fun w hw => hKn w hw.1.1.1
    have key : ∀ w, (((Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A], fanAboveHumpMiddleKnown c K M ν₁ w z') ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.A, .P p], fanAboveHumpMiddleKnown c K M ν₂ w z') ∧ ∀ z' ∈ FanAboveHumpMiddleZone.P p :: l₀, fanAboveHumpMiddleKnown c K M ν w z') →
        (∀ l z, fanAboveHumpMiddlePrice c M w z l = fanAboveHumpMiddlePrice c M ν z l) ∧
        ∀ Z, Z ≤ rungsSide c w (!p) (M + 1) → Z ≤ rungsRung c w (M + 1) + rungsSide c w p (M + 1) → Z ≤ rungsSide c w (!p) M + (rungsSide c w p M + rungsSide c w p (M + 1)) →
          rungsSide c w p M + fanAboveHumpMiddlePrice c M w (.P p) l₀ + Z + 5 * (D / 3) ≤ 39 / 20 * fanAboveHumpMiddleOpt G B (c b x) (c b' y) w := fun w hw => by
      have ok := hKn' w hw
      have q1 := fanAboveHumpMiddle_known_P (hw.2 (.P p) (by simp))
      have q2 := fanAboveHumpMiddle_known_P (hw.2 (.P (!p)) mem)
      have two : ∀ a, a = p ∨ a = !p := fun a => by cases a <;> cases p <;> simp
      have hp' : rungsSide c w p M ≤ rungsSide c w (!p) M := by
        rw [fanAboveHumpMiddle_known_A (hw.1.1.2 .A (by simp)), fanAboveHumpMiddle_known_A (hw.1.1.2 .A (by simp))]; exact hp
      obtain ⟨y1, y2⟩ := o4 w (fanAboveHumpMiddle_known_A (hw.1.2 .A (by simp))) (fanAboveHumpMiddle_known_P (hw.1.2 (.P p) (by simp))).2.2
      refine ⟨fanAboveHumpMiddle_price_eq (fun a => ?_) (fun a => ?_) q1.2.2, fun Z z1 z2 z3 => fanAboveHumpMiddle_opt_ge ne fun Q hQ => ?_⟩
      · rcases two a with e | e <;> rw [e]
        exacts [q1.1, q2.1]
      · rcases two a with e | e <;> rw [e]
        exacts [q1.2.1, q2.2.1]
      obtain ⟨k, k', l, l', n, h2, p1, p2, p3, cu, hT⟩ := fanAboveHumpMiddle_tour H hK ok (by omega) hy' hQ p
      simp only [hx, show ¬ M + 1 = x by omega, show ¬ M + 1 = y by omega, show ¬ y ≤ M by omega, and_false, ite_true, ite_false] at p1 p2 p3
      exact fanAboveHumpMiddle_num_AB (ok.near _) (ok.near _) ok.rung (ok.far _) (ok.far _) h2 (by omega) (by omega) (by omega) cu hT hp' y1 y2 z1 z2 z3
    rcases fanAboveHumpMiddle_least (fanAboveHumpMiddlePrice c M ν (.P (!p)) [.B]) (fanAboveHumpMiddlePrice c M ν (.P (!p)) [.P p, .B]) (fanAboveHumpMiddlePrice c M ν (.P (!p)) [.A, .P p, .B]) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · refine fanAboveHumpMiddle_fin H hK hKn' (.P (!p)) [.B] rfl rfl ⟨b', y, hy, hy', rfl⟩ (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
      obtain ⟨k1, k2⟩ := key w hw
      have d0 := (hKn' w hw).size
      have o3' := mul_le_mul_of_nonneg_right o3 (show 0 ≤ D / 3 by linarith)
      rw [← k1, ← k1] at h h'
      simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h h' ⊢
      have := k2 (rungsSide c w (!p) (M + 1)) le_rfl (by linarith) (by linarith)
      linarith
    · refine fanAboveHumpMiddle_fin H hK hKn' (.P (!p)) [.P p, .B] (by cases p <;> rfl) rfl ⟨b', y, hy, hy', rfl⟩ (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
      obtain ⟨k1, k2⟩ := key w hw
      have d0 := (hKn' w hw).size
      have o3' := mul_le_mul_of_nonneg_right o3 (show 0 ≤ D / 3 by linarith)
      rw [← k1, ← k1] at h h'
      simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h h' ⊢
      have := k2 (rungsRung c w (M + 1) + rungsSide c w p (M + 1)) (by linarith) le_rfl (by linarith)
      linarith
    · refine fanAboveHumpMiddle_fin H hK hKn' (.P (!p)) [.A, .P p, .B] rfl rfl ⟨b', y, hy, hy', rfl⟩ (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
      obtain ⟨k1, k2⟩ := key w hw
      have d0 := (hKn' w hw).size
      have o3' := mul_le_mul_of_nonneg_right o3 (show 0 ≤ D / 3 by linarith)
      rw [← k1, ← k1] at h h'
      simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h h' ⊢
      have := k2 (rungsSide c w (!p) M + (rungsSide c w p M + rungsSide c w p (M + 1))) (by linarith) (by linarith) le_rfl
      linarith
  rcases le_total (rungsRung c ν₂ (M + 1)) (rungsSide c ν₂ p M + rungsSide c ν₂ (!p) M) with h | h
  · refine rest [.P (!p)] (by cases p <;> rfl) rfl (by simp [fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount]) fun w w1 w2 => ?_
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy]
    rw [w1, w1, w2]
    constructor <;> linarith
  · refine rest [.A, .P (!p)] rfl rfl (by simp [fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount]) fun w w1 w2 => ?_
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy]
    rw [w1, w1, w2]
    constructor <;> linarith

/-- `s` and `t` in the middle column, the rung not dearer than the link to `A`, and this one not dearer than the link to `B`. -/
theorem fanAboveHumpMiddle_PQ (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (p : Bool) (h1 : ∀ w, Kn w → rungsSide c w p M ≤ rungsSide c w p (M + 1)) (h2 : ∀ w, Kn w → rungsRung c w (M + 1) ≤ rungsSide c w p M) : Goal (c p (M + 1)) (c (!p) (M + 1)) := by
  have ne := fanAboveHumpMiddle_exists H hK p (s := c p (M + 1)) (t := c (!p) (M + 1)) (.P p) [.A, .P p, .B, .P (!p)] rfl rfl rfl (by cases p <;> decide)
  refine fanAboveHumpMiddle_go (U₁ := fanAboveHumpMiddleZones c K M [.B]) (v₁ := c (!p) (M + 1)) H hK hKn (.P p) [.A, .P (!p)] rfl rfl rfl (fun v hv => fanAboveHumpMiddle_zones (by cases p <;> decide) v (fanAboveHumpMiddle_cover H p hv)) fun ν => ?_
  have hKn' : ∀ w, (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.P p, .A, .P (!p)], fanAboveHumpMiddleKnown c K M ν w z') → Okw w := fun w hw => hKn w hw.1
  have key : ∀ w, (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.P p, .A, .P (!p)], fanAboveHumpMiddleKnown c K M ν w z') → (∀ l z, fanAboveHumpMiddlePrice c M w z l = fanAboveHumpMiddlePrice c M ν z l) ∧
      ∀ Z, Z ≤ rungsSide c w (!p) (M + 1) + rungsSide c w (!p) (M + 1) → Z ≤ rungsSide c w (!p) (M + 1) + (rungsSide c w p (M + 1) + rungsRung c w (M + 1)) → Z ≤ rungsRung c w (M + 1) + (rungsSide c w p (M + 1) + (rungsSide c w p (M + 1) + rungsRung c w (M + 1))) →
        rungsSide c w p M + rungsSide c w (!p) M + Z + 2 * (D / 3) ≤ 39 / 20 * fanAboveHumpMiddleOpt G B (c p (M + 1)) (c (!p) (M + 1)) w := fun w hw => by
    have ok := hKn' w hw
    have q1 := fanAboveHumpMiddle_known_P (hw.2 (.P p) (by simp))
    have q2 := fanAboveHumpMiddle_known_P (hw.2 (.P (!p)) (by simp))
    refine ⟨fanAboveHumpMiddle_price_eq (fanAboveHumpMiddle_known_A (hw.2 .A (by simp))) (fun a => ?_) q1.2.2, fun Z z1 z2 z3 => fanAboveHumpMiddle_opt_ge ne fun Q hQ => ?_⟩
    · by_cases e : a = p
      · rw [e]; exact q1.2.1
      · rw [show a = !p by revert e; cases a <;> cases p <;> simp]; exact q2.2.1
    obtain ⟨k, k', l, l', n, i2, p1, p2, p3, cu, hT⟩ := fanAboveHumpMiddle_tour H hK ok (by omega) (by omega) hQ p
    simp only [show ¬ M + 1 ≤ M by omega, show ¬ (!p) = p by cases p <;> simp, show ¬ p = !p by cases p <;> simp, and_true, ite_true, ite_false] at p1 p2 p3
    exact fanAboveHumpMiddle_num_PQ (ok.near _) (ok.near _) ok.rung (ok.far _) (ok.far _) i2 (by omega) (by omega) (by omega) cu hT (h1 w hw.1) (h2 w hw.1) z1 z2 z3
  rcases fanAboveHumpMiddle_least (fanAboveHumpMiddlePrice c M ν (.P (!p)) [.B, .P (!p)]) (fanAboveHumpMiddlePrice c M ν (.P (!p)) [.B, .P p, .P (!p)]) (fanAboveHumpMiddlePrice c M ν (.P (!p)) [.P p, .B, .P p, .P (!p)]) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · refine fanAboveHumpMiddle_fin H hK hKn' (.P (!p)) [.B, .P (!p)] rfl rfl rfl (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
    obtain ⟨k1, k2⟩ := key w hw
    rw [← k1, ← k1] at h h'
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h h' ⊢
    have := k2 _ le_rfl (by linarith) (by linarith)
    linarith
  · refine fanAboveHumpMiddle_fin H hK hKn' (.P (!p)) [.B, .P p, .P (!p)] (by cases p <;> rfl) rfl rfl (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
    obtain ⟨k1, k2⟩ := key w hw
    rw [← k1, ← k1] at h h'
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h h' ⊢
    have := k2 (rungsSide c w (!p) (M + 1) + (rungsSide c w p (M + 1) + rungsRung c w (M + 1))) (by linarith) le_rfl (by linarith)
    linarith
  · refine fanAboveHumpMiddle_fin H hK hKn' (.P (!p)) [.P p, .B, .P p, .P (!p)] (by cases p <;> rfl) rfl rfl (fun v ⟨z, hz, h⟩ => ⟨z, by simp_all, h⟩) fun w hw => ?_
    obtain ⟨k1, k2⟩ := key w hw
    rw [← k1, ← k1] at h h'
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount] at h h' ⊢
    have := k2 (rungsRung c w (M + 1) + (rungsSide c w p (M + 1) + (rungsSide c w p (M + 1) + rungsRung c w (M + 1)))) (by linarith) (by linarith) le_rfl
    linarith

/-- `s` and `t` in the middle column, the link to `A` not dearer than the rung and than the link to `B`. -/
theorem fanAboveHumpMiddle_PR (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (p : Bool) (h1 : ∀ w, Kn w → rungsSide c w p M ≤ rungsSide c w p (M + 1)) (h2 : ∀ w, Kn w → rungsSide c w p M ≤ rungsRung c w (M + 1)) : Goal (c p (M + 1)) (c (!p) (M + 1)) := by
  have all : ∀ z' ∈ [FanAboveHumpMiddleZone.A, .P p, .P (!p), .B], z' ∈ FanAboveHumpMiddleZone.P p :: [.A, .P p, .B, .P (!p)] := by cases p <;> decide
  have ne := fanAboveHumpMiddle_exists H hK p (s := c p (M + 1)) (t := c (!p) (M + 1)) (.P p) [.A, .P p, .B, .P (!p)] rfl rfl rfl all
  refine fanAboveHumpMiddle_fin H hK hKn (.P p) [.A, .P p, .B, .P (!p)] rfl rfl rfl (fun v hv => ?_) fun w hw => fanAboveHumpMiddle_opt_ge ne fun Q hQ => ?_
  · obtain ⟨z, hz, h⟩ := fanAboveHumpMiddle_cover (M := M) H p hv
    exact ⟨z, all z hz, h⟩
  · have ok := hKn w hw
    obtain ⟨k, k', l, l', n, i2, p1, p2, p3, cu, hT⟩ := fanAboveHumpMiddle_tour H hK ok (by omega) (by omega) hQ p
    simp only [show ¬ M + 1 ≤ M by omega, show ¬ (!p) = p by cases p <;> simp, show ¬ p = !p by cases p <;> simp, and_true, ite_true, ite_false] at p1 p2 p3
    have := fanAboveHumpMiddle_num_PR (ok.near _) (ok.near _) ok.rung (ok.far _) (ok.far _) i2 (by omega) (by omega) (by omega) cu hT (h1 w hw) (h2 w hw)
    simp only [fanAboveHumpMiddlePrice, fanAboveHumpMiddleHeavy, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount]
    linarith

/-! ### The ladder from its other end -/

theorem fanAboveHumpMiddle_turn_side (w : Sym2 V → ℝ) (a : Bool) {j : ℕ} (hj : j < K) : rungsSide (fun a j => c a (K - j)) w a j = rungsSide c w a (K - 1 - j) := by
  unfold rungsSide
  beta_reduce
  rw [Sym2.eq_swap, show K - (j + 1) = K - 1 - j by omega, show K - j = K - 1 - j + 1 by omega]

/-- **The other end**: the same weights are admitted. -/
theorem fanAboveHumpMiddle_turn_ok (hK : M + 2 ≤ K) (h : Okw w) : FanAboveHumpMiddleOk G B (fun a j => c a (K - j)) K (K - M - 2) D w := by
  have e1 : ∀ a, rungsSide (fun a j => c a (K - j)) w a (K - M - 2) = rungsSide c w a (M + 1) := fun a => by
    rw [fanAboveHumpMiddle_turn_side w a (by omega), show K - 1 - (K - M - 2) = M + 1 by omega]
  have e2 : ∀ a, rungsSide (fun a j => c a (K - j)) w a (K - M - 2 + 1) = rungsSide c w a M := fun a => by
    rw [fanAboveHumpMiddle_turn_side w a (by omega), show K - 1 - (K - M - 2 + 1) = M by omega]
  have e3 : rungsRung (fun a j => c a (K - j)) w (K - M - 2 + 1) = rungsRung c w (M + 1) := by
    unfold rungsRung; beta_reduce; rw [show K - (K - M - 2 + 1) = M + 1 by omega]
  have r1 : rungsRung (fun a j => c a (K - j)) w 0 = rungsRung c w K := rfl
  have r2 : rungsRung (fun a j => c a (K - j)) w K = rungsRung c w 0 := by unfold rungsRung; beta_reduce; rw [Nat.sub_self]
  have s1 : ∀ a, ∑ j ∈ Finset.Ico 0 (K - M - 2), rungsSide (fun a j => c a (K - j)) w a j = ∑ j ∈ Finset.Ico (M + 1 + 1) K, rungsSide c w a j := fun a => by
    have := Finset.sum_Ico_reflect (fun j => rungsSide c w a j) 0 (m := K - M - 2) (n := K - 1) (by omega)
    rw [show K - 1 + 1 - (K - M - 2) = M + 1 + 1 by omega, show K - 1 + 1 - 0 = K by omega] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j hj => fanAboveHumpMiddle_turn_side w a (by have := (Finset.mem_Ico.1 hj).2; omega)
  have s2 : ∀ a, ∑ j ∈ Finset.Ico (K - M - 2 + 1 + 1) K, rungsSide (fun a j => c a (K - j)) w a j = ∑ j ∈ Finset.Ico 0 M, rungsSide c w a j := fun a => by
    have := Finset.sum_Ico_reflect (fun j => rungsSide c w a j) (K - M - 2 + 1 + 1) (m := K) (n := K - 1) (by omega)
    rw [show K - 1 + 1 - K = 0 by omega, show K - 1 + 1 - (K - M - 2 + 1 + 1) = M by omega] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j hj => fanAboveHumpMiddle_turn_side w a (Finset.mem_Ico.1 hj).2
  refine ⟨h.pos, h.size, ?_, ?_, fun a => by rw [e1]; exact h.far a, fun a => by rw [e2]; exact h.near a, by rw [e3]; exact h.rung⟩
  · have := h.right
    unfold fanAboveHumpFactorRight at this
    unfold fanAboveHumpFactorLeft
    rw [s1, s1, r1]; exact this
  · have := h.left
    unfold fanAboveHumpFactorLeft at this
    unfold fanAboveHumpFactorRight
    rw [s2, s2, r2]; exact this

/-- **`s` and `t` are the two nodes of the middle column.** -/
theorem fanAboveHumpMiddle_PP (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (p : Bool) : Goal (c p (M + 1)) (c (!p) (M + 1)) := by
  refine fanAboveHumpMiddle_go (U₁ := fun v => v ∈ B) (v₁ := c p (M + 1)) H hK hKn (.P p) [] rfl rfl rfl (fun v hv => Or.inr hv) fun ν => ?_
  have kn : ∀ w, (Kn w ∧ ∀ z' ∈ [FanAboveHumpMiddleZone.P p], fanAboveHumpMiddleKnown c K M ν w z') → rungsSide c w p M = rungsSide c ν p M ∧ rungsSide c w p (M + 1) = rungsSide c ν p (M + 1) ∧ rungsRung c w (M + 1) = rungsRung c ν (M + 1) :=
    fun w hw => fanAboveHumpMiddle_known_P (hw.2 (.P p) (by simp))
  have end_ : ∀ {Kn' : (Sym2 V → ℝ) → Prop}, FanAboveEndPlan G B Kn' (c p (M + 1)) (c (!p) (M + 1)) (fun v => v ∈ B) (fun w => 39 / 20 * fanAboveHumpMiddleOpt G B (c p (M + 1)) (c (!p) (M + 1)) w) →
      FanAboveEndPlan G B Kn' (c p (M + 1)) (c (!p) (M + 1)) (fun v => v ∈ B) (fun w => 39 / 20 * fanAboveHumpMiddleOpt G B (c p (M + 1)) (c (!p) (M + 1)) w - fanAboveHumpMiddlePrice c M w (.P p) [] - fanAboveHumpMiddleVisits (.P p) [] * (D / 3)) := fun h =>
    h.mono (fun _ h => h) (fun _ h => h) fun w _ => by simp [fanAboveHumpMiddlePrice, fanAboveHumpMiddleVisits, fanAboveHumpMiddleCount]
  refine end_ ?_
  rcases le_total (rungsSide c ν p M) (rungsSide c ν p (M + 1)) with h | h
  · rcases le_total (rungsRung c ν (M + 1)) (rungsSide c ν p M) with h' | h'
    · exact fanAboveHumpMiddle_PQ H hK (fun w hw => hKn w hw.1) p (fun w hw => by rw [(kn w hw).1, (kn w hw).2.1]; exact h) fun w hw => by rw [(kn w hw).1, (kn w hw).2.2]; exact h'
    · exact fanAboveHumpMiddle_PR H hK (fun w hw => hKn w hw.1) p (fun w hw => by rw [(kn w hw).1, (kn w hw).2.1]; exact h) fun w hw => by rw [(kn w hw).1, (kn w hw).2.2]; exact h'
  · have e1 : ∀ w, rungsSide (fun a j => c a (K - j)) w p (K - M - 2) = rungsSide c w p (M + 1) := fun w => by
      rw [fanAboveHumpMiddle_turn_side w p (by omega), show K - 1 - (K - M - 2) = M + 1 by omega]
    have e2 : ∀ w, rungsSide (fun a j => c a (K - j)) w p (K - M - 2 + 1) = rungsSide c w p M := fun w => by
      rw [fanAboveHumpMiddle_turn_side w p (by omega), show K - 1 - (K - M - 2 + 1) = M by omega]
    have e3 : ∀ w, rungsRung (fun a j => c a (K - j)) w (K - M - 2 + 1) = rungsRung c w (M + 1) := fun w => by
      unfold rungsRung; beta_reduce; rw [show K - (K - M - 2 + 1) = M + 1 by omega]
    have n1 : ∀ a, c a (M + 1) = (fun a j => c a (K - j)) a (K - M - 2 + 1) := fun a => by beta_reduce; rw [show K - (K - M - 2 + 1) = M + 1 by omega]
    rw [n1, n1]
    rcases le_total (rungsRung c ν (M + 1)) (rungsSide c ν p (M + 1)) with h' | h'
    · exact fanAboveHumpMiddle_PQ H.turn (by omega) (fun w hw => fanAboveHumpMiddle_turn_ok hK (hKn w hw.1)) p (fun w hw => by rw [e1, e2, (kn w hw).1, (kn w hw).2.1]; exact h) fun w hw => by rw [e1, e3, (kn w hw).2.1, (kn w hw).2.2]; exact h'
    · exact fanAboveHumpMiddle_PR H.turn (by omega) (fun w hw => fanAboveHumpMiddle_turn_ok hK (hKn w hw.1)) p (fun w hw => by rw [e1, e2, (kn w hw).1, (kn w hw).2.1]; exact h) fun w hw => by rw [e1, e3, (kn w hw).2.1, (kn w hw).2.2]; exact h'

/-- **Two heavy gaps next to each other, any two different nodes**: ratio `39/20`. -/
theorem fanAboveHumpMiddle_plan (H : RungsLadder G B K c) (hK : M + 2 ≤ K) (hKn : ∀ w, Kn w → Okw w) (hx : x ≤ K) (hy : y ≤ K) (hne : (b, x) ≠ (b', y)) : ∃ W, ModesPlan G Kn B (c b x) (c b' y) (39 / 20) W := by
  have goal : Goal (c b x) (c b' y) := by
    have nx : c b x = (fun a j => c a (K - j)) b (K - x) := by simp only [Nat.sub_sub_self hx]
    have ny : c b' y = (fun a j => c a (K - j)) b' (K - y) := by simp only [Nat.sub_sub_self hy]
    have ok' : ∀ w, Kn w → FanAboveHumpMiddleOk G B (fun a j => c a (K - j)) K (K - M - 2) D w := fun w hw => fanAboveHumpMiddle_turn_ok hK (hKn w hw)
    rcases lt_trichotomy x (M + 1) with h | rfl | h
    · rcases lt_trichotomy y (M + 1) with h' | rfl | h'
      · exact fanAboveHumpMiddle_AA H hK hKn (by omega) (by omega)
      · exact fanAboveHumpMiddle_AP H hK hKn (by omega) b'
      · exact fanAboveHumpMiddle_AB H hK hKn (by omega) h' hy
    · rcases lt_trichotomy y (M + 1) with h' | rfl | h'
      · exact fanAboveHumpMiddle_PA H hK hKn b (by omega)
      · obtain rfl : b' = !b := by revert hne; cases b <;> cases b' <;> simp
        exact fanAboveHumpMiddle_PP H hK hKn b
      · rw [nx, ny, show K - (M + 1) = K - M - 2 + 1 by omega]
        exact fanAboveHumpMiddle_PA H.turn (by omega) ok' b (by omega)
    · rw [nx, ny]
      rcases lt_trichotomy y (M + 1) with h' | rfl | h'
      · exact fanAboveHumpMiddle_AB (c := fun a j => c a (K - j)) (M := K - M - 2) (x := K - x) (y := K - y) H.turn (by omega) ok' (by omega) (by omega) (by omega)
      · rw [show K - (M + 1) = K - M - 2 + 1 by omega]
        exact fanAboveHumpMiddle_AP H.turn (by omega) ok' (by omega) b'
      · exact fanAboveHumpMiddle_AA (c := fun a j => c a (K - j)) (M := K - M - 2) (x := K - x) (y := K - y) H.turn (by omega) ok' (by omega) (by omega)
  obtain ⟨W, w1, w2⟩ := goal
  refine ⟨W, w1, fun w => (w2 w).1.tour (w2 w).2.1, fun w hw Q hQ => ((w2 w).2.2 hw).trans (mul_le_mul_of_nonneg_left (csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩) (by norm_num))⟩
  rintro _ ⟨Q', hQ', rfl⟩
  exact fanAboveHumpMiddle_nonneg (hKn w hw).pos hQ'

end Rule

/-! ### Instances -/

/-- **Two heavy gaps in the middle, `n = 2 M + 1`**: the side links of the gaps `M` and `M + 1` and the rung of column `M + 1` have the lower end `q ^ M`; the other side links any lower ends in `(0, q ^ min(j, n - j)]`, the rungs of the columns `0` and `n` at most `1`, the other rungs any lower ends. -/
theorem fanAboveHumpMiddle_shapes {n M : ℕ} (hM : 1 ≤ M) (hn : n = 2 * M + 1) {q θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (hq : 27 * θ ≤ q - 1) {r : ℕ → ℝ} {σ : Bool → ℕ → ℝ} (r0 : ∀ i, 0 < r i) (s0 : ∀ a j, 0 < σ a j)
    (first : r 0 ≤ 1) (last : r n ≤ 1) (light : ∀ a j, j < n → j ≠ M → j ≠ M + 1 → σ a j ≤ q ^ min j (n - j)) (heavy : ∀ a, σ a M = q ^ M ∧ σ a (M + 1) = q ^ M) (mid : r (M + 1) = q ^ M) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = σ a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) (r := r) (α := σ false) (β := σ true) r0 (s0 false) (s0 true) h1 hx hy hne
  have side : ∀ a, ∀ j < n, rungsSide c I.lo a j = σ a j := fun a j hj => by
    cases a
    exacts [e3 j hj, e2 j hj]
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  subst hn
  have θ0 : 0 ≤ θ := by linarith
  have q1 : 1 < q := by linarith
  have L := (fanAboveHumpFactor_light (β := 4 / 3) q1 θ0 (by linarith) m).2
  have SU : ∑ i ∈ Finset.range (m + 1), q ^ i = ∑ i ∈ Finset.range m, q ^ (i + 1) + 1 := by rw [Finset.sum_range_succ', pow_zero]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range (m + 1), q ^ i := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ i ∈ Finset.range m, q ^ (i + 1) := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by rw [hU]; exact Finset.sum_nonneg fun i _ => pow_nonneg (by linarith) _
  rw [← hS] at L SU
  rw [← hU] at SU
  have θU : 0 ≤ θ * U := mul_nonneg θ0 U0
  have θS : θ * S = θ * U + θ := by rw [SU]; ring
  have rung : ∀ w : Sym2 (Fin I.n) → ℝ, (∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) → ∀ i ≤ 2 * (m + 1) + 1, r i ≤ rungsRung c w i ∧ rungsRung c w i ≤ θ * r i := fun w hw i hi => by
    have k : I.lo s(c false i, c true i) ≤ w s(c false i, c true i) ∧ w s(c false i, c true i) ≤ I.hi s(c false i, c true i) := hw _ (H.rung false hi).1
    have k' : I.lo s(c false i, c true i) = r i := e1 i hi
    rwa [hhi, k'] at k
  have link : ∀ w : Sym2 (Fin I.n) → ℝ, (∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) → ∀ a j, j < 2 * (m + 1) + 1 → σ a j ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ θ * σ a j := fun w hw a j hj => by
    have k : I.lo s(c a j, c a (j + 1)) ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ I.hi s(c a j, c a (j + 1)) := hw _ (H.side _ hj).1
    have k' : I.lo s(c a j, c a (j + 1)) = σ a j := side a j hj
    rwa [hhi, k'] at k
  have D0 : 0 ≤ q ^ (m + 1) := pow_nonneg (by linarith) _
  have up : θ * q ^ (m + 1) ≤ 15 / 4 * q ^ (m + 1) := mul_le_mul_of_nonneg_right h2 D0
  have ok : ∀ w : Sym2 (Fin I.n) → ℝ, (∀ E ∈ I.G.edgeSet, I.lo E ≤ w E ∧ w E ≤ I.hi E) → FanAboveHumpMiddleOk I.G Finset.univ c (2 * (m + 1) + 1) (m + 1) (q ^ (m + 1)) w := fun w hw => by
    have l : ∀ a, ∑ j ∈ Finset.Ico 0 (m + 1), rungsSide c w a j ≤ θ * S := fun a => by
      rw [hS]
      refine fanAboveHumpFactor_sum_up (by omega) fun i hi => ((link w hw a (0 + i) (by omega)).2).trans (mul_le_mul_of_nonneg_left ?_ θ0)
      have := light a (0 + i) (by omega) (by omega) (by omega)
      rwa [show min (0 + i) (2 * (m + 1) + 1 - (0 + i)) = i by omega] at this
    have rr : ∀ a, ∑ j ∈ Finset.Ico (m + 1 + 1 + 1) (2 * (m + 1) + 1), rungsSide c w a j ≤ θ * U := fun a => by
      rw [hU]
      refine fanAboveHumpFactor_sum_down (N := m) (by omega) fun i hi => ((link w hw a (m + 1 + 1 + 1 + i) (by omega)).2).trans (mul_le_mul_of_nonneg_left ?_ θ0)
      have := light a (m + 1 + 1 + 1 + i) (by omega) (by omega) (by omega)
      rwa [show min (m + 1 + 1 + 1 + i) (2 * (m + 1) + 1 - (m + 1 + 1 + 1 + i)) = m - 1 - i + 1 by omega] at this
    have f1 := (rung w hw 0 (Nat.zero_le _)).2.trans (mul_le_mul_of_nonneg_left first θ0)
    have f2 := (rung w hw (2 * (m + 1) + 1) le_rfl).2.trans (mul_le_mul_of_nonneg_left last θ0)
    refine ⟨fun u v huv => (I.lo_pos _ huv.1).le.trans (hw _ huv.1).1, D0, ?_, ?_, fun a => ?_, fun a => ?_, ?_⟩
    · unfold fanAboveHumpFactorLeft
      linarith [l false, l true]
    · unfold fanAboveHumpFactorRight
      linarith [rr false, rr true]
    · have := link w hw a (m + 1) (by omega)
      rw [(heavy a).1] at this
      exact ⟨this.1, this.2.trans up⟩
    · have := link w hw a (m + 1 + 1) (by omega)
      rw [(heavy a).2] at this
      exact ⟨this.1, this.2.trans up⟩
    · have := rung w hw (m + 1 + 1) (by omega)
      rw [mid] at this
      exact ⟨this.1, this.2.trans up⟩
  obtain ⟨W, hW⟩ := fanAboveHumpMiddle_plan H (M := m + 1) (by omega) ok hx hy hne
  rw [← g1, ← g2] at hW
  have gl : ModesGlobal I (39 / 20) W := opposite_global le_rfl hW fun w hw => hw
  refine ⟨I, c, H, hv, hhi, e1, side, g1, g2, ⟨W, gl⟩, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by norm_num) ⟨_, gl⟩

/-- **Rungs and side links `q ^ min(j, n - j)`, every odd `n ≥ 3`, all `q ≥ 103`, any two different nodes**: ratio at most `39/20` for all `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpMiddle_all_pairs {n : ℕ} (hn : 3 ≤ n) (odd : n % 2 = 1) {q θ : ℝ} (hq : 103 ≤ q) (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = q ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I (39 / 20) W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ 39 / 20 := by
  obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M + 1 := ⟨n / 2, by omega⟩
  exact fanAboveHumpMiddle_shapes (M := M) (by omega) rfl h1 h2 (by linarith) (r := fun i => q ^ min i (2 * M + 1 - i)) (σ := fun _ j => q ^ min j (2 * M + 1 - j)) (fun _ => pow_pos (by linarith) _) (fun _ _ => pow_pos (by linarith) _) (by simp) (by simp) (fun _ _ _ _ _ => le_rfl)
    (fun _ => ⟨by congr 1; omega, by congr 1; omega⟩) (by congr 1; omega) b b' hx hy hne

/-- The same as `min ϑ 2 - 1/20`, for `2 < ϑ < 941/251`, where row E2 is open. -/
theorem fanAboveHumpMiddle_all_pairs_below {n : ℕ} (hn : 3 ≤ n) (odd : n % 2 = 1) {q θ : ℝ} (hq : 103 ≤ q) (h1 : 2 < θ) (h2 : θ < 941 / 251) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ e, I.hi e = θ * I.lo e) ∧ (∀ i ≤ n, rungsRung c I.lo i = q ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = q ^ min j (n - j)) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (39 / 20)) J ∧ ratio (fanAboveLastRule (39 / 20)) J ≤ min θ 2 - 1 / 20 := by
  obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, -, k⟩ := fanAboveHumpMiddle_all_pairs hn odd hq (by linarith) (by linarith) b b' hx hy hne
  refine ⟨I, c, H, hv, h0, e1, e2, g1, g2, fun J hJ => ⟨(k J hJ).1, (k J hJ).2.trans ?_⟩⟩
  rw [min_eq_right h1.le]; norm_num

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpMiddle
