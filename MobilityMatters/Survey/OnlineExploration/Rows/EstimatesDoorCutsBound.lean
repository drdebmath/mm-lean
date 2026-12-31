module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorManyCuts

@[expose] public section

/-!
# Online exploration, variant `estimates`: one cut below growth `2 (1 + 10^-10)`, the exact condition, at `ϑ = 2`

Hub task #8019 (continues #8001, `EstimatesDoorManyCuts`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**Item (2) of the task, one cut at growth below `2 (1 + 10^-10)`, is answered for the invariant `DoorInnerCosts`**, in both directions: the exact condition is proved.
**Item (1) stays open**: whether rows with any number of cuts are parts, for `DoorInnerCosts` or for a stronger invariant.  The only new fact on it is that `DoorInnerCosts` already bounds `Q`.

*Growth* is the factor from the lower end `o` of the cuts of a row to the lower end `H'` of the cuts beside that row.  A *part* is a set of nodes with two ports that satisfies `DoorInnerGood`, that is `DoorInnerCosts` with some numbers.
The words for cuts are those of `EstimatesDoorForced` and `EstimatesDoorEndPort`.

## Results

1. **One link is a part exactly if `2 (1 + 10^-11) hi ≤ (2 + 10^-10) H`** (`doorCutsBound_link_iff`), where `hi` is its upper end and `H` the lower end of the cuts beside it.  The same holds for a row of one cut between two nodes (`doorCutsBound_one_iff`).
2. **So growth from `9/5` on is not enough for one cut** (`doorCutsBound_not_part`, `doorCutsBound_rows`): two single nodes are parts and all conditions of a layout hold, but their row is not a part.  It is the invariant that fails there; no bound on the ratio of an algorithm follows.
3. **The old condition was a little too strong** (`doorCutsBound_growth`).  For links up to `2 (1 + 10^-10) o` the least growth lies between `2 (1 + 5.9 · 10^-11)` and `2 (1 + 6.1 · 10^-11)`.  For links up to `2 o` it lies between `2 (1 - 4.1 · 10^-11)` and `2`.
4. **Nested rows with the exact condition are parts at every depth** (`doorCutsBound_nest`).  Their trees are instances with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on them (`doorCutsBound_tree`).  The nested rows of `EstimatesDoorManyCuts` are among them (`doorCutsBound_of_many`).
5. **Growth `2` at every level**, for cuts `[o, 2 o]` and rows of `1` to `7.5 · 10^8` cuts (`doorCutsBound_row_two`, `doorCutsBound_all_levels`).
6. **`DoorInnerCosts` bounds `Q`**: `R - 2 F + g ≤ Q ≤ 2 R - F - g`, so `|Q| ≤ 2 · 10^11 · g` (`doorCutsBound_between`, `doorCutsBound_abs`).

## Why

*One cut.*  Offline may leave out the only link and make two closed tours that cost nothing.  A round trip of the robot costs `2 hi`, and by `capR` the gain `g` is at least `2 hi / 10^11`.  The field `split` allows `(2 + 10^-10) H` for both.
In the other direction the plans are to cross the link, and to cross it twice, with `g = Q = 2 hi / 10^11`.

*The number `Q`.*  The robot's round trip is itself a closed offline tour, and its walk is an offline walk.  The fields `even` and `odd` for these two give both bounds.  So an invariant that only adds a bound `|Q| ≤ C g` with `C ≥ 2 · 10^11` is the old one, for parts with two ports and weights that are not negative.
For item (1) a row needs gain beyond what the caps ask of its parts.

No computation, search or simulation was used, neither in the proofs nor to find them.  The proofs about copies, trees and instances follow those of `EstimatesDoorManyCuts`, for the weaker condition.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) offline costs are not negative | `doorCutsBound_cost_nonneg` | PROVED (hypotheses: `ClosedUse`, weights of links at least `0`) |
| (none) the round trip as an offline tour | `doorCutsBound_loop` | PROVED (hypotheses: `DoorInnerCosts`, weights in the intervals) |
| (none) **`Q` between two numbers** | `doorCutsBound_between` | PROVED (hypotheses: `DoorInnerCosts`, `p ≠ q`, weights in the intervals) |
| (none) **`abs Q ≤ 2 · 10^11 · g`** | `doorCutsBound_abs` | PROVED (hypotheses: the same, and these weights are at least `0` on links) |
| (none) what one link needs | `doorCutsBound_need` | PROVED (hypotheses: a link, `0 ≤ lo ≤ hi`, `DoorInnerCosts`) |
| (none) this is enough | `doorCutsBound_link` | PROVED (hypotheses: a link, `0 < lo ≤ hi ≤ 2 (1 + 10^-10) lo`, the condition) |
| (none) **one link, exactly** | `doorCutsBound_link_iff` | PROVED (hypotheses: a link, `0 < lo ≤ hi ≤ 2 (1 + 10^-10) lo`) |
| (none) the link of a row of one cut | `doorCutsBound_adj` | PROVED (hypotheses: `MissFrame`, `N = 1`) |
| (none) **a row of one cut, exactly** | `doorCutsBound_one_iff` | PROVED (hypotheses: `MissFrame`, `N = 1`, both parts are single nodes, `lo ≤ hi ≤ 2 (1 + 10^-10) o`) |
| (none) rows of two nodes for each next cut | `doorCutsBound_rows` | PROVED (hypotheses: `1 ≤ β ≤ 1 + 10^-10`, `c ≥ 9/5`) |
| (none) the numbers | `doorCutsBound_growth` | PROVED (no hypothesis) |
| (none) **a row of parts that is not a part** | `doorCutsBound_not_part` | PROVED (hypotheses: `9/5 ≤ c ≤ 2 (1 - 4.1 · 10^-11)`) |
| (none) rows of two or more cuts; nested rows | `DoorCutsBoundLong`, `DoorCutsBoundNest` | definitions |
| (none) they are nested rows of `EstimatesDoorPairs`; a part with one port is one node; copies | `DoorCutsBoundNest.pairs`, `DoorCutsBoundNest.lone`, `DoorCutsBoundNest.copy` | PROVED (hypothesis: `DoorCutsBoundNest`; for the second `p = q`; for the third the copy has the same links and intervals) |
| (none) **nested rows of any depth are parts** | `doorCutsBound_nest` | PROVED (hypothesis: `DoorCutsBoundNest`, which contains the exact condition and `lo ≤ hi` for `N = 1` and `DoorCutsBoundLong` for `N ≥ 2`) |
| (none) the old nested rows are among them | `doorCutsBound_of_many` | PROVED (hypotheses: `DoorManyCutsNest`, `lo ≤ hi` on links) |
| (none) trees of boxes | `DoorCutsBoundTree` | definition |
| (none) their nested rows | `DoorCutsBoundTree.pairs`, `DoorCutsBoundTree.box` | PROVED (hypothesis: `DoorCutsBoundTree`) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorCutsBound_tree` | PROVED (hypothesis: `DoorCutsBoundTree`, which contains growth `9/5` and the conditions on `M = 0` and `M ≥ 1`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsBound_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) **growth `2` is enough** | `doorCutsBound_row_two` | PROVED (hypotheses: `o > 0`, all parts are trees at `o`, `M + 1 ≤ 7.5 · 10^8`, `DoorPairsPattern`, `2 o ≤ o'`, all cuts `[o, 2 o]`) |
| (none) one link as a box | `doorCutsBoundLink` | definition |
| (none) **growth exactly `2` at every depth** | `doorCutsBound_all_levels` | PROVED (hypotheses: `ℓ n + 1 ≤ 7.5 · 10^8`, `DoorPairsPattern` for each row) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- **Item (1)**: rows with more than `1.5 · 10^9` cuts, and rows with more than `4 · 10^8` cuts if `2 H' < (31/10 + 12 N / 10^10) · o`.  Neither a stronger invariant for them nor a long row of parts that is not a part is given.
- Trees with a row of one cut whose growth is below the exact condition.  `DoorInnerCosts` fails for that row; whether another invariant works, or whether such instances have a large ratio, is open.
- Growth below `9/5`, for rows of any length.  For rows of two or more cuts it is not shown that their conditions are needed.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constants `2 - 1/(1.5 · 10^11)` and `2 · 10^11` are not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsBound

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames
open MobilityMatters.Survey.OnlineExploration.EstimatesNested
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddleParts
open MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow
open MobilityMatters.Survey.OnlineExploration.EstimatesClosedTours
open MobilityMatters.Survey.OnlineExploration.EstimatesPortPlans
open MobilityMatters.Survey.OnlineExploration.EstimatesFullCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesRowLengths
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSided
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedNest
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedMix
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorRuns
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorWalks
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorAny
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorPairs
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorAlone
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorBoth
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorNoFull
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorShort
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorInner
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorThrees
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorTurns
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorForced
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorPacked
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorPackedTurns
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorEndPort
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorManyCuts

/-! ## The number `Q` of a part is bounded by its gain -/

section Bound

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H g Q : ℝ} {F R : (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ} {μ : Sym2 V → ℕ}

omit [DecidableEq V] in
/-- Passages over links whose weights are not negative cost at least `0`. -/
theorem doorCutsBound_cost_nonneg (U : ClosedUse G S p q μ) (h0 : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → 0 ≤ w s(x, y)) : 0 ≤ closedCost S μ w := by
  unfold closedCost
  refine div_nonneg (Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => ?_) zero_le_two
  by_cases h : μ s(x, y) = 0
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg _) (h0 x hx y hy (U.link x hx y hy h))

/-- **The robot's own round trip is a closed offline tour that joins the ports**, so some such tour costs at most `R`. -/
theorem doorCutsBound_loop (P : DoorInnerCosts G lo hi S p q H g Q F R) (hw : GrowthOk G S lo hi w) :
    ∃ μ, ClosedUse G S p p μ ∧ ClosedUse G S p q μ ∧ Even (closedDeg S μ p) ∧ ClosedJoin S p q μ ∧ closedCost S μ w ≤ R w := by
  obtain ⟨W, -, t⟩ := P.loop S subset_rfl
  obtain ⟨c1, -, c3, -⟩ := closed_tour (w := w) ((t w).1.tour (t w).2.1)
  refine ⟨_, c1, ⟨c1.link, fun v hv h _ => c1.even v hv h h, fun U hU hn hO => Or.inl ((c1.cov U hU hn hO).elim id id)⟩, c1.port P.memp, fun U hU hO hp => ?_, c3.le.trans ((t w).2.2 hw)⟩
  by_contra hq
  have := (c1.cov (S \ U) Finset.sdiff_subset ⟨q, Finset.mem_sdiff.2 ⟨P.memq, hq⟩⟩ hO.compl).elim id id
  exact (Finset.mem_sdiff.1 this).2 hp

/-- **`Q` lies between numbers that the robot's own prices give**: its round trip is an offline tour, its walk an offline walk. -/
theorem doorCutsBound_between (P : DoorInnerCosts G lo hi S p q H g Q F R) (ne : p ≠ q) (hw : GrowthOk G S lo hi w) : R w - 2 * F w + g ≤ Q ∧ Q ≤ 2 * R w - F w - g := by
  constructor
  · obtain ⟨W, -, t⟩ := P.thru S subset_rfl
    obtain ⟨c1, -, c3, c4⟩ := closed_tour (w := w) ((t w).1.tour (t w).2.1)
    have := (P.odd w hw _ c1 (c4 ne)).2
    have := (t w).2.2 hw
    linarith
  · obtain ⟨μ, -, u, e, j, c⟩ := doorCutsBound_loop P hw
    have := (P.even w hw μ u e j).1
    linarith

/-- **`DoorInnerCosts` itself bounds `Q`**: `|Q| ≤ 2 · 10^11 · g`, if some weights fit and are not negative.  So an invariant with a bound of this form on `Q` is not stronger than `DoorInnerCosts`. -/
theorem doorCutsBound_abs (P : DoorInnerCosts G lo hi S p q H g Q F R) (ne : p ≠ q) (hw : GrowthOk G S lo hi w) (h0 : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → 0 ≤ w s(x, y)) : |Q| ≤ 200000000000 * g := by
  obtain ⟨a, b⟩ := doorCutsBound_between P ne hw
  have g0 := P.posg
  have cF := P.capF w hw
  have cR := P.capR w hw
  have R0 : 0 ≤ R w := by
    obtain ⟨μ, -, u, -, -, c⟩ := doorCutsBound_loop P hw
    exact (doorCutsBound_cost_nonneg u h0).trans c
  have F0 : 0 ≤ F w := by
    obtain ⟨W, -, t⟩ := P.thru S subset_rfl
    obtain ⟨c1, -, c3, -⟩ := closed_tour (w := w) ((t w).1.tour (t w).2.1)
    exact (doorCutsBound_cost_nonneg c1 h0).trans (c3.le.trans ((t w).2.2 hw))
  rw [abs_le]
  constructor <;> linarith

end Bound

/-! ## One link as a part: the exact condition -/

section Link

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {a b : V} {H g Q : ℝ} {F R : (Sym2 V → ℝ) → ℝ}

/-- **What one link needs**: offline leaves it out at no cost, and the robot goes over it twice.  `hi` is the upper end of the link, `H` the lower end of the cuts beside it.
The second summand `1/10^11` is the gain that `capR` asks for. -/
theorem doorCutsBound_need (hab : G.Adj a b) (l0 : 0 ≤ lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (P : DoorInnerCosts G lo hi {a, b} a b H g Q F R) :
    2 * (1 + 1 / 100000000000) * hi s(a, b) ≤ (2 + 1 / 10000000000) * H := by
  have ne := hab.ne
  have ma : a ∈ ({a, b} : Finset V) := by simp
  have mb : b ∈ ({a, b} : Finset V) := by simp
  have hw : GrowthOk G {a, b} lo hi hi := fun x y hxy => by
    obtain ⟨h1, h2, h3⟩ := hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at h2 h3
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · exact absurd rfl h1.ne
    · exact ⟨h, le_rfl⟩
    · rw [Sym2.eq_swap]; exact ⟨h, le_rfl⟩
    · exact absurd rfl h1.ne
  -- a round trip passes the link at least twice
  have two : 2 * hi s(a, b) ≤ R hi := by
    obtain ⟨μ, u, -, e, -, c⟩ := doorCutsBound_loop P hw
    have z1 := oneSidedNest_loop u ma
    have z2 := oneSidedNest_loop u mb
    have cost : closedCost {a, b} μ hi = μ s(a, b) * hi s(a, b) := by
      unfold closedCost
      rw [Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, z1, z2, Sym2.eq_swap (a := b) (b := a)]; push_cast; ring
    have deg : closedDeg {a, b} μ a = μ s(a, b) := by unfold closedDeg; rw [Finset.sum_pair ne, z1, zero_add]
    rw [deg] at e
    have n0 : μ s(a, b) ≠ 0 := fun z => by
      have := (u.cov {b} (by simp) (by simp) fun x hx y hy hn => by
        rw [Finset.mem_singleton] at hx hn
        obtain rfl : y = a := by simpa [hn] using hy
        rw [hx, Sym2.eq_swap]; exact z).elim id id
      exact ne (Finset.mem_singleton.1 this)
    have := doorInner_times (x := hi s(a, b)) (show 2 ≤ μ s(a, b) by obtain ⟨m, hm⟩ := e; omega) (l0.trans h)
    rw [cost] at c
    push_cast at this
    linarith
  -- offline makes two closed tours without any link
  have none : ClosedUse G {a, b} a b (fun _ => 0) := ⟨fun _ _ _ _ h => absurd rfl h, fun _ _ _ _ => by simp [closedDeg], fun U hU hn _ => by
    obtain ⟨x, hx⟩ := hn
    have := hU hx
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    exacts [Or.inl hx, Or.inr hx]⟩
  have s := (P.split hi hw _ none (by simp [closedDeg])).2
  have z : closedCost {a, b} (fun _ => 0) hi = 0 := by simp [closedCost]
  rw [z] at s
  have := P.capR hi hw
  linarith

/-- **This is enough too.**  The link has an interval with factor at most `2 (1 + 10^-10)`. -/
theorem doorCutsBound_link (hab : G.Adj a b) (l0 : 0 < lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * lo s(a, b)) (hH : 2 * (1 + 1 / 100000000000) * hi s(a, b) ≤ (2 + 1 / 10000000000) * H) :
    DoorInnerCosts G lo hi {a, b} a b H (2 / 100000000000 * hi s(a, b)) (2 / 100000000000 * hi s(a, b)) (fun w => w s(a, b)) fun w => 2 * w s(a, b) := by
  have P := doorInner_link hab l0 le_rfl h2 (le_refl (2 * fullCutsBand * lo s(a, b)))
  have small : 2 / 100000000000 * hi s(a, b) ≤ 1 / 10000000000 * lo s(a, b) := by unfold fullCutsBand at h2; linarith
  have num : ∀ {w}, GrowthOk G {a, b} lo hi w → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ hi s(a, b) := fun hw => hw a b ⟨hab, P.memp, P.memq⟩
  refine ⟨P.memp, P.memq, by linarith, P.thru, P.back, P.loop, P.pool, fun w hw μ U e => ?_, fun w hw μ U e J => ?_, fun w hw μ U e => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have := P.odd w hw μ U e; constructor <;> linarith
  · have := P.even w hw μ U e J; constructor <;> linarith
  · have c := doorCutsBound_cost_nonneg (w := w) U fun x hx y hy hxy => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have := num hw
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy.ne
      · linarith
      · rw [Sym2.eq_swap]; linarith
      · exact absurd rfl hxy.ne
    have := num hw
    constructor <;> linarith
  · have := num hw; linarith
  · have := num hw; linarith

/-- **One link is a part exactly if** `2 (1 + 10^-11) hi ≤ (2 + 10^-10) H`. -/
theorem doorCutsBound_link_iff (hab : G.Adj a b) (l0 : 0 < lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * lo s(a, b)) :
    DoorInnerGood G lo hi {a, b} a b H ↔ 2 * (1 + 1 / 100000000000) * hi s(a, b) ≤ (2 + 1 / 10000000000) * H :=
  ⟨fun ⟨_, _, _, _, P, _⟩ => doorCutsBound_need hab l0.le h P, fun hH => ⟨_, _, _, _, doorCutsBound_link hab l0 h h2 hH, fun e => absurd e hab.ne⟩⟩

end Link

/-! ## Rows of one cut -/

section One

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

omit [DecidableEq V] in
/-- The only cut of a row of one cut joins its two ends. -/
theorem doorCutsBound_adj (E : MissFrame G lo N S p q H (fun _ => o) k H') (N1 : N = 1) : G.Adj (p 0) (p 1) := by
  subst N1
  have c := E.cut 0 one_pos
  have k0 : k 0 = .full := by
    have c := doorEndPort_kinds c
    rcases c.1 E.first with a | a
    · exact a
    · rcases c.2 E.last with b | b
      · exact b
      · rw [a] at b; cases b
  rw [k0] at c
  exact c _ _ (Or.inl rfl) (Or.inl rfl)

/-- **A row of one cut between two nodes is a part exactly if** `2 (1 + 10^-11) hi ≤ (2 + 10^-10) H'`, with the upper end `hi` of its link and the next cut `H'`. -/
theorem doorCutsBound_one_iff (E : MissFrame G lo N S p q H (fun _ => o) k H') (N1 : N = 1) (s0 : S 0 = {p 0}) (s1 : S 1 = {p 1}) (h : lo s(p 0, p 1) ≤ hi s(p 0, p 1)) (h2 : hi s(p 0, p 1) ≤ 2 * fullCutsBand * o) :
    DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' ↔ 2 * (1 + 1 / 100000000000) * hi s(p 0, p 1) ≤ (2 + 1 / 10000000000) * H' := by
  have ad := doorCutsBound_adj E N1
  subst N1
  have e : growthNodes 1 S = {p 0, p 1} := by
    ext v
    rw [closed_nodes, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi', hv⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl
      · rw [s0] at hv; exact Or.inl (Finset.mem_singleton.1 hv)
      · rw [s1] at hv; exact Or.inr (Finset.mem_singleton.1 hv)
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by rw [s0]; simp⟩
      · exact ⟨1, le_rfl, by rw [s1]; simp⟩
  have o0 := E.pos 0 one_pos
  have low : o ≤ lo s(p 0, p 1) := E.low 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad
  have b0 : (0 : ℝ) ≤ 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  rw [e]
  exact doorCutsBound_link_iff ad (o0.trans_le low) h (h2.trans (mul_le_mul_of_nonneg_left low b0))

/-- **Rows of parts that are not parts.**  Two single nodes, one link `[β, 2 β]` with `1 ≤ β ≤ 1 + 10^-10`, cuts of weight `1`, the next cut `c ≥ 9/5`.  All conditions of a layout hold and both nodes are parts for `DoorInnerCosts`, but the row is a part only if `4 (1 + 10^-11) β ≤ (2 + 10^-10) c`. -/
theorem doorCutsBound_rows {β c : ℝ} (h1 : 1 ≤ β) (h2 : β ≤ fullCutsBand) (hc : 9 / 5 ≤ c) :
    ∃ (lo hi : Sym2 Bool → ℝ) (S : ℕ → Finset Bool) (p : ℕ → Bool) (H : ℕ → ℝ) (k : ℕ → MissKind), (∀ e, lo e = β ∧ hi e = 2 * lo e) ∧ DoorPairsLayout DoorManyCutsAny ⊤ lo hi 1 S p p H 1 k c ∧
      (∀ i ≤ 1, DoorInnerGood ⊤ lo hi (S i) (p i) (p i) (H i)) ∧ (DoorInnerGood ⊤ lo hi (growthNodes 1 S) (p 0) (p 1) c ↔ 4 * (1 + 1 / 100000000000) * β ≤ (2 + 1 / 10000000000) * c) := by
  let p : ℕ → Bool := fun i => decide (i ≠ 0)
  have p01 : ∀ {i}, i < 1 → p i = false ∧ p (i + 1) = true := fun {i} h => by
    obtain rfl : i = 0 := by omega
    exact ⟨rfl, rfl⟩
  have E : MissFrame (⊤ : SimpleGraph Bool) (fun _ => β) 1 (fun i => {p i}) p p (fun _ => 0) (fun _ => 1) (fun _ => .full) c := by
    refine ⟨one_pos, rfl, rfl, fun _ _ => one_pos, fun i hi x y hx hy => ?_, fun _ _ _ _ _ _ _ => h1, fun i hi j hj hij => ?_, fun i j hij hj x hx y hy _ => ?_, fun _ _ => ⟨zero_le_one, zero_le_one⟩, fun _ _ => by linarith⟩
    · obtain ⟨a, b⟩ := p01 hi
      rw [or_self] at hx hy
      rw [hx, hy, a, b, SimpleGraph.top_adj]; decide
    · rw [Finset.disjoint_singleton]
      show decide (i ≠ 0) ≠ decide (j ≠ 0)
      intro h
      have := decide_eq_decide.1 h
      omega
    · exact ⟨by omega, Or.inl (Finset.mem_singleton.1 hx), Or.inl (Finset.mem_singleton.1 hy)⟩
  refine ⟨fun _ => β, fun _ => 2 * β, fun i => {p i}, p, fun _ => 0, fun _ => .full, fun _ => ⟨rfl, rfl⟩, ⟨E, fun _ _ _ _ _ _ _ => by linarith, fun i h0 h1 => by omega, trivial⟩, fun i _ => ⟨_, _, _, _, doorInner_node (p i) le_rfl, fun _ => rfl⟩, ?_⟩
  rw [doorCutsBound_one_iff E rfl rfl rfl (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- **The growth that a row of one cut needs.**  For links up to `2 (1 + 10^-10)` it lies between `2 (1 + 5.9 · 10^-11)` and `2 (1 + 6.1 · 10^-11)`, for links up to `2` it is less than `2`: growth `2` is enough, growth `2 (1 - 4.1 · 10^-11)` is not. -/
theorem doorCutsBound_growth : ((2 + 1 / 10000000000) * (2 * (1 + 59 / 1000000000000)) < 4 * (1 + 1 / 100000000000) * fullCutsBand ∧ 4 * (1 + 1 / 100000000000) * fullCutsBand ≤ (2 + 1 / 10000000000) * (2 * (1 + 61 / 1000000000000)) ∧ 2 * (1 + 61 / 1000000000000) < 2 * fullCutsBand) ∧
    ((2 + 1 / 10000000000) * (2 * (1 - 41 / 1000000000000)) < 4 * (1 + 1 / 100000000000) * (1 : ℝ) ∧ 4 * (1 + 1 / 100000000000) * (1 : ℝ) ≤ (2 + 1 / 10000000000) * 2) := by
  unfold fullCutsBand; norm_num

/-- **Growth from `9/5` on is not enough for one cut**, although all other conditions hold: for each `c` from `9/5` to `2 (1 - 4.1 · 10^-11)` there is a row of two nodes with the link `[1, 2]` and the next cut `c` that is not a part. -/
theorem doorCutsBound_not_part {c : ℝ} (hc : 9 / 5 ≤ c) (hc' : c ≤ 2 * (1 - 41 / 1000000000000)) :
    ∃ (lo hi : Sym2 Bool → ℝ) (S : ℕ → Finset Bool) (p : ℕ → Bool) (H : ℕ → ℝ) (k : ℕ → MissKind), (∀ e, lo e = 1 ∧ hi e = 2 * lo e) ∧ DoorPairsLayout DoorManyCutsAny ⊤ lo hi 1 S p p H 1 k c ∧
      (∀ i ≤ 1, DoorInnerGood ⊤ lo hi (S i) (p i) (p i) (H i)) ∧ ¬ DoorInnerGood ⊤ lo hi (growthNodes 1 S) (p 0) (p 1) c := by
  obtain ⟨lo, hi, S, p, H, k, a, b, d, e⟩ := doorCutsBound_rows le_rfl rowLengths_one.2 hc
  refine ⟨lo, hi, S, p, H, k, a, b, d, fun h => ?_⟩
  have := e.1 h
  linarith

end One

/-! ## Nested rows -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ}

/-- **What a row of two or more cuts needs**, as in `DoorManyCutsFits`. -/
def DoorCutsBoundLong (N : ℕ) (o H' : ℝ) : Prop := N ≤ 15 * 10 ^ 8 ∧ (31 / 10 + N * (12 / 10000000000)) * o ≤ 2 * H'

/-- **Nested rows with the exact condition for rows of one cut** (`one`); longer rows satisfy `DoorCutsBoundLong`.  The cuts are arbitrary. -/
inductive DoorCutsBoundNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorCutsBoundNest G lo hi {v} v v H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorCutsBoundNest G lo hi S p q H) : DoorCutsBoundNest G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H')
      (one : N = 1 → lo s(p 0, p 1) ≤ hi s(p 0, p 1) ∧ 2 * (1 + 1 / 100000000000) * hi s(p 0, p 1) ≤ (2 + 1 / 10000000000) * H') (long : 2 ≤ N → DoorCutsBoundLong N o H') (h : ∀ i, i ≤ N → DoorCutsBoundNest G lo hi (S i) (p i) (q i) (H i)) :
      DoorCutsBoundNest G lo hi (growthNodes N S) (p 0) (p N) H'

theorem DoorCutsBoundNest.pairs (h : DoorCutsBoundNest G lo hi S p q H) : DoorPairsNest DoorManyCutsAny G lo hi S p q H := by
  induction h with
  | node v hH => exact .node v hH
  | flip _ ih => exact .flip ih
  | row X _ _ _ ih => exact .row X ih

/-- A part with one port is one node. -/
theorem DoorCutsBoundNest.lone (h : DoorCutsBoundNest G lo hi S p q H) : p = q → S = {p} := by
  induction h with
  | node v _ => exact fun _ => rfl
  | flip _ ih => exact fun e => by rw [ih e.symm, e]
  | @row N S p q H o k H' X _ _ h _ =>
    exact fun e => (Finset.disjoint_left.1 (X.frame.apart 0 (Nat.zero_le _) N le_rfl X.frame.some.ne) (h 0 (Nat.zero_le _)).pairs.mem.1 (e ▸ (h N le_rfl).pairs.mem.1)).elim

/-- **Every such nested row, of any depth, is a part.** -/
theorem doorCutsBound_nest (h : DoorCutsBoundNest G lo hi S p q H) : DoorInnerGood G lo hi S p q H := by
  induction h with
  | node v hH => exact ⟨_, _, _, _, doorInner_node v hH, fun _ => rfl⟩
  | flip _ ih => exact ih.flip
  | @row N S p q H o k H' X one long h ih =>
    have E := X.frame
    by_cases l : 2 ≤ N
    · obtain ⟨a, b⟩ := long l
      exact doorEndPort_layout_any X a l b ih
    · have N1 : N = 1 := by have := E.some; omega
      have ad := doorCutsBound_adj E N1
      obtain ⟨u, v⟩ := one N1
      subst N1
      exact (doorCutsBound_one_iff E rfl ((h 0 (by omega)).lone E.first) ((h 1 le_rfl).lone E.last) u (X.high 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad)).2 v

/-- **The nested rows of `EstimatesDoorManyCuts` are among them**, if the intervals of the links are not empty. -/
theorem doorCutsBound_of_many (r : ∀ x y, G.Adj x y → lo s(x, y) ≤ hi s(x, y)) (h : DoorManyCutsNest G lo hi S p q H) : DoorCutsBoundNest G lo hi S p q H := by
  induction h with
  | node v hH => exact .node v hH
  | flip _ ih => exact .flip ih
  | @row N S p q H o k H' X fits _ ih =>
    refine .row X (fun N1 => ?_) (fun l => ⟨(fits.2 l).1, (fits.2 l).2.2⟩) ih
    have ad := doorCutsBound_adj X.frame N1
    have o0 := X.frame.pos 0 X.frame.some
    have a := X.high 0 X.frame.some _ _ (Or.inl rfl) (Or.inl rfl) ad
    have b := fits.1 N1
    refine ⟨r _ _ ad, ?_⟩
    unfold fullCutsBand at a b
    linarith

/-- A copy of such rows inside another graph. -/
theorem DoorCutsBoundNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorCutsBoundNest G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsBoundNest G' lo' hi' (S.map f) (f p) (f q) H := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H o k H' X one long h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).pairs.mem) hf
    rw [firstLinks_nodes_map]
    refine DoorCutsBoundNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ (fun N1 => ?_) long
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    obtain ⟨e1, e2⟩ := (hf (p 0) (growth_sub (Nat.zero_le _) S (h 0 (Nat.zero_le _)).pairs.mem.1) (p 1) (growth_sub N1.ge S (h 1 N1.ge).pairs.mem.1)).2 (doorCutsBound_adj X.frame N1)
    show lo' s(f (p 0), f (p 1)) ≤ hi' s(f (p 0), f (p 1)) ∧ 2 * (1 + 1 / 100000000000) * hi' s(f (p 0), f (p 1)) ≤ (2 + 1 / 10000000000) * H'
    rw [e1, e2]
    exact one N1

end Nest

/-! ## Trees, and growth `2` at every level -/

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ}

/-- **Trees of boxes**: a row has `M + 1` cuts of any kinds and growth at least `9/5`.  A row of one cut has a link `[c o, 2 c o]`, and its condition is the exact one; longer rows satisfy `DoorCutsBoundLong`. -/
inductive DoorCutsBoundTree : ℝ → GrowthBox → Prop
  | flip {o : ℝ} {X : GrowthBox} (h : DoorCutsBoundTree o X) : DoorCutsBoundTree o (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ} (h0 : 0 < o) (h : ∀ j, DoorCutsBoundTree o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ) (grow : 9 / 5 * o ≤ o')
      (one : M = 0 → 4 * (1 + 1 / 100000000000) * (c s(firstDoor X false 0, firstDoor X false 1) * o) ≤ (2 + 1 / 10000000000) * o') (long : 1 ≤ M → DoorCutsBoundLong (M + 1) o o') : DoorCutsBoundTree o' (missBox X o c κ)

theorem DoorCutsBoundTree.pairs {X : GrowthBox} (h : DoorCutsBoundTree o X) : DoorPairsTree DoorManyCutsAny o X := by
  induction h with
  | flip _ ih => exact .flip ih
  | row h0 _ hc hκ grow _ _ ih => exact .row h0 ih hc hκ grow

/-- **The nested rows of such a tree.** -/
theorem DoorCutsBoundTree.box {X : GrowthBox} (h : DoorCutsBoundTree o X) : @DoorCutsBoundNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) o := by
  induction h with
  | @flip o X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsBoundNest.flip ih
  | @row M X o o' h0 h c hc κ hκ grow one long ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ grow
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsBoundNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; exact .node _ h0.le
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ h0.le
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have first : (missBox X o c κ).lo s(firstDoor X false 0, firstDoor X false 1) = c s(firstDoor X false 0, firstDoor X false 1) * o ∧ (missBox X o c κ).hi s(firstDoor X false 0, firstDoor X false 1) = 2 * (c s(firstDoor X false 0, firstDoor X false 1) * o) :=
      (mixedRow_first_cut X o c false).2
    have := DoorCutsBoundNest.row K (fun N1 => by
      have a := one (by omega)
      have b := mul_pos (one_pos.trans_le (hc s(firstDoor X false 0, firstDoor X false 1)).1) h0
      rw [first.1, first.2]
      constructor <;> linarith) (fun l => long (by omega)) part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Trees of any depth** are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorCutsBound_tree {X : GrowthBox} (h : DoorCutsBoundTree o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  refine doorForced_solved_of h.pairs.good.2.1 h.pairs.good.2.2 link fun {m} e {G lo hi} h1 h2 => ?_
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Y : DoorCutsBoundNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) o :=
    DoorCutsBoundNest.copy e.toEmbedding (show DoorCutsBoundNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) o from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_good (doorCutsBound_nest Y)

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCutsBound_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorCutsBoundTree o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, o, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorCutsBound_tree h1).2 I h2)

/-- **Growth `2` is enough for every row with `1` to `7.5 · 10^8` cuts `[o, 2 o]`.** -/
theorem doorCutsBound_row_two (h0 : 0 < o) (h : ∀ j, DoorCutsBoundTree o (X j)) (hM : M + 1 ≤ 75 * 10 ^ 7) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ) (grow : 2 * o ≤ o') : DoorCutsBoundTree o' (missBox X o (fun _ => 1) κ) := by
  refine .row h0 h (fun _ => rowLengths_one) hκ (by linarith) (fun _ => by linarith) fun _ => ⟨hM.trans (by norm_num), ?_⟩
  have : ((M + 1 : ℕ) : ℝ) ≤ 75 * 10 ^ 7 := by exact_mod_cast hM
  have := mul_le_mul_of_nonneg_right (show 31 / 10 + ((M + 1 : ℕ) : ℝ) * (12 / 10000000000) ≤ 4 by linarith) h0.le
  linarith

/-- One link `[o, 2 o]`. -/
noncomputable def doorCutsBoundLink (o : ℝ) : GrowthBox := missBox (M := 0) (fun j => j.elim0) o (fun _ => 1) fun _ => .full

/-- **Growth exactly `2` at every depth, with rows of one cut among the parts of every row.**  The cuts of level `n + 1` weigh `2^(n+1)`.  Its row has `ℓ n + 1` cuts of the kinds `z n`, from `1` to `7.5 · 10^8`; part `j` is the box of level `n`, or one link `[2^n, 2^(n+1)]` where `d n j` holds.
`EstimatesDoorManyCuts` asked for growth `2 (1 + 10^-10)` behind every such link. -/
theorem doorCutsBound_all_levels (ℓ : ℕ → ℕ) (hℓ : ∀ n, ℓ n + 1 ≤ 75 * 10 ^ 7) (z : ℕ → ℕ → MissKind) (hz : ∀ n, DoorPairsPattern DoorManyCutsAny (ℓ n) (z n)) (d : ℕ → ℕ → Bool) :
    ∃ Y : ℕ → GrowthBox, Y 0 = doorCutsBoundLink 1 ∧ (∀ n, Y (n + 1) = missBox (fun j : Fin (ℓ n) => bif d n j then doorCutsBoundLink (2 ^ n) else Y n) (2 ^ (n + 1)) (fun _ => 1) (z n)) ∧
      ∀ n, DoorCutsBoundTree (2 ^ (n + 1)) (Y n) ∧ (∃ K : Known, FirstCopy (Y n) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (Y n) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  let Y : ℕ → GrowthBox := fun n => Nat.rec (doorCutsBoundLink 1) (fun n B => missBox (fun j : Fin (ℓ n) => bif d n j then doorCutsBoundLink (2 ^ n) else B) (2 ^ (n + 1)) (fun _ => 1) (z n)) n
  have link : ∀ n : ℕ, DoorCutsBoundTree (2 ^ (n + 1)) (doorCutsBoundLink (2 ^ n)) := fun n =>
    doorCutsBound_row_two (by positivity) (fun j => j.elim0) (by norm_num) ⟨fun _ _ => Or.inl rfl, trivial⟩ (by rw [pow_succ]; linarith)
  have tree : ∀ n, DoorCutsBoundTree (2 ^ (n + 1)) (Y n) := fun n => by
    induction n with
    | zero => have := link 0; rwa [pow_zero] at this
    | succ n ih =>
      refine doorCutsBound_row_two (by positivity) (fun j => ?_) (hℓ n) (hz n) (by rw [pow_succ _ (n + 1)]; linarith)
      cases d n j
      exacts [ih, link n]
  exact ⟨Y, rfl, fun _ => rfl, fun n => ⟨tree n, doorCutsBound_tree (tree n)⟩⟩

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsBound
