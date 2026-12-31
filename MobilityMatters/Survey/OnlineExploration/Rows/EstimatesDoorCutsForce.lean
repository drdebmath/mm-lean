module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorCutsLight

@[expose] public section

/-!
# Online exploration, variant `estimates`: long rows whose parts can be crossed cheaply, whatever is inside them, at `ϑ = 2`

Hub task #8127 (continues #8111, `EstimatesDoorCutsLight`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 1827/500` (`EstimatesFanAboveForce`).  No statement of this file is in the paper.

*Growth* is the factor from the lower end `o` of the cuts of a row to the lower end of the cuts beside that row.  The words for cuts are those of `EstimatesDoorForced` and `EstimatesDoorEndPort`.  "A part" means a part for `DoorCutsBareCosts` of `EstimatesDoorCutsBare`, with the *room* `t`.
The *price* of a part is that of a plan through all its nodes (`DoorCutsLightWay`).  The *price for crossing* it, `d`, is that of a way from port to port (`DoorCutsForceCross`); the way need not visit the other nodes.  The *bound* `H` of a part is a lower bound for the cuts beside it.

## Answers to the items of the task

1. **Item (1): open.**  No family that forces ratio `2` is given; the instances of this file are no such family (`doorCutsForce_no_family`).
2. **Item (2): yes.**  Every `DoorCutsBareNest` has a price for `DoorCutsLightSpan` (`doorCutsForce_price_bare`), and so has every nested row of `EstimatesDoorCutsHeavy`, of `EstimatesDoorCutsLight` and of this file (`doorCutsForce_price_heavy`, `doorCutsForce_price_light`, `DoorCutsForceNest.price`).
   What is left is now stated for actual parts and not for free numbers (`doorCutsForce_left`).
3. **Item (3): in part.**  Long rows over rows are parts if their parts can be crossed cheaply, whatever their price is.  What is left is smaller, but not empty.

## Results

* **A row whose parts can be crossed cheaply is a part** (`doorCutsForce_row`), for `N ≥ 3` cuts of any kinds and growth `9/5`, if the prices for crossing are at most `o / 5` and the bounds of the parts at most `o / 10` for each cut in sum (`doorCutsForce_pays`).
  The parts need `DoorInnerCosts` only (`doorCutsForce_of_inner`), and nothing is asked about their prices.  `EstimatesDoorCutsLight` asked for prices up to `o / 5`.
* **Crossing a row** costs `5/2 o` for each of its cuts, and the crossings of those of its parts where the way has to change ports (`doorCutsForce_cross_row`).  If no cut is `out` or a single link, there are none (`doorCutsForce_straight`).  So the price for crossing does not contain what lies deeper.
* **Any depth and any growth, but for one window at each level** (`doorCutsForce_wide`).  Let `v` be the weight of the outermost cuts of a part.  A row of more than `5 · 10^6` cuts is fine if the sum of the `v` is at most `1/25` or at least `9/8` of `N o`.
  `doorCutsForce_all_levels` is the case of equal parts; `doorCutsForce_high` has `10^9` cuts and growth `2.5 · 10^10` at every level, for every number of levels.
* **What is left is smaller than before** (`doorCutsForce_left`).  `DoorCutsForceNest` contains the nests of `EstimatesDoorCutsLight` (constructor `old`).  A row at growth `19/10` outside has all three properties of `doorCutsLight_rest`, *and now also* prices for crossing above `o / 5`, or bounds above `o / 10`, for each cut in sum.
  The rows with less are taken out, and all of them are parts.  `doorCutsForce_new` gives numbers that only the new condition covers.

## Why it works

*Explore once, then cross.*  The robot explores part `i` by a walk if its number `Q_i` is not negative, and by a round trip if it is.  Its gain is then `g_i` against walks and closed tours alike (`doorCutsForce_look`), so the `Q_i` leave the accounting.
Then it crosses the part, to see the links at both ports, and once more to the port with the least link of the next cut.  In `EstimatesDoorCutsLight` it explored the part again each time, for the full price.
With `W` for the sum of the least links, `A` for the explorations and `D` for the crossings, the walk costs `W + A + 2 D` and the round trip `2 W + A + 3 D`.
Offline pays for the parts at least `(A + g) / 2`, less the bounds `H_i` where a part falls apart, and `W` or more for the cuts.  So the row adds about `N o - 2 D - 21/10 (sum of the H_i)` to the gain.

*The window.*  If the outermost cuts of the parts weigh little against `N o`, the parts are crossed cheaply.  If they weigh more than `N o`, the room of the parts (`1000 v`) pays for the cuts by `doorCutsBare_pays_long`, and enough is left for the next level.
Between the two, neither plan pays.

*Why the recursion of the paper gives no family* (by hand, not in Lean).  The proof of Theorem 3 (p. 8) needs that a robot which goes through a component and back to its first port pays the way back on top.  It need not: it can go along the first ports without exploring, for the least weight of each cut, and explore on the way back over the same links.
Closed and open tours then cost the same, and the next level gains nothing.  `EstimatesLower` found this gap first.

No computation, search or simulation was used, neither in the proofs nor to find them.  The proofs about the plans of a row, about offline tours, copies, trees and instances follow those of the same names in `EstimatesDoorCutsLight`.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) prices for crossing | `DoorCutsForceCross` | definition |
| (none) ports; the other order; a node; a link | `DoorCutsForceCross.port`, `DoorCutsForceCross.flip`, `doorCutsForce_cross_node`, `doorCutsForce_cross_link` | PROVED (hypotheses: `DoorCutsForceCross` for the first two; the link is there and `0 ≤ lo ≤ hi` for the last) |
| (none) **crossing a row** | `doorCutsForce_cross_row` | PROVED (hypotheses: `DoorPairsLayout` with any order, prices for crossing the parts, a link from port `b i` to port `a (i + 1)` in each cut) |
| (none) no part has to be crossed | `doorCutsForce_straight` | PROVED (hypotheses: `MissCut` at each cut, no cut is `out` or `one`) |
| (none) explored once, then crossed; what is asked of the parts; rows of them | `DoorCutsForceLook`, `DoorCutsForceGood`, `DoorCutsForceRun` | definitions |
| (none) parts of the older sorts | `doorCutsForce_of_bare`, `doorCutsForce_of_inner` | PROVED (hypotheses: `DoorCutsBareGood`; `DoorInnerGood`, with the room `0`) |
| (none) **one plan against walks and closed tours** | `doorCutsForce_look` | PROVED (hypotheses: `DoorCutsForceGood`, `DoorCutsForceCross`, `H ≥ 0`) |
| (none) read from the other end; look at both ports; walk; round trip; both; from both ends | `DoorCutsForceRun.rev`, `.see`, `.onward`, `.turn`, `.half`, `.plans` | PROVED (hypothesis: `DoorCutsForceRun`; all but the first: the robot may use the nodes of the row; `see` also asks for a plan from the other port on) |
| (none) the least link of a cut | `doorCutsForce_range` | PROVED (hypotheses: `MissFrame`, upper ends at most `2 (1 + 10^-10) o`, the ports are in the parts, weights in the intervals) |
| (none) **what offline pays** | `doorCutsForce_offline` | PROVED (hypotheses: the same, `ClosedUse`, and a lower bound `L i` for twice the cost inside each part) |
| (none) what a row needs | `DoorCutsForcePays` | definition |
| (none) **a row whose parts can be crossed cheaply is a part**; the same for a layout | `doorCutsForce_row`, `doorCutsForce_layout` | PROVED (hypotheses: `MissFrame` and upper ends at most `2 (1 + 10^-10) o`, or `DoorPairsLayout` with any order; parts `DoorCutsForceGood`, prices for crossing them, bounds `H i ≥ 0`, `t' ≥ 0`, `DoorCutsForcePays`) |
| (none) `o / 5` and `o / 10` are enough | `doorCutsForce_pays` | PROVED (hypotheses: `o > 0`, `N ≥ 3`, growth `9/5`, `5 d ≤ N o`, `10 h ≤ N o`, `t' ≤ 10^10 N o + T`) |
| (none) what is left, in numbers | `doorCutsForce_rest` | PROVED (hypotheses: `o > 0`, `N ≥ 2`, `T ≥ 0`, growth `19/10`, the row pays in none of the three ways with `t' = 0`) |
| (none) numbers that only the new condition covers | `doorCutsForce_new` | PROVED (hypotheses: `o > 0`, `N ≥ 5 · 10^9`; it is about the three conditions, not about the other constructors of the older nests) |
| (none) **every nested row has a price** (item (2)) | `doorCutsForce_price_heavy`, `doorCutsForce_price_bare`, `doorCutsForce_price_light` | PROVED (hypothesis: `DoorCutsHeavyNest`, `DoorCutsBareNest`, `DoorCutsLightNest`) |
| (none) nested rows with prices for crossing; nested rows | `DoorCutsForceSpan`, `DoorCutsForceNest` | definitions |
| (none) these are prices for crossing; **at most the price** | `DoorCutsForceSpan.cross`, `doorCutsForce_span_le` | PROVED (hypotheses: `DoorCutsForceSpan`; `DoorCutsLightSpan`) |
| (none) **nested rows are parts** | `doorCutsForce_nest` | PROVED (hypothesis: `DoorCutsForceNest`) |
| (none) they have prices of both sorts | `DoorCutsForceNest.price` | PROVED (hypothesis: `DoorCutsForceNest`) |
| (none) **what is left, for actual parts** | `doorCutsForce_left` | PROVED (hypotheses: `DoorPairsLayout` with any order, at least two cuts, growth `19/10`, parts `DoorCutsForceNest` with bounds and rooms `≥ 0`) |
| (none) ports; copies | `DoorCutsForceNest.mem`, `DoorCutsForceSpan.copy`, `DoorCutsForceNest.copy` | PROVED (hypothesis: `DoorCutsForceNest` or `DoorCutsForceSpan`; for copies the same links and intervals) |
| (none) trees of boxes with prices for crossing; trees | `DoorCutsForceGap`, `DoorCutsForceTree` | definitions |
| (none) facts on them | `DoorCutsForceGap.fine`, `DoorCutsForceGap.box`, `DoorCutsForceTree.fine`, `DoorCutsForceTree.box` | PROVED (hypothesis: the tree) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorCutsForce_tree` | PROVED (hypothesis: `DoorCutsForceTree`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsForce_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) trees whose rows avoid the window; the weight of a level | `DoorCutsForceWide`, `doorCutsForceWeight` | definitions |
| (none) **they are trees of parts, with that ratio** | `DoorCutsForceWide.tree`, `doorCutsForce_wide` | PROVED (hypothesis: `DoorCutsForceWide`, which contains growth `2 + 10^-8` above links and `9/5` above rows, at least two cuts in each row, and `fits`) |
| (none) **every depth and length, no upper limit for the growth** | `doorCutsForce_all_levels` | PROVED (hypotheses: `o 0 > 0`, `(2 + 10^-8) o 0 ≤ o 1`, `9/5 o (n+1) ≤ o (n+2)`, `ℓ n ≥ 1`, `fits`, `DoorPairsPattern DoorManyCutsAny (ℓ n) (z n)`, no cut is `out` or `one`, for all `n`) |
| (none) a case with growth `2.5 · 10^10` | `doorCutsForce_high` | PROVED (no hypotheses) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- **Item (1)**: a family that forces ratio `2` under every rule.
- **Long rows in the window**: more than `5 · 10^8` cuts (`3 · 10^8` if the next cut is below `19/10 o`), not in `DoorCutsManyOrder`, not in an older nest, parts with less than the room `120 o` and with prices above `o / 5` for each cut in sum, and with prices for crossing above `o / 5` or bounds above `o / 10` for each cut in sum.
  Examples are rows over long rows whose outermost cuts together weigh about as much as the cuts of the row.  Neither a proof nor a row of this sort that is not a part is given.
- `DoorCutsForceWide` is a sufficient condition only.  It asks for `fits` from `5 · 10^6` cuts on, though rows of up to `3 · 10^8` cuts are parts without it; they leave less room.
- Rows in which the way has to cross many parts (single links, or `into` before `out`): the prices for crossing then add up over the levels, so `9/8` is asked of the other parts only.
- Links with an upper end above `(1 - 10^-8) o` as parts of long rows.
- Rows of one cut, but for a single link between two nodes and what `EstimatesDoorCutsLight` covers; rows of two cuts by the new plan.
- The exact gain of these rows.
- Growth below `9/5` above a row, and between `2 (1 - 4 · 10^-11)` and `2 + 2 · 10^-8` above a single link in long rows, unless the row is covered by its prices.  It is not shown that `9/5` is needed.
- Rows that pay by the numbers `|Q_i|` (`DoorCutsHeavyFits`) over parts that are parts only in `EstimatesDoorCutsBare`, `EstimatesDoorCutsLight` or here.
- Parts that satisfy `DoorInnerCosts` but not the stronger caps, as parts of rows that can not be crossed cheaply; `DoorCutsForceNest` has no constructor for them, `doorCutsForce_layout` covers one row.
- Trees of boxes for the constructor `many` over the new parts.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constants `2 - 1/(1.5 · 10^11)`, `1/5`, `1/10`, `1/25`, `9/8`, `1000`, `5 · 10^6`, `9/5` and `19/10` are not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsForce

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
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsBound
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsAny
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsMixed
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsMany
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsHeavy
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsBare
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsLight

/-! ## Crossing a part on a fixed way -/

section Cross

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V}

/-- **The price `d` of crossing a part**: from each port to each port there is a way for at most `d`.  Nothing is said about the other nodes of the part, so `d` can be far below the price `DoorCutsLightWay` of a plan through all nodes. -/
structure DoorCutsForceCross (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (d : ℝ) : Prop where
  memp : p ∈ S
  memq : q ∈ S
  nonneg : 0 ≤ d
  go : ∀ B, S ⊆ B → ∀ a b, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort p q a) (doorInnerPort p q b) ∅ fun _ => d

variable {S : Finset V} {p q : V} {d : ℝ}

omit [DecidableEq V] in
theorem DoorCutsForceCross.port (C : DoorCutsForceCross G lo hi S p q d) (b : Bool) : doorInnerPort p q b ∈ S := by
  cases b
  exacts [C.memp, C.memq]

omit [DecidableEq V] in
theorem DoorCutsForceCross.flip (C : DoorCutsForceCross G lo hi S p q d) : DoorCutsForceCross G lo hi S q p d :=
  ⟨C.memq, C.memp, C.nonneg, fun B hB a b => by
    have := C.go B hB (!a) !b
    cases a <;> cases b <;> exact this⟩

omit [DecidableEq V] in
theorem doorCutsForce_cross_node (v : V) : DoorCutsForceCross G lo hi {v} v v 0 :=
  ⟨by simp, by simp, le_rfl, fun B hB a b => by
    rw [doorInner_port_self, doorInner_port_self]
    exact growth_stay (hB (Finset.mem_singleton_self v)) (by simp) fun _ _ => le_rfl⟩

/-- A single link is crossed for its upper end. -/
theorem doorCutsForce_cross_link {a b : V} (hab : G.Adj a b) (l0 : 0 ≤ lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) : DoorCutsForceCross G lo hi {a, b} a b (hi s(a, b)) := by
  refine ⟨by simp, by simp, l0.trans h, fun B hB x y => ?_⟩
  have ha : a ∈ B := hB (by simp)
  have hb : b ∈ B := hB (by simp)
  have l : BranchLink G B a b := ⟨hab, ha, hb⟩
  cases x <;> cases y
  · exact growth_stay ha (by simp) fun _ _ => l0.trans h
  · refine growth_cross l fun ν => growth_stay hb (by simp) fun w hw => ?_
    have := (hw.1 a b l).2
    exact sub_nonneg.2 this
  · refine growth_cross l.symm fun ν => growth_stay ha (by simp) fun w hw => ?_
    have := (hw.1 a b l).2
    rw [Sym2.eq_swap] at this
    rw [Sym2.eq_swap (a := a)]
    exact sub_nonneg.2 this
  · exact growth_stay hb (by simp) fun _ _ => l0.trans h

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H d : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **Crossing a row**: the way comes to part `i` at its port `a i` and leaves it at `b i`.  A part is crossed only where these ports differ; each cut costs at most `5/2 o`. -/
theorem doorCutsForce_cross_row {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (P : ∀ i ≤ N, DoorCutsForceCross G lo hi (S i) (p i) (q i) (d i)) (a b : ℕ → Bool)
    (adj : ∀ i < N, G.Adj (doorInnerPort (p i) (q i) (b i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (a (i + 1)))) :
    DoorCutsForceCross G lo hi (growthNodes N S) (p 0) (p N) (∑ i ∈ Finset.range (N + 1), (if a i = b i then 0 else d i) + 5 / 2 * (N * o)) := by
  have E := X.frame
  have o0 : 0 < o := E.pos 0 E.some
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have e0 : ∀ i ≤ N, 0 ≤ if a i = b i then 0 else d i := fun i hi' => by split_ifs; exacts [le_rfl, (P i hi').nonneg]
  have s0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), (if a i = b i then 0 else d i) := Finset.sum_nonneg fun i hi' => e0 i (by have := Finset.mem_range.1 hi'; omega)
  have t0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), (if a i = b i then 0 else d i) + 5 / 2 * (N * o) := by positivity
  have m0 := growth_sub (Nat.zero_le N) S (P 0 (Nat.zero_le _)).memp
  have mN := growth_sub (le_refl N) S (P N le_rfl).memp
  refine ⟨m0, mN, t0, fun B hB x y => ?_⟩
  have inner : ∀ i ≤ N, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) (a i)) (doorInnerPort (p i) (q i) (b i)) ∅ (fun _ => if a i = b i then 0 else d i) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) (b i)) (doorInnerPort (p i) (q i) (a i)) ∅ (fun _ => if a i = b i then 0 else d i) := fun i hi' => by
    have sub := (growth_sub hi' S).trans hB
    by_cases c : a i = b i
    · simp only [c, ite_true]
      exact ⟨growth_stay (sub ((P i hi').port _)) (by simp) fun _ _ => le_rfl, growth_stay (sub ((P i hi').port _)) (by simp) fun _ _ => le_rfl⟩
    · simp only [c, ite_false]
      exact ⟨(P i hi').go B sub _ _, (P i hi').go B sub _ _⟩
  have none : ∀ v ∈ (∅ : Finset V), v ∈ (∅ : Finset V) ∨ v ∈ (∅ : Finset V) := fun v hv => Or.inl hv
  have main : ∀ i ≤ N, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p 0) (q 0) (a 0)) (doorInnerPort (p i) (q i) (a i)) ∅ (fun _ => ∑ j ∈ Finset.range i, ((if a j = b j then 0 else d j) + 5 / 2 * o)) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) (a i)) (doorInnerPort (p 0) (q 0) (a 0)) ∅ (fun _ => ∑ j ∈ Finset.range i, ((if a j = b j then 0 else d j) + 5 / 2 * o)) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨growth_stay (hB (growth_sub (Nat.zero_le N) S ((P 0 (Nat.zero_le _)).port _))) (by simp) fun _ _ => by simp, growth_stay (hB (growth_sub (Nat.zero_le N) S ((P 0 (Nat.zero_le _)).port _))) (by simp) fun _ _ => by simp⟩
    | succ i ih =>
      intro hi'
      have iN : i < N := hi'
      obtain ⟨f, g⟩ := ih iN.le
      obtain ⟨u, v⟩ := inner i iN.le
      have x0 := hB (growth_sub iN.le S ((P i iN.le).port (b i)))
      have x1 := hB (growth_sub hi' S ((P (i + 1) hi').port (a (i + 1))))
      have l : BranchLink G B _ _ := ⟨adj i iN, x0, x1⟩
      have up := X.high i iN _ _ (po i (b i)) (po (i + 1) (a (i + 1))) (adj i iN)
      unfold fullCutsBand at up
      constructor
      · refine f.seq (fun ν => (u.mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν' => growth_cross l fun ν₂ => growth_stay x1 (by simp) fun w hw => ?_) none) none
        have := (hw.1.1.1 _ _ l).2
        rw [Finset.sum_range_succ]
        linarith
      · refine growth_cross l.symm fun ν => (v.mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν' => g.mono (fun _ k => k.1.1) subset_rfl fun w hw => ?_) none
        have := (hw.1.1 _ _ l).2
        rw [Finset.sum_range_succ, Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) (a (i + 1)))]
        linarith
  obtain ⟨f, g⟩ := main N le_rfl
  have n0 : doorInnerPort (p 0) (q 0) (a 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have nN : doorInnerPort (p N) (q N) (a N) = p N := by rw [← E.last, doorInner_port_self]
  rw [n0, nN] at f g
  have le : ∑ j ∈ Finset.range N, ((if a j = b j then 0 else d j) + 5 / 2 * o) ≤ ∑ i ∈ Finset.range (N + 1), (if a i = b i then 0 else d i) + 5 / 2 * (N * o) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_succ]
    linarith [e0 N le_rfl]
  cases x <;> cases y
  · exact growth_stay (hB m0) (by simp) fun _ _ => t0
  · exact f.mono (fun _ k => k) subset_rfl fun _ _ => le
  · exact g.mono (fun _ k => k) subset_rfl fun _ _ => le
  · exact growth_stay (hB mN) (by simp) fun _ _ => t0

omit [DecidableEq V] in
/-- **Where no part has to be crossed**: if no cut is `out` or a single link, each port has a link to the next part, so some way through the row leaves each part at the port where it came. -/
theorem doorCutsForce_straight (cut : ∀ i < N, MissCut G p q i (k i)) (kind : ∀ i < N, k i ≠ .out ∧ k i ≠ .one) :
    ∃ a : ℕ → Bool, ∀ i < N, G.Adj (doorInnerPort (p i) (q i) (a i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (a (i + 1))) := by
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have step : ∀ i x, ∃ y, i < N → G.Adj (doorInnerPort (p i) (q i) x) (doorInnerPort (p (i + 1)) (q (i + 1)) y) := fun i x => by
    by_cases hi' : i < N
    · have c := cut i hi'
      have n := kind i hi'
      have two : ∀ {c c' y y' : V}, GrowthPair p q i c c' → GrowthPair p q (i + 1) y y' → (∃ z, (z = y ∨ z = y') ∧ G.Adj c z) → (∃ z, (z = y ∨ z = y') ∧ G.Adj c' z) → ∃ y, i < N → G.Adj (doorInnerPort (p i) (q i) x) (doorInnerPort (p (i + 1)) (q (i + 1)) y) := by
        rintro c c' y y' h1 h2 ⟨z, hz, u⟩ ⟨z', hz', u'⟩
        obtain ⟨e, rfl, rfl⟩ := doorInner_pair_port h1
        obtain ⟨f, rfl, rfl⟩ := doorInner_pair_port h2
        by_cases hx : x = e
        · subst hx
          rcases hz with rfl | rfl
          exacts [⟨_, fun _ => u⟩, ⟨_, fun _ => u⟩]
        · obtain rfl : x = !e := by cases x <;> cases e <;> simp_all
          rcases hz' with rfl | rfl
          exacts [⟨_, fun _ => u'⟩, ⟨_, fun _ => u'⟩]
      cases h : k i with
      | full => rw [h] at c; exact ⟨false, fun _ => c _ _ (po i x) (po _ false)⟩
      | pair =>
        rw [h] at c
        obtain ⟨c, c', y, y', h1, h2, u, u', -⟩ := c
        exact two h1 h2 ⟨y, Or.inl rfl, u⟩ ⟨y', Or.inr rfl, u'⟩
      | three =>
        rw [h] at c
        obtain ⟨c, c', y, y', h1, h2, u, -, u', -⟩ := c
        exact two h1 h2 ⟨y, Or.inl rfl, u⟩ ⟨y, Or.inl rfl, u'⟩
      | into =>
        rw [h] at c
        obtain ⟨y, y', h2, u⟩ := c
        obtain ⟨f, rfl, -⟩ := doorInner_pair_port h2
        exact ⟨f, fun _ => (u _ (po i x)).1⟩
      | out => exact absurd h n.1
      | one => exact absurd h n.2
    · exact ⟨false, fun h => absurd h hi'⟩
  choose f hf using step
  exact ⟨fun i => Nat.rec false (fun i x => f i x) i, fun i hi' => hf i _ hi'⟩

end Cross

/-! ## The plans of a row whose parts are explored once and then crossed -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V}

/-- **A part that is explored for `A` and crossed for `d`**: from each port the robot can visit all nodes and end at the port that it wants, for `A + d`. -/
structure DoorCutsForceLook (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (A : (Sym2 V → ℝ) → ℝ) (d : ℝ) : Prop where
  cross : DoorCutsForceCross G lo hi S p q d
  go : ∀ B, S ⊆ B → ∀ a b, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort p q a) (doorInnerPort p q b) S fun w => A w + d

/-- **What is asked of the parts**: `DoorInnerCosts`, and the caps with the room `t`.  With `t = 0` this is `DoorInnerCosts` alone. -/
def DoorCutsForceGood (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H t : ℝ) : Prop :=
  ∃ g Q F R, DoorInnerCosts G lo hi S p q H g Q F R ∧ t ≤ 100000000000 * g ∧ ∀ w, GrowthOk G S lo hi w → F w + t ≤ 100000000000 * g ∧ R w + t ≤ 100000000000 * g

variable {S : Finset V} {p q : V} {H t d : ℝ}

omit [DecidableEq V] in
theorem doorCutsForce_of_bare (h : DoorCutsBareGood G lo hi S p q H t) : DoorCutsForceGood G lo hi S p q H t := by
  obtain ⟨g, Q, F, R, P, -⟩ := h
  have := abs_nonneg Q
  exact ⟨g, Q, F, R, P.costs, by linarith [P.num], fun w hw => ⟨by linarith [P.walk w hw], by linarith [P.tour w hw]⟩⟩

omit [DecidableEq V] in
theorem doorCutsForce_of_inner (h : DoorInnerGood G lo hi S p q H) : DoorCutsForceGood G lo hi S p q H 0 := by
  obtain ⟨g, Q, F, R, P, -⟩ := h
  exact ⟨g, Q, F, R, P, by linarith [P.posg], fun w hw => ⟨by linarith [P.capF w hw], by linarith [P.capR w hw]⟩⟩

omit [DecidableEq V] in
/-- **One plan against walks and closed tours**: if `Q ≥ 0` the robot walks, if not it goes round.  Then its gain is `g` against both, and only a tour that falls apart saves something. -/
theorem doorCutsForce_look (h : DoorCutsForceGood G lo hi S p q H t) (C : DoorCutsForceCross G lo hi S p q d) (H0 : 0 ≤ H) :
    ∃ A g, DoorCutsForceLook G lo hi S p q A d ∧ 0 ≤ g ∧ t ≤ 100000000000 * g ∧ ∀ w, GrowthOk G S lo hi w → A w + t ≤ 100000000000 * g ∧ ∀ μ, ClosedUse G S p q μ → A w + g - 21 / 10 * H ≤ 2 * closedCost S μ w := by
  obtain ⟨g, Q, F, R, P, t1, caps⟩ := h
  have none : ∀ v ∈ S, v ∈ S ∨ v ∈ (∅ : Finset V) := fun v hv => Or.inl hv
  rcases le_total 0 Q with hQ | hQ
  · refine ⟨F, g, ⟨C, fun B hB a b => ?_⟩, P.posg, t1, fun w hw => ⟨(caps w hw).1, fun μ U => ?_⟩⟩
    · have walk : GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort p q a) (doorInnerPort p q !a) S F := by
        cases a
        exacts [P.thru B hB, P.back B hB]
      exact walk.seq (fun ν => (C.go B hB (!a) b).mono (fun _ k => k.1) subset_rfl fun w _ => by linarith) none
    · rcases Nat.even_or_odd (closedDeg S μ p) with e | e
      · have := (P.split w hw μ U e).1; linarith
      · have := (P.odd w hw μ U e).1; linarith
  · refine ⟨R, g, ⟨C, fun B hB a b => ?_⟩, P.posg, t1, fun w hw => ⟨(caps w hw).2, fun μ U => ?_⟩⟩
    · have round : GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort p q a) (doorInnerPort p q a) S R := by
        cases a
        exacts [P.loop B hB, P.pool B hB]
      exact round.seq (fun ν => (C.go B hB a b).mono (fun _ k => k.1) subset_rfl fun w _ => by linarith) none
    · rcases Nat.even_or_odd (closedDeg S μ p) with e | e
      · have := (P.split w hw μ U e).2; linarith
      · have := (P.odd w hw μ U e).2; linarith

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A : ℕ → (Sym2 V → ℝ) → ℝ} {d : ℕ → ℝ} {m : ℕ → (Sym2 V → ℝ) → ℝ}

/-- **A row of such parts.**  `m i w` is the least weight of a link of cut `i`, as in `DoorCutsLightRun`. -/
structure DoorCutsForceRun (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A : ℕ → (Sym2 V → ℝ) → ℝ) (d : ℕ → ℝ) (m : ℕ → (Sym2 V → ℝ) → ℝ) : Prop where
  way : ∀ i ≤ N, DoorCutsForceLook G lo hi (S i) (p i) (q i) (A i) (d i)
  pick : ∀ i < N, ∀ ν : Sym2 V → ℝ, ∃ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) ∧
    ∀ w : Sym2 V → ℝ, (∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) → w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) = ν s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b)) →
      w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) = m i w

omit [DecidableEq V] in
theorem DoorCutsForceRun.rev (R : DoorCutsForceRun G lo hi N S p q A d m) : DoorCutsForceRun G lo hi N (fun j => S (N - j)) (fun j => p (N - j)) (fun j => q (N - j)) (fun j => A (N - j)) (fun j => d (N - j)) fun j => m (N - 1 - j) := by
  refine ⟨fun i _ => R.way (N - i) (Nat.sub_le _ _), fun i hi' ν => ?_⟩
  obtain ⟨a, b, ad, e⟩ := R.pick (N - 1 - i) (by omega) ν
  simp only [show N - i = N - 1 - i + 1 by omega, show N - (i + 1) = N - 1 - i by omega]
  refine ⟨b, a, ad.symm, fun w hw => ?_⟩
  rw [Sym2.eq_swap]
  exact e w fun a b hab => by rw [Sym2.eq_swap]; exact hw b a hab.symm

/-- **The robot explores a part and ends at the other port**; then it knows all links at both ports. -/
theorem DoorCutsForceRun.see (R : DoorCutsForceRun G lo hi N S p q A d m) (hB : growthNodes N S ⊆ B) {i : ℕ} (hi' : i ≤ N) (x : Bool) {c : V} {U U' : Finset V} {C : (Sym2 V → ℝ) → ℝ}
    (H : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ (a : Bool) (e : Sym2 V), doorInnerPort (p i) (q i) a ∈ e → w e = ν e) (doorInnerPort (p i) (q i) !x) c U' fun w => C w - (A i w + d i)) (hU : ∀ v ∈ U, v ∈ S i ∨ v ∈ U') :
    GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) c U C := by
  classical
  have sub := (growth_sub hi' S).trans hB
  refine growth_look (sub ((R.way i hi').cross.port x)) fun ν₁ => (((R.way i hi').go B sub x !x).mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₂ => (H fun e => if doorInnerPort (p i) (q i) x ∈ e then ν₁ e else ν₂ e).mono (fun w hw => ⟨hw.1.1, fun a e he => ?_⟩) subset_rfl fun _ _ => le_rfl) hU
  split_ifs with c
  · exact hw.1.2 e c
  · refine hw.2 e ?_
    cases a <;> cases x <;> first | exact he | exact absurd he c

/-- **The walk to the last part**: the least link of each cut, each part explored once and crossed twice. -/
theorem DoorCutsForceRun.onward (R : DoorCutsForceRun G lo hi N S p q A d m) (hB : growthNodes N S ⊆ B) : ∀ n i, i + n = N → ∀ x y, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (doorInnerPort (p N) (q N) y) ((Finset.Icc i N).biUnion S)
    fun w => ∑ j ∈ Finset.Ico i N, (m j w + A j w + 2 * d j) + (A N w + d N) := by
  intro n
  induction n with
  | zero =>
    rintro i rfl x y
    refine ((R.way i le_rfl).go B ((growth_sub le_rfl S).trans hB) x y).mono (fun _ k => k) (by simp) fun w _ => by simp
  | succ n ih =>
    intro i hi' x y
    have iN : i < N := by omega
    refine R.see hB iN.le x (U' := (Finset.Icc (i + 1) N).biUnion S) (fun ν => ?_) fun v hv => growth_cover iN S hv
    obtain ⟨a, b, ad, e⟩ := R.pick i iN ν
    have s0 := (growth_sub iN.le S).trans hB
    have s1 := (growth_sub (show i + 1 ≤ N from iN) S).trans hB
    refine (((R.way i iN.le).cross.go B s0 (!x) a).mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₁ => growth_cross ⟨ad, s0 ((R.way i iN.le).cross.port a), s1 ((R.way (i + 1) iN).cross.port b)⟩ fun ν₂ =>
      (ih (i + 1) (by omega) b y).mono (fun _ k => k.1.1.1) subset_rfl fun w hw => ?_) fun v hv => Or.inr hv
    have := e w fun a b _ => hw.1.1.2 a _ (Sym2.mem_mk_left _ _)
    rw [Finset.sum_eq_sum_Ico_succ_bot iN, this]
    linarith

/-- **The round trip**: twice the least link of each cut, each part explored once and crossed three times. -/
theorem DoorCutsForceRun.turn (R : DoorCutsForceRun G lo hi N S p q A d m) (hB : growthNodes N S ⊆ B) : ∀ n i, i + n = N → ∀ x y, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (doorInnerPort (p i) (q i) y) ((Finset.Icc i N).biUnion S)
    fun w => ∑ j ∈ Finset.Ico i N, (2 * m j w + A j w + 3 * d j) + (A N w + d N) := by
  intro n
  induction n with
  | zero =>
    rintro i rfl x y
    refine ((R.way i le_rfl).go B ((growth_sub le_rfl S).trans hB) x y).mono (fun _ k => k) (by simp) fun w _ => by simp
  | succ n ih =>
    intro i hi' x y
    have iN : i < N := by omega
    refine R.see hB iN.le x (U' := (Finset.Icc (i + 1) N).biUnion S) (fun ν => ?_) fun v hv => growth_cover iN S hv
    obtain ⟨a, b, ad, e⟩ := R.pick i iN ν
    have s0 := (growth_sub iN.le S).trans hB
    have s1 := (growth_sub (show i + 1 ≤ N from iN) S).trans hB
    have l : BranchLink G B _ _ := ⟨ad, s0 ((R.way i iN.le).cross.port a), s1 ((R.way (i + 1) iN).cross.port b)⟩
    refine (((R.way i iN.le).cross.go B s0 (!x) a).mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₁ => growth_cross l fun ν₂ =>
      ((ih (i + 1) (by omega) b b).mono (fun _ k => k.1.1.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₃ => growth_cross l.symm fun ν₄ => ((R.way i iN.le).cross.go B s0 a y).mono (fun _ k => k.1.1.1.1.1) subset_rfl fun w hw => ?_) fun v hv => Or.inl hv) fun v hv => Or.inr hv
    have := e w fun a b _ => hw.1.1.1.1.2 a _ (Sym2.mem_mk_left _ _)
    rw [Finset.sum_eq_sum_Ico_succ_bot iN, Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) b), this]
    linarith

/-- The plans from the first part. -/
theorem DoorCutsForceRun.half (R : DoorCutsForceRun G lo hi N S p q A d m) (hB : growthNodes N S ⊆ B) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (fun w => ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + 2 * ∑ j ∈ Finset.range (N + 1), d j) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + 3 * ∑ j ∈ Finset.range (N + 1), d j := by
  have sub : growthNodes N S ⊆ (Finset.Icc 0 N).biUnion S := fun v hv => by
    obtain ⟨i, hi', hv⟩ := closed_nodes.1 hv
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_Icc.2 ⟨Nat.zero_le _, hi'⟩, hv⟩
  have hN := (R.way N le_rfl).cross.nonneg
  refine ⟨(R.onward hB N 0 (Nat.zero_add _) false false).mono (fun _ k => k) sub fun w _ => ?_, (R.turn hB N 0 (Nat.zero_add _) false false).mono (fun _ k => k) sub fun w _ => ?_⟩
  all_goals
    rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_succ (fun j => d j), Finset.sum_range_succ (fun j => A j w)]
  · linarith
  · rw [← Finset.mul_sum]; linarith

/-- **The plans of a row**, from both ends. -/
theorem DoorCutsForceRun.plans (R : DoorCutsForceRun G lo hi N S p q A d m) (hB : growthNodes N S ⊆ B) :
    (GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (fun w => ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + 2 * ∑ j ∈ Finset.range (N + 1), d j) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + 3 * ∑ j ∈ Finset.range (N + 1), d j) ∧
    GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) (fun w => ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + 2 * ∑ j ∈ Finset.range (N + 1), d j) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) fun w => 2 * ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + 3 * ∑ j ∈ Finset.range (N + 1), d j := by
  have nodes : growthNodes N (fun j => S (N - j)) = growthNodes N S := by
    ext v
    rw [closed_nodes, closed_nodes]
    constructor
    · rintro ⟨i, _, hv⟩; exact ⟨N - i, Nat.sub_le _ _, hv⟩
    · rintro ⟨i, hi', hv⟩; exact ⟨N - i, Nat.sub_le _ _, by rwa [Nat.sub_sub_self hi']⟩
  have := R.rev.half (B := B) (by rwa [nodes])
  rw [nodes] at this
  simp only [Nat.sub_zero, Nat.sub_self, growth_sum_rev N d, fun w => growth_sum_rev N fun j => A j w, fun w => Finset.sum_range_reflect (fun j => m j w) N] at this
  exact ⟨R.half hB, this⟩

end Plans

/-! ## A row whose parts can be crossed cheaply is a part -/

/-- **What such a row needs to be a part with the room `t'`**: `N` cuts from `o` on, the next cut `H'`; `d` is the sum of the prices for crossing its parts, `h` the sum of their bounds, `T` the room that they leave.  `m` is what the row adds to the gain of its parts. -/
def DoorCutsForcePays (N : ℕ) (o H' d h T t' : ℝ) : Prop :=
  ∃ m : ℝ, 0 ≤ m ∧ m + 2 * d + 21 / 10 * h ≤ N * o ∧ 2 * m + 5 * d + 42 / 10 * h + 61 / 10 * o ≤ 3 * (N * o) + 2 * H' ∧ m + 3 * d + 21 / 10 * h + 61 / 10 * o ≤ 2 * (N * o) + 2 * H' ∧
    t' + 5 * (N * o) + 6 * d + 21 / 10 * h + m ≤ 100000000000 * m + T

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H d t : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ} {μ : Sym2 V → ℕ}

/-- The least link of a cut weighs between `o` and `2 (1 + 10^-10) o` (`doorCutsLight_least_range`, for ports only). -/
theorem doorCutsForce_range (E : MissFrame G lo N S p q H (fun _ => o) k H') (up : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w) {i : ℕ} (hi' : i < N) : o ≤ doorCutsLightLeast G p q i w ∧ doorCutsLightLeast G p q i w ≤ 2 * fullCutsBand * o := by
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have ms : ∀ i ≤ N, ∀ a, doorInnerPort (p i) (q i) a ∈ S i := fun i h a => by
    cases a
    exacts [(mem i h).1, (mem i h).2]
  obtain ⟨a, b, ad, e⟩ := doorCutsLight_least_pick (doorCutsLight_some (E.cut i hi')) w
  rw [← e w fun _ _ _ => rfl]
  obtain ⟨x1, x2⟩ := hw _ _ ⟨ad, growth_sub hi'.le S (ms i hi'.le a), growth_sub hi' S (ms (i + 1) hi' b)⟩
  exact ⟨(E.low i hi' _ _ (po i a) (po _ b) ad).trans x1, x2.trans (up i hi' _ _ (po i a) (po _ b) ad)⟩

open Classical in
/-- **What offline pays for the parts and the cuts**: `L i` is any lower bound for twice what it pays inside part `i`.  A closed tour may leave out one cut (`z`). -/
theorem doorCutsForce_offline (E : MissFrame G lo N S p q H (fun _ => o) k H') (up : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) {L : ℕ → ℝ} (parts : ∀ i ≤ N, ClosedUse G (S i) (p i) (q i) μ → L i ≤ 2 * closedCost (S i) μ w) :
    (Odd (closedDeg (growthNodes N S) μ (p 0)) → ∑ i ∈ Finset.range (N + 1), L i + 2 * ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 2 * closedCost (growthNodes N S) μ w) ∧
      (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z, z ≤ 61 / 10 * o ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z = 0) ∧
        ∑ i ∈ Finset.range (N + 1), L i + 3 * (N * o) + ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 2 * closedCost (growthNodes N S) μ w + z ∧
        ∑ i ∈ Finset.range (N + 1), L i + 2 * (N * o) + 2 * ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 2 * closedCost (growthNodes N S) μ w + z) := by
  have o0 : 0 < o := E.pos 0 E.some
  have D : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, mem, U⟩
  have inside : ∑ i ∈ Finset.range (N + 1), L i ≤ 2 * ∑ a ∈ Finset.range (N + 1), closedCost (S a) μ w := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => by
      have ha : a ≤ N := by have := Finset.mem_range.1 ha; omega
      exact parts a ha (D.part ha)
  rw [D.weight w]
  constructor
  · intro odd
    have : ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ ∑ a ∈ Finset.range N, closedOver S μ w a := Finset.sum_le_sum fun i hi' => by
      have hi' := Finset.mem_range.1 hi'
      have pos : 1 ≤ closedBetween μ (S i) (S (i + 1)) := (Nat.not_even_iff_odd.1 fun e => Nat.not_even_iff_odd.2 odd ((D.parity hi').1 e)).pos
      have c : (1 : ℝ) ≤ closedBetween μ (S i) (S (i + 1)) := by exact_mod_cast pos
      have := mul_le_mul_of_nonneg_right c (o0.le.trans (doorCutsForce_range E up mem hw hi').1)
      linarith [doorCutsLight_over (w := w) D hi']
    linarith
  · intro even
    obtain ⟨a1, a2⟩ := doorInner_apart D o0
    have b0 : 0 ≤ ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have z0 : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have cut : ∀ i ∈ Finset.range N, 3 * o + doorCutsLightLeast G p q i w ≤ 2 * closedOver S μ w i + (if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) ∧
        2 * o + 2 * doorCutsLightLeast G p q i w ≤ 2 * closedOver S μ w i + if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := fun i hi' => by
      have hi' := Finset.mem_range.1 hi'
      obtain ⟨r1, r2⟩ := doorCutsForce_range E up mem hw hi'
      have ov := doorCutsLight_over (w := w) D hi'
      by_cases c : closedBetween μ (S i) (S (i + 1)) = 0
      · rw [ite_eq_left c]
        rw [c, Nat.cast_zero, zero_mul] at ov
        unfold fullCutsBand at r2
        constructor <;> linarith
      · rw [ite_eq_right c]
        have e := (D.parity hi').2 even
        have two : (2 : ℝ) ≤ closedBetween μ (S i) (S (i + 1)) := by exact_mod_cast (show 2 ≤ closedBetween μ (S i) (S (i + 1)) by obtain ⟨r, hr⟩ := e; omega)
        have := mul_le_mul_of_nonneg_right two (o0.le.trans r1)
        constructor <;> linarith
    have s1 := Finset.sum_le_sum fun i hi' => (cut i hi').1
    have s2 := Finset.sum_le_sum fun i hi' => (cut i hi').2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
    exact ⟨∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0, by linarith, fun J => by linarith [a1 J], by linarith, by linarith⟩

/-- **A row whose parts can be crossed cheaply is a part**, for cuts of any kinds and any number of them.  The robot explores each part once, by a walk or by a round trip, crosses it to see both ports, and takes the least link of the next cut.
What is inside the parts, and what it costs to explore them, plays no role: only the prices `d i` for crossing them and their bounds `H i` count. -/
theorem doorCutsForce_row {t' : ℝ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (up : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorCutsForceGood G lo hi (S i) (p i) (q i) (H i) (t i)) (C : ∀ i ≤ N, DoorCutsForceCross G lo hi (S i) (p i) (q i) (d i)) (H0 : ∀ i ≤ N, 0 ≤ H i) (t0 : 0 ≤ t')
    (pays : DoorCutsForcePays N o H' (∑ i ∈ Finset.range (N + 1), d i) (∑ i ∈ Finset.range (N + 1), H i) (∑ i ∈ Finset.range (N + 1), t i) t') :
    ∃ g Q F R, DoorCutsBareCosts G lo hi (growthNodes N S) (p 0) (p N) H' t' g Q F R := by
  obtain ⟨m, m0, c1, c2, c3, c4⟩ := pays
  have o0 : 0 < o := E.pos 0 E.some
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(C i hi').memp, (C i hi').memq⟩
  have HH : 0 ≤ H' := by have := E.cap 0 E.some; linarith
  have key := fun i (hi' : i ≤ N) => doorCutsForce_look (P i hi') (C i hi') (H0 i hi')
  choose! A g Y g0 t1 off using key
  have R : DoorCutsForceRun G lo hi N S p q A d (doorCutsLightLeast G p q) := ⟨Y, fun i hi' => doorCutsLight_least_pick (doorCutsLight_some (E.cut i hi'))⟩
  have le : ∀ {i}, i ∈ Finset.range (N + 1) → i ≤ N := fun hi' => by have := Finset.mem_range.1 hi'; omega
  have No : 0 ≤ (N : ℝ) * o := by positivity
  have d0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), d i := Finset.sum_nonneg fun i hi' => (C i (le hi')).nonneg
  have h0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), H i := Finset.sum_nonneg fun i hi' => H0 i (le hi')
  have gs : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg fun i hi' => g0 i (le hi')
  have ts : ∑ i ∈ Finset.range (N + 1), t i ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi' => t1 i (le hi')
  have caps : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∑ i ∈ Finset.range (N + 1), A i w + ∑ i ∈ Finset.range (N + 1), t i ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := fun w hw => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi' => (off i (le hi') w (port_row_sub (le hi') hw)).1
  have most : ∀ w, GrowthOk G (growthNodes N S) lo hi w → N * o ≤ ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ∧ 2 * ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 5 * (N * o) := fun w hw => by
    have a := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (doorCutsForce_range E up mem hw (Finset.mem_range.1 hi')).1
    have b := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (doorCutsForce_range E up mem hw (Finset.mem_range.1 hi')).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a b
    unfold fullCutsBand at b
    exact ⟨a, by linarith⟩
  have tour : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → _ := fun w hw μ U =>
    doorCutsForce_offline E up mem hw U (L := fun i => A i w + g i - 21 / 10 * H i) fun i hi' U' => (off i hi' w (port_row_sub hi' hw)).2 μ U'
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at tour
  have aQ : |3 * ∑ i ∈ Finset.range (N + 1), d i + m + 21 / 10 * ∑ i ∈ Finset.range (N + 1), H i| = 3 * ∑ i ∈ Finset.range (N + 1), d i + m + 21 / 10 * ∑ i ∈ Finset.range (N + 1), H i := abs_of_nonneg (by linarith)
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + m, 3 * ∑ i ∈ Finset.range (N + 1), d i + m + 21 / 10 * ∑ i ∈ Finset.range (N + 1), H i,
    fun w => ∑ j ∈ Finset.range N, doorCutsLightLeast G p q j w + ∑ j ∈ Finset.range (N + 1), A j w + 2 * ∑ j ∈ Finset.range (N + 1), d j, fun w => 2 * ∑ j ∈ Finset.range N, doorCutsLightLeast G p q j w + ∑ j ∈ Finset.range (N + 1), A j w + 3 * ∑ j ∈ Finset.range (N + 1), d j,
    ⟨⟨growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (R.plans hB).1.1, fun B hB => (R.plans hB).2.1, fun B hB => (R.plans hB).1.2, fun B hB => (R.plans hB).2.2,
      fun w hw μ U e => ?_, fun w hw μ U e J => ?_, fun w hw μ U e => ?_, fun w hw => ?_, fun w hw => ?_⟩, ?_, fun w hw => ?_, fun w hw => ?_⟩⟩
  · have a := (tour w hw μ U).1 e
    have := most w hw
    constructor <;> linarith
  · obtain ⟨z, -, z0, a, b⟩ := (tour w hw μ U).2 e
    rw [z0 J] at a b
    constructor <;> linarith
  · obtain ⟨z, z1, -, a, b⟩ := (tour w hw μ U).2 e
    constructor <;> linarith
  · have := most w hw; linarith [caps w hw]
  · have := most w hw; linarith [caps w hw]
  · rw [aQ]; linarith
  · have := most w hw; rw [aQ]; linarith [caps w hw]
  · have := most w hw; rw [aQ]; linarith [caps w hw]

/-- **The same for a layout with names for the cuts**, in any order. -/
theorem doorCutsForce_layout {Ord : ℕ → (ℕ → MissKind) → Prop} {t' : ℝ} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (P : ∀ i ≤ N, DoorCutsForceGood G lo hi (S i) (p i) (q i) (H i) (t i)) (C : ∀ i ≤ N, DoorCutsForceCross G lo hi (S i) (p i) (q i) (d i))
    (H0 : ∀ i ≤ N, 0 ≤ H i) (t0 : 0 ≤ t') (pays : DoorCutsForcePays N o H' (∑ i ∈ Finset.range (N + 1), d i) (∑ i ∈ Finset.range (N + 1), H i) (∑ i ∈ Finset.range (N + 1), t i) t') : DoorCutsBareGood G lo hi (growthNodes N S) (p 0) (p N) H' t' := by
  obtain ⟨g, Q, F, R, Y⟩ := doorCutsForce_row X.frame X.high P C H0 t0 pays
  have N0 := X.frame.some
  exact ⟨g, Q, F, R, Y, fun e => absurd e fun e => Finset.disjoint_left.1 (X.frame.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (C 0 (Nat.zero_le _)).memp (e ▸ (C N le_rfl).memp)⟩

end Row

section Pays

variable {N : ℕ} {o H' d h s T t' : ℝ}

/-- **Crossings up to `o / 5` and bounds up to `o / 10` for each cut are cheap enough**, for `N ≥ 3` and growth `9/5`; the row leaves the room `10^10 o` for each cut, and that of its parts. -/
theorem doorCutsForce_pays (o0 : 0 < o) (N3 : 3 ≤ N) (grow : 9 / 5 * o ≤ H') (d1 : 5 * d ≤ N * o) (h1 : 10 * h ≤ N * o) (ht : t' ≤ 10000000000 * (N * o) + T) : DoorCutsForcePays N o H' d h T t' := by
  have three : 3 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N3) o0.le
  exact ⟨3 / 10 * (N * o), by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **What is left, in numbers**: the three conditions of `doorCutsLight_rest`, and now also crossings above `o / 5` or bounds above `o / 10` for each cut in sum. -/
theorem doorCutsForce_rest (o0 : 0 < o) (N2 : 2 ≤ N) (T0 : 0 ≤ T) (grow : 19 / 10 * o ≤ H') (h1 : ¬ DoorCutsBarePays N o H' T 0) (h2 : ¬ DoorCutsLightPays N o H' s 0) (h3 : ¬ DoorCutsForcePays N o H' d h T 0) :
    (5 * 10 ^ 8 < N ∧ T < 120 * (N * o) ∧ 1 / 5 * (N * o) < s) ∧ (N * o < 5 * d ∨ N * o < 10 * h) := by
  have a := doorCutsLight_rest o0 N2 T0 grow h1 h2
  refine ⟨a, ?_⟩
  by_contra c
  rw [not_or, not_lt, not_lt] at c
  have : 0 ≤ (N : ℝ) * o := by positivity
  exact h3 (doorCutsForce_pays o0 (by omega) (by linarith) c.1 c.2 (by linarith))

/-- **This takes out rows that neither older condition covers**: parts without room whose price is `o` for each cut, but which can be crossed for `o / 5`. -/
theorem doorCutsForce_new (o0 : 0 < o) (big : 5 * 10 ^ 9 ≤ N) :
    ¬ DoorCutsBarePays N o (9 / 5 * o) 0 0 ∧ ¬ DoorCutsLightPays N o (9 / 5 * o) (N * o) 0 ∧ DoorCutsForcePays N o (9 / 5 * o) (1 / 5 * (N * o)) (1 / 10 * (N * o)) 0 0 := by
  have b : 5000000000 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast big) o0.le
  refine ⟨?_, ?_, doorCutsForce_pays o0 (by omega) le_rfl (by linarith) (by linarith) (by linarith)⟩
  · rintro ⟨m, -, m1, -, m2⟩; linarith
  · rintro ⟨g, g0, g1, -, -⟩; linarith

end Pays

/-! ## Nested rows: prices, crossings, and what is left -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H t : ℝ}

/-- **Every nested row of `EstimatesDoorCutsHeavy` has a price.** -/
theorem doorCutsForce_price_heavy (h : DoorCutsHeavyNest G lo hi S p q H t) : ∃ s, DoorCutsLightSpan G lo hi S p q s := by
  induction h with
  | node v _ => exact ⟨_, .node v⟩
  | link hab l0 h _ _ => exact ⟨_, .link hab l0.le h⟩
  | flip _ ih => exact ih.imp fun _ => .flip
  | row X _ _ _ ih =>
    choose! s hs using ih
    exact ⟨_, .row X hs⟩

/-- **Item (2): every nested row of `EstimatesDoorCutsBare` has a price.** -/
theorem doorCutsForce_price_bare (h : DoorCutsBareNest G lo hi S p q H t) : ∃ s, DoorCutsLightSpan G lo hi S p q s := by
  induction h with
  | node v _ => exact ⟨_, .node v⟩
  | old h => exact doorCutsForce_price_heavy h
  | link hab l0 h _ _ _ _ => exact ⟨_, .link hab l0.le h⟩
  | flip _ ih => exact ih.imp fun _ => .flip
  | many X _ _ _ _ ih =>
    choose! s hs using ih
    exact ⟨_, .row X hs⟩
  | row X _ _ _ _ ih =>
    choose! s hs using ih
    exact ⟨_, .row X hs⟩

/-- **So has every one of `EstimatesDoorCutsLight`.** -/
theorem doorCutsForce_price_light (h : DoorCutsLightNest G lo hi S p q H t) : ∃ s, DoorCutsLightSpan G lo hi S p q s := by
  induction h with
  | old h => exact doorCutsForce_price_bare h
  | flip _ ih => exact ih.imp fun _ => .flip
  | many X _ _ _ _ ih =>
    choose! s hs using ih
    exact ⟨_, .row X hs⟩
  | row X _ _ _ _ ih =>
    choose! s hs using ih
    exact ⟨_, .row X hs⟩
  | light X _ _ P => exact ⟨_, .row X P⟩

/-- **Nested rows with their prices for crossing.**  A row has a way that comes to part `i` at port `a i` and leaves it at `b i`; it costs `5/2 o` for each cut, and the crossings of the parts where the two ports differ. -/
inductive DoorCutsForceSpan (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) : DoorCutsForceSpan G lo hi {v} v v 0
  | link {a b : V} (hab : G.Adj a b) (l0 : 0 ≤ lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) : DoorCutsForceSpan G lo hi {a, b} a b (hi s(a, b))
  | flip {S : Finset V} {p q : V} {d : ℝ} (P : DoorCutsForceSpan G lo hi S p q d) : DoorCutsForceSpan G lo hi S q p d
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H d : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (a b : ℕ → Bool)
      (adj : ∀ i, i < N → G.Adj (doorInnerPort (p i) (q i) (b i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (a (i + 1)))) (P : ∀ i, i ≤ N → DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) :
      DoorCutsForceSpan G lo hi (growthNodes N S) (p 0) (p N) (∑ i ∈ Finset.range (N + 1), (if a i = b i then 0 else d i) + 5 / 2 * (N * o))

/-- These are prices for crossing. -/
theorem DoorCutsForceSpan.cross {d : ℝ} (P : DoorCutsForceSpan G lo hi S p q d) : DoorCutsForceCross G lo hi S p q d := by
  induction P with
  | node v => exact doorCutsForce_cross_node v
  | link hab l0 h => exact doorCutsForce_cross_link hab l0 h
  | flip _ ih => exact ih.flip
  | row X a b adj _ ih => exact doorCutsForce_cross_row X ih a b adj

/-- **Crossing costs at most the price**, for every nested row with a price. -/
theorem doorCutsForce_span_le {s : ℝ} (P : DoorCutsLightSpan G lo hi S p q s) : ∃ d, d ≤ s ∧ DoorCutsForceSpan G lo hi S p q d := by
  induction P with
  | node v => exact ⟨0, le_rfl, .node v⟩
  | link hab l0 h => exact ⟨_, by linarith, .link hab l0 h⟩
  | flip _ ih => exact ih.imp fun _ h => ⟨h.1, .flip h.2⟩
  | @row N S p q H s o k H' X _ ih =>
    choose! d hd P using ih
    have some := fun i => (Classical.em (i < N)).elim (fun h => (doorCutsLight_some (X.frame.cut i h)).imp fun _ => Exists.imp fun _ a (_ : i < N) => a) fun h => ⟨false, false, fun a => absurd a h⟩
    choose b c adj using some
    refine ⟨_, ?_, .row X (fun i => Nat.casesOn i false c) b (fun i hi' => adj i hi') P⟩
    have No : 0 ≤ (N : ℝ) * o := mul_nonneg (Nat.cast_nonneg _) (X.frame.pos 0 X.frame.some).le
    have le : ∀ i ∈ Finset.range (N + 1), (if (Nat.casesOn i false c : Bool) = b i then 0 else d i) ≤ s i ∧ 0 ≤ s i := fun i hi' => by
      have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
      have := (P i hi').cross.nonneg
      have := hd i hi'
      constructor
      · split_ifs <;> linarith
      · linarith
    have l1 := Finset.sum_le_sum fun i hi' => (le i hi').1
    have l2 := Finset.sum_nonneg fun i hi' => (le i hi').2
    linarith

theorem DoorCutsForceSpan.copy {d : ℝ} {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (P : DoorCutsForceSpan G lo hi S p q d) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsForceSpan G' lo' hi' (S.map f) (f p) (f q) d := by
  induction P with
  | node v => intro _; rw [Finset.map_singleton]; exact .node _
  | @link a b hab l0 h =>
    intro hf
    obtain ⟨e, e'⟩ := hf a (by simp) b (by simp)
    obtain ⟨e1, e2⟩ := e' hab
    rw [Finset.map_insert, Finset.map_singleton, ← e2]
    exact .link (e.2 hab) (by rwa [e1]) (by rwa [e1, e2])
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H d o k H' X a b adj P ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => ⟨(P i hi).cross.memp, (P i hi).cross.memq⟩) hf
    have fp : ∀ i x, doorInnerPort (f (p i)) (f (q i)) x = f (doorInnerPort (p i) (q i) x) := fun i x => by cases x <;> rfl
    rw [firstLinks_nodes_map]
    refine DoorCutsForceSpan.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ a b (fun i hi => ?_)
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [fp, fp]
    exact (hf _ (growth_sub hi.le S ((P i hi.le).cross.port _)) _ (growth_sub hi S ((P (i + 1) hi).cross.port _))).1.2 (adj i hi)

/-- **Nested rows** with the room that they leave: the rows of `EstimatesDoorCutsLight` (`old`), the older sorts of rows over parts of this file (`many`, `row`), and rows whose parts can be crossed cheaply (`look`). -/
inductive DoorCutsForceNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → Prop
  | old {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsLightNest G lo hi S p q H t) : DoorCutsForceNest G lo hi S p q H t
  | flip {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsForceNest G lo hi S p q H t) : DoorCutsForceNest G lo hi S q p H t
  | many {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} {t : ℕ → ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (ord : DoorCutsManyOrder M k) (grow : 19 / 10 * o ≤ H') (t0 : ∀ i, 0 ≤ t i)
      (h : ∀ i, i ≤ M + 1 → DoorCutsForceNest G lo hi (S i) (p i) (q i) (9 / 10 * o) (t i)) : DoorCutsForceNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' 0
  | row {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' t' : ℝ} {t : ℕ → ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (M1 : 1 ≤ M) (t0 : 0 ≤ t') (pays : DoorCutsBarePays (M + 1) o H' (∑ i ∈ Finset.range (M + 1 + 1), t i) t')
      (h : ∀ i, i ≤ M + 1 → DoorCutsForceNest G lo hi (S i) (p i) (q i) (H i) (t i)) : DoorCutsForceNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' t'
  | look {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H d t : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' t' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (H0 : ∀ i, i ≤ N → 0 ≤ H i) (t0 : 0 ≤ t')
      (pays : DoorCutsForcePays N o H' (∑ i ∈ Finset.range (N + 1), d i) (∑ i ∈ Finset.range (N + 1), H i) (∑ i ∈ Finset.range (N + 1), t i) t')
      (h : ∀ i, i ≤ N → DoorCutsForceNest G lo hi (S i) (p i) (q i) (H i) (t i)) (C : ∀ i, i ≤ N → DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) : DoorCutsForceNest G lo hi (growthNodes N S) (p 0) (p N) H' t'

/-- **Nested rows of any depth are parts**, and leave the room that is stated. -/
theorem doorCutsForce_nest (h : DoorCutsForceNest G lo hi S p q H t) : DoorCutsBareGood G lo hi S p q H t := by
  induction h with
  | old h => exact doorCutsLight_nest h
  | flip _ ih => exact ih.flip
  | many X ord grow t0 _ ih => exact doorCutsBare_of_any (doorCutsMany_layout X ord grow fun i hi' => (ih i hi').any (t0 i))
  | row X M1 t0 pays _ ih => exact doorCutsBare_layout X (by omega) ih t0 pays
  | look X H0 t0 pays _ C ih => exact doorCutsForce_layout X (fun i hi' => doorCutsForce_of_bare (ih i hi')) (fun i hi' => (C i hi').cross) H0 t0 pays

/-- **Each of them has a price, and a price for crossing that is no greater.** -/
theorem DoorCutsForceNest.price (h : DoorCutsForceNest G lo hi S p q H t) : ∃ s d, d ≤ s ∧ DoorCutsLightSpan G lo hi S p q s ∧ DoorCutsForceSpan G lo hi S p q d := by
  have key : ∃ s, DoorCutsLightSpan G lo hi S p q s := by
    induction h with
    | old h => exact doorCutsForce_price_light h
    | flip _ ih => exact ih.imp fun _ => .flip
    | many X _ _ _ _ ih =>
      choose! s hs using ih
      exact ⟨_, .row X hs⟩
    | row X _ _ _ _ ih =>
      choose! s hs using ih
      exact ⟨_, .row X hs⟩
    | look X _ _ _ _ _ ih =>
      choose! s hs using ih
      exact ⟨_, .row X hs⟩
  obtain ⟨s, P⟩ := key
  obtain ⟨d, l, C⟩ := doorCutsForce_span_le P
  exact ⟨s, d, l, P, C⟩

/-- **What is left, for actual parts.**  A row at growth `19/10` over nested rows is a nested row again, or all of this holds: it has more than `5 · 10^8` cuts; its parts leave less than the room `120 o` for each cut; *whatever* prices they have, the sum is above `o / 5` for each cut; and *whatever* prices for crossing they have, their sum is above `o / 5` for each cut, or the bounds of the parts are above `o / 10` for each cut.
The first three conditions are those of `doorCutsLight_rest`; prices of both sorts exist by `DoorCutsForceNest.price`. -/
theorem doorCutsForce_left {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H t : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (M1 : 1 ≤ M) (grow : 19 / 10 * o ≤ H') (H0 : ∀ i, i ≤ M + 1 → 0 ≤ H i) (t0 : ∀ i, i ≤ M + 1 → 0 ≤ t i)
    (h : ∀ i, i ≤ M + 1 → DoorCutsForceNest G lo hi (S i) (p i) (q i) (H i) (t i)) :
    DoorCutsForceNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' 0 ∨
      (5 * 10 ^ 8 < M + 1 ∧ ∑ i ∈ Finset.range (M + 1 + 1), t i < 120 * ((M + 1 : ℕ) * o) ∧
        (∀ s : ℕ → ℝ, (∀ i, i ≤ M + 1 → DoorCutsLightSpan G lo hi (S i) (p i) (q i) (s i)) → 1 / 5 * ((M + 1 : ℕ) * o) < ∑ i ∈ Finset.range (M + 1 + 1), s i) ∧
        ∀ d : ℕ → ℝ, (∀ i, i ≤ M + 1 → DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) → (M + 1 : ℕ) * o < 5 * ∑ i ∈ Finset.range (M + 1 + 1), d i ∨ (M + 1 : ℕ) * o < 10 * ∑ i ∈ Finset.range (M + 1 + 1), H i) := by
  have o0 : 0 < o := X.frame.pos 0 X.frame.some
  by_cases c : DoorCutsForceNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' 0
  · exact Or.inl c
  refine Or.inr ?_
  have T0 : 0 ≤ ∑ i ∈ Finset.range (M + 1 + 1), t i := Finset.sum_nonneg fun i hi' => t0 i (by have := Finset.mem_range.1 hi'; omega)
  have n1 : ¬ DoorCutsBarePays (M + 1) o H' (∑ i ∈ Finset.range (M + 1 + 1), t i) 0 := fun a => c (.row X M1 le_rfl a h)
  have n2 : ∀ s : ℕ → ℝ, (∀ i, i ≤ M + 1 → DoorCutsLightSpan G lo hi (S i) (p i) (q i) (s i)) → ¬ DoorCutsLightPays (M + 1) o H' (∑ i ∈ Finset.range (M + 1 + 1), s i) 0 := fun s hs a => c (.old (.light X le_rfl a hs))
  have n3 : ∀ d : ℕ → ℝ, (∀ i, i ≤ M + 1 → DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) → ¬ DoorCutsForcePays (M + 1) o H' (∑ i ∈ Finset.range (M + 1 + 1), d i) (∑ i ∈ Finset.range (M + 1 + 1), H i) (∑ i ∈ Finset.range (M + 1 + 1), t i) 0 :=
    fun d hd a => c (.look X H0 le_rfl a h hd)
  have some := fun i (hi' : i ≤ M + 1) => (h i hi').price
  choose! s d _ hs hd using some
  have r := doorCutsForce_rest o0 (by omega) T0 grow n1 (n2 s hs) (n3 d hd)
  exact ⟨r.1.1, r.1.2.1, fun s' hs' => (doorCutsForce_rest o0 (by omega) T0 grow n1 (n2 s' hs') (n3 d hd)).1.2.2, fun d' hd' => (doorCutsForce_rest o0 (by omega) T0 grow n1 (n2 s hs) (n3 d' hd')).2⟩

theorem DoorCutsForceNest.mem (h : DoorCutsForceNest G lo hi S p q H t) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, P, -⟩ := doorCutsForce_nest h
  exact ⟨P.costs.memp, P.costs.memq⟩

theorem DoorCutsForceNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorCutsForceNest G lo hi S p q H t) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsForceNest G' lo' hi' (S.map f) (f p) (f q) H t := by
  induction h with
  | old h => exact fun hf => .old (h.copy f hf)
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @many M S p q H o k H' t X ord grow t0 h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsForceNest.many (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ ord grow t0
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
  | @row M S p q H o k H' t' t X M1 t0 pays h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsForceNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ M1 t0 pays
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
  | @look N S p q H d t o k H' t' X H0 t0 pays h C ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsForceNest.look (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ H0 t0 pays
      (fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)) fun i hi => (C i hi).copy f fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

/-! ## Instances -/

section Boxes

variable {M : ℕ} {o H t d v : ℝ} {X : GrowthBox}

/-- **Trees of boxes with their prices for crossing**, as in `DoorCutsForceSpan`. -/
inductive DoorCutsForceGap : ℝ → GrowthBox → Prop
  | flip {d : ℝ} {X : GrowthBox} (P : DoorCutsForceGap d X) : DoorCutsForceGap d (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o : ℝ} {d : Fin M → ℝ} (h0 : 0 < o) (P : ∀ j, DoorCutsForceGap (d j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ) (a b : ℕ → Bool)
      (adj : ∀ i, i < M + 1 → (missBox X o c κ).G.Adj (doorInnerPort (firstDoor X false i) (firstDoor X true i) (b i)) (doorInnerPort (firstDoor X false (i + 1)) (firstDoor X true (i + 1)) (a (i + 1)))) :
      DoorCutsForceGap (∑ j : Fin M, (if a (j + 1) = b (j + 1) then 0 else d j) + 5 / 2 * ((M + 1 : ℕ) * o)) (missBox X o c κ)

theorem DoorCutsForceGap.fine (P : DoorCutsForceGap d X) : DoorCutsLightFine X := by
  induction P with
  | flip _ ih => exact ⟨ih.1, ih.2.symm⟩
  | row h0 _ hc _ _ _ _ ih => exact doorCutsLight_fine_box ih h0 hc

/-- **The nested rows of such a tree.** -/
theorem DoorCutsForceGap.box (P : DoorCutsForceGap d X) : @DoorCutsForceSpan X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) d := by
  induction P with
  | @flip d X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsForceSpan.flip ih
  | @row M X o d h0 P c hc κ hκ a b adj ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (P j).fine.2) h0 hc hκ (le_refl (9 / 5 * o))
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsForceSpan (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (doorCutsBareAt M d i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega)]; exact .node _
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last], doorCutsBare_at_end (by omega)]; exact .node _
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsForceSpan.row K a b adj part
    have e : ∑ i ∈ Finset.range (M + 1 + 1), (if a i = b i then 0 else doorCutsBareAt M d i) = ∑ j : Fin M, if a (j + 1) = b (j + 1) then 0 else d j := by
      rw [← doorCutsBare_at_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases firstLinks_position (M := M) (i := i) (by have := Finset.mem_range.1 hi; omega) with rfl | rfl | ⟨j, rfl⟩
      · rw [doorCutsBare_at_end (by omega), doorCutsBare_at_end (by omega), ite_self]
      · rw [doorCutsBare_at_end (by omega), doorCutsBare_at_end (by omega), ite_self]
      · rw [doorCutsBare_at_part, doorCutsBare_at_part]
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last, e] at this

/-- **Trees of boxes** for `DoorCutsForceNest`; the two numbers are those of `DoorCutsLightTree`. -/
inductive DoorCutsForceTree : ℝ → ℝ → GrowthBox → Prop
  | flip {H t : ℝ} {X : GrowthBox} (h : DoorCutsForceTree H t X) : DoorCutsForceTree H t (oneSidedFlip X)
  | old {H t : ℝ} {X : GrowthBox} (h : DoorCutsLightTree H t X) : DoorCutsForceTree H t X
  | row {M : ℕ} {X : Fin M → GrowthBox} {o H t' : ℝ} {t : Fin M → ℝ} (h0 : 0 < o) (M1 : 1 ≤ M) (h : ∀ j, DoorCutsForceTree o (t j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ)
      (grow : 9 / 5 * o ≤ H) (t0 : 0 ≤ t') (pays : DoorCutsBarePays (M + 1) o H (∑ j, t j) t') : DoorCutsForceTree H t' (missBox X o c κ)
  | look {M : ℕ} {X : Fin M → GrowthBox} {o H t' : ℝ} {t d u : Fin M → ℝ} (h0 : 0 < o) (h : ∀ j, DoorCutsForceTree (u j) (t j) (X j)) (u0 : ∀ j, 0 ≤ u j ∧ u j ≤ o) (P : ∀ j, DoorCutsForceGap (d j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind}
      (hκ : DoorPairsPattern DoorManyCutsAny M κ) (grow : 9 / 5 * o ≤ H) (t0 : 0 ≤ t') (pays : DoorCutsForcePays (M + 1) o H (∑ j, d j) (∑ j, u j) (∑ j, t j) t') : DoorCutsForceTree H t' (missBox X o c κ)

theorem DoorCutsForceTree.fine (T : DoorCutsForceTree H t X) : DoorCutsLightFine X := by
  induction T with
  | flip _ ih => exact ⟨ih.1, ih.2.symm⟩
  | old h => exact h.fine
  | row h0 _ _ hc _ _ _ _ ih => exact doorCutsLight_fine_box ih h0 hc
  | look h0 _ _ _ hc _ _ _ _ ih => exact doorCutsLight_fine_box ih h0 hc

/-- **The nested rows of such a tree.** -/
theorem DoorCutsForceTree.box (T : DoorCutsForceTree H t X) : @DoorCutsForceNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) H t := by
  induction T with
  | @flip H t X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsForceNest.flip ih
  | @old H t X h =>
    let _ : DecidableEq X.V := X.dec
    let _ : Fintype X.V := X.fin
    exact DoorCutsForceNest.old h.box
  | @row M X o H t' t h0 M1 h c hc κ hκ grow t0 pays ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).fine.2) h0 hc hκ grow
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsForceNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o (doorCutsBareAt M t i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega)]; exact .old (.old (.node _ h0.le))
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last], doorCutsBare_at_end (by omega)]; exact .old (.old (.node _ h0.le))
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsForceNest.row K M1 t0 (by rw [doorCutsBare_at_sum]; exact pays) part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this
  | @look M X o H t' t d u h0 h u0 P c hc κ hκ grow t0 pays ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).fine.2) h0 hc hκ grow
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have ends : firstDoor X true (M + 1) = firstDoor X false (M + 1) := by rw [firstLinks_door_last, firstLinks_door_last]
    have part : ∀ i ≤ M + 1, @DoorCutsForceNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (doorCutsBareAt M u i) (doorCutsBareAt M t i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega), doorCutsBare_at_end (by omega)]; exact .old (.old (.node _ le_rfl))
      · rw [e1, ends, doorCutsBare_at_end (by omega), doorCutsBare_at_end (by omega)]; exact .old (.old (.node _ le_rfl))
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part, doorCutsBare_at_part]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have gap : ∀ i ≤ M + 1, @DoorCutsForceSpan (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (doorCutsBareAt M d i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega)]; exact .node _
      · rw [e1, ends, doorCutsBare_at_end (by omega)]; exact .node _
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part]; exact (P j).box.copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have low : ∀ i, i ≤ M + 1 → 0 ≤ doorCutsBareAt M u i ∧ doorCutsBareAt M u i ≤ o := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [doorCutsBare_at_end (by omega)]; exact ⟨le_rfl, h0.le⟩
      · rw [doorCutsBare_at_end (by omega)]; exact ⟨le_rfl, h0.le⟩
      · rw [doorCutsBare_at_part]; exact u0 j
    have E := K.frame
    have K' : DoorPairsLayout DoorManyCutsAny (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (M + 1) S (firstDoor X false) (firstDoor X true) (doorCutsBareAt M u) o κ H :=
      ⟨⟨E.some, E.first, E.last, E.pos, E.cut, E.low, E.apart, E.only, fun i hi => ⟨(low i hi.le).2, (low (i + 1) hi).2⟩, E.cap⟩, K.high, K.two, K.order⟩
    have := DoorCutsForceNest.look K' (fun i hi => (low i hi).1) t0 (by rw [doorCutsBare_at_sum, doorCutsBare_at_sum, doorCutsBare_at_sum]; exact pays) part gap
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Trees of any depth** are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorCutsForce_tree (T : DoorCutsForceTree H t X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have bare : ∀ {H t : ℝ} {X : GrowthBox}, DoorCutsBareTree H t X → ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := fun h => by
    induction h with
    | flip _ ih => exact ih
    | old h => exact doorCutsBare_span h
    | link => exact rowLengths_link _ _ _
    | many => exact rowLengths_link _ _ _
    | row => exact rowLengths_link _ _ _
  have light : ∀ {H t : ℝ} {X : GrowthBox}, DoorCutsLightTree H t X → ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := fun h => by
    induction h with
    | flip _ ih => exact ih
    | old h => exact bare h
    | many => exact rowLengths_link _ _ _
    | row => exact rowLengths_link _ _ _
    | light => exact rowLengths_link _ _ _
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction T with
    | flip _ ih => exact ih
    | old h => exact light h
    | row => exact rowLengths_link _ _ _
    | look => exact rowLengths_link _ _ _
  refine doorForced_solved_of T.fine.1 T.fine.2 link fun {m} e {G lo hi} h1 h2 => ?_
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Y : DoorCutsForceNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) H t :=
    DoorCutsForceNest.copy e.toEmbedding (show DoorCutsForceNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) H t from T.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_good (doorCutsForce_nest Y).inner

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCutsForce_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (H t : ℝ), DoorCutsForceTree H t X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, H, t, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorCutsForce_tree h1).2 I h2)

/-! ## Every depth and any growth, but for one window at each level -/

/-- **Trees whose rows avoid one window.**  `v` is the weight of a box: that of the outermost cuts (their number times `o`), and those of the parts that a way through the row has to cross.  `H` is the least lower end of the cuts beside the box.
Each row has at most `5 · 10^6` cuts, or its parts weigh little against its cuts (`1/25`), or the parts that need not be crossed weigh more (`9/8`).  Nothing else is asked about the growth above `9/5`, and nothing about the depth. -/
inductive DoorCutsForceWide : ℝ → ℝ → GrowthBox → Prop
  | flip {v H : ℝ} {X : GrowthBox} (h : DoorCutsForceWide v H X) : DoorCutsForceWide v H (oneSidedFlip X)
  | link {X : Fin 0 → GrowthBox} {o : ℝ} (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny 0 κ) : DoorCutsForceWide o ((2 + 1 / 100000000) * o) (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o : ℝ} {v H : Fin M → ℝ} (h0 : 0 < o) (M1 : 1 ≤ M) (h : ∀ j, DoorCutsForceWide (v j) (H j) (X j)) (low : ∀ j, H j ≤ o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ) (a b : ℕ → Bool)
      (adj : ∀ i, i < M + 1 → (missBox X o c κ).G.Adj (doorInnerPort (firstDoor X false i) (firstDoor X true i) (b i)) (doorInnerPort (firstDoor X false (i + 1)) (firstDoor X true (i + 1)) (a (i + 1))))
      (fits : M + 1 ≤ 5 * 10 ^ 6 ∨ 25 * ∑ j, v j ≤ (M + 1 : ℕ) * o ∨ 9 / 8 * ((M + 1 : ℕ) * o) ≤ ∑ j : Fin M, if a (j + 1) = b (j + 1) then v j else 0) :
      DoorCutsForceWide (∑ j : Fin M, (if a (j + 1) = b (j + 1) then 0 else v j) + (M + 1 : ℕ) * o) (9 / 5 * o) (missBox X o c κ)

/-- **All these trees are trees of parts**: a box of weight `v` can be crossed for `5/2 v`, and leaves the room `1000 v` beside every cut that its bound allows. -/
theorem DoorCutsForceWide.tree (W : DoorCutsForceWide v H X) : 0 ≤ v ∧ 0 ≤ H ∧ H ≤ 201 / 100 * v ∧ DoorCutsForceGap (5 / 2 * v) X ∧ ∀ {o}, H ≤ o → DoorCutsForceTree o (1000 * v) X := by
  induction W with
  | flip _ ih =>
    obtain ⟨a, b, c, P, T⟩ := ih
    exact ⟨a, b, c, .flip P, fun l => .flip (T l)⟩
  | @link X x h0 c hc κ hκ =>
    refine ⟨h0.le, by positivity, by linarith, ?_, fun {o} l => .old (.old (.link h0 hc hκ (by positivity) ?_ ?_))⟩
    · obtain ⟨S, K, -⟩ := doorPairs_box_layout (X := X) (fun j => j.elim0) h0 hc hκ (le_refl (9 / 5 * x))
      obtain ⟨a, b, ad⟩ := doorCutsLight_some (K.frame.cut 0 (by omega))
      have := DoorCutsForceGap.row (d := fun _ => 0) h0 (fun j => j.elim0) hc hκ (fun _ => b) (fun _ => a) fun i hi => by
        obtain rfl : i = 0 := by omega
        exact ad
      simpa using this
    · have o1 := le_mul_of_one_le_left h0.le (hc s(firstDoor X false 0, firstDoor X false 1)).1
      linarith
    · have o2 := mul_le_mul_of_nonneg_right (hc s(firstDoor X false 0, firstDoor X false 1)).2 h0.le
      unfold fullCutsBand at o2
      linarith
  | @row M X x v H h0 M1 h low c hc κ hκ a b adj fits ih =>
    have v0 := fun j => (ih j).1
    have s0 : 0 ≤ ∑ j : Fin M, (if a (j + 1) = b (j + 1) then 0 else v j) := Finset.sum_nonneg fun j _ => by split_ifs; exacts [le_rfl, v0 j]
    have two : 2 * x ≤ (M + 1 : ℕ) * x := mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ M + 1 by omega)) h0.le
    have all : ∑ j : Fin M, (if a (j + 1) = b (j + 1) then 0 else v j) + ∑ j : Fin M, (if a (j + 1) = b (j + 1) then v j else 0) = ∑ j, v j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have r0 : 0 ≤ ∑ j : Fin M, (if a (j + 1) = b (j + 1) then v j else 0) := Finset.sum_nonneg fun j _ => by split_ifs; exacts [v0 j, le_rfl]
    have room : ∑ j, 1000 * v j = 1000 * ∑ j, v j := (Finset.mul_sum _ _ _).symm
    refine ⟨by linarith, by positivity, by linarith, ?_, fun {o} l => ?_⟩
    · have := DoorCutsForceGap.row (d := fun j => 5 / 2 * v j) h0 (fun j => (ih j).2.2.2.1) hc hκ a b adj
      have e : ∑ j : Fin M, (if a (j + 1) = b (j + 1) then 0 else 5 / 2 * v j) = 5 / 2 * ∑ j : Fin M, (if a (j + 1) = b (j + 1) then 0 else v j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rwa [e, ← mul_add] at this
    · by_cases short : M + 1 ≤ 5 * 10 ^ 6
      · have few : ((M + 1 : ℕ) : ℝ) * x ≤ 5000000 * x := mul_le_mul_of_nonneg_right (by exact_mod_cast short) h0.le
        exact .row (t := fun j => 1000 * v j) h0 M1 (fun j => (ih j).2.2.2.2 (low j)) hc hκ l (by linarith) (doorCutsBare_pays_short h0 (by omega) l (by rw [room]; linarith))
      · rcases (fits.resolve_left short) with f | f
        · refine .look (t := fun j => 1000 * v j) (d := fun j => 5 / 2 * v j) (u := H) h0 (fun j => (ih j).2.2.2.2 le_rfl) (fun j => ⟨(ih j).2.1, low j⟩) (fun j => (ih j).2.2.2.1) hc hκ l (by linarith) (doorCutsForce_pays h0 (by omega) l ?_ ?_ (by rw [room]; linarith))
          · rw [← Finset.mul_sum]; linarith
          · have : ∑ j, H j ≤ 201 / 100 * ∑ j, v j := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (ih j).2.2.1
            linarith
        · exact .row (t := fun j => 1000 * v j) h0 M1 (fun j => (ih j).2.2.2.2 (low j)) hc hκ l (by linarith) (doorCutsBare_pays_long h0 l (by rw [room]; linarith))

/-- **Every such tree has ratio at most `2 - 1/(1.5 · 10^11)`** under `fullCutsRule`, at any depth and with any growth. -/
theorem doorCutsForce_wide (W : DoorCutsForceWide v H X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  doorCutsForce_tree (W.tree.2.2.2.2 le_rfl)

/-- The weight of the outermost cuts of the box of level `n`. -/
noncomputable def doorCutsForceWeight (o : ℕ → ℝ) (ℓ : ℕ → ℕ) : ℕ → ℝ
  | 0 => o 0
  | n + 1 => (ℓ n + 1 : ℕ) * o (n + 1)

/-- **Every depth, every length, no upper limit for the growth.**  The cuts are full, pairs, `into` or three links.  At each level the row has at most `5 · 10^6` cuts, or its cuts weigh at least `25` times the outermost cuts of one part, or at most `4/9` of them.
`doorCutsForce_high` is a case. -/
theorem doorCutsForce_all_levels (o : ℕ → ℝ) (ℓ : ℕ → ℕ) (z : ℕ → ℕ → MissKind) (o0 : 0 < o 0) (low : (2 + 1 / 100000000) * o 0 ≤ o 1) (grow : ∀ n, 9 / 5 * o (n + 1) ≤ o (n + 2)) (hℓ : ∀ n, 1 ≤ ℓ n)
    (fits : ∀ n, ℓ n + 1 ≤ 5 * 10 ^ 6 ∨ 25 * doorCutsForceWeight o ℓ n ≤ o (n + 1) ∨ 9 / 4 * o (n + 1) ≤ doorCutsForceWeight o ℓ n)
    (hz : ∀ n, DoorPairsPattern DoorManyCutsAny (ℓ n) (z n)) (kind : ∀ n i, i ≤ ℓ n → z n i ≠ .out ∧ z n i ≠ .one) (n : ℕ) :
    (∃ K : Known, FirstCopy (doorCutsBareLevel o ℓ z n) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (doorCutsBareLevel o ℓ z n) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have pos : ∀ n, 0 < o (n + 1) := fun n => by
    induction n with
    | zero => exact lt_of_lt_of_le (by positivity) low
    | succ n ih => have := grow n; linarith
  have main : ∀ n, ∃ H ≤ o (n + 1), DoorCutsForceWide (doorCutsForceWeight o ℓ n) H (doorCutsBareLevel o ℓ z n) := fun n => by
    induction n with
    | zero => exact ⟨_, low, .link o0 (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩⟩
    | succ n ih =>
      obtain ⟨H, l, P⟩ := ih
      have v0 := P.tree.1
      have p0 := pos n
      obtain ⟨S, K, -⟩ := doorPairs_box_layout (X := fun _ : Fin (ℓ n) => doorCutsBareLevel o ℓ z n) (c := fun _ => 1) (fun _ => (P.tree.2.2.2.1).fine.2) p0 (fun _ => rowLengths_one) (hz n) (le_refl (9 / 5 * o (n + 1)))
      obtain ⟨a, ad⟩ := doorCutsForce_straight K.frame.cut fun i hi => kind n i (by omega)
      have L1 : (1 : ℝ) ≤ ℓ n := by exact_mod_cast hℓ n
      have := DoorCutsForceWide.row p0 (hℓ n) (fun _ => P) (fun _ => l) (c := fun _ => 1) (fun _ => rowLengths_one) (hz n) a a ad (by
        simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        refine (fits n).imp (fun f => by omega) (Or.imp (fun f => ?_) fun f => ?_)
        · have := mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) (ℓ n))
          linarith
        · have := mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) (ℓ n))
          have := mul_le_mul_of_nonneg_right L1 p0.le
          linarith)
      simp only [ite_true, Finset.sum_const_zero, zero_add] at this
      exact ⟨_, grow n, this⟩
  obtain ⟨H, -, P⟩ := main n
  exact doorCutsForce_wide P

/-- **A case with growth above `10^7` at every level and any number of levels**: rows of `10^9` full cuts, and each level `2.5 · 10^10` times as heavy as the one before.  `doorCutsBare_all_levels` stops at growth `10^7`, and `doorCutsLight_deep` at `5` levels. -/
theorem doorCutsForce_high (n : ℕ) :
    (∃ K : Known, FirstCopy (doorCutsBareLevel (fun n => 25000000000 ^ n) (fun _ => 999999999) (fun _ _ => .full) n) K ∧ K.vartheta = 2) ∧
      ∀ I : Instance, FirstCopy (doorCutsBareLevel (fun n => 25000000000 ^ n) (fun _ => 999999999) (fun _ _ => .full) n) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have p : ∀ n : ℕ, (0 : ℝ) < 25000000000 ^ n := fun n => by positivity
  refine doorCutsForce_all_levels _ _ _ (p 0) (by norm_num) (fun n => ?_) (fun _ => by norm_num) (fun n => Or.inr (Or.inl ?_)) (fun _ => ⟨fun _ _ => Or.inl rfl, trivial⟩) (fun _ _ _ => ⟨by simp, by simp⟩) n
  · have := p (n + 1)
    show 9 / 5 * (25000000000 : ℝ) ^ (n + 1) ≤ 25000000000 ^ (n + 1 + 1)
    rw [pow_succ _ (n + 1)]
    linarith
  · cases n with
    | zero => norm_num [doorCutsForceWeight]
    | succ n =>
      show 25 * (((999999999 + 1 : ℕ) : ℝ) * 25000000000 ^ (n + 1)) ≤ 25000000000 ^ (n + 1 + 1)
      rw [pow_succ _ (n + 1)]
      push_cast
      linarith

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsForce
