module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorCutsForce

@[expose] public section

/-!
# Online exploration, variant `estimates`: rows of nested rows, with the least admissible bounds of the parts, at `ϑ = 2`

Hub task #8142 (continues #8127, `EstimatesDoorCutsForce`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 1827/500` (`EstimatesFanAboveForce`).  No statement of this file is in the paper.

The words are those of `EstimatesDoorCutsForce`: *growth*, *part*, *room* `t`, *price*, *price for crossing* `d`, *bound* `H`.  `N` is the number of cuts of a row, and `o` the lower end of their weights.
*Labels* are the bounds and rooms that the parts are given.  They are *admissible* if `0 ≤ H i ≤ o`, `t i ≥ 0`, and the part is a nested row with them (`DoorCutsLeastLabels`).

## Answers to the items of the task

1. **Item (1): open.**  No family that forces ratio `2` is given.  A small search (below) found nothing near `2`; the instances of this file are no such family (`doorCutsLeast_no_family`).
2. **Item (2): yes.**  What is left is stated for **all** admissible labels and all prices (`DoorCutsLeastLeft`, `doorCutsLeast_left`), and with the least bound and the least price for crossing as numbers of the graph (`doorCutsLeastBound`, `doorCutsLeastCross`, `DoorCutsLeastLeft.least`).
   It lies inside what was left before (`doorCutsLeast_left_old`), and strictly so (`doorCutsLeast_smaller`); all that is taken out are parts.
3. **Item (3): yes, for the older nests.**  `doorCutsLeast_outside` gives actual rows, two levels deep, that are not nested rows of `EstimatesDoorCutsForce` for any bound, any room and any division into parts.  They are nested rows here.
   The rows left in the window are those of `DoorCutsLeastLeft`.  No actual row is shown to be left there.

## Results

* **A long row is a part if the crossings and the bounds of its parts together weigh at most `(1 - 10^-8) N o`** (`doorCutsLeast_row`, `doorCutsLeast_pays`), for `N ≥ 2 · 10^8` cuts of any kinds and growth `9/5`.
  `EstimatesDoorCutsForce` asked for crossings up to `N o / 5` and bounds up to `N o / 10`.  For `N ≥ 3` cuts, `N o / 2` in sum is enough (`doorCutsLeast_pays_half`).
* **The bounds can be chosen small** (`doorCutsLeast_bound`): every nested row is one with a bound at most `5/4` times one of its own prices for crossing.  So what is left is a condition on the crossings alone: they weigh more than `11/25 N o` (`DoorCutsLeastLeft.crossings`).
* **One number of the graph decides** (`doorCutsLeast_by_least`): a row of `2 · 10^8` cuts or more is a nested row if the least crossings and the least bounds of its parts weigh less than `(1 - 10^-8) N o` in sum.
* **An actual row outside the older nests** (`doorCutsLeast_outside`): `m + 1 ≥ 10^12` full cuts of weight `4 (n + 1)` between rows of `n + 1 ≥ 10^12` full cuts of weight `1`, whose inner parts are links with upper end `1 - 35 · 10^-11`.
* **The layers of a row of full cuts are unique**, once its two end ports are given (`DoorCutsLeastFull.unique`).  This is why the proof covers every way to read the tower as a nested row.

## Why it works

*A robot that has visited both ports of a part knows the links at both* (`doorCutsLeast_seq`).  So the exploration of a part can be followed at once by the choice of the next link, and no crossing is needed to look.
With `W` for the sum of the least links, `A` for the explorations and `D` for the crossings, the walk costs `W + A + D` and the round trip `2 W + A + 2 D`; it was `W + A + 2 D` and `2 W + A + 3 D`.

*A walk that lets a part fall apart pays for it* (`doorCutsLeast_odd`).  It passes a cut beside the part three times, and that is at least `4 o` more, for at most two parts with bounds up to `o`.  So the bounds count only against closed tours.

*The tower.*  A lower row costs at least `4 (n + 1)` to explore and `12/5 (n + 1)` to cross, against `o = 4 (n + 1)` above, so the older ways to pay by prices fail.
Its links leave room at most `70` each, and each cut uses up `64` of that; so a lower row leaves at most `7 (n + 1)`, which is too little for the upper cuts.  Its own crossing price `5/2 (n + 1)` is below `o`, so the new way pays.

## Computation and proof

Nothing in Lean rests on a computation.  For item (1) small games were solved outside Lean: a C++ program of my own, `960` CPU-seconds in all.
For lower ends of the weights on a fixed graph, upper ends twice as large and few allowed answers (the two ends of each interval, or three values where noted), it computed the best worst-case ratio of a robot by exact minimax; the lower ends were varied by hill climbing.
The best ratios found: `K4` `1.400` (three answers), `K5` `1.482` (`1.442` with three), `K_{3,3}` `1.478`, `K_{2,4}` `1.375`, prism `1.478`, octahedron `1.433`, wheel with five spokes `1.462`, `K6` `1.404`, cube `1.412`.
These are local optima of a short search, in floating point, with few evaluations on the larger graphs.  They are no upper bounds for these graphs, and they are not certified.  The Lean checker of `EstimatesFanAboveForce` was not run, as there was nothing near `2` to certify.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) **a plan may use what it has seen** | `doorCutsLeast_seq` | PROVED (hypotheses: a plan for `U₁`; for every table `ν` a plan for `U₂` from its end on, for the weights that agree with `ν` at the nodes of `U₁`; `U ⊆ U₁ ∪ U₂`) |
| (none) explored once, and crossed; rows of such parts | `DoorCutsLeastLook`, `DoorCutsLeastRun` | definitions |
| (none) look at both ports; parts of the older sort | `DoorCutsLeastLook.see`, `doorCutsLeast_look` | PROVED (hypotheses: `DoorCutsLeastLook`, the robot may use the part, a plan from both ports on; `DoorCutsForceGood`, `DoorCutsForceCross`, `H ≥ 0`) |
| (none) the other order; walk; round trip; both; from both ends | `DoorCutsLeastRun.rev`, `.onward`, `.turn`, `.half`, `.plans` | PROVED (hypothesis: `DoorCutsLeastRun`; all but the first: the robot may use the nodes of the row) |
| (none) what a walk loses where a part falls apart | `doorCutsLeastLoss` | definition |
| (none) **it pays for that** | `doorCutsLeast_odd` | PROVED (hypotheses: `ClosedRun` with cuts of weight `o > 0`, least links of weight `o` or more, an odd tour) |
| (none) what a row needs | `DoorCutsLeastPays` | definition |
| (none) **a row whose parts can be crossed cheaply is a part**; the same for a layout | `doorCutsLeast_row`, `doorCutsLeast_layout` | PROVED (hypotheses: `MissFrame` and upper ends at most `2 (1 + 10^-10) o`, or `DoorPairsLayout` with any order; parts `DoorCutsForceGood`, prices for crossing them, bounds `H i ≥ 0`, `t' ≥ 0`, `DoorCutsLeastPays`) |
| (none) **`(1 - 10^-8) N o` in sum is enough** | `doorCutsLeast_pays` | PROVED (hypotheses: `o > 0`, `N ≥ 2 · 10^8`, growth `9/5`, `d, h ≥ 0`, `d + h ≤ (1 - 10^-8) N o`, `t' ≤ 80 N o + T`) |
| (none) short rows | `doorCutsLeast_pays_half` | PROVED (hypotheses: `o > 0`, `N ≥ 3`, growth `9/5`, `d, h ≥ 0`, `2 (d + h) ≤ N o`, `t' ≤ 10^10 N o + T`) |
| (none) a row pays for the bound `25/8 N o` too | `doorCutsLeast_few`, `doorCutsLeast_bare_few`, `doorCutsLeast_light_few`, `doorCutsLeast_force_few`, `doorCutsLeast_pays_few` | PROVED (hypotheses: `o > 0`, `N ≥ 1`; for the first growth `9/5`; for the others `t' ≥ 0` and the row pays in that way; for the fourth also `h ≥ 0`) |
| (none) nested rows | `DoorCutsLeastNest` | definition |
| (none) **nested rows are parts** | `doorCutsLeast_nest` | PROVED (hypothesis: `DoorCutsLeastNest`) |
| (none) prices; ports; copies | `DoorCutsLeastNest.price`, `.mem`, `.copy` | PROVED (hypothesis: `DoorCutsLeastNest`; for copies the same links and intervals) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorCutsLeast_ratio` | PROVED (hypotheses: the whole graph is a `DoorCutsLeastNest` from `s` to `t`, with room `≥ 0`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsLeast_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) the bounds are labels; they are at most `o` | `doorCutsLeast_relabel`, `doorCutsLeast_heavy` | PROVED (hypotheses: `DoorPairsLayout`; for the first new bounds at most `o` and growth `9/5`) |
| (none) a row has a price for crossing; the step for a row | `doorCutsLeast_own`, `doorCutsLeast_step` | PROVED (hypotheses: `DoorPairsLayout DoorManyCutsAny`, prices for crossing the parts; for the second also that the row is a nest for the bound `min H' (25/8 N o)`) |
| (none) **every nested row has a small bound** | `doorCutsLeast_bound`, `doorCutsLeast_bound_heavy`, `doorCutsLeast_bound_bare`, `doorCutsLeast_bound_light`, `doorCutsLeast_bound_force` | PROVED (hypothesis: `DoorCutsLeastNest`, `DoorCutsHeavyNest`, `DoorCutsBareNest`, `DoorCutsLightNest`, `DoorCutsForceNest`) |
| (none) the least bound; the least price for crossing; admissible labels; what is left | `doorCutsLeastBound`, `doorCutsLeastCross`, `DoorCutsLeastLabels`, `DoorCutsLeastLeft` | definitions |
| (none) **what is left, for all admissible labels** (item (2)) | `doorCutsLeast_left` | PROVED (hypotheses: `DoorPairsLayout DoorManyCutsAny`, at least two cuts, growth `19/10`, some admissible labels) |
| (none) **it lies inside what was left before** | `doorCutsLeast_left_old` | PROVED (hypotheses: `DoorCutsLeastLeft`, `o > 0`, the parts are `DoorCutsForceNest` with bounds from `0` to `o` and rooms `≥ 0`) |
| (none) labels with small bounds | `doorCutsLeast_labels` | PROVED (hypothesis: some admissible labels) |
| (none) **what is left has heavy crossings** | `DoorCutsLeastLeft.crossings` | PROVED (hypotheses: `DoorCutsLeastLeft`, `o > 0`, admissible labels and prices for crossing with `4 h i ≤ 5 d i`) |
| (none) labels near the least ones | `doorCutsLeast_near` | PROVED (hypotheses: some admissible labels; the least numbers weigh less than `c` in sum) |
| (none) **one number decides** | `doorCutsLeast_by_least` | PROVED (hypotheses: `DoorPairsLayout DoorManyCutsAny`, `N ≥ 2 · 10^8`, some admissible labels, the least numbers weigh less than `(1 - 10^-8) N o` in sum) |
| (none) **what is left, with the least bounds** (item (2)) | `DoorCutsLeastLeft.least` | PROVED (hypotheses: `DoorCutsLeastLeft`, some admissible labels) |
| (none) rows of full cuts | `DoorCutsLeastFull` | definition |
| (none) the other order; connected; copies | `doorCutsLeast_nodes_rev`, `DoorCutsLeastFull.rev`, `.conn`, `.copy` | PROVED (hypotheses: none for the first; `DoorCutsLeastFull`; for `.conn` a proper nonempty set of nodes; for copies the same links and intervals) |
| (none) **the layers are unique** | `DoorCutsLeastFull.unique` | PROVED (hypotheses: `DoorCutsLeastFull`, a `DoorPairsLayout DoorManyCutsAny` of the same nodes with the same two end ports, the ports of its parts are in them) |
| (none) a statement for all older nests from its cases | `doorCutsLeast_elim` | PROVED (hypotheses: the statement for a node, for `DoorCutsHeavyNest`, for a link, for the other order and for each sort of row) |
| (none) nests of one node and of two nodes | `doorCutsLeast_ends`, `doorCutsLeast_single`, `doorCutsLeast_pair_eq`, `doorCutsLeast_pair`, `doorCutsLeast_link_heavy`, `doorCutsLeast_link_light`, `doorCutsLeast_link_cross`, `doorCutsLeast_link_room` | PROVED (hypotheses: a layout or a nest, or a span, on `{v}` or `{a, b}`; the ports are in the parts; `a ≠ b` where the statement has it; for the last three limits for the ends of the link) |
| (none) rows with parts that are too dear for the older nests | `DoorCutsLeastHard` | definition |
| (none) the other order; sums; not one or two nodes; not of the order `many` | `DoorCutsLeastHard.rev`, `doorCutsLeast_sum`, `DoorCutsLeastFull.three`, `doorCutsLeast_not_many` | PROVED (hypotheses: `DoorCutsLeastHard`; numbers `≥ 0`, inner ones `≥ c`; `DoorCutsLeastFull`; `10^12` full cuts) |
| (none) **such a row is no heavy nest, and leaves little room** | `DoorCutsLeastHard.not_heavy`, `.rooms` | PROVED (hypotheses: `DoorCutsLeastHard`, a nest on the same nodes with the same ports) |
| (none) its price is at least `4 N o`, its crossing `12/5 N o` | `DoorCutsLeastFull.price`, `.crossing` | PROVED (hypotheses: `DoorCutsLeastFull`, a `DoorCutsLightSpan` or `DoorCutsForceSpan` on the same nodes with the same ports) |
| (none) the box; its lower level; its links | `doorCutsLeastTower`, `doorCutsLeastLow`, `doorCutsLeastEnd` | definitions |
| (none) facts on boxes | `doorCutsLeast_weight`, `doorCutsLeast_box`, `doorCutsLeast_bottom` | PROVED (hypotheses: two nodes in different places; equal connected boxes with two ports, `o > 0`, at least one of them; none) |
| (none) links just below the cuts are hard | `doorCutsLeast_links_hard` | PROVED (hypotheses: `DoorCutsLeastFull` with `o = 1`, `N ≥ 10^12`, the inner parts are links with upper end `doorCutsLeastEnd`) |
| (none) the lower and the upper level | `doorCutsLeast_low`, `doorCutsLeast_tower` | PROVED (hypotheses: `n + 1 ≥ 10^12`; for the second also `m + 1 ≥ 10^12`) |
| (none) **actual rows outside the older nests, that are parts** (item (3)) | `doorCutsLeast_outside` | PROVED (hypotheses: `n + 1 ≥ 10^12`, `m + 1 ≥ 10^12`) |
| (none) **an actual row that was left, and is not left now** | `doorCutsLeast_smaller` | PROVED (hypotheses: `n + 1 ≥ 10^12`, `m + 1 ≥ 10^12`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- **Item (1)**: a family that forces ratio `2` under every rule, on any graphs.  The search above settles nothing.
- **The rows of `DoorCutsLeastLeft`**: more than `5 · 10^8` cuts, and for all admissible labels parts with less than the room `120 o` for each cut in sum, prices above `o / 5`, and crossings and bounds that together weigh more than `(1 - 10^-8) o`, for each cut in sum.
  With small bounds their crossings alone weigh more than `11/25 o` for each cut.  It is not known whether these rows are parts.
- **No actual row is shown to lie in `DoorCutsLeastLeft`**, or outside `DoorCutsLeastNest`.  The rows of `doorCutsLeast_outside` are outside the older nests only.
- That the least bound and the least price for crossing are attained; `doorCutsLeast_near` comes as close as one likes.  Their values are not computed for any row.
- Rows with growth below `19/10` in the statement of what is left (`doorCutsLeast_left`); growth below `9/5` anywhere.  It is not shown that `9/5` is needed.
- Rows of one cut, but for a single link between two nodes and what the older files cover; rows of two cuts by the new plan.
- Rows whose parts are parts only for `DoorCutsForceGood` or `DoorInnerCosts`, and not nested rows: `doorCutsLeast_layout` covers one row over them, `DoorCutsLeastNest` has no constructor for them.
- Rows that pay by the numbers `|Q_i|` (`DoorCutsHeavyFits`) over parts that are parts only in the later files or here.
- Trees of boxes over the new nests, as in `doorCutsForce_tree`: only the box of `doorCutsLeast_outside` is built; other instances need `doorCutsLeast_ratio`.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The exact gain of these rows.  The constants `2 - 1/(1.5 · 10^11)`, `1 - 10^-8`, `11/25`, `5/4`, `25/8`, `2 · 10^8`, `10^12`, `9/5` and `19/10` are not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsLeast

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
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsForce

/-! ## A robot that has visited both ports knows the links at both -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V}

omit [DecidableEq V] in
/-- **Two plans one after the other; the second one knows the weights at every node of `U₁`**, the nodes that the first one visits.  In `GrowthPlan.seq` it knows only those at the node where the first one ends. -/
theorem doorCutsLeast_seq {Kn : (Sym2 V → ℝ) → Prop} {a b c : V} {U U₁ U₂ : Finset V} {C C₁ : (Sym2 V → ℝ) → ℝ} (h1 : GrowthPlan G B Kn a b U₁ C₁)
    (h2 : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => Kn w ∧ ∀ v ∈ U₁, ∀ e, v ∈ e → w e = ν e) b c U₂ fun w => C w - C₁ w) (hU : ∀ v ∈ U, v ∈ U₁ ∨ v ∈ U₂) :
    GrowthPlan G B Kn a c U C := by
  classical
  obtain ⟨W, w1, w2⟩ := h1
  choose T t1 t2 using h2
  obtain ⟨N, hN⟩ : ∃ N : (Sym2 V → ℝ) → Sym2 V → ℝ, ∀ w, N w = fun e => if ∃ v ∈ U₁, v ∈ e then w e else 0 := ⟨_, fun _ => rfl⟩
  refine ⟨fun w => (W w).dropLast ++ T (N w) w, ?_, fun w => ⟨(w2 w).1.glue (t2 _ w).1, fun v hv => ?_, fun hw => ?_⟩⟩
  · have pre : ∀ w, W w <+: (W w).dropLast ++ T (N w) w := fun w => by
      obtain ⟨A, T', h1, -, h3⟩ := looks_glue (w2 w).1.last (t2 (N w) w).1.head
      rw [h3]; nth_rw 1 [h1]; exact ⟨T', by simp⟩
    intro w w'
    rcases w1 w w' with h | ⟨q, E, h1, h2, h3, h4⟩
    · by_cases hall : ∀ v ∈ U₁, ∀ e, v ∈ e → w e = w' e
      · have hs : N w = N w' := by
          rw [hN, hN]; funext e
          split_ifs with he
          · obtain ⟨v, hv, he⟩ := he; exact hall v hv e he
          · rfl
        rcases t1 (N w) w w' with h' | ⟨q, E, h1, h2, ⟨x, hx, hxE⟩, h4⟩
        · left; simp only [← hs, h', h]
        · right
          refine ⟨(W w).dropLast ++ q, E, (List.prefix_append_right_inj _).2 h1, ?_, ⟨x, List.mem_append_right _ hx, hxE⟩, h4⟩
          simp only [← hs, ← h]; exact (List.prefix_append_right_inj _).2 h2
      · push Not at hall
        obtain ⟨v, hv, E, h2, h3⟩ := hall
        exact Or.inr ⟨W w, E, pre w, (h ▸ List.prefix_rfl : W w <+: W w').trans (pre w'), ⟨v, (w2 w).2.1 v hv, h2⟩, h3⟩
    · exact Or.inr ⟨q, E, h1.trans (pre w), h2.trans (pre w'), h3, h4⟩
  · rw [looks_glue_mem (w2 w).1.last (t2 _ w).1.head]
    exact (hU v hv).imp ((w2 w).2.1 v) ((t2 _ w).2.1 v)
  · rw [looks_glue_weight w (w2 w).1.last (t2 _ w).1.head]
    have e1 := (w2 w).2.2 hw
    have e2 := (t2 (N w) w).2.2 ⟨hw, fun v hv e he => by rw [hN]; exact (ite_eq_left ⟨v, hv, he⟩).symm⟩
    linarith

/-- **A part that is explored for `A` and crossed for `d`.**  The robot can not choose the port where the exploration ends, but then it knows the links at both ports. -/
structure DoorCutsLeastLook (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (A : (Sym2 V → ℝ) → ℝ) (d : ℝ) : Prop where
  cross : DoorCutsForceCross G lo hi S p q d
  go : ∀ B, S ⊆ B → ∀ a, ∃ b, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort p q a) (doorInnerPort p q b) S A

omit [DecidableEq V] in
theorem DoorCutsLeastLook.see {S : Finset V} {p q : V} {A : (Sym2 V → ℝ) → ℝ} {d : ℝ} (L : DoorCutsLeastLook G lo hi S p q A d) (sub : S ⊆ B) (x : Bool) {c : V} {U U' : Finset V} {C : (Sym2 V → ℝ) → ℝ}
    (H : ∀ b, ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ (a : Bool) (e : Sym2 V), doorInnerPort p q a ∈ e → w e = ν e) (doorInnerPort p q b) c U' fun w => C w - A w) (hU : ∀ v ∈ U, v ∈ S ∨ v ∈ U') :
    GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort p q x) c U C := by
  obtain ⟨b, P⟩ := L.go B sub x
  exact doorCutsLeast_seq P (fun ν => (H b ν).mono (fun w hw => ⟨hw.1, fun a e he => hw.2 _ (L.cross.port a) e he⟩) subset_rfl fun _ _ => le_rfl) hU

omit [DecidableEq V] in
/-- **What the exploration of a part gains**: `g` against every tour that does not fall apart in the part, and `(2 + 10^-10) H` less if it does. -/
theorem doorCutsLeast_look {S : Finset V} {p q : V} {H t d : ℝ} (h : DoorCutsForceGood G lo hi S p q H t) (C : DoorCutsForceCross G lo hi S p q d) :
    ∃ A g, DoorCutsLeastLook G lo hi S p q A d ∧ 0 ≤ g ∧ t ≤ 100000000000 * g ∧ ∀ w, GrowthOk G S lo hi w → A w + t ≤ 100000000000 * g ∧ ∀ μ, ClosedUse G S p q μ →
      (¬ (Even (closedDeg S μ p) ∧ ¬ ClosedJoin S p q μ) → A w + g ≤ 2 * closedCost S μ w) ∧ (Even (closedDeg S μ p) → A w + g ≤ 2 * closedCost S μ w + (2 + 1 / 10000000000) * H) := by
  obtain ⟨g, Q, F, R, P, t1, caps⟩ := h
  rcases le_total 0 Q with hQ | hQ
  · refine ⟨F, g, ⟨C, fun B hB a => ⟨!a, ?_⟩⟩, P.posg, t1, fun w hw => ⟨(caps w hw).1, fun μ U => ⟨fun n => ?_, fun e => ?_⟩⟩⟩
    · cases a
      exacts [P.thru B hB, P.back B hB]
    · rcases Nat.even_or_odd (closedDeg S μ p) with e | e
      · have := (P.even w hw μ U e (by by_contra J; exact n ⟨e, J⟩)).1; linarith
      · exact (P.odd w hw μ U e).1
    · have := (P.split w hw μ U e).1; linarith
  · refine ⟨R, g, ⟨C, fun B hB a => ⟨a, ?_⟩⟩, P.posg, t1, fun w hw => ⟨(caps w hw).2, fun μ U => ⟨fun n => ?_, fun e => ?_⟩⟩⟩
    · cases a
      exacts [P.loop B hB, P.pool B hB]
    · rcases Nat.even_or_odd (closedDeg S μ p) with e | e
      · exact (P.even w hw μ U e (by by_contra J; exact n ⟨e, J⟩)).2
      · have := (P.odd w hw μ U e).2; linarith
    · exact (P.split w hw μ U e).2

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A : ℕ → (Sym2 V → ℝ) → ℝ} {d : ℕ → ℝ} {m : ℕ → (Sym2 V → ℝ) → ℝ}

/-- **A row of such parts**; `m i w` is the least weight of a link of cut `i`, as in `DoorCutsForceRun`. -/
structure DoorCutsLeastRun (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A : ℕ → (Sym2 V → ℝ) → ℝ) (d : ℕ → ℝ) (m : ℕ → (Sym2 V → ℝ) → ℝ) : Prop where
  way : ∀ i ≤ N, DoorCutsLeastLook G lo hi (S i) (p i) (q i) (A i) (d i)
  pick : ∀ i < N, ∀ ν : Sym2 V → ℝ, ∃ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) ∧
    ∀ w : Sym2 V → ℝ, (∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) → w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) = ν s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b)) →
      w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) = m i w

omit [DecidableEq V] in
theorem DoorCutsLeastRun.rev (R : DoorCutsLeastRun G lo hi N S p q A d m) : DoorCutsLeastRun G lo hi N (fun j => S (N - j)) (fun j => p (N - j)) (fun j => q (N - j)) (fun j => A (N - j)) (fun j => d (N - j)) fun j => m (N - 1 - j) := by
  refine ⟨fun i _ => R.way (N - i) (Nat.sub_le _ _), fun i hi' ν => ?_⟩
  obtain ⟨a, b, ad, e⟩ := R.pick (N - 1 - i) (by omega) ν
  simp only [show N - i = N - 1 - i + 1 by omega, show N - (i + 1) = N - 1 - i by omega]
  refine ⟨b, a, ad.symm, fun w hw => ?_⟩
  rw [Sym2.eq_swap]
  exact e w fun a b hab => by rw [Sym2.eq_swap]; exact hw b a hab.symm

/-- **The walk to the last part**: the least link of each cut, each part explored once and crossed **once**. -/
theorem DoorCutsLeastRun.onward (R : DoorCutsLeastRun G lo hi N S p q A d m) (hB : growthNodes N S ⊆ B) : ∀ n i, i + n = N → ∀ x y, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (doorInnerPort (p N) (q N) y) ((Finset.Icc i N).biUnion S)
    fun w => ∑ j ∈ Finset.Ico i N, (m j w + A j w + d j) + (A N w + d N) := by
  intro n
  induction n with
  | zero =>
    rintro i rfl x y
    have sub := (growth_sub le_rfl S).trans hB
    exact (R.way i le_rfl).see sub x (U' := ∅) (fun b ν => ((R.way i le_rfl).cross.go B sub b y).mono (fun _ k => k.1) subset_rfl fun w _ => by simp) fun v hv => Or.inl (by simpa using hv)
  | succ n ih =>
    intro i hi' x y
    have iN : i < N := by omega
    have s0 := (growth_sub iN.le S).trans hB
    have s1 := (growth_sub (show i + 1 ≤ N from iN) S).trans hB
    refine (R.way i iN.le).see s0 x (U' := (Finset.Icc (i + 1) N).biUnion S) (fun c ν => ?_) fun v hv => growth_cover iN S hv
    obtain ⟨a, b, ad, e⟩ := R.pick i iN ν
    refine (((R.way i iN.le).cross.go B s0 c a).mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₁ => growth_cross ⟨ad, s0 ((R.way i iN.le).cross.port a), s1 ((R.way (i + 1) iN).cross.port b)⟩ fun ν₂ =>
      (ih (i + 1) (by omega) b y).mono (fun _ k => k.1.1.1) subset_rfl fun w hw => ?_) fun v hv => Or.inr hv
    have := e w fun a b _ => hw.1.1.2 a _ (Sym2.mem_mk_left _ _)
    rw [Finset.sum_eq_sum_Ico_succ_bot iN, this]
    linarith

/-- **The round trip**: twice the least link of each cut, each part explored once and crossed twice. -/
theorem DoorCutsLeastRun.turn (R : DoorCutsLeastRun G lo hi N S p q A d m) (hB : growthNodes N S ⊆ B) : ∀ n i, i + n = N → ∀ x y, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (doorInnerPort (p i) (q i) y) ((Finset.Icc i N).biUnion S)
    fun w => ∑ j ∈ Finset.Ico i N, (2 * m j w + A j w + 2 * d j) + (A N w + d N) := by
  intro n
  induction n with
  | zero =>
    rintro i rfl x y
    have sub := (growth_sub le_rfl S).trans hB
    exact (R.way i le_rfl).see sub x (U' := ∅) (fun b ν => ((R.way i le_rfl).cross.go B sub b y).mono (fun _ k => k.1) subset_rfl fun w _ => by simp) fun v hv => Or.inl (by simpa using hv)
  | succ n ih =>
    intro i hi' x y
    have iN : i < N := by omega
    have s0 := (growth_sub iN.le S).trans hB
    have s1 := (growth_sub (show i + 1 ≤ N from iN) S).trans hB
    refine (R.way i iN.le).see s0 x (U' := (Finset.Icc (i + 1) N).biUnion S) (fun c ν => ?_) fun v hv => growth_cover iN S hv
    obtain ⟨a, b, ad, e⟩ := R.pick i iN ν
    have l : BranchLink G B _ _ := ⟨ad, s0 ((R.way i iN.le).cross.port a), s1 ((R.way (i + 1) iN).cross.port b)⟩
    refine (((R.way i iN.le).cross.go B s0 c a).mono (fun _ k => k.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₁ => growth_cross l fun ν₂ =>
      ((ih (i + 1) (by omega) b b).mono (fun _ k => k.1.1.1) subset_rfl fun _ _ => le_rfl).seq (fun ν₃ => growth_cross l.symm fun ν₄ => ((R.way i iN.le).cross.go B s0 a y).mono (fun _ k => k.1.1.1.1.1) subset_rfl fun w hw => ?_) fun v hv => Or.inl hv) fun v hv => Or.inr hv
    have := e w fun a b _ => hw.1.1.1.1.2 a _ (Sym2.mem_mk_left _ _)
    rw [Finset.sum_eq_sum_Ico_succ_bot iN, Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) b), this]
    linarith

/-- The plans from the first part. -/
theorem DoorCutsLeastRun.half (R : DoorCutsLeastRun G lo hi N S p q A d m) (hB : growthNodes N S ⊆ B) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (fun w => ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + ∑ j ∈ Finset.range (N + 1), d j) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + 2 * ∑ j ∈ Finset.range (N + 1), d j := by
  have sub : growthNodes N S ⊆ (Finset.Icc 0 N).biUnion S := (growth_nodes_Icc N S).subset
  have hN := (R.way N le_rfl).cross.nonneg
  refine ⟨(R.onward hB N 0 (Nat.zero_add _) false false).mono (fun _ k => k) sub fun w _ => ?_, (R.turn hB N 0 (Nat.zero_add _) false false).mono (fun _ k => k) sub fun w _ => ?_⟩
  all_goals
    rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_succ (fun j => d j), Finset.sum_range_succ (fun j => A j w)]
  · linarith
  · rw [← Finset.mul_sum, ← Finset.mul_sum]; linarith

/-- **The plans of a row**, from both ends. -/
theorem DoorCutsLeastRun.plans (R : DoorCutsLeastRun G lo hi N S p q A d m) (hB : growthNodes N S ⊆ B) :
    (GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (fun w => ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + ∑ j ∈ Finset.range (N + 1), d j) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + 2 * ∑ j ∈ Finset.range (N + 1), d j) ∧
    GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) (fun w => ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + ∑ j ∈ Finset.range (N + 1), d j) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) fun w => 2 * ∑ j ∈ Finset.range N, m j w + ∑ j ∈ Finset.range (N + 1), A j w + 2 * ∑ j ∈ Finset.range (N + 1), d j := by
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

/-! ## What offline pays where a walk lets a part fall apart -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H d t : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ} {μ : Sym2 V → ℕ}

open Classical in
/-- What a tour saves in part `i` if it falls apart there. -/
noncomputable def doorCutsLeastLoss (S : ℕ → Finset V) (p q : ℕ → V) (H : ℕ → ℝ) (μ : Sym2 V → ℕ) (i : ℕ) : ℝ :=
  if Even (closedDeg (S i) μ (p i)) ∧ ¬ ClosedJoin (S i) (p i) (q i) μ then (2 + 1 / 10000000000) * H i else 0

/-- **A walk that lets a part fall apart pays for it**: it passes a cut beside the part three times, and that is at least `4 o` more, for at most two parts with bounds up to `o`. -/
theorem doorCutsLeast_odd (D : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (o0 : 0 < o) (r : ∀ i < N, o ≤ doorCutsLightLeast G p q i w) (odd : Odd (closedDeg (growthNodes N S) μ (p 0))) :
    ∑ i ∈ Finset.range (N + 1), doorCutsLeastLoss S p q H μ i + 2 * ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 2 * ∑ i ∈ Finset.range N, closedOver S μ w i + 2 / 10000000000 * (N * o) := by
  classical
  have E := D.frame
  obtain ⟨-, bad⟩ := D.whole (D.use.join_of_odd odd)
  set x : ℕ → ℝ := fun i => if 3 ≤ closedBetween μ (S i) (S (i + 1)) then (2 + 1 / 10000000000) * o else 0 with hx
  have x0 : ∀ i, 0 ≤ x i := fun i => by rw [hx]; dsimp only; split_ifs <;> positivity
  have po : ∀ i < N, Odd (closedBetween μ (S i) (S (i + 1))) := fun i hi' => Nat.not_even_iff_odd.1 fun e => Nat.not_even_iff_odd.2 odd ((D.parity hi').1 e)
  have two : ∀ {T : Finset V} {f : V → ℕ} {a b : V}, a ∈ T → b ∈ T → a ≠ b → f a ≠ 0 → f b ≠ 0 → 2 ≤ ∑ v ∈ T, f v := fun {T f a b} ha hb ne h1 h2 => by
    have : ∑ v ∈ {a, b}, f v ≤ ∑ v ∈ T, f v := Finset.sum_le_sum_of_subset (by intro v hv; rcases Finset.mem_insert.1 hv with rfl | hv; exacts [ha, Finset.mem_singleton.1 hv ▸ hb])
    rw [Finset.sum_pair ne] at this
    omega
  have one : ∀ i ≤ N, doorCutsLeastLoss S p q H μ i ≤ (if i < N then x i else 0) + if 0 < i then x (i - 1) else 0 := fun i hi' => by
    have nn : 0 ≤ (if i < N then x i else 0) + if 0 < i then x (i - 1) else 0 := add_nonneg (by split_ifs; exacts [x0 _, le_rfl]) (by split_ifs; exacts [x0 _, le_rfl])
    unfold doorCutsLeastLoss
    by_cases c : Even (closedDeg (S i) μ (p i)) ∧ ¬ ClosedJoin (S i) (p i) (q i) μ
    swap
    · rw [ite_eq_right c]; exact nn
    have ne : p i ≠ q i := fun e => c.2 fun U _ _ h => e ▸ h
    have i0 : i ≠ 0 := fun e => ne (e ▸ E.first)
    have iN : i ≠ N := fun e => ne (e ▸ E.last)
    rw [ite_eq_left c, ite_eq_left (show i < N by omega), ite_eq_left (show 0 < i by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have jN : j + 1 < N := by omega
    have hH := (E.heavy (j + 1) jN).1
    obtain ⟨m1, m2⟩ := D.mem (j + 1) jN.le
    have b := bad j jN
    unfold ClosedBad at b
    have big : 3 ≤ closedBetween μ (S j) (S (j + 1)) ∨ 3 ≤ closedBetween μ (S (j + 1)) (S (j + 1 + 1)) := by
      by_contra n
      rw [not_or, not_le, not_le] at n
      refine b ⟨ne, ?_, ?_, c.2⟩
      · by_contra z
        rw [not_or] at z
        have : closedBetween μ (S j) (S (j + 1)) = ∑ y ∈ S (j + 1), closedInn S μ j y := Finset.sum_comm
        have := two (f := closedInn S μ j) m1 m2 ne z.1 z.2
        obtain ⟨u, hu⟩ := po j (by omega)
        omega
      · by_contra z
        rw [not_or] at z
        have : closedBetween μ (S (j + 1)) (S (j + 1 + 1)) = ∑ y ∈ S (j + 1), closedOut S μ (j + 1) y := rfl
        have := two (f := closedOut S μ (j + 1)) m1 m2 ne z.1 z.2
        obtain ⟨u, hu⟩ := po (j + 1) jN
        omega
    have h1 := x0 j
    have h2 := x0 (j + 1)
    rw [Nat.add_sub_cancel]
    rcases big with big | big
    · have : x j = (2 + 1 / 10000000000) * o := ite_eq_left big
      linarith
    · have : x (j + 1) = (2 + 1 / 10000000000) * o := ite_eq_left big
      linarith
  have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (N + 1)) => one i (by have := Finset.mem_range.1 hi'; omega)
  have e1 : ∑ i ∈ Finset.range (N + 1), (if i < N then x i else 0) = ∑ i ∈ Finset.range N, x i := by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl N), add_zero]
    exact Finset.sum_congr rfl fun i hi' => ite_eq_left (Finset.mem_range.1 hi')
  have e2 : ∑ i ∈ Finset.range (N + 1), (if 0 < i then x (i - 1) else 0) = ∑ i ∈ Finset.range N, x i := by
    rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [Finset.sum_add_distrib, e1, e2] at s1
  have cut : ∀ i ∈ Finset.range N, 2 * x i + 2 * doorCutsLightLeast G p q i w ≤ 2 * closedOver S μ w i + 2 / 10000000000 * o := fun i hi' => by
    have hi' := Finset.mem_range.1 hi'
    have r1 := r i hi'
    have ov := doorCutsLight_over (w := w) D hi'
    by_cases c : 3 ≤ closedBetween μ (S i) (S (i + 1))
    · have : x i = (2 + 1 / 10000000000) * o := ite_eq_left c
      have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ closedBetween μ (S i) (S (i + 1)) by exact_mod_cast c) (o0.le.trans r1)
      linarith
    · have : x i = 0 := ite_eq_right c
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ closedBetween μ (S i) (S (i + 1)) by exact_mod_cast (po i hi').pos) (o0.le.trans r1)
      linarith
  have s2 := Finset.sum_le_sum cut
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s2
  linarith

/-! ## A row is a part if crossings and bounds together weigh less than its cuts -/

/-- **What such a row needs to be a part with the room `t'`**: `N` cuts from `o` on, the next cut `H'`; `d` is the sum of the prices for crossing its parts, `h` the sum of their bounds, `T` the room that they leave.  `m` is what the row adds to the gain of its parts. -/
def DoorCutsLeastPays (N : ℕ) (o H' d h T t' : ℝ) : Prop :=
  ∃ m : ℝ, 0 ≤ m ∧ d + m + 2 / 10000000000 * (N * o) ≤ N * o ∧ 3 * d + 2 * m + 2 / 10000000000 * (N * o) + (2 + 1 / 10000000000) * h ≤ 3 * (N * o) ∧ 2 * d + m + (2 + 1 / 10000000000) * h ≤ 2 * (N * o) ∧
    3 * d + 2 * m + 2 / 10000000000 * (N * o) + (2 + 1 / 10000000000) * h + 61 / 10 * o ≤ 3 * (N * o) + 2 * H' ∧ 2 * d + m + (2 + 1 / 10000000000) * h + 61 / 10 * o ≤ 2 * (N * o) + 2 * H' ∧
    t' + 5 * (N * o) + 4 * d + m + 2 / 10000000000 * (N * o) ≤ 100000000000 * m + T

/-- **A row whose parts can be crossed cheaply is a part**, for cuts of any kinds.  Each part is explored once and crossed once for each passage; the bounds `H i` count only against closed tours. -/
theorem doorCutsLeast_row {t' : ℝ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (up : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorCutsForceGood G lo hi (S i) (p i) (q i) (H i) (t i)) (C : ∀ i ≤ N, DoorCutsForceCross G lo hi (S i) (p i) (q i) (d i)) (H0 : ∀ i ≤ N, 0 ≤ H i) (t0 : 0 ≤ t')
    (pays : DoorCutsLeastPays N o H' (∑ i ∈ Finset.range (N + 1), d i) (∑ i ∈ Finset.range (N + 1), H i) (∑ i ∈ Finset.range (N + 1), t i) t') :
    ∃ g Q F R, DoorCutsBareCosts G lo hi (growthNodes N S) (p 0) (p N) H' t' g Q F R := by
  obtain ⟨m, m0, c1, c2, c3, c4, c5, c6⟩ := pays
  have o0 : 0 < o := E.pos 0 E.some
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(C i hi').memp, (C i hi').memq⟩
  have HH : 0 ≤ H' := by have := E.cap 0 E.some; linarith
  have key := fun i (hi' : i ≤ N) => doorCutsLeast_look (P i hi') (C i hi')
  choose! A g Y g0 t1 off using key
  have R : DoorCutsLeastRun G lo hi N S p q A d (doorCutsLightLeast G p q) := ⟨Y, fun i hi' => doorCutsLight_least_pick (doorCutsLight_some (E.cut i hi'))⟩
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
  have walk : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Odd (closedDeg (growthNodes N S) μ (p 0)) →
      ∑ i ∈ Finset.range (N + 1), A i w + ∑ i ∈ Finset.range (N + 1), g i + 2 * ∑ i ∈ Finset.range N, doorCutsLightLeast G p q i w ≤ 2 * closedCost (growthNodes N S) μ w + 2 / 10000000000 * (N * o) := fun w hw μ U e => by
    have D : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, mem, U⟩
    have a := doorCutsLeast_odd (w := w) D o0 (fun i hi' => (doorCutsForce_range E up mem hw hi').1) e
    have b : ∑ i ∈ Finset.range (N + 1), (A i w + g i - doorCutsLeastLoss S p q H μ i) ≤ ∑ i ∈ Finset.range (N + 1), 2 * closedCost (S i) μ w := Finset.sum_le_sum fun i hi' => by
      have O := (off i (le hi') w (port_row_sub (le hi') hw)).2 μ (D.part (le hi'))
      unfold doorCutsLeastLoss
      split_ifs with c
      · linarith [O.2 c.1]
      · linarith [O.1 c]
    rw [D.weight w]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at b
    linarith
  have tour : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → _ := fun w hw μ U =>
    (doorCutsForce_offline E up mem hw U (L := fun i => A i w + g i - (2 + 1 / 10000000000) * H i) fun i hi' U' => by
      have O := (off i hi' w (port_row_sub hi' hw)).2 μ U'
      have := H0 i hi'
      by_cases c : Even (closedDeg (S i) μ (p i)) ∧ ¬ ClosedJoin (S i) (p i) (q i) μ
      · linarith [O.2 c.1]
      · linarith [O.1 c]).2
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at tour
  have aQ : |2 * ∑ i ∈ Finset.range (N + 1), d i + m + 2 / 10000000000 * (N * o)| = 2 * ∑ i ∈ Finset.range (N + 1), d i + m + 2 / 10000000000 * (N * o) := abs_of_nonneg (by linarith)
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + m, 2 * ∑ i ∈ Finset.range (N + 1), d i + m + 2 / 10000000000 * (N * o),
    fun w => ∑ j ∈ Finset.range N, doorCutsLightLeast G p q j w + ∑ j ∈ Finset.range (N + 1), A j w + ∑ j ∈ Finset.range (N + 1), d j, fun w => 2 * ∑ j ∈ Finset.range N, doorCutsLightLeast G p q j w + ∑ j ∈ Finset.range (N + 1), A j w + 2 * ∑ j ∈ Finset.range (N + 1), d j,
    ⟨⟨growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (R.plans hB).1.1, fun B hB => (R.plans hB).2.1, fun B hB => (R.plans hB).1.2, fun B hB => (R.plans hB).2.2,
      fun w hw μ U e => ?_, fun w hw μ U e J => ?_, fun w hw μ U e => ?_, fun w hw => ?_, fun w hw => ?_⟩, ?_, fun w hw => ?_, fun w hw => ?_⟩⟩
  · have a := walk w hw μ U e
    have := most w hw
    constructor <;> linarith
  · obtain ⟨z, -, z0, a, b⟩ := tour w hw μ U e
    rw [z0 J] at a b
    constructor <;> linarith
  · obtain ⟨z, z1, -, a, b⟩ := tour w hw μ U e
    constructor <;> linarith
  · have := most w hw; linarith [caps w hw]
  · have := most w hw; linarith [caps w hw]
  · rw [aQ]; linarith
  · have := most w hw; rw [aQ]; linarith [caps w hw]
  · have := most w hw; rw [aQ]; linarith [caps w hw]

/-- **The same for a layout with names for the cuts**, in any order. -/
theorem doorCutsLeast_layout {Ord : ℕ → (ℕ → MissKind) → Prop} {t' : ℝ} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (P : ∀ i ≤ N, DoorCutsForceGood G lo hi (S i) (p i) (q i) (H i) (t i)) (C : ∀ i ≤ N, DoorCutsForceCross G lo hi (S i) (p i) (q i) (d i))
    (H0 : ∀ i ≤ N, 0 ≤ H i) (t0 : 0 ≤ t') (pays : DoorCutsLeastPays N o H' (∑ i ∈ Finset.range (N + 1), d i) (∑ i ∈ Finset.range (N + 1), H i) (∑ i ∈ Finset.range (N + 1), t i) t') : DoorCutsBareGood G lo hi (growthNodes N S) (p 0) (p N) H' t' := by
  obtain ⟨g, Q, F, R, Y⟩ := doorCutsLeast_row X.frame X.high P C H0 t0 pays
  have N0 := X.frame.some
  exact ⟨g, Q, F, R, Y, fun e => absurd e fun e => Finset.disjoint_left.1 (X.frame.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (C 0 (Nat.zero_le _)).memp (e ▸ (C N le_rfl).memp)⟩

end Offline

section Pays

variable {N : ℕ} {o H' d h T t' : ℝ}

/-- **One condition is enough**: from `2 · 10^8` cuts on, the crossings and the bounds together weigh at most `(1 - 10^-8) N o`.  The row leaves the room `80 o` for each cut, and that of its parts. -/
theorem doorCutsLeast_pays (o0 : 0 < o) (big : 2 * 10 ^ 8 ≤ N) (grow : 9 / 5 * o ≤ H') (d0 : 0 ≤ d) (h0 : 0 ≤ h) (c : d + h ≤ (1 - 1 / 100000000) * (N * o)) (ht : t' ≤ 80 * (N * o) + T) : DoorCutsLeastPays N o H' d h T t' := by
  have b : 200000000 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast big) o0.le
  exact ⟨1 / 1000000000 * (N * o), by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Short rows too**, from `3` cuts on, if they weigh at most half of the cuts. -/
theorem doorCutsLeast_pays_half (o0 : 0 < o) (N3 : 3 ≤ N) (grow : 9 / 5 * o ≤ H') (d0 : 0 ≤ d) (h0 : 0 ≤ h) (c : 2 * (d + h) ≤ N * o) (ht : t' ≤ 10000000000 * (N * o) + T) : DoorCutsLeastPays N o H' d h T t' := by
  have b : 3 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N3) o0.le
  exact ⟨1 / 8 * (N * o), by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem doorCutsLeast_few (o0 : 0 < o) (N1 : 1 ≤ N) (cap : 9 / 5 * o ≤ H') : 9 / 5 * o ≤ min H' (25 / 8 * (N * o)) := by
  have b : 1 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N1) o0.le
  exact le_min cap (by linarith)

/-- A row that pays for the bound `H'` pays for the bound `25/8 N o` too. -/
theorem doorCutsLeast_bare_few (o0 : 0 < o) (N1 : 1 ≤ N) (t0 : 0 ≤ t') (P : DoorCutsBarePays N o H' T t') : DoorCutsBarePays N o (min H' (25 / 8 * (N * o))) T 0 := by
  have b : 1 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N1) o0.le
  obtain ⟨m, m1, m2, m3, m4⟩ := P
  rcases min_choice H' (25 / 8 * (N * o)) with e | e <;> rw [e]
  exacts [⟨m, m1, m2, m3, by linarith⟩, ⟨m, m1, m2, by linarith, by linarith⟩]

theorem doorCutsLeast_light_few (o0 : 0 < o) (N1 : 1 ≤ N) (t0 : 0 ≤ t') (P : DoorCutsLightPays N o H' d t') : DoorCutsLightPays N o (min H' (25 / 8 * (N * o))) d 0 := by
  have b : 1 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N1) o0.le
  obtain ⟨m, m1, m2, m3, m4⟩ := P
  rcases min_choice H' (25 / 8 * (N * o)) with e | e <;> rw [e]
  exacts [⟨m, m1, m2, m3, by linarith⟩, ⟨m, m1, m2, by linarith, by linarith⟩]

theorem doorCutsLeast_force_few (o0 : 0 < o) (N1 : 1 ≤ N) (h0 : 0 ≤ h) (t0 : 0 ≤ t') (P : DoorCutsForcePays N o H' d h T t') : DoorCutsForcePays N o (min H' (25 / 8 * (N * o))) d h T 0 := by
  have b : 1 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N1) o0.le
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := P
  rcases min_choice H' (25 / 8 * (N * o)) with e | e <;> rw [e]
  exacts [⟨m, m1, m2, m3, m4, by linarith⟩, ⟨m, m1, m2, by linarith, by linarith, by linarith⟩]

theorem doorCutsLeast_pays_few (o0 : 0 < o) (N1 : 1 ≤ N) (t0 : 0 ≤ t') (P : DoorCutsLeastPays N o H' d h T t') : DoorCutsLeastPays N o (min H' (25 / 8 * (N * o))) d h T 0 := by
  have b : 1 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N1) o0.le
  obtain ⟨m, m1, m2, m3, m4, m5, m6, m7⟩ := P
  rcases min_choice H' (25 / 8 * (N * o)) with e | e <;> rw [e]
  exacts [⟨m, m1, m2, m3, m4, m5, m6, by linarith⟩, ⟨m, m1, m2, m3, m4, by linarith, by linarith, by linarith⟩]

end Pays

/-! ## Nested rows, and their least bounds -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H t : ℝ}

/-- **Nested rows** with the room that they leave: those of `EstimatesDoorCutsForce` (`old`), the older sorts of rows over parts of this file (`many`, `row`), and rows that pay by `DoorCutsLeastPays` (`look`). -/
inductive DoorCutsLeastNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → Prop
  | old {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsForceNest G lo hi S p q H t) : DoorCutsLeastNest G lo hi S p q H t
  | flip {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsLeastNest G lo hi S p q H t) : DoorCutsLeastNest G lo hi S q p H t
  | many {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} {t : ℕ → ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (ord : DoorCutsManyOrder M k) (grow : 19 / 10 * o ≤ H') (t0 : ∀ i, 0 ≤ t i)
      (h : ∀ i, i ≤ M + 1 → DoorCutsLeastNest G lo hi (S i) (p i) (q i) (9 / 10 * o) (t i)) : DoorCutsLeastNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' 0
  | row {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' t' : ℝ} {t : ℕ → ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (M1 : 1 ≤ M) (t0 : 0 ≤ t') (pays : DoorCutsBarePays (M + 1) o H' (∑ i ∈ Finset.range (M + 1 + 1), t i) t')
      (h : ∀ i, i ≤ M + 1 → DoorCutsLeastNest G lo hi (S i) (p i) (q i) (H i) (t i)) : DoorCutsLeastNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' t'
  | look {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H d t : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' t' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (H0 : ∀ i, i ≤ N → 0 ≤ H i) (t0 : 0 ≤ t')
      (pays : DoorCutsLeastPays N o H' (∑ i ∈ Finset.range (N + 1), d i) (∑ i ∈ Finset.range (N + 1), H i) (∑ i ∈ Finset.range (N + 1), t i) t')
      (h : ∀ i, i ≤ N → DoorCutsLeastNest G lo hi (S i) (p i) (q i) (H i) (t i)) (C : ∀ i, i ≤ N → DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) : DoorCutsLeastNest G lo hi (growthNodes N S) (p 0) (p N) H' t'

/-- **Nested rows of any depth are parts**, and leave the room that is stated. -/
theorem doorCutsLeast_nest (h : DoorCutsLeastNest G lo hi S p q H t) : DoorCutsBareGood G lo hi S p q H t := by
  induction h with
  | old h => exact doorCutsForce_nest h
  | flip _ ih => exact ih.flip
  | many X ord grow t0 _ ih => exact doorCutsBare_of_any (doorCutsMany_layout X ord grow fun i hi' => (ih i hi').any (t0 i))
  | row X M1 t0 pays _ ih => exact doorCutsBare_layout X (by omega) ih t0 pays
  | look X H0 t0 pays _ C ih => exact doorCutsLeast_layout X (fun i hi' => doorCutsForce_of_bare (ih i hi')) (fun i hi' => (C i hi').cross) H0 t0 pays

/-- **Each of them has a price, and a price for crossing that is no greater.** -/
theorem DoorCutsLeastNest.price (h : DoorCutsLeastNest G lo hi S p q H t) : ∃ s d, d ≤ s ∧ DoorCutsLightSpan G lo hi S p q s ∧ DoorCutsForceSpan G lo hi S p q d := by
  have key : ∃ s, DoorCutsLightSpan G lo hi S p q s := by
    induction h with
    | old h => obtain ⟨s, -, -, P, -⟩ := h.price; exact ⟨s, P⟩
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

theorem DoorCutsLeastNest.mem (h : DoorCutsLeastNest G lo hi S p q H t) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, P, -⟩ := doorCutsLeast_nest h
  exact ⟨P.costs.memp, P.costs.memq⟩

/-- A copy inside another graph with the same links and intervals. -/
theorem DoorCutsLeastNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorCutsLeastNest G lo hi S p q H t) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsLeastNest G' lo' hi' (S.map f) (f p) (f q) H t := by
  induction h with
  | old h => exact fun hf => .old (h.copy f hf)
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @many M S p q H o k H' t X ord grow t0 h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsLeastNest.many (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ ord grow t0
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
  | @row M S p q H o k H' t' t X M1 t0 pays h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsLeastNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ M1 t0 pays
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
  | @look N S p q H d t o k H' t' X H0 t0 pays h C ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsLeastNest.look (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ H0 t0 pays
      (fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)) fun i hi => (C i hi).copy f fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

/-- **Instances**: if the whole graph is such a nested row from `s` to `t`, then `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorCutsLeast_ratio {I : Instance} (h : DoorCutsLeastNest I.known.G I.known.lo I.known.hi Finset.univ I.known.s I.known.t H t) (t0 : 0 ≤ t) : ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
  obtain ⟨T, hT⟩ := doorForced_plan_good ((doorCutsLeast_nest h).less t0).inner
  have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCutsLeast_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ H t : ℝ, 0 ≤ t ∧ DoorCutsLeastNest I.known.G I.known.lo I.known.hi Finset.univ I.known.s I.known.t H t) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨H, t, t0, h1⟩, h2⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h2.trans (doorCutsLeast_ratio h1 t0)

section Layout

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H H₂ h t d : ℕ → ℝ} {o H' H₂' : ℝ} {k : ℕ → MissKind} {Ord : ℕ → (ℕ → MissKind) → Prop}

omit [DecidableEq V] in
/-- **The bounds are labels**: a layout stays one with any other bounds up to `o`, and any next cut from `9/5 o` on. -/
theorem doorCutsLeast_relabel (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (l : ∀ i ≤ N, H₂ i ≤ o) (cap : 9 / 5 * o ≤ H₂') : DoorPairsLayout Ord G lo hi N S p q H₂ o k H₂' :=
  have E := X.frame
  ⟨⟨E.some, E.first, E.last, E.pos, E.cut, E.low, E.apart, E.only, fun i hi' => ⟨l i hi'.le, l (i + 1) hi'⟩, fun _ _ => cap⟩, X.high, X.two, X.order⟩

omit [DecidableEq V] in
theorem doorCutsLeast_heavy (X : DoorPairsLayout Ord G lo hi N S p q H o k H') : ∀ i ≤ N, H i ≤ o := fun i hi' => by
  rcases Nat.lt_or_ge i N with c | c
  · exact (X.frame.heavy i c).1
  · have := X.frame.some
    have := (X.frame.heavy (N - 1) (by omega)).2
    rwa [show N - 1 + 1 = i by omega] at this

/-- **A row has a price for crossing** of `5/2 o` or more for each cut. -/
theorem doorCutsLeast_own (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (P : ∀ i ≤ N, ∃ d, DoorCutsForceSpan G lo hi (S i) (p i) (q i) d) : ∃ d, 5 / 2 * (N * o) ≤ d ∧ DoorCutsForceSpan G lo hi (growthNodes N S) (p 0) (p N) d := by
  choose! d P using P
  have some := fun i => (Classical.em (i < N)).elim (fun h => (doorCutsLight_some (X.frame.cut i h)).imp fun _ => Exists.imp fun _ a (_ : i < N) => a) fun h => ⟨false, false, fun a => absurd a h⟩
  choose b c adj using some
  refine ⟨_, ?_, .row X (fun i => Nat.casesOn i false c) b (fun i hi' => adj i hi') P⟩
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun i hi' => ?_)
  have := (P i (by have := Finset.mem_range.1 hi'; omega)).cross.nonneg
  split_ifs
  exacts [le_rfl, this]

/-- The step for a row in the proofs below. -/
theorem doorCutsLeast_step {Nest : ℝ → Prop} (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (P : ∀ i ≤ N, ∃ d, DoorCutsForceSpan G lo hi (S i) (p i) (q i) d)
    (nest : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k (min H' (25 / 8 * (N * o))) → (19 / 10 * o ≤ H' → 19 / 10 * o ≤ min H' (25 / 8 * (N * o))) → Nest (min H' (25 / 8 * (N * o)))) :
    ∃ h d, 0 ≤ h ∧ h ≤ H' ∧ Nest h ∧ DoorCutsForceSpan G lo hi (growthNodes N S) (p 0) (p N) d ∧ 4 * h ≤ 5 * d := by
  have E := X.frame
  have o0 : 0 < o := E.pos 0 E.some
  have c := doorCutsLeast_few o0 E.some (E.cap 0 E.some)
  have b : 1 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast E.some) o0.le
  obtain ⟨d, l, D⟩ := doorCutsLeast_own X P
  exact ⟨_, d, by linarith, min_le_left _ _, nest (doorCutsLeast_relabel X (doorCutsLeast_heavy X) c) (fun g => le_min g (by linarith)), D, by linarith [min_le_right H' (25 / 8 * (N * o))]⟩

end Layout

theorem doorCutsLeast_bound_heavy (h : DoorCutsHeavyNest G lo hi S p q H t) : ∃ h d, 0 ≤ h ∧ h ≤ H ∧ DoorCutsHeavyNest G lo hi S p q h t ∧ DoorCutsForceSpan G lo hi S p q d ∧ 4 * h ≤ 5 * d := by
  induction h with
  | node v hH => exact ⟨0, 0, le_rfl, hH, .node v le_rfl, .node v, by norm_num⟩
  | link hab l0 h h2 hH => exact ⟨_, _, l0.le.trans h, hH, .link hab l0 h h2 le_rfl, .link hab l0.le h, by linarith⟩
  | flip _ ih => obtain ⟨h, d, a, b, c, e, f⟩ := ih; exact ⟨h, d, a, b, .flip c, .flip e, f⟩
  | row X fits grow P _ =>
    exact doorCutsLeast_step X (fun i hi' => by obtain ⟨s, hs⟩ := doorCutsForce_price_heavy (P i hi'); exact (doorCutsForce_span_le hs).imp fun _ => And.right) fun X' g => .row X' fits (g grow) P

theorem doorCutsLeast_bound_bare (h : DoorCutsBareNest G lo hi S p q H t) : ∃ h d, 0 ≤ h ∧ h ≤ H ∧ DoorCutsBareNest G lo hi S p q h 0 ∧ DoorCutsForceSpan G lo hi S p q d ∧ 4 * h ≤ 5 * d := by
  have price : ∀ {S p q H t}, DoorCutsBareNest G lo hi S p q H t → ∃ d, DoorCutsForceSpan G lo hi S p q d := fun h => by
    obtain ⟨s, hs⟩ := doorCutsForce_price_bare h; exact (doorCutsForce_span_le hs).imp fun _ => And.right
  induction h with
  | node v hH => exact ⟨0, 0, le_rfl, hH, .node v le_rfl, .node v, by norm_num⟩
  | old h => obtain ⟨h, d, a, b, c, e, f⟩ := doorCutsLeast_bound_heavy h; exact ⟨h, d, a, b, .old c, e, f⟩
  | @link a b H t hab l0 h h2 t0 ht hH =>
    exact ⟨hi s(a, b) + 3 / 100000000000 * lo s(a, b), _, by linarith, by linarith, .link hab l0 h h2 le_rfl (by linarith) (by linarith), .link hab l0.le h, by linarith⟩
  | flip _ ih => obtain ⟨h, d, a, b, c, e, f⟩ := ih; exact ⟨h, d, a, b, .flip c, .flip e, f⟩
  | many X ord grow t0 P _ => exact doorCutsLeast_step (Nest := fun h => DoorCutsBareNest G lo hi _ _ _ h 0) X (fun i hi' => price (P i hi')) fun X' g => .many X' ord (g grow) t0 P
  | row X M1 t0 pays P _ => exact doorCutsLeast_step (Nest := fun h => DoorCutsBareNest G lo hi _ _ _ h 0) X (fun i hi' => price (P i hi')) fun X' _ => .row X' M1 le_rfl (doorCutsLeast_bare_few (X.frame.pos 0 X.frame.some) X.frame.some t0 pays) P

theorem doorCutsLeast_bound_light (h : DoorCutsLightNest G lo hi S p q H t) : ∃ h d, 0 ≤ h ∧ h ≤ H ∧ DoorCutsLightNest G lo hi S p q h 0 ∧ DoorCutsForceSpan G lo hi S p q d ∧ 4 * h ≤ 5 * d := by
  have price : ∀ {S p q H t}, DoorCutsLightNest G lo hi S p q H t → ∃ d, DoorCutsForceSpan G lo hi S p q d := fun h => by
    obtain ⟨s, hs⟩ := doorCutsForce_price_light h; exact (doorCutsForce_span_le hs).imp fun _ => And.right
  induction h with
  | old h => obtain ⟨h, d, a, b, c, e, f⟩ := doorCutsLeast_bound_bare h; exact ⟨h, d, a, b, .old c, e, f⟩
  | flip _ ih => obtain ⟨h, d, a, b, c, e, f⟩ := ih; exact ⟨h, d, a, b, .flip c, .flip e, f⟩
  | many X ord grow t0 P _ => exact doorCutsLeast_step (Nest := fun h => DoorCutsLightNest G lo hi _ _ _ h 0) X (fun i hi' => price (P i hi')) fun X' g => .many X' ord (g grow) t0 P
  | row X M1 t0 pays P _ => exact doorCutsLeast_step (Nest := fun h => DoorCutsLightNest G lo hi _ _ _ h 0) X (fun i hi' => price (P i hi')) fun X' _ => .row X' M1 le_rfl (doorCutsLeast_bare_few (X.frame.pos 0 X.frame.some) X.frame.some t0 pays) P
  | light X t0 pays P => exact doorCutsLeast_step (Nest := fun h => DoorCutsLightNest G lo hi _ _ _ h 0) X (fun i hi' => (doorCutsForce_span_le (P i hi')).imp fun _ => And.right) fun X' _ => .light X' le_rfl (doorCutsLeast_light_few (X.frame.pos 0 X.frame.some) X.frame.some t0 pays) P

theorem doorCutsLeast_bound_force (h : DoorCutsForceNest G lo hi S p q H t) : ∃ h d, 0 ≤ h ∧ h ≤ H ∧ DoorCutsForceNest G lo hi S p q h 0 ∧ DoorCutsForceSpan G lo hi S p q d ∧ 4 * h ≤ 5 * d := by
  have price : ∀ {S p q H t}, DoorCutsForceNest G lo hi S p q H t → ∃ d, DoorCutsForceSpan G lo hi S p q d := fun h => by
    obtain ⟨_, d, -, -, D⟩ := h.price; exact ⟨d, D⟩
  induction h with
  | old h => obtain ⟨h, d, a, b, c, e, f⟩ := doorCutsLeast_bound_light h; exact ⟨h, d, a, b, .old c, e, f⟩
  | flip _ ih => obtain ⟨h, d, a, b, c, e, f⟩ := ih; exact ⟨h, d, a, b, .flip c, .flip e, f⟩
  | many X ord grow t0 P _ => exact doorCutsLeast_step (Nest := fun h => DoorCutsForceNest G lo hi _ _ _ h 0) X (fun i hi' => price (P i hi')) fun X' g => .many X' ord (g grow) t0 P
  | row X M1 t0 pays P _ => exact doorCutsLeast_step (Nest := fun h => DoorCutsForceNest G lo hi _ _ _ h 0) X (fun i hi' => price (P i hi')) fun X' _ => .row X' M1 le_rfl (doorCutsLeast_bare_few (X.frame.pos 0 X.frame.some) X.frame.some t0 pays) P
  | look X H0 t0 pays P C _ =>
    exact doorCutsLeast_step (Nest := fun h => DoorCutsForceNest G lo hi _ _ _ h 0) X (fun i hi' => ⟨_, C i hi'⟩) fun X' _ => .look X' H0 le_rfl (doorCutsLeast_force_few (X.frame.pos 0 X.frame.some) X.frame.some
      (Finset.sum_nonneg fun i hi' => H0 i (by have := Finset.mem_range.1 hi'; omega)) t0 pays) P C

/-- **Every nested row has a small bound**: at most `5/4` times one of its own prices for crossing, and no greater than the bound that is given. -/
theorem doorCutsLeast_bound (h : DoorCutsLeastNest G lo hi S p q H t) : ∃ h d, 0 ≤ h ∧ h ≤ H ∧ DoorCutsLeastNest G lo hi S p q h 0 ∧ DoorCutsForceSpan G lo hi S p q d ∧ 4 * h ≤ 5 * d := by
  have price : ∀ {S p q H t}, DoorCutsLeastNest G lo hi S p q H t → ∃ d, DoorCutsForceSpan G lo hi S p q d := fun h => by
    obtain ⟨_, d, -, -, D⟩ := h.price; exact ⟨d, D⟩
  induction h with
  | old h => obtain ⟨h, d, a, b, c, e, f⟩ := doorCutsLeast_bound_force h; exact ⟨h, d, a, b, .old c, e, f⟩
  | flip _ ih => obtain ⟨h, d, a, b, c, e, f⟩ := ih; exact ⟨h, d, a, b, .flip c, .flip e, f⟩
  | many X ord grow t0 P _ => exact doorCutsLeast_step (Nest := fun h => DoorCutsLeastNest G lo hi _ _ _ h 0) X (fun i hi' => price (P i hi')) fun X' g => .many X' ord (g grow) t0 P
  | row X M1 t0 pays P _ => exact doorCutsLeast_step (Nest := fun h => DoorCutsLeastNest G lo hi _ _ _ h 0) X (fun i hi' => price (P i hi')) fun X' _ => .row X' M1 le_rfl (doorCutsLeast_bare_few (X.frame.pos 0 X.frame.some) X.frame.some t0 pays) P
  | look X H0 t0 pays P C _ => exact doorCutsLeast_step (Nest := fun h => DoorCutsLeastNest G lo hi _ _ _ h 0) X (fun i hi' => ⟨_, C i hi'⟩) fun X' _ => .look X' H0 le_rfl (doorCutsLeast_pays_few (X.frame.pos 0 X.frame.some) X.frame.some t0 pays) P C

/-- **The least admissible bound** of a part: the greatest lower bound of all `h ≥ 0` for which it is a nested row with some room `≥ 0`. -/
noncomputable def doorCutsLeastBound (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : ℝ := sInf {h | 0 ≤ h ∧ ∃ t, 0 ≤ t ∧ DoorCutsLeastNest G lo hi S p q h t}

/-- **The least price for crossing** a part, over all ways to read it as a nested row. -/
noncomputable def doorCutsLeastCross (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : ℝ := sInf {d | DoorCutsForceSpan G lo hi S p q d}

/-! ## What is left, for all admissible labels -/

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H t : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **Admissible labels** for the parts of a row whose cuts weigh `o` or more: bounds `h i` from `0` to `o` and rooms `t i ≥ 0` with which the parts are nested rows. -/
def DoorCutsLeastLabels (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) (h t : ℕ → ℝ) : Prop :=
  ∀ i ≤ N, 0 ≤ h i ∧ h i ≤ o ∧ 0 ≤ t i ∧ DoorCutsLeastNest G lo hi (S i) (p i) (q i) (h i) (t i)

/-- **What is left** of the rows of nested rows.  No bound and no room is given: `room`, `price` and `cross` hold for all admissible ones. -/
structure DoorCutsLeastLeft (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) : Prop where
  long : 5 * 10 ^ 8 < N
  room : ∀ h t : ℕ → ℝ, DoorCutsLeastLabels G lo hi N S p q o h t → ∑ i ∈ Finset.range (N + 1), t i < 120 * (N * o)
  price : ∀ s : ℕ → ℝ, (∀ i ≤ N, DoorCutsLightSpan G lo hi (S i) (p i) (q i) (s i)) → 1 / 5 * (N * o) < ∑ i ∈ Finset.range (N + 1), s i
  cross : ∀ h t d : ℕ → ℝ, DoorCutsLeastLabels G lo hi N S p q o h t → (∀ i ≤ N, DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) → (1 - 1 / 100000000) * (N * o) < ∑ i ∈ Finset.range (N + 1), d i + ∑ i ∈ Finset.range (N + 1), h i

/-- **A row over nested rows is a nested row again, or it is left** in the sense of `DoorCutsLeastLeft`, whatever bounds and rooms the parts were given. -/
theorem doorCutsLeast_left (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (N2 : 2 ≤ N) (grow : 19 / 10 * o ≤ H') (L : DoorCutsLeastLabels G lo hi N S p q o H t) :
    DoorCutsLeastNest G lo hi (growthNodes N S) (p 0) (p N) H' 0 ∨ DoorCutsLeastLeft G lo hi N S p q o := by
  have o0 : 0 < o := X.frame.pos 0 X.frame.some
  have cap := X.frame.cap 0 X.frame.some
  by_cases c : DoorCutsLeastNest G lo hi (growthNodes N S) (p 0) (p N) H' 0
  · exact Or.inl c
  refine Or.inr ?_
  have le : ∀ {i}, i ∈ Finset.range (N + 1) → i ≤ N := fun hi' => by have := Finset.mem_range.1 hi'; omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have bare : ∀ h t, DoorCutsLeastLabels G lo hi (M + 1) S p q o h t → ¬ DoorCutsBarePays (M + 1) o H' (∑ i ∈ Finset.range (M + 1 + 1), t i) 0 := fun h t L a =>
    c (.row (doorCutsLeast_relabel X (fun i hi' => (L i hi').2.1) cap) (by omega) le_rfl a fun i hi' => (L i hi').2.2.2)
  have T0 : ∀ h t, DoorCutsLeastLabels G lo hi (M + 1) S p q o h t → 0 ≤ ∑ i ∈ Finset.range (M + 1 + 1), t i := fun h t L => Finset.sum_nonneg fun i hi' => (L i (le hi')).2.2.1
  have long := (doorCutsBare_rest o0 (T0 H t L) grow (bare H t L)).1
  refine ⟨long, fun h t L => (doorCutsBare_rest o0 (T0 h t L) grow (bare h t L)).2, fun s hs => ?_, fun h t d L D => ?_⟩
  · by_contra n
    exact c (.old (.old (.light X le_rfl (doorCutsLight_pays o0 (by omega) cap (not_lt.1 n) (by positivity)) hs)))
  · by_contra n
    have No : 0 ≤ ((M + 1 : ℕ) : ℝ) * o := by positivity
    exact c (.look (doorCutsLeast_relabel X (fun i hi' => (L i hi').2.1) cap) (fun i hi' => (L i hi').1) le_rfl
      (doorCutsLeast_pays o0 (by omega) cap (Finset.sum_nonneg fun i hi' => (D i (le hi')).cross.nonneg) (Finset.sum_nonneg fun i hi' => (L i (le hi')).1) (not_lt.1 n) (by linarith [T0 h t L])) (fun i hi' => (L i hi').2.2.2) D)

/-- **It lies inside what was left before** (`doorCutsForce_left`), for all bounds and rooms with which the parts were given there. -/
theorem doorCutsLeast_left_old (R : DoorCutsLeastLeft G lo hi N S p q o) (o0 : 0 < o) (h : ∀ i ≤ N, 0 ≤ H i ∧ H i ≤ o ∧ 0 ≤ t i ∧ DoorCutsForceNest G lo hi (S i) (p i) (q i) (H i) (t i)) :
    5 * 10 ^ 8 < N ∧ ∑ i ∈ Finset.range (N + 1), t i < 120 * (N * o) ∧ (∀ s : ℕ → ℝ, (∀ i ≤ N, DoorCutsLightSpan G lo hi (S i) (p i) (q i) (s i)) → 1 / 5 * (N * o) < ∑ i ∈ Finset.range (N + 1), s i) ∧
      ∀ d : ℕ → ℝ, (∀ i ≤ N, DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) → N * o < 5 * ∑ i ∈ Finset.range (N + 1), d i ∨ N * o < 10 * ∑ i ∈ Finset.range (N + 1), H i := by
  have L : DoorCutsLeastLabels G lo hi N S p q o H t := fun i hi' => ⟨(h i hi').1, (h i hi').2.1, (h i hi').2.2.1, .old (h i hi').2.2.2⟩
  refine ⟨R.long, R.room H t L, R.price, fun d D => ?_⟩
  have := R.cross H t d L D
  by_contra n
  rw [not_or, not_lt, not_lt] at n
  have : 0 ≤ (N : ℝ) * o := by positivity
  linarith [n.1, n.2]

/-- **Labels with small bounds exist**, whatever labels are given: no greater than those, and at most `5/4` times prices for crossing the same parts. -/
theorem doorCutsLeast_labels (L : DoorCutsLeastLabels G lo hi N S p q o H t) : ∃ h d : ℕ → ℝ, DoorCutsLeastLabels G lo hi N S p q o h (fun _ => 0) ∧ (∀ i ≤ N, h i ≤ H i) ∧ (∀ i ≤ N, DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) ∧ ∀ i ≤ N, 4 * h i ≤ 5 * d i := by
  have key := fun i (hi' : i ≤ N) => doorCutsLeast_bound (L i hi').2.2.2
  choose! h d a b c D e using key
  exact ⟨h, d, fun i hi' => ⟨a i hi', (b i hi').trans (L i hi').2.1, le_rfl, c i hi'⟩, b, D, e⟩

/-- **So what is left is a condition on the crossings alone**: with such labels the crossings weigh more than `11/25` of the cuts, whatever bounds were given. -/
theorem DoorCutsLeastLeft.crossings (R : DoorCutsLeastLeft G lo hi N S p q o) (o0 : 0 < o) {h t d : ℕ → ℝ} (L : DoorCutsLeastLabels G lo hi N S p q o h t) (D : ∀ i ≤ N, DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) (l : ∀ i ≤ N, 4 * h i ≤ 5 * d i) :
    11 / 25 * (N * o) < ∑ i ∈ Finset.range (N + 1), d i := by
  have := R.cross h t d L D
  have s := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (N + 1)) => l i (by have := Finset.mem_range.1 hi'; omega)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at s
  have : 0 < (N : ℝ) * o := mul_pos (by exact_mod_cast (by have := R.long; omega : 0 < N)) o0
  linarith

/-- Labels and crossings come as close to the least ones as one likes. -/
theorem doorCutsLeast_near (L : DoorCutsLeastLabels G lo hi N S p q o H t) {c : ℝ} (l : ∑ i ∈ Finset.range (N + 1), (doorCutsLeastCross G lo hi (S i) (p i) (q i) + doorCutsLeastBound G lo hi (S i) (p i) (q i)) < c) :
    ∃ h t d : ℕ → ℝ, DoorCutsLeastLabels G lo hi N S p q o h t ∧ (∀ i ≤ N, DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) ∧ ∑ i ∈ Finset.range (N + 1), d i + ∑ i ∈ Finset.range (N + 1), h i < c := by
  obtain ⟨e, e0, he⟩ : ∃ e : ℝ, 0 < e ∧ 2 * ((N + 1 : ℕ) * e) < c - ∑ i ∈ Finset.range (N + 1), (doorCutsLeastCross G lo hi (S i) (p i) (q i) + doorCutsLeastBound G lo hi (S i) (p i) (q i)) := by
    have n0 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    refine ⟨(c - ∑ i ∈ Finset.range (N + 1), (doorCutsLeastCross G lo hi (S i) (p i) (q i) + doorCutsLeastBound G lo hi (S i) (p i) (q i))) / (4 * (N + 1 : ℕ)), div_pos (by linarith) (by linarith), ?_⟩
    rw [show ∀ x : ℝ, 2 * ((N + 1 : ℕ) * (x / (4 * (N + 1 : ℕ)))) = x / 2 from fun x => by field_simp; ring]
    linarith
  have b : ∀ i ≤ N, ∃ h t, 0 ≤ h ∧ h ≤ o ∧ 0 ≤ t ∧ DoorCutsLeastNest G lo hi (S i) (p i) (q i) h t ∧ h < doorCutsLeastBound G lo hi (S i) (p i) (q i) + e := fun i hi' => by
    obtain ⟨a1, a2, a3, a4⟩ := L i hi'
    by_cases n : H i < doorCutsLeastBound G lo hi (S i) (p i) (q i) + e
    · exact ⟨_, _, a1, a2, a3, a4, n⟩
    · obtain ⟨h, ⟨h0, t, t0, P⟩, l⟩ := exists_lt_of_csInf_lt (s := {h | 0 ≤ h ∧ ∃ t, 0 ≤ t ∧ DoorCutsLeastNest G lo hi (S i) (p i) (q i) h t}) ⟨H i, a1, t i, a3, a4⟩ (show _ < doorCutsLeastBound G lo hi (S i) (p i) (q i) + e from lt_add_of_pos_right _ e0)
      exact ⟨h, t, h0, by linarith, t0, P, l⟩
  have x : ∀ i ≤ N, ∃ d, DoorCutsForceSpan G lo hi (S i) (p i) (q i) d ∧ d < doorCutsLeastCross G lo hi (S i) (p i) (q i) + e := fun i hi' => by
    obtain ⟨_, d, -, -, D⟩ := (L i hi').2.2.2.price
    obtain ⟨d, D, l⟩ := exists_lt_of_csInf_lt (s := {d | DoorCutsForceSpan G lo hi (S i) (p i) (q i) d}) ⟨d, D⟩ (show _ < doorCutsLeastCross G lo hi (S i) (p i) (q i) + e from lt_add_of_pos_right _ e0)
    exact ⟨d, D, l⟩
  choose! h t h0 h1 t0 P hl using b
  choose! d D dl using x
  refine ⟨h, t, d, fun i hi' => ⟨h0 i hi', h1 i hi', t0 i hi', P i hi'⟩, D, ?_⟩
  have s := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (N + 1)) => (by
    have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
    linarith [hl i hi', dl i hi'] : d i + h i ≤ doorCutsLeastCross G lo hi (S i) (p i) (q i) + doorCutsLeastBound G lo hi (S i) (p i) (q i) + 2 * e)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
  linarith

/-- **One number of the graph decides**: a row of `2 · 10^8` cuts or more is a nested row if the least crossings and the least bounds of its parts together weigh less than `(1 - 10^-8) N o`. -/
theorem doorCutsLeast_by_least (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (big : 2 * 10 ^ 8 ≤ N) (L : DoorCutsLeastLabels G lo hi N S p q o H t)
    (l : ∑ i ∈ Finset.range (N + 1), (doorCutsLeastCross G lo hi (S i) (p i) (q i) + doorCutsLeastBound G lo hi (S i) (p i) (q i)) < (1 - 1 / 100000000) * (N * o)) : DoorCutsLeastNest G lo hi (growthNodes N S) (p 0) (p N) H' 0 := by
  have o0 : 0 < o := X.frame.pos 0 X.frame.some
  have cap := X.frame.cap 0 X.frame.some
  have le : ∀ {i}, i ∈ Finset.range (N + 1) → i ≤ N := fun hi' => by have := Finset.mem_range.1 hi'; omega
  obtain ⟨h, t, d, L, D, l⟩ := doorCutsLeast_near L l
  have No : 0 ≤ (N : ℝ) * o := by positivity
  have T0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), t i := Finset.sum_nonneg fun i hi' => (L i (le hi')).2.2.1
  exact .look (doorCutsLeast_relabel X (fun i hi' => (L i hi').2.1) cap) (fun i hi' => (L i hi').1) le_rfl
    (doorCutsLeast_pays o0 big cap (Finset.sum_nonneg fun i hi' => (D i (le hi')).cross.nonneg) (Finset.sum_nonneg fun i hi' => (L i (le hi')).1) l.le (by linarith)) (fun i hi' => (L i hi').2.2.2) D

/-- **What is left, with the least admissible bounds.** -/
theorem DoorCutsLeastLeft.least (R : DoorCutsLeastLeft G lo hi N S p q o) (L : DoorCutsLeastLabels G lo hi N S p q o H t) :
    (1 - 1 / 100000000) * (N * o) ≤ ∑ i ∈ Finset.range (N + 1), (doorCutsLeastCross G lo hi (S i) (p i) (q i) + doorCutsLeastBound G lo hi (S i) (p i) (q i)) := by
  by_contra n
  obtain ⟨h, t, d, L, D, l⟩ := doorCutsLeast_near L (not_le.1 n)
  exact absurd (R.cross h t d L D) (not_lt.2 l.le)

end Nest

/-! ## The layers of a row can be read from the graph -/

section Unique

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ}

/-- **A row of full cuts with links `[o, 2 o]`** whose parts hold together by links of weight at most `9/10 o`. -/
structure DoorCutsLeastFull (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) : Prop where
  pos : 0 < o
  some : 2 ≤ N
  first : S 0 = {p 0} ∧ p 0 = q 0
  last : S N = {p N} ∧ p N = q N
  mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i
  two : ∀ i, 0 < i → i < N → p i ≠ q i
  apart : ∀ i ≤ N, ∀ j ≤ N, ∀ v, v ∈ S i → v ∈ S j → i = j
  only : ∀ i ≤ N, ∀ j ≤ N, ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y → i = j ∨ ((j = i + 1 ∨ i = j + 1) ∧ (x = p i ∨ x = q i) ∧ (y = p j ∨ y = q j))
  full : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y ∧ lo s(x, y) ≤ o ∧ 2 * o ≤ hi s(x, y)
  light : ∀ i ≤ N, ∀ U ⊆ S i, U.Nonempty → U ≠ S i → ∃ x ∈ U, ∃ y ∈ S i, y ∉ U ∧ G.Adj x y ∧ lo s(x, y) ≤ 9 / 10 * o

theorem doorCutsLeast_nodes_rev : growthNodes N (fun j => S (N - j)) = growthNodes N S := by
  ext v
  rw [closed_nodes, closed_nodes]
  constructor
  · rintro ⟨i, _, hv⟩; exact ⟨N - i, Nat.sub_le _ _, hv⟩
  · rintro ⟨i, hi', hv⟩; exact ⟨N - i, Nat.sub_le _ _, by rwa [Nat.sub_sub_self hi']⟩

omit [DecidableEq V] in
theorem DoorCutsLeastFull.rev (A : DoorCutsLeastFull G lo hi N S p q o) : DoorCutsLeastFull G lo hi N (fun j => S (N - j)) (fun j => p (N - j)) (fun j => q (N - j)) o := by
  have s := A.some
  refine ⟨A.pos, s, by simpa using A.last, by simpa using A.first, fun i _ => A.mem _ (Nat.sub_le _ _), fun i h0 h1 => A.two _ (by omega) (by omega),
    fun i hi' j hj v h1 h2 => by have := A.apart _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) v h1 h2; omega, fun i hi' j hj x hx y hy h => ?_, fun i hi' x y hx hy => ?_, fun i _ => A.light _ (Nat.sub_le _ _)⟩
  · rcases A.only _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) x hx y hy h with e | ⟨e, a, b⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, a, b⟩
  · obtain ⟨a, b, c⟩ := A.full (N - (i + 1)) (by omega) y x hy (by rwa [show N - (i + 1) + 1 = N - i by omega])
    rw [Sym2.eq_swap] at b c
    exact ⟨a.symm, b, c⟩

/-- Such a row holds together by links of weight at most `o`. -/
theorem DoorCutsLeastFull.conn (A : DoorCutsLeastFull G lo hi N S p q o) (U : Finset V) (sub : U ⊆ growthNodes N S) (ne : U.Nonempty) (all : U ≠ growthNodes N S) : ∃ x ∈ U, ∃ y ∈ growthNodes N S, y ∉ U ∧ G.Adj x y ∧ lo s(x, y) ≤ o := by
  by_contra n
  have n : ∀ x ∈ U, ∀ y ∈ growthNodes N S, G.Adj x y → lo s(x, y) ≤ o → y ∈ U := fun x hx y hy h1 h2 => by
    by_contra c; exact n ⟨x, hx, y, hy, c, h1, h2⟩
  have o0 := A.pos
  have part : ∀ i ≤ N, ∀ v ∈ S i, v ∈ U → S i ⊆ U := fun i hi' v hv hU => by
    by_contra c
    obtain ⟨x, hx, y, hy, hn, h1, h2⟩ := A.light i hi' ((S i).filter (· ∈ U)) (Finset.filter_subset _ _) ⟨v, Finset.mem_filter.2 ⟨hv, hU⟩⟩ fun e => c fun u hu => by
      rw [← e] at hu; exact (Finset.mem_filter.1 hu).2
    exact hn (Finset.mem_filter.2 ⟨hy, n x (Finset.mem_filter.1 hx).2 y (growth_sub hi' S hy) h1 (by linarith)⟩)
  have port : ∀ i ≤ N, (p i ∈ U ↔ p 0 ∈ U) := fun i => by
    induction i with
    | zero => exact fun _ => Iff.rfl
    | succ i ih =>
      intro hi'
      rw [← ih (by omega)]
      obtain ⟨a, b, -⟩ := A.full i hi' _ _ (Or.inl rfl) (Or.inl rfl)
      exact ⟨fun h => n _ h _ (growth_sub (by omega) S (A.mem i (by omega)).1) a.symm (by rwa [Sym2.eq_swap]), fun h => n _ h _ (growth_sub hi' S (A.mem _ hi').1) a b⟩
  obtain ⟨v, hv⟩ := ne
  obtain ⟨i, hi', hi2⟩ := closed_nodes.1 (sub hv)
  have p0 := (port i hi').1 (part i hi' v hi2 hv (A.mem i hi').1)
  refine all (Finset.Subset.antisymm sub fun u hu => ?_)
  obtain ⟨j, hj, hu⟩ := closed_nodes.1 hu
  exact part j hj _ (A.mem j hj).1 ((port j hj).2 p0) hu

omit [DecidableEq V] in
/-- A copy inside another graph. -/
theorem DoorCutsLeastFull.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (A : DoorCutsLeastFull G lo hi N S p q o)
    (hf : ∀ x y, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y)) : DoorCutsLeastFull G' lo' hi' N (fun i => (S i).map f) (fun i => f (p i)) (fun i => f (q i)) o := by
  refine ⟨A.pos, A.some, ⟨by simp only [A.first.1, Finset.map_singleton], congrArg f A.first.2⟩, ⟨by simp only [A.last.1, Finset.map_singleton], congrArg f A.last.2⟩,
    fun i h => ⟨Finset.mem_map_of_mem f (A.mem i h).1, Finset.mem_map_of_mem f (A.mem i h).2⟩, fun i h0 h1 e => A.two i h0 h1 (f.injective e), fun i hi' j hj v h1 h2 => ?_, fun i hi' j hj x hx y hy h => ?_, fun i hi' x y hx hy => ?_, fun i hi' U hU ne all => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 h1
    exact A.apart i hi' j hj x hx ((Finset.mem_map' f).1 h2)
  · obtain ⟨x, hx1, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, hy1, rfl⟩ := Finset.mem_map.1 hy
    refine (A.only i hi' j hj x hx1 y hy1 ((hf x y).1.1 h)).imp id fun ⟨a, b, c⟩ => ⟨a, b.imp (congrArg f) (congrArg f), c.imp (congrArg f) (congrArg f)⟩
  · obtain ⟨x, hx1, rfl⟩ : ∃ x', (x' = p i ∨ x' = q i) ∧ x = f x' := hx.elim (fun h => ⟨_, Or.inl rfl, h⟩) fun h => ⟨_, Or.inr rfl, h⟩
    obtain ⟨y, hy1, rfl⟩ : ∃ y', (y' = p (i + 1) ∨ y' = q (i + 1)) ∧ y = f y' := hy.elim (fun h => ⟨_, Or.inl rfl, h⟩) fun h => ⟨_, Or.inr rfl, h⟩
    rw [(hf x y).1, (hf x y).2.1, (hf x y).2.2]
    exact A.full i hi' x y hx1 hy1
  · obtain ⟨v, hv⟩ := ne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 (hU hv)
    obtain ⟨x, hx, y, hy, hn, h1, h2⟩ := A.light i hi' ((S i).filter (f · ∈ U)) (Finset.filter_subset _ _) ⟨u, Finset.mem_filter.2 ⟨hu, hv⟩⟩ fun e => all (Finset.Subset.antisymm hU fun z hz => by
      obtain ⟨z, hz1, rfl⟩ := Finset.mem_map.1 hz
      rw [← e] at hz1; exact (Finset.mem_filter.1 hz1).2)
    exact ⟨f x, (Finset.mem_filter.1 hx).2, f y, Finset.mem_map_of_mem f hy, fun h => hn (Finset.mem_filter.2 ⟨hy, h⟩), (hf x y).1.2 h1, by rwa [(hf x y).2.1]⟩

/-- **The layers are unique**: any other layout of the same nodes from the same first to the same last node has the same parts, up to the names of the two ports, and all its cuts are full. -/
theorem DoorCutsLeastFull.unique (A : DoorCutsLeastFull G lo hi N S p q o) {N' : ℕ} {S' : ℕ → Finset V} {p' q' : ℕ → V} {H' : ℕ → ℝ} {o' H₁ : ℝ} {k : ℕ → MissKind} (Y : DoorPairsLayout DoorManyCutsAny G lo hi N' S' p' q' H' o' k H₁)
    (m : ∀ i ≤ N', p' i ∈ S' i ∧ q' i ∈ S' i) (e : growthNodes N' S' = growthNodes N S) (e0 : p' 0 = p 0) (eN : p' N' = p N) :
    N' = N ∧ o' ≤ o ∧ o ≤ fullCutsBand * o' ∧ (∀ i ≤ N, S' i = S i ∧ ((p' i = p i ∧ q' i = q i) ∨ (p' i = q i ∧ q' i = p i))) ∧ ∀ i < N, k i = .full := by
  have E := Y.frame
  have o0 := A.pos
  have oo : 0 < o' := E.pos 0 E.some
  have s2 := A.some
  have uniq : ∀ c ≤ N', ∀ d ≤ N', ∀ v, v ∈ S' c → v ∈ S' d → c = d := fun c hc d hd v h1 h2 => by
    by_contra n; exact Finset.disjoint_left.1 (E.apart c hc d hd n) h1 h2
  have adj : ∀ c ≤ N', ∀ d ≤ N', ∀ x ∈ S' c, ∀ y ∈ S' d, G.Adj x y → c = d ∨ ((d = c + 1 ∨ c = d + 1) ∧ (x = p' c ∨ x = q' c) ∧ (y = p' d ∨ y = q' d) ∧ o' ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o') := fun c hc d hd x hx y hy h => by
    rcases lt_trichotomy c d with l | l | l
    · obtain ⟨rfl, a, b⟩ := E.only c d l hd x hx y hy h
      exact Or.inr ⟨Or.inl rfl, a, b, E.low c hd x y a b h, Y.high c hd x y a b h⟩
    · exact Or.inl l
    · obtain ⟨rfl, a, b⟩ := E.only d c l hc y hy x hx h.symm
      rw [Sym2.eq_swap]
      exact Or.inr ⟨Or.inr rfl, b, a, E.low d hc y x a b h.symm, Y.high d hc y x a b h.symm⟩
  have place : ∀ i ≤ N, ∀ v ∈ S i, ∃ c ≤ N', v ∈ S' c := fun i hi' v hv => closed_nodes.1 (e ▸ growth_sub hi' S hv)
  have zero : p 0 ∈ S' 0 := e0 ▸ (m 0 (Nat.zero_le _)).1
  obtain ⟨w1, w2⟩ : o' ≤ o ∧ o ≤ fullCutsBand * o' := by
    obtain ⟨a, b, h⟩ := doorCutsLight_some (E.cut 0 E.some)
    have ha : doorInnerPort (p' 0) (q' 0) a = p 0 := by rw [← E.first, doorInner_port_self, e0]
    rw [ha] at h
    have hb : doorInnerPort (p' (0 + 1)) (q' (0 + 1)) b ∈ S' (0 + 1) := by
      cases b
      exacts [(m _ E.some).1, (m _ E.some).2]
    obtain ⟨j, hj, hy⟩ := closed_nodes.1 (e ▸ growth_sub E.some S' hb)
    rcases A.only 0 (Nat.zero_le _) j hj _ (A.mem 0 (Nat.zero_le _)).1 _ hy h with rfl | ⟨c, -, d⟩
    · rw [A.first.1, Finset.mem_singleton] at hy
      rw [hy] at h; exact absurd h (G.loopless.irrefl _)
    · obtain rfl : j = 0 + 1 := by omega
      obtain ⟨-, f1, f2⟩ := A.full 0 (by omega) _ _ (Or.inl rfl) d
      rcases adj 0 (Nat.zero_le _) _ E.some _ zero _ hb h with c | ⟨-, -, -, g1, g2⟩
      · omega
      · exact ⟨g1.trans f1, by linarith⟩
  have w3 : 9 / 10 * o < o' := by unfold fullCutsBand at w2; linarith
  have join : ∀ i ≤ N, ∀ c ≤ N', ∀ v ∈ S i, v ∈ S' c → S i ⊆ S' c := fun i hi' c hc v hv hv' => by
    by_contra n
    obtain ⟨x, hx, y, hy, hn, h1, h2⟩ := A.light i hi' ((S i).filter (· ∈ S' c)) (Finset.filter_subset _ _) ⟨v, Finset.mem_filter.2 ⟨hv, hv'⟩⟩ fun e => n fun u hu => by
      rw [← e] at hu; exact (Finset.mem_filter.1 hu).2
    obtain ⟨d, hd, hd'⟩ := place i hi' y hy
    rcases adj c hc d hd x (Finset.mem_filter.1 hx).2 y hd' h1 with rfl | ⟨-, -, -, l, -⟩
    · exact hn (Finset.mem_filter.2 ⟨hy, hd'⟩)
    · linarith
  -- the ports of a layer that is already placed
  have ports : ∀ i ≤ N, i ≤ N' → S i ⊆ S' i → (0 < i → S (i - 1) ⊆ S' (i - 1)) → (0 < i → i < N) → (p' i = p i ∧ q' i = q i) ∨ (p' i = q i ∧ q' i = p i) := fun i hi' hi2 s1 s0 inner => by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inl ⟨e0, by rw [← E.first, e0, A.first.2]⟩
    · have one : ∀ x, (x = p i ∨ x = q i) → x = p' i ∨ x = q' i := fun x hx => by
        have h := (A.full (i - 1) (by omega) (p (i - 1)) x (Or.inl rfl) (by rwa [show i - 1 + 1 = i by omega])).1
        have hx' : x ∈ S i := hx.elim (fun h => h ▸ (A.mem i hi').1) fun h => h ▸ (A.mem i hi').2
        rcases adj (i - 1) (by omega) i hi2 _ (s0 i0 (A.mem (i - 1) (by omega)).1) x (s1 hx') h with c | ⟨-, -, d, -⟩
        · omega
        · exact d
      have ne := A.two i i0 (inner i0)
      rcases one _ (Or.inl rfl) with a | a <;> rcases one _ (Or.inr rfl) with b | b
      · exact absurd (a.trans b.symm) ne
      · exact Or.inl ⟨a.symm, b.symm⟩
      · exact Or.inr ⟨b.symm, a.symm⟩
      · exact absurd (a.trans b.symm) ne
  have main : ∀ n ≤ N, ∀ i ≤ n, i ≤ N' ∧ S i ⊆ S' i := fun n => by
    induction n with
    | zero =>
      intro _ i hi'
      obtain rfl : i = 0 := by omega
      exact ⟨Nat.zero_le _, by rw [A.first.1]; exact Finset.singleton_subset_iff.2 zero⟩
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      suffices h : n + 1 ≤ N' ∧ S (n + 1) ⊆ S' (n + 1) from fun i hi' => by
        rcases Nat.lt_or_ge i (n + 1) with c | c
        · exact ih i (by omega)
        · obtain rfl : i = n + 1 := by omega
          exact h
      obtain ⟨c, hc, h1⟩ := place (n + 1) hn _ (A.mem _ hn).1
      have T := join (n + 1) hn c hc _ (A.mem _ hn).1 h1
      by_cases cn : c = n + 1
      · subst cn; exact ⟨hc, T⟩
      exfalso
      have near := adj n (ih n le_rfl).1 c hc _ ((ih n le_rfl).2 (A.mem n (by omega)).1) _ h1 (A.full n (by omega) _ _ (Or.inl rfl) (Or.inl rfl)).1
      have cl : c ≤ n := by omega
      have P := ports c (by omega) hc (ih c cl).2 (fun _ => (ih (c - 1) (by omega)).2) fun _ => by omega
      have own : ∀ z, (z = p' c ∨ z = q' c) → z ∈ S c := fun z hz => by
        obtain ⟨a, b⟩ := A.mem c (by omega)
        rcases P with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases hz with rfl | rfl
        · rw [x]; exact a
        · rw [y]; exact b
        · rw [x]; exact b
        · rw [y]; exact a
      have leak : ∀ j, n + 1 ≤ j → j ≤ N → S j ⊆ S' c := fun j hj => by
        induction j, hj using Nat.le_induction with
        | base => exact fun _ => T
        | succ j hj ih' =>
          intro hj'
          have ih' := ih' (by omega)
          obtain ⟨d, hd, h2⟩ := place (j + 1) hj' _ (A.mem _ hj').1
          rcases adj c hc d hd _ (ih' (A.mem j (by omega)).1) _ h2 (A.full j (by omega) _ _ (Or.inl rfl) (Or.inl rfl)).1 with rfl | ⟨-, x, -⟩
          · exact join (j + 1) hj' c hc _ (A.mem _ hj').1 h2
          · have := A.apart c (by omega) j (by omega) _ (own _ x) (A.mem j (by omega)).1
            omega
      have z := leak N (by omega) le_rfl (A.mem N le_rfl).1
      have cN := uniq c hc N' le_rfl _ z (eN ▸ (m N' le_rfl).1)
      have := A.apart c (by omega) N le_rfl (p N) (own _ (Or.inl (by rw [cN, eN]))) (A.mem N le_rfl).1
      omega
  have top := main N le_rfl
  obtain rfl : N = N' := uniq N (top N le_rfl).1 N' le_rfl _ ((top N le_rfl).2 (A.mem N le_rfl).1) (eN ▸ (m N' le_rfl).1)
  have pr : ∀ i ≤ N, (p' i = p i ∧ q' i = q i) ∨ (p' i = q i ∧ q' i = p i) := fun i hi' => by
    by_cases c : i = N
    · subst c; exact Or.inl ⟨eN, by rw [← E.last, eN, A.last.2]⟩
    · exact ports i hi' hi' (top i hi').2 (fun _ => (top (i - 1) (by omega)).2) fun _ => by omega
  refine ⟨rfl, w1, w2, fun i hi' => ⟨Finset.Subset.antisymm (fun v hv => ?_) (top i hi').2, pr i hi'⟩, fun i hi' => ?_⟩
  · obtain ⟨j, hj, h⟩ := closed_nodes.1 (e ▸ growth_sub hi' S' hv)
    obtain rfl := uniq i hi' j hj v hv ((top j hj).2 h)
    exact h
  · have sw : ∀ i ≤ N, ∀ x, (x = p' i ∨ x = q' i) → x = p i ∨ x = q i := fun i hi' x hx => by
      rcases pr i hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hx
      exacts [hx, hx.symm]
    have all : ∀ x y, (x = p' i ∨ x = q' i) → (y = p' (i + 1) ∨ y = q' (i + 1)) → G.Adj x y := fun x y hx hy => (A.full i hi' x y (sw i hi'.le x hx) (sw _ hi' y hy)).1
    have c := E.cut i hi'
    have R : ∀ {i a a'}, GrowthPair p' q' i a a' → (a = p' i ∨ a = q' i) ∧ (a' = p' i ∨ a' = q' i) := fun h => by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      exacts [⟨Or.inl a, Or.inr b⟩, ⟨Or.inr a, Or.inl b⟩]
    cases h : k i with
    | full => rfl
    | pair => rw [h] at c; obtain ⟨a, a', b, b', h1, h2, -, -, n, -⟩ := c; exact absurd (all _ _ (R h1).1 (R h2).2) n
    | into => rw [h] at c; obtain ⟨b, b', h2, n⟩ := c; exact absurd (all _ _ (Or.inl rfl) (R h2).2) (n _ (Or.inl rfl)).2
    | out => rw [h] at c; obtain ⟨b, b', h2, n⟩ := c; exact absurd (all _ _ (R h2).2 (Or.inl rfl)) (n _ (Or.inl rfl)).2
    | one => rw [h] at c; obtain ⟨a, a', b, b', h1, h2, -, n, -⟩ := c; exact absurd (all _ _ (R h1).1 (R h2).2) n
    | three => rw [h] at c; obtain ⟨a, a', b, b', h1, h2, -, -, -, n⟩ := c; exact absurd (all _ _ (R h1).2 (R h2).2) n

end Unique

/-! ## Which labels a part can have in the older nests -/

section Labels

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **All ways to build a nested row of `EstimatesDoorCutsForce`**, those of the older files among them, in one list. -/
theorem doorCutsLeast_elim {C : Finset V → V → V → ℝ → ℝ → Prop} (node : ∀ v H, 0 ≤ H → C {v} v v H 0) (heavy : ∀ S p q H t, DoorCutsHeavyNest G lo hi S p q H t → C S p q H 0)
    (link : ∀ a b H t, G.Adj a b → 0 < lo s(a, b) → 0 ≤ t → t + 6 * lo s(a, b) + 200000000000 * hi s(a, b) ≤ 200000000000 * H → C {a, b} a b H t) (flip : ∀ S p q H t, C S p q H t → C S q p H t)
    (many : ∀ (M : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' : ℝ), DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H' → DoorCutsManyOrder M k → (∀ i ≤ M + 1, p i ∈ S i ∧ q i ∈ S i) → C (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' 0)
    (row : ∀ (M : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' t' : ℝ) (t : ℕ → ℝ), DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H' → 1 ≤ M → 0 ≤ t' → DoorCutsBarePays (M + 1) o H' (∑ i ∈ Finset.range (M + 1 + 1), t i) t' →
      (∀ i ≤ M + 1, DoorCutsForceNest G lo hi (S i) (p i) (q i) (H i) (t i)) → C (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' t')
    (light : ∀ (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H s : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' t' : ℝ), DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H' → DoorCutsLightPays N o H' (∑ i ∈ Finset.range (N + 1), s i) t' →
      (∀ i ≤ N, DoorCutsLightSpan G lo hi (S i) (p i) (q i) (s i)) → C (growthNodes N S) (p 0) (p N) H' t')
    (look : ∀ (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H d t : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' t' : ℝ), DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H' → (∀ i ≤ N, 0 ≤ H i) →
      DoorCutsForcePays N o H' (∑ i ∈ Finset.range (N + 1), d i) (∑ i ∈ Finset.range (N + 1), H i) (∑ i ∈ Finset.range (N + 1), t i) t' → (∀ i ≤ N, DoorCutsForceSpan G lo hi (S i) (p i) (q i) (d i)) → C (growthNodes N S) (p 0) (p N) H' t')
    {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsForceNest G lo hi S p q H t) : C S p q H t := by
  have bare : ∀ {S p q H t}, DoorCutsBareNest G lo hi S p q H t → C S p q H t := fun h => by
    induction h with
    | node v h => exact node v _ h
    | old h => exact heavy _ _ _ _ _ h
    | link a b _ _ c _ d => exact link _ _ _ _ a b c d
    | flip _ ih => exact flip _ _ _ _ _ ih
    | many X ord _ _ h _ => exact many _ _ _ _ _ _ _ _ X ord fun i hi' => (h i hi').mem
    | row X M1 t0 pays h _ => exact row _ _ _ _ _ _ _ _ _ _ X M1 t0 pays fun i hi' => .old (.old (h i hi'))
  have lit : ∀ {S p q H t}, DoorCutsLightNest G lo hi S p q H t → C S p q H t := fun h => by
    induction h with
    | old h => exact bare h
    | flip _ ih => exact flip _ _ _ _ _ ih
    | many X ord _ _ h _ => exact many _ _ _ _ _ _ _ _ X ord fun i hi' => (h i hi').mem
    | row X M1 t0 pays h _ => exact row _ _ _ _ _ _ _ _ _ _ X M1 t0 pays fun i hi' => .old (h i hi')
    | light X _ pays P => exact light _ _ _ _ _ _ _ _ _ _ X pays P
  induction h with
  | old h => exact lit h
  | flip _ ih => exact flip _ _ _ _ _ ih
  | many X ord _ _ h _ => exact many _ _ _ _ _ _ _ _ X ord fun i hi' => (h i hi').mem
  | row X M1 t0 pays h _ => exact row _ _ _ _ _ _ _ _ _ _ X M1 t0 pays h
  | look X H0 _ pays _ D _ => exact look _ _ _ _ _ _ _ _ _ _ _ X H0 pays D

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

theorem doorCutsLeast_ends (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (m : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) {i j : ℕ} (hi' : i ≤ N) (hj : j ≤ N) (ne : i ≠ j) : p i ∈ growthNodes N S ∧ p j ∈ growthNodes N S ∧ p i ≠ p j :=
  ⟨growth_sub hi' S (m i hi').1, growth_sub hj S (m j hj).1, fun e => Finset.disjoint_left.1 (X.frame.apart i hi' j hj ne) (m i hi').1 (e ▸ (m j hj).1)⟩

/-- A single node leaves no room. -/
theorem doorCutsLeast_single {T : Finset V} {P Q v : V} {h t : ℝ} (n : DoorCutsForceNest G lo hi T P Q h t) (e : T = {v}) : t ≤ 0 := by
  have rows : ∀ {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}, DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H' → (∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) → growthNodes N S = {v} → False := fun X m e => by
    obtain ⟨a, b, c⟩ := doorCutsLeast_ends X m (Nat.zero_le _) le_rfl X.frame.some.ne
    rw [e, Finset.mem_singleton] at a b
    exact c (a.trans b.symm)
  refine doorCutsLeast_elim (C := fun T _ _ _ t => T = {v} → t ≤ 0) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) (fun a b _ _ ab _ _ _ e => ?_) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ _ _ _ _ X _ _ _ h e => (rows X (fun i hi' => (h i hi').mem) e).elim) (fun _ _ _ _ _ _ _ _ _ _ X _ h e => (rows X (fun i hi' => ⟨(h i hi').way.memp, (h i hi').way.memq⟩) e).elim)
    (fun _ _ _ _ _ _ _ _ _ _ _ X _ _ h e => (rows X (fun i hi' => ⟨(h i hi').cross.memp, (h i hi').cross.memq⟩) e).elim) n e
  have a1 : a ∈ ({v} : Finset V) := e ▸ by simp
  have b1 : b ∈ ({v} : Finset V) := e ▸ by simp
  exact absurd ((Finset.mem_singleton.1 a1).trans (Finset.mem_singleton.1 b1).symm) ab.ne

section Link

variable {a b : V}

omit [DecidableEq V] in
theorem doorCutsLeast_pair_eq [DecidableEq V] {x y : V} (e : ({x, y} : Finset V) = {a, b}) (ne : x ≠ y) : s(x, y) = s(a, b) := by
  have h1 : x ∈ ({a, b} : Finset V) := e ▸ by simp
  have h2 : y ∈ ({a, b} : Finset V) := e ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  exacts [absurd rfl ne, rfl, Sym2.eq_swap, absurd rfl ne]

/-- A row with two nodes has one cut, and that is the link. -/
theorem doorCutsLeast_pair (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (m : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (e : growthNodes N S = {a, b}) : N = 1 ∧ hi s(a, b) ≤ 2 * fullCutsBand * o := by
  have E := X.frame
  have s := E.some
  have N1 : N = 1 := by
    by_contra n
    obtain ⟨a1, a2, a3⟩ := doorCutsLeast_ends X m (i := 0) (j := 1) (by omega) (by omega) (by omega)
    obtain ⟨-, b2, b3⟩ := doorCutsLeast_ends X m (i := 0) (j := 2) (by omega) (by omega) (by omega)
    obtain ⟨-, -, c3⟩ := doorCutsLeast_ends X m (i := 1) (j := 2) (by omega) (by omega) (by omega)
    rw [e] at a1 a2 b2
    simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2 b2
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2 <;> first | exact a3 (a1.trans a2.symm) | exact b3 (a1.trans b2.symm) | exact c3 (a2.trans b2.symm)
  subst N1
  refine ⟨rfl, ?_⟩
  obtain ⟨x, y, h⟩ := doorCutsLight_some (E.cut 0 one_pos)
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have ms : ∀ i ≤ 1, ∀ r : Bool, doorInnerPort (p i) (q i) r ∈ ({a, b} : Finset V) := fun i h r => e ▸ growth_sub h S (by
    cases r
    exacts [(m i h).1, (m i h).2])
  have := X.high 0 one_pos _ _ (po 0 x) (po _ y) h
  rwa [doorCutsLeast_pair_eq (Finset.eq_of_subset_of_card_le (by intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz; exacts [ms 0 (by omega) x, Finset.mem_singleton.1 hz ▸ ms 1 le_rfl y]) (by rw [Finset.card_pair h.ne]; exact Finset.card_le_two)) h.ne] at this

/-- The labels of a link in the nests of `EstimatesDoorCutsHeavy`. -/
theorem doorCutsLeast_link_heavy {T : Finset V} {P Q : V} {h t : ℝ} (n : DoorCutsHeavyNest G lo hi T P Q h t) (ab : a ≠ b) (e : T = {a, b}) : hi s(a, b) ≤ h := by
  induction n with
  | node v _ =>
    have a1 : a ∈ ({v} : Finset V) := e ▸ by simp
    have b1 : b ∈ ({v} : Finset V) := e ▸ by simp
    exact absurd ((Finset.mem_singleton.1 a1).trans (Finset.mem_singleton.1 b1).symm) ab
  | link h _ _ _ hH => rwa [← doorCutsLeast_pair_eq e h.ne]
  | flip _ ih => exact ih e
  | row X fits _ h _ =>
    have := (doorCutsLeast_pair X (fun i hi' => (h i hi').mem) e).1
    rcases fits with ⟨ord, -⟩ | ⟨M1, -⟩
    · have := ord.more; omega
    · omega

theorem doorCutsLeast_link_light {T : Finset V} {P Q : V} {s : ℝ} (n : DoorCutsLightSpan G lo hi T P Q s) (ab : a ≠ b) (e : T = {a, b}) (h0 : 0 ≤ hi s(a, b)) : 2 * hi s(a, b) ≤ s := by
  induction n with
  | node v =>
    have a1 : a ∈ ({v} : Finset V) := e ▸ by simp
    have b1 : b ∈ ({v} : Finset V) := e ▸ by simp
    exact absurd ((Finset.mem_singleton.1 a1).trans (Finset.mem_singleton.1 b1).symm) ab
  | link h _ _ => rw [← doorCutsLeast_pair_eq e h.ne]
  | flip _ ih => exact ih e
  | row X h _ =>
    obtain ⟨rfl, l⟩ := doorCutsLeast_pair X (fun i hi' => ⟨(h i hi').way.memp, (h i hi').way.memq⟩) e
    have := Finset.sum_nonneg fun i (hi' : i ∈ Finset.range (1 + 1)) => (h i (by have := Finset.mem_range.1 hi'; omega)).way.nonneg
    unfold fullCutsBand at l
    push_cast
    linarith

theorem doorCutsLeast_link_cross {T : Finset V} {P Q : V} {d : ℝ} (n : DoorCutsForceSpan G lo hi T P Q d) (ab : a ≠ b) (e : T = {a, b}) (h0 : 0 ≤ hi s(a, b)) : hi s(a, b) ≤ d := by
  induction n with
  | node v =>
    have a1 : a ∈ ({v} : Finset V) := e ▸ by simp
    have b1 : b ∈ ({v} : Finset V) := e ▸ by simp
    exact absurd ((Finset.mem_singleton.1 a1).trans (Finset.mem_singleton.1 b1).symm) ab
  | link h _ _ => rw [← doorCutsLeast_pair_eq e h.ne]
  | flip _ ih => exact ih e
  | @row N S p q H d o k H' X x y _ h _ =>
    obtain ⟨rfl, l⟩ := doorCutsLeast_pair X (fun i hi' => ⟨(h i hi').cross.memp, (h i hi').cross.memq⟩) e
    have : 0 ≤ ∑ i ∈ Finset.range (1 + 1), if x i = y i then 0 else d i := Finset.sum_nonneg fun i (hi' : i ∈ Finset.range (1 + 1)) => by
      have := (h i (by have := Finset.mem_range.1 hi'; omega)).cross.nonneg
      split_ifs
      exacts [le_rfl, this]
    unfold fullCutsBand at l
    push_cast
    linarith

/-- **A link nearly as heavy as the cuts beside it leaves little room.** -/
theorem doorCutsLeast_link_room {T : Finset V} {P Q : V} {h t c : ℝ} (n : DoorCutsForceNest G lo hi T P Q h t) (e : T = {a, b}) (c0 : 0 < c) (hc : h ≤ c) (u : 49 / 50 * c ≤ hi s(a, b)) (u1 : hi s(a, b) ≤ c) : t ≤ 200000000000 * (c - hi s(a, b)) := by
  have z : 0 ≤ 200000000000 * (c - hi s(a, b)) := by linarith
  refine doorCutsLeast_elim (C := fun T _ _ h t => T = {a, b} → h ≤ c → t ≤ 200000000000 * (c - hi s(a, b))) (fun _ _ _ _ _ => z) (fun _ _ _ _ _ _ _ _ => z) (fun x y h t xy l0 _ l e hc => ?_) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => z)
    (fun M _ _ _ _ _ _ _ _ _ X M1 _ _ h e _ => ?_) (fun N _ _ _ _ s o _ H' _ X pays h e hc => ?_) (fun N _ _ _ H d _ o _ H' _ X H0 pays h e hc => ?_) n e hc
  · rw [doorCutsLeast_pair_eq e xy.ne] at l l0
    linarith
  · have := (doorCutsLeast_pair X (fun i hi' => (h i hi').mem) e).1
    omega
  · obtain ⟨rfl, l⟩ := doorCutsLeast_pair X (fun i hi' => ⟨(h i hi').way.memp, (h i hi').way.memq⟩) e
    have := Finset.sum_nonneg fun i (hi' : i ∈ Finset.range (1 + 1)) => (h i (by have := Finset.mem_range.1 hi'; omega)).way.nonneg
    obtain ⟨g, g0, -, g1, -⟩ := pays
    unfold fullCutsBand at l
    push_cast at g1
    linarith
  · obtain ⟨rfl, l⟩ := doorCutsLeast_pair X (fun i hi' => ⟨(h i hi').cross.memp, (h i hi').cross.memq⟩) e
    have := Finset.sum_nonneg fun i (hi' : i ∈ Finset.range (1 + 1)) => (h i (by have := Finset.mem_range.1 hi'; omega)).cross.nonneg
    have := Finset.sum_nonneg fun i (hi' : i ∈ Finset.range (1 + 1)) => H0 i (by have := Finset.mem_range.1 hi'; omega)
    obtain ⟨g, g0, -, -, g1, -⟩ := pays
    unfold fullCutsBand at l
    push_cast at g1
    linarith

end Link
end Labels

/-! ## Rows with parts that leave little room and are dear to cross -/

section Hard

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o τ : ℝ}

/-- **A long row of full cuts whose inner parts the older nests can not use**: with bounds up to `o` they leave at most the room `τ`, they cost at least `o / 2`, and more than `11/20 o` to cross. -/
structure DoorCutsLeastHard (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o τ : ℝ) : Prop where
  row : DoorCutsLeastFull G lo hi N S p q o
  big : 10 ^ 12 ≤ N
  room0 : 0 ≤ τ
  heavy : ∀ i, 0 < i → i < N → ∀ h t, h ≤ 9 / 10 * o → ¬ DoorCutsHeavyNest G lo hi (S i) (p i) (q i) h t
  price : ∀ i, 0 < i → i < N → ∀ s, DoorCutsLightSpan G lo hi (S i) (p i) (q i) s → 1 / 2 * o ≤ s
  cross : ∀ i, 0 < i → i < N → ∀ d, DoorCutsForceSpan G lo hi (S i) (p i) (q i) d → 11 / 20 * o ≤ d
  room : ∀ i, 0 < i → i < N → ∀ h t, h ≤ o → DoorCutsForceNest G lo hi (S i) (p i) (q i) h t → t ≤ τ

theorem DoorCutsLeastHard.rev (A : DoorCutsLeastHard G lo hi N S p q o τ) : DoorCutsLeastHard G lo hi N (fun j => S (N - j)) (fun j => p (N - j)) (fun j => q (N - j)) o τ :=
  ⟨A.row.rev, A.big, A.room0, fun i _ _ => A.heavy _ (by omega) (by omega), fun i _ _ => A.price _ (by omega) (by omega), fun i _ _ => A.cross _ (by omega) (by omega), fun i _ _ => A.room _ (by omega) (by omega)⟩

theorem doorCutsLeast_sum {f : ℕ → ℝ} {c : ℝ} (N1 : 1 ≤ N) (f0 : ∀ i ≤ N, 0 ≤ f i) (l : ∀ i, 0 < i → i < N → c ≤ f i) : (N - 1) * c ≤ ∑ i ∈ Finset.range (N + 1), f i := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := doorCutsHeavy_sum n c
  push_cast
  rw [add_sub_cancel_right, ← this]
  refine Finset.sum_le_sum fun i hi' => ?_
  have hi' := Finset.mem_range.1 hi'
  split_ifs with h
  exacts [l i h.1 h.2, f0 i (by omega)]

theorem DoorCutsLeastFull.three (A : DoorCutsLeastFull G lo hi N S p q o) : (∀ v, growthNodes N S ≠ {v}) ∧ ∀ a b, growthNodes N S ≠ {a, b} := by
  have s := A.some
  have m : ∀ i ≤ N, p i ∈ growthNodes N S := fun i h => growth_sub h S (A.mem i h).1
  have ne : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → p i ≠ p j := fun i hi' j hj n e => n (A.apart i hi' j hj _ (A.mem i hi').1 (e ▸ (A.mem j hj).1))
  have a3 := ne 0 (by omega) 1 (by omega) (by omega)
  have b3 := ne 0 (by omega) 2 (by omega) (by omega)
  have c3 := ne 1 (by omega) 2 (by omega) (by omega)
  have a1 := m 0 (by omega)
  have a2 := m 1 (by omega)
  have b2 := m 2 (by omega)
  refine ⟨fun v e => ?_, fun a b e => ?_⟩ <;> rw [e] at a1 a2 b2 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2 b2
  · exact a3 (a1.trans a2.symm)
  · rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2 <;> first | exact a3 (a1.trans a2.symm) | exact b3 (a1.trans b2.symm) | exact c3 (a2.trans b2.symm)

/-- A long row of full cuts does not have the order `DoorCutsManyOrder`. -/
theorem doorCutsLeast_not_many {M : ℕ} {k : ℕ → MissKind} (big : 10 ^ 12 ≤ M + 1) (f : ∀ i < M + 1, k i = .full) : ¬ DoorCutsManyOrder M k := by
  rintro ⟨-, ⟨-, a | ⟨a, -⟩⟩ | ⟨a, -⟩⟩
  · omega
  · rw [Finset.sum_congr rfl fun i hi' => show doorCutsMixedOther (k i) = 1 by rw [f i (Finset.mem_range.1 hi')]; rfl, Finset.sum_const, Finset.card_range] at a
    simp only [smul_eq_mul, mul_one] at a
    omega
  · rw [Finset.sum_congr rfl fun i hi' => show doorCutsManyRare M k i = 1 by
      have := f i (Finset.mem_range.1 hi')
      simp [doorCutsManyRare, doorCutsManySolo, this, doorCutsMixedOther, doorCutsManyThree], Finset.sum_const, Finset.card_range] at a
    simp only [smul_eq_mul, mul_one] at a
    omega

/-- **Such a row is no nested row of `EstimatesDoorCutsHeavy`.** -/
theorem DoorCutsLeastHard.not_heavy (A : DoorCutsLeastHard G lo hi N S p q o τ) {T : Finset V} {P Q : V} {h t : ℝ} (n : DoorCutsHeavyNest G lo hi T P Q h t) (e : T = growthNodes N S) (e0 : P = p 0) (eN : Q = p N) : False := by
  induction n generalizing S p q with
  | node v _ => exact A.row.three.1 v e.symm
  | link => exact A.row.three.2 _ _ e.symm
  | flip _ ih => exact ih A.rev (e.trans doorCutsLeast_nodes_rev.symm) eN (by simpa using e0)
  | row X _ _ h _ =>
    have s := A.row.some
    obtain ⟨rfl, w, -, U, -⟩ := A.row.unique X (fun i hi' => (h i hi').mem) e e0 eN
    have n := h 1 (by omega)
    obtain ⟨a, b⟩ := U 1 (by omega)
    rw [a] at n
    rcases b with ⟨b, c⟩ | ⟨b, c⟩ <;> rw [b, c] at n
    exacts [A.heavy 1 one_pos (by omega) _ _ (by linarith) n, A.heavy 1 one_pos (by omega) _ _ (by linarith) n.flip]

/-- **The room of such a row in the nests of `EstimatesDoorCutsForce`**, whatever labels it and its parts are given, and however it is read as a nested row. -/
theorem DoorCutsLeastHard.rooms (A : DoorCutsLeastHard G lo hi N S p q o τ) {T : Finset V} {P Q : V} {h t : ℝ} (n : DoorCutsForceNest G lo hi T P Q h t) (e : T = growthNodes N S) (e0 : P = p 0) (eN : Q = p N) :
    0 ≤ t ∧ t ≤ 100000000000 * o + (N + 1) * τ - 64 * (N * o) := by
  refine doorCutsLeast_elim (C := fun T P Q _ t => ∀ S p q, DoorCutsLeastHard G lo hi N S p q o τ → T = growthNodes N S → P = p 0 → Q = p N → 0 ≤ t ∧ t ≤ 100000000000 * o + (N + 1) * τ - 64 * (N * o)) (fun v _ _ S p q A e _ _ => (A.row.three.1 v e.symm).elim)
    (fun _ _ _ _ _ n S p q A e e0 eN => (A.not_heavy n e e0 eN).elim) (fun a b _ _ _ _ _ _ S p q A e _ _ => (A.row.three.2 a b e.symm).elim) (fun _ _ _ _ _ ih S p q A e e0 eN => ih _ _ _ A.rev (e.trans doorCutsLeast_nodes_rev.symm) eN (by simpa using e0))
    (fun M S' p' q' H' o' k _ X ord m S p q A e e0 eN => ?_) (fun M S' p' q' H' o' k _ t' t X _ t0 pays n S p q A e e0 eN => ?_) (fun N' S' p' q' H' s o' k _ t' X pays n S p q A e e0 eN => ?_) (fun N' S' p' q' H' d t o' k _ t' X H0 pays n S p q A e e0 eN => ?_) n S p q A e e0 eN
  · obtain ⟨rfl, -, -, -, f⟩ := A.row.unique X m e e0 eN
    exact (doorCutsLeast_not_many A.big f ord).elim
  all_goals
    have o0 := A.row.pos
    have big := mul_le_mul_of_nonneg_right (show (1000000000000 : ℝ) ≤ N by exact_mod_cast A.big) o0.le
  · obtain ⟨rfl, w1, w2, U, -⟩ := A.row.unique X (fun i hi' => (n i hi').mem) e e0 eN
    have hv := doorCutsLeast_heavy X
    have each : ∀ i ∈ Finset.range (M + 1 + 1), t i ≤ τ := fun i hi' => by
      have hi' : i ≤ M + 1 := by have := Finset.mem_range.1 hi'; omega
      have ni := n i hi'
      obtain ⟨a, b⟩ := U i hi'
      rw [a] at ni
      by_cases c : 0 < i ∧ i < M + 1
      · rcases b with ⟨b, c'⟩ | ⟨b, c'⟩ <;> rw [b, c'] at ni
        exacts [A.room i c.1 c.2 _ _ ((hv i hi').trans w1) ni, A.room i c.1 c.2 _ _ ((hv i hi').trans w1) ni.flip]
      · refine (doorCutsLeast_single ni (v := p i) ?_).trans A.room0
        rcases (by omega : i = 0 ∨ i = M + 1) with rfl | rfl
        exacts [A.row.first.1, A.row.last.1]
    have s := Finset.sum_le_sum each
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
    have cb : (((M + 1 + 1 : ℕ) : ℝ)) = ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [cb] at s
    obtain ⟨m, m1, m2, -, m4⟩ := pays
    have w3 := mul_le_mul_of_nonneg_left w2 (Nat.cast_nonneg (α := ℝ) (M + 1))
    unfold fullCutsBand at w3
    exact ⟨t0, by linarith⟩
  · obtain ⟨rfl, w1, w2, U, -⟩ := A.row.unique X (fun i hi' => ⟨(n i hi').way.memp, (n i hi').way.memq⟩) e e0 eN
    have s := doorCutsLeast_sum (c := 1 / 2 * o) X.frame.some (fun i hi' => (n i hi').way.nonneg) fun i h0 h1 => by
      have ni := n i h1.le
      obtain ⟨a, b⟩ := U i h1.le
      rw [a] at ni
      rcases b with ⟨b, c'⟩ | ⟨b, c'⟩ <;> rw [b, c'] at ni
      exacts [A.price i h0 h1 _ ni, A.price i h0 h1 _ ni.flip]
    obtain ⟨g, g0, g1, -⟩ := pays
    have w3 := mul_le_mul_of_nonneg_left w1 (Nat.cast_nonneg (α := ℝ) N')
    linarith
  · obtain ⟨rfl, w1, w2, U, -⟩ := A.row.unique X (fun i hi' => ⟨(n i hi').cross.memp, (n i hi').cross.memq⟩) e e0 eN
    have s := doorCutsLeast_sum (c := 11 / 20 * o) X.frame.some (fun i hi' => (n i hi').cross.nonneg) fun i h0 h1 => by
      have ni := n i h1.le
      obtain ⟨a, b⟩ := U i h1.le
      rw [a] at ni
      rcases b with ⟨b, c'⟩ | ⟨b, c'⟩ <;> rw [b, c'] at ni
      exacts [A.cross i h0 h1 _ ni, A.cross i h0 h1 _ ni.flip]
    have h0 := Finset.sum_nonneg fun i (hi' : i ∈ Finset.range (N' + 1)) => H0 i (by have := Finset.mem_range.1 hi'; omega)
    obtain ⟨g, g0, g1, -⟩ := pays
    have w3 := mul_le_mul_of_nonneg_left w1 (Nat.cast_nonneg (α := ℝ) N')
    linarith

/-- **Every price of such a row is at least `4 o` for each cut**, and every price for crossing at least `12/5 o`. -/
theorem DoorCutsLeastFull.price (A : DoorCutsLeastFull G lo hi N S p q o) {T : Finset V} {P Q : V} {s : ℝ} (n : DoorCutsLightSpan G lo hi T P Q s) (e : T = growthNodes N S) (e0 : P = p 0) (eN : Q = p N) : 4 * (N * o) ≤ s := by
  induction n generalizing S p q with
  | node v => exact (A.three.1 v e.symm).elim
  | link => exact (A.three.2 _ _ e.symm).elim
  | flip _ ih => exact ih A.rev (e.trans doorCutsLeast_nodes_rev.symm) eN (by simpa using e0)
  | @row N' S' p' q' H' s o' k H'' X n _ =>
    obtain ⟨rfl, -, w2, -⟩ := A.unique X (fun i hi' => ⟨(n i hi').way.memp, (n i hi').way.memq⟩) e e0 eN
    have := Finset.sum_nonneg fun i (hi' : i ∈ Finset.range (N' + 1)) => (n i (by have := Finset.mem_range.1 hi'; omega)).way.nonneg
    have w3 := mul_le_mul_of_nonneg_left w2 (Nat.cast_nonneg (α := ℝ) N')
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N') (X.frame.pos 0 X.frame.some).le
    unfold fullCutsBand at w3
    linarith

theorem DoorCutsLeastFull.crossing (A : DoorCutsLeastFull G lo hi N S p q o) {T : Finset V} {P Q : V} {d : ℝ} (n : DoorCutsForceSpan G lo hi T P Q d) (e : T = growthNodes N S) (e0 : P = p 0) (eN : Q = p N) : 12 / 5 * (N * o) ≤ d := by
  induction n generalizing S p q with
  | node v => exact (A.three.1 v e.symm).elim
  | link => exact (A.three.2 _ _ e.symm).elim
  | flip _ ih => exact ih A.rev (e.trans doorCutsLeast_nodes_rev.symm) eN (by simpa using e0)
  | @row N' S' p' q' H' d o' k H'' X x y _ n _ =>
    obtain ⟨rfl, -, w2, -⟩ := A.unique X (fun i hi' => ⟨(n i hi').cross.memp, (n i hi').cross.memq⟩) e e0 eN
    have : 0 ≤ ∑ i ∈ Finset.range (N' + 1), if x i = y i then 0 else d i := Finset.sum_nonneg fun i hi' => by
      have := (n i (by have := Finset.mem_range.1 hi'; omega)).cross.nonneg
      split_ifs
      exacts [le_rfl, this]
    have w3 := mul_le_mul_of_nonneg_left w2 (Nat.cast_nonneg (α := ℝ) N')
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N') (X.frame.pos 0 X.frame.some).le
    unfold fullCutsBand at w3
    linarith

end Hard

/-! ## A row outside the older nests -/

section Tower

theorem doorCutsLeast_weight {M : ℕ} (X : Fin M → GrowthBox) (o : ℝ) (κ : ℕ → MissKind) {u v : GrowthSum X} (ne : growthPos u ≠ growthPos v) :
    (missBox X o (fun _ => 1) κ).lo s(u, v) = o ∧ (missBox X o (fun _ => 1) κ).hi s(u, v) = 2 * o := by
  have l1 : (missBox X o (fun _ => 1) κ).lo s(u, v) = 1 * o := mixedGlue_out (fun j => (X j).lo) (fun _ => 1 * o) ne
  have l2 : (missBox X o (fun _ => 1) κ).hi s(u, v) = 2 * (1 * o) := mixedGlue_out (fun j => (X j).hi) (fun _ => 2 * (1 * o)) ne
  rw [l1, l2, one_mul]
  exact ⟨rfl, rfl⟩

/-- **Rows of equal boxes with full cuts `[o, 2 o]`**: the layout, and that its layers are unique. -/
theorem doorCutsLeast_box {M : ℕ} (M1 : 1 ≤ M) {Y : GrowthBox} {o : ℝ} (h0 : 0 < o) (ports : Y.port false ≠ Y.port true)
    (conn : ∀ U : Finset Y.V, U.Nonempty → U ≠ @Finset.univ _ Y.fin → ∃ x ∈ U, ∃ y, y ∉ U ∧ Y.G.Adj x y ∧ Y.lo s(x, y) ≤ 9 / 10 * o) :
    let X := missBox (fun _ : Fin M => Y) o (fun _ => 1) fun _ => .full
    let P := firstDoor (fun _ : Fin M => Y)
    ∃ S : ℕ → Finset X.V, DoorPairsLayout DoorManyCutsAny X.G X.lo X.hi (M + 1) S (P false) (P true) (fun _ => o) o (fun _ => .full) (9 / 5 * o) ∧ DoorCutsLeastFull X.G X.lo X.hi (M + 1) S (P false) (P true) o ∧
      @growthNodes _ X.dec (M + 1) S = @Finset.univ _ X.fin ∧ X.port false = P false 0 ∧ X.port true = P false (M + 1) ∧
      ∀ i, 0 < i → i < M + 1 → ∃ f : Y.V ↪ X.V, S i = (@Finset.univ _ Y.fin).map f ∧ P false i = f (Y.port false) ∧ P true i = f (Y.port true) ∧
        ∀ x y, (X.G.Adj (f x) (f y) ↔ Y.G.Adj x y) ∧ X.lo s(f x, f y) = Y.lo s(x, y) ∧ X.hi s(f x, f y) = Y.hi s(x, y) := by
  intro X P
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (M := M) (X := fun _ => Y) (c := fun _ => 1) (Ord := DoorManyCutsAny) (κ := fun _ => .full) (fun _ => ports) h0 (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩ (le_refl (9 / 5 * o))
  let fY : Fintype Y.V := Y.fin
  let dY : DecidableEq Y.V := Y.dec
  let dX : DecidableEq X.V := X.dec
  have part : ∀ i, 0 < i → i < M + 1 → ∃ f : Y.V ↪ X.V, S i = (@Finset.univ _ Y.fin).map f ∧ P false i = f (Y.port false) ∧ P true i = f (Y.port true) ∧
        ∀ x y, (X.G.Adj (f x) (f y) ↔ Y.G.Adj x y) ∧ X.lo s(f x, f y) = Y.lo s(x, y) ∧ X.hi s(f x, f y) = Y.hi s(x, y) := fun i i0 i1 => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    exact parts j
  have E := K.frame
  have last : P true (M + 1) = P false (M + 1) := (firstLinks_door_last true).trans (firstLinks_door_last false).symm
  have mem : ∀ i ≤ M + 1, P false i ∈ S i ∧ P true i ∈ S i := fun i hi' => by
    by_cases c : 0 < i ∧ i < M + 1
    · obtain ⟨f, f1, f2, f3, -⟩ := part i c.1 c.2
      rw [f1, f2, f3]; exact ⟨Finset.mem_map_of_mem f (Finset.mem_univ _), Finset.mem_map_of_mem f (Finset.mem_univ _)⟩
    · rcases (by omega : i = 0 ∨ i = M + 1) with rfl | rfl
      · rw [e0]; exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
      · rw [e1, last]; exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
  refine ⟨S, K, ⟨h0, by omega, ⟨e0, E.first⟩, ⟨e1, E.last⟩, mem, K.two, fun i hi' j hj v h1 h2 => ?_, fun i hi' j hj x hx y hy h => ?_, fun i hi' x y hx hy => ?_, fun i hi' U hU ne all => ?_⟩, nodes, rfl, (firstLinks_door_last false).symm, part⟩
  · by_contra n; exact Finset.disjoint_left.1 (E.apart i hi' j hj n) h1 h2
  · rcases lt_trichotomy i j with l | l | l
    · obtain ⟨a, b⟩ := E.only i j l hj x hx y hy h; exact Or.inr ⟨Or.inl a, b⟩
    · exact Or.inl l
    · obtain ⟨a, b, c⟩ := E.only j i l hi' y hy x hx h.symm; exact Or.inr ⟨Or.inr a, c, b⟩
  · have ne : growthPos x ≠ growthPos y := by
      have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi'.le).1
      have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi').1
      omega
    obtain ⟨l1, l2⟩ := doorCutsLeast_weight (fun _ : Fin M => Y) o (fun _ => .full) ne
    exact ⟨E.cut i hi' x y hx hy, l1.le, l2.ge⟩
  · by_cases c : 0 < i ∧ i < M + 1
    · obtain ⟨f, f1, -, -, f4⟩ := part i c.1 c.2
      obtain ⟨v, hv⟩ := ne
      rw [f1] at hU all ⊢
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 (hU hv)
      obtain ⟨x, hx, y, hy, h1, h2⟩ := conn (Finset.univ.filter (f · ∈ U)) ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩ fun e => all (Finset.Subset.antisymm hU fun z hz => by
        obtain ⟨z, hz1, rfl⟩ := Finset.mem_map.1 hz
        rw [← e] at hz1; exact (Finset.mem_filter.1 hz1).2)
      exact ⟨f x, (Finset.mem_filter.1 hx).2, f y, Finset.mem_map_of_mem f (Finset.mem_univ _), fun h => hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), (f4 x y).1.2 h1, by rwa [(f4 x y).2.1]⟩
    · have single : ∃ v, S i = {v} := by
        rcases (by omega : i = 0 ∨ i = M + 1) with rfl | rfl
        exacts [⟨_, e0⟩, ⟨_, e1⟩]
      obtain ⟨v, hv⟩ := single
      rw [hv] at hU all
      exact absurd ((Finset.subset_singleton_iff.1 hU).resolve_left ne.ne_empty) all

/-- The upper end of the links at the bottom: `1 - 3.5 · 10^-10`. -/
noncomputable def doorCutsLeastEnd : ℝ := 1 - 35 / 100000000000

/-- **The lower level**: `n + 1` full cuts `[1, 2]` between single links whose upper end is just below `1`. -/
noncomputable def doorCutsLeastLow (n : ℕ) : GrowthBox := missBox (fun _ : Fin n => doorCutsBoundLink (1 / 2 * doorCutsLeastEnd)) 1 (fun _ => 1) fun _ => .full

/-- **The upper level**: `m + 1` full cuts of weight `4 (n + 1)` between such rows; each of them weighs `n + 1`. -/
noncomputable def doorCutsLeastTower (n m : ℕ) : GrowthBox := missBox (fun _ : Fin m => doorCutsLeastLow n) (4 * ((n + 1 : ℕ) : ℝ)) (fun _ => 1) fun _ => .full

/-- The link at the bottom: its two nodes, and its interval. -/
theorem doorCutsLeast_bottom {o : ℝ} : let Y := doorCutsBoundLink o
    @Finset.univ _ Y.fin = @insert _ _ (@Finset.instInsert _ Y.dec) (Y.port false) {Y.port true} ∧ Y.G.Adj (Y.port false) (Y.port true) ∧ Y.lo s(Y.port false, Y.port true) = o ∧ Y.hi s(Y.port false, Y.port true) = 2 * o := by
  intro Y
  have ne : growthPos (firstDoor (fun j : Fin 0 => j.elim0) false 0) ≠ growthPos (firstDoor (fun j : Fin 0 => j.elim0) false 1) := by
    rw [(firstLinks_door_pos _ (by omega)).1, (firstLinks_door_pos _ (by omega)).1]; omega
  obtain ⟨l1, l2⟩ := doorCutsLeast_weight (fun j : Fin 0 => j.elim0) o (fun _ => .full) ne
  refine ⟨?_, (missBox_adj (Nat.zero_le _) false false).2 ⟨false, false, rfl, rfl, rfl⟩, l1, l2⟩
  ext v
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases v with (_ | _) | ⟨j, _⟩
  exacts [Or.inl rfl, Or.inr rfl, j.elim0]

/-- **Rows over links just below the weight of the cuts are hard** in the sense of `DoorCutsLeastHard`, with the room `70`. -/
theorem doorCutsLeast_links_hard {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} (A : DoorCutsLeastFull G lo hi N S p q 1) (big : 10 ^ 12 ≤ N)
    (link : ∀ i, 0 < i → i < N → S i = {p i, q i} ∧ hi s(p i, q i) = doorCutsLeastEnd) : DoorCutsLeastHard G lo hi N S p q 1 70 := by
  refine ⟨A, big, by norm_num, fun i i0 i1 h t l n => ?_, fun i i0 i1 s n => ?_, fun i i0 i1 d n => ?_, fun i i0 i1 h t l n => ?_⟩ <;> obtain ⟨e, u⟩ := link i i0 i1 <;> have ne := A.two i i0 i1
  · have := doorCutsLeast_link_heavy n ne e
    rw [u] at this; unfold doorCutsLeastEnd at this; linarith
  · have := doorCutsLeast_link_light n ne e (by rw [u]; unfold doorCutsLeastEnd; norm_num)
    rw [u] at this; unfold doorCutsLeastEnd at this; linarith
  · have := doorCutsLeast_link_cross n ne e (by rw [u]; unfold doorCutsLeastEnd; norm_num)
    rw [u] at this; unfold doorCutsLeastEnd at this; linarith
  · have := doorCutsLeast_link_room n e one_pos l (by rw [u]; unfold doorCutsLeastEnd; norm_num) (by rw [u]; unfold doorCutsLeastEnd; norm_num)
    rw [u] at this; unfold doorCutsLeastEnd at this; linarith

/-- **The lower level is a nested row** of `EstimatesDoorCutsForce` without room, it is crossed for `5/2` for each cut, and its layers are unique. -/
theorem doorCutsLeast_low {n : ℕ} (big : 10 ^ 12 ≤ n + 1) : let Y := doorCutsLeastLow n
    let _ : DecidableEq Y.V := Y.dec
    let _ : Fintype Y.V := Y.fin
    DoorCutsForceNest Y.G Y.lo Y.hi Finset.univ (Y.port false) (Y.port true) (9 / 5) 0 ∧ DoorCutsForceSpan Y.G Y.lo Y.hi Finset.univ (Y.port false) (Y.port true) (5 / 2 * (n + 1 : ℕ)) ∧
      ∃ (S : ℕ → Finset Y.V) (p q : ℕ → Y.V), DoorCutsLeastFull Y.G Y.lo Y.hi (n + 1) S p q 1 ∧ growthNodes (n + 1) S = Finset.univ ∧ Y.port false = p 0 ∧ Y.port true = p (n + 1) ∧
        ∀ i, 0 < i → i < n + 1 → S i = {p i, q i} ∧ Y.hi s(p i, q i) = doorCutsLeastEnd := by
  intro Y dY fY
  obtain ⟨b1, b2, b3, b4⟩ := doorCutsLeast_bottom (o := 1 / 2 * doorCutsLeastEnd)
  let L := doorCutsBoundLink (1 / 2 * doorCutsLeastEnd)
  let dL : DecidableEq L.V := L.dec
  let fL : Fintype L.V := L.fin
  let dZ : DecidableEq (missBox (fun _ : Fin n => L) 1 (fun _ => 1) fun _ => MissKind.full).V := Y.dec
  let fZ : Fintype (missBox (fun _ : Fin n => L) 1 (fun _ => 1) fun _ => MissKind.full).V := Y.fin
  obtain ⟨S, K, A, nodes, e0, e1, part⟩ := doorCutsLeast_box (M := n) (by omega) (Y := L) one_pos b2.ne fun U ne all => by
    have low : L.lo s(L.port false, L.port true) ≤ 9 / 10 * 1 := by rw [b3]; unfold doorCutsLeastEnd; norm_num
    by_cases ha : L.port false ∈ U
    · refine ⟨_, ha, _, fun hb => all ?_, b2, low⟩
      refine Finset.eq_univ_iff_forall.2 fun v => ?_
      have : v ∈ (Finset.univ : Finset L.V) := Finset.mem_univ v
      rw [b1] at this
      rcases Finset.mem_insert.1 this with rfl | h
      exacts [ha, Finset.mem_singleton.1 h ▸ hb]
    · obtain ⟨v, hv⟩ := ne
      have : v ∈ (Finset.univ : Finset L.V) := Finset.mem_univ v
      rw [b1] at this
      rcases Finset.mem_insert.1 this with rfl | h
      · exact absurd hv ha
      · exact ⟨_, Finset.mem_singleton.1 h ▸ hv, _, ha, b2.symm, by rwa [Sym2.eq_swap]⟩
  have link : ∀ i, 0 < i → i < n + 1 → S i = {firstDoor (fun _ : Fin n => L) false i, firstDoor (fun _ : Fin n => L) true i} ∧ Y.G.Adj (firstDoor (fun _ : Fin n => L) false i) (firstDoor (fun _ : Fin n => L) true i) ∧
      Y.lo s(firstDoor (fun _ : Fin n => L) false i, firstDoor (fun _ : Fin n => L) true i) = 1 / 2 * doorCutsLeastEnd ∧ Y.hi s(firstDoor (fun _ : Fin n => L) false i, firstDoor (fun _ : Fin n => L) true i) = doorCutsLeastEnd := fun i i0 i1 => by
    obtain ⟨f, f1, f2, f3, f4⟩ := part i i0 i1
    rw [f1, f2, f3]
    refine ⟨?_, (f4 _ _).1.2 b2, (f4 _ _).2.1.trans b3, ((f4 _ _).2.2.trans b4).trans (by ring)⟩
    have : (Finset.univ : Finset L.V) = {L.port false, L.port true} := b1
    rw [this, Finset.map_insert, Finset.map_singleton]; rfl
  have parts : ∀ i ≤ n + 1, DoorCutsForceNest Y.G Y.lo Y.hi (S i) (firstDoor (fun _ : Fin n => L) false i) (firstDoor (fun _ : Fin n => L) true i) 1 (if 0 < i ∧ i < n + 1 then 66 else 0) := fun i hi' => by
    split_ifs with c
    · obtain ⟨e, ad, l, u⟩ := link i c.1 c.2
      rw [e]
      refine .old (.old (.link ad ?_ ?_ ?_ (by norm_num) ?_ ?_)) <;> simp only [l, u] <;> unfold doorCutsLeastEnd <;> try unfold fullCutsBand
      all_goals norm_num
    · rcases (by omega : i = 0 ∨ i = n + 1) with rfl | rfl
      · rw [A.first.1, ← A.first.2]; exact .old (.old (.node _ zero_le_one))
      · rw [A.last.1, ← A.last.2]; exact .old (.old (.node _ zero_le_one))
  have b : (1000000000000 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast big
  have nest := DoorCutsForceNest.row (t' := 0) K (by omega) le_rfl (by
    rw [doorCutsHeavy_sum]
    have c : (n : ℝ) = (n + 1 : ℕ) - 1 := by push_cast; ring
    rw [c]
    exact ⟨-(5 / 10000000000 * (n + 1 : ℕ)), by linarith, by linarith, by linarith, by linarith⟩) parts
  obtain ⟨a, ad⟩ := doorCutsForce_straight K.frame.cut fun i _ => ⟨by simp, by simp⟩
  have spans := fun i (hi' : i ≤ n + 1) => (parts i hi').price
  choose! _ d _ _ D using spans
  have span := DoorCutsForceSpan.row K a a ad D
  simp only [ite_true, Finset.sum_const_zero, zero_add, mul_one] at span
  have nodes : growthNodes (n + 1) S = Finset.univ := nodes
  rw [nodes, ← e0, ← e1] at nest span
  exact ⟨by rw [mul_one] at nest; exact nest, span, S, _, _, A, nodes, e0, e1, fun i i0 i1 => ⟨(link i i0 i1).1, (link i i0 i1).2.2.2⟩⟩

/-- **The upper level.**  For `n + 1, m + 1 ≥ 10^12`: a layout of the whole box; labels and prices for crossing of its parts that pay in the new way; and no way at all to read the box as a nested row of the older files. -/
theorem doorCutsLeast_tower {n m : ℕ} (hn : 10 ^ 12 ≤ n + 1) (hm : 10 ^ 12 ≤ m + 1) : let X := doorCutsLeastTower n m
    let _ : DecidableEq X.V := X.dec
    let _ : Fintype X.V := X.fin
    ∃ (S : ℕ → Finset X.V) (p q : ℕ → X.V), (∀ H', 9 / 5 * (4 * ((n + 1 : ℕ) : ℝ)) ≤ H' → DoorPairsLayout DoorManyCutsAny X.G X.lo X.hi (m + 1) S p q (fun _ => 9 / 5) (4 * ((n + 1 : ℕ) : ℝ)) (fun _ => .full) H') ∧
      growthNodes (m + 1) S = Finset.univ ∧ X.port false = p 0 ∧ X.port true = p (m + 1) ∧ (∀ i ≤ m + 1, DoorCutsForceNest X.G X.lo X.hi (S i) (p i) (q i) (9 / 5) 0) ∧
      (∃ d : ℕ → ℝ, (∀ i ≤ m + 1, DoorCutsForceSpan X.G X.lo X.hi (S i) (p i) (q i) (d i)) ∧ ∑ i ∈ Finset.range (m + 1 + 1), d i + ∑ _i ∈ Finset.range (m + 1 + 1), (9 / 5 : ℝ) ≤ (1 - 1 / 100000000) * ((m + 1 : ℕ) * (4 * ((n + 1 : ℕ) : ℝ)))) ∧
      ∀ H t, ¬ DoorCutsForceNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) H t := by
  intro X dX fX
  have bn : (1000000000000 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hn
  have bm : (1000000000000 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hm
  have o0 : (0 : ℝ) < 4 * (n + 1 : ℕ) := by linarith
  let Y := doorCutsLeastLow n
  let dY : DecidableEq Y.V := Y.dec
  let fY : Fintype Y.V := Y.fin
  let dZ : DecidableEq (missBox (fun _ : Fin m => Y) (4 * ((n + 1 : ℕ) : ℝ)) (fun _ => 1) fun _ => MissKind.full).V := X.dec
  let fZ : Fintype (missBox (fun _ : Fin m => Y) (4 * ((n + 1 : ℕ) : ℝ)) (fun _ => 1) fun _ => MissKind.full).V := X.fin
  obtain ⟨nest, span, S₁, p₁, q₁, A₁, nodes₁, f0, f1, link⟩ := doorCutsLeast_low hn
  obtain ⟨S, K, A, nodes, e0, e1, part⟩ := doorCutsLeast_box (M := m) (by omega) (Y := Y) o0 (fun h => by cases h) fun U ne all => by
    have nodes₁ : growthNodes (n + 1) S₁ = Finset.univ := nodes₁
    obtain ⟨x, hx, y, -, h1, h2, h3⟩ := A₁.conn U (by rw [nodes₁]; exact Finset.subset_univ _) ne (by rw [nodes₁]; exact all)
    exact ⟨x, hx, y, h1, h2, by linarith⟩
  have nodes : growthNodes (m + 1) S = Finset.univ := nodes
  have inner : ∀ i, 0 < i → i < m + 1 → DoorCutsForceNest X.G X.lo X.hi (S i) (firstDoor (fun _ : Fin m => Y) false i) (firstDoor (fun _ : Fin m => Y) true i) (9 / 5) 0 ∧
      DoorCutsForceSpan X.G X.lo X.hi (S i) (firstDoor (fun _ : Fin m => Y) false i) (firstDoor (fun _ : Fin m => Y) true i) (5 / 2 * (n + 1 : ℕ)) ∧
      ∃ (S' : ℕ → Finset X.V) (p' q' : ℕ → X.V), DoorCutsLeastHard X.G X.lo X.hi (n + 1) S' p' q' 1 70 ∧ S i = growthNodes (n + 1) S' ∧ firstDoor (fun _ : Fin m => Y) false i = p' 0 ∧ firstDoor (fun _ : Fin m => Y) true i = p' (n + 1) := fun i i0 i1 => by
    obtain ⟨f, g1, g2, g3, g4⟩ := part i i0 i1
    rw [g1, g2, g3]
    refine ⟨nest.copy f fun x _ y _ => ⟨(g4 x y).1, fun _ => (g4 x y).2⟩, span.copy f fun x _ y _ => ⟨(g4 x y).1, fun _ => (g4 x y).2⟩, _, _, _, doorCutsLeast_links_hard (A₁.copy f g4) hn fun j j0 j1 => ?_, ?_, congrArg f f0, congrArg f f1⟩
    · obtain ⟨a, b⟩ := link j j0 j1
      exact ⟨by rw [a, Finset.map_insert, Finset.map_singleton]; rfl, (g4 _ _).2.2.trans b⟩
    · exact (congrArg (Finset.map f) nodes₁.symm).trans (firstLinks_nodes_map f (n + 1) S₁)
  have ends : ∀ i ≤ m + 1, ¬ (0 < i ∧ i < m + 1) → ∃ v, S i = {v} ∧ firstDoor (fun _ : Fin m => Y) false i = v ∧ firstDoor (fun _ : Fin m => Y) true i = v := fun i hi' c => by
    rcases (by omega : i = 0 ∨ i = m + 1) with rfl | rfl
    exacts [⟨_, A.first.1, rfl, A.first.2.symm⟩, ⟨_, A.last.1, rfl, A.last.2.symm⟩]
  refine ⟨S, _, _, fun H' h => doorCutsLeast_relabel K (fun _ _ => by linarith) h, nodes, e0, e1, fun i hi' => ?_, ⟨fun i => if 0 < i ∧ i < m + 1 then 5 / 2 * (n + 1 : ℕ) else 0, fun i hi' => ?_, ?_⟩, fun H t N => ?_⟩
  · by_cases c : 0 < i ∧ i < m + 1
    · exact (inner i c.1 c.2).1
    · obtain ⟨v, a, b, c⟩ := ends i hi' c
      rw [a, b, c]; exact .old (.old (.node _ (by norm_num)))
  · dsimp only
    split_ifs with c
    · exact (inner i c.1 c.2).2.1
    · obtain ⟨v, a, b, c⟩ := ends i hi' c
      rw [a, b, c]; exact .node _
  · rw [doorCutsHeavy_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have z := mul_le_mul_of_nonneg_left bn (Nat.cast_nonneg (α := ℝ) (m + 1))
    push_cast at z bm bn ⊢
    linarith
  · have hard : DoorCutsLeastHard X.G X.lo X.hi (m + 1) S (firstDoor (fun _ : Fin m => Y) false) (firstDoor (fun _ : Fin m => Y) true) (4 * ((n + 1 : ℕ) : ℝ)) (7 * (n + 1 : ℕ)) := by
      refine ⟨A, hm, by linarith, fun i i0 i1 h t _ n => ?_, fun i i0 i1 s n => ?_, fun i i0 i1 d n => ?_, fun i i0 i1 h t _ n => ?_⟩ <;> obtain ⟨-, -, S', p', q', B, a, b, c⟩ := inner i i0 i1
      · exact B.not_heavy n a b c
      · have := B.row.price n a b c; linarith
      · have := B.row.crossing n a b c; linarith
      · have := (B.rooms n a b c).2; linarith
    have r := hard.rooms N nodes.symm e0 e1
    have z := mul_le_mul_of_nonneg_right bm (by linarith : (0 : ℝ) ≤ (n + 1 : ℕ))
    linarith [r.1, r.2]

/-- **Item (3): actual rows outside the older nests.**  For all `n + 1, m + 1 ≥ 10^12` the box `doorCutsLeastTower n m` is a nested row of this file.  It is none of `EstimatesDoorCutsForce`, hence none of the older files, **whatever bound and room it is given, and however its nodes are divided into parts**.
It is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it. -/
theorem doorCutsLeast_outside {n m : ℕ} (hn : 10 ^ 12 ≤ n + 1) (hm : 10 ^ 12 ≤ m + 1) : let X := doorCutsLeastTower n m
    @DoorCutsLeastNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) (9 / 5 * (4 * ((n + 1 : ℕ) : ℝ))) 0 ∧
      (∀ H t, ¬ @DoorCutsForceNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) H t) ∧
      (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  intro X
  let dX : DecidableEq X.V := X.dec
  let fX : Fintype X.V := X.fin
  have o0 : (0 : ℝ) < 4 * (n + 1 : ℕ) := by positivity
  obtain ⟨S, p, q, K, nodes, e0, e1, parts, ⟨d, D, l⟩, out⟩ := doorCutsLeast_tower hn hm
  have No : (0 : ℝ) ≤ (m + 1 : ℕ) * (4 * (n + 1 : ℕ)) := by positivity
  have nest := DoorCutsLeastNest.look (t := fun _ => 0) (t' := 0) (K _ le_rfl) (fun _ _ => by norm_num) le_rfl
    (doorCutsLeast_pays o0 (by omega) le_rfl (Finset.sum_nonneg fun i hi' => (D i (by have := Finset.mem_range.1 hi'; omega)).cross.nonneg) (Finset.sum_nonneg fun _ _ => by norm_num) l (by simp only [Finset.sum_const_zero]; linarith)) (fun i hi' => .old (parts i hi')) D
  rw [nodes, ← e0, ← e1] at nest
  have fine : DoorCutsLightFine X := doorCutsLight_fine_box (fun _ => doorCutsLight_fine_box (fun _ => doorCutsLight_fine_box (fun j => j.elim0) (by unfold doorCutsLeastEnd; norm_num) fun _ => rowLengths_one) one_pos fun _ => rowLengths_one) o0 fun _ => rowLengths_one
  refine ⟨nest, out, doorForced_solved_of fine.1 fine.2 (rowLengths_link _ _ _) fun {k} e {G lo hi} h1 h2 => ?_⟩
  have Z : DoorCutsLeastNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) (9 / 5 * (4 * ((n + 1 : ℕ) : ℝ))) 0 :=
    DoorCutsLeastNest.copy e.toEmbedding nest fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Z
  exact doorForced_plan_good (doorCutsLeast_nest Z).inner

/-- **What is left is strictly smaller than before**: an actual row at growth `19/10` over nested rows of `EstimatesDoorCutsForce` that was left there (all four conditions of `doorCutsForce_left`), but is not left here.  It is the row of `doorCutsLeast_outside`. -/
theorem doorCutsLeast_smaller {n m : ℕ} (hn : 10 ^ 12 ≤ n + 1) (hm : 10 ^ 12 ≤ m + 1) : let X := doorCutsLeastTower n m
    let _ : DecidableEq X.V := X.dec
    ∃ (S : ℕ → Finset X.V) (p q : ℕ → X.V) (o : ℝ), DoorPairsLayout DoorManyCutsAny X.G X.lo X.hi (m + 1) S p q (fun _ => 9 / 5) o (fun _ => .full) (19 / 10 * o) ∧ (∀ i ≤ m + 1, DoorCutsForceNest X.G X.lo X.hi (S i) (p i) (q i) (9 / 5) 0) ∧
      (5 * 10 ^ 8 < m + 1 ∧ ∑ _i ∈ Finset.range (m + 1 + 1), (0 : ℝ) < 120 * ((m + 1 : ℕ) * o) ∧
        (∀ s : ℕ → ℝ, (∀ i, i ≤ m + 1 → DoorCutsLightSpan X.G X.lo X.hi (S i) (p i) (q i) (s i)) → 1 / 5 * ((m + 1 : ℕ) * o) < ∑ i ∈ Finset.range (m + 1 + 1), s i) ∧
        ∀ d : ℕ → ℝ, (∀ i, i ≤ m + 1 → DoorCutsForceSpan X.G X.lo X.hi (S i) (p i) (q i) (d i)) → (m + 1 : ℕ) * o < 5 * ∑ i ∈ Finset.range (m + 1 + 1), d i ∨ (m + 1 : ℕ) * o < 10 * ∑ _i ∈ Finset.range (m + 1 + 1), (9 / 5 : ℝ)) ∧
      ¬ DoorCutsLeastLeft X.G X.lo X.hi (m + 1) S p q o := by
  intro X dX
  let fX : Fintype X.V := X.fin
  have bn : (1000000000000 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hn
  obtain ⟨S, p, q, K, nodes, e0, e1, parts, ⟨d, D, l⟩, out⟩ := doorCutsLeast_tower hn hm
  have K' := K (19 / 10 * (4 * ((n + 1 : ℕ) : ℝ))) (by linarith)
  refine ⟨S, p, q, _, K', parts, ?_, fun L => ?_⟩
  · refine (doorCutsForce_left (t := fun _ => 0) K' (by omega) le_rfl (fun _ _ => by norm_num) (fun _ _ => le_rfl) parts).resolve_left fun N => ?_
    rw [nodes, ← e0, ← e1] at N
    exact out _ _ N
  · exact absurd (L.cross (fun _ => 9 / 5) (fun _ => 0) d (fun i hi' => ⟨by norm_num, by linarith, le_rfl, .old (parts i hi')⟩) D) (not_lt.2 l)

end Tower

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsLeast
