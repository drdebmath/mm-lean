module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorAny

@[expose] public section

/-!
# Online exploration, variant `estimates`: runs of open cuts on both sides of one single link, in rows with inner cuts of all six kinds, at `ϑ = 2`, for any length and any depth

Hub task #7639 (continues #7636, `EstimatesDoorAny`, and #7605, `EstimatesDoorWalks`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that one more family of graphs cannot prove it at `ϑ = 2`.  No statement of this file is in the paper.

A cut is *open* if it is full, a pair or has three links (`ThreeOpen`).  A *run* is a sequence of open cuts side by side.  A *single link* is an inner cut `one`, a first cut `into`, or a last cut `out`; its end at a part with two ports is a *door*.

## Results

**Item (1) of the task, in full: the field `lone` of `DoorAnyOrder` is not needed** (`doorPairs_good`, `doorPairs_tree`, `doorPairs_levels`).  Inner runs, of any two lengths, may stand on both sides of one single link: node, run, door, single link, door, run, node.  The rest is as in `EstimatesDoorAny`: inner cuts
of all six kinds, any number of parts, parts of different lengths, depths and weights, growth `9/5`.  `EstimatesFullCuts.fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`.  Neither this constant nor the growth depends on a length or on the depth.  Every tree of `EstimatesDoorAny` is a tree of this file
(`doorPairs_tree_any`).  Two runs around one single link are a pattern of this file and, if both have an inner cut, not a `DoorAnyPattern` (`doorPairs_two`); boxes with such rows occur at every depth (`doorPairs_two_exists`).  No theorem shows that these boxes lie outside `DoorAnyTree`.

**The layers above a row, for any condition on the order.**  Nested rows, boxes, trees and levels are stated for an arbitrary condition `Ord`.  They need only `DoorPairsSound Ord`: a row with this order is a part if its parts are, and rows of full cuts are allowed.  A file that proves this for a weaker condition
gets the ratio, the trees, the levels and their existence from the theorems with the ending `_of`.

**What `DoorPairsOrder` still excludes.**
* A run with single links at both ends (`once`; item (2) of the task).
* An inner run that begins right after an inner `into` cut, or ends right before an inner `out` cut: a door without a link of its own (`before`, `after`; item (3)).

**Not reached.**  Items (2) and (3).  Neither a proof nor a family that forces `2` is known for these rows.

## Why it works

Cut the row at the node `b` behind the single link.  On one side is the link with the run before it.  It is read from `b`, and its walk has `11/20 o` to spare (`doorPairs_head`; the numbers are those of `doorWalks_numbers` with the gain of the link kept, `doorPairs_numbers`).  On the other side is a run that begins at
the door `b` without a link.  In the graph with one more node, linked to `b` by a link `[o, o]` (`doorRunsGraph`), it is a run behind a single link (`doorPairs_layout`), so its numbers are known.  A plan in this graph becomes a plan in the old graph if the new node is read as `b` (`doorPairsStrip`, `doorPairs_strip`), and offline
the new link costs `o` on a walk and `2 o` on a round trip (`doorPairs_down`).  What remains is a walk that lacks at most `9/20 o` (`doorPairs_tail`).  Together `1/10 o` is left, more than the `6/10^5 o` that a block needs (`DoorPairsBlock.series`).

This count does not reach item (2): a run with two doors has no node at which to cut, and there the two losses use up what one link gains.  This is a remark, not a theorem.

`doorPairs_good` goes through the row as `DoorAnyLayout.good` does.  Its one new case is a run that ends at a door while a second run begins behind the same link.  By `once` the second run ends at a node, so both runs with the link are one block.

## Status

"Links" are links with both ends of their interval in `[o, 2 (1 + 10^-10) o]`, `o > 0`.  "Sound" is `DoorPairsSound Ord`.  "Growth" is `9/5 ≤ o 0` and `9/5 o n ≤ o (n + 1)`.  There are no computations in this file.

| Source | Lean | Status |
|---|---|---|
| (none) walks and plans of a graph in the graph with one more node | `doorPairs_weight_some`, `doorPairs_lift` | PROVED (hypotheses: none for the first; for the second a `GrowthPlan` on `S`, and `B` contains the copy of `S`) |
| (none) a walk without the new node: ends, nodes, prefixes | `doorPairs_strip_head`, `doorPairs_strip_last`, `doorPairs_strip_mem`, `doorPairs_strip_prefix` | PROVED (hypotheses: none; for the last one list is a prefix of the other) |
| (none) a walk without the new node: links, weight, number of passes | `doorPairs_link_cases`, `doorPairs_strip_chain`, `doorPairs_strip_weight`, `doorPairs_pass_ge` | PROVED (hypotheses: neighbours in the list are linked in `doorRunsGraph G c`, for the second and third inside the copy of `B`; further ones as in the statements) |
| (none) plans, and closed tours, without the new link | `doorPairs_strip`, `doorPairs_down` | PROVED (hypotheses: for the first `0 ≤ o`, `c ∈ B`, a `GrowthPlan` in the longer row, every walk that it may use passes the new link at least `n` times, the nodes of `T` are visited; for the second `c, b ∈ T`, `c ≠ b`, and a `ClosedPart` of the longer row from `none` to `b`) |
| (none) numbers of a single link and a run, with `3/5 o` to spare | `doorPairs_numbers` | PROVED (hypotheses: `DoorWalksLayout`; parts `FullCutsPart` for two sets of numbers; inner parts `OneSidedMixInv`, with two ports; the end parts cost nothing) |
| (none) door blocks: from the other end; two in series | `DoorPairsBlock.flip`, `DoorPairsBlock.series` | PROVED (hypotheses: `DoorPairsBlock`; for the second `o > 0`, reserves with sum `≥ 6/10^5 o`, one common node, edges between the two only at this node) |
| (none) a single link and a run up to a node: reserve `11/20 o` | `doorPairs_head`, `doorPairs_link_run` | PROVED (hypotheses: `DoorWalksLayout`, inner parts `OneSidedMixGood` with two ports, end parts single nodes; the second is this inside a row, under the hypotheses of `doorAny_run` with a single link at `c`) |
| (none) a run from a door without a link up to a node: reserve `-9/20 o` | `doorPairs_layout`, `doorPairs_part`, `doorPairs_tail`, `doorPairs_door_run` | PROVED (hypotheses: `DoorRunsLayout` with open cuts, for the first at least one cut and ports inside the parts, for the third at least two cuts, parts `OneSidedMixGood` with two ports, the last a single node; `FullCutsPart` for the second; the fourth is the third inside a row: `D ≥ 1`, parts `0, …, D` good at `o > 0`, disjoint, with two ports, open cuts, links, edges only between ports of neighbouring parts, `h` outside and linked to both ports of part `D` only) |
| (none) the two ports of a cut may change names | `doorPairs_cut_swap` | PROVED (hypothesis: `MissCut G p q i κ`) |
| (none) the order of `EstimatesDoorAny` is stronger | `doorPairs_order_any` | PROVED (hypothesis: `DoorAnyOrder M k`) |
| (none) **item (1)**: a row with runs on both sides of one single link is a part | `doorPairs_good`, `doorPairs_sound` | PROVED (hypotheses of the first: `OneSidedMixSpan`, that is `0 < ℓ ≤ u ≤ 201/100 ℓ`; `DoorPairsLayout DoorPairsOrder`, that is `MissFrame` with one lower end `o`, upper ends `≤ 2 (1 + 10^-10) o`, `H i ≤ o`, `9/5 o ≤ H'`, two ports at inner parts, order with `before`, `after`, `once`; parts `OneSidedMixGood`; none for the second) |
| (none) nested rows, any `Ord`: parts; ratio at most `2 - 1/(1.5 · 10^11)` | `DoorPairsNest.good`, `doorPairs_global`, `doorPairs_nested_of` | PROVED (hypotheses: sound; `OneSidedMixSpan` and `DoorPairsNest Ord`, together `DoorPairsNested Ord`) |
| (none) nested rows, any `Ord`: ports, copies, the older layout | `DoorPairsNest.mem`, `DoorPairsNest.copy`, `DoorPairsLayout.old` | PROVED (hypotheses: `DoorPairsNest Ord`; for `copy` also `f` keeps links and intervals on `S`; `DoorPairsLayout Ord` for the last) |
| (none) a row of boxes: its intervals and its layout | `doorPairs_box_range`, `doorPairs_box_layout` | PROVED (hypotheses: `o > 0`, lower ends in `[o, (1 + 10^-10) o]`; for the first the intervals of the boxes are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`; for the second boxes with two ports, `DoorPairsPattern Ord`, `9/5 o ≤ o'`) |
| (none) boxes, any `Ord`: a row of good boxes; the other end; copies | `doorPairs_box`, `DoorPairsBox.flip`, `DoorPairsBox.chain`, `DoorPairsBox.nested` | PROVED (hypotheses: `DoorPairsBox Ord`; for the first `o > 0`, lower ends in `[o, (1 + 10^-10) o]`, `DoorPairsPattern Ord`, `9/5 o ≤ o'`; for `chain` an equivalence with `Fin m` that matches graphs and intervals; for `nested` a `FirstCopy`) |
| (none) a box is an instance of the model if its copies have walks from port to port through all nodes | `doorPairs_known_of` | PROVED (hypotheses: these walks; intervals `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`; two ports; some interval is `[ℓ, 2 ℓ]`) |
| (none) boxes are instances of the model, any `Ord` | `DoorPairsBox.known` | PROVED (hypotheses: sound; `DoorPairsBox Ord`; some interval is `[ℓ, 2 ℓ]`) |
| (none) trees, any `Ord` | `DoorPairsTree.good`, `DoorPairsTree.mono`, `doorPairs_tree_of` | PROVED (hypotheses: `DoorPairsTree Ord`; for the second `Ord` implies `Ord'`; for the third sound) |
| (none) levels, any `Ord`: they are trees, have `n + 2` nodes, are solved, exist | `DoorPairsLevels.tree`, `doorPairs_card`, `doorPairs_levels_of`, `doorPairs_exists_of` | PROVED (hypotheses: `DoorPairsLevels Ord`, but not for the last; sound and growth, but not for the second; for the last also `M ≥ 1`, all lengths `≥ 1`, `DoorPairsPattern Ord` for every row) |
| (none) **item (1)**: trees and levels without the field `lone` | `doorPairs_tree`, `doorPairs_levels` | PROVED (hypotheses: `DoorPairsTree DoorPairsOrder`; growth and `DoorPairsLevels DoorPairsOrder`) |
| (none) the trees of `EstimatesDoorAny` are trees of this file | `doorPairs_tree_any` | PROVED (hypothesis: `DoorAnyTree`) |
| (none) the new rows are allowed, are new as patterns, and occur at every depth | `doorPairs_two`, `doorPairs_two_exists` | PROVED (hypotheses: first and last cut full, cut `j` a single link, `0 < j < M`, all other cuts open; new if `2 ≤ j` and `j + 2 ≤ M`; growth for the second) |
| (none) no family of these instances proves row E2 at `ϑ = 2` | `doorPairs_no_family_of`, `doorPairs_no_family` | PROVED (hypotheses: the lower bound itself; for the first also sound) |
| (none) item (2), a run with single links at both ends | none | NOT STATED |
| (none) item (3), a run at a door without a link of its own, next to an inner `into` or `out` cut | none | NOT STATED (`doorPairs_tail` has such a run only as one half of a block with the link) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* The growth is only a lower bound, at least `9/5`: `9/5 ≤ o 0` and `9/5 o n ≤ o (n + 1)`.  No theorem here treats a slower growth.
* Every link has both ends of its interval in `[o, 2 (1 + 10^-10) o]`: the `10^-10` band above `o`.  No theorem here treats a link outside this band.
* No theorem puts the new boxes (with two runs around one single link, both inner) outside `DoorAnyTree`: `doorPairs_two` only says they are not a `DoorAnyPattern`, and `doorPairs_tree_any` goes the other way, from `DoorAnyTree` to `DoorPairsTree`.
* Items (2) and (3): a run with single links at both ends, and a run at a door without a link of its own next to an inner `into` or `out` cut.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorPairs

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

/-! ## Plans in the graph with one more node -/

section Plans

variable {V : Type} {G : SimpleGraph V} {c : V} {lo hi w : Sym2 V → ℝ} {o : ℝ} {S B T : Finset V}

/-- The weight of a walk through old nodes. -/
theorem doorPairs_weight_some (w : Sym2 (Option V) → ℝ) : ∀ l : List V, walkWeight w (l.map some) = walkWeight (doorRunsDown w) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := doorPairs_weight_some w (b :: l)
    simp only [List.map_cons, walkWeight] at this ⊢
    rw [this]; rfl

/-- **A plan stays a plan in the longer row.** -/
theorem doorPairs_lift {a b : V} {C : (Sym2 V → ℝ) → ℝ} (P : GrowthPlan G S (GrowthOk G S lo hi) a b S C) {B : Finset (Option V)} (hB : S.map Function.Embedding.some ⊆ B) :
    GrowthPlan (doorRunsGraph G c) B (GrowthOk (doorRunsGraph G c) B (doorRunsUp o lo) (doorRunsUp o hi)) (some a) (some b) (S.map Function.Embedding.some) fun w => C (doorRunsDown w) := by
  obtain ⟨W, w1, w2⟩ := P
  have mem : ∀ {x}, x ∈ S → some x ∈ B := fun hx => hB (Finset.mem_map_of_mem _ hx)
  refine ⟨fun w => (W (doorRunsDown w)).map some, fun w w' => ?_, fun w => ?_⟩
  · rcases w1 (doorRunsDown w) (doorRunsDown w') with h | ⟨l, e, h1, h2, ⟨x, hx, hxe⟩, h3⟩
    · exact Or.inl (congrArg _ h)
    · exact Or.inr ⟨l.map some, e.map some, h1.map some, h2.map some, ⟨some x, List.mem_map_of_mem hx, Sym2.mem_map.2 ⟨x, hxe, rfl⟩⟩, h3⟩
  · obtain ⟨u1, u2, u3⟩ := w2 (doorRunsDown w)
    refine ⟨⟨by simp [u1.head], by simp [List.getLast?_map, u1.last], ?_, fun v hv => ?_⟩, fun v hv => ?_, fun hw => ?_⟩
    · rw [List.isChain_map]; exact u1.chain.imp fun x y h => ⟨doorRuns_adj.2 h.1, mem h.2.1, mem h.2.2⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      exact mem (u1.sub x hx)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hv
      exact List.mem_map_of_mem (u2 x hx)
    · rw [doorPairs_weight_some]
      refine u3 fun x y h => ?_
      have := hw (some x) (some y) ⟨doorRuns_adj.2 h.1, mem h.2.1, mem h.2.2⟩
      rwa [doorRuns_up_some, doorRuns_up_some] at this

variable [DecidableEq V]

/-- **The walk without the new node**: `none` is read as the door `c`, and the robot does not stay at a node. -/
def doorPairsStrip (c : V) : List (Option V) → List V
  | [] => []
  | [x] => [x.getD c]
  | x :: y :: l => if x.getD c = y.getD c then doorPairsStrip c (y :: l) else x.getD c :: doorPairsStrip c (y :: l)

/-- How often the walk passes the new link. -/
def doorPairsPass (c : V) : List (Option V) → ℕ
  | x :: y :: l => (if x.getD c = y.getD c then 1 else 0) + doorPairsPass c (y :: l)
  | _ => 0

theorem doorPairs_strip_head : ∀ (l : List (Option V)) (x : Option V), ∃ l', doorPairsStrip c (x :: l) = x.getD c :: l'
  | [], x => ⟨[], rfl⟩
  | y :: l, x => by
    obtain ⟨l', h⟩ := doorPairs_strip_head l y
    rw [doorPairsStrip]
    split_ifs with e
    · exact ⟨l', by rw [h, e]⟩
    · exact ⟨_, rfl⟩

theorem doorPairs_strip_last : ∀ l : List (Option V), (doorPairsStrip c l).getLast? = l.getLast?.map fun x => x.getD c
  | [] => rfl
  | [x] => rfl
  | x :: y :: l => by
    have h := doorPairs_strip_last (y :: l)
    obtain ⟨l', e⟩ := doorPairs_strip_head (c := c) l y
    rw [doorPairsStrip, List.getLast?_cons_cons, ← h]
    split_ifs with u
    · rfl
    · rw [e, List.getLast?_cons_cons]

theorem doorPairs_strip_mem {v : V} : ∀ l : List (Option V), v ∈ doorPairsStrip c l ↔ ∃ x ∈ l, x.getD c = v
  | [] => by simp [doorPairsStrip]
  | [x] => by simp [doorPairsStrip, eq_comm]
  | x :: y :: l => by
    have h := doorPairs_strip_mem (v := v) (y :: l)
    rw [doorPairsStrip]
    split_ifs with e
    · rw [h]
      constructor
      · rintro ⟨z, hz, hv⟩; exact ⟨z, List.mem_cons_of_mem _ hz, hv⟩
      · rintro ⟨z, hz, hv⟩
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [⟨y, List.mem_cons_self, e ▸ hv⟩, ⟨z, hz, hv⟩]
    · rw [List.mem_cons, h]
      constructor
      · rintro (rfl | ⟨z, hz, hv⟩)
        exacts [⟨x, List.mem_cons_self, rfl⟩, ⟨z, List.mem_cons_of_mem _ hz, hv⟩]
      · rintro ⟨z, hz, hv⟩
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [Or.inl hv.symm, Or.inr ⟨z, hz, hv⟩]

theorem doorPairs_strip_prefix (c : V) : ∀ {l l' : List (Option V)}, l <+: l' → doorPairsStrip c l <+: doorPairsStrip c l'
  | [], _, _ => List.nil_prefix
  | [x], l', h => by
    obtain ⟨t, rfl⟩ := h
    obtain ⟨t', e⟩ := doorPairs_strip_head (c := c) t x
    exact ⟨t', by rw [List.singleton_append, e]; rfl⟩
  | x :: y :: l, l', h => by
    obtain ⟨t, rfl⟩ := h
    have := doorPairs_strip_prefix c (List.prefix_append (y :: l) t)
    rw [List.cons_append, List.cons_append, doorPairsStrip, doorPairsStrip]
    rw [List.cons_append] at this
    split_ifs with e
    · exact this
    · exact List.cons_prefix_cons.2 ⟨rfl, this⟩

omit [DecidableEq V] in
/-- The two sorts of links: the new one, and the old ones. -/
theorem doorPairs_link_cases {x y : Option V} (h : (doorRunsGraph G c).Adj x y) : (x.getD c = y.getD c ∧ ((x = none ∧ y = some c) ∨ (x = some c ∧ y = none))) ∨ (x.getD c ≠ y.getD c ∧ ∃ a b, x = some a ∧ y = some b ∧ G.Adj a b) := by
  rcases h with ⟨a, b, rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inr ⟨h.ne, a, b, rfl, rfl, h⟩, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩]

theorem doorPairs_strip_chain : ∀ l : List (Option V), l.IsChain (BranchLink (doorRunsGraph G c) (insert none (B.map Function.Embedding.some))) → (doorPairsStrip c l).IsChain (BranchLink G B)
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton _
  | x :: y :: l, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    have ih := doorPairs_strip_chain (y :: l) h2
    obtain ⟨l', e⟩ := doorPairs_strip_head (c := c) l y
    rw [doorPairsStrip]
    split_ifs with u
    · exact ih
    · rw [e] at ih ⊢
      rcases doorPairs_link_cases h1.1 with ⟨v, -⟩ | ⟨-, a, b, rfl, rfl, hab⟩
      · exact absurd v u
      · exact List.isChain_cons_cons.2 ⟨⟨hab, by simpa using h1.2.1, by simpa using h1.2.2⟩, ih⟩

theorem doorPairs_strip_weight : ∀ l : List (Option V), l.IsChain (BranchLink (doorRunsGraph G c) (insert none (B.map Function.Embedding.some))) →
    walkWeight (doorRunsUp o w) l = walkWeight w (doorPairsStrip c l) + doorPairsPass c l * o
  | [], _ => by simp [walkWeight, doorPairsStrip, doorPairsPass]
  | [x], _ => by simp [walkWeight, doorPairsStrip, doorPairsPass]
  | x :: y :: l, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    have ih := doorPairs_strip_weight (y :: l) h2
    obtain ⟨l', e⟩ := doorPairs_strip_head (c := c) l y
    rw [doorPairsStrip, doorPairsPass, walkWeight, ih]
    rcases doorPairs_link_cases h1.1 with ⟨v, u⟩ | ⟨v, a, b, rfl, rfl, hab⟩
    · have : doorRunsUp o w s(x, y) = o := by rcases u with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      rw [ite_eq_left v, ite_eq_left v, this]; push_cast; ring
    · rw [ite_eq_right v, ite_eq_right v, e, walkWeight, doorRuns_up_some]
      simp only [Option.getD_some]; push_cast; ring

/-- **How often the new link is passed at least.** -/
theorem doorPairs_pass_ge : ∀ l : List (Option V), l.IsChain (doorRunsGraph G c).Adj →
    (∀ b, l.getLast? = some (some b) → (l.head? = some none → 1 ≤ doorPairsPass c l) ∧ (l.head? ≠ some none → none ∈ l → 2 ≤ doorPairsPass c l)) ∧
      (l.getLast? = some none → (l.head? ≠ some none → 1 ≤ doorPairsPass c l) ∧ (l.head? = some none → ∀ v, some v ∈ l → 2 ≤ doorPairsPass c l))
  | [], _ => by simp
  | [x], _ => by cases x <;> simp
  | x :: y :: l, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    obtain ⟨i1, i2⟩ := doorPairs_pass_ge (y :: l) h2
    rw [List.getLast?_cons_cons]
    simp only [List.head?_cons, Option.some_inj, ne_eq] at i1 i2 ⊢
    rw [doorPairsPass]
    rcases doorPairs_link_cases h1 with ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨v, a, b, rfl, rfl, hab⟩
    · rw [ite_eq_left v]
      refine ⟨fun b hb => ⟨fun _ => by omega, fun h => absurd rfl h⟩, fun hb => ⟨fun h => absurd rfl h, fun _ _ _ => ?_⟩⟩
      have := (i2 hb).1 (by simp)
      omega
    · rw [ite_eq_left v]
      refine ⟨fun b hb => ⟨fun h => by simp at h, fun _ _ => ?_⟩, fun hb => ⟨fun _ => by omega, fun h => by simp at h⟩⟩
      have := (i1 b hb).1 rfl
      omega
    · rw [ite_eq_right v, zero_add]
      refine ⟨fun b' hb => ⟨fun h => by simp at h, fun _ hn => ?_⟩, fun hb => ⟨fun _ => (i2 hb).1 (by simp), fun h => by simp at h⟩⟩
      exact (i1 b' hb).2 (by simp) (by simpa using hn)

/-- **A plan in the longer row without its detour to the new node**: the new link is passed at least `n` times. -/
theorem doorPairs_strip {x y : Option V} {U : Finset (Option V)} {C : (Sym2 (Option V) → ℝ) → ℝ} {n : ℕ} (o0 : 0 ≤ o) (hc : c ∈ B)
    (P : GrowthPlan (doorRunsGraph G c) (insert none (B.map Function.Embedding.some)) (GrowthOk (doorRunsGraph G c) (insert none (B.map Function.Embedding.some)) (doorRunsUp o lo) (doorRunsUp o hi)) x y U C)
    (hn : ∀ l : List (Option V), l.IsChain (doorRunsGraph G c).Adj → l.head? = some x → l.getLast? = some y → (∀ v ∈ U, v ∈ l) → n ≤ doorPairsPass c l) (hT : ∀ v ∈ T, some v ∈ U) :
    GrowthPlan G B (GrowthOk G B lo hi) (x.getD c) (y.getD c) T fun w => C (doorRunsUp o w) - n * o := by
  obtain ⟨W, w1, w2⟩ := P
  refine ⟨fun w => doorPairsStrip c (W (doorRunsUp o w)), fun w w' => ?_, fun w => ?_⟩
  · rcases w1 (doorRunsUp o w) (doorRunsUp o w') with h | ⟨l, e, h1, h2, ⟨x, hx, hxe⟩, h3⟩
    · exact Or.inl (congrArg _ h)
    · refine Or.inr ?_
      induction e with | _ a b =>
      cases a with
      | none => simp at h3
      | some a =>
        cases b with
        | none => simp at h3
        | some b =>
          rw [doorRuns_up_some, doorRuns_up_some] at h3
          refine ⟨_, s(a, b), doorPairs_strip_prefix c h1, doorPairs_strip_prefix c h2, ⟨x.getD c, (doorPairs_strip_mem l).2 ⟨x, hx, rfl⟩, ?_⟩, h3⟩
          rcases Sym2.mem_iff.1 hxe with rfl | rfl <;> simp
  · obtain ⟨u1, u2, u3⟩ := w2 (doorRunsUp o w)
    refine ⟨⟨?_, by rw [doorPairs_strip_last, u1.last]; rfl, doorPairs_strip_chain _ u1.chain, fun v hv => ?_⟩, fun v hv => (doorPairs_strip_mem _).2 ⟨some v, u2 _ (hT v hv), rfl⟩, fun hw => ?_⟩
    · obtain ⟨t, ht⟩ : ∃ t, W (doorRunsUp o w) = x :: t := List.head?_eq_some_iff.1 u1.head
      obtain ⟨t', e⟩ := doorPairs_strip_head (c := c) t x
      show (doorPairsStrip c (W (doorRunsUp o w))).head? = _
      rw [ht, e]; rfl
    · obtain ⟨z, hz, rfl⟩ := (doorPairs_strip_mem _).1 hv
      have := u1.sub z hz
      cases z with
      | none => exact hc
      | some z => simpa using this
    · have a := u3 (doorRuns_ok hw)
      rw [doorPairs_strip_weight _ u1.chain] at a
      have b : (n : ℝ) ≤ doorPairsPass c (W (doorRunsUp o w)) := by exact_mod_cast hn _ (u1.chain.imp fun _ _ h => h.1) u1.head u1.last u2
      have := mul_le_mul_of_nonneg_right b o0
      linarith

/-- **Closed tours of the longer row and of the run**, offline: a walk passes the new link once, closed tours twice. -/
theorem doorPairs_down {b : V} {X C D : (Sym2 (Option V) → ℝ) → ℝ} (hc : c ∈ T) (hb : b ∈ T) (ne : c ≠ b)
    (P : ClosedPart (doorRunsGraph G c) (doorRunsUp o lo) (doorRunsUp o hi) (insert none (T.map Function.Embedding.some)) none (some b) X C D) :
    ClosedPart G lo hi T c b (fun w => X (doorRunsUp o w) - o) (fun w => C (doorRunsUp o w) - 2 * o) fun w => D (doorRunsUp o w) - 2 * o := by
  refine ⟨hc, hb, fun w hw μ U ho => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩
  · obtain ⟨u1, -⟩ := doorRuns_use (n := 1) hc one_ne_zero U (fun _ => iff_of_false (by decide) (Nat.not_even_iff_odd.2 ho)) fun e => absurd e ne
    have low := P.walk _ (doorRuns_ok hw) _ u1 ((doorRuns_deg_none hc).symm ▸ odd_one)
    rw [doorRuns_cost hc] at low
    push_cast at low; linarith
  all_goals
    obtain ⟨u1, u2⟩ := doorRuns_use (n := 2) hc two_ne_zero U (fun _ => iff_of_true even_two E) fun _ => even_two
  · have low := P.round _ (doorRuns_ok hw) _ u1 ((doorRuns_deg_none hc).symm ▸ even_two) (u2 J)
    rw [doorRuns_cost hc] at low
    push_cast at low; linarith
  · have low := P.split _ (doorRuns_ok hw) _ u1 ((doorRuns_deg_none hc).symm ▸ even_two)
    rw [doorRuns_cost hc] at low
    push_cast at low; linarith

end Plans

/-! ## Two runs that share one single link -/

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A Ah L g κ : ℕ → ℝ} {Y Yh : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ} {k : ℕ → MissKind}

/-- **The numbers of a single link and a run, with what is left of the link** (compare `doorWalks_numbers`): the walk gains `3/5 o` more than the round trips cost. -/
theorem doorPairs_numbers (K : DoorWalksLayout G lo hi (M + 1) S p q o k)
    (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) (Q : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (Ah i) (L i) (g i) (κ i) o (Yh i))
    (mid : ∀ j < M, OneSidedMixInv o (L (j + 1)) (g (j + 1)) (κ (j + 1))) (ends : ∀ i, (i = 0 ∨ i = M + 1) → L i = 0 ∧ g i = 0 ∧ κ i = 0) (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) :
    ∃ L' g' κ' Y' Yh', FullCutsPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (fullCutsAll (M + 1) A o) L' g' κ' (9 / 5 * o) Y' ∧
      FullCutsPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (fullCutsAll (M + 1) Ah o) L' g' κ' (9 / 5 * o) Yh' ∧
      (0 ≤ L' ∧ 2 / 100000 * L' + 3 / 5 * o + (M * o + o) / 900000000 ≤ g' ∧ 3 / 100000 * (L' - max 0 κ' / 2) + 3 / 5 * o + (M * o + o) / 900000000 ≤ g') ∧
      (∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → Y' w ≤ Yh' w + ∑ i ∈ Finset.range (M + 1 + 1), (Y i w - Yh i w) ∧ Yh' w ≤ ∑ i ∈ Finset.range (M + 1 + 1), Yh i w + 26 / 10 * (M * o + o)) ∧
      (o ≤ κ' ∨ Y' = missLow G (M + 1) p q (9 / 5 * o) (fun _ => o) Y ∧ Yh' = missLow G (M + 1) p q (9 / 5 * o) (fun _ => o) Yh ∧ κ' = max (-(9 / 5 * o)) (M * o + o - ∑ j ∈ Finset.range M, max 0 (-κ (j + 1)) - 4 * o)) := by
  have h0 : 0 < o := K.pos
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have Mo : 0 ≤ M * o := by positivity
  have up : 2 * fullCutsBand * o ≤ 201 / 100 * o := by unfold fullCutsBand; linarith
  have eN : ((M + 1 : ℕ) : ℝ) * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o + o) := by unfold fullCutsBand; push_cast; ring
  have eN' : ((M + 1 : ℕ) : ℝ) * o = M * o + o := by push_cast; ring
  obtain ⟨z1, z2, z3⟩ := ends 0 (Or.inl rfl)
  obtain ⟨z4, z5, z6⟩ := ends (M + 1) (Or.inr rfl)
  have e0 : 13 / 20 * o ≤ rowLengthsGain o (2 * fullCutsBand * o) 0 0 := by linarith [(rowLengths_gain_ge o 0 0).2]
  set Γ : ℝ := ∑ j ∈ Finset.range M, rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range M, max 0 (-κ (j + 1)) with hD
  set E : ℝ := ∑ j ∈ Finset.range M, rowLengthsLoss (M + 1) o L g κ (j + 1) with hE
  have s1 : 13 / 20 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) := by
    rw [Finset.sum_range_succ', z1, z2]; linarith
  have s2 : 13 / 20 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) := by
    rw [Finset.sum_range_succ, z4, z5]; linarith
  have s3 : ∑ j ∈ Finset.range (M + 1 + 1), max 0 (-κ j) = D := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', z3, z6]; simp [hD]
  have s4 : ∑ j ∈ Finset.range (M + 1 + 1), rowLengthsLoss (M + 1) o L g κ j = E := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp [hE, rowLengthsLoss, RowLengthsOdd]
  -- what the parts between the ends gain together
  have f1 : (2 / 100000 - 63 / 100000000000) * (M * o) + 1 / 1000000 * E ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => (2 / 100000 - 63 / 100000000000) * o + 1 / 1000000 * rowLengthsLoss (M + 1) o L g κ (j + 1)) fun j hj => by
      have J := mid j (Finset.mem_range.1 hj)
      show _ ≤ rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1))
      unfold rowLengthsLoss
      split_ifs with u
      · exact J.gain_odd h0 u.2
      · rw [mul_zero, add_zero]; exact J.gain h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have f2 : 17 / 1000000 * (M * o) + 15 / 1000000 * D ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => 17 / 1000000 * o + 15 / 1000000 * max 0 (-κ (j + 1))) fun j hj => (mid j (Finset.mem_range.1 hj)).gain_gap h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have E0 : 0 ≤ E := Finset.sum_nonneg fun j hj => by
    have := (mid j (Finset.mem_range.1 hj)).1
    unfold rowLengthsLoss; split_ifs <;> linarith
  have D0 : 0 ≤ D := Finset.sum_nonneg fun j _ => le_max_left _ _
  have cuts : ∀ w, ∑ j ∈ Finset.range (M + 1), missCut G p q (9 / 5 * o) (fun _ => o) j w ≤ 2 * (M * o + o) := fun w => by
    refine (Finset.sum_le_card_nsmul _ _ (2 * o) fun j _ => (min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  by_contra hn
  -- the least-link bound; `b o` is what the full cuts save on a round trip
  have light : ∀ b : ℝ, 0 ≤ b → b ≤ ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) → 0 ≤ (1 + 1 / 4000000000) * (M * o + o) - b * o →
      2 / 100000 * ((1 + 1 / 4000000000) * (M * o + o) - b * o + 4 * o) + 3 / 5 * o + (M * o + o) / 900000000 ≤ 13 / 20 * o + Γ → False := fun b b0 hb l0 key => by
    have hb' := mul_le_mul_of_nonneg_right hb h0.le
    have b1 := mul_nonneg b0 h0.le
    have N := fun {A : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) =>
      doorWalks_light (g' := 13 / 20 * o + Γ) (κ' := max (-(9 / 5 * o)) (M * o + o - D - 4 * o)) (L' := (1 + 1 / 4000000000) * (M * o + o) - b * o + 4 * o) K P (by linarith) s1 s2 (by linarith)
        (by rw [eN, eN']; linarith) (le_max_left _ _) ((max_choice _ _).imp id fun e => by rw [e, s3, eN'])
    refine hn ⟨_, _, _, _, _, N P, N Q, ⟨by linarith, key, ?_⟩, fun w _ => ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · linarith [le_max_right (-(9 / 5 * o)) (M * o + o - D - 4 * o), le_max_right 0 (max (-(9 / 5 * o)) (M * o + o - D - 4 * o))]
    · unfold missLow; rw [Finset.sum_sub_distrib]; linarith
    · unfold missLow; linarith [cuts w]
  by_cases hM : M < 1000
  · have : (M : ℝ) * o ≤ 1000 * o := mul_le_mul_of_nonneg_right (by exact_mod_cast hM.le) h0.le
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  have big : 1000 * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hM) h0.le
  by_cases hs : ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) ≤ ((M + 1 : ℕ) : ℝ) / 8000
  swap
  · have e : ((M + 1 : ℕ) : ℝ) / 8000 * o = (M * o + o) / 8000 := by rw [← eN']; ring
    exact light _ (by positivity) (not_le.1 hs).le (by rw [e]; linarith) (by rw [e]; linarith)
  by_cases hl : E ≤ (M * o + o) / 400
  swap
  · have hl := not_le.1 hl
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  -- a long run with few full cuts, in which few parts do not fit
  have N := fun {A : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) =>
    doorWalks_long (g' := 149 / 10000 * (M * o + o) - 5 * o) (κ' := 4875 / 10000 * (M * o + o) - 4 * o) (L' := (1 + 1 / 4000000000) * (M * o + o) + (M * o + o) / 200 + 4 * o)
      K P ne hs (by rw [s4, eN']; exact hl) z3.ge z6.ge (by linarith) (le_of_eq (by rw [← eN']; ring)) (by linarith) (by rw [eN, eN']; linarith) (by linarith) (le_of_eq (by rw [← eN']; ring))
  have κ0 : 0 ≤ 4875 / 10000 * (M * o + o) - 4 * o := by linarith
  have κ1 : o ≤ 4875 / 10000 * (M * o + o) - 4 * o := by linarith
  refine hn ⟨_, _, _, _, _, N P, N Q, ⟨by linarith, by linarith, by rw [max_eq_right κ0]; linarith⟩, fun w hw => ⟨?_, ?_⟩, Or.inl κ1⟩
  · refine rowLengths_shift (a := fun i => Y i w - Yh i w) fun i _ => ?_
    simp only [rowLengthsLow]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have u0 : ∀ i, 0 ≤ portKap (M + 1) o i ∧ portKap (M + 1) o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
    have a := rowLengths_shift (G := G) (p := p) (q := q) (H' := 9 / 5 * o) (ω := fun _ => o) (w := w) (X := rowLengthsLow (M + 1) o L g κ Yh) (C := fun i w => rowLengthsLow (M + 1) o L g κ Yh i w + portKap (M + 1) o i)
      (D := fun i w => rowLengthsLow (M + 1) o L g κ Yh i w + portKap (M + 1) o i) (X' := Yh) (C' := fun i w => Yh i w + portKap (M + 1) o i) (D' := fun i w => Yh i w + portKap (M + 1) o i) (a := fun _ => 0) (N := M + 1) fun i _ => by
        classical
        have : (0 : ℝ) ≤ if RowLengthsOdd (M + 1) o L g κ i then 13 / 10 * o else 0 := by split_ifs <;> linarith
        simp only [rowLengthsLow]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    have b := fullCuts_core_walk_le (κ := portKap (M + 1) o) (K.core (B := growthNodes (M + 1) S) (fun i hi => (Q i hi).run _ (growth_sub hi S)) fun i hi => growth_sub hi S) up (fun i _ => (u0 i).1) hw
    have sumκ : ∑ i ∈ Finset.range (M + 1 + 1), portKap (M + 1) o i ≤ 3 / 10 * (M * o + o) := by
      rw [Finset.sum_range_succ', show portKap (M + 1) o 0 = 0 by simp [portKap], add_zero]
      have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (fun i => portKap (M + 1) o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
      rw [Finset.card_range, nsmul_eq_mul] at this
      push_cast at this; linarith
    have c := cuts w
    rw [Finset.sum_const_zero, add_zero] at a
    rw [eN'] at b
    unfold portTour missLow at *
    linarith

/-- **A piece of a row with a door**, beside cuts of weight `o`.  As `OneSidedMixPiece`, but the gain `g` on a walk may be negative, and the walk is counted by `2 Y - A / 5000 - g` alone. -/
structure DoorPairsPiece (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (S : Finset V) (p q : V) (A Ah L g κc κ : ℝ) (Y Yh R R' : (Sym2 V → ℝ) → ℝ) : Prop where
  posA : 0 ≤ A
  posAh : 0 ≤ Ah
  thru : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p q S fun w => 2 * Y w - A / 5000 - g
  back : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q p S fun w => 2 * Y w - A / 5000 - g
  loop : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S fun w => 2 * Y w - A / 5000 + L
  pool : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q q S fun w => 2 * Y w - A / 5000 + L
  off : ClosedPart G lo hi S p q Y (fun w => Y w + κc) (fun w => Y w + κ)
  low : ClosedPart G lo hi S p q Yh (fun w => Yh w + κc) (fun w => Yh w + κ)
  two : ∀ w, GrowthOk G S lo hi w → Y w ≤ 30000000 * A
  cap : ∀ w, GrowthOk G S lo hi w → Yh w ≤ 30000000 * Ah
  gap : ∀ w, GrowthOk G S lo hi w → 2 * Y w - A / 5000 ≤ 2 * Yh w - Ah / 5000
  one : ∀ w, GrowthOk G S lo hi w → 2 * Y w - A / 5000 ≤ oneSidedMixRatio * Yh w
  split : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → Yh w - o ≤ closedCost S μ w
  tour : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S R
  tour' : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q q S R'
  lr : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → ClosedJoin S p q μ → R w ≤ oneSidedMixRatio * closedCost S μ w
  pr : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → ClosedJoin S p q μ → R' w ≤ oneSidedMixRatio * closedCost S μ w

/-- **A door block**: a piece whose numbers have the reserve `r`, which may be negative.  Compare `OneSidedMixBlock`. -/
def DoorPairsBlock (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (S : Finset V) (p q : V) (r : ℝ) : Prop :=
  ∃ A Ah L g κc κ Y Yh R R', (0 ≤ L ∧ 2 / 100000 * L + r ≤ g ∧ 3 / 100000 * (L - κc / 2) + r ≤ g ∧ 0 ≤ κc ∧ κ ≤ κc ∧ κc - 4 * o ≤ κ ∧ -(9 / 5 * o) ≤ κ) ∧ DoorPairsPiece G lo hi o S p q A Ah L g κc κ Y Yh R R'

/-- The block read from the other end. -/
theorem DoorPairsBlock.flip {S : Finset V} {p q : V} {r : ℝ} (P : DoorPairsBlock G lo hi o S p q r) : DoorPairsBlock G lo hi o S q p r := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, R, R', n, P⟩ := P
  have m1 := P.off.memp
  have m2 := P.off.memq
  have ev : ∀ {μ}, ClosedUse G S q p μ → Even (closedDeg S μ q) → Even (closedDeg S μ p) := fun U => (oneSidedNest_ports (oneSidedNest_use_swap U) m1 m2).2
  have od : ∀ {μ}, ClosedUse G S q p μ → Odd (closedDeg S μ q) → Odd (closedDeg S μ p) := fun U h => by
    rw [← Nat.not_even_iff_odd] at h ⊢
    exact fun e => h ((oneSidedNest_ports (oneSidedNest_use_swap U) m1 m2).1 e)
  have w : ∀ {X C D : (Sym2 V → ℝ) → ℝ}, ClosedPart G lo hi S p q X C D → ClosedPart G lo hi S q p X C D := fun P =>
    ⟨m2, m1, fun w hw μ U h => P.walk w hw μ (oneSidedNest_use_swap U) (od U h), fun w hw μ U h J => P.round w hw μ (oneSidedNest_use_swap U) (ev U h) (oneSidedNest_join_swap J m2),
      fun w hw μ U h => P.split w hw μ (oneSidedNest_use_swap U) (ev U h)⟩
  exact ⟨A, Ah, L, g, κc, κ, Y, Yh, R', R, n, P.posA, P.posAh, P.back, P.thru, P.pool, P.loop, w P.off, w P.low, P.two, P.cap, P.gap, P.one, fun w hw μ U h => P.split w hw μ (oneSidedNest_use_swap U) (ev U h), P.tour', P.tour,
    fun w hw μ U h J => P.pr w hw μ (oneSidedNest_use_swap U) (ev U h) (oneSidedNest_join_swap J m2), fun w hw μ U h J => P.lr w hw μ (oneSidedNest_use_swap U) (ev U h) (oneSidedNest_join_swap J m2)⟩

/-- **Two door blocks with a common node are a block of the row**, if the reserve of one pays for the other. -/
theorem DoorPairsBlock.series {S T : Finset V} {a b h : V} {r₁ r₂ : ℝ} (o0 : 0 < o) (P : DoorPairsBlock G lo hi o S a h r₁) (Q : DoorPairsBlock G lo hi o T h b r₂) (hr : 6 / 100000 * o ≤ r₁ + r₂)
    (hi' : ∀ v ∈ S, v ∈ T → v = h) (ho : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → x = h ∨ y = h) : OneSidedMixBlock G lo hi o (S ∪ T) a b (6 / 100000 * o) := by
  obtain ⟨A₁, Ah₁, L₁, g₁, κc₁, κ₁, Y₁, Yh₁, R₁, R₁', ⟨a1, a2, a3, a4, a5, a6, a7⟩, P⟩ := P
  obtain ⟨A₂, Ah₂, L₂, g₂, κc₂, κ₂, Y₂, Yh₂, R₂, R₂', ⟨b1, b2, b3, b4, b5, b6, b7⟩, Q⟩ := Q
  have s1 : S ⊆ S ∪ T := Finset.subset_union_left
  have s2 : T ⊆ S ∪ T := Finset.subset_union_right
  have cov : ∀ v ∈ S ∪ T, v ∈ S ∨ v ∈ T := fun v => Finset.mem_union.1
  have cov' : ∀ v ∈ S ∪ T, v ∈ T ∨ v ∈ S := fun v hv => (cov v hv).symm
  have ok1 : ∀ {w}, GrowthOk G (S ∪ T) lo hi w → GrowthOk G S lo hi w := fun hw => oneSidedNest_ok s1 hw
  have ok2 : ∀ {w}, GrowthOk G (S ∪ T) lo hi w → GrowthOk G T lo hi w := fun hw => oneSidedNest_ok s2 hw
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have halves := fun {μ} (U : ClosedUse G (S ∪ T) a b μ) => oneSidedMix_halves (G := G) ⟨P.off.memp, P.off.memq⟩ ⟨Q.off.memp, Q.off.memq⟩ hi' ho U
  have thru := fun B (hB : S ∪ T ⊆ B) => oneSidedNest_then (C := fun w => 2 * (Y₁ w + Y₂ w) - (A₁ + A₂) / 5000 - (g₁ + g₂)) (P.thru B (s1.trans hB)) (Q.thru B (s2.trans hB)) cov fun w _ => by linarith
  have back := fun B (hB : S ∪ T ⊆ B) => oneSidedNest_then (C := fun w => 2 * (Y₁ w + Y₂ w) - (A₁ + A₂) / 5000 - (g₁ + g₂)) (Q.back B (s2.trans hB)) (P.back B (s1.trans hB)) cov' fun w _ => by linarith
  have g0 : 0 ≤ g₁ + g₂ := by linarith
  have pA := P.posA
  have qA := Q.posA
  refine ⟨A₁ + A₂, Ah₁ + Ah₂, L₁ + L₂, g₁ + g₂, κc₁ + κc₂, min (κc₁ + κ₂) (κ₁ + κc₂), fun w => Y₁ w + Y₂ w, fun w => Yh₁ w + Yh₂ w, fun w => 2 * (Y₁ w + Y₂ w) - (A₁ + A₂) / 5000 - (g₁ + g₂), fun w => R₁ w + R₂ w, fun w => R₂' w + R₁' w,
    ⟨by linarith, by linarith, by linarith, by linarith, (min_le_left _ _).trans (by linarith), le_min (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩,
    fun B hB => ⟨s1 P.off.memp, s2 Q.off.memq, by linarith, by unfold threeW; linarith, by linarith, (thru B hB).mono (fun _ h => h) subset_rfl fun w _ => ?_, (back B hB).mono (fun _ h => h) subset_rfl fun w _ => ?_,
      oneSidedNest_insert (P.loop B (s1.trans hB)) (Q.loop B (s2.trans hB)) P.off.memq cov fun w _ => by linarith, oneSidedNest_insert (Q.pool B (s2.trans hB)) (P.pool B (s1.trans hB)) Q.off.memp cov' fun w _ => by linarith⟩,
    oneSidedMix_off P.off Q.off a4 b4 hi' ho, fun w hw => by linarith [P.two w (ok1 hw), Q.two w (ok2 hw)], oneSidedMix_off P.low Q.low a4 b4 hi' ho,
    add_nonneg P.posAh Q.posAh, fun w hw => by linarith [P.cap w (ok1 hw), Q.cap w (ok2 hw)], fun w hw => by linarith [P.gap w (ok1 hw), Q.gap w (ok2 hw)], fun w hw => by linarith [P.one w (ok1 hw), Q.one w (ok2 hw)],
    thru, back, fun w hw => by linarith [P.one w (ok1 hw), Q.one w (ok2 hw)], fun w hw μ U e => ?_,
    fun B hB => oneSidedNest_insert (P.tour B (s1.trans hB)) (Q.tour B (s2.trans hB)) P.off.memq cov fun w _ => le_rfl,
    fun B hB => oneSidedNest_insert (Q.tour' B (s2.trans hB)) (P.tour' B (s1.trans hB)) Q.off.memp cov' fun w _ => le_rfl, fun w hw μ U e J => ?_, fun w hw μ U e J => ?_⟩
  · rw [threeRow_thru]
  · rw [threeRow_thru]
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, J⟩ := halves U
    have w1 := ok1 hw
    have w2 := ok2 hw
    have key : Yh₁ w + Yh₂ w - o ≤ closedCost S μ w + closedCost T μ w := by
      rcases J with J | J
      · linarith [P.low.round w w1 μ U1 (E1 e) J, Q.split w w2 μ U2 (E2 e)]
      · linarith [Q.low.round w w2 μ U2 (E2 e) J, P.split w w1 μ U1 (E1 e)]
    have := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ oneSidedMixRatio)
    have := mul_le_mul_of_nonneg_right β2 o0.le
    rw [e']
    linarith [P.one w w1, Q.one w w2]
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, -⟩ := halves U
    rw [e']; linarith [P.lr w (ok1 hw) μ U1 (E1 e) (J1 J), Q.lr w (ok2 hw) μ U2 (E2 e) (J2 J)]
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, -⟩ := halves U
    rw [e']; linarith [P.pr w (ok1 hw) μ U1 (E1 e) (J1 J), Q.pr w (ok2 hw) μ U2 (E2 e) (J2 J)]

/-- **A single link and the run behind it**, read from the node before the link: the walk has `11/20 o` to spare. -/
theorem doorPairs_head (K : DoorWalksLayout G lo hi (M + 1) S p q o k)
    (P : ∀ i, 0 < i → i < M + 1 → OneSidedMixGood G lo hi (S i) (p i) (q i) o) (e0 : S 0 = {p 0}) (eN : S (M + 1) = {p (M + 1)}) (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) :
    DoorPairsBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (11 / 20 * o) := by
  have X := K.frame
  have o0 := K.pos
  have M1 : 1 ≤ M := by have := K.some; omega
  have Mo : 0 ≤ M * o := by positivity
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', i ≤ M + 1 → OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R' ∧ ((i = 0 ∨ i = M + 1) → L = 0 ∧ g = 0 ∧ κ = 0) := fun i => by
    have z : OneSidedMixInv o 0 0 0 := ⟨le_rfl, by norm_num, by norm_num, by linarith⟩
    by_cases h1 : i = 0
    · subst h1
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨z, by rw [← X.first, e0]; exact oneSidedMix_point _ o0.le, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    by_cases h2 : i = M + 1
    · subst h2
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨z, by rw [← X.last, eN]; exact oneSidedMix_point _ o0.le, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    by_cases h3 : i ≤ M + 1
    · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := P i (by omega) (by omega)
      exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I, Q, fun h => by omega⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h => absurd h h3⟩
  choose A Ah L g κ Y Yh F R R' W using all
  have PY := fun i (hi : i ≤ M + 1) => (W i hi).2.1.full o0.le (W i hi).1.2.2.2
  have PH := fun i (hi : i ≤ M + 1) => (W i hi).2.1.fullh o0.le (W i hi).1.2.2.2
  obtain ⟨L', g', κ', Y', Yh', FY, FH, ⟨n1, n2, n3⟩, cmp, alt⟩ := doorPairs_numbers K PY PH (fun j hj => (W (j + 1) (by omega)).1) (fun i hi => (W i (by omega)).2.2 hi) ne
  have k1 := FY.gap
  have m0 := le_max_left 0 κ'
  have m1 := le_max_right 0 κ'
  have hsum : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → 2 * Y' w - fullCutsAll (M + 1) A o / 5000 ≤ 2 * Yh' w - fullCutsAll (M + 1) Ah o / 5000 ∧
      2 * Y' w - (fullCutsAll (M + 1) A o + 5000 * ((M * o + o) / 1000000000)) / 5000 ≤ oneSidedMixRatio * Yh' w := fun w hw => by
    obtain ⟨c1, c2⟩ := cmp w hw
    have ok : ∀ i ∈ Finset.range (M + 1 + 1), GrowthOk G (S i) lo hi w := fun i hi => port_row_sub (by have := Finset.mem_range.1 hi; omega) hw
    have s1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1 + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.gap w (ok i hi)
    have s2 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1 + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.one w (ok i hi)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at s1 s2 c1
    have e : ((M + 1 : ℕ) : ℝ) * o = M * o + o := by push_cast; ring
    unfold fullCutsAll
    rw [eβ, e] at *
    constructor <;> linarith
  obtain ⟨T, t1, t2⟩ := doorWalks_loop K fun i hi => (W i hi).2.1
  obtain ⟨T', t3, t4⟩ := doorWalks_pool K (ne 1 one_pos (by omega)) fun i hi => (W i hi).2.1
  refine ⟨fullCutsAll (M + 1) A o + 5000 * ((M * o + o) / 1000000000), fullCutsAll (M + 1) Ah o + 5000 * ((M * o + o) / 1000000000), L' + (M * o + o) / 1000000000, g' - (M * o + o) / 1000000000, max 0 κ', κ', Y', Yh', T, T',
    ⟨by linarith, by linarith, by linarith, m0, m1, ?_, k1⟩, by linarith [(FY.run _ subset_rfl).posA], by linarith [(FH.run _ subset_rfl).posA],
    fun B hB => (FY.run B hB).thru.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]; linarith, fun B hB => (FY.run B hB).back.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]; linarith,
    fun B hB => (FY.run B hB).loop.mono (fun _ h => h) subset_rfl fun w _ => by linarith, fun B hB => (FY.run B hB).pool.mono (fun _ h => h) subset_rfl fun w _ => by linarith, FY.off, FH.off,
    fun w hw => by linarith [FY.two w hw], fun w hw => by linarith [FH.two w hw], fun w hw => by linarith [(hsum w hw).1], fun w hw => (hsum w hw).2, fun w hw μ U E => ?_, t1, t3, t2, t4⟩
  · rcases max_choice 0 κ' with e | e <;> rw [e] <;> linarith
  · rcases alt with a | ⟨-, a, -⟩
    · linarith [FH.off.split w hw μ U E]
    · refine le_trans ?_ ((closed_row X fun i hi => (PH i hi).off).split w hw μ U E)
      rw [a]
      exact oneSidedMix_split_ge X (fun i hi => ⟨(PH i hi).off.memp, (PH i hi).off.memq⟩) hw (by omega) fun i hi => ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [(PH i hi).gap]⟩

/-- The numbers of the parts in the longer row. -/
def doorPairsNum (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => f i

omit [DecidableEq V] in
/-- **The run behind a door is a run behind a single link** `[o, o]` in the graph with one more node. -/
theorem doorPairs_layout (X : DoorRunsLayout G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i)) (N0 : 0 < N) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) :
    DoorWalksLayout (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (N + 1) (doorRunsParts S) (doorRunsPort p) (doorRunsPort q) o (doorRunsKind k) := by
  have F := X.frame hm
  have o0 := X.pos
  have ki : ∀ i, 0 < i → i < N + 1 → ThreeOpen (doorRunsKind k i) := fun i i0 hi => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0.ne'
    exact T n (by omega)
  refine ⟨⟨o0, F.cut, fun i hi => (Nat.eq_zero_or_pos i).elim (fun e => Or.inr (by rw [e]; rfl)) fun e => Or.inl (ki i e hi), F.low, fun i hi x y hx hy h => ?_, F.apart, F.only⟩, by omega, F.first, F.last, rfl, ki⟩
  cases i with
  | zero =>
    obtain rfl : x = none := by rcases hx with h | h <;> exact h
    rw [doorRuns_up_none]; unfold fullCutsBand; linarith
  | succ i =>
    obtain ⟨u, hu, rfl⟩ : ∃ u, (u = p i ∨ u = q i) ∧ some u = x := by rcases hx with rfl | rfl <;> [exact ⟨_, Or.inl rfl, rfl⟩; exact ⟨_, Or.inr rfl, rfl⟩]
    obtain ⟨v, hv, rfl⟩ : ∃ v, (v = p (i + 1) ∨ v = q (i + 1)) ∧ some v = y := by rcases hy with rfl | rfl <;> [exact ⟨_, Or.inl rfl, rfl⟩; exact ⟨_, Or.inr rfl, rfl⟩]
    rw [doorRuns_up_some]
    exact X.high i (by omega) u v hu hv (doorRuns_adj.1 h)

omit [DecidableEq V] in
/-- A part keeps its numbers in the longer row. -/
theorem doorPairs_part {c a b : V} {S : Finset V} {A L g κ : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (P : FullCutsPart G lo hi S a b A L g κ o Y) :
    FullCutsPart (doorRunsGraph G c) (doorRunsUp o lo) (doorRunsUp o hi) (S.map Function.Embedding.some) (some a) (some b) A L g κ o fun w => Y (doorRunsDown w) := by
  have r := P.run S subset_rfl
  refine ⟨fun B hB => ⟨Finset.mem_map_of_mem _ r.memp, Finset.mem_map_of_mem _ r.memq, r.posA, r.posW, r.posL, doorPairs_lift r.thru hB, doorPairs_lift r.back hB, doorPairs_lift r.loop hB, doorPairs_lift r.pool hB⟩, doorRuns_part P.off, P.posH, P.gap, fun w hw => P.two _ fun x y h => ?_⟩
  have := hw (some x) (some y) ⟨doorRuns_adj.2 h.1, Finset.mem_map_of_mem _ h.2.1, Finset.mem_map_of_mem _ h.2.2⟩
  rwa [doorRuns_up_some, doorRuns_up_some] at this

/-- **A run from a door to a node, without a link before the door**, for two or more open cuts: the walk lacks at most `9/20 o`, in both directions. -/
theorem doorPairs_tail (X : DoorRunsLayout G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i)) (N2 : 2 ≤ N) (P : ∀ i < N, OneSidedMixGood G lo hi (S i) (p i) (q i) o) (eN : S N = {p N}) (ne : ∀ i < N, p i ≠ q i) :
    DoorPairsBlock G lo hi o (growthNodes N S) (p 0) (p N) (-(9 / 20 * o)) := by
  have o0 := X.pos
  have No : 0 ≤ N * o := by positivity
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', i ≤ N → OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R' ∧ (i = N → L = 0 ∧ g = 0 ∧ κ = 0) := fun i => by
    rcases lt_trichotomy i N with h | h | h
    · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := P i h
      exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I, Q, fun e => absurd e h.ne⟩⟩
    · subst h
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨⟨le_rfl, by norm_num, by norm_num, by linarith⟩, by rw [← X.last, eN]; exact oneSidedMix_point _ o0.le, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h' => absurd h' (by omega)⟩
  choose A Ah L g κ Y Yh F R R' W using all
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(W i hi).2.1.off.memp, (W i hi).2.1.off.memq⟩
  have m0 : p 0 ∈ growthNodes N S := growth_sub (Nat.zero_le N) S (hm 0 (Nat.zero_le _)).1
  have mN : p N ∈ growthNodes N S := growth_sub le_rfl S (hm N le_rfl).1
  have n0N : p 0 ≠ p N := fun e => Finset.disjoint_left.1 (X.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (hm 0 (Nat.zero_le _)).1 (e ▸ (hm N le_rfl).1)
  have K := doorPairs_layout X T (by omega) hm
  have node : FullCutsPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) {none} none none 0 0 0 0 o fun _ => 0 := (oneSidedMix_point (none : Option V) o0.le).full o0.le (by linarith)
  have PY : ∀ i ≤ N + 1, FullCutsPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsParts S i) (doorRunsPort p i) (doorRunsPort q i) (doorPairsNum A i) (doorPairsNum L i) (doorPairsNum g i) (doorPairsNum κ i) o (doorRunsNum Y i) := fun i hi => by
    cases i with
    | zero => exact node
    | succ i => exact doorPairs_part ((W i (by omega)).2.1.full o0.le (W i (by omega)).1.2.2.2)
  have PH : ∀ i ≤ N + 1, FullCutsPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsParts S i) (doorRunsPort p i) (doorRunsPort q i) (doorPairsNum Ah i) (doorPairsNum L i) (doorPairsNum g i) (doorPairsNum κ i) o (doorRunsNum Yh i) := fun i hi => by
    cases i with
    | zero => exact node
    | succ i => exact doorPairs_part ((W i (by omega)).2.1.fullh o0.le (W i (by omega)).1.2.2.2)
  obtain ⟨L', g', κ', Y', Yh', FY, FH, ⟨n1, n2, n3⟩, cmp, alt⟩ := doorPairs_numbers K PY PH (fun j hj => (W j hj.le).1) (fun i hi => by
    rcases hi with rfl | rfl
    exacts [⟨rfl, rfl, rfl⟩, (W N le_rfl).2.2 rfl]) fun i i0 hi => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0.ne'
      exact fun e => ne n (by omega) (Option.some_injective _ e)
  have ok : ∀ {w}, GrowthOk G (growthNodes N S) lo hi w → GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := fun hw => by rw [doorRuns_nodes]; exact doorRuns_ok hw
  have sums : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range (N + 1 + 1), doorPairsNum f i = ∑ i ∈ Finset.range (N + 1), f i := fun f => by
    rw [Finset.sum_range_succ']; simp only [doorPairsNum, add_zero]
  have nums : ∀ (Y : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ), ∑ i ∈ Finset.range (N + 1 + 1), doorRunsNum Y i (doorRunsUp o w) = ∑ i ∈ Finset.range (N + 1), Y i w := fun Y w => by
    rw [Finset.sum_range_succ']; simp only [doorRunsNum, doorRuns_down, add_zero]
  have eA : ∀ f, fullCutsAll (N + 1) (doorPairsNum f) o = ∑ i ∈ Finset.range (N + 1), f i + (N * o + o) / 10000000 := fun f => by unfold fullCutsAll; rw [sums]; push_cast; ring
  have hsum : ∀ w, GrowthOk G (growthNodes N S) lo hi w → 2 * Y' (doorRunsUp o w) - fullCutsAll (N + 1) (doorPairsNum A) o / 5000 ≤ 2 * Yh' (doorRunsUp o w) - fullCutsAll (N + 1) (doorPairsNum Ah) o / 5000 ∧
      2 * Y' (doorRunsUp o w) - (fullCutsAll (N + 1) (doorPairsNum A) o + 5000 * ((N * o + o) / 1000000000)) / 5000 ≤ oneSidedMixRatio * Yh' (doorRunsUp o w) := fun w hw => by
    obtain ⟨c1, c2⟩ := cmp _ (ok hw)
    have ok' : ∀ i ∈ Finset.range (N + 1), GrowthOk G (S i) lo hi w := fun i hi => port_row_sub (by have := Finset.mem_range.1 hi; omega) hw
    have s1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (N + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.gap w (ok' i hi)
    have s2 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (N + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.one w (ok' i hi)
    simp only [Finset.sum_sub_distrib, nums, ← Finset.mul_sum, ← Finset.sum_div] at s1 s2 c1 c2
    rw [eA, eA, eβ] at *
    constructor <;> linarith
  obtain ⟨T1, t1, t2⟩ := doorRuns_loop X fun i hi => (W i hi).2.1
  obtain ⟨T2, t3, t4⟩ := doorRuns_pool X T fun i hi => (W i hi).2.1
  have big : ∀ {B}, growthNodes N S ⊆ B → growthNodes (N + 1) (doorRunsParts S) ⊆ insert none (B.map Function.Embedding.some) := fun hB => by
    rw [doorRuns_nodes]; exact Finset.insert_subset_insert _ (Finset.map_subset_map.2 hB)
  have in0 : none ∈ growthNodes (N + 1) (doorRunsParts S) := by rw [doorRuns_nodes]; exact Finset.mem_insert_self _ _
  have ins : ∀ v ∈ growthNodes N S, some v ∈ growthNodes (N + 1) (doorRunsParts S) := fun v hv => by rw [doorRuns_nodes]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hv)
  -- the offline bounds decide the rest
  have fin : ∀ (Z Zh : (Sym2 V → ℝ) → ℝ) (κc κ₀ : ℝ), (∀ w, GrowthOk G (growthNodes N S) lo hi w → Y' (doorRunsUp o w) = Z w + o ∧ Yh' (doorRunsUp o w) = Zh w + o) → max 0 κ' - o ≤ κc → 0 ≤ κc → κ₀ ≤ κc → κc - 4 * o ≤ κ₀ → -o ≤ κ₀ →
      ClosedPart G lo hi (growthNodes N S) (p 0) (p N) Z (fun w => Z w + κc) (fun w => Z w + κ₀) → ClosedPart G lo hi (growthNodes N S) (p 0) (p N) Zh (fun w => Zh w + κc) (fun w => Zh w + κ₀) →
      DoorPairsBlock G lo hi o (growthNodes N S) (p 0) (p N) (-(9 / 20 * o)) := fun Z Zh κc κ₀ e h1 h2 h3 h4 h5 off low => by
    have sub := fun {B} (hB : growthNodes N S ⊆ B) {w} (hw : GrowthOk G B lo hi w) => oneSidedNest_ok hB hw
    refine ⟨fullCutsAll (N + 1) (doorPairsNum A) o + 5000 * ((N * o + o) / 1000000000), fullCutsAll (N + 1) (doorPairsNum Ah) o + 5000 * ((N * o + o) / 1000000000), L' + (N * o + o) / 1000000000, g' - (N * o + o) / 1000000000 - o, κc, κ₀, Z, Zh, T1, T2,
      ⟨by linarith, by linarith, by linarith, h2, h3, h4, by linarith⟩, by linarith [(FY.run _ subset_rfl).posA], by linarith [(FH.run _ subset_rfl).posA], fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, off, low, fun w hw => ?_, fun w hw => ?_,
      fun w hw => ?_, fun w hw => ?_, fun w hw μ U E => by linarith [low.split w hw μ U E], t1, t3, t2, t4⟩
    · refine (doorPairs_strip (n := 1) o0.le (hB m0) (FY.run _ (big hB)).thru (fun l c a b _ => ((doorPairs_pass_ge l c).1 _ b).1 a) ins).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [threeRow_thru, (e w (sub hB hw)).1]; push_cast; linarith
    · refine (doorPairs_strip (n := 1) o0.le (hB m0) (FY.run _ (big hB)).back (fun l c a b _ => ((doorPairs_pass_ge l c).2 b).1 (by rw [a]; simp [doorRunsPort])) ins).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [threeRow_thru, (e w (sub hB hw)).1]; push_cast; linarith
    · refine (doorPairs_strip (n := 2) o0.le (hB m0) (FY.run _ (big hB)).loop (fun l c a b h => ((doorPairs_pass_ge l c).2 b).2 a (p 0) (h _ (ins _ m0))) ins).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [(e w (sub hB hw)).1]; push_cast; linarith
    · refine (doorPairs_strip (n := 2) o0.le (hB m0) (FY.run _ (big hB)).pool (fun l c a b h => ((doorPairs_pass_ge l c).1 _ b).2 (by rw [a]; simp [doorRunsPort]) (h _ in0)) ins).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [(e w (sub hB hw)).1]; push_cast; linarith
    · linarith [FY.two _ (ok hw), (e w hw).1]
    · linarith [FH.two _ (ok hw), (e w hw).2]
    · linarith [(hsum w hw).1, (e w hw).1, (e w hw).2]
    · have := (hsum w hw).2
      rw [(e w hw).1, (e w hw).2, eβ] at this
      rw [eβ]; linarith
  rcases alt with a | ⟨a1, a2, a3⟩
  · -- a long run
    have dn := fun {Z : (Sym2 (Option V) → ℝ) → ℝ} (P : ClosedPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (growthNodes (N + 1) (doorRunsParts S)) none (some (p N)) Z (fun w => Z w + max 0 κ') fun w => Z w + κ') =>
      doorPairs_down m0 mN n0N (by rw [← doorRuns_nodes]; exact P)
    have e : ∀ Z : (Sym2 (Option V) → ℝ) → ℝ, (fun w : Sym2 V → ℝ => Z (doorRunsUp o w) + κ' - 2 * o) = fun w => Z (doorRunsUp o w) - o + (κ' - o) := fun Z => funext fun w => by ring
    rw [max_eq_right (by linarith : 0 ≤ κ')] at n3
    have off := dn FY.off
    have low := dn FH.off
    simp only [max_eq_right (by linarith : 0 ≤ κ'), e] at off low
    exact fin _ _ (κ' - o) (κ' - o) (fun w _ => ⟨by ring, by ring⟩) (by rw [max_eq_right (by linarith : 0 ≤ κ')]) (by linarith) le_rfl (by linarith) (by linarith) off low
  · -- the least links
    have hκ : ∀ i ≤ N, -o ≤ κ i := fun i hi => (W i hi).1.2.2.2
    have κN : κ N = 0 := ((W N le_rfl).2.2 rfl).2.2
    have J0 := doorRuns_join_nonneg hκ o0.le κN.ge
    have hm' : ∀ i ≤ N + 1, doorRunsPort p i ∈ doorRunsParts S i ∧ doorRunsPort q i ∈ doorRunsParts S i := fun i hi => ⟨(PY i hi).off.memp, (PY i hi).off.memq⟩
    have low : ∀ (Y : ℕ → (Sym2 V → ℝ) → ℝ) w, GrowthOk G (growthNodes N S) lo hi w → missLow (doorRunsGraph G (p 0)) (N + 1) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) (doorRunsNum Y) (doorRunsUp o w) = missLow G N p q (9 / 5 * o) (fun _ => o) Y w + o := fun Y w hw => by
      have f1 := closed_miss_ge K.frame hm' (ok hw) (Nat.succ_pos N)
      have f2 : missCut (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) 0 (doorRunsUp o w) ≤ o := by
        refine (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (le_of_eq ?_)))
        show missWeight _ _ _ s(none, some (p 0)) = o
        rw [missWeight_adj (doorRuns_adj_none.2 rfl), doorRuns_up_none]
      have cuts : ∀ i, missCut (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) (i + 1) (doorRunsUp o w) = missCut G p q (9 / 5 * o) (fun _ => o) i w := fun i => by
        simp only [missCut, firstCut, growthCut, mixedCap, doorRunsPort, doorRuns_missWeight]
      unfold missLow
      rw [nums, Finset.sum_range_succ' (fun i => missCut _ _ _ _ _ i _)]
      simp only [cuts]
      beta_reduce at f1
      linarith
    have jn : doorRunsJoin N o κ = N * o - ∑ j ∈ Finset.range N, max 0 (-κ j) := by unfold doorRunsJoin; rw [Finset.sum_range_succ, κN]; simp
    have kc : max 0 κ' ≤ doorRunsJoin N o κ := by
      refine max_le J0 ?_
      rw [a3]
      simp only [doorPairsNum]
      refine max_le (by linarith) ?_
      rw [jn]; linarith
    exact fin _ _ _ _ (fun w hw => ⟨by rw [a1]; exact low Y w hw, by rw [a2]; exact low Yh w hw⟩) (by linarith) J0 (max_le (by linarith) (by linarith)) (le_max_right _ _) (le_max_left _ _)
      (doorRuns_off X N2 hκ fun i hi => (W i hi).2.1.off) (doorRuns_off X N2 hκ fun i hi => (W i hi).2.1.low)

end Run

/-! ## The two runs inside a row -/

section Window

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o : ℝ} {S : ℕ → Finset V} {p q : ℕ → V} {k : ℕ → MissKind}

/-- **A single link and a run between two nodes**, inside a row: the case of `doorAny_run` with a door, with the numbers of `doorWalks_run` and with those of `doorPairs_head`. -/
theorem doorPairs_link_run {D : ℕ} {c h : V} (o0 : 0 < o) (P : ∀ n ≤ D, OneSidedMixGood G lo hi (S n) (p n) (q n) o) (two : ∀ n ≤ D, p n ≠ q n) (cut : ∀ n < D, MissCut G p q n (k n)) (op : ∀ n < D, ThreeOpen (k n))
    (bnd : ∀ n < D, ∀ x y, (x = p n ∨ x = q n) → (y = p (n + 1) ∨ y = q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o)
    (apart : ∀ a b, a < b → b ≤ D → Disjoint (S a) (S b)) (only : ∀ a b, a < b → b ≤ D → ∀ x ∈ S a, ∀ y ∈ S b, G.Adj x y → b = a + 1 ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b))
    (hch : c ≠ h) (nch : ¬ G.Adj c h) (hc : ∀ n ≤ D, c ∉ S n) (hh : ∀ n ≤ D, h ∉ S n)
    (c1 : ∃ d d', GrowthPair p q 0 d d' ∧ G.Adj c d ∧ ¬ G.Adj c d') (c2 : ∀ n ≤ D, ∀ y ∈ S n, G.Adj c y → n = 0 ∧ (y = p 0 ∨ y = q 0) ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o)
    (h1 : ∀ x, (x = p D ∨ x = q D) → G.Adj x h) (h2 : ∀ n ≤ D, ∀ x ∈ S n, G.Adj x h → n = D ∧ (x = p D ∨ x = q D) ∧ o ≤ lo s(x, h) ∧ hi s(x, h) ≤ 2 * fullCutsBand * o)
    {E : Finset V} (hE : ∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S n) ∨ v = h) : OneSidedMixBlock G lo hi o E c h (6 / 100000 * o) ∧ DoorPairsBlock G lo hi o E c h (11 / 20 * o) := by
  refine ⟨doorAny_run o0 P two cut op bnd apart only hch nch hc hh (Or.inr c1) c2 h1 h2 hE, ?_⟩
  have mid : ∀ {α : Type} {a b : α} {f : ℕ → α} {n : ℕ}, n ≤ D → oneSidedMixIns a b D 0 f (n + 1) = f n := fun {α a b f n} hn => by rw [oneSidedMix_ins_mid hn, Nat.zero_add]
  have z0 : ∀ {α : Type} {a b : α} {f : ℕ → α}, oneSidedMixIns a b D 0 f 0 = a := rfl
  have port : ∀ {n x}, n ≤ D → (x = p n ∨ x = q n) → x ∈ S n := fun hn hx => by
    rcases hx with rfl | rfl
    exacts [(P _ hn).mem.1, (P _ hn).mem.2]
  have idx : ∀ m, m ≤ D + 1 + 1 → m = 0 ∨ (∃ n, n ≤ D ∧ m = n + 1) ∨ m = D + 1 + 1 := fun m hm => by
    rcases m with _ | n
    · exact Or.inl rfl
    · by_cases hn : n ≤ D
      · exact Or.inr (Or.inl ⟨n, hn, rfl⟩)
      · exact Or.inr (Or.inr (by omega))
  have ct : ∀ m, m < D + 1 + 1 → m = 0 ∨ (∃ n, n < D ∧ m = n + 1) ∨ m = D + 1 := fun m hm => by
    rcases m with _ | n
    · exact Or.inl rfl
    · by_cases hn : n < D
      · exact Or.inr (Or.inl ⟨n, hn, rfl⟩)
      · exact Or.inr (Or.inr (by omega))
  have k0 : MissCut G (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) 0 .into := by
    obtain ⟨d, d', a, a1, a2⟩ := c1
    refine ⟨d, d', ?_, fun x hx => ?_⟩
    · unfold GrowthPair at *; rwa [mid (Nat.zero_le D), mid (Nat.zero_le D)]
    · obtain rfl : x = c := hx.elim id id
      exact ⟨a1, a2⟩
  have links : ∀ m < D + 1 + 1, ∀ x y, (x = oneSidedMixIns c h D 0 p m ∨ x = oneSidedMixIns c h D 0 q m) → (y = oneSidedMixIns c h D 0 p (m + 1) ∨ y = oneSidedMixIns c h D 0 q (m + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o := by
    intro m hm x y hx hy hxy
    rcases ct m hm with rfl | ⟨n, hn, rfl⟩ | rfl
    · rw [mid (Nat.zero_le D), mid (Nat.zero_le D)] at hy
      obtain rfl : x = c := hx.elim id id
      exact (c2 0 (Nat.zero_le D) y (port (Nat.zero_le D) hy) hxy).2.2
    · rw [mid hn.le, mid hn.le] at hx
      rw [mid hn, mid hn] at hy
      exact bnd n hn x y hx hy hxy
    · rw [mid le_rfl, mid le_rfl] at hx
      rw [oneSidedMix_ins_last, oneSidedMix_ins_last] at hy
      obtain rfl : y = h := hy.elim id id
      exact (h2 D le_rfl x (port le_rfl hx) hxy).2.2
  have cuts : ∀ m < D + 1 + 1, MissCut G (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) m (doorAnyKinds .into D k m) := fun m hm => by
    rcases ct m hm with rfl | ⟨n, hn, rfl⟩ | rfl
    · exact k0
    · rw [show doorAnyKinds .into D k (n + 1) = k n from ite_eq_left hn]
      exact oneSidedMix_cut_congr (cut n hn) (mid hn.le) (mid hn.le) (mid hn) (mid hn)
    · rw [show doorAnyKinds .into D k (D + 1) = .full from ite_eq_right (lt_irrefl D)]
      intro x y hx hy
      rw [mid le_rfl, mid le_rfl] at hx
      rw [oneSidedMix_ins_last, oneSidedMix_ins_last] at hy
      obtain rfl : y = h := hy.elim id id
      exact h1 x hx
  have opn : ∀ m, 0 < m → m < D + 1 + 1 → ThreeOpen (doorAnyKinds .into D k m) := fun m m0 hm => by
    rcases ct m hm with rfl | ⟨n, hn, rfl⟩ | rfl
    · omega
    · rw [show doorAnyKinds .into D k (n + 1) = k n from ite_eq_left hn]; exact op n hn
    · rw [show doorAnyKinds .into D k (D + 1) = .full from ite_eq_right (lt_irrefl D)]; exact Or.inl rfl
  have dis : ∀ a b, a < b → b ≤ D + 1 + 1 → Disjoint (oneSidedMixIns {c} {h} D 0 S a) (oneSidedMixIns {c} {h} D 0 S b) := fun a b hab hb => by
    rcases idx b hb with rfl | ⟨n, hn, rfl⟩ | rfl
    · omega
    · rw [mid hn]
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · exact Finset.disjoint_singleton_left.2 (hc n hn)
      · rw [mid hn']; exact apart _ _ (by omega) hn
      · omega
    · rw [oneSidedMix_ins_last]
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · exact Finset.disjoint_singleton.2 hch
      · rw [mid hn']; exact Finset.disjoint_singleton_right.2 (hh n' hn')
      · omega
  have dis' : ∀ a ≤ D + 1 + 1, ∀ b ≤ D + 1 + 1, a ≠ b → Disjoint (oneSidedMixIns {c} {h} D 0 S a) (oneSidedMixIns {c} {h} D 0 S b) := fun a ha b hb hab => by
    rcases Nat.lt_or_gt_of_ne hab with u | u
    exacts [dis a b u hb, (dis b a u ha).symm]
  have onl : ∀ a b, a < b → b ≤ D + 1 + 1 → ∀ x ∈ oneSidedMixIns {c} {h} D 0 S a, ∀ y ∈ oneSidedMixIns {c} {h} D 0 S b, G.Adj x y →
      b = a + 1 ∧ (x = oneSidedMixIns c h D 0 p a ∨ x = oneSidedMixIns c h D 0 q a) ∧ (y = oneSidedMixIns c h D 0 p b ∨ y = oneSidedMixIns c h D 0 q b) := fun a b hab hb x hx y hy hxy => by
    rcases idx b hb with rfl | ⟨n, hn, rfl⟩ | rfl
    · omega
    · rw [mid hn] at hy
      rw [mid hn, mid hn]
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · obtain rfl : x = c := Finset.mem_singleton.1 hx
        obtain ⟨rfl, hy', -⟩ := c2 n hn y hy hxy
        exact ⟨rfl, Or.inl rfl, hy'⟩
      · rw [mid hn'] at hx
        rw [mid hn', mid hn']
        obtain ⟨e, e1, e2⟩ := only _ _ (by omega) hn x hx y hy hxy
        exact ⟨by omega, e1, e2⟩
      · omega
    · rw [oneSidedMix_ins_last] at hy
      rw [oneSidedMix_ins_last, oneSidedMix_ins_last]
      obtain rfl : y = h := Finset.mem_singleton.1 hy
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · obtain rfl : x = c := Finset.mem_singleton.1 hx
        exact absurd hxy nch
      · rw [mid hn'] at hx
        rw [mid hn', mid hn']
        obtain ⟨rfl, hx', -⟩ := h2 n' hn' x hx hxy
        exact ⟨rfl, hx', Or.inl rfl⟩
      · omega
  have inner : ∀ m, 0 < m → m < D + 1 + 1 → ∃ n, n ≤ D ∧ m = n + 1 := fun m a b => ⟨m - 1, by omega, by omega⟩
  have PP : ∀ m, 0 < m → m < D + 1 + 1 → OneSidedMixGood G lo hi (oneSidedMixIns {c} {h} D 0 S m) (oneSidedMixIns c h D 0 p m) (oneSidedMixIns c h D 0 q m) o := fun m a b => by
    obtain ⟨n, hn, rfl⟩ := inner m a b
    rw [mid hn, mid hn, mid hn]; exact P n hn
  have ne : ∀ m, 0 < m → m < D + 1 + 1 → oneSidedMixIns c h D 0 p m ≠ oneSidedMixIns c h D 0 q m := fun m a b => by
    obtain ⟨n, hn, rfl⟩ := inner m a b
    rw [mid hn, mid hn]; exact two n hn
  have eL : oneSidedMixIns c h D 0 p (D + 1 + 1) = oneSidedMixIns c h D 0 q (D + 1 + 1) := by rw [oneSidedMix_ins_last, oneSidedMix_ins_last]
  have eN : oneSidedMixIns {c} {h} D 0 S (D + 1 + 1) = {oneSidedMixIns c h D 0 p (D + 1 + 1)} := by rw [oneSidedMix_ins_last, oneSidedMix_ins_last]
  have key : DoorPairsBlock G lo hi o (growthNodes (D + 1 + 1) (oneSidedMixIns {c} {h} D 0 S)) (oneSidedMixIns c h D 0 p 0) (oneSidedMixIns c h D 0 p (D + 1 + 1)) (11 / 20 * o) := by
    have K : DoorWalksLayout G lo hi (D + 1 + 1) (oneSidedMixIns {c} {h} D 0 S) (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) o (doorAnyKinds .into D k) :=
      { pos := o0, cut := cuts, kind := fun m hm => (Nat.eq_zero_or_pos m).elim (fun e => by subst e; exact Or.inr rfl) fun m0 => Or.inl (opn m m0 hm), low := fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).1,
        high := fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).2, apart := dis', only := onl, some := by omega, first := rfl, last := eL, door := rfl, opened := opn }
    exact doorPairs_head K PP rfl eN ne
  rw [oneSidedMix_ins_last, z0] at key
  rwa [show growthNodes (D + 1 + 1) (oneSidedMixIns {c} {h} D 0 S) = E by
    ext v
    rw [hE]
    simp only [growthNodes, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨m, hm, hv⟩
      rcases idx m (by omega) with rfl | ⟨n, hn, rfl⟩ | rfl
      · exact Or.inl (Finset.mem_singleton.1 hv)
      · rw [mid hn] at hv; exact Or.inr (Or.inl ⟨n, hn, hv⟩)
      · rw [oneSidedMix_ins_last] at hv; exact Or.inr (Or.inr (Finset.mem_singleton.1 hv))
    · rintro (rfl | ⟨n, hn, hv⟩ | rfl)
      · exact ⟨0, by omega, Finset.mem_singleton_self v⟩
      · exact ⟨n + 1, by omega, by rwa [mid hn]⟩
      · exact ⟨D + 1 + 1, by omega, by rw [oneSidedMix_ins_last]; exact Finset.mem_singleton_self v⟩] at key

omit [DecidableEq V] in
/-- The two ports may change their names. -/
theorem doorPairs_cut_swap {i : ℕ} {κ : MissKind} (h : MissCut G p q i κ) : MissCut G q p i κ := by
  have e : ∀ {i a a'}, GrowthPair p q i a a' → GrowthPair q p i a a' := fun h => h.symm
  cases κ with
  | full => exact fun x y hx hy => h x y hx.symm hy.symm
  | pair => obtain ⟨a, a', b, b', h1, h2, h3⟩ := h; exact ⟨a, a', b, b', e h1, e h2, h3⟩
  | into => obtain ⟨b, b', h1, h2⟩ := h; exact ⟨b, b', e h1, fun x hx => h2 x hx.symm⟩
  | out => obtain ⟨b, b', h1, h2⟩ := h; exact ⟨b, b', e h1, fun x hx => h2 x hx.symm⟩
  | one => obtain ⟨a, a', b, b', h1, h2, h3⟩ := h; exact ⟨a, a', b, b', e h1, e h2, h3⟩
  | three => obtain ⟨a, a', b, b', h1, h2, h3⟩ := h; exact ⟨a, a', b, b', e h1, e h2, h3⟩

/-- **A run from the door `p 0` to a node `h`**, inside a row, with one or more open cuts before the last one. -/
theorem doorPairs_door_run {D : ℕ} {h : V} (D1 : 0 < D) (o0 : 0 < o) (P : ∀ n ≤ D, OneSidedMixGood G lo hi (S n) (p n) (q n) o) (two : ∀ n ≤ D, p n ≠ q n) (cut : ∀ n < D, MissCut G p q n (k n)) (op : ∀ n < D, ThreeOpen (k n))
    (bnd : ∀ n < D, ∀ x y, (x = p n ∨ x = q n) → (y = p (n + 1) ∨ y = q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o)
    (apart : ∀ a b, a < b → b ≤ D → Disjoint (S a) (S b)) (only : ∀ a b, a < b → b ≤ D → ∀ x ∈ S a, ∀ y ∈ S b, G.Adj x y → b = a + 1 ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b)) (hh : ∀ n ≤ D, h ∉ S n)
    (h1 : ∀ x, (x = p D ∨ x = q D) → G.Adj x h) (h2 : ∀ n ≤ D, ∀ x ∈ S n, G.Adj x h → n = D ∧ (x = p D ∨ x = q D) ∧ o ≤ lo s(x, h) ∧ hi s(x, h) ≤ 2 * fullCutsBand * o)
    {E : Finset V} (hE : ∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S n) ∨ v = h) : DoorPairsBlock G lo hi o E (p 0) h (-(9 / 20 * o)) := by
  obtain ⟨f, f1, f2⟩ : ∃ f : (ℕ → V) → ℕ → V, (∀ p n, n ≤ D → f p n = p n) ∧ ∀ p, f p (D + 1) = h := ⟨fun p n => if n ≤ D then p n else h, fun _ _ hn => ite_eq_left hn, fun _ => ite_eq_right (by omega)⟩
  obtain ⟨Q, Q1, Q2⟩ : ∃ Q : ℕ → Finset V, (∀ n, n ≤ D → Q n = S n) ∧ Q (D + 1) = {h} := ⟨fun n => if n ≤ D then S n else {h}, fun _ hn => ite_eq_left hn, ite_eq_right (by omega)⟩
  obtain ⟨κ, κ1, κ2⟩ : ∃ κ : ℕ → MissKind, (∀ n, n < D → κ n = k n) ∧ κ D = .full := ⟨fun n => if n < D then k n else .full, fun _ hn => ite_eq_left hn, ite_eq_right (by omega)⟩
  have port : ∀ {n x}, n ≤ D → (x = p n ∨ x = q n) → x ∈ S n := fun hn hx => by
    rcases hx with rfl | rfl
    exacts [(P _ hn).mem.1, (P _ hn).mem.2]
  have opn : ∀ n < D + 1, ThreeOpen (κ n) := fun n hn => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with u | rfl
    · rw [κ1 n u]; exact op n u
    · rw [κ2]; exact Or.inl rfl
  have links : ∀ n < D + 1, ∀ x y, (x = f p n ∨ x = f q n) → (y = f p (n + 1) ∨ y = f q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o := fun n hn x y hx hy hxy => by
    rw [f1 p n (by omega), f1 q n (by omega)] at hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with u | rfl
    · rw [f1 p _ u, f1 q _ u] at hy; exact bnd n u x y hx hy hxy
    · rw [f2, f2] at hy
      obtain rfl : y = h := hy.elim id id
      exact (h2 n le_rfl x (port le_rfl hx) hxy).2.2
  have dis : ∀ a b, a < b → b ≤ D + 1 → Disjoint (Q a) (Q b) := fun a b hab hb => by
    rw [Q1 a (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hb) with u | rfl
    · rw [Q1 b (by omega)]; exact apart a b hab (by omega)
    · rw [Q2]; exact Finset.disjoint_singleton_right.2 (hh a (by omega))
  have X : DoorRunsLayout G lo hi (D + 1) Q (f p) (f q) o κ := by
    refine ⟨⟨o0, fun n hn => ?_, fun n hn => Or.inl (opn n hn), fun n hn x y hx hy hxy => (links n hn x y hx hy hxy).1, fun n hn x y hx hy hxy => (links n hn x y hx hy hxy).2, fun a ha b hb hab => ?_, fun a b hab hb x hx y hy hxy => ?_⟩, ?_, by rw [f2, f2]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with u | rfl
      · rw [κ1 n u]; exact oneSidedMix_cut_congr (cut n u) (f1 _ _ u.le) (f1 _ _ u.le) (f1 _ _ u) (f1 _ _ u)
      · rw [κ2]
        intro x y hx hy
        rw [f1 p _ le_rfl, f1 q _ le_rfl] at hx
        rw [f2, f2] at hy
        obtain rfl : y = h := hy.elim id id
        exact h1 x hx
    · rcases Nat.lt_or_gt_of_ne hab with u | u
      exacts [dis a b u hb, (dis b a u ha).symm]
    · rw [Q1 a (by omega)] at hx
      rw [f1 p a (by omega), f1 q a (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hb) with u | rfl
      · rw [Q1 b (by omega)] at hy
        rw [f1 p b (by omega), f1 q b (by omega)]
        exact only a b hab (by omega) x hx y hy hxy
      · rw [Q2] at hy
        obtain rfl : y = h := Finset.mem_singleton.1 hy
        obtain ⟨rfl, u, -⟩ := h2 a (by omega) x hx hxy
        exact ⟨rfl, u, Or.inl (f2 p).symm⟩
    · rw [f1 p 0 (Nat.zero_le _), f1 q 0 (Nat.zero_le _)]; exact two 0 (Nat.zero_le _)
  have key := doorPairs_tail X opn (by omega) (fun n hn => by rw [Q1 n (by omega), f1 p n (by omega), f1 q n (by omega)]; exact P n (by omega)) (by rw [Q2, f2]) fun n hn => by rw [f1 p n (by omega), f1 q n (by omega)]; exact two n (by omega)
  rw [f1 p 0 (Nat.zero_le _), f2] at key
  rwa [show growthNodes (D + 1) Q = E by
    ext v
    rw [hE, closed_nodes]
    constructor
    · rintro ⟨n, hn, hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hn) with u | rfl
      · rw [Q1 n (by omega)] at hv; exact Or.inl ⟨n, by omega, hv⟩
      · rw [Q2] at hv; exact Or.inr (Finset.mem_singleton.1 hv)
    · rintro (⟨n, hn, hv⟩ | rfl)
      · exact ⟨n, by omega, by rwa [Q1 n hn]⟩
      · exact ⟨D + 1, le_rfl, by rw [Q2]; exact Finset.mem_singleton_self v⟩] at key

end Window

/-! ## Rows, for any condition on the order of the cuts -/

/-- **The layout of a row** (compare `DoorAnyLayout`), with any condition `Ord` on the order of its cuts `0, …, N - 1`. -/
structure DoorPairsLayout (Ord : ℕ → (ℕ → MissKind) → Prop) {V : Type} (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  frame : MissFrame G lo N S p q H (fun _ => o) k H'
  high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o
  two : ∀ i, 0 < i → i < N → p i ≠ q i
  order : Ord (N - 1) k

/-- **What the layers above a row need of the condition `Ord`**: a row with this order is a part if its parts are (`good`), and rows of full cuts are allowed (`full`).  Trees, levels and the ratio follow for every such condition. -/
structure DoorPairsSound (Ord : ℕ → (ℕ → MissKind) → Prop) : Prop where
  good : ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ}, DoorPairsLayout Ord G lo hi N S p q H o k H' → OneSidedMixSpan G lo hi →
    (∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) (H i)) → OneSidedMixGood G lo hi (growthNodes N S) (p 0) (p N) H'
  full : ∀ M, Ord M fun _ => .full

/-- **The order of the cuts** `0, …, M` of a row: `DoorAnyOrder` without the field `lone`.  A run of open inner cuts begins after an `out` cut, at the first end of the row, or behind a single link; it ends before an `into` cut, at the last end, or before a single link.
A run does not have single links at both ends (`once`).  Inner runs may stand on both sides of one single link. -/
structure DoorPairsOrder (M : ℕ) (k : ℕ → MissKind) : Prop where
  before : ∀ i, i + 1 < M → ThreeOpen (k (i + 1)) → ThreeOpen (k i) ∨ k i = .out ∨ k i = .one ∨ (i = 0 ∧ k i = .into)
  after : ∀ i, 0 < i → i < M → ThreeOpen (k i) → ThreeOpen (k (i + 1)) ∨ k (i + 1) = .into ∨ k (i + 1) = .one ∨ (i + 1 = M ∧ k (i + 1) = .out)
  once : ∀ i j, i < j → j ≤ M → (k i = .one ∨ k i = .into) → (k j = .one ∨ k j = .out) → (∀ l, i < l → l < j → ThreeOpen (k l)) → j = i + 1

theorem doorPairs_order_any {M : ℕ} {k : ℕ → MissKind} (h : DoorAnyOrder M k) : DoorPairsOrder M k := ⟨h.before, h.after, h.once⟩

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o H' : ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind}

/-- **A row in which inner runs may stand on both sides of one single link is a part**, for any number of parts.  The proof is that of `DoorAnyLayout.good`; new is the case of two runs with one link between them, where `DoorPairsBlock.series` makes one block of both. -/
theorem doorPairs_good (X : DoorPairsLayout DoorPairsOrder G lo hi N S p q H o k H') (hspan : OneSidedMixSpan G lo hi) (P₀ : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) (H i)) : OneSidedMixGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have cap : 9 / 5 * o ≤ H' := F.cap 0 F.some
  have hH : ∀ i ≤ N, H i ≤ o := fun i hi => by
    rcases Nat.lt_or_ge i N with h | h
    · exact (F.heavy i h).1
    · have := F.some
      have := (F.heavy (N - 1) (by omega)).2
      rwa [show N - 1 + 1 = i by omega] at this
  have P : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) o := fun i hi => (P₀ i hi).mono (hH i hi)
  have P' : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → OneSidedMixGood G lo hi (S i) a a' o := fun i hi a a' h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [P i hi, (P i hi).flip]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Finset V, ∀ i v, v ∈ T i ↔ ∃ j, i ≤ j ∧ j ≤ N ∧ v ∈ S j := ⟨fun i => (Finset.Icc i N).biUnion S, fun i v => by simp [and_assoc]⟩
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(P _ hi).mem.1, (P _ hi).mem.2]
  have split : ∀ i < N, T i = S i ∪ T (i + 1) := fun i hi => by
    ext v
    rw [Finset.mem_union, hT, hT]
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h
      exacts [Or.inl h3, Or.inr ⟨j, h, h2, h3⟩]
    · rintro (h | ⟨j, h1, h2, h3⟩)
      exacts [⟨i, le_rfl, hi.le, h⟩, ⟨j, by omega, h2, h3⟩]
  have last : T N = S N := by
    ext v; rw [hT]
    exact ⟨fun ⟨j, h1, h2, h3⟩ => by obtain rfl : j = N := by omega
                                     exact h3, fun h => ⟨N, le_rfl, le_rfl, h⟩⟩
  have disj : ∀ {i v}, i < N → v ∈ S i → v ∉ T (i + 1) := fun {i v} hi hv hn => by
    obtain ⟨j, h1, h2, h3⟩ := (hT _ _).1 hn
    exact Finset.disjoint_left.1 (F.apart i hi.le j h2 (by omega)) hv h3
  have edge : ∀ {i x y}, x ∈ S i → y ∈ T (i + 1) → G.Adj x y → (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) := fun {i x y} hx hy hxy => by
    obtain ⟨j, h1, h2, h3⟩ := (hT _ _).1 hy
    obtain ⟨rfl, h4, h5⟩ := F.only i j (by omega) h2 x hx y h3 hxy
    exact ⟨h4, h5⟩
  have bnd : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o := fun hi hx hy h => ⟨F.low _ hi _ _ hx hy h, X.high _ hi _ _ hx hy h⟩
  -- from a port of part `i` to the end, if part `i` is not the beginning of open cuts
  let A : ℕ → Prop := fun i => (i + 1 < N → ¬ ThreeOpen (k i)) → ∀ b, (b = p i ∨ b = q i) → OneSidedMixBlock G lo hi o (T i) b (p N) 0
  -- from a node before part `i` to the end
  let B : ℕ → Prop := fun i => ∀ c, c ∉ T i → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
    OneSidedMixBlock G lo hi o (insert c (T i)) c (p N) (6 / 100000 * o)
  -- a run of open cuts that begins at part `i` and ends before a node
  let Q : ℕ → Prop := fun i => ∃ D h, i + D < N ∧ (∀ n < D, ThreeOpen (k (i + n))) ∧ OneSidedMixHub G p q (i + D) h ∧ (i + D + 1 < N → k (i + D) = .into)
  -- from a node before part `i` with a single link to it, if a run begins there and ends before a node
  let C : ℕ → Prop := fun i => Q i → ∀ c, c ∉ T i → ∀ d d', GrowthPair p q i d d' → G.Adj c d → ¬ G.Adj c d' → o ≤ lo s(c, d) ∧ hi s(c, d) ≤ 2 * fullCutsBand * o → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
    OneSidedMixBlock G lo hi o (insert c (T i)) c (p N) (6 / 100000 * o)
  -- from a node with links to the next part to the end
  have cont : ∀ i < N, A (i + 1) → B (i + 1) → C (i + 1) → ∀ c, (c = p i ∨ c = q i) → (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) → (i + 2 < N → ThreeOpen (k (i + 1)) → (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y) ∨ Q (i + 1)) →
      OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o) := by
    intro i hi hA hB hC c hc ⟨h, hh, hch⟩ nx
    have cS := port hi.le hc
    have cT := disj hi cS
    by_cases all : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y
    · exact hB c cT (fun y hy => ⟨all y hy, bnd hi hc hy (all y hy)⟩) fun y hy hcy => (edge cS hy hcy).2
    · obtain ⟨h', hhh⟩ := oneSided_other hh
      have no : ¬ G.Adj c h' := fun u => all fun z hz => by
        rcases miss_port hhh hz with rfl | rfl <;> assumption
      by_cases u : i + 2 < N ∧ ThreeOpen (k (i + 1))
      · exact hC ((nx u.1 u.2).resolve_left all) c cT h h' hhh hch no (bnd hi hc hh hch) fun y hy hcy => (edge cS hy hcy).2
      · exact ((hA (fun a b => u ⟨a, b⟩) h hh).hang cT hch (fun y hy hcy => (miss_port hhh (edge cS hy hcy).2).resolve_right fun e => no (e ▸ hcy)) o0 (bnd hi hc hh hch).1 (bnd hi hc hh hch).2).mono (by linarith)
  -- a piece in front of a door
  have door : ∀ i < N, ∀ {R : Finset V} {a c c'}, OneSidedMixBlock G lo hi o R a c 0 → S i ⊆ R → (∀ v ∈ R, v ∉ S i → v ∉ T i ∧ ∀ y ∈ T i, G.Adj v y → y = p i ∨ y = q i) → GrowthPair p q i c c' →
      (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c' y) → OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o) → OneSidedMixBlock G lo hi o (R ∪ T i) a (p N) (6 / 100000 * o) := by
    intro i hi R a c c' hR hs hout hcc no hc
    have cS := port hi.le hcc.left
    have sub : ∀ {y}, y ∈ T (i + 1) → y ∈ T i := fun hy => by rw [split i hi]; exact Finset.mem_union_right _ hy
    have := hR.series hc (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
    · rw [zero_add] at this
      rwa [show R ∪ insert c (T (i + 1)) = R ∪ T i by
        ext v; rw [split i hi]; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          exacts [Or.inl h, Or.inl (hs cS), Or.inr (Or.inr h)]
        · rintro (h | h | h)
          exacts [Or.inl h, Or.inl (hs h), Or.inr (Or.inr h)]] at this
    · rcases Finset.mem_insert.1 hvT with h | h
      · exact h
      · by_cases hvS : v ∈ S i
        · exact absurd h (disj hi hvS)
        · exact absurd (sub h) (hout v hv hvS).1
    · rcases Finset.mem_insert.1 hy with h | h
      · exact Or.inr h
      · by_cases hxS : x ∈ S i
        · obtain ⟨e1, e2⟩ := edge hxS h hxy
          exact Or.inl ((miss_port hcc e1).resolve_right fun e => no y e2 (e ▸ hxy))
        · exact absurd h (disj hi (port hi.le ((hout x hx hxS).2 y (sub h) hxy)))
  -- where a run of open cuts ends: before a node, or at a door with a single link
  let J : ℕ → Prop := fun i => ∃ D, 0 < D ∧ i + D < N ∧ (∀ n < D, ThreeOpen (k (i + n))) ∧ (k (i + D) = .one ∨ k (i + D) = .out ∧ i + D + 1 = N)
  have stop : ∀ d i, i + 1 + d = N → 0 < i → (ThreeOpen (k i) ∨ k i = .into) → Q i ∨ J i := by
    intro d
    induction d with
    | zero =>
      intro i hd _ hk
      have e : p (i + 1) = q (i + 1) := by rw [show i + 1 = N by omega]; exact F.last
      obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (hk.symm.imp id fun h => ⟨h, e⟩)
      exact Or.inl ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun u => by omega⟩
    | succ d ih =>
      intro i hd i0 hk
      have more : ∀ {D}, ThreeOpen (k i) → (∀ n < D, ThreeOpen (k (i + 1 + n))) → ∀ n < D + 1, ThreeOpen (k (i + n)) := fun {D} h0 h n hn => by
        rcases n with _ | n
        · exact h0
        · rw [show i + (n + 1) = i + 1 + n by omega]; exact h n (by omega)
      rcases hk with hk | hk
      · have r : (ThreeOpen (k (i + 1)) ∨ k (i + 1) = .into) ∨ (k (i + 1) = .one ∨ k (i + 1) = .out ∧ i + 1 + 1 = N) := by
          rcases X.order.after i i0 (by omega) hk with h | h | h | ⟨h, h'⟩
          exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inl h), Or.inr (Or.inr ⟨h', by omega⟩)]
        rcases r with r | r
        · rcases ih (i + 1) (by omega) (by omega) r with ⟨D, h, a1, a2, a3, a4⟩ | ⟨D, a0, a1, a2, a3⟩
          · rw [show i + 1 + D = i + (D + 1) by omega] at a1 a3 a4
            exact Or.inl ⟨D + 1, h, a1, more hk a2, a3, a4⟩
          · rw [show i + 1 + D = i + (D + 1) by omega] at a1 a3
            exact Or.inr ⟨D + 1, by omega, a1, more hk a2, a3⟩
        · exact Or.inr ⟨1, one_pos, by omega, fun n hn => by obtain rfl : n = 0 := by omega
                                                             exact hk, r⟩
      · obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (Or.inl hk)
        exact Or.inl ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun _ => hk⟩
  -- behind a single link a run ends before a node
  have ends : ∀ i, i + 2 < N → (k i = .one ∨ k i = .into) → ThreeOpen (k (i + 1)) → Q (i + 1) := fun i hi hk ho => by
    refine (stop (N - (i + 2)) (i + 1) (by omega) (Nat.succ_pos i) (Or.inl ho)).resolve_right fun ⟨D, a0, a1, a2, a3⟩ => ?_
    have := X.order.once i (i + 1 + D) (by omega) (by omega) hk (a3.imp id And.left) fun l l1 l2 => by
      have := a2 (l - (i + 1)) (by omega)
      rwa [show i + 1 + (l - (i + 1)) = l by omega] at this
    omega
  -- after an inner `into` cut there is no run
  have next : ∀ i, 0 < i → i < N → (i + 1 < N → k i = .into) → i + 1 + 1 < N → ¬ ThreeOpen (k (i + 1)) := fun i i0 hi hk u v => by
    have a := hk (by omega)
    rcases X.order.before i (by omega) v with (h | h | h) | h | h | h
    · rw [a] at h; cases h
    · rw [a] at h; cases h
    · rw [a] at h; cases h
    · rw [a] at h; cases h
    · rw [a] at h; cases h
    · omega
  have up : ∀ {i j v}, i ≤ j → v ∈ T j → v ∈ T i := fun hij hv => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv
    exact (hT _ _).2 ⟨l, by omega, b2, b3⟩
  have away : ∀ {i j v}, i < j → i ≤ N → v ∈ S i → v ∉ T j := fun hij hi hv hv' => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv'
    exact Finset.disjoint_left.1 (F.apart _ hi l b2 (by omega)) hv b3
  -- a run between the node `c` before part `i` and the node `h` behind it, and then on from `h`
  have glue : ∀ {i D c h}, i + D < N → c ∉ T i → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → (h = p (i + D + 1) ∨ h = q (i + D + 1)) →
      (∀ x y, (x = p (i + D) ∨ x = q (i + D)) → (y = p (i + D + 1) ∨ y = q (i + D + 1)) → G.Adj x y → y = h) →
      (∀ E : Finset V, (∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h) → OneSidedMixBlock G lo hi o E c h (6 / 100000 * o)) → OneSidedMixBlock G lo hi o (T (i + D + 1)) h (p N) 0 →
      OneSidedMixBlock G lo hi o (insert c (T i)) c (p N) (6 / 100000 * o) := by
    intro i D c h a1 h0 h2 hh onl hR hA
    have hhS : h ∈ S (i + D + 1) := port a1 hh
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    obtain ⟨E, hE⟩ : ∃ E : Finset V, ∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h :=
      ⟨insert c (insert h ((Finset.range (D + 1)).biUnion fun n => S (i + n))), fun v => by simp; exact or_congr_right or_comm⟩
    have := (hR E hE).series hA (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
    · rw [add_zero] at this
      rwa [show E ∪ T (i + D + 1) = insert c (T i) by
        ext v
        rw [Finset.mem_union, hE, Finset.mem_insert]
        constructor
        · rintro ((u | ⟨n, hn, u⟩ | rfl) | u)
          exacts [Or.inl u, Or.inr ((hT _ _).2 ⟨i + n, by omega, by omega, u⟩), Or.inr (up (by omega) hhT), Or.inr (up (by omega) u)]
        · rintro (u | u)
          · exact Or.inl (Or.inl u)
          · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 u
            by_cases hl : l ≤ i + D
            · exact Or.inl (Or.inr (Or.inl ⟨l - i, by omega, by rwa [show i + (l - i) = l by omega]⟩))
            · exact Or.inr ((hT _ _).2 ⟨l, by omega, b2, b3⟩)] at this
    · rcases (hE v).1 hv with rfl | ⟨n, hn, u⟩ | u
      exacts [absurd (up (by omega) hvT) h0, absurd hvT (away (by omega) (by omega) u), u]
    · rcases (hE x).1 hx with rfl | ⟨n, hn, u⟩ | u
      · exact absurd hy (away (by omega) (by omega) (port (by omega) (h2 y (up (by omega) hy) hxy)))
      · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hy
        obtain ⟨e, e1, e2⟩ := F.only (i + n) l (by omega) b2 x u y b3 hxy
        obtain rfl : n = D := by omega
        obtain rfl : l = i + n + 1 := by omega
        exact Or.inr (onl x y e1 e2 hxy)
      · exact Or.inl u
  -- a run that ends before a node, from a node `c` with links to both ports or to one
  have ahead : ∀ {i D c h}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → OneSidedMixHub G p q (i + D) h → c ∉ T i → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
      ((∀ y, (y = p i ∨ y = q i) → G.Adj c y) ∨ ∃ d d', GrowthPair p q i d d' ∧ G.Adj c d ∧ ¬ G.Adj c d') → (∀ y, (y = p i ∨ y = q i) → G.Adj c y → o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h) → OneSidedMixBlock G lo hi o E c h (6 / 100000 * o) := by
    intro i D c h i0 a1 a2 a3 h0 h2 c1 lim E hE
    have hhS : h ∈ S (i + D + 1) := port a1 a3.1
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    refine doorAny_run (S := fun n => S (i + n)) (p := fun n => p (i + n)) (q := fun n => q (i + n)) (k := fun n => k (i + n)) o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => oneSidedMix_cut_congr (F.cut (i + n) (by omega)) rfl rfl rfl rfl) a2 (fun n hn x y hx hy hxy => bnd (i := i + n) (by omega) hx hy hxy) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun e => h0 (by rw [e]; exact up (by omega) hhT)) (fun u => ?_) (fun n hn u => h0 ((hT _ _).2 ⟨i + n, by omega, by omega, u⟩)) (fun n hn u => away (by omega) (by omega) u hhT) c1 (fun n hn y hy hcy => ?_)
      a3.2.1 (fun n hn x hx hxh => ?_) hE
    · obtain ⟨e, e1, e2⟩ := F.only _ _ (by omega) (by omega) x hx y hy hxy
      exact ⟨by omega, e1, e2⟩
    · exact away (by omega) (by omega) (port (by omega) (h2 h (up (by omega) hhT) u)) hhT
    · have hy' := h2 y ((hT _ _).2 ⟨i + n, by omega, by omega, hy⟩) hcy
      refine ⟨?_, hy', lim y hy' hcy⟩
      by_contra hne
      exact Finset.disjoint_left.1 (F.apart i (by omega) (i + n) (by omega) (by omega)) (port (by omega) hy') hy
    · obtain ⟨e, e1, e2⟩ := F.only (i + n) (i + D + 1) (by omega) a1 x hx h hhS hxh
      obtain rfl : n = D := by omega
      exact ⟨rfl, e1, bnd a1 e1 e2 hxh⟩
  -- a run that ends at a door, read from the node `b` behind its single link
  have astern : ∀ {i D c d d' b}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → GrowthPair p q (i + D) d d' → (b = p (i + D + 1) ∨ b = q (i + D + 1)) → G.Adj d b → ¬ G.Adj d' b → c ∉ T i →
      (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = b) → OneSidedMixBlock G lo hi o E c b (6 / 100000 * o) ∧ DoorPairsBlock G lo hi o E c b (11 / 20 * o) := by
    intro i D c d d' b i0 a1 a2 hdd hb hdb hdb' h0 h2 lim E hE
    have hbS : b ∈ S (i + D + 1) := port a1 hb
    have hbT : b ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hbS⟩
    have eq0 : i + (D - D) = i := by omega
    refine And.imp OneSidedMixBlock.flip DoorPairsBlock.flip (doorPairs_link_run (D := D) (S := fun n => S (i + (D - n))) (p := fun n => p (i + (D - n))) (q := fun n => q (i + (D - n))) (k := fun n => (k (i + (D - 1 - n))).rev) o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => ?_) (fun n hn => threeOpen_rev (a2 _ (by omega))) (fun n hn x y hx hy hxy => ?_) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun e => h0 (by rw [← e]; exact up (by omega) hbT)) (fun u => ?_) (fun n hn u => away (by omega) (by omega) u hbT) (fun n hn u => h0 ((hT _ _).2 ⟨i + (D - n), by omega, by omega, u⟩))
      ⟨d, d', hdd, hdb.symm, fun u => hdb' u.symm⟩ (fun n hn y hy hby => ?_) (fun x hx => ?_) (fun n hn x hx hxc => ?_) (c := b) (h := c) (E := E) fun v => ?_)
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      exact doorAny_cut_rev (F.cut (i + (D - 1 - n)) (by omega)) (congrArg p e) (congrArg q e) (congrArg p e') (congrArg q e')
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      simp only [e, e'] at hx hy
      rw [Sym2.eq_swap]; exact bnd (by omega) hy hx hxy.symm
    · obtain ⟨e, e1, e2⟩ := F.only (i + (D - b)) (i + (D - a)) (by omega) (by omega) y hy x hx hxy.symm
      exact ⟨by omega, e2, e1⟩
    · exact away (by omega) (by omega) (port (by omega) (h2 b (up (by omega) hbT) u.symm)) hbT
    · obtain ⟨e, e1, e2⟩ := F.only (i + (D - n)) (i + D + 1) (by omega) a1 y hy b hbS hby.symm
      obtain rfl : n = 0 := by omega
      rw [Sym2.eq_swap]
      exact ⟨rfl, e1, bnd (i := i + D) a1 e1 e2 hby.symm⟩
    · simp only [eq0] at hx
      exact (lim x hx).1.symm
    · have hx' := h2 x ((hT _ _).2 ⟨i + (D - n), by omega, by omega, hx⟩) hxc.symm
      have e : n = D := by
        by_contra hne
        exact Finset.disjoint_left.1 (F.apart i (by omega) (i + (D - n)) (by omega) (by omega)) (port (by omega) hx') hx
      simp only [eq0]
      rw [Sym2.eq_swap]
      exact ⟨e, hx', (lim x hx').2⟩
    · rw [hE]
      constructor
      · rintro (u | ⟨n, hn, u⟩ | u)
        exacts [Or.inr (Or.inr u), Or.inr (Or.inl ⟨D - n, by omega, by rwa [show D - (D - n) = n by omega]⟩), Or.inl u]
      · rintro (u | ⟨n, hn, u⟩ | u)
        exacts [Or.inr (Or.inr u), Or.inr (Or.inl ⟨D - n, by omega, u⟩), Or.inl u]
  have main : ∀ d i, N ≤ i + d → i ≤ N → 0 < i → A i ∧ B i ∧ C i := by
    intro d
    induction d with
    | zero =>
      intro i hd hle _
      obtain rfl : i = N := by omega
      have e := F.last
      have one : ∀ {b}, (b = p i ∨ b = q i) → b = p i := fun h => h.elim id fun h => h.trans e.symm
      have PN : OneSidedMixBlock G lo hi o (T i) (p i) (p i) 0 := by
        have := (P i le_rfl).block le_rfl o0.le
        rw [← e] at this
        rwa [last]
      exact ⟨fun _ b hb => one hb ▸ PN, fun c hc h1 h2 => (PN.hang hc (h1 _ (Or.inl rfl)).1 (fun y hy h => one (h2 y hy h)) o0 (h1 _ (Or.inl rfl)).2.1 (h1 _ (Or.inl rfl)).2.2).mono (by linarith), fun ⟨D, _, u, _⟩ => by omega⟩
    | succ d ih =>
      intro i hd hle i0
      rcases Nat.lt_or_ge i N with hiN | hiN
      swap
      · exact ih i (by omega) hle i0
      obtain ⟨hA, hB, hC⟩ := ih (i + 1) (by omega) (by omega) (by omega)
      have ne : ∀ {a a'}, GrowthPair p q i a a' → a ≠ a' := fun h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [X.two i i0 hiN, (X.two i i0 hiN).symm]
      have hsub : S i ⊆ T i := by rw [split i hiN]; exact Finset.subset_union_left
      have uni : ∀ {c}, insert c (S i) ∪ T i = insert c (T i) := fun {c} => by rw [Finset.insert_union, Finset.union_eq_right.2 hsub]
      have kinds : (k i = .out ∨ k i = .one) ∨ (ThreeOpen (k i) ∨ k i = .into) := by
        unfold ThreeOpen; cases k i <;> simp
      refine and_assoc.1 ⟨?_, fun ⟨D, h, a1, a2, a3, a4⟩ c h0 d d' hdd g1 g2 lim h2 => ?_⟩
      swap
      · refine glue a1 h0 h2 a3.1 a3.2.2 (ahead i0 a1 a2 a3 h0 h2 (Or.inr ⟨d, d', hdd, g1, g2⟩) fun y hy hcy => ?_) ((ih (i + D + 1) (by omega) a1 (by omega)).1 (next (i + D) (by omega) a1 a4) h a3.1)
        rcases miss_port hdd hy with rfl | rfl
        exacts [lim, absurd hcy g2]
      rcases kinds with hk | hk
      · -- the part has a door
        obtain ⟨c, c', hcc, hy, no, out⟩ := oneSidedMix_door (F.cut i hiN) hk
        have K := cont i hiN hA hB hC c hcc.left hy fun u v => hk.elim (fun e => Or.inl (out e)) fun e => Or.inr (ends i u (Or.inl e) v)
        refine ⟨fun _ b hb => ?_, fun c₀ h0 h1 h2 => ?_⟩
        · have R : OneSidedMixBlock G lo hi o (S i) b c 0 := by
            rcases miss_port hcc hb with rfl | rfl
            exacts [((P' i hiN.le hcc).block le_rfl o0.le).close hspan o0, (P' i hiN.le (miss_swap hcc)).block le_rfl o0.le]
          have := door i hiN R subset_rfl (fun v h1 h2 => absurd h1 h2) hcc no K
          rw [Finset.union_eq_right.2 hsub] at this
          exact this.mono (by linarith)
        · have R := (P' i hiN.le hcc).fan (c := c₀) le_rfl (fun h => h0 (hsub h)) (ne hcc) (h1 _ hcc.left).1 (h1 _ hcc.right).1 (fun y hy h => miss_port hcc (h2 y (hsub hy) h)) o0 fun y hy => (h1 y (by
            rcases hy with rfl | rfl
            exacts [hcc.left, hcc.right])).2
          have := door i hiN R (Finset.subset_insert _ _) (fun v hv hn => by
            obtain rfl := (Finset.mem_insert.1 hv).resolve_right hn
            exact ⟨h0, h2⟩) hcc no K
          rwa [uni] at this
      · refine ⟨fun hn b hb => ?_, fun c h0 h1 h2 => ?_⟩
        · -- all links lead to one node of the next part
          obtain ⟨h, hh, all, onl⟩ : ∃ h, OneSidedMixHub G p q i h := by
            refine oneSidedMix_hub (F.cut i hiN) (hk.symm.imp id fun u => ⟨u, ?_⟩)
            have : i + 1 = N := by by_contra v; exact hn (by omega) u
            rw [this]; exact F.last
          have hhT : h ∈ T (i + 1) := (hT _ _).2 ⟨i + 1, le_rfl, hiN, port hiN hh⟩
          have hhS : h ∉ S i := fun h => disj hiN h hhT
          obtain ⟨b', hbb⟩ := oneSided_other hb
          have R := (P' i hiN.le hbb).fan (c := h) le_rfl hhS (ne hbb) (all _ hbb.left).symm (all _ hbb.right).symm (fun y hy hyh => miss_port hbb (edge hy hhT hyh.symm).1) o0 fun y hy => by
            have hy' : y = p i ∨ y = q i := by
              rcases hy with rfl | rfl
              exacts [hbb.left, hbb.right]
            rw [Sym2.eq_swap]; exact bnd hiN hy' hh (all y hy')
          have := R.flip.series (hA (next i i0 hiN fun u => hk.resolve_left (hn u)) h hh) (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
          · rw [zero_add] at this
            rwa [show insert h (S i) ∪ T (i + 1) = T i by rw [split i hiN, Finset.insert_union, Finset.insert_eq_self.2 (Finset.mem_union_right _ hhT)]] at this
          · exact (Finset.mem_insert.1 hv).resolve_right fun u => disj hiN u hvT
          · rcases Finset.mem_insert.1 hx with u | u
            · exact Or.inl u
            · obtain ⟨e1, e2⟩ := edge u hy hxy
              exact Or.inr (onl x y e1 e2 hxy)
        · -- a run of open cuts, or a single part between two nodes
          rcases stop (N - (i + 1)) i (by omega) i0 hk with ⟨D, h, a1, a2, a3, a4⟩ | ⟨D, a0, a1, a2, a3⟩
          · exact glue a1 h0 h2 a3.1 a3.2.2 (ahead i0 a1 a2 a3 h0 h2 (Or.inl fun y hy => (h1 y hy).1) fun y hy _ => (h1 y hy).2) ((ih (i + D + 1) (by omega) a1 (by omega)).1 (next (i + D) (by omega) a1 a4) h a3.1)
          · obtain ⟨d, d', b, g1, g2, g3, g4, g5⟩ := doorAny_single (F.cut (i + D) a1) (a3.imp id fun u => ⟨u.1, by rw [u.2]; exact F.last⟩)
            by_cases v : i + D + 2 < N ∧ ThreeOpen (k (i + D + 1))
            swap
            · exact glue a1 h0 h2 g2 (fun x y hx hy hxy => (g5 x y hx hy hxy).2) (fun E hE => (astern i0 a1 a2 g1 g2 g3 g4 h0 h2 h1 E hE).1) ((ih (i + D + 1) (by omega) a1 (by omega)).1 (fun u w => v ⟨by omega, w⟩) b g2)
            · -- a second run begins at the door `b` behind the same link
              obtain ⟨D', h, c1, c2, c3, c4⟩ := ends (i + D) v.1 (Or.inl (a3.resolve_right fun w => by omega)) v.2
              have e : i + D + 1 + D' = i + (D + 1 + D') := by omega
              have hhS : h ∈ S (i + D + 1 + D' + 1) := port c1 c3.1
              have hbS : b ∈ S (i + D + 1) := port a1 g2
              have hsub : ∀ {n v}, n ≤ D' → v ∈ S (i + D + 1 + n) → v ∈ T (i + D + 1) := fun hn u => (hT _ _).2 ⟨_, by omega, by omega, u⟩
              have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, by omega, c1, hhS⟩
              have hhn : ∀ n ≤ D', h ∉ S (i + D + 1 + n) := fun n hn u => Finset.disjoint_left.1 (F.apart _ (by omega) _ c1 (by omega)) u hhS
              have toh : ∀ n ≤ D', ∀ x ∈ S (i + D + 1 + n), G.Adj x h → n = D' ∧ (x = p (i + D + 1 + D') ∨ x = q (i + D + 1 + D')) ∧ o ≤ lo s(x, h) ∧ hi s(x, h) ≤ 2 * fullCutsBand * o := fun n hn x hx hxh => by
                obtain ⟨e, e1, e2⟩ := F.only (i + D + 1 + n) (i + D + 1 + D' + 1) (by omega) c1 x hx h hhS hxh
                obtain rfl : n = D' := by omega
                exact ⟨rfl, e1, bnd c1 e1 e2 hxh⟩
              obtain ⟨E₁, hE₁⟩ : ∃ E : Finset V, ∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = b :=
                ⟨insert c (insert b ((Finset.range (D + 1)).biUnion fun n => S (i + n))), fun v => by simp; exact or_congr_right or_comm⟩
              obtain ⟨E₂, hE₂⟩ : ∃ E : Finset V, ∀ v, v ∈ E ↔ (∃ n ≤ D', v ∈ S (i + D + 1 + n)) ∨ v = h :=
                ⟨insert h ((Finset.range (D' + 1)).biUnion fun n => S (i + D + 1 + n)), fun v => by simp; exact or_comm⟩
              have sub₂ : ∀ {v}, v ∈ E₂ → v ∈ T (i + D + 1) := fun hv => ((hE₂ _).1 hv).elim (fun ⟨n, hn, u⟩ => hsub hn u) fun u => u ▸ hhT
              have meet : ∀ v ∈ E₁, v ∈ E₂ → v = b := fun v hv hv2 => by
                rcases (hE₁ v).1 hv with rfl | ⟨n, hn, u⟩ | u
                exacts [absurd (up (by omega) (sub₂ hv2)) h0, absurd (sub₂ hv2) (away (by omega) (by omega) u), u]
              have cross : ∀ x ∈ E₁, ∀ y ∈ E₂, G.Adj x y → x = b ∨ y = b := fun x hx y hy hxy => by
                have hy := sub₂ hy
                rcases (hE₁ x).1 hx with rfl | ⟨n, hn, u⟩ | u
                · exact absurd hy (away (by omega) (by omega) (port (by omega) (h2 y (up (by omega) hy) hxy)))
                · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hy
                  obtain ⟨e, e1, e2⟩ := F.only (i + n) l (by omega) b2 x u y b3 hxy
                  obtain rfl : n = D := by omega
                  obtain rfl : l = i + n + 1 := by omega
                  exact Or.inr (g5 x y e1 e2 hxy).2
                · exact Or.inl u
              have first := astern i0 a1 a2 g1 g2 g3 g4 h0 h2 h1 E₁ hE₁
              have both : OneSidedMixBlock G lo hi o (E₁ ∪ E₂) c h (6 / 100000 * o) := by
                obtain ⟨b', hbb⟩ := oneSided_other g2
                rcases Nat.eq_zero_or_pos D' with rfl | D1
                · -- one part between the door and the next node
                  have nb : b ≠ b' := by
                    have := X.two (i + D + 1) (by omega) (by omega)
                    rcases hbb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    exacts [this, this.symm]
                  have R := (P' (i + D + 1) a1 hbb).fan (c := h) le_rfl (hhn 0 le_rfl) nb (c3.2.1 _ hbb.left).symm (c3.2.1 _ hbb.right).symm (fun y hy hyh => miss_port hbb (toh 0 le_rfl y hy hyh.symm).2.1) o0 fun y hy => by
                    have hy' : y = p (i + D + 1) ∨ y = q (i + D + 1) := by
                      rcases hy with rfl | rfl
                      exacts [hbb.left, hbb.right]
                    rw [Sym2.eq_swap]; exact (toh 0 le_rfl y (port a1 hy') (c3.2.1 y hy')).2.2
                  have e2 : insert h (S (i + D + 1)) = E₂ := by
                    ext v; rw [hE₂, Finset.mem_insert]
                    constructor
                    · rintro (u | u)
                      exacts [Or.inr u, Or.inl ⟨0, le_rfl, u⟩]
                    · rintro (⟨n, hn, u⟩ | u)
                      · obtain rfl : n = 0 := by omega
                        exact Or.inr u
                      · exact Or.inl u
                  rw [e2] at R
                  exact (first.1.series R.flip meet cross).mono (by linarith)
                · have run := fun {p' q' : ℕ → V} (hpq : ∀ n, (p' n = p n ∧ q' n = q n) ∨ (p' n = q n ∧ q' n = p n)) (cut : ∀ n < D', MissCut G (fun n => p' (i + D + 1 + n)) (fun n => q' (i + D + 1 + n)) n (k (i + D + 1 + n))) => by
                    have eq : ∀ {n x}, (x = p' n ∨ x = q' n) ↔ (x = p n ∨ x = q n) := fun {n x} => by
                      rcases hpq n with ⟨u, w⟩ | ⟨u, w⟩ <;> rw [u, w]
                      exact or_comm
                    exact doorPairs_door_run (S := fun n => S (i + D + 1 + n)) (p := fun n => p' (i + D + 1 + n)) (q := fun n => q' (i + D + 1 + n)) (k := fun n => k (i + D + 1 + n)) (h := h) D1 o0 (fun n hn => P' _ (by omega) (hpq _))
                      (fun n hn => by
                        have := X.two (i + D + 1 + n) (by omega) (by omega)
                        rcases hpq (i + D + 1 + n) with ⟨u, w⟩ | ⟨u, w⟩ <;> simp only [u, w]
                        exacts [this, this.symm]) cut c2 (fun n hn x y hx hy hxy => bnd (i := i + D + 1 + n) (by omega) (eq.1 hx) (eq.1 hy) hxy) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
                      (fun a b hab hb x hx y hy hxy => by
                        obtain ⟨e, e1, e2⟩ := F.only _ _ (by omega) (by omega) x hx y hy hxy
                        exact ⟨by omega, eq.2 e1, eq.2 e2⟩) hhn (fun x hx => c3.2.1 x (eq.1 hx)) (fun n hn x hx hxh => by
                        obtain ⟨e, e1, e2⟩ := toh n hn x hx hxh
                        exact ⟨e, eq.2 e1, e2⟩) hE₂
                  have cutn : ∀ n < D', MissCut G p q (i + D + 1 + n) (k (i + D + 1 + n)) := fun n hn => F.cut _ (by omega)
                  have second : DoorPairsBlock G lo hi o E₂ b h (-(9 / 20 * o)) := by
                    rcases hbb with ⟨rfl, -⟩ | ⟨rfl, -⟩
                    · exact run (p' := p) (q' := q) (fun n => Or.inl ⟨rfl, rfl⟩) fun n hn => oneSidedMix_cut_congr (cutn n hn) rfl rfl rfl rfl
                    · exact run (p' := q) (q' := p) (fun n => Or.inr ⟨rfl, rfl⟩) fun n hn => oneSidedMix_cut_congr (doorPairs_cut_swap (cutn n hn)) rfl rfl rfl rfl
                  exact first.2.series o0 second (by linarith) meet cross
              have c3' := c3
              rw [e] at c1 c3' c4
              refine glue c1 h0 h2 c3'.1 c3'.2.2 (fun E hE => ?_) ((ih (i + (D + 1 + D') + 1) (by omega) c1 (by omega)).1 (next (i + (D + 1 + D')) (by omega) c1 c4) h c3'.1)
              rwa [show E₁ ∪ E₂ = E by
                ext v
                rw [Finset.mem_union, hE₁, hE₂, hE]
                constructor
                · rintro ((u | ⟨n, hn, u⟩ | rfl) | ⟨n, hn, u⟩ | u)
                  exacts [Or.inl u, Or.inr (Or.inl ⟨n, by omega, u⟩), Or.inr (Or.inl ⟨D + 1, by omega, hbS⟩), Or.inr (Or.inl ⟨D + 1 + n, by omega, by rwa [show i + (D + 1 + n) = i + D + 1 + n by omega]⟩), Or.inr (Or.inr u)]
                · rintro (u | ⟨n, hn, u⟩ | u)
                  · exact Or.inl (Or.inl u)
                  · by_cases hl : n ≤ D
                    · exact Or.inl (Or.inr (Or.inl ⟨n, hl, u⟩))
                    · exact Or.inr (Or.inl ⟨n - (D + 1), by omega, by rwa [show i + D + 1 + (n - (D + 1)) = i + n by omega]⟩)
                  · exact Or.inr (Or.inr u)] at both
  -- the first part has one port only
  have N0 := F.some
  obtain ⟨hA, hB, hC⟩ := main N 1 (by omega) (by omega) one_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := oneSidedNest_some (F.cut 0 N0)
  have e0 := F.first
  have one : ∀ {x}, (x = p 0 ∨ x = q 0) → x = p 0 := fun h => h.elim id fun h => h.trans e0.symm
  have K := cont 0 N0 hA hB hC (p 0) (Or.inl rfl) ⟨y, hy, one hx ▸ hxy⟩ fun u v => by
    rcases X.order.before 0 (by omega) v with h | h | h | ⟨-, h⟩
    exacts [Or.inl (oneSidedMix_first (F.cut 0 N0) e0 (Or.inl h)), Or.inl (oneSidedMix_first (F.cut 0 N0) e0 (Or.inr h)), Or.inr (ends 0 u (Or.inl h) v), Or.inr (ends 0 u (Or.inr h) v)]
  have P0 := (P 0 N0.le).block le_rfl o0.le
  rw [← e0] at P0
  have R := P0.series K (fun v hv hvT => (Finset.mem_insert.1 hvT).resolve_right (disj N0 hv)) fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hy with h | h
    exacts [Or.inr h, Or.inl (one (edge hx h hxy).1)]
  rw [show S 0 ∪ insert (p 0) (T (0 + 1)) = growthNodes N S by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, hT, growthNodes, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (h | rfl | ⟨j, -, h2, h3⟩)
      exacts [⟨0, by omega, h⟩, ⟨0, by omega, P0.mem.1⟩, ⟨j, by omega, h3⟩]
    · rintro ⟨j, h1, h2⟩
      rcases Nat.eq_zero_or_pos j with rfl | h
      exacts [Or.inl h2, Or.inr (Or.inr ⟨j, by omega, by omega, h2⟩)]] at R
  exact (R.mono (by linarith)).good cap

/-- **The condition `DoorPairsOrder` is enough for all layers above a row.** -/
theorem doorPairs_sound : DoorPairsSound DoorPairsOrder :=
  ⟨doorPairs_good, fun M => ⟨fun _ _ _ => Or.inl (Or.inl rfl), fun _ _ _ _ => Or.inl (Or.inl rfl), fun _ _ _ _ h => by rcases h with h | h <;> cases h⟩⟩

end Row

/-! ## Nested rows, and the strategy -/

section Nest

variable {Ord : ℕ → (ℕ → MissKind) → Prop}

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {H : ℝ} {S : Finset V} {p q : V}

/-- **Rows with inner cuts of all six kinds and orders `Ord`, nested to any depth.**  A part is a single node, or a row (`DoorPairsLayout`) of any number of parts; it may be read from its other end.  A single link is a row with one cut.  `H` is what a cut beside the part weighs
at least. -/
inductive DoorPairsNest (Ord : ℕ → (ℕ → MissKind) → Prop) (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorPairsNest Ord G lo hi {v} v v H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorPairsNest Ord G lo hi S p q H) : DoorPairsNest Ord G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (h : ∀ i, i ≤ N → DoorPairsNest Ord G lo hi (S i) (p i) (q i) (H i)) :
      DoorPairsNest Ord G lo hi (growthNodes N S) (p 0) (p N) H'

/-- **Nested rows are parts, with one invariant** (`OneSidedMixInv`), whatever the kinds, the lengths and the depth are. -/
theorem DoorPairsNest.good (snd : DoorPairsSound Ord) (hs : OneSidedMixSpan G lo hi) (h : DoorPairsNest Ord G lo hi S p q H) : OneSidedMixGood G lo hi S p q H := by
  induction h with
  | node v hH => exact oneSidedMix_node v hH
  | flip _ ih => exact ih.flip
  | row X _ ih => exact snd.good X hs ih

theorem DoorPairsNest.mem (h : DoorPairsNest Ord G lo hi S p q H) : p ∈ S ∧ q ∈ S := by
  induction h with
  | node v => simp
  | flip _ ih => exact ih.symm
  | @row N S p q H o k H' X h ih => exact ⟨growth_sub (Nat.zero_le N) S (ih 0 (Nat.zero_le N)).1, growth_sub le_rfl S (ih N le_rfl).1⟩

omit [DecidableEq V] in
/-- The layout as one of `EstimatesOneSided`, with parts that cost nothing. -/
theorem DoorPairsLayout.old {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') :
    OneSidedLayout G lo hi N S p q (fun _ => 0) (fun _ => 0) H (fun _ => o) (fun _ => 2 * fullCutsBand * o) k H' := by
  have o0 : 0 < o := X.frame.pos 0 X.frame.some
  have b : 2 * o ≤ 2 * fullCutsBand * o ∧ 2 * fullCutsBand * o ≤ 201 / 100 * o := by unfold fullCutsBand; constructor <;> linarith
  exact ⟨X.frame, fun _ _ => ⟨by linarith, by linarith⟩, X.high, fun _ _ => Or.inl (by linarith), fun _ _ => Or.inl (by linarith)⟩

/-- A copy of nested rows inside another graph. -/
theorem DoorPairsNest.copy (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorPairsNest Ord G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorPairsNest Ord G' lo' hi' (S.map f) (f p) (f q) H := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H o k H' X h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorPairsNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

section Rule

variable {Ord : ℕ → (ℕ → MissKind) → Prop}

variable {I : Instance}

/-- The graph with its announced intervals consists of nested rows of this file from `s` to `t`, and every interval is `[ℓ, u]` with `u ≤ 201/100 ℓ`. -/
def DoorPairsNested (Ord : ℕ → (ℕ → MissKind) → Prop) (K : Known) : Prop := OneSidedMixSpan K.G K.lo K.hi ∧ ∃ H, DoorPairsNest Ord K.G K.lo K.hi Finset.univ K.s K.t H

theorem doorPairs_global (snd : DoorPairsSound Ord) {K : Known} (h : DoorPairsNested Ord K) : ∃ T, ModesGlobal K oneSidedMixRatio T := by
  obtain ⟨hs, H, h⟩ := h
  obtain ⟨T, hT⟩ := (h.good snd hs).plan
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Rows with inner cuts of all six kinds, nested to any depth**: `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights, all lengths and all depths. -/
theorem doorPairs_nested_of (snd : DoorPairsSound Ord) (h : DoorPairsNested Ord I.known) : ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  ((fullCutsRule_of_plan I).2.2 (fullCuts_global_mono oneSidedMix_ratio.2.2 (doorPairs_global snd h))).trans (min_le_right _ _)

/-- **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`**: a bound that some of them force on every strategy is at most `2 - 1/(1.5 · 10^11)`. -/
theorem doorPairs_no_family_of (snd : DoorPairsSound Ord) {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (DoorPairsNested Ord I.known ∨ OneSidedNestAll I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, h1, h2⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h2.trans (h1.elim (doorPairs_nested_of snd) oneSidedNest_all)

end Rule

/-! ## The instances exist -/

section Instances

variable {Ord : ℕ → (ℕ → MissKind) → Prop}

/-- **A good box** beside cuts of weight `o`: nested rows of this file, all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`, and two ports. -/
def DoorPairsBox (Ord : ℕ → (ℕ → MissKind) → Prop) (X : GrowthBox) (o : ℝ) : Prop :=
  @DoorPairsNest X.V X.dec Ord X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) o ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

/-- **The kinds of the cuts** `0, …, M` in a row of `M` boxes.  Each inner cut may have any of the six kinds; the first and the last cut may be full, the first also `into`, the last also `out`.  The order has the property `Ord`. -/
structure DoorPairsPattern (Ord : ℕ → (ℕ → MissKind) → Prop) (M : ℕ) (κ : ℕ → MissKind) : Prop where
  kind : ∀ i ≤ M, κ i = .full ∨ (κ i = .into ∧ i < M) ∨ (κ i = .out ∧ 1 ≤ i) ∨ (1 ≤ i ∧ i < M)
  order : Ord M κ

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- The intervals of a row of boxes. -/
theorem doorPairs_box_range {o : ℝ} (h : ∀ j a b, (X j).G.Adj a b → 0 < (X j).lo s(a, b) ∧ (X j).lo s(a, b) ≤ (X j).hi s(a, b) ∧ (X j).hi s(a, b) ≤ 2 * (X j).lo s(a, b)) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand)
    {κ : ℕ → MissKind} (u v : GrowthSum X) (huv : (missBox X o c κ).G.Adj u v) : 0 < (missBox X o c κ).lo s(u, v) ∧ (missBox X o c κ).lo s(u, v) ≤ (missBox X o c κ).hi s(u, v) ∧ (missBox X o c κ).hi s(u, v) ≤ 2 * (missBox X o c κ).lo s(u, v) := by
  show 0 < mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ∧ mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ≤ mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ∧
    mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ≤ 2 * mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v)
  rcases miss_adj_sub (show missAdj X κ u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
  · rw [mixedGlue_in, mixedGlue_in]; exact h j x y hxy
  · have ne : growthPos u ≠ growthPos v := by omega
    rw [mixedGlue_out _ _ ne, mixedGlue_out _ _ ne]
    have : o ≤ c s(u, v) * o := le_mul_of_one_le_left h0.le (hc _).1
    exact ⟨by linarith, by linarith, le_rfl⟩

/-- **The layout of a row of boxes**: its ends are single nodes, and part `j + 1` is a copy of the box `X j`. -/
theorem doorPairs_box_layout {o o' : ℝ} (hX : ∀ j, (X j).port false ≠ (X j).port true) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ)
    (ho : 9 / 5 * o ≤ o') : ∃ S : ℕ → Finset (GrowthSum X), DoorPairsLayout Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o) o κ o' ∧
      S 0 = {firstDoor X false 0} ∧ S (M + 1) = {firstDoor X false (M + 1)} ∧ @growthNodes _ (missBox X o c κ).dec (M + 1) S = @Finset.univ _ (missBox X o c κ).fin ∧
      ∀ j : Fin M, ∃ f : (X j).V ↪ GrowthSum X, S (j + 1) = (@Finset.univ _ (X j).fin).map f ∧ firstDoor X false (j + 1) = f ((X j).port false) ∧ firstDoor X true (j + 1) = f ((X j).port true) ∧
        ∀ x y, ((missBox X o c κ).G.Adj (f x) (f y) ↔ (X j).G.Adj x y) ∧ (missBox X o c κ).lo s(f x, f y) = (X j).lo s(x, y) ∧ (missBox X o c κ).hi s(f x, f y) = (X j).hi s(x, y) := by
  have co : ∀ e, o ≤ c e * o ∧ c e * o ≤ fullCutsBand * o := fun e => ⟨le_mul_of_one_le_left h0.le (hc e).1, mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let G : SimpleGraph (GrowthSum X) := (missBox X o c κ).G
  let l : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).lo) fun e => c e * o
  let u' : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * o)
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have e0 : S 0 = {firstDoor X false 0} := by
    rw [firstLinks_door_zero]
    ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
  have e1 : S (M + 1) = {firstDoor X false (M + 1)} := by
    rw [firstLinks_door_last]
    ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
  have parts : ∀ j : Fin M, ∃ f : (X j).V ↪ GrowthSum X, S (j + 1) = (@Finset.univ _ (X j).fin).map f ∧ firstDoor X false (j + 1) = f ((X j).port false) ∧ firstDoor X true (j + 1) = f ((X j).port true) ∧
      ∀ x y, (G.Adj (f x) (f y) ↔ (X j).G.Adj x y) ∧ l s(f x, f y) = (X j).lo s(x, y) ∧ u' s(f x, f y) = (X j).hi s(x, y) := fun j => by
    let fj := (X j).fin
    let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
    refine ⟨f, ?_, firstLinks_door_box .., firstLinks_door_box .., fun x y => ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, mixedGlue_in _ _ j x y, mixedGlue_in _ _ j x y⟩⟩
    · ext u
      simp only [hS, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rcases u with (_ | _) | ⟨j', x⟩ <;> intro hu
        · exact absurd hu (by simp [growthPos])
        · exact absurd hu (by have := j.isLt; simp only [growthPos]; omega)
        · obtain rfl : j' = j := Fin.ext (by simpa [growthPos] using hu)
          exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩; rfl
    · rcases miss_adj_sub (show missAdj X κ _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
      · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
        have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
        cases e1; cases e2; exact e3
      · have : growthPos (f x) = growthPos (f y) := rfl
        omega
  have base := (firstLinks_box_layout h0 (H := fun _ => o) (fun _ _ => le_rfl) (fun i _ => hS i) (g := (growthRow X o).G) (l := (growthRow X o).lo) (u' := (growthRow X o).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have pos : ∀ {i x y}, i < M + 1 → (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) → growthPos x ≠ growthPos y := fun {i x y} hi hx hy => by
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    omega
  have K : DoorPairsLayout Ord G l u' (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o) o κ o' := by
    refine ⟨⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi => miss_box_cut_of hκ.kind hX (fun _ _ => Iff.rfl) (Nat.le_of_lt_succ hi),
      fun i hi x y hx hy _ => ?_, base.apart, fun i j hij hj x hx y hy hxy => base.only i j hij hj x hx y hy (miss_adj_sub hxy), base.heavy, fun _ _ => ho⟩,
      fun i hi x y hx hy _ => ?_, fun i i0 i1 e => ?_, hκ.order⟩
    · rw [show l s(x, y) = c s(x, y) * o from mixedGlue_out _ _ (pos hi hx hy)]
      exact (co _).1
    · rw [show u' s(x, y) = 2 * (c s(x, y) * o) from mixedGlue_out _ _ (pos hi hx hy)]
      linarith [(co s(x, y)).2]
    · exact absurd (miss_door_inj hX i0 (by omega) e) (by simp)
  exact ⟨S, K, e0, e1, firstLinks_box_nodes fun i _ => hS i, parts⟩

/-- **A row of good boxes is good**, for every pattern and every length, if the next cuts weigh at least `9/5` as much. -/
theorem doorPairs_box {o o' : ℝ} (h : ∀ j, DoorPairsBox Ord (X j) o) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ)
    (ho : 9 / 5 * o ≤ o') : DoorPairsBox Ord (missBox X o c κ) o' := by
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).2.2) h0 hc hκ ho
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
  refine ⟨?_, doorPairs_box_range (fun j => (h j).2.1) h0 hc, fun h => by cases h⟩
  have := DoorPairsNest.row K fun i hi => by
    rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
    · rw [e0]; exact .node _ h0.le
    · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ h0.le
    · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
      let fj := (X j).fin
      let dj := (X j).dec
      rw [f1, f2, f3]; exact (h j).1.copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
  rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

end Boxes

theorem DoorPairsBox.flip {X : GrowthBox} {o : ℝ} (h : DoorPairsBox Ord X o) : DoorPairsBox Ord (oneSidedFlip X) o := by
  let _ : DecidableEq (oneSidedFlip X).V := X.dec
  let _ : Fintype (oneSidedFlip X).V := X.fin
  exact ⟨DoorPairsNest.flip h.1, h.2.1, h.2.2.symm⟩

/-- A copy of a good box consists of nested rows. -/
theorem DoorPairsBox.chain {X : GrowthBox} {o : ℝ} (h : DoorPairsBox Ord X o) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    OneSidedMixSpan G lo hi ∧ DoorPairsNest Ord G lo hi Finset.univ (e (X.port false)) (e (X.port true)) o := by
  let fX := X.fin
  let dX := X.dec
  refine ⟨fun a b hab => ?_, by simpa using h.1.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨a1, a2, a3⟩ := h.2.1 a b ((h1 a b).1 hab)
  rw [(h2 a b).1, (h2 a b).2]
  exact ⟨a1, a2, by linarith⟩

/-- A copy of a good box is an instance of this file. -/
theorem DoorPairsBox.nested {X : GrowthBox} {o : ℝ} (h : DoorPairsBox Ord X o) {K : Known} (hK : FirstCopy X K) : DoorPairsNested Ord K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold DoorPairsNested
  rw [h3, h4]
  obtain ⟨a, b⟩ := h.chain e h1 h2
  exact ⟨a, o, b⟩

/-- **A box with a plan is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]`: its copies have walks from port to port through all nodes, so it is connected. -/
theorem doorPairs_known_of {X : GrowthBox} (h1 : ∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) (h2 : X.port false ≠ X.port true)
    (plan : ∀ {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}, (∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) → (∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) →
      ∃ T : (Sym2 (Fin m) → ℝ) → List (Fin m), ∀ w, ModesTour G Finset.univ (e (X.port false)) (e (X.port true)) (T w))
    (h3 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) : ∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 := by
  let fX := X.fin
  let e : X.V ≃ Fin (Fintype.card X.V) := Fintype.equivFin X.V
  let G' : SimpleGraph (Fin (Fintype.card X.V)) := X.G.comap e.symm
  let lo' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.lo (E.map e.symm)
  let hi' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.hi (E.map e.symm)
  have hG : ∀ a b, G'.Adj (e a) (e b) ↔ X.G.Adj a b := fun a b => by simp [G']
  have hl : ∀ a b, lo' s(e a, e b) = X.lo s(a, b) ∧ hi' s(e a, e b) = X.hi s(a, b) := fun a b => by simp [lo', hi']
  have hE : ∀ E ∈ G'.edgeSet, 0 < lo' E ∧ lo' E ≤ hi' E ∧ hi' E ≤ 2 * lo' E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact h1 (e.symm a) (e.symm b) hE
  obtain ⟨T, hT⟩ := plan e hG hl
  have hT := hT fun _ => 0
  have hconn : G'.Connected := by
    have hr : ∀ v, G'.Reachable (e (X.port false)) v := fun v => by
      match hl' : T fun _ => 0, hT with
      | [], hT => simpa using hT.head
      | x :: l, hT =>
        obtain rfl : x = e (X.port false) := by simpa using hT.head
        exact EstimatesLower.reachable_of_chain l _ (hT.chain.imp fun _ _ h => h.1) v ((hT.mem v).2 (Finset.mem_univ v))
    have : Nonempty (Fin (Fintype.card X.V)) := ⟨e (X.port false)⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  let K : Known :=
    { n := Fintype.card X.V
      G := G'
      connected := hconn
      lo := lo'
      hi := hi'
      lo_pos := fun E h => (hE E h).1
      lo_le_hi := fun E h => (hE E h).2.1
      s := e (X.port false)
      t := e (X.port true)
      s_ne_t := fun a => h2 (e.injective a) }
  obtain ⟨a, b, h1, h2⟩ := h3
  have h3 : s(e a, e b) ∈ K.G.edgeSet := (hG a b).2 h1
  refine ⟨K, ⟨e, hG, hl, rfl, rfl⟩, le_antisymm ?_ ?_⟩
  · have : Nonempty K.G.edgeSet := ⟨⟨_, h3⟩⟩
    exact ciSup_le fun E => (div_le_iff₀ (hE E.1 E.2).1).2 (hE E.1 E.2).2.2
  · have h4 := hi_le_vartheta_mul K h3
    rw [show K.hi s(e a, e b) = 2 * K.lo s(e a, e b) from ((hl a b).2.trans h2).trans (congrArg _ (hl a b).1.symm)] at h4
    exact le_of_mul_le_mul_right h4 (hE _ h3).1

/-- **Every good box is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]` (compare `RowLengthsGood.known`). -/
theorem DoorPairsBox.known (snd : DoorPairsSound Ord) {X : GrowthBox} {o : ℝ} (h : DoorPairsBox Ord X o) (h2 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) : ∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 := by
  refine doorPairs_known_of h.2.1 h.2.2 (fun e _ _ _ hG hl => ?_) h2
  obtain ⟨hs, hN⟩ := h.chain e hG hl
  obtain ⟨T, hT⟩ := (hN.good snd hs).plan
  exact ⟨T, hT.tour⟩

/-! ### Trees of rows, and levels -/

/-- **Trees of rows with cuts of all six kinds.**  `DoorPairsTree Ord o' X`: the box `X` may stand beside cuts of weight `o'`.  A box is a row of any number `M` of boxes (`M = 0`: a single link), which may have different lengths, depths and weights; its cuts
have the weight `o` with `9/5 o ≤ o'`, and any `DoorPairsPattern`.  Every link has a lower end of its own in `[o, (1 + 10^-10) o]`, and twice that as upper end.  A box may be read from its other end. -/
inductive DoorPairsTree (Ord : ℕ → (ℕ → MissKind) → Prop) : ℝ → GrowthBox → Prop
  | flip {o : ℝ} {X : GrowthBox} (h : DoorPairsTree Ord o X) : DoorPairsTree Ord o (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ} (h0 : 0 < o) (h : ∀ j, DoorPairsTree Ord o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ)
      (ho : 9 / 5 * o ≤ o') : DoorPairsTree Ord o' (missBox X o c κ)

theorem DoorPairsTree.good {o : ℝ} {X : GrowthBox} (h : DoorPairsTree Ord o X) : DoorPairsBox Ord X o := by
  induction h with
  | flip _ ih => exact ih.flip
  | row h0 _ hc hκ ho ih => exact doorPairs_box ih h0 hc hκ ho

/-- **Rows with inner cuts of all six kinds, nested to any depth, of any lengths, with growth at least `9/5`.**  The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorPairs_tree_of (snd : DoorPairsSound Ord) {o : ℝ} {X : GrowthBox} (h : DoorPairsTree Ord o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  exact ⟨h.good.known snd link, fun I hI => doorPairs_nested_of snd (h.good.nested hI)⟩

/-- **Levels.**  Level `0` is a single link `[1, 2]`.  A box of level `n + 1` is a row of any number `M ≥ 1` of boxes of level `n`, which may differ, with cuts of weight `o n`; each row has its own length and its own pattern. -/
inductive DoorPairsLevels (Ord : ℕ → (ℕ → MissKind) → Prop) (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : DoorPairsLevels Ord o 0 oneSidedBase
  | flip {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels Ord o n X) : DoorPairsLevels Ord o n (oneSidedFlip X)
  | succ {n M : ℕ} (hM : 1 ≤ M) {X : Fin M → GrowthBox} (h : ∀ j, DoorPairsLevels Ord o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) :
      DoorPairsLevels Ord o (n + 1) (missBox X (o n) c κ)

section Levels

variable {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox}

theorem DoorPairsLevels.tree (snd : DoorPairsSound Ord) (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (h : DoorPairsLevels Ord o n X) : DoorPairsTree Ord (o n) X := by
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, snd.full _⟩ (by linarith)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (rowLengths_pos h0 h1 n) ih hc hκ (h1 n)

theorem doorPairs_card (h : DoorPairsLevels Ord o n X) : n + 2 ≤ Nat.card X.V := by
  have fin : ∀ X : GrowthBox, Finite X.V := fun X => let _ := X.fin; Finite.of_fintype _
  have h2 : Nat.card Bool = 2 := by simp
  induction h with
  | zero =>
    have := fin oneSidedBase
    have h := Nat.card_le_card_of_injective (β := oneSidedBase.V) (Sum.inl : Bool → GrowthSum _) Sum.inl_injective
    omega
  | flip _ ih => exact ih
  | @succ n M hM X h c hc k hk ih =>
    have := fin (missBox X (o n) c k)
    have := fin (X ⟨0, hM⟩)
    let f : Bool ⊕ (X ⟨0, hM⟩).V → GrowthSum X := Sum.map id fun x => ⟨⟨0, hM⟩, x⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => by simpa using h
    have h := Nat.card_le_card_of_injective (β := (missBox X (o n) c k).V) f hf
    rw [Nat.card_sum] at h
    have := ih ⟨0, hM⟩
    omega

/-- **Levels**: any depth, rows of any lengths, any growth `≥ 9/5`.  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` for all true weights. -/
theorem doorPairs_levels_of (snd : DoorPairsSound Ord) (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (h : DoorPairsLevels Ord o n X) : FullCutsSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := doorPairs_tree_of snd (h.tree snd h0 h1)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  have := doorPairs_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **All lengths and all patterns occur side by side, at every depth**: for any lengths `ℓ 0, …, ℓ (M - 1) ≥ 1`, any pattern `r j` in row `j` and any pattern `κ` of the cuts between the rows, there is a box of level `n + 2` with these rows as its boxes.  It is
solved, and its cuts have the kinds `κ`. -/
theorem doorPairs_exists_of (snd : DoorPairsSound Ord) (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (ℓ : Fin M → ℕ) (hℓ : ∀ j, 1 ≤ ℓ j) (r : Fin M → ℕ → MissKind) (hr : ∀ j, DoorPairsPattern Ord (ℓ j) (r j))
    {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) :
    ∃ Y : ∀ j, Fin (ℓ j) → GrowthBox, (∀ j i, DoorPairsLevels Ord o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) (r j)) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) (r j)) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) := by
  have ex : ∀ n, ∃ X, DoorPairsLevels Ord o n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ le_rfl (X := fun _ : Fin 1 => X) (fun _ => hX) (c := fun _ => 1) (fun _ => rowLengths_one) (κ := fun _ => .full) ⟨fun _ _ => Or.inl rfl, snd.full _⟩⟩
  obtain ⟨X, hX⟩ := ex n
  have low : ∀ j, DoorPairsLevels Ord o (n + 1) (missBox (fun _ : Fin (ℓ j) => X) (o n) (fun _ => 1) (r j)) := fun j => .succ (hℓ j) (fun _ => hX) (fun _ => rowLengths_one) (hr j)
  exact ⟨fun _ _ => X, fun _ _ => hX, doorPairs_levels_of snd h0 h1 (.succ hM low (fun _ => rowLengths_one) hκ), fun i hi => miss_box_cut_of hκ.kind (fun j => ((low j).tree snd h0 h1).good.2.2) (fun _ _ => Iff.rfl) hi⟩

end Levels

/-- A weaker condition on the order allows more trees. -/
theorem DoorPairsTree.mono {Ord' : ℕ → (ℕ → MissKind) → Prop} (hO : ∀ M κ, Ord M κ → Ord' M κ) {o : ℝ} {X : GrowthBox} (h : DoorPairsTree Ord o X) : DoorPairsTree Ord' o X := by
  induction h with
  | flip _ ih => exact .flip ih
  | row h0 _ hc hκ ho ih => exact .row h0 ih hc ⟨hκ.kind, hO _ _ hκ.order⟩ ho

end Instances

/-! ## Rows with runs on both sides of one single link -/

/-- **Trees of rows, at growth at least `9/5`**, in which inner runs may stand on both sides of one single link: the box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorPairs_tree {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorPairsOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorPairs_tree_of doorPairs_sound h

/-- **Every tree of `EstimatesDoorAny` is a tree of this file.** -/
theorem doorPairs_tree_any {o : ℝ} {X : GrowthBox} (h : DoorAnyTree o X) : DoorPairsTree DoorPairsOrder o X := by
  induction h with
  | flip _ ih => exact .flip ih
  | row h0 _ hc hκ ho ih => exact .row h0 ih hc ⟨hκ.kind, doorPairs_order_any hκ.order⟩ ho

/-- **Levels, any depth, rows of any lengths, any growth `≥ 9/5`.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` for all true weights. -/
theorem doorPairs_levels {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels DoorPairsOrder o n X) : FullCutsSolved n X := doorPairs_levels_of doorPairs_sound h0 h1 h

/-- **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`.** -/
theorem doorPairs_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (DoorPairsNested DoorPairsOrder I.known ∨ OneSidedNestAll I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 :=
  doorPairs_no_family_of doorPairs_sound h

/-- **Two runs of any lengths and any open cuts, with one single link `j` between them**, are a pattern of this file.  If there is an inner open cut on both sides of the link, it is not a pattern of `EstimatesDoorAny`. -/
theorem doorPairs_two {M j : ℕ} {κ : ℕ → MissKind} (h0 : κ 0 = .full) (hM : κ M = .full) (j0 : 0 < j) (jM : j < M) (hj : κ j = .one) (ho : ∀ i ≤ M, i ≠ j → ThreeOpen (κ i)) :
    DoorPairsPattern DoorPairsOrder M κ ∧ (2 ≤ j → j + 2 ≤ M → ¬ DoorAnyPattern M κ) := by
  have one : ∀ i ≤ M, κ i = .one ∨ κ i = .into ∨ κ i = .out → i = j := fun i hi h => by_contra fun hn => by
    rcases ho i hi hn with e | e | e <;> rw [e] at h <;> rcases h with h | h | h <;> cases h
  refine ⟨⟨fun i hi => ?_, ⟨fun i hi _ => ?_, fun i i0 hi _ => ?_, fun i j' hij hj' a b _ => ?_⟩⟩, fun a b h => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inl h0
    · rcases Nat.lt_or_ge i M with u | u
      · exact Or.inr (Or.inr (Or.inr ⟨i0, u⟩))
      · obtain rfl : i = M := by omega
        exact Or.inl hM
  · by_cases e : i = j
    · exact Or.inr (Or.inr (Or.inl (e ▸ hj)))
    · exact Or.inl (ho i (by omega) e)
  · by_cases e : i + 1 = j
    · exact Or.inr (Or.inr (Or.inl (e ▸ hj)))
    · exact Or.inl (ho _ (by omega) e)
  · have e1 := one i (by omega) (a.imp id Or.inl)
    have e2 := one j' hj' (b.imp id Or.inr)
    omega
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact h.order.lone n (by omega) (by omega) (ho n (by omega) (by omega)) hj (ho (n + 2) (by omega) (by omega))

/-- **The new rows occur at every depth, for all lengths of the two runs**: for every `n`, and every pattern `κ` of `doorPairs_two` in a row of `M` rows of `M` boxes, there is a box of level `n + 2` in which every one of these rows, and the row of the rows, has the cuts `κ`.
It is an instance with `ϑ = 2`, and it is solved. -/
theorem doorPairs_two_exists {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M j : ℕ} {κ : ℕ → MissKind} (k0 : κ 0 = .full) (kM : κ M = .full) (j0 : 0 < j) (jM : j < M) (hj : κ j = .one) (ho : ∀ i ≤ M, i ≠ j → ThreeOpen (κ i)) :
    ∃ Y : Fin M → Fin M → GrowthBox, (∀ j i, DoorPairsLevels DoorPairsOrder o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) :=
  have h := (doorPairs_two k0 kM j0 jM hj ho).1
  doorPairs_exists_of doorPairs_sound h0 h1 n (by omega) (fun _ => M) (fun _ => by omega) (fun _ => κ) (fun _ => h) h

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorPairs
