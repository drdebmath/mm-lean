module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorLadder

@[expose] public section

/-!
# Online exploration, variant `estimates`: long ladders of single links with pairs and one-sided cuts inside, as parts at growth `9/5`, at `ϑ = 2`

Hub task #7707 (continues #7703, `EstimatesDoorLadder`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

`EstimatesDoorLadder` finds a price (half the ring) for long ladders of single links whose inner cuts are all pairs and whose end cuts are full.  It leaves open the ladders with another inner cut: full, with three links, or one-sided.
**Here the one-sided kinds are done**: the inner cuts may be pairs, `into`, `out` and single cuts, any number of them in any order, and the end cuts of any kind.  **Ladders with an inner cut that is full or has three links stay open.**

`o` is the lower end of the cuts of a row, `M` the number of its boxes, `N = M + 1` that of its cuts, `β = 1 + 10^-10`.  A *ladder* is a row whose boxes are single links; the link of part `i` is its *rung*.
`pair`: two links without a common port.  `into`: both ports of the part before it are linked to the same port behind it.  `out`: the same from the other end.  `one`: a single link.

## Results

1. **Such a ladder has a price** (`doorLadderCuts_part`): `N ≥ 6` cuts, links of the cuts in `[o, 2 o + g]` with `40 N g ≤ o`, rungs `≤ 28/25 o`, inner cuts as above.  The robot goes out and back for twice the price; no walk from end to end and no closed tour costs less than the price; two closed tours save at most `9/5 o`.
2. **At growth `9/5` this holds for every such ladder with `M ≥ 5` links** (`doorLadderCuts_tree_links`): for every length if the factors of the cuts are `1` (intervals `[o, 2 o]`, so `g = 0`), and up to `M = 10^8` with any factors in `[1, β]`.
3. **Rows over such ladders have a price again**, at any depth and length (`DoorLadderCutsTree.box`, `doorLadderCuts_tree_row`), if the savings fit as in `EstimatesDoorClosed` and neighbours save at most `2 o` together.  All trees of `EstimatesDoorLadder` are included.
4. **Runs at the root over such trees** (`doorLadderCuts_tree`): ratio at most `2 - 1/(1.5 · 10^11)`.
5. **They occur** (`doorLadderCuts_exists`): ladders of any length `m ≥ 5` with any word of pairs and `into` cuts inside, or any word of pairs and `out` cuts, any number of levels below the root.
6. **No family of the instances of 4. proves row E2 at `ϑ = 2`** (`doorLadderCuts_no_family`).

## Why it works

*The robot looks before it goes on.*  It goes through the ladder and comes home, and at each part it decides whether to go over the rung now.  At a pair it goes on at once if the link in front of it weighs at most the rung and a *room*; the room is about `o/2` before a cut that is no pair, and it halves with every pair before that (`doorLadderCutsRoomAt`).
Otherwise it goes over the rung, sees the other link of the pair as well, and takes the better one.  On its way home it knows both links, and it either uses the second link or goes back over the first one and the rung.  At the other three kinds all links of the cut share a port, and the robot sees enough at that port.
*What it pays* (`doorLadderCutsCost`) is at most twice the least walk, that is all rungs and the least link of every cut; and at most two closed tours less a saving at every cut: `2 o` at the first one, `22/25 o` at a cut that is no pair, `7/4` of the next room at a pair (`doorLadderCutsSave`).
*Offline, from end to end.*  A walk may leave out a rung, but then it passes a cut next to it three times, and this costs `2 o` more, while a rung costs at most `28/25 o`.  One such cut could pay for two rungs only in a zigzag, and `DoorLadderCutsRow.zigzag` shows that none of the four kinds of cuts allows one.
*Closed tours* pay for each cut either the least links at both ports, or the least link twice and the rung.  Two closed tours may leave out one cut or fall apart at one part; this saves at most `4 o + 2 g`.
*The savings add up to more than `22/5 o`* from `6` cuts on (`doorLadderCuts_saves`), and this is why the price is at most `9/5 o` above two closed tours.
*Full cuts and cuts with three links* do allow the zigzag: a walk may pass `c d`, `d c'`, `c' d'` and leave out both rungs.  Then the least walk of this file is no bound.

All statements below are proved.  Before the proof was written the strategy and the two bounds were compared by a small program: on random ladders with `2` to `14` cuts the strategy paid at most its bound, and on 1500 ladders with at most `6` cuts the offline bounds were at most the exact optimum (with `g = 0`).  This was a computation; no proof uses it.

## Status

"Sound" is `DoorPairsSound Ord`.  "Frame" is `MissFrame` with one lower end `o`.  "Row" is `DoorLadderCutsRow G B N p q k`, "run" is `ClosedRun` with parts `S i = {p i, q i}`.  "Weights" is `DoorLadderCutsLim G N p q o g w`: links of the cuts in `[o, 2 o + g]`, rungs in `[0, 28/25 o]`.  "Small" is `0 < o`, `0 ≤ g ≤ o/4`.  "Fit" is `DoorGrowthSaves`.  "Near" is `e i + e (i + 1) ≤ 2 o` for all `i < N`.
"Behind" is the strategy `DoorLadderCutsGo` at both ports of part `i + 1` for all weights seen.  Names without a prefix are in the namespace `DoorLadderCutsRow`.

| Source | Lean | Status |
|---|---|---|
| (none) ways out with a way home that visits the rest | `DoorLadderCutsSame.sub`, `DoorLadderCutsWay.mono`, `doorLadderCuts_end`, `doorLadderCuts_go`, `doorLadderCuts_then`, `doorLadderCuts_walk`, `doorLadderCuts_two`, `doorLadderCuts_three`, `doorLadderCuts_four`, `doorLadderCuts_loop` | PROVED (hypotheses: ways and walks that fit together, links along the walks, and the stated costs) |
| (none) least links, rungs, rooms and savings | `doorLadderCuts_port_le`, `doorLadderCuts_le_port`, `doorLadderCuts_room_at`, `doorLadderCuts_room_pair`, `doorLadderCuts_save_le`, `doorLadderCuts_rung_eq`, `doorLadderCuts_rung_ne`, `doorLadderCuts_rung`, `doorLadderCuts_best` | PROVED (hypotheses: a link at the port; for the second a bound `≤ 10 o` for all links there; for the room and the savings small, a pair, or `0 < i`; for the rungs the names of the two ports; for the last a link to the next part) |
| (none) one cut more; nodes of the rest | `doorLadderCuts_cost`, `doorLadderCuts_rest` | PROVED (hypotheses: `i < N`, the ports; for the first bounds `P`, `Q` for the links at the ports, the rung `r`, and five linear inequalities) |
| (none) ports, links and rungs of a row; a round trip from the strategy | `inner`, `port`, `own`, `cross`, `size`, `round` | PROVED (hypotheses: row, the ports, `i ≤ N` or `i < N`; for `size` also `0 < o` and weights; for `round` the strategy at part `i` for all weights seen) |
| (none) one step of the strategy, for each kind of cut | `step`, `step_here`, `step_there`, `step_one`, `step_pair` | PROVED (hypotheses: row, `i < N`, behind; for all but the first small and the links of the cut; for `step` the walk out and a walk home with their costs) |
| (none) **the strategy and the round trip through the whole ladder** | `strategy`, `trip` | PROVED (hypotheses: row, small) |
| (none) sums over a part; ports of a run; what is paid for a part and a cut; least links | `doorLadderCuts_sum`, `doorLadderCuts_out`, `doorLadderCuts_inn`, `self`, `in_part`, `node`, `pay`, `pay_first`, `pay_last`, `least` | PROVED (hypotheses: two different ports, run; for `pay_first` and `least` row; for `least` also small and weights) |
| (none) **no zigzag; the bound for walks from end to end** | `zigzag`, `walk` | PROVED (hypotheses: row, run; for the first the numbers of passages `1`, `3`, `1` and two rungs left out; for the second small, weights, `N ≥ 1`, every cut passed an odd number of times) |
| (none) **the bound for closed tours; losses** | `closed`, `loss`, `no_loss` | PROVED (hypotheses: run; for the first also row, small, weights, `N ≥ 1`, every cut passed an even number of times; for the last joined ends) |
| (none) the savings in all | `doorLadderCuts_saves` | PROVED (hypotheses: `0 < o`, `0 ≤ g`, `N ≥ 6`, `40 N g ≤ o`, the last cut no pair) |
| (none) kinds of cuts from both ends; ladders as rows | `doorLadderCuts_kind_rev`, `doorLadderCuts_last`, `doorLadderCuts_row` | PROVED (hypotheses: a kind of this file; frame; for the last also parts `{p i, q i}`, a rung in each inner part, inner cuts of these kinds, all nodes in `B`) |
| (none) **the price of a ladder** | `doorLadderCuts_half`, `doorLadderCuts_part` | PROVED (hypotheses: frame, `N ≥ 6`, parts `{p i, q i}`, inner cuts pairs, `into`, `out` or single, each inner part a link with `0 ≤ lo ≤ hi ≤ 2 lo` and `hi ≤ 28/25 o`, `0 ≤ g`, `40 N g ≤ o`, upper ends of the cuts `≤ 2 o + g`) |
| (none) priced parts and boxes | `DoorLadderCutsPriced.flip`, `doorLadderCuts_node`, `doorLadderCuts_box_parts`, `doorLadderCuts_box_part`, `doorLadderCuts_box_nest` | PROVED (hypotheses: a priced part; numbers `≥ 0`; for the boxes a copy that keeps links and intervals, the layout from `doorPairs_box_layout`, `0 < o₁`, and boxes `DoorLadderCutsBox` or `DoorPairsTree Ord o₁`) |
| (none) a box with no node beside its ports is one link | `doorLadderCuts_link` | PROVED (hypotheses: `DoorPairsTree Ord o`, every node a port) |
| (none) **trees have prices** | `DoorLadderCutsTree.pairs`, `DoorLadderCutsTree.box` | PROVED (hypotheses: `DoorLadderCutsTree Ord o E`) |
| (none) **long ladders at growth `9/5` are trees** | `doorLadderCuts_tree_links` | PROVED (hypotheses: `0 < o₁ ≤ o`, boxes `DoorPairsTree Ord o₁` with no node beside the two ports, factors in `[1, β]`, `M ≥ 5`, and factors `1` or `M ≤ 10^8`, `DoorPairsPattern Ord`, inner cuts pairs, `into`, `out` or single, `9/5 o ≤ o'`) |
| (none) **rows over trees are trees** | `doorLadderCuts_tree_row` | PROVED (hypotheses: `M ≥ 1`, `o > 0`, boxes `DoorLadderCutsTree Ord o (E j)`, `E j ≤ 10/9 β o`, and `E j ≤ o` for all but at most `7` boxes, near, factors in `[1, β]`, `DoorPairsPattern Ord`, `9/5 o ≤ o'`) |
| (none) **instances with `ϑ = 2`, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorLadderCuts_root_plan`, `doorLadderCuts_tree` | PROVED (hypotheses: sound, `o > 0`, boxes `DoorLadderCutsTree Ord o (E j)`, factors in `[1, β]`, `DoorShortPattern`; for the first a copy with the same links and intervals) |
| (none) **such ladders at every depth** | `doorLadderCuts_exists` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `m ≥ 5`, end cuts of the ladder full, its inner cuts all pairs or `into`, or all pairs or `out`; `1 ≤ m' n` and patterns `DoorPairsPattern DoorNoFullOrder` for the rows above; `2 ≤ M`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorLadderCuts_no_family` | PROVED (hypotheses: sound; every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) long ladders with a full inner cut, or one with three links | none | NOT STATED, see below |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Long ladders (`9` links or more) with an inner cut that is full or has three links**, even one such cut.  There a walk may pass the cut three times and leave out the rungs on both sides.  Neither a price nor a lower bound is proved for them.
* **Order of the cuts inside trees.**  The price (`doorLadderCuts_part`) allows every order.  The trees also need `DoorPairsPattern Ord` with a sound `Ord`, as in the older files.  For `DoorNoFullOrder` this excludes some words with both `into` and `out`, or with single cuts, for example a short run of pairs from an `into` cut to an `out` cut behind it.  `doorLadderCuts_exists` has only words without `out`, or without `into`, and no single inner cuts.
* **Ladders with factors other than `1` and more than `10^8` links** with an inner cut that is no pair; if all inner cuts are pairs and the end cuts full, `EstimatesDoorLadder` has them.
* **Long rows that mix `8` single links or more with other boxes**, if the savings do not fit; and rows in which a single link that saves more than `o` stands beside a box with which it saves more than `2 o`, unless the whole row is a tree of `EstimatesDoorClosed`.
* Growth below `9/5`; links of the parts above `28/25 o`; links with intervals that do not lie in `[o, 2 β o]` with one `o` for all cuts of a row, or with a ratio of the ends other than `2`; `ϑ ≠ 2`.
* Runs with a door at both ends inside a further level (#7693); inner `into` and `out` cuts at the root; a root whose first or last cut is not one link; single links shared in a way that `DoorShortPattern` does not have.
* The numbers `22/25`, `7/4`, `28/25`, `40` and the bound `9/5 o` for the savings are not claimed to be best.
* A family of instances that forces the ratio `2`, and row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorLadderCuts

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
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorClosed
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorLadder

/-! ## Ways out with a way back that visits the rest -/

section Ways

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {a b c t z z' : V} {L L' U U' : Finset V} {K K' : (Sym2 V → ℝ) → Prop} {C C' D : (Sym2 V → ℝ) → ℝ} {l : List V}

/-- The weights `w` and `ν` agree on all links at the nodes of `L`. -/
def DoorLadderCutsSame (L : Finset V) (ν w : Sym2 V → ℝ) : Prop := ∀ e, (∃ v ∈ L, v ∈ e) → w e = ν e

omit [DecidableEq V] in
theorem DoorLadderCutsSame.sub {ν w : Sym2 V → ℝ} (h : DoorLadderCutsSame L' ν w) (hL : L ⊆ L') : DoorLadderCutsSame L ν w := fun e ⟨v, hv, he⟩ => h e ⟨v, hL hv, he⟩

/-- **A way from `a` to `t` and home to `z`**, in all for at most `C`: the nodes `L` have been visited before, and the way home visits all nodes of `U` that are still left, whatever the robot has seen.  `K` is what it knows of the weights at the start. -/
def DoorLadderCutsWay (G : SimpleGraph V) (B : Finset V) (K : (Sym2 V → ℝ) → Prop) (a t z : V) (L U : Finset V) (C : (Sym2 V → ℝ) → ℝ) : Prop :=
  ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B a t (W w)) ∧
    ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => K w ∧ DoorLadderCutsSame (L ∪ (W ν).toFinset) ν w) t z (U \ (L ∪ (W ν).toFinset)) fun w => C w - walkWeight w (W w)

theorem DoorLadderCutsWay.mono (h : DoorLadderCutsWay G B K a t z L U C) (hK : ∀ w, K' w → K w) (hL : L ⊆ L') (hU : ∀ v ∈ U', v ∈ U ∨ v ∈ L') (hC : ∀ w, K' w → C w ≤ D w) : DoorLadderCutsWay G B K' a t z L' U' D := by
  obtain ⟨W, w1, w2, w3⟩ := h
  refine ⟨W, w1, w2, fun ν => (w3 ν).mono (fun w hw => ⟨hK w hw.1, hw.2.sub (Finset.union_subset_union_left hL)⟩) (fun v hv => ?_) fun w hw => by linarith [hC w hw.1]⟩
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
  rw [Finset.mem_union, not_or] at h2
  exact Finset.mem_sdiff.2 ⟨(hU v h1).resolve_right h2.1, fun h => (Finset.mem_union.1 h).elim (fun h => h2.1 (hL h)) h2.2⟩

/-- At the last node nothing is left to do. -/
theorem doorLadderCuts_end (ht : t ∈ B) (hU : ∀ v ∈ U, v = t) (hC : ∀ w, K w → 0 ≤ C w) : DoorLadderCutsWay G B K t t t L U C :=
  ⟨fun _ => [t], fun _ _ => Or.inl rfl, fun _ => ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rwa [List.mem_singleton.1 hv]⟩, fun _ => growth_stay ht (fun v hv => hU v (Finset.mem_sdiff.1 hv).1) fun w hw => by simpa [walkWeight] using hC w hw.1⟩

/-- **First along `l`, then on**; the rest may depend on all weights seen on `l`. -/
theorem doorLadderCuts_go (hl : LooksWay G B a b l) (h : ∀ ν, DoorLadderCutsWay G B (fun w => K w ∧ DoorLadderCutsSame l.toFinset ν w) b t z (L ∪ l.toFinset) U fun w => C w - walkWeight w l) :
    DoorLadderCutsWay G B K a t z L U C := by
  choose T t1 t2 t3 using h
  obtain ⟨W', h1, h2⟩ := doorLadder_glue (W := fun _ => l) (fun _ _ => Or.inl rfl) (fun _ => hl) t1 t2
  refine ⟨W', h1, fun w => (h2 w).1, fun ν => ?_⟩
  have mem : ∀ v, v ∈ W' ν ↔ v ∈ l ∨ v ∈ T (doorLadderSeen l ν) ν := (h2 ν).2.1
  have sub : L ∪ l.toFinset ∪ (T (doorLadderSeen l ν) ν).toFinset = L ∪ (W' ν).toFinset := by
    ext v; simp only [Finset.mem_union, List.mem_toFinset, mem]; tauto
  have R := t3 (doorLadderSeen l ν) ν
  rw [sub] at R
  refine R.mono (fun w hw => ⟨⟨hw.1, fun e he => ?_⟩, hw.2⟩) subset_rfl fun w hw => ?_
  · obtain ⟨v, hv, he⟩ := he
    rw [List.mem_toFinset] at hv
    rw [doorLadder_seen ⟨v, hv, he⟩]
    exact hw.2 e ⟨v, by simp [mem, hv], he⟩
  · have e : doorLadderSeen l w = doorLadderSeen l ν := doorLadder_seen_eq fun e ⟨v, hv, he⟩ => hw.2 e ⟨v, by simp [mem, hv], he⟩
    have := (h2 w).2.2 w
    rw [e] at this
    linarith

/-- **At the end of the way home, a little further**: from `z` to `z'`, by a plan that may depend on the weights at `a`, `z` and `L`. -/
theorem doorLadderCuts_then (h1 : DoorLadderCutsWay G B K a t z L U C) (h2 : ∀ ν, GrowthPlan G B (fun w => K w ∧ DoorLadderCutsSame (insert a (insert z L)) ν w) z z' U' fun w => D w - C w) {R : Finset V} (hR : ∀ v ∈ R, v ∈ U ∨ v ∈ U' ∨ v ∈ L) :
    DoorLadderCutsWay G B K a t z' L R D := by
  classical
  obtain ⟨W, w1, w2, w3⟩ := h1
  refine ⟨W, w1, w2, fun ν => (w3 ν).seq (fun ν' => (h2 fun e => if z ∈ e then ν' e else ν e).mono (fun w hw => ⟨hw.1.1, fun e he => ?_⟩) subset_rfl fun w _ => by linarith) fun v hv => ?_⟩
  · beta_reduce
    split_ifs with c
    · exact hw.2 e c
    · obtain ⟨v, hv, he⟩ := he
      refine hw.1.2 e ⟨v, ?_, he⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_of_mem_head? (by rw [(w2 ν).head]; rfl)))
      · rcases Finset.mem_insert.1 hv with rfl | hv
        · exact absurd he c
        · exact Finset.mem_union_left _ hv
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    rcases hR v h1 with h | h | h
    exacts [Or.inl (Finset.mem_sdiff.2 ⟨h, h2⟩), Or.inr h, absurd (Finset.mem_union_left _ h) h2]

omit [DecidableEq V] in
/-- A fixed walk as a plan. -/
theorem doorLadderCuts_walk (hl : LooksWay G B a b l) (hU : ∀ v ∈ U, v ∈ l) (hC : ∀ w, K w → walkWeight w l ≤ C w) : GrowthPlan G B K a b U C :=
  ⟨fun _ => l, fun _ _ => Or.inl rfl, fun w => ⟨hl, hU, hC w⟩⟩

omit [DecidableEq V] in
theorem doorLadderCuts_two (h : BranchLink G B a b) : LooksWay G B a b [a, b] := ⟨rfl, rfl, by simpa using h, fun v hv => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl; exacts [h.2.1, h.2.2]⟩

omit [DecidableEq V] in
theorem doorLadderCuts_three (h : BranchLink G B a b) (h' : BranchLink G B b c) : LooksWay G B a c [a, b, c] := ⟨rfl, rfl, by simpa using ⟨h, h'⟩, fun v hv => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl; exacts [h.2.1, h.2.2, h'.2.2]⟩

omit [DecidableEq V] in
theorem doorLadderCuts_four (h : BranchLink G B a b) (h' : BranchLink G B b c) (h'' : BranchLink G B c z) : LooksWay G B a z [a, b, c, z] := ⟨rfl, rfl, by simpa using ⟨h, h', h''⟩, fun v hv => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl; exacts [h.2.1, h.2.2, h'.2.2, h''.2.2]⟩

/-- **Along `l`, a round trip from its end `b`, and home from `b`** along a walk that may depend on what is seen at `b`, on `l` and at `L`. -/
theorem doorLadderCuts_loop (I : DoorLadderCutsWay G B K' b t b ∅ U' C') (hK : ∀ w, K w → K' w) (hl : LooksWay G B a b l)
    (h : ∀ ν, ∃ l', LooksWay G B b z l' ∧ (∀ v ∈ U, v ∈ U' ∨ v ∈ L ∨ v ∈ l ∨ v ∈ l') ∧ ∀ w, K w → DoorLadderCutsSame (L ∪ l.toFinset) ν w → walkWeight w l + walkWeight w l' + C' w ≤ D w) :
    DoorLadderCutsWay G B K a t z L U D := by
  have cov : ∀ ν, ∀ v ∈ U, v ∈ U' ∨ v ∈ U.filter (fun v => v ∈ Classical.choose (h ν)) ∨ v ∈ L ∪ l.toFinset := fun ν v hv => by
    rcases (Classical.choose_spec (h ν)).2.1 v hv with c | c | c | c
    exacts [Or.inl c, Or.inr (Or.inr (Finset.mem_union_left _ c)), Or.inr (Or.inr (Finset.mem_union_right _ (List.mem_toFinset.2 c))), Or.inr (Or.inl (Finset.mem_filter.2 ⟨hv, c⟩))]
  refine doorLadderCuts_go hl fun ν₀ => ?_
  have I' : DoorLadderCutsWay G B (fun w => K w ∧ DoorLadderCutsSame l.toFinset ν₀ w) b t b (L ∪ l.toFinset) U' C' := I.mono (fun w hw => hK w hw.1) (Finset.empty_subset _) (fun v hv => Or.inl hv) fun _ _ => le_rfl
  refine doorLadderCuts_then (U' := U \ (U' ∪ (L ∪ l.toFinset))) I' (fun ν => ?_) fun v hv => ?_
  · obtain ⟨l', h1, h2, h3⟩ := h ν
    refine doorLadderCuts_walk h1 (fun v hv => ?_) fun w hw => ?_
    · obtain ⟨v1, v2⟩ := Finset.mem_sdiff.1 hv
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at v2
      rcases h2 v v1 with c | c | c | c
      exacts [absurd c v2.1, absurd c v2.2.1, absurd c v2.2.2, c]
    · have := h3 w hw.1.1 (hw.2.sub fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
      linarith
  · by_cases c : v ∈ U' ∪ (L ∪ l.toFinset)
    · rcases Finset.mem_union.1 c with c | c
      exacts [Or.inl c, Or.inr (Or.inr c)]
    · exact Or.inr (Or.inl (Finset.mem_sdiff.2 ⟨hv, c⟩))

end Ways

/-! ## A ladder, its bounds, and the strategy -/

section Ladder

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {N : ℕ} {p q : ℕ → V} {k : ℕ → MissKind} {o g : ℝ} {w : Sym2 V → ℝ} {i : ℕ} {c d : V}

/-- **A ladder in which no inner cut is full or has three links**, for the robot.  Each cut `i` is one of four: all its links are at the port `c` where the robot arrives; or at the other port `d`; or all lead to one port behind it; or it is an inner pair. -/
structure DoorLadderCutsRow (G : SimpleGraph V) (B : Finset V) (N : ℕ) (p q : ℕ → V) (k : ℕ → MissKind) : Prop where
  first : p 0 = q 0
  last : p N = q N
  rung : ∀ i, 0 < i → i < N → G.Adj (p i) (q i)
  mem : ∀ i ≤ N, p i ∈ B ∧ q i ∈ B
  shape : ∀ i < N, ∀ c d, GrowthPair p q i c d → ((∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj d y → d = c) ∨
    (c ≠ d ∧ (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj d y) ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c y) ∨
    (c ≠ d ∧ ∃ e, (e = p (i + 1) ∨ e = q (i + 1)) ∧ G.Adj c e ∧ G.Adj d e ∧ ∀ x y, (x = c ∨ x = d) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → y = e) ∨
    (c ≠ d ∧ k i = .pair ∧ i + 1 < N ∧ ∃ e e', GrowthPair p q (i + 1) e e' ∧ G.Adj c e ∧ G.Adj d e' ∧ ¬ G.Adj c e' ∧ ¬ G.Adj d e)

/-- **The weights**: the links of the cuts weigh between `o` and `2 o + g`, the links of the parts at most `28/25 o`. -/
def DoorLadderCutsLim (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (o g : ℝ) (w : Sym2 V → ℝ) : Prop :=
  (∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ w s(x, y) ∧ w s(x, y) ≤ 2 * o + g) ∧ ∀ i, 0 < i → i < N → 0 ≤ w s(p i, q i) ∧ w s(p i, q i) ≤ 28 / 25 * o

/-- The least link of cut `i` at the port `x`; `10 o` if there is none. -/
noncomputable def doorLadderCutsPort (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (i : ℕ) (x : V) (w : Sym2 V → ℝ) : ℝ := min (missWeight G (10 * o) w s(x, p (i + 1))) (missWeight G (10 * o) w s(x, q (i + 1)))

/-- The least link of cut `i`. -/
noncomputable def doorLadderCutsLeast (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := min (doorLadderCutsPort G p q o i (p i) w) (doorLadderCutsPort G p q o i (q i) w)

/-- The link of part `i`; `0` if the part is one node. -/
noncomputable def doorLadderCutsRung (p q : ℕ → V) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := @ite ℝ (p i = q i) (Classical.dec _) 0 (w s(p i, q i))

/-- **What a closed tour pays at least for part `i` and cut `i`**: the least links at both ports, or twice the least link of the cut and the link of the part. -/
noncomputable def doorLadderCutsTour (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  min (doorLadderCutsPort G p q o i (p i) w + doorLadderCutsPort G p q o i (q i) w) (2 * doorLadderCutsLeast G p q o i w + doorLadderCutsRung p q i w)

/-- Is the cut a pair? -/
def doorLadderCutsPair : MissKind → Bool
  | .pair => true
  | _ => false

/-- The room `n` cuts before the end: about `o / 2`, and half of the room behind it before a pair. -/
noncomputable def doorLadderCutsRoomAt (N : ℕ) (k : ℕ → MissKind) (o g : ℝ) : ℕ → ℝ
  | 0 => o / 2 - g
  | n + 1 => if doorLadderCutsPair (k (N - (n + 1))) = true then doorLadderCutsRoomAt N k o g n / 2 - g / 2 else o / 2 - g

/-- **The room at part `i`.**  The robot goes over a pair without a look at the other port if its link weighs at most the link of the part and the room of the next part. -/
noncomputable def doorLadderCutsRoom (N : ℕ) (k : ℕ → MissKind) (o g : ℝ) (i : ℕ) : ℝ := doorLadderCutsRoomAt N k o g (N - i)

/-- **What the robot saves at cut `i` against two closed tours.** -/
noncomputable def doorLadderCutsSave (N : ℕ) (k : ℕ → MissKind) (o g : ℝ) (i : ℕ) : ℝ := if i = 0 then 2 * o else if doorLadderCutsPair (k i) = true then 7 / 4 * doorLadderCutsRoom N k o g (i + 1) - g / 4 else 22 / 25 * o

/-- **The least walk from part `i` to the end**: all links of the parts, and the least link of every cut. -/
noncomputable def doorLadderCutsLow (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.Ico i N, (doorLadderCutsRung p q j w + doorLadderCutsLeast G p q o j w)

/-- Two closed tours from part `i` on, less the savings. -/
noncomputable def doorLadderCutsRound (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (k : ℕ → MissKind) (o g : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.Ico i N, (2 * doorLadderCutsTour G p q o j w - doorLadderCutsSave N k o g j)

/-- **What the robot may pay from part `i` on, out and home**: twice the least walk and `s`, and not more than two closed tours less the savings. -/
noncomputable def doorLadderCutsCost (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (k : ℕ → MissKind) (o g : ℝ) (i : ℕ) (s : ℝ) (w : Sym2 V → ℝ) : ℝ := min (2 * doorLadderCutsLow G N p q o i w + s) (doorLadderCutsRound G N p q k o g i w)

omit [DecidableEq V] in
theorem doorLadderCuts_port_le {x y : V} (hy : y = p (i + 1) ∨ y = q (i + 1)) (h : G.Adj x y) : doorLadderCutsPort G p q o i x w ≤ w s(x, y) := by
  rw [← missWeight_adj (m := 10 * o) (w := w) h]
  rcases hy with rfl | rfl
  exacts [min_le_left _ _, min_le_right _ _]

omit [DecidableEq V] in
theorem doorLadderCuts_le_port {x : V} {m : ℝ} (hm : m ≤ 10 * o) (h : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → m ≤ w s(x, y)) : m ≤ doorLadderCutsPort G p q o i x w := by
  have one : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → m ≤ missWeight G (10 * o) w s(x, y) := fun y hy => by
    by_cases c : G.Adj x y
    · rw [missWeight_adj c]; exact h y hy c
    · rw [missWeight_not c]; exact hm
  exact le_min (one _ (Or.inl rfl)) (one _ (Or.inr rfl))

theorem doorLadderCuts_room_at (g0 : 0 ≤ g) (go : g ≤ o / 4) : ∀ n, -g ≤ doorLadderCutsRoomAt N k o g n ∧ doorLadderCutsRoomAt N k o g n ≤ o / 2 - g
  | 0 => ⟨by unfold doorLadderCutsRoomAt; linarith, le_rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := doorLadderCuts_room_at g0 go n
    unfold doorLadderCutsRoomAt
    split_ifs <;> constructor <;> linarith

theorem doorLadderCuts_room_pair (hi : i < N) (h : k i = .pair) : doorLadderCutsRoom N k o g i = doorLadderCutsRoom N k o g (i + 1) / 2 - g / 2 := by
  unfold doorLadderCutsRoom
  obtain ⟨n, hn⟩ : ∃ n, N - i = n + 1 := ⟨N - i - 1, by omega⟩
  rw [hn, show N - (i + 1) = n by omega, doorLadderCutsRoomAt, show N - (n + 1) = i by omega, ite_eq_left (by rw [h]; rfl)]

theorem doorLadderCuts_save_le (g0 : 0 ≤ g) (go : g ≤ o / 4) (hi : 0 < i) : doorLadderCutsSave N k o g i ≤ 22 / 25 * o := by
  have := (doorLadderCuts_room_at (N := N) (k := k) g0 go (N - (i + 1))).2
  unfold doorLadderCutsSave
  rw [ite_eq_right hi.ne']
  split_ifs
  · unfold doorLadderCutsRoom; linarith
  · exact le_rfl

omit [DecidableEq V] in
theorem doorLadderCuts_rung_eq (h : GrowthPair p q i c c) : doorLadderCutsRung p q i w = 0 :=
  ite_eq_left (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [h1.symm.trans h2, h2.symm.trans h1])

omit [DecidableEq V] in
theorem doorLadderCuts_rung_ne (h : GrowthPair p q i c d) (hc : c ≠ d) : p i ≠ q i := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hc, hc.symm]

omit [DecidableEq V] in
theorem doorLadderCuts_rung (h : GrowthPair p q i c d) (hc : c ≠ d) (w : Sym2 V → ℝ) : doorLadderCutsRung p q i w = w s(c, d) := by
  refine (ite_eq_right (doorLadderCuts_rung_ne h hc)).trans ?_
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, by rw [Sym2.eq_swap]]

omit [DecidableEq V] in
/-- **One cut more**: `x` is what the robot pays for part `i` and cut `i`, `P` and `Q` are at most the least links at its ports. -/
theorem doorLadderCuts_cost (hi : i < N) (h : GrowthPair p q i c d) {P Q r x s s' : ℝ} (hP : P ≤ doorLadderCutsPort G p q o i c w) (hQ : Q ≤ doorLadderCutsPort G p q o i d w) (hr : doorLadderCutsRung p q i w = r)
    (a1 : x + s ≤ 2 * (r + P) + s') (a2 : x + s ≤ 2 * (r + Q) + s') (t1 : x + doorLadderCutsSave N k o g i ≤ 2 * (P + Q)) (t2 : x + doorLadderCutsSave N k o g i ≤ 4 * P + 2 * r) (t3 : x + doorLadderCutsSave N k o g i ≤ 4 * Q + 2 * r) :
    x + doorLadderCutsCost G N p q k o g (i + 1) s w ≤ doorLadderCutsCost G N p q k o g i s' w := by
  have e1 : doorLadderCutsLow G N p q o i w = doorLadderCutsRung p q i w + doorLadderCutsLeast G p q o i w + doorLadderCutsLow G N p q o (i + 1) w := Finset.sum_eq_sum_Ico_succ_bot hi _
  have e2 : doorLadderCutsRound G N p q k o g i w = 2 * doorLadderCutsTour G p q o i w - doorLadderCutsSave N k o g i + doorLadderCutsRound G N p q k o g (i + 1) w := Finset.sum_eq_sum_Ico_succ_bot hi _
  have l : P ≤ doorLadderCutsLeast G p q o i w ∨ Q ≤ doorLadderCutsLeast G p q o i w := by
    unfold doorLadderCutsLeast
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases min_choice (doorLadderCutsPort G p q o i (p i) w) (doorLadderCutsPort G p q o i (q i) w) with e | e <;> rw [e]
      exacts [Or.inl hP, Or.inr hQ]
    · rcases min_choice (doorLadderCutsPort G p q o i (p i) w) (doorLadderCutsPort G p q o i (q i) w) with e | e <;> rw [e]
      exacts [Or.inr hQ, Or.inl hP]
  have T : (x + doorLadderCutsSave N k o g i) / 2 ≤ doorLadderCutsTour G p q o i w := by
    refine le_min ?_ ?_
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    · rcases l with l | l <;> linarith
  have m1 := min_le_left (2 * doorLadderCutsLow G N p q o (i + 1) w + s) (doorLadderCutsRound G N p q k o g (i + 1) w)
  have m2 := min_le_right (2 * doorLadderCutsLow G N p q o (i + 1) w + s) (doorLadderCutsRound G N p q k o g (i + 1) w)
  unfold doorLadderCutsCost
  refine le_min ?_ ?_
  · rcases l with l | l <;> linarith
  · linarith

/-- The nodes of the parts `i, …, N`. -/
def doorLadderCutsRest (N : ℕ) (p q : ℕ → V) (i : ℕ) : Finset V := (Finset.Icc i N).biUnion fun j => {p j, q j}

theorem doorLadderCuts_rest (hi : i < N) (h : GrowthPair p q i c d) {v : V} (hv : v ∈ doorLadderCutsRest N p q i) : v ∈ doorLadderCutsRest N p q (i + 1) ∨ v = c ∨ v = d :=
  (growth_cover hi _ hv).symm.imp id fun h' => miss_port h (by simpa using h')

/-- **The robot at the port `c` of part `i`, with the other port `d`.**  It has seen the weights `ν` at `c`.  Either it goes on at once, and its way home ends at `d` (so the link of the part is not yet paid); or it visits `d` first.
In the second case it can be told there where the way home shall end: at `c`, or at `d`, and then it may cost up to `o` less the room more against the walk. -/
def DoorLadderCutsGo (G : SimpleGraph V) (B : Finset V) (N : ℕ) (p q : ℕ → V) (k : ℕ → MissKind) (o g : ℝ) (i : ℕ) (c d : V) (ν : Sym2 V → ℝ) : Prop :=
  DoorLadderCutsWay G B (fun w => DoorLadderCutsLim G N p q o g w ∧ DoorLadderCutsSame {c} ν w) c (p N) d ∅ (doorLadderCutsRest N p q i) (fun w => doorLadderCutsCost G N p q k o g i 0 w - doorLadderCutsRung p q i w) ∨
  c ≠ d ∧ ∀ ν' : Sym2 V → ℝ, (∀ e, c ∈ e → ν' e = ν e) → 
    DoorLadderCutsWay G B (fun w => DoorLadderCutsLim G N p q o g w ∧ DoorLadderCutsSame {c, d} ν' w) d (p N) c {c} (doorLadderCutsRest N p q i) (fun w => doorLadderCutsCost G N p q k o g i 0 w - doorLadderCutsRung p q i w) ∧
    DoorLadderCutsWay G B (fun w => DoorLadderCutsLim G N p q o g w ∧ DoorLadderCutsSame {c, d} ν' w) d (p N) d {c} (doorLadderCutsRest N p q i) (fun w => doorLadderCutsCost G N p q k o g i (o - doorLadderCutsRoom N k o g i) w - doorLadderCutsRung p q i w)

namespace DoorLadderCutsRow

variable (R : DoorLadderCutsRow G B N p q k)

include R

omit [DecidableEq V] in
theorem inner (h : GrowthPair p q i c d) (hc : c ≠ d) (hi : i ≤ N) : 0 < i ∧ i < N := by
  have := doorLadderCuts_rung_ne h hc
  refine ⟨Nat.pos_of_ne_zero fun e => this (by rw [e]; exact R.first), lt_of_le_of_ne hi fun e => this (by rw [e]; exact R.last)⟩

omit [DecidableEq V] in
theorem port (hi : i ≤ N) {x : V} (h : x = p i ∨ x = q i) : x ∈ B := by
  rcases h with rfl | rfl
  exacts [(R.mem i hi).1, (R.mem i hi).2]

omit [DecidableEq V] in
theorem own (h : GrowthPair p q i c d) (hc : c ≠ d) (hi : i ≤ N) : BranchLink G B c d := by
  obtain ⟨i0, i1⟩ := R.inner h hc hi
  have := R.rung i i0 i1
  refine ⟨?_, R.port hi h.left, R.port hi h.right⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [this, this.symm]

omit [DecidableEq V] in
theorem cross (hi : i < N) {x y : V} (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) (h : G.Adj x y) : BranchLink G B x y := ⟨h, R.port hi.le hx, R.port hi hy⟩

omit [DecidableEq V] in
theorem size (o0 : 0 < o) (hw : DoorLadderCutsLim G N p q o g w) (hi : i ≤ N) : 0 ≤ doorLadderCutsRung p q i w ∧ doorLadderCutsRung p q i w ≤ 28 / 25 * o := by
  unfold doorLadderCutsRung
  split_ifs with h
  · exact ⟨le_rfl, by positivity⟩
  · obtain ⟨i0, i1⟩ := R.inner (c := p i) (d := q i) (Or.inl ⟨rfl, rfl⟩) h hi
    exact hw.2 i i0 i1

/-- **From both cases a round trip from `c`.** -/
theorem round (h : GrowthPair p q i c d) (hi : i ≤ N) (H : ∀ ν, DoorLadderCutsGo G B N p q k o g i c d ν) :
    DoorLadderCutsWay G B (DoorLadderCutsLim G N p q o g) c (p N) c ∅ (doorLadderCutsRest N p q i) (doorLadderCutsCost G N p q k o g i 0) := by
  classical
  have hc := R.port hi h.left
  refine doorLadderCuts_go (b := c) (l := [c]) ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rwa [List.mem_singleton.1 hv]⟩ fun ν => ?_
  rcases H ν with H | ⟨hcd, H⟩
  · have H' : DoorLadderCutsWay G B (fun w => DoorLadderCutsLim G N p q o g w ∧ DoorLadderCutsSame [c].toFinset ν w) c (p N) d (∅ ∪ [c].toFinset) (doorLadderCutsRest N p q i) (fun w => doorLadderCutsCost G N p q k o g i 0 w - doorLadderCutsRung p q i w) :=
      H.mono (fun w hw => ⟨hw.1, by simpa using hw.2⟩) (Finset.empty_subset _) (fun v hv => Or.inl hv) fun _ _ => le_rfl
    refine doorLadderCuts_then (U' := ∅) H' (fun ν' => ?_) fun v hv => Or.inl hv
    by_cases e : c = d
    · subst e
      refine growth_stay hc (by simp) fun w hw => ?_
      rw [doorLadderCuts_rung_eq h]; simp [walkWeight]
    · refine doorLadderCuts_walk (doorLadderCuts_two (R.own h e hi).symm) (by simp) fun w hw => ?_
      rw [doorLadderCuts_rung h e, Sym2.eq_swap]; simp [walkWeight]
  · refine doorLadderCuts_go (doorLadderCuts_two (R.own h hcd hi)) fun ν' => ?_
    refine (H (fun e => if c ∈ e then ν e else ν' e) fun e he => ite_eq_left he).1.mono (fun w hw => ⟨hw.1.1, fun e he => ?_⟩) (by simp) (fun v hv => Or.inl hv) fun w hw => ?_
    · beta_reduce
      split_ifs with ce
      · exact hw.1.2 e ⟨c, by simp, ce⟩
      · obtain ⟨v, hv, he⟩ := he
        exact hw.2 e ⟨v, by simpa using hv, he⟩
    · rw [doorLadderCuts_rung h hcd]; simp [walkWeight]

end DoorLadderCutsRow


omit [DecidableEq V] in
/-- The best link from `x` to the next part. -/
theorem doorLadderCuts_best {x : V} (ν : Sym2 V → ℝ) (h : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y) : ∃ u, (u = p (i + 1) ∨ u = q (i + 1)) ∧ G.Adj x u ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → ν s(x, u) ≤ ν s(x, y) := by
  obtain ⟨b, b', hb, hle⟩ := growth_pick p q (i + 1) x ν
  by_cases c : G.Adj x b
  · refine ⟨b, hb.left, c, fun y hy _ => ?_⟩
    rcases miss_port hb hy with rfl | rfl
    exacts [le_rfl, hle]
  · obtain ⟨y, hy, hxy⟩ := h
    have e : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → y = b' := fun y hy hxy => (miss_port hb hy).resolve_left fun e => c (e ▸ hxy)
    exact ⟨y, hy, hxy, fun z hz hxz => by rw [e y hy hxy, e z hz hxz]⟩

namespace DoorLadderCutsRow

variable (R : DoorLadderCutsRow G B N p q k)

include R

/-- **Along `l` to the next part, a round trip from there, and home**. -/
theorem step (hi : i < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderCutsGo G B N p q k o g (i + 1) c d ν) {K : (Sym2 V → ℝ) → Prop} {a b z : V} {L : Finset V} {l : List V} {s : ℝ}
    (hK : ∀ w, K w → DoorLadderCutsLim G N p q o g w) (hb : b = p (i + 1) ∨ b = q (i + 1)) (hl : LooksWay G B a b l)
    (hh : ∀ ν, ∃ l', LooksWay G B b z l' ∧ (c ∈ L ∨ c ∈ l ∨ c ∈ l') ∧ (d ∈ L ∨ d ∈ l ∨ d ∈ l') ∧ ∀ w, K w → DoorLadderCutsSame (L ∪ l.toFinset) ν w →
      walkWeight w l + walkWeight w l' + doorLadderCutsRung p q i w + doorLadderCutsCost G N p q k o g (i + 1) 0 w ≤ doorLadderCutsCost G N p q k o g i s w) :
    DoorLadderCutsWay G B K a (p N) z L (doorLadderCutsRest N p q i) (fun w => doorLadderCutsCost G N p q k o g i s w - doorLadderCutsRung p q i w) := by
  obtain ⟨b', hb'⟩ : ∃ b', GrowthPair p q (i + 1) b b' := by
    rcases hb with rfl | rfl
    exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]
  refine doorLadderCuts_loop (R.round hb' hi (H b b' hb')) hK hl fun ν => ?_
  obtain ⟨l', h1, h2, h3, h4⟩ := hh ν
  refine ⟨l', h1, fun v hv => ?_, fun w hw hν => by linarith [h4 w hw hν]⟩
  rcases doorLadderCuts_rest hi h hv with c | rfl | rfl
  exacts [Or.inl c, Or.inr h2, Or.inr h3]

/-- **(a) All links of the cut start where the robot is.** -/
theorem step_here (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 4) (hi : i < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderCutsGo G B N p q k o g (i + 1) c d ν)
    (h1 : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) (h2 : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj d y → d = c) (ν : Sym2 V → ℝ) : DoorLadderCutsGo G B N p q k o g i c d ν := by
  obtain ⟨u, hu, hcu, best⟩ := doorLadderCuts_best ν h1
  have L1 := R.cross hi h.left hu hcu
  have s1 : s(u, c) = s(c, u) := Sym2.eq_swap
  have hP : ∀ w, DoorLadderCutsLim G N p q o g w → DoorLadderCutsSame {c} ν w → w s(c, u) ≤ doorLadderCutsPort G p q o i c w := fun w hw hν =>
    doorLadderCuts_le_port (by linarith [(hw.1 i hi _ _ h.left hu hcu).2]) fun y hy a => by
      rw [hν _ ⟨c, by simp, by simp⟩, hν s(c, y) ⟨c, by simp, by simp⟩]; exact best y hy a
  refine Or.inl (R.step hi h H (fun w hw => hw.1) hu (doorLadderCuts_two L1) fun _ => ?_)
  by_cases e : c = d
  · subst e
    have i0 : i = 0 := by
      by_contra e
      have := R.rung i (Nat.pos_of_ne_zero e) hi
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact this.ne (by rw [← h1, ← h2])
    refine ⟨[u, c], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => ?_⟩
    have b := hw.1.1 i hi _ _ h.left hu hcu
    have sv : doorLadderCutsSave N k o g i = 2 * o := ite_eq_left i0
    have P := hP w hw.1 hw.2
    have r0 := doorLadderCuts_rung_eq h (w := w)
    refine doorLadderCuts_cost hi h P P r0 ?_ ?_ ?_ ?_ ?_ <;> simp only [walkWeight, r0, s1, sv] <;> linarith
  · obtain ⟨i0, -⟩ := R.inner h e hi.le
    have L2 := R.own h e hi.le
    refine ⟨[u, c, d], doorLadderCuts_three L1.symm L2, by simp, by simp, fun w hw _ => ?_⟩
    have b := hw.1.1 i hi _ _ h.left hu hcu
    have sv := doorLadderCuts_save_le (N := N) (k := k) g0 go i0
    have r0 := doorLadderCuts_rung h e w
    have rb := R.size o0 hw.1 hi.le
    rw [r0] at rb
    refine doorLadderCuts_cost hi h (hP w hw.1 hw.2) (doorLadderCuts_le_port le_rfl fun y hy a => absurd (h2 y hy a).symm e) r0 ?_ ?_ ?_ ?_ ?_ <;> simp only [walkWeight, r0, s1] <;> linarith

/-- **(b) All links of the cut start at the other port.** -/
theorem step_there (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 4) (hi : i < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderCutsGo G B N p q k o g (i + 1) c d ν)
    (e : c ≠ d) (h1 : ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj d y) (h2 : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c y) (ν : Sym2 V → ℝ) : DoorLadderCutsGo G B N p q k o g i c d ν := by
  refine Or.inr ⟨e, fun ν' _ => ?_⟩
  obtain ⟨u, hu, hcu, best⟩ := doorLadderCuts_best ν' h1
  have L1 := R.cross hi h.right hu hcu
  have L2 := R.own h e hi.le
  have s1 : s(u, d) = s(d, u) := Sym2.eq_swap
  have s2 : s(d, c) = s(c, d) := Sym2.eq_swap
  obtain ⟨i0, -⟩ := R.inner h e hi.le
  have rm := (doorLadderCuts_room_at (N := N) (k := k) g0 go (N - i)).2
  have sv := doorLadderCuts_save_le (N := N) (k := k) g0 go i0
  have hP : ∀ w, DoorLadderCutsLim G N p q o g w → DoorLadderCutsSame {c, d} ν' w → w s(d, u) ≤ doorLadderCutsPort G p q o i d w := fun w hw hν =>
    doorLadderCuts_le_port (by linarith [(hw.1 i hi _ _ h.right hu hcu).2]) fun y hy a => by
      rw [hν _ ⟨d, by simp, by simp⟩, hν s(d, y) ⟨d, by simp, by simp⟩]; exact best y hy a
  constructor
  · refine R.step hi h H (fun w hw => hw.1) hu (doorLadderCuts_two L1) fun _ => ⟨[u, d, c], doorLadderCuts_three L1.symm L2.symm, by simp, by simp, fun w hw _ => ?_⟩
    have b := hw.1.1 i hi _ _ h.right hu hcu
    have r0 := doorLadderCuts_rung h e w
    have rb := R.size o0 hw.1 hi.le
    rw [r0] at rb
    refine doorLadderCuts_cost hi h (doorLadderCuts_le_port le_rfl fun y hy a => absurd a (h2 y hy)) (hP w hw.1 hw.2) r0 ?_ ?_ ?_ ?_ ?_ <;> simp only [walkWeight, r0, s1, s2] <;> linarith
  · refine R.step hi h H (fun w hw => hw.1) hu (doorLadderCuts_two L1) fun _ => ⟨[u, d], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => ?_⟩
    have b := hw.1.1 i hi _ _ h.right hu hcu
    have r0 := doorLadderCuts_rung h e w
    have rb := R.size o0 hw.1 hi.le
    rw [r0] at rb
    refine doorLadderCuts_cost hi h (doorLadderCuts_le_port le_rfl fun y hy a => absurd a (h2 y hy)) (hP w hw.1 hw.2) r0 ?_ ?_ ?_ ?_ ?_ <;> simp only [walkWeight, r0, s1, doorLadderCutsRoom] <;> linarith

/-- **(c) All links of the cut end at one port.** -/
theorem step_one (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 4) (hi : i < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderCutsGo G B N p q k o g (i + 1) c d ν)
    (hcd : c ≠ d) {e : V} (he : e = p (i + 1) ∨ e = q (i + 1)) (hc : G.Adj c e) (hd : G.Adj d e) (only : ∀ x y, (x = c ∨ x = d) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → y = e) (ν : Sym2 V → ℝ) : DoorLadderCutsGo G B N p q k o g i c d ν := by
  have L1 := R.cross hi h.left he hc
  have L2 := R.cross hi h.right he hd
  have L3 := R.own h hcd hi.le
  have s1 : s(e, c) = s(c, e) := Sym2.eq_swap
  have s2 : s(e, d) = s(d, e) := Sym2.eq_swap
  have s3 : s(d, c) = s(c, d) := Sym2.eq_swap
  obtain ⟨i0, -⟩ := R.inner h hcd hi.le
  have rm := (doorLadderCuts_room_at (N := N) (k := k) g0 go (N - i)).2
  have sv := doorLadderCuts_save_le (N := N) (k := k) g0 go i0
  -- all inequalities at once
  have num : ∀ {w : Sym2 V → ℝ} {x s' : ℝ}, DoorLadderCutsLim G N p q o g w → (o ≤ w s(c, e) → w s(c, e) ≤ 2 * o + g → o ≤ w s(d, e) → w s(d, e) ≤ 2 * o + g → 0 ≤ w s(c, d) → w s(c, d) ≤ 28 / 25 * o →
      x ≤ 2 * (w s(c, d) + w s(c, e)) + s' ∧ x ≤ 2 * (w s(c, d) + w s(d, e)) + s' ∧ x + 22 / 25 * o ≤ 2 * (w s(c, e) + w s(d, e)) ∧ x + 22 / 25 * o ≤ 4 * w s(c, e) + 2 * w s(c, d) ∧ x + 22 / 25 * o ≤ 4 * w s(d, e) + 2 * w s(c, d)) →
      x + doorLadderCutsCost G N p q k o g (i + 1) 0 w ≤ doorLadderCutsCost G N p q k o g i s' w := fun {w x s'} hw hx => by
    have b1 := hw.1 i hi _ _ h.left he hc
    have b2 := hw.1 i hi _ _ h.right he hd
    have r0 := doorLadderCuts_rung h hcd w
    have rb := R.size o0 hw hi.le
    rw [r0] at rb
    obtain ⟨x1, x2, x3, x4, x5⟩ := hx b1.1 b1.2 b2.1 b2.2 rb.1 rb.2
    refine doorLadderCuts_cost hi h (P := w s(c, e)) (Q := w s(d, e)) (doorLadderCuts_le_port (by linarith) fun y hy a => ?_) (doorLadderCuts_le_port (by linarith) fun y hy a => ?_) r0 ?_ ?_ ?_ ?_ ?_
    · rw [only c y (Or.inl rfl) hy a]
    · rw [only d y (Or.inr rfl) hy a]
    all_goals linarith
  by_cases c1 : ν s(c, e) ≤ o + ν s(c, d)
  · refine Or.inl (R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_two L1) fun ν₂ => ?_)
    by_cases c2 : ν₂ s(d, e) ≤ ν₂ s(c, e) + ν₂ s(c, d)
    · refine ⟨[e, d], doorLadderCuts_two L2.symm, by simp, by simp, fun w hw hν => ?_⟩
      rw [← hw.2 s(c, e) ⟨c, by simp, by simp⟩, ← hw.2 s(c, d) ⟨c, by simp, by simp⟩] at c1
      rw [← hν s(d, e) ⟨e, by simp, by simp⟩, ← hν s(c, e) ⟨c, by simp, by simp⟩, ← hν s(c, d) ⟨c, by simp, by simp⟩] at c2
      refine num hw.1 fun _ _ _ _ _ _ => ?_
      simp only [walkWeight, doorLadderCuts_rung h hcd w, s2]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨[e, c, d], doorLadderCuts_three L1.symm L3, by simp, by simp, fun w hw hν => ?_⟩
      rw [← hw.2 s(c, e) ⟨c, by simp, by simp⟩, ← hw.2 s(c, d) ⟨c, by simp, by simp⟩] at c1
      rw [← hν s(d, e) ⟨e, by simp, by simp⟩, ← hν s(c, e) ⟨c, by simp, by simp⟩, ← hν s(c, d) ⟨c, by simp, by simp⟩] at c2
      refine num hw.1 fun _ _ _ _ _ _ => ?_
      simp only [walkWeight, doorLadderCuts_rung h hcd w, s1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine Or.inr ⟨hcd, fun ν' hν' => ?_⟩
    rw [← hν' s(c, e) (by simp), ← hν' s(c, d) (by simp)] at c1
    have eqs : ∀ {w : Sym2 V → ℝ}, DoorLadderCutsSame {c, d} ν' w → ν' s(c, e) = w s(c, e) ∧ ν' s(c, d) = w s(c, d) ∧ ν' s(d, e) = w s(d, e) := fun hw => ⟨(hw _ ⟨c, by simp, by simp⟩).symm, (hw _ ⟨c, by simp, by simp⟩).symm, (hw _ ⟨d, by simp, by simp⟩).symm⟩
    by_cases c2 : ν' s(d, e) ≤ ν' s(c, e)
    · constructor
      · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_two L2) fun _ => ?_
        by_cases c3 : ν' s(c, e) ≤ ν' s(d, e) + ν' s(c, d)
        · refine ⟨[e, c], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s1]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        · refine ⟨[e, d, c], doorLadderCuts_three L2.symm L3.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s2, s3]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_two L2) fun _ => ⟨[e, d], doorLadderCuts_two L2.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
        obtain ⟨e1, e2, e3⟩ := eqs hw.2
        rw [e1, e2] at c1; rw [e1, e3] at c2
        simp only [walkWeight, doorLadderCuts_rung h hcd w, s2, doorLadderCutsRoom]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · constructor
      · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_three L3.symm L1) fun _ => ⟨[e, c], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
        obtain ⟨e1, e2, e3⟩ := eqs hw.2
        rw [e1, e2] at c1; rw [e1, e3] at c2
        simp only [walkWeight, doorLadderCuts_rung h hcd w, s1, s3]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · by_cases c3 : 2 * ν' s(d, e) - 2 * ν' s(c, e) - ν' s(c, d) ≤ o / 2
        · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_two L2) fun _ => ⟨[e, d], doorLadderCuts_two L2.symm, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s2, doorLadderCutsRoom]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        · refine R.step hi h H (fun w hw => hw.1) he (doorLadderCuts_three L3.symm L1) fun _ => ⟨[e, c, d], doorLadderCuts_three L1.symm L3, by simp, by simp, fun w hw _ => num hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s1, s3, doorLadderCutsRoom]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end DoorLadderCutsRow

namespace DoorLadderCutsRow

variable (R : DoorLadderCutsRow G B N p q k)

include R

/-- **(d) An inner pair.** -/
theorem step_pair (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 4) (hi : i < N) (h : GrowthPair p q i c d) (H : ∀ c d, GrowthPair p q (i + 1) c d → ∀ ν, DoorLadderCutsGo G B N p q k o g (i + 1) c d ν)
    (hcd : c ≠ d) (hk : k i = .pair) (hi' : i + 1 < N) {e e' : V} (he : GrowthPair p q (i + 1) e e') (hc : G.Adj c e) (hd : G.Adj d e') (nc : ¬ G.Adj c e') (nd : ¬ G.Adj d e) (ν : Sym2 V → ℝ) : DoorLadderCutsGo G B N p q k o g i c d ν := by
  have hee : e ≠ e' := fun h => nc (h ▸ hc)
  have L1 := R.cross hi h.left he.left hc
  have L2 := R.cross hi h.right he.right hd
  have L3 := R.own h hcd hi.le
  have L4 := R.own he hee hi'.le
  have s1 : s(e, c) = s(c, e) := Sym2.eq_swap
  have s2 : s(e', d) = s(d, e') := Sym2.eq_swap
  have s3 : s(d, c) = s(c, d) := Sym2.eq_swap
  have s4 : s(e', e) = s(e, e') := Sym2.eq_swap
  obtain ⟨i0, -⟩ := R.inner h hcd hi.le
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = doorLadderCutsRoom N k o g (i + 1) := ⟨_, rfl⟩
  obtain ⟨r1, r2⟩ := doorLadderCuts_room_at (N := N) (k := k) g0 go (N - (i + 1))
  have ri : doorLadderCutsRoom N k o g i = δ / 2 - g / 2 := by rw [doorLadderCuts_room_pair hi hk, hδ]
  have d1 : -g ≤ δ := by rw [hδ]; exact r1
  have d2 : δ ≤ o / 2 - g := by rw [hδ]; exact r2
  have sv : doorLadderCutsSave N k o g i = 7 / 4 * δ - g / 4 := by
    unfold doorLadderCutsSave
    rw [ite_eq_right i0.ne', ite_eq_left (by rw [hk]; rfl), hδ]
  -- all inequalities at once
  have num : ∀ {w : Sym2 V → ℝ} {x s s' : ℝ}, DoorLadderCutsLim G N p q o g w → (o ≤ w s(c, e) → w s(c, e) ≤ 2 * o + g → o ≤ w s(d, e') → w s(d, e') ≤ 2 * o + g → 0 ≤ w s(c, d) → w s(c, d) ≤ 28 / 25 * o →
      x + s ≤ 2 * (w s(c, d) + w s(c, e)) + s' ∧ x + s ≤ 2 * (w s(c, d) + w s(d, e')) + s' ∧ x + (7 / 4 * δ - g / 4) ≤ 2 * (w s(c, e) + w s(d, e')) ∧ x + (7 / 4 * δ - g / 4) ≤ 4 * w s(c, e) + 2 * w s(c, d) ∧ x + (7 / 4 * δ - g / 4) ≤ 4 * w s(d, e') + 2 * w s(c, d)) →
      x + doorLadderCutsCost G N p q k o g (i + 1) s w ≤ doorLadderCutsCost G N p q k o g i s' w := fun {w x s s'} hw hx => by
    have b1 := hw.1 i hi _ _ h.left he.left hc
    have b2 := hw.1 i hi _ _ h.right he.right hd
    have r0 := doorLadderCuts_rung h hcd w
    have rb := R.size o0 hw hi.le
    rw [r0] at rb
    obtain ⟨x1, x2, x3, x4, x5⟩ := hx b1.1 b1.2 b2.1 b2.2 rb.1 rb.2
    refine doorLadderCuts_cost hi h (P := w s(c, e)) (Q := w s(d, e')) (doorLadderCuts_le_port (by linarith) fun y hy a => ?_) (doorLadderCuts_le_port (by linarith) fun y hy a => ?_) r0 ?_ ?_ ?_ ?_ ?_
    · rcases miss_port he hy with rfl | rfl
      exacts [le_rfl, absurd a nc]
    · rcases miss_port he hy with rfl | rfl
      exacts [absurd a nd, le_rfl]
    all_goals linarith
  have rest : ∀ v ∈ doorLadderCutsRest N p q i, v ∈ doorLadderCutsRest N p q (i + 1) ∨ v ∈ ({d} : Finset V) ∨ v = c := fun v hv => by
    rcases doorLadderCuts_rest hi h hv with h | h | h
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl (by simp [h]))]
  by_cases c1 : ν s(c, e) ≤ ν s(c, d) + δ
  · refine Or.inl (doorLadderCuts_go (doorLadderCuts_two L1) fun ν₂ => ?_)
    have c1' : ∀ {w : Sym2 V → ℝ}, DoorLadderCutsSame {c} ν w → w s(c, e) ≤ w s(c, d) + δ := fun hw => by
      rw [hw s(c, e) ⟨c, by simp, by simp⟩, hw s(c, d) ⟨c, by simp, by simp⟩]; exact c1
    rcases H e e' he ν₂ with I | ⟨-, I⟩
    · -- the next step goes on at once: the way home ends at `e'`
      refine doorLadderCuts_then (U' := {d}) (I.mono (L' := ∅ ∪ [c, e].toFinset) (fun w hw => ⟨hw.1.1, hw.2.sub (by simp)⟩) (Finset.empty_subset _) (fun v hv => Or.inl hv) fun _ _ => le_rfl) (fun ν₃ => ?_) fun v hv => by
        rcases rest v hv with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (by simp [h]))]
      by_cases c2 : ν₃ s(d, e') ≤ ν₃ s(c, d) + δ
      · refine doorLadderCuts_walk (doorLadderCuts_two L2.symm) (by simp) fun w hw => ?_
        rw [← hw.2 s(d, e') ⟨e', by simp, by simp⟩, ← hw.2 s(c, d) ⟨c, by simp, by simp⟩] at c2
        have c1 := c1' hw.1.1.2
        have r' := (R.size o0 hw.1.1.1 hi'.le).1
        have := num (x := w s(c, e) + w s(d, e') + w s(c, d)) (s := 0) (s' := 0) hw.1.1.1 fun _ _ _ _ _ _ => by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        simp only [walkWeight, doorLadderCuts_rung h hcd w, s2]
        linarith
      · refine doorLadderCuts_walk (doorLadderCuts_four L4.symm L1.symm L3) (by simp) fun w hw => ?_
        rw [← hw.2 s(d, e') ⟨e', by simp, by simp⟩, ← hw.2 s(c, d) ⟨c, by simp, by simp⟩] at c2
        have c1 := c1' hw.1.1.2
        have := num (x := 2 * w s(c, e) + 2 * w s(c, d)) (s := 0) (s' := 0) hw.1.1.1 fun _ _ _ _ _ _ => by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        simp only [walkWeight, doorLadderCuts_rung h hcd w, doorLadderCuts_rung he hee w, s1, s4]
        linarith
    · -- the next step looks at `e'` first, and so sees the other link of the pair
      refine doorLadderCuts_go (doorLadderCuts_two L4) fun ν₃ => ?_
      obtain ⟨I1, I2⟩ := I (fun f => if e ∈ f then ν₂ f else ν₃ f) fun f hf => ite_eq_left hf
      have K : ∀ w, DoorLadderCutsSame [c, e].toFinset ν₂ w → DoorLadderCutsSame [e, e'].toFinset ν₃ w → DoorLadderCutsSame {e, e'} (fun f => if e ∈ f then ν₂ f else ν₃ f) w := fun w h1 h2 f hf => by
        beta_reduce
        split_ifs with a
        · exact h1 f ⟨e, by simp, a⟩
        · obtain ⟨v, hv, hf⟩ := hf
          exact h2 f ⟨v, by simpa using hv, hf⟩
      by_cases c2 : ν₃ s(d, e') ≤ ν₂ s(c, d) + δ
      · refine doorLadderCuts_then (U' := {d}) (I2.mono (L' := ∅ ∪ [c, e].toFinset ∪ [e, e'].toFinset) (fun w hw => ⟨hw.1.1.1, K w hw.1.2 hw.2⟩) (by simp) (fun v hv => Or.inl hv) fun _ _ => le_rfl) (fun ν₄ => ?_) fun v hv => by
          rcases rest v hv with h | h | h
          exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (by simp [h]))]
        refine doorLadderCuts_walk (doorLadderCuts_two L2.symm) (by simp) fun w hw => ?_
        rw [← hw.1.2 s(d, e') ⟨e', by simp, by simp⟩, ← hw.1.1.2 s(c, d) ⟨c, by simp, by simp⟩] at c2
        have c1 := c1' hw.1.1.1.2
        have := num (x := w s(c, e) + w s(d, e') + w s(c, d)) (s := o - doorLadderCutsRoom N k o g (i + 1)) (s' := 0) hw.1.1.1.1 fun _ _ _ _ _ _ => by
          rw [← hδ]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        simp only [walkWeight, doorLadderCuts_rung h hcd w, doorLadderCuts_rung he hee w, s2]
        linarith
      · refine doorLadderCuts_then (U' := {d}) (I1.mono (L' := ∅ ∪ [c, e].toFinset ∪ [e, e'].toFinset) (fun w hw => ⟨hw.1.1.1, K w hw.1.2 hw.2⟩) (by simp) (fun v hv => Or.inl hv) fun _ _ => le_rfl) (fun ν₄ => ?_) fun v hv => by
          rcases rest v hv with h | h | h
          exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (by simp [h]))]
        refine doorLadderCuts_walk (doorLadderCuts_three L1.symm L3) (by simp) fun w hw => ?_
        rw [← hw.1.2 s(d, e') ⟨e', by simp, by simp⟩, ← hw.1.1.2 s(c, d) ⟨c, by simp, by simp⟩] at c2
        have c1 := c1' hw.1.1.1.2
        have := num (x := 2 * w s(c, e) + 2 * w s(c, d)) (s := 0) (s' := 0) hw.1.1.1.1 fun _ _ _ _ _ _ => by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        simp only [walkWeight, doorLadderCuts_rung h hcd w, doorLadderCuts_rung he hee w, s1]
        linarith
  · refine Or.inr ⟨hcd, fun ν' hν' => ?_⟩
    rw [← hν' s(c, e) (by simp), ← hν' s(c, d) (by simp)] at c1
    have eqs : ∀ {w : Sym2 V → ℝ}, DoorLadderCutsSame {c, d} ν' w → ν' s(c, e) = w s(c, e) ∧ ν' s(c, d) = w s(c, d) ∧ ν' s(d, e') = w s(d, e') := fun hw => ⟨(hw _ ⟨c, by simp, by simp⟩).symm, (hw _ ⟨c, by simp, by simp⟩).symm, (hw _ ⟨d, by simp, by simp⟩).symm⟩
    have num0 : ∀ {w : Sym2 V → ℝ} {x s' : ℝ}, DoorLadderCutsLim G N p q o g w → (o ≤ w s(c, e) → w s(c, e) ≤ 2 * o + g → o ≤ w s(d, e') → w s(d, e') ≤ 2 * o + g → 0 ≤ w s(c, d) → w s(c, d) ≤ 28 / 25 * o →
      x ≤ 2 * (w s(c, d) + w s(c, e)) + s' ∧ x ≤ 2 * (w s(c, d) + w s(d, e')) + s' ∧ x + (7 / 4 * δ - g / 4) ≤ 2 * (w s(c, e) + w s(d, e')) ∧ x + (7 / 4 * δ - g / 4) ≤ 4 * w s(c, e) + 2 * w s(c, d) ∧ x + (7 / 4 * δ - g / 4) ≤ 4 * w s(d, e') + 2 * w s(c, d)) →
      x + doorLadderCutsCost G N p q k o g (i + 1) 0 w ≤ doorLadderCutsCost G N p q k o g i s' w := fun hw hx => num hw (by simpa only [add_zero] using hx)
    by_cases c2 : ν' s(d, e') < ν' s(c, e)
    · constructor
      · refine R.step hi h H (fun w hw => hw.1) he.right (doorLadderCuts_two L2) fun _ => ⟨[e', d, c], doorLadderCuts_three L2.symm L3.symm, by simp, by simp, fun w hw _ => num0 hw.1 fun _ _ _ _ _ _ => ?_⟩
        obtain ⟨e1, e2, e3⟩ := eqs hw.2
        rw [e1, e2] at c1; rw [e1, e3] at c2
        simp only [walkWeight, doorLadderCuts_rung h hcd w, s2, s3]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · refine R.step hi h H (fun w hw => hw.1) he.right (doorLadderCuts_two L2) fun _ => ⟨[e', d], doorLadderCuts_two L2.symm, by simp, by simp, fun w hw _ => num0 hw.1 fun _ _ _ _ _ _ => ?_⟩
        obtain ⟨e1, e2, e3⟩ := eqs hw.2
        rw [e1, e2] at c1; rw [e1, e3] at c2
        simp only [walkWeight, doorLadderCuts_rung h hcd w, s2, ri]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · constructor
      · refine R.step hi h H (fun w hw => hw.1) he.left (doorLadderCuts_three L3.symm L1) fun _ => ⟨[e, c], doorLadderCuts_two L1.symm, by simp, by simp, fun w hw _ => num0 hw.1 fun _ _ _ _ _ _ => ?_⟩
        obtain ⟨e1, e2, e3⟩ := eqs hw.2
        rw [e1, e2] at c1; rw [e1, e3] at c2
        simp only [walkWeight, doorLadderCuts_rung h hcd w, s1, s3]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · by_cases c3 : 2 * ν' s(d, e') - 2 * ν' s(c, e) - ν' s(c, d) ≤ o - (δ / 2 - g / 2)
        · refine R.step hi h H (fun w hw => hw.1) he.right (doorLadderCuts_two L2) fun _ => ⟨[e', d], doorLadderCuts_two L2.symm, by simp, by simp, fun w hw _ => num0 hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s2, ri]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
        · refine R.step hi h H (fun w hw => hw.1) he.left (doorLadderCuts_three L3.symm L1) fun _ => ⟨[e, c, d], doorLadderCuts_three L1.symm L3, by simp, by simp, fun w hw _ => num0 hw.1 fun _ _ _ _ _ _ => ?_⟩
          obtain ⟨e1, e2, e3⟩ := eqs hw.2
          rw [e1, e2] at c1; rw [e1, e3] at c2; rw [e1, e2, e3] at c3
          simp only [walkWeight, doorLadderCuts_rung h hcd w, s1, s3, ri]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The strategy**, from the end of the ladder to its start. -/
theorem strategy (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 4) : ∀ D i, i + D = N → ∀ c d, GrowthPair p q i c d → ∀ ν, DoorLadderCutsGo G B N p q k o g i c d ν
  | 0, i, hi, c, d, h, ν => by
    obtain rfl : i = N := hi
    have e1 : c = p i := by rcases h with ⟨h, -⟩ | ⟨h, -⟩; exacts [h, h.trans R.last.symm]
    have e2 : d = p i := by rcases h with ⟨-, h⟩ | ⟨-, h⟩; exacts [h.trans R.last.symm, h]
    subst e1 e2
    refine Or.inl (doorLadderCuts_end (R.mem i le_rfl).1 (fun v hv => ?_) fun w _ => ?_)
    · simpa [doorLadderCutsRest, ← R.last] using hv
    · rw [doorLadderCuts_rung_eq h]
      simp [doorLadderCutsCost, doorLadderCutsLow, doorLadderCutsRound]
  | D + 1, i, hi, c, d, h, ν => by
    have H := strategy o0 g0 go D (i + 1) (by omega)
    have lt : i < N := by omega
    rcases R.shape i lt c d h with ⟨a, b⟩ | ⟨a, b, e⟩ | ⟨a, e, he, h1, h2, h3⟩ | ⟨a, hk, hi', e, e', he, h1, h2, h3, h4⟩
    · exact R.step_here o0 g0 go lt h H a b ν
    · exact R.step_there o0 g0 go lt h H a b e ν
    · exact R.step_one o0 g0 go lt h H a he h1 h2 h3 ν
    · exact R.step_pair o0 g0 go lt h H a hk hi' he h1 h2 h3 h4 ν

/-- **A round trip over the whole ladder.** -/
theorem trip (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 4) : DoorLadderCutsWay G B (DoorLadderCutsLim G N p q o g) (p 0) (p N) (p 0) ∅ (doorLadderCutsRest N p q 0) (doorLadderCutsCost G N p q k o g 0 0) :=
  R.round (d := q 0) (Or.inl ⟨rfl, rfl⟩) (Nat.zero_le _) (R.strategy o0 g0 go N 0 (Nat.zero_add _) _ _ (Or.inl ⟨rfl, rfl⟩))

end DoorLadderCutsRow

/-! ## What a tour costs -/

section Offline

variable {S : ℕ → Finset V} {H ω : ℕ → ℝ} {H' : ℝ} {lo : Sym2 V → ℝ} {μ : Sym2 V → ℕ} {n : ℕ} {x y : V}

/-- The sums over the two ports of a part. -/
theorem doorLadderCuts_sum {M : Type} [AddCommMonoid M] (hS : S i = {p i, q i}) (h : GrowthPair p q i x y) (hxy : x ≠ y) (f : V → M) : ∑ v ∈ S i, f v = f x + f y := by
  rw [hS]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Finset.sum_pair hxy, (Finset.sum_pair hxy.symm).trans (add_comm _ _)]

theorem doorLadderCuts_out (hS : S i = {p i, q i}) (h : GrowthPair p q i x y) (hxy : x ≠ y) : closedBetween μ (S i) (S (i + 1)) = closedOut S μ i x + closedOut S μ i y := doorLadderCuts_sum hS h hxy _

theorem doorLadderCuts_inn (hS : S (i + 1) = {p (i + 1), q (i + 1)}) (h : GrowthPair p q (i + 1) x y) (hxy : x ≠ y) : closedBetween μ (S i) (S (i + 1)) = closedInn S μ i x + closedInn S μ i y :=
  Finset.sum_comm.trans (doorLadderCuts_sum hS h hxy _)

namespace DoorLadderCutsRow

variable (R : DoorLadderCutsRow G B N p q k) (C : ClosedRun G lo N S p q H ω k H' μ) (hS : ∀ i ≤ N, S i = {p i, q i})

include C in
theorem self {v : V} (hi : i ≤ N) (hv : v ∈ S i) : μ s(v, v) = 0 := by_contra fun h => G.loopless.irrefl v ((C.part hi).link v hv v hv h)

include C in
theorem in_part (hi : i ≤ N) (h : GrowthPair p q i x y) : x ∈ S i := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [(C.mem i hi).1, (C.mem i hi).2]

include C hS in
/-- **At every port of an inner part** the passages are even in number, and not none. -/
theorem node (hn : n + 1 < N) (h : GrowthPair p q (n + 1) x y) (hxy : x ≠ y) : Even (μ s(x, y) + closedInn S μ n x + closedOut S μ (n + 1) x) ∧ 0 < μ s(x, y) + closedInn S μ n x + closedOut S μ (n + 1) x := by
  have hx := in_part C hn.le h
  have n0 : ¬ (p 0 = x ∨ p N = x) := fun e => by
    rcases e with e | e
    · have := C.uniq hn.le (Nat.zero_le _) (e ▸ hx) (C.mem 0 (Nat.zero_le _)).1; omega
    · have := C.uniq hn.le le_rfl (e ▸ hx) (C.mem N le_rfl).1; omega
  have e : closedDeg (growthNodes N S) μ x = μ s(x, y) + closedInn S μ n x + closedOut S μ (n + 1) x := by
    rw [C.deg hn hx, closedDeg, doorLadderCuts_sum (hS _ hn.le) h hxy, self C hn.le hx, zero_add]
  rw [← e]
  refine ⟨C.use.even x (growth_sub hn.le S hx) (fun e => n0 (Or.inl e.symm)) fun e => n0 (Or.inr e.symm), Nat.pos_of_ne_zero fun z => ?_⟩
  have := C.use.cov {x} (Finset.singleton_subset_iff.2 (growth_sub hn.le S hx)) ⟨x, Finset.mem_singleton_self x⟩ fun a ha b hb _ => by
    rw [Finset.mem_singleton.1 ha]
    exact Finset.sum_eq_zero_iff.1 z b hb
  simp only [Finset.mem_singleton] at this
  exact n0 this

include C hS in
/-- **What a tour pays for a part and the cut behind it.** -/
theorem pay (hi : i < N) (h : GrowthPair p q i x y) (hxy : x ≠ y) (w : Sym2 V → ℝ) : (μ s(x, y) : ℝ) * doorLadderCutsRung p q i w + closedOut S μ i x * doorLadderCutsPort G p q o i x w + closedOut S μ i y * doorLadderCutsPort G p q o i y w ≤ closedCost (S i) μ w + closedOver S μ w i := by
  have hx := in_part C hi.le h
  have hy : y ∈ S i := in_part C hi.le (h.symm.imp And.symm And.symm)
  have one : ∀ v ∈ S i, closedOut S μ i v * doorLadderCutsPort G p q o i v w ≤ ∑ u ∈ S (i + 1), (μ s(v, u) : ℝ) * w s(v, u) := fun v hv => by
    unfold closedOut
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases c : μ s(v, u) = 0
    · simp [c]
    · obtain ⟨-, a, -, b⟩ := C.link (Nat.lt_succ_self i) hi hv hu c
      exact mul_le_mul_of_nonneg_left (doorLadderCuts_port_le b a) (Nat.cast_nonneg _)
  have e1 : closedOver S μ w i = ∑ u ∈ S (i + 1), (μ s(x, u) : ℝ) * w s(x, u) + ∑ u ∈ S (i + 1), (μ s(y, u) : ℝ) * w s(y, u) := doorLadderCuts_sum (hS i hi.le) h hxy _
  have e2 : closedCost (S i) μ w = μ s(x, y) * doorLadderCutsRung p q i w := by
    unfold closedCost
    rw [doorLadderCuts_sum (hS i hi.le) h hxy, doorLadderCuts_sum (hS i hi.le) h hxy, doorLadderCuts_sum (hS i hi.le) h hxy, self C hi.le hx, self C hi.le hy, Sym2.eq_swap (a := y) (b := x), doorLadderCuts_rung h hxy]
    push_cast; ring
  have := one x hx
  have := one y hy
  linarith

include R C hS in
/-- The first part is one node. -/
theorem pay_first (hN : 0 < N) (w : Sym2 V → ℝ) : closedBetween μ (S 0) (S 1) * doorLadderCutsPort G p q o 0 (p 0) w ≤ closedCost (S 0) μ w + closedOver S μ w 0 := by
  have e : S 0 = {p 0} := by rw [hS 0 (Nat.zero_le _), ← R.first]; simp
  have z := self C (Nat.zero_le _) (C.mem 0 (Nat.zero_le _)).1
  have h1 : closedCost (S 0) μ w = 0 := by simp [closedCost, e, z]
  have h2 : closedOver S μ w 0 = ∑ u ∈ S (0 + 1), (μ s(p 0, u) : ℝ) * w s(p 0, u) := by unfold closedOver; rw [e, Finset.sum_singleton]
  have h3 : closedBetween μ (S 0) (S 1) = ∑ u ∈ S (0 + 1), μ s(p 0, u) := by unfold closedBetween; rw [e, Finset.sum_singleton]
  rw [h1, h2, h3]
  simp only [zero_add]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u hu
  by_cases c : μ s(p 0, u) = 0
  · simp [c]
  · obtain ⟨-, a, -, b⟩ := C.link Nat.zero_lt_one hN (C.mem 0 (Nat.zero_le _)).1 hu c
    exact mul_le_mul_of_nonneg_left (doorLadderCuts_port_le b a) (Nat.cast_nonneg _)

include C in
theorem pay_last : 0 ≤ closedCost (S N) μ w ∨ p N ≠ q N ∨ S N ≠ {p N, q N} := by
  by_cases h : p N = q N
  · by_cases e : S N = {p N, q N}
    · have z := self C le_rfl (C.mem N le_rfl).1
      have e : S N = {p N} := by rw [e, ← h]; simp
      exact Or.inl (by simp [closedCost, e, z])
    · exact Or.inr (Or.inr e)
  · exact Or.inr (Or.inl h)

omit [DecidableEq V] in
include R in
/-- The least links of a cut. -/
theorem least (o0 : 0 < o) (_go : g ≤ o / 4) (hw : DoorLadderCutsLim G N p q o g w) (hi : i < N) : (∀ v, v = p i ∨ v = q i → o ≤ doorLadderCutsPort G p q o i v w ∧ doorLadderCutsLeast G p q o i w ≤ doorLadderCutsPort G p q o i v w) ∧ o ≤ doorLadderCutsLeast G p q o i w ∧ doorLadderCutsLeast G p q o i w ≤ 2 * o + g := by
  have a : ∀ v, v = p i ∨ v = q i → o ≤ doorLadderCutsPort G p q o i v w ∧ doorLadderCutsLeast G p q o i w ≤ doorLadderCutsPort G p q o i v w := fun v hv =>
    ⟨doorLadderCuts_le_port (by linarith) fun y hy a => (hw.1 i hi v y hv hy a).1, by rcases hv with rfl | rfl; exacts [min_le_left _ _, min_le_right _ _]⟩
  have ex : ∃ v y, (v = p i ∨ v = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj v y := by
    rcases R.shape i hi (p i) (q i) (Or.inl ⟨rfl, rfl⟩) with ⟨⟨y, hy, h⟩, -⟩ | ⟨-, ⟨y, hy, h⟩, -⟩ | ⟨-, y, hy, h, -⟩ | ⟨-, -, -, y, y', hy, h, -⟩
    exacts [⟨_, y, Or.inl rfl, hy, h⟩, ⟨_, y, Or.inr rfl, hy, h⟩, ⟨_, y, Or.inl rfl, hy, h⟩, ⟨_, y, Or.inl rfl, hy.left, h⟩]
  obtain ⟨v, y, hv, hy, h⟩ := ex
  exact ⟨a, le_min (a _ (Or.inl rfl)).1 (a _ (Or.inr rfl)).1, (a v hv).2.trans ((doorLadderCuts_port_le hy h).trans (hw.1 i hi v y hv hy h).2)⟩

include R C hS in
/-- **No zigzag**: if a walk leaves out the links of two parts next to each other, it does not pass the cuts before them and behind them only once and the cut between them three times. -/
theorem zigzag (hn : n + 1 + 1 < N) (a : μ s(p (n + 1), q (n + 1)) = 0) (b : μ s(p (n + 1 + 1), q (n + 1 + 1)) = 0) (t0 : closedBetween μ (S n) (S (n + 1)) = 1) (t1 : closedBetween μ (S (n + 1)) (S (n + 1 + 1)) = 3) (t2 : closedBetween μ (S (n + 1 + 1)) (S (n + 1 + 1 + 1)) = 1) : False := by
  have hn' : n + 1 < N := by omega
  have ne1 : p (n + 1) ≠ q (n + 1) := (R.rung _ (Nat.succ_pos _) hn').ne
  have ne2 : p (n + 1 + 1) ≠ q (n + 1 + 1) := (R.rung _ (Nat.succ_pos _) hn).ne
  obtain ⟨x, y, h, x1, y1⟩ : ∃ x y, GrowthPair p q (n + 1) x y ∧ closedInn S μ n x = 1 ∧ closedInn S μ n y = 0 := by
    have := doorLadderCuts_inn (μ := μ) (S := S) (hS _ hn'.le) (Or.inl ⟨rfl, rfl⟩) ne1
    rcases Nat.eq_zero_or_pos (closedInn S μ n (q (n + 1))) with z | z
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by omega, z⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
  obtain ⟨x', y', h', x1', y1'⟩ : ∃ x y, GrowthPair p q (n + 1 + 1) x y ∧ closedOut S μ (n + 1 + 1) x = 1 ∧ closedOut S μ (n + 1 + 1) y = 0 := by
    have := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn.le) (Or.inl ⟨rfl, rfl⟩) ne2
    rcases Nat.eq_zero_or_pos (closedOut S μ (n + 1 + 1) (q (n + 1 + 1))) with z | z
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by omega, z⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
  have xy : x ≠ y := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [ne1, ne1.symm]
  have xy' : x' ≠ y' := by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [ne2, ne2.symm]
  have r : μ s(x, y) = 0 := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [a, by rw [Sym2.eq_swap]; exact a]
  have r' : μ s(x', y') = 0 := by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [b, by rw [Sym2.eq_swap]; exact b]
  have g1 := h.symm.imp And.symm And.symm
  have g2 := h'.symm.imp And.symm And.symm
  have A1 := node C hS hn' h xy
  have A2 := node C hS hn' g1 xy.symm
  have B1 := node C hS hn h' xy'
  have B2 := node C hS hn g2 xy'.symm
  rw [Sym2.eq_swap] at A2 B2
  have s1 := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn'.le) h xy
  have s2 := doorLadderCuts_inn (μ := μ) (S := S) (hS _ hn.le) h' xy'
  rw [r, x1, Nat.even_iff] at A1; rw [r, y1, Nat.even_iff] at A2; rw [r', x1', Nat.even_iff] at B1; rw [r', y1', Nat.even_iff] at B2
  have ox : closedOut S μ (n + 1) x = 1 := by omega
  have oy : closedOut S μ (n + 1) y = 2 := by omega
  have ix : closedInn S μ (n + 1) x' = 1 := by omega
  have iy : closedInn S μ (n + 1) y' = 2 := by omega
  have mx := in_part C hn'.le h
  have my := in_part C hn'.le g1
  have mx' := in_part C hn.le h'
  have my' := in_part C hn.le g2
  -- a passage at a port shows a link there
  have E : ∀ {v}, v ∈ S (n + 1) → closedOut S μ (n + 1) v ≠ 0 → ∃ u, (u = p (n + 1 + 1) ∨ u = q (n + 1 + 1)) ∧ G.Adj v u := fun hv c => by
    obtain ⟨u, hu, c⟩ := Finset.exists_ne_zero_of_sum_ne_zero c
    obtain ⟨-, a, -, b⟩ := C.link (Nat.lt_succ_self _) hn.le hv hu c
    exact ⟨u, b, a⟩
  have E' : ∀ {u}, u ∈ S (n + 1 + 1) → closedInn S μ (n + 1) u ≠ 0 → ∃ v, (v = p (n + 1) ∨ v = q (n + 1)) ∧ G.Adj v u := fun hu c => by
    obtain ⟨v, hv, c⟩ := Finset.exists_ne_zero_of_sum_ne_zero c
    obtain ⟨-, a, b, -⟩ := C.link (Nat.lt_succ_self _) hn.le hv hu c
    exact ⟨v, b, a⟩
  rcases R.shape (n + 1) hn' x y h with ⟨-, c⟩ | ⟨-, -, c⟩ | ⟨-, e, -, -, -, c⟩ | ⟨-, -, -, e, e', he, -, -, c1, c2⟩
  · obtain ⟨u, hu, c'⟩ := E my (by omega); exact xy (c u hu c').symm
  · obtain ⟨u, hu, c'⟩ := E mx (by omega); exact c u hu c'
  · obtain ⟨v, hv, c'⟩ := E' mx' (by omega)
    obtain ⟨v', hv', c''⟩ := E' my' (by omega)
    exact xy' ((c v x' (miss_port h hv) h'.left c').trans (c v' y' (miss_port h hv') h'.right c'').symm)
  · have ne : e ≠ e' := by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [ne2, ne2.symm]
    have z1 : μ s(x, e') = 0 := by_contra fun c => c1 (C.link (Nat.lt_succ_self _) hn.le mx (in_part C hn.le (he.symm.imp And.symm And.symm)) c).2.1
    have z2 : μ s(y, e) = 0 := by_contra fun c => c2 (C.link (Nat.lt_succ_self _) hn.le my (in_part C hn.le he) c).2.1
    have o1 : closedOut S μ (n + 1) x = μ s(x, e) + μ s(x, e') := doorLadderCuts_sum (hS _ hn.le) he ne _
    have o2 : closedOut S μ (n + 1) y = μ s(y, e) + μ s(y, e') := doorLadderCuts_sum (hS _ hn.le) he ne _
    have i1 : closedInn S μ (n + 1) e = μ s(x, e) + μ s(y, e) := doorLadderCuts_sum (hS _ hn'.le) h xy _
    obtain ⟨rfl, rfl⟩ : e = x' ∧ e' = y' := by
      rcases miss_pair_eq he h' with h | h
      · exact h
      · rw [← h.1] at iy; omega
    have none : ClosedOff μ (growthNodes N S) {y, e'} := fun u hu v hv hn' => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hn'
      obtain ⟨m, hm, hv⟩ := closed_nodes.1 hv
      rcases hu with rfl | rfl
      · by_cases m1 : m = n + 1
        · subst m1
          rcases miss_port h (by have := hv; rw [hS _ hm] at this; simpa using this) with rfl | rfl
          · rw [Sym2.eq_swap]; exact r
          · exact absurd rfl hn'.1
        by_cases m2 : m = n + 1 + 1
        · subst m2
          rcases miss_port he (by have := hv; rw [hS _ hm] at this; simpa using this) with rfl | rfl
          · exact z2
          · exact absurd rfl hn'.2
        by_cases m3 : m = n
        · subst m3; rw [Sym2.eq_swap]; exact Finset.sum_eq_zero_iff.1 y1 v hv
        · exact C.far (by omega) hm my hv (by omega) (by omega) (by omega)
      · by_cases m1 : m = n + 1
        · subst m1
          rcases miss_port h (by have := hv; rw [hS _ hm] at this; simpa using this) with rfl | rfl
          · rw [Sym2.eq_swap]; exact z1
          · exact absurd rfl hn'.1
        by_cases m2 : m = n + 1 + 1
        · subst m2
          rcases miss_port he (by have := hv; rw [hS _ hm] at this; simpa using this) with rfl | rfl
          · rw [Sym2.eq_swap]; exact r'
          · exact absurd rfl hn'.2
        by_cases m3 : m = n + 1 + 1 + 1
        · subst m3; exact Finset.sum_eq_zero_iff.1 y1' v hv
        · exact C.far hn.le hm my' hv (by omega) (by omega) (by omega)
    have sub : ({y, e'} : Finset V) ⊆ growthNodes N S := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [growth_sub hn'.le S my, growth_sub hn.le S my']
    have := C.use.cov {y, e'} sub ⟨y, by simp⟩ none
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with (e | e) | (e | e)
    · have := C.uniq (Nat.zero_le _) hn'.le (C.mem 0 (Nat.zero_le _)).1 (e ▸ my); omega
    · have := C.uniq (Nat.zero_le _) hn.le (C.mem 0 (Nat.zero_le _)).1 (e ▸ my'); omega
    · have := C.uniq le_rfl hn'.le (C.mem N le_rfl).1 (e ▸ my); omega
    · have := C.uniq le_rfl hn.le (C.mem N le_rfl).1 (e ▸ my'); omega

include R C hS in
/-- **A walk from end to end costs at least all links of the parts and the least link of every cut.**  If it leaves out the link of a part, it passes a cut next to it three times. -/
theorem walk (o0 : 0 < o) (go : g ≤ o / 4) (hw : DoorLadderCutsLim G N p q o g w) (hN : 0 < N) (odd : ∀ i < N, Odd (closedBetween μ (S i) (S (i + 1)))) : doorLadderCutsLow G N p q o 0 w ≤ closedCost (growthNodes N S) μ w := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ i, T i = closedBetween μ (S i) (S (i + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ n, D n = ∑ a ∈ Finset.range n, (closedCost (S a) μ w + closedOver S μ w a - (doorLadderCutsRung p q a w + doorLadderCutsLeast G p q o a w)) := ⟨_, fun _ => rfl⟩
  have D1 : ∀ n, D (n + 1) = D n + (closedCost (S n) μ w + closedOver S μ w n - (doorLadderCutsRung p q n w + doorLadderCutsLeast G p q o n w)) := fun n => by rw [hD, hD, Finset.sum_range_succ]
  have key : ∀ n, n + 1 ≤ N → 0 ≤ D (n + 1) ∧ (3 ≤ T n → 22 / 25 * o ≤ D (n + 1) ∧ ((∃ m, n = m + 1 ∧ μ s(p n, q n) = 0 ∧ T m = 1 ∧ T n = 3) ∨ 28 / 25 * o ≤ D (n + 1))) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := R.pay_first (o := o) C hS hN w
      obtain ⟨l1, l2, -⟩ := R.least o0 go hw hN
      have l3 : doorLadderCutsLeast G p q o 0 w = doorLadderCutsPort G p q o 0 (p 0) w := by unfold doorLadderCutsLeast; rw [← R.first, min_self]
      have r0 : doorLadderCutsRung p q 0 w = 0 := ite_eq_left R.first
      have t : 1 ≤ T 0 := by rw [hT]; exact (odd 0 hN).pos
      have t' : (1 : ℝ) ≤ T 0 := by exact_mod_cast t
      rw [← hT] at h1
      have e : D (0 + 1) = closedCost (S 0) μ w + closedOver S μ w 0 - (0 + doorLadderCutsPort G p q o 0 (p 0) w) := by rw [D1, r0, l3, hD]; simp
      rw [l3] at l2
      rw [e]
      refine ⟨by nlinarith, fun t3 => ?_⟩
      have t3 : (3 : ℝ) ≤ T 0 := by exact_mod_cast t3
      exact ⟨by nlinarith, Or.inr (by nlinarith)⟩
    | succ n ih =>
      intro hn
      obtain ⟨i0, i1⟩ := ih (by omega)
      have hn : n + 1 < N := hn
      have ne := (R.rung (n + 1) (Nat.succ_pos _) hn).ne
      have h1 := pay (o := o) C hS hn (Or.inl ⟨rfl, rfl⟩) ne w
      obtain ⟨l1, l2, -⟩ := R.least o0 go hw hn
      have lp := (l1 _ (Or.inl rfl)).2
      have lq := (l1 _ (Or.inr rfl)).2
      obtain ⟨r0, r1⟩ := R.size o0 hw hn.le
      have tn := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn.le) (Or.inl ⟨rfl, rfl⟩) ne
      have tm := doorLadderCuts_inn (μ := μ) (S := S) (hS _ hn.le) (Or.inl ⟨rfl, rfl⟩) ne
      have o1 := odd n (by omega)
      have o2 := odd (n + 1) hn
      have A1 := node C hS hn (Or.inl ⟨rfl, rfl⟩) ne
      have A2 := node C hS hn (Or.inr ⟨rfl, rfl⟩) ne.symm
      rw [Sym2.eq_swap] at A2
      rw [← hT] at tn tm o1 o2
      have t1 : 1 ≤ T (n + 1) := o2.pos
      have t1' : (1 : ℝ) ≤ T (n + 1) := by exact_mod_cast t1
      have tn' : (T (n + 1) : ℝ) = closedOut S μ (n + 1) (p (n + 1)) + closedOut S μ (n + 1) (q (n + 1)) := by exact_mod_cast tn
      have a1 : (0 : ℝ) ≤ closedOut S μ (n + 1) (p (n + 1)) := Nat.cast_nonneg _
      have a2 : (0 : ℝ) ≤ closedOut S μ (n + 1) (q (n + 1)) := Nat.cast_nonneg _
      -- the gain at this part and this cut
      have gain : (μ s(p (n + 1), q (n + 1)) : ℝ) * doorLadderCutsRung p q (n + 1) w - doorLadderCutsRung p q (n + 1) w + (T (n + 1) - 1) * o ≤ closedCost (S (n + 1)) μ w + closedOver S μ w (n + 1) - (doorLadderCutsRung p q (n + 1) w + doorLadderCutsLeast G p q o (n + 1) w) := by
        have b1 := mul_le_mul_of_nonneg_left lp a1
        have b2 := mul_le_mul_of_nonneg_left lq a2
        have b3 := mul_le_mul_of_nonneg_left l2 (sub_nonneg.2 t1')
        have b4 : (T (n + 1) : ℝ) * doorLadderCutsLeast G p q o (n + 1) w = closedOut S μ (n + 1) (p (n + 1)) * doorLadderCutsLeast G p q o (n + 1) w + closedOut S μ (n + 1) (q (n + 1)) * doorLadderCutsLeast G p q o (n + 1) w := by rw [tn']; ring
        linarith
      rw [D1 (n + 1)]
      by_cases c : μ s(p (n + 1), q (n + 1)) = 0
      · rw [c, Nat.cast_zero, zero_mul] at gain
        rw [c, Nat.even_iff] at A1 A2
        rw [Nat.odd_iff] at o1 o2
        have big : 3 ≤ T n ∨ 3 ≤ T (n + 1) := by omega
        by_cases c1 : T (n + 1) = 1
        · refine ⟨?_, fun h => by omega⟩
          rw [c1] at gain
          obtain ⟨-, ⟨m, rfl, m1, m2, m3⟩ | i2⟩ := i1 (by omega)
          · exact (R.zigzag C hS hn m1 c (by rw [← hT]; exact m2) (by rw [← hT]; exact m3) (by rw [← hT]; exact c1)).elim
          · push_cast at gain; linarith
        · have t3 : (3 : ℝ) ≤ T (n + 1) := by exact_mod_cast (by omega : 3 ≤ T (n + 1))
          have t3' := mul_le_mul_of_nonneg_right t3 o0.le
          refine ⟨by linarith, fun _ => ⟨by linarith, ?_⟩⟩
          by_cases c2 : T n = 1
          · by_cases c3 : T (n + 1) = 3
            · exact Or.inl ⟨n, rfl, c, c2, c3⟩
            · have t5 : (5 : ℝ) ≤ T (n + 1) := by exact_mod_cast (by omega : 5 ≤ T (n + 1))
              have t5' := mul_le_mul_of_nonneg_right t5 o0.le
              exact Or.inr (by linarith)
          · have := (i1 (by omega)).1
            exact Or.inr (by linarith)
      · have m1 : (1 : ℝ) ≤ μ s(p (n + 1), q (n + 1)) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 c
        have m2 := mul_le_mul_of_nonneg_right m1 r0
        have t1'' := mul_le_mul_of_nonneg_right t1' o0.le
        refine ⟨by linarith, fun h => ?_⟩
        have t3 : (3 : ℝ) ≤ T (n + 1) := by exact_mod_cast h
        have t3' := mul_le_mul_of_nonneg_right t3 o0.le
        exact ⟨by linarith, Or.inr (by linarith)⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have fin := (key m le_rfl).1
  have last : 0 ≤ closedCost (S (m + 1)) μ w := (pay_last C).resolve_right fun h => h.elim (fun h => h R.last) fun h => h (hS _ le_rfl)
  rw [hD, Finset.sum_sub_distrib, Finset.sum_add_distrib] at fin
  rw [C.weight w, Finset.sum_range_succ, doorLadderCutsLow, ← Finset.range_eq_Ico]
  linarith

end DoorLadderCutsRow

end Offline

section Closed

variable {S : ℕ → Finset V} {H ω : ℕ → ℝ} {H' : ℝ} {lo : Sym2 V → ℝ} {μ : Sym2 V → ℕ} {n : ℕ} {x y : V}

/-- A cut that is left out, or a part before it at which the row falls apart. -/
def DoorLadderCutsLoss (S : ℕ → Finset V) (p q : ℕ → V) (μ : Sym2 V → ℕ) (i : ℕ) : Prop := closedBetween μ (S i) (S (i + 1)) = 0 ∨ ∃ m, i = m + 1 ∧ ClosedBad S p q μ m

namespace DoorLadderCutsRow

variable (R : DoorLadderCutsRow G B N p q k) (C : ClosedRun G lo N S p q H ω k H' μ) (hS : ∀ i ≤ N, S i = {p i, q i})

include R C hS in
/-- **A closed tour costs at least the bounds of all cuts**, less `4 o + 2 g` for each loss. -/
theorem closed (o0 : 0 < o) (g0 : 0 ≤ g) (go : g ≤ o / 4) (hw : DoorLadderCutsLim G N p q o g w) (hN : 0 < N) (even : ∀ i < N, Even (closedBetween μ (S i) (S (i + 1)))) :
    ∑ i ∈ Finset.range N, doorLadderCutsTour G p q o i w - (4 * o + 2 * g) * ∑ i ∈ Finset.range N, (@ite ℝ (DoorLadderCutsLoss S p q μ i) (Classical.dec _) 1 0) ≤ closedCost (growthNodes N S) μ w := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ i, T i = closedBetween μ (S i) (S (i + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ i, L i = @ite ℝ (DoorLadderCutsLoss S p q μ i) (Classical.dec _) 1 0 := ⟨_, fun _ => rfl⟩
  have L0 : ∀ i, 0 ≤ L i := fun i => by rw [hL]; split_ifs <;> norm_num
  have L1 : ∀ i, DoorLadderCutsLoss S p q μ i → L i = 1 := fun i h => by rw [hL]; exact ite_eq_left h
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ n, D n = ∑ a ∈ Finset.range n, (closedCost (S a) μ w + closedOver S μ w a - doorLadderCutsTour G p q o a w + (4 * o + 2 * g) * L a) := ⟨_, fun _ => rfl⟩
  have D1 : ∀ n, D (n + 1) = D n + (closedCost (S n) μ w + closedOver S μ w n - doorLadderCutsTour G p q o n w + (4 * o + 2 * g) * L n) := fun n => by rw [hD, hD, Finset.sum_range_succ]
  have key : ∀ n, n + 1 ≤ N → 0 ≤ D (n + 1) ∧ (4 ≤ T n → 28 / 25 * o ≤ D (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := R.pay_first (o := o) C hS hN w
      obtain ⟨l1, l2, l4⟩ := R.least o0 go hw hN
      have l3 : doorLadderCutsLeast G p q o 0 w = doorLadderCutsPort G p q o 0 (p 0) w := by unfold doorLadderCutsLeast; rw [← R.first, min_self]
      have t : doorLadderCutsTour G p q o 0 w ≤ 2 * doorLadderCutsPort G p q o 0 (p 0) w := by unfold doorLadderCutsTour; rw [← R.first]; exact (min_le_left _ _).trans (by linarith)
      have ev := even 0 hN
      rw [← hT] at h1 ev
      rw [l3] at l2 l4
      have e : D (0 + 1) = closedCost (S 0) μ w + closedOver S μ w 0 - doorLadderCutsTour G p q o 0 w + (4 * o + 2 * g) * L 0 := by rw [D1, hD]; simp
      rw [e]
      have l0 := mul_nonneg (by linarith : 0 ≤ 4 * o + 2 * g) (L0 0)
      by_cases z : T 0 = 0
      · rw [L1 0 (Or.inl (by rw [← hT]; exact z))]
        rw [z] at h1 ⊢
        push_cast at h1
        exact ⟨by linarith, fun h => by omega⟩
      · have t2 : (2 : ℝ) ≤ T 0 := by exact_mod_cast (by obtain ⟨m, hm⟩ := ev; omega : 2 ≤ T 0)
        refine ⟨by nlinarith, fun h => ?_⟩
        have t4 : (4 : ℝ) ≤ T 0 := by exact_mod_cast h
        nlinarith
    | succ n ih =>
      intro hn
      obtain ⟨i0, i1⟩ := ih (by omega)
      have hn : n + 1 < N := hn
      have ne := (R.rung (n + 1) (Nat.succ_pos _) hn).ne
      obtain ⟨l1, l2, l4⟩ := R.least o0 go hw hn
      obtain ⟨r0, r1⟩ := R.size o0 hw hn.le
      have o1 := even n (by omega)
      have o2 := even (n + 1) hn
      rw [← hT] at o1 o2
      have l0 := mul_nonneg (by linarith : 0 ≤ 4 * o + 2 * g) (L0 (n + 1))
      rw [D1 (n + 1)]
      -- the case that only the port `x` is used behind the part, or none
      have one : ∀ x y, GrowthPair p q (n + 1) x y → x ≠ y → closedOut S μ (n + 1) y = 0 → 0 ≤ D (n + 1) + (closedCost (S (n + 1)) μ w + closedOver S μ w (n + 1) - doorLadderCutsTour G p q o (n + 1) w + (4 * o + 2 * g) * L (n + 1)) ∧
          (4 ≤ T (n + 1) → 28 / 25 * o ≤ D (n + 1) + (closedCost (S (n + 1)) μ w + closedOver S μ w (n + 1) - doorLadderCutsTour G p q o (n + 1) w + (4 * o + 2 * g) * L (n + 1))) := fun x y h hxy z => by
        have g1 := h.symm.imp And.symm And.symm
        have h1 := pay (o := o) C hS hn h hxy w
        obtain ⟨bx, lx⟩ := l1 x h.left
        have tn := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn.le) h hxy
        have tm := doorLadderCuts_inn (μ := μ) (S := S) (hS _ hn.le) h hxy
        have A1 := node C hS hn h hxy
        have A2 := node C hS hn g1 hxy.symm
        rw [Sym2.eq_swap] at A2
        rw [← hT] at tn tm
        have tour : doorLadderCutsTour G p q o (n + 1) w ≤ 2 * doorLadderCutsLeast G p q o (n + 1) w + doorLadderCutsRung p q (n + 1) w := min_le_right _ _
        have tx : closedOut S μ (n + 1) x = T (n + 1) := by omega
        rw [tx, z, Nat.cast_zero, zero_mul, add_zero] at h1
        rw [Nat.even_iff] at A1 A2 o1 o2
        -- the link of the part is paid, or the tour has paid for it before, or the row falls apart here
        have paid : 0 ≤ D (n + 1) + (μ s(x, y) : ℝ) * doorLadderCutsRung p q (n + 1) w - doorLadderCutsRung p q (n + 1) w + (if T (n + 1) = 0 then 0 else (4 * o + 2 * g) * L (n + 1)) := by
          by_cases c : μ s(x, y) = 0
          · rw [c] at A1 A2 ⊢
            rw [Nat.cast_zero, zero_mul]
            by_cases c1 : 4 ≤ T n
            · have := i1 c1
              split_ifs <;> linarith
            · have x0 : closedInn S μ n x = 0 := by omega
              have t0 : T (n + 1) ≠ 0 := by omega
              have bad : ClosedBad S p q μ n := by
                refine ⟨ne, ?_, ?_, fun J => ?_⟩
                · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl x0, Or.inr x0]
                · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inr z, Or.inl z]
                · have c' : μ s(p (n + 1), q (n + 1)) = 0 := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [c, by rw [Sym2.eq_swap]; exact c]
                  refine ne (Finset.mem_singleton.1 (J {p (n + 1)} (Finset.singleton_subset_iff.2 (C.mem _ hn.le).1) (fun a ha b hb hab => ?_) (Finset.mem_singleton_self _))).symm
                  rw [Finset.mem_singleton] at ha hab
                  rw [hS _ hn.le, Finset.mem_insert, Finset.mem_singleton] at hb
                  rw [ha, hb.resolve_left hab]; exact c'
              rw [ite_eq_right t0, L1 _ (Or.inr ⟨n, rfl, bad⟩)]
              linarith
          · have m1 : (1 : ℝ) ≤ μ s(x, y) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 c
            have m2 := mul_le_mul_of_nonneg_right m1 r0
            split_ifs <;> linarith
        by_cases t0 : T (n + 1) = 0
        · rw [ite_eq_left t0] at paid
          rw [L1 (n + 1) (Or.inl (by rw [← hT]; exact t0))]
          rw [t0, Nat.cast_zero, zero_mul, add_zero] at h1
          exact ⟨by linarith, fun h => by omega⟩
        · rw [ite_eq_right t0] at paid
          have t2 : (2 : ℝ) ≤ T (n + 1) := by exact_mod_cast (by omega : 2 ≤ T (n + 1))
          have b1 := mul_le_mul_of_nonneg_left lx (Nat.cast_nonneg (α := ℝ) (T (n + 1)))
          have b3 := mul_le_mul_of_nonneg_left l2 (sub_nonneg.2 t2)
          have b4 := mul_le_mul_of_nonneg_right t2 o0.le
          refine ⟨by linarith, fun h => ?_⟩
          have t4 : (4 : ℝ) ≤ T (n + 1) := by exact_mod_cast h
          have b5 := mul_le_mul_of_nonneg_right t4 o0.le
          linarith
      by_cases z1 : closedOut S μ (n + 1) (q (n + 1)) = 0
      · exact one _ _ (Or.inl ⟨rfl, rfl⟩) ne z1
      by_cases z2 : closedOut S μ (n + 1) (p (n + 1)) = 0
      · exact one _ _ (Or.inr ⟨rfl, rfl⟩) ne.symm z2
      -- both ports are used
      have h1 := pay (o := o) C hS hn (Or.inl ⟨rfl, rfl⟩) ne w
      have tn := doorLadderCuts_out (μ := μ) (S := S) (hS _ hn.le) (Or.inl ⟨rfl, rfl⟩) ne
      rw [← hT] at tn
      have tn' : (T (n + 1) : ℝ) = closedOut S μ (n + 1) (p (n + 1)) + closedOut S μ (n + 1) (q (n + 1)) := by exact_mod_cast tn
      have tour : doorLadderCutsTour G p q o (n + 1) w ≤ doorLadderCutsPort G p q o (n + 1) (p (n + 1)) w + doorLadderCutsPort G p q o (n + 1) (q (n + 1)) w := min_le_left _ _
      have a1 : (1 : ℝ) ≤ closedOut S μ (n + 1) (p (n + 1)) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z2
      have a2 : (1 : ℝ) ≤ closedOut S μ (n + 1) (q (n + 1)) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z1
      have b1 := mul_le_mul_of_nonneg_left (l1 _ (Or.inl rfl)).1 (sub_nonneg.2 a1)
      have b2 := mul_le_mul_of_nonneg_left (l1 _ (Or.inr rfl)).1 (sub_nonneg.2 a2)
      have b3 : (0 : ℝ) ≤ μ s(p (n + 1), q (n + 1)) * doorLadderCutsRung p q (n + 1) w := mul_nonneg (Nat.cast_nonneg _) r0
      have t2 : (2 : ℝ) * o ≤ T (n + 1) * o := mul_le_mul_of_nonneg_right (by linarith) o0.le
      have b4 : (T (n + 1) : ℝ) * o = closedOut S μ (n + 1) (p (n + 1)) * o + closedOut S μ (n + 1) (q (n + 1)) * o := by rw [tn']; ring
      refine ⟨by linarith, fun h => ?_⟩
      have t4 : (4 : ℝ) ≤ T (n + 1) := by exact_mod_cast h
      have b5 := mul_le_mul_of_nonneg_right t4 o0.le
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have fin := (key m le_rfl).1
  have last : 0 ≤ closedCost (S (m + 1)) μ w := (pay_last C).resolve_right fun h => h.elim (fun h => h R.last) fun h => h (hS _ le_rfl)
  rw [hD, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at fin
  simp only [hL] at fin
  rw [C.weight w, Finset.sum_range_succ (fun a => closedCost (S a) μ w)]
  linarith

include C in
/-- **At most one loss.** -/
theorem loss : ∑ i ∈ Finset.range N, (@ite ℝ (DoorLadderCutsLoss S p q μ i) (Classical.dec _) 1 0) ≤ 1 := by
  classical
  have two : ∀ i j, i + 1 < N → j < N → ClosedBad S p q μ i → closedBetween μ (S j) (S (j + 1)) = 0 → False := fun i j hi' hj hB hZ => by
    obtain ⟨A, a1, a2, a3, ⟨v, v1, v2⟩, u, u1, u2⟩ := C.off_bad hi' hB
    have hO := C.off_cut hj hZ
    by_cases c : j < i + 1
    · exact C.same (a3.trans (ClosedRun.sub_pre hi'.le)) hO a1 C.start (fun h => C.stop hi' (a3 h)) v2 fun h => by have := (C.pre hi'.le hj.le v1).1 h; omega
    · exact C.same (ClosedRun.sub_pre hj.le) a1 hO (a2 C.start) (C.stop hj) ((C.pre hi'.le hj.le u1).2 (by omega)) u2
  have cuts : ∀ i j, i < j → j < N → closedBetween μ (S i) (S (i + 1)) = 0 → closedBetween μ (S j) (S (j + 1)) = 0 → False := fun i j hij hj h1 h2 => by
    obtain ⟨-, c2, c3⟩ := C.mono hij hj.le
    exact C.same (ClosedRun.sub_pre hj.le) (C.off_cut (hij.trans hj) h1) (C.off_cut hj h2) C.start (C.stop hj) c2 c3
  have bads : ∀ i j, i < j → j + 1 < N → ClosedBad S p q μ i → ClosedBad S p q μ j → False := fun i j hij hj h1 h2 => by
    obtain ⟨A, a1, a2, a3, -⟩ := C.off_bad (by omega) h1
    obtain ⟨A', b1, -, b3, ⟨v, v1, v2⟩, -⟩ := C.off_bad hj h2
    exact C.same (b3.trans (ClosedRun.sub_pre hj.le)) a1 b1 (a2 C.start) (fun h => C.stop hj (b3 h)) v2 fun h => by have := (C.pre hj.le (by omega) v1).1 (a3 h); omega
  have uni : ∀ i j, i < j → j < N → DoorLadderCutsLoss S p q μ i → DoorLadderCutsLoss S p q μ j → False := fun i j hij hj h1 h2 => by
    rcases h1 with h1 | ⟨m, rfl, h1⟩ <;> rcases h2 with h2 | ⟨m', rfl, h2⟩
    exacts [cuts i j hij hj h1 h2, two m' i hj (by omega) h2 h1, two m j (by omega) hj h1 h2, bads m m' (by omega) hj h1 h2]
  by_cases h : ∃ i < N, DoorLadderCutsLoss S p q μ i
  · obtain ⟨i, hi', h⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi') fun j hj hne => ite_eq_right fun h' => by
      rcases Nat.lt_or_gt_of_ne hne with c | c
      exacts [uni j i c hi' h' h, uni i j c (Finset.mem_range.1 hj) h h'], ite_eq_left h]
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right fun h' => h ⟨j, Finset.mem_range.1 hj, h'⟩]
    norm_num

include C in
/-- **No loss** if the ends are joined. -/
theorem no_loss (J : ClosedJoin (growthNodes N S) (p 0) (p N) μ) : ∑ i ∈ Finset.range N, (@ite ℝ (DoorLadderCutsLoss S p q μ i) (Classical.dec _) 1 0) = 0 := by
  obtain ⟨a, b⟩ := C.whole J
  refine Finset.sum_eq_zero fun j hj => ite_eq_right fun h => ?_
  rcases h with h | ⟨m, rfl, h⟩
  exacts [a j (Finset.mem_range.1 hj) h, b m (Finset.mem_range.1 hj) h]

end DoorLadderCutsRow

end Closed

/-! ### What the robot saves in all -/

/-- **The savings of at least six cuts**, the last one no pair: `(2 + .88 + .875 + .4375 + .21875 + .109) o`, less `2 g` for each cut. -/
theorem doorLadderCuts_saves (o0 : 0 < o) (g0 : 0 ≤ g) (hN : 6 ≤ N) (hg : 40 * N * g ≤ o) (hl : doorLadderCutsPair (k (N - 1)) = false) : 22 / 5 * o + 4 * g ≤ ∑ i ∈ Finset.range N, doorLadderCutsSave N k o g i := by
  have go : g ≤ o / 4 := by
    have : (6 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have room : ∀ n, o / 2 ^ (n + 1) - g ≤ doorLadderCutsRoomAt N k o g (n + 1) := fun n => by
    induction n with
    | zero =>
      unfold doorLadderCutsRoomAt
      rw [ite_eq_right (by rw [show N - (0 + 1) = N - 1 by omega, hl]; decide)]
      norm_num
    | succ n ih =>
      have e : o / 2 ^ (n + 1 + 1) = o / 2 ^ (n + 1) / 2 := by rw [pow_succ, div_div]
      have le : o / 2 ^ (n + 1) ≤ o := div_le_self o0.le (one_le_pow₀ (by norm_num))
      rw [doorLadderCutsRoomAt, e]
      split_ifs <;> linarith
  have low : ∀ i, 0 < i → -(2 * g) ≤ doorLadderCutsSave N k o g i := fun i hi => by
    unfold doorLadderCutsSave
    rw [ite_eq_right hi.ne']
    split_ifs
    · have := (doorLadderCuts_room_at (N := N) (k := k) g0 go (N - (i + 1))).1
      unfold doorLadderCutsRoom; linarith
    · linarith
  have some : ∀ n, n + 2 < N → 7 / 4 * (o / 2 ^ (n + 1)) - 2 * g ≤ doorLadderCutsSave N k o g (N - (n + 2)) := fun n hn => by
    unfold doorLadderCutsSave
    rw [ite_eq_right (by omega)]
    split_ifs
    · have := room n
      unfold doorLadderCutsRoom
      rw [show N - (N - (n + 2) + 1) = n + 1 by omega]; linarith
    · have : o / 2 ^ (n + 1) ≤ o / 2 := div_le_div_of_nonneg_left o0.le (by norm_num) (by rw [pow_succ]; linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)])
      linarith
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 6 := ⟨N - 6, by omega⟩
  have s5 : doorLadderCutsSave (M + 6) k o g (M + 5) = 22 / 25 * o := by
    unfold doorLadderCutsSave
    rw [ite_eq_right (by omega), ite_eq_right (by rw [show M + 5 = M + 6 - 1 by omega, hl]; decide)]
  have s4 := some 0 (by omega)
  have s3 := some 1 (by omega)
  have s2 := some 2 (by omega)
  have s1 := some 3 (by omega)
  rw [show M + 6 - (0 + 2) = M + 4 by omega] at s4
  rw [show M + 6 - (1 + 2) = M + 3 by omega] at s3
  rw [show M + 6 - (2 + 2) = M + 2 by omega] at s2
  rw [show M + 6 - (3 + 2) = M + 1 by omega] at s1
  have s0 : doorLadderCutsSave (M + 6) k o g 0 = 2 * o := ite_eq_left rfl
  have rest := Finset.card_nsmul_le_sum (Finset.range M) (fun i => doorLadderCutsSave (M + 6) k o g (i + 1)) (-(2 * g)) fun i _ => low _ (Nat.succ_pos i)
  rw [Finset.card_range, nsmul_eq_mul] at rest
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ', s5, s0]
  norm_num at s1 s2 s3 s4
  push_cast at hg
  have Mg : 0 ≤ (M : ℝ) * g := by positivity
  linarith

end Ladder

/-! ## The price of a ladder -/

section Price

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {o g H' : ℝ}

/-- The kinds of inner cuts of this file: all but full cuts and cuts with three links. -/
def DoorLadderCutsKind (κ : MissKind) : Prop := κ = .pair ∨ κ = .into ∨ κ = .out ∨ κ = .one

theorem doorLadderCuts_kind_rev {κ : MissKind} (h : DoorLadderCutsKind κ) : DoorLadderCutsKind κ.rev := by
  rcases h with rfl | rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))]

omit [DecidableEq V] in
/-- A cut that ends in one node is no pair. -/
theorem doorLadderCuts_last (F : MissFrame G lo N S p q H (fun _ => o) k H') : doorLadderCutsPair (k (N - 1)) = false := by
  have h := F.cut (N - 1) (by have := F.some; omega)
  have e : N - 1 + 1 = N := by have := F.some; omega
  generalize k (N - 1) = κ at h
  cases κ
  case pair =>
    obtain ⟨a, a', b, b', -, h2, h3, -, h5, -⟩ := h
    rw [e] at h2
    refine absurd ?_ h5
    have : b = b' := by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.last, F.last.symm]
    exact this ▸ h3
  all_goals rfl

/-- **A ladder whose inner cuts have these kinds is one for the robot**; the cuts at the ends may be of any kind. -/
theorem doorLadderCuts_row (F : MissFrame G lo N S p q H (fun _ => o) k H') (nodes : ∀ i ≤ N, S i = {p i, q i}) (rung : ∀ i, 0 < i → i < N → G.Adj (p i) (q i)) (kind : ∀ i, 0 < i → i + 1 < N → DoorLadderCutsKind (k i))
    {B : Finset V} (hB : growthNodes N S ⊆ B) : DoorLadderCutsRow G B N p q k := by
  refine ⟨F.first, F.last, rung, fun i hi' => ⟨hB (growth_sub hi' S (by rw [nodes i hi']; simp)), hB (growth_sub hi' S (by rw [nodes i hi']; simp))⟩, fun i hi' c d h => ?_⟩
  -- links at one port only
  have solo : ∀ {x x' : V}, GrowthPair p q i x x' → (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y) → (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x' y → x' = x) →
      ((∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj d y → d = c) ∨ (c ≠ d ∧ (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj d y) ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c y) := fun {x x'} hx h1 h2 => by
    rcases miss_pair_eq h hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1, h2⟩
    · by_cases e : c = d
      · subst e; exact Or.inl ⟨h1, fun _ _ _ => rfl⟩
      · exact Or.inr ⟨e, h1, fun y hy a => e (h2 y hy a)⟩
  by_cases e : c = d
  · subst e
    obtain ⟨x, y, hx, hy, a⟩ := oneSidedNest_some (F.cut i hi')
    obtain rfl : x = c := (miss_port h hx).elim id id
    exact Or.inl ⟨⟨y, hy, a⟩, fun _ _ _ => rfl⟩
  have i0 : 0 < i := Nat.pos_of_ne_zero fun i0 => e (by subst i0; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [h1.trans (F.first.trans h2.symm), h1.trans (F.first.symm.trans h2.symm)])
  by_cases last : i + 1 = N
  · -- the last cut ends in one node
    have one : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → y = p N := fun y hy => by rw [last] at hy; exact hy.elim id fun h => h.trans F.last.symm
    have hp : p N = p (i + 1) ∨ p N = q (i + 1) := Or.inl (by rw [last])
    obtain ⟨x, y, hx, hy, a⟩ := oneSidedNest_some (F.cut i hi')
    rw [one y hy] at a
    by_cases c1 : G.Adj c (p N)
    · by_cases c2 : G.Adj d (p N)
      · exact Or.inr (Or.inr (Or.inl ⟨e, p N, hp, c1, c2, fun _ y _ hy _ => one y hy⟩))
      · exact Or.inl ⟨⟨_, hp, c1⟩, fun y hy a => absurd (one y hy ▸ a) c2⟩
    · obtain rfl : x = d := (miss_port h hx).resolve_left fun h => c1 (h ▸ a)
      exact Or.inr (Or.inl ⟨e, ⟨_, hp, a⟩, fun y hy a => c1 (one y hy ▸ a)⟩)
  have cut := F.cut i hi'
  rcases kind i i0 (by omega) with hk | hk | hk | hk
  · have cut' := cut
    rw [hk] at cut
    obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := cut
    refine Or.inr (Or.inr (Or.inr ⟨e, hk, by omega, ?_⟩))
    rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨b, b', h2, h3, h4, h5, h6⟩
    · exact ⟨b', b, h2.symm.imp And.symm And.symm, h4, h3, h6, h5⟩
  · rw [hk] at cut
    obtain ⟨b, b', h1, h2⟩ := cut
    refine Or.inr (Or.inr (Or.inl ⟨e, b, h1.left, (h2 c h.left).1, (h2 d h.right).1, fun x y hx hy a => ?_⟩))
    refine (miss_port h1 hy).resolve_right fun e => (h2 x ?_).2 (e ▸ a)
    rcases hx with rfl | rfl
    exacts [h.left, h.right]
  · rw [hk] at cut
    obtain ⟨x, x', h1, h2⟩ := cut
    exact (solo h1 ⟨_, Or.inl rfl, (h2 _ (Or.inl rfl)).1⟩ fun y hy a => absurd a (h2 y hy).2).imp_right Or.inl
  · rw [hk] at cut
    obtain ⟨x, x', b, b', h1, h2, h3, -, h5, h6⟩ := cut
    refine (solo h1 ⟨b, h2.left, h3⟩ fun y hy a => ?_).imp_right Or.inl
    rcases miss_port h2 hy with rfl | rfl
    exacts [absurd a h5, absurd a h6]

/-- **The price in one direction**: half of the costs of the round trip of `DoorLadderCutsRow.trip`.  No walk from end to end and no closed tour costs less, and two closed tours save at most `9/5 o`. -/
theorem doorLadderCuts_half (F : MissFrame G lo N S p q H (fun _ => o) k H') (N6 : 6 ≤ N) (nodes : ∀ i ≤ N, S i = {p i, q i}) (kind : ∀ i, 0 < i → i + 1 < N → DoorLadderCutsKind (k i))
    (rung : ∀ i, 0 < i → i < N → G.Adj (p i) (q i) ∧ 0 ≤ lo s(p i, q i) ∧ lo s(p i, q i) ≤ hi s(p i, q i) ∧ hi s(p i, q i) ≤ 2 * lo s(p i, q i) ∧ hi s(p i, q i) ≤ 28 / 25 * o)
    (g0 : 0 ≤ g) (small : 40 * N * g ≤ o) (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * o + g) :
    ∃ Y, (∀ B, growthNodes N S ⊆ B → DoorLadderTrip G B lo hi (p 0) (p N) (growthNodes N S) Y) ∧ ClosedPart G lo hi (growthNodes N S) (p 0) (p N) Y Y (fun w => Y w - 9 / 5 * o) ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → (N * (2 * o + g) + ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0) / 3 ≤ Y w ∧ Y w ≤ 3 * ((N * (2 * o + g) + ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0) / 3) := by
  have o0 : 0 < o := F.pos 0 F.some
  have N6' : (6 : ℝ) ≤ N := by exact_mod_cast N6
  have go : g ≤ o / 4 := by nlinarith
  have hN := F.some
  have mem : ∀ i ≤ N, ∀ x, (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun i hi' x hx => growth_sub hi' S (by rw [nodes i hi']; simpa using hx)
  have lim : ∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorLadderCutsLim G N p q o g w := fun w hw => by
    refine ⟨fun i hi' x y hx hy a => ?_, fun i i0 i1 => ?_⟩
    · obtain ⟨h1, h2⟩ := hw x y ⟨a, mem i hi'.le x hx, mem _ hi' y hy⟩
      exact ⟨(F.low i hi' x y hx hy a).trans h1, h2.trans (high i hi' x y hx hy a)⟩
    · obtain ⟨a, r1, -, -, r3⟩ := rung i i0 i1
      obtain ⟨h1, h2⟩ := hw _ _ ⟨a, mem i i1.le _ (Or.inl rfl), mem i i1.le _ (Or.inr rfl)⟩
      exact ⟨r1.trans h1, h2.trans r3⟩
  have R := doorLadderCuts_row F nodes (fun i i0 i1 => (rung i i0 i1).1) kind (subset_refl (growthNodes N S))
  have saves := doorLadderCuts_saves (k := k) o0 g0 N6 small (doorLadderCuts_last F)
  -- the two bounds
  have both : ∀ w, doorLadderCutsCost G N p q k o g 0 0 w / 2 ≤ doorLadderCutsLow G N p q o 0 w ∧ doorLadderCutsCost G N p q k o g 0 0 w / 2 ≤ ∑ i ∈ Finset.range N, doorLadderCutsTour G p q o i w - (11 / 5 * o + 2 * g) := fun w => by
    have h1 : doorLadderCutsCost G N p q k o g 0 0 w ≤ 2 * doorLadderCutsLow G N p q o 0 w + 0 := min_le_left _ _
    have h2 : doorLadderCutsCost G N p q k o g 0 0 w ≤ doorLadderCutsRound G N p q k o g 0 w := min_le_right _ _
    have h3 : doorLadderCutsRound G N p q k o g 0 w = 2 * ∑ i ∈ Finset.range N, doorLadderCutsTour G p q o i w - ∑ i ∈ Finset.range N, doorLadderCutsSave N k o g i := by
      unfold doorLadderCutsRound; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.range_eq_Ico]
    exact ⟨by linarith, by linarith⟩
  have run : ∀ {μ}, ClosedUse G (growthNodes N S) (p 0) (p N) μ → ClosedRun G lo N S p q H (fun _ => o) k H' μ := fun U => ⟨F, fun i hi' => by rw [nodes i hi']; simp, U⟩
  refine ⟨fun w => doorLadderCutsCost G N p q k o g 0 0 w / 2, fun B hB => ?_, ⟨mem 0 (Nat.zero_le _) _ (Or.inl rfl), mem N le_rfl _ (Or.inl rfl), fun w hw μ U ho => ?_, fun w hw μ U he J => ?_, fun w hw μ U he => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨W, w1, w2, w3⟩ := (doorLadderCuts_row F nodes (fun i i0 i1 => (rung i i0 i1).1) kind hB).trip o0 g0 go
    refine ⟨W, w1, w2, fun ν => (w3 ν).mono (fun w hw => ⟨lim w fun a b h => hw.1 a b ⟨h.1, hB h.2.1, hB h.2.2⟩, fun e he => hw.2 e ?_⟩) (fun v hv => ?_) fun w _ => by linarith⟩
    · obtain ⟨v, hv, he⟩ := he
      exact ⟨v, by simpa using hv, he⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨i, hi', h⟩ := closed_nodes.1 h1
      exact Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_Icc.2 ⟨Nat.zero_le _, hi'⟩, by rwa [nodes i hi'] at h⟩, by rwa [Finset.empty_union]⟩
  · refine (both w).1.trans (R.walk (run U) nodes o0 go (lim w hw) hN fun i hi' => ?_)
    rw [← Nat.not_even_iff_odd, (run U).parity hi', Nat.not_even_iff_odd]; exact ho
  · have h := R.closed (run U) nodes o0 g0 go (lim w hw) hN fun i hi' => ((run U).parity hi').2 he
    rw [DoorLadderCutsRow.no_loss (run U) J] at h
    linarith [(both w).2]
  · have h := R.closed (run U) nodes o0 g0 go (lim w hw) hN fun i hi' => ((run U).parity hi').2 he
    have h' := mul_le_mul_of_nonneg_left (DoorLadderCutsRow.loss (run U)) (by linarith : 0 ≤ 4 * o + 2 * g)
    linarith [(both w).2]
  · -- the size of the price
    have hw' := lim w hw
    have part : ∀ i ∈ Finset.range N, (if 0 < i then hi s(p i, q i) else 0) / 2 ≤ doorLadderCutsRung p q i w ∧ doorLadderCutsRung p q i w ≤ (if 0 < i then hi s(p i, q i) else 0) ∧ (if 0 < i then hi s(p i, q i) else 0) ≤ 28 / 25 * o := fun i hi' => by
      have iN := Finset.mem_range.1 hi'
      by_cases i0 : 0 < i
      · obtain ⟨a, r1, -, r2, r3⟩ := rung i i0 iN
        obtain ⟨h1, h2⟩ := hw _ _ ⟨a, mem i iN.le _ (Or.inl rfl), mem i iN.le _ (Or.inr rfl)⟩
        rw [ite_eq_left i0, doorLadderCuts_rung (Or.inl ⟨rfl, rfl⟩) a.ne w]
        exact ⟨by linarith, h2, r3⟩
      · obtain rfl : i = 0 := by omega
        rw [ite_eq_right i0, show doorLadderCutsRung p q 0 w = 0 from ite_eq_left F.first]
        exact ⟨by norm_num, le_rfl, by positivity⟩
    have cut := fun i (hi' : i ∈ Finset.range N) => R.least o0 go hw' (Finset.mem_range.1 hi')
    have a1 := Finset.sum_le_sum fun i hi' => (part i hi').1
    have a2 := Finset.sum_le_sum fun i hi' => (part i hi').2.1
    have a3 := Finset.sum_le_card_nsmul _ _ _ fun i hi' => (part i hi').2.2
    have b1 := Finset.card_nsmul_le_sum _ _ _ fun i hi' => (cut i hi').2.1
    have b2 := Finset.sum_le_card_nsmul _ _ _ fun i hi' => (cut i hi').2.2
    have t1 := Finset.card_nsmul_le_sum (Finset.range N) (fun i => doorLadderCutsTour G p q o i w) (2 * o) fun i hi' => by
      obtain ⟨c1, c2, -⟩ := cut i hi'
      have := (R.size o0 hw' (Finset.mem_range.1 hi').le).1
      exact le_min (by linarith [(c1 _ (Or.inl rfl)).1, (c1 _ (Or.inr rfl)).1]) (by linarith)
    have s1 : ∑ i ∈ Finset.range N, doorLadderCutsSave N k o g i ≤ N * (22 / 25 * o) + 28 / 25 * o := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [Finset.sum_range_succ', show doorLadderCutsSave (m + 1) k o g 0 = 2 * o from ite_eq_left rfl]
      have := Finset.sum_le_card_nsmul (Finset.range m) (fun i => doorLadderCutsSave (m + 1) k o g (i + 1)) (22 / 25 * o) fun i _ => doorLadderCuts_save_le g0 go (Nat.succ_pos i)
      rw [Finset.card_range, nsmul_eq_mul] at this
      push_cast; linarith
    rw [Finset.card_range, nsmul_eq_mul] at a3 b1 b2 t1
    rw [← Finset.sum_div] at a1
    have low : doorLadderCutsLow G N p q o 0 w = ∑ i ∈ Finset.range N, doorLadderCutsRung p q i w + ∑ i ∈ Finset.range N, doorLadderCutsLeast G p q o i w := by
      unfold doorLadderCutsLow; rw [Finset.sum_add_distrib, Finset.range_eq_Ico]
    have round : doorLadderCutsRound G N p q k o g 0 w = 2 * ∑ i ∈ Finset.range N, doorLadderCutsTour G p q o i w - ∑ i ∈ Finset.range N, doorLadderCutsSave N k o g i := by
      unfold doorLadderCutsRound; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.range_eq_Ico]
    have No := mul_le_mul_of_nonneg_right N6' o0.le
    have Ng := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) g0
    constructor
    · have : 2 * ((N * (2 * o + g) + ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0) / 3) ≤ doorLadderCutsCost G N p q k o g 0 0 w := by
        unfold doorLadderCutsCost
        rw [low, round]
        exact le_min (by linarith) (by linarith)
      linarith
    · have := (both w).1
      rw [low] at this
      linarith

/-- **A ladder of single links whose inner cuts are pairs, `into`, `out` or single, in any number and order, has a price**: the larger one of the prices in the two directions. -/
theorem doorLadderCuts_part (F : MissFrame G lo N S p q H (fun _ => o) k H') (N6 : 6 ≤ N) (nodes : ∀ i ≤ N, S i = {p i, q i}) (kind : ∀ i, 0 < i → i + 1 < N → DoorLadderCutsKind (k i))
    (rung : ∀ i, 0 < i → i < N → G.Adj (p i) (q i) ∧ 0 ≤ lo s(p i, q i) ∧ lo s(p i, q i) ≤ hi s(p i, q i) ∧ hi s(p i, q i) ≤ 2 * lo s(p i, q i) ∧ hi s(p i, q i) ≤ 28 / 25 * o)
    (g0 : 0 ≤ g) (small : 40 * N * g ≤ o) (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * o + g) :
    ∃ X τ, DoorLadderPart G lo hi (growthNodes N S) (p 0) (p N) (9 / 5 * o) X τ := by
  have o0 : 0 < o := F.pos 0 F.some
  obtain ⟨Y, a1, a2, a3⟩ := doorLadderCuts_half F N6 nodes kind rung g0 small high
  obtain ⟨Z, b1, b2, b3⟩ := doorLadderCuts_half (g := g) (hi := hi) (doorRuns_frame_rev F) N6 (fun i _ => by rw [nodes _ (Nat.sub_le _ _), Finset.pair_comm]) (fun i i0 i1 => doorLadderCuts_kind_rev (kind _ (by omega) (by omega)))
    (fun i i0 i1 => by
      obtain ⟨r1, r2, r3, r4, r5⟩ := rung (N - i) (by omega) (by omega)
      rw [Sym2.eq_swap (a := q (N - i))]
      exact ⟨r1.symm, r2, r3, r4, r5⟩) g0 small fun i hi' x y hx hy a => by
        rw [Sym2.eq_swap]
        rw [show N - i = N - 1 - i + 1 by omega] at hx
        rw [show N - (i + 1) = N - 1 - i by omega] at hy
        exact high _ (by omega) y x hy.symm hx.symm a.symm
  have e : ∑ i ∈ Finset.range N, (if 0 < i then hi s(q (N - i), p (N - i)) else 0) = ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0 := by
    rw [← doorGrowth_sum_rev N fun i => hi s(p i, q i)]
    exact Finset.sum_congr rfl fun i _ => by rw [Sym2.eq_swap]
  rw [firstLinks_nodes_rev] at b1 b2 b3
  simp only [Nat.sub_zero, Nat.sub_self, e] at b1 b2 b3
  rw [← F.last, ← F.first] at b1 b2
  refine ⟨fun w => max (Y w) (Z w), _, by positivity, doorGrowth_max a2 (doorGrowth_swap b2), fun B hB => (a1 B hB).mono fun w _ => le_max_left _ _, fun B hB => (b1 B hB).mono fun w _ => le_max_right _ _, ?_, fun w hw => ⟨(a3 w hw).1.trans (le_max_left _ _), max_le (a3 w hw).2 (b3 w hw).2⟩⟩
  have : 0 ≤ ∑ i ∈ Finset.range N, if 0 < i then hi s(p i, q i) else 0 := Finset.sum_nonneg fun i hi' => by
    split_ifs with i0
    · obtain ⟨-, r1, r2, -⟩ := rung i i0 (Finset.mem_range.1 hi')
      exact r1.trans r2
    · exact le_rfl
  positivity

end Price

/-! ## Boxes, trees and the strategy -/

section Priced

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H E : ℝ}

/-- **A part with a price** that saves at most `E`; beside cuts of weight `o ≥ H` it fits into a run at the root. -/
def DoorLadderCutsPriced (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H E : ℝ) : Prop :=
  ∃ X τ e, DoorLadderPart G lo hi S p q e X τ ∧ e ≤ E ∧ (e ≤ H ∨ ∀ o, H ≤ o → DoorNoFullCheap G lo hi S p q o)

theorem DoorLadderCutsPriced.flip (h : DoorLadderCutsPriced G lo hi S p q H E) : DoorLadderCutsPriced G lo hi S q p H E := by
  obtain ⟨X, τ, e, h1, h2, h3⟩ := h
  exact ⟨X, τ, e, h1.flip, h2, h3.imp_right fun c o ho => doorGrowth_cheap_flip (c o ho)⟩

/-- One node. -/
theorem doorLadderCuts_node (v : V) (hH : 0 ≤ H) (hE : 0 ≤ E) : DoorLadderCutsPriced G lo hi {v} v v H E :=
  (DoorLadderNest.old (Ord := fun _ _ => True) (.node v hH hE)).part

end Priced

section Boxes

variable {Ord : ℕ → (ℕ → MissKind) → Prop} {M : ℕ} {X : Fin M → GrowthBox} {o o₁ o' E' g : ℝ} {E : Fin M → ℝ}

/-- `f` maps the box `X` into a graph and keeps links and intervals. -/
def DoorLadderCutsCopy (X : GrowthBox) {V : Type} (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (f : X.V ↪ V) : Prop :=
  ∀ x y, (G.Adj (f x) (f y) ↔ X.G.Adj x y) ∧ (X.G.Adj x y → lo s(f x, f y) = X.lo s(x, y) ∧ hi s(f x, f y) = X.hi s(x, y))

/-- **Every copy of the box has a price.** -/
def DoorLadderCutsBox (X : GrowthBox) (o E : ℝ) : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (f : X.V ↪ V), DoorLadderCutsCopy X G lo hi f → DoorLadderCutsPriced G lo hi ((@Finset.univ X.V X.fin).map f) (f (X.port false)) (f (X.port true)) o E

/-- **Trees with growth at least `9/5` and ladders with any inner cuts but full ones and those with three links.**  `old`: a tree of `EstimatesDoorLadder`.  `ladder`: a ladder of `M ≥ 5` boxes that are single links (`link`); its inner cuts are pairs, `into`, `out` or single, in any number and order; the links of its cuts lie in `[o, 2 o + g]` with `40 (M + 1) g ≤ o`.
`row`: a row of any length whose savings fit; neighbours save at most `2 o` together. -/
inductive DoorLadderCutsTree (Ord : ℕ → (ℕ → MissKind) → Prop) : ℝ → ℝ → GrowthBox → Prop
  | old {o E : ℝ} {X : GrowthBox} (h : DoorLadderTree Ord o E X) : DoorLadderCutsTree Ord o E X
  | flip {o E : ℝ} {X : GrowthBox} (h : DoorLadderCutsTree Ord o E X) : DoorLadderCutsTree Ord o E (oneSidedFlip X)
  | ladder {M : ℕ} {X : Fin M → GrowthBox} {o₁ o o' g : ℝ} (M5 : 5 ≤ M) (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorPairsTree Ord o₁ (X j)) (link : ∀ j (v : (X j).V), v = (X j).port false ∨ v = (X j).port true)
      {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) (g0 : 0 ≤ g) (hg : ∀ e, 2 * (c e * o) ≤ 2 * o + g) (small : 40 * (M + 1) * g ≤ o) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ)
      (kind : ∀ i, 0 < i → i < M → DoorLadderCutsKind (κ i)) (ho : 9 / 5 * o ≤ o') : DoorLadderCutsTree Ord o' (9 / 5 * o) (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {E : Fin M → ℝ} {o₁ o o' E' : ℝ} (M1 : 1 ≤ M) (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorLadderCutsTree Ord o₁ (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind}
      (hκ : DoorPairsPattern Ord M κ) (near : ∀ i < M + 1, doorClosedAt E i + doorClosedAt E (i + 1) ≤ 2 * o) (cap : ∀ j, E j ≤ 6 / 5 * o) (fit : DoorGrowthSaves (M + 1) o (doorClosedAt E) E') (ho : 9 / 5 * o ≤ o') : DoorLadderCutsTree Ord o' E' (missBox X o c κ)

theorem DoorLadderCutsTree.pairs {X : GrowthBox} {E : ℝ} (h : DoorLadderCutsTree Ord o E X) : DoorPairsTree Ord o X := by
  induction h with
  | old h => exact h.pairs
  | flip _ ih => exact .flip ih
  | ladder _ _ h0 le h _ hc _ _ _ hκ _ ho => exact .row h0 (fun j => doorLadder_pairs_mono (h j) le) hc hκ ho
  | row _ _ h0 le _ hc hκ _ _ _ ho ih => exact .row h0 (fun j => doorLadder_pairs_mono (ih j) le) hc hκ ho

/-- **A box whose only nodes are its ports is a single link** of weight at most `10/9 β o`. -/
theorem doorLadderCuts_link {X : GrowthBox} (h : DoorPairsTree Ord o X) : (∀ v : X.V, v = X.port false ∨ v = X.port true) → X.G.Adj (X.port false) (X.port true) ∧ X.hi s(X.port false, X.port true) ≤ 10 / 9 * fullCutsBand * o := by
  induction h with
  | @flip o X _ ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun v => (h v).symm
    refine ⟨h1.symm, ?_⟩
    rw [Sym2.eq_swap] at h2; exact h2
  | @row M X o o' h0 h c hc κ hκ ho _ =>
    intro hv
    obtain rfl : M = 0 := by
      by_contra e
      have v := (X ⟨0, Nat.pos_of_ne_zero e⟩).port false
      rcases hv (Sum.inr ⟨⟨0, Nat.pos_of_ne_zero e⟩, v⟩) with e | e <;> cases e
    obtain ⟨S, K, -, -, -, -⟩ := doorPairs_box_layout (fun j => (h j).good.2.2) h0 hc hκ ho
    have k0 : κ 0 = .full := by
      rcases hκ.kind 0 le_rfl with h | h | h | h
      exacts [h, absurd h.2 (lt_irrefl _), absurd h.2 (by omega), absurd h.1 (by omega)]
    have cut := K.frame.cut 0 Nat.zero_lt_one
    rw [k0] at cut
    have a := cut _ _ (Or.inl rfl) (Or.inl rfl)
    have b := K.high 0 Nat.zero_lt_one _ _ (Or.inl rfl) (Or.inl rfl) a
    refine ⟨a, b.trans ?_⟩
    have : (0 : ℝ) < fullCutsBand := by unfold fullCutsBand; norm_num
    have := mul_le_mul_of_nonneg_left ho this.le
    linarith

/-- The parts of a copy of a row of boxes. -/
theorem doorLadderCuts_box_parts {c : Sym2 (GrowthSum X) → ℝ} {κ : ℕ → MissKind} {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {F : GrowthSum X ↪ V} (hF : DoorLadderCutsCopy (missBox X o c κ) G lo hi F) {j : Fin M} {f : (X j).V ↪ GrowthSum X}
    (f4 : ∀ x y, ((missBox X o c κ).G.Adj (f x) (f y) ↔ (X j).G.Adj x y) ∧ (missBox X o c κ).lo s(f x, f y) = (X j).lo s(x, y) ∧ (missBox X o c κ).hi s(f x, f y) = (X j).hi s(x, y)) : DoorLadderCutsCopy (X j) G lo hi (f.trans F) := fun x y => by
  obtain ⟨h1, h2⟩ := hF (f x) (f y)
  obtain ⟨h3, h4, h5⟩ := f4 x y
  exact ⟨h1.trans h3, fun a => ⟨(h2 (h3.2 a)).1.trans h4, (h2 (h3.2 a)).2.trans h5⟩⟩

/-- Part `i` of a copy of a row of boxes. -/
theorem doorLadderCuts_box_part (h : ∀ j, DoorLadderCutsBox (X j) o₁ (E j)) (h0 : 0 < o₁) {c : Sym2 (GrowthSum X) → ℝ} {κ : ℕ → MissKind} {S : ℕ → Finset (GrowthSum X)} (e0 : S 0 = {firstDoor X false 0}) (e1 : S (M + 1) = {firstDoor X false (M + 1)})
    (parts : ∀ j : Fin M, ∃ f : (X j).V ↪ GrowthSum X, S (j + 1) = (@Finset.univ _ (X j).fin).map f ∧ firstDoor X false (j + 1) = f ((X j).port false) ∧ firstDoor X true (j + 1) = f ((X j).port true) ∧
      ∀ x y, ((missBox X o c κ).G.Adj (f x) (f y) ↔ (X j).G.Adj x y) ∧ (missBox X o c κ).lo s(f x, f y) = (X j).lo s(x, y) ∧ (missBox X o c κ).hi s(f x, f y) = (X j).hi s(x, y))
    {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {F : GrowthSum X ↪ V} (hF : DoorLadderCutsCopy (missBox X o c κ) G lo hi F) {i : ℕ} (hi' : i ≤ M + 1) :
    DoorLadderCutsPriced G lo hi ((S i).map F) (F (firstDoor X false i)) (F (firstDoor X true i)) o₁ (doorClosedAt E i) := by
  rcases firstLinks_position hi' with rfl | rfl | ⟨j, rfl⟩
  · rw [e0, Finset.map_singleton]; exact doorLadderCuts_node _ h0.le (by simp [doorClosedAt])
  · rw [e1, Finset.map_singleton, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact doorLadderCuts_node _ h0.le (by simp [doorClosedAt])
  · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
    rw [f1, f2, f3, doorClosed_at, Finset.map_map]
    exact h j G lo hi (f.trans F) (doorLadderCuts_box_parts hF f4)

/-- Part `i` of a copy of a row of boxes, as nested rows of `EstimatesDoorPairs`. -/
theorem doorLadderCuts_box_nest (h : ∀ j, DoorPairsTree Ord o₁ (X j)) (h0 : 0 < o₁) {c : Sym2 (GrowthSum X) → ℝ} {κ : ℕ → MissKind} {S : ℕ → Finset (GrowthSum X)} (e0 : S 0 = {firstDoor X false 0}) (e1 : S (M + 1) = {firstDoor X false (M + 1)})
    (parts : ∀ j : Fin M, ∃ f : (X j).V ↪ GrowthSum X, S (j + 1) = (@Finset.univ _ (X j).fin).map f ∧ firstDoor X false (j + 1) = f ((X j).port false) ∧ firstDoor X true (j + 1) = f ((X j).port true) ∧
      ∀ x y, ((missBox X o c κ).G.Adj (f x) (f y) ↔ (X j).G.Adj x y) ∧ (missBox X o c κ).lo s(f x, f y) = (X j).lo s(x, y) ∧ (missBox X o c κ).hi s(f x, f y) = (X j).hi s(x, y))
    {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {F : GrowthSum X ↪ V} (hF : DoorLadderCutsCopy (missBox X o c κ) G lo hi F) {i : ℕ} (hi' : i ≤ M + 1) :
    DoorPairsNest Ord G lo hi ((S i).map F) (F (firstDoor X false i)) (F (firstDoor X true i)) o₁ := by
  rcases firstLinks_position hi' with rfl | rfl | ⟨j, rfl⟩
  · rw [e0, Finset.map_singleton]; exact .node _ h0.le
  · rw [e1, Finset.map_singleton, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ h0.le
  · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
    let fj := (X j).fin
    let dj := (X j).dec
    rw [f1, f2, f3, Finset.map_map]
    exact (h j).good.1.copy (f.trans F) fun x _ y _ => doorLadderCuts_box_parts hF f4 x y

/-- **Every tree has a price**, and so has every copy of it. -/
theorem DoorLadderCutsTree.box {X : GrowthBox} {E : ℝ} (h : DoorLadderCutsTree Ord o E X) : DoorLadderCutsBox X o E := by
  induction h with
  | @old o E X h =>
    intro V _ G lo hi f hf
    let _ : DecidableEq X.V := X.dec
    let _ : Fintype X.V := X.fin
    exact (DoorLadderNest.copy f h.box fun x _ y _ => hf x y).part
  | @flip o E X _ ih =>
    intro V _ G lo hi f hf
    exact (ih G lo hi f hf).flip
  | @ladder M X o₁ o o' g M5 h1 h0 le h link c hc g0 hg small κ hκ kind ho =>
    intro V _ G lo hi (F : GrowthSum X ↪ V) hF
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).good.2.2) h0 hc hκ ho
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have two : ∀ i ≤ M + 1, S i = {firstDoor X false i, firstDoor X true i} := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; simp [firstLinks_door_zero]
      · rw [e1]; simp [firstLinks_door_last]
      · obtain ⟨f, f1, f2, f3, -⟩ := parts j
        let fj := (X j).fin
        rw [f1, f2, f3]
        ext v
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨x, e⟩ => (link j x).imp (fun h => by rw [← e, h]) fun h => by rw [← e, h], fun h => h.elim (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩⟩
    have mem : ∀ i ≤ M + 1, firstDoor X false i ∈ S i ∧ firstDoor X true i ∈ S i := fun i hi => by rw [two i hi]; simp
    have two' : ∀ i ≤ M + 1, (S i).map F = {F (firstDoor X false i), F (firstDoor X true i)} := fun i hi => by rw [two i hi, Finset.map_insert, Finset.map_singleton]
    have Z := K.old.copy F (G' := G) (lo' := lo) (hi' := hi) mem fun x _ y _ => hF x y
    have port : ∀ i (x : V), (x = F (firstDoor X false i) ∨ x = F (firstDoor X true i)) → ∃ x', (x' = firstDoor X false i ∨ x' = firstDoor X true i) ∧ x = F x' := fun i x hx => hx.elim (fun e => ⟨_, Or.inl rfl, e⟩) fun e => ⟨_, Or.inr rfl, e⟩
    have rung : ∀ i, 0 < i → i < M + 1 → G.Adj (F (firstDoor X false i)) (F (firstDoor X true i)) ∧ 0 ≤ lo s(F (firstDoor X false i), F (firstDoor X true i)) ∧ lo s(F (firstDoor X false i), F (firstDoor X true i)) ≤ hi s(F (firstDoor X false i), F (firstDoor X true i)) ∧
        hi s(F (firstDoor X false i), F (firstDoor X true i)) ≤ 2 * lo s(F (firstDoor X false i), F (firstDoor X true i)) ∧ hi s(F (firstDoor X false i), F (firstDoor X true i)) ≤ 28 / 25 * o := fun i i0 i1 => by
      obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
      obtain ⟨f, -, f2, f3, f4⟩ := parts j
      obtain ⟨a, b⟩ := doorLadderCuts_link (h j) (link j)
      obtain ⟨r1, r2, r3⟩ := (h j).good.2.1 _ _ a
      obtain ⟨c1, c2⟩ := doorLadderCuts_box_parts hF f4 ((X j).port false) ((X j).port true)
      obtain ⟨c3, c4⟩ := c2 a
      rw [f2, f3]
      have b' : 10 / 9 * fullCutsBand * o₁ ≤ 28 / 25 * o := by unfold fullCutsBand; linarith
      refine ⟨c1.2 a, ?_⟩
      rw [show lo s(F (f ((X j).port false)), F (f ((X j).port true))) = _ from c3, show hi s(F (f ((X j).port false)), F (f ((X j).port true))) = _ from c4]
      exact ⟨r1.le, r2, r3, b.trans b'⟩
    have high : ∀ i < M + 1, ∀ x y, (x = F (firstDoor X false i) ∨ x = F (firstDoor X true i)) → (y = F (firstDoor X false (i + 1)) ∨ y = F (firstDoor X true (i + 1))) → G.Adj x y → hi s(x, y) ≤ 2 * o + g := fun i hi' x y hx hy a => by
      obtain ⟨x, hx', rfl⟩ := port i x hx
      obtain ⟨y, hy', rfl⟩ := port (i + 1) y hy
      obtain ⟨h1, h2⟩ := hF x y
      have px : growthPos x = i := by rcases hx' with rfl | rfl <;> exact (firstLinks_door_pos _ hi'.le).1
      have py : growthPos y = i + 1 := by rcases hy' with rfl | rfl <;> exact (firstLinks_door_pos _ hi').1
      exact ((h2 (h1.1 a)).2.trans (mixedGlue_out (fun j => (X j).hi) (fun e => 2 * (c e * o)) (by omega : growthPos x ≠ growthPos y))).trans_le (hg _)
    obtain ⟨Y, τ, P⟩ := doorLadderCuts_part (g := g) Z.frame (by omega) two' (fun i i0 i1 => kind i i0 (by omega)) rung g0 (by push_cast; exact small) high
    have u : (growthNodes (M + 1) fun i => (S i).map F) = (@Finset.univ _ (missBox X o c κ).fin).map F := by
      rw [← nodes]; exact (firstLinks_nodes_map F (M + 1) S).symm
    rw [u, firstLinks_door_zero, firstLinks_door_last] at P
    exact ⟨Y, τ, _, P, le_rfl, Or.inl ho⟩
  | @row M X E o₁ o o' E' M1 h1 h0 le h c hc κ hκ near cap fit ho ih =>
    intro V _ G lo hi (F : GrowthSum X ↪ V) hF
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ ho
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have mem : ∀ i ≤ M + 1, firstDoor X false i ∈ S i ∧ firstDoor X true i ∈ S i := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; simp [firstLinks_door_zero]
      · rw [e1]; simp [firstLinks_door_last]
      · obtain ⟨f, f1, f2, f3, -⟩ := parts j
        let fj := (X j).fin
        rw [f1, f2, f3]; simp
    have Z := K.old.copy F (G' := G) (lo' := lo) (hi' := hi) mem fun x _ y _ => hF x y
    have ex : ∀ i, ∃ Y t e', i ≤ M + 1 → DoorLadderPart G lo hi ((S i).map F) (F (firstDoor X false i)) (F (firstDoor X true i)) e' Y t ∧ e' ≤ doorClosedAt E i := fun i => by
      by_cases hi' : i ≤ M + 1
      · obtain ⟨Y, t, e', h1, h2, -⟩ := doorLadderCuts_box_part ih h1 e0 e1 parts hF hi'; exact ⟨Y, t, e', fun _ => ⟨h1, h2⟩⟩
      · exact ⟨fun _ => 0, 0, 0, fun h => absurd h hi'⟩
    choose Y t e' hP using ex
    obtain ⟨W, τ, P⟩ := doorLadder_row Z.frame Z.high (fun i hi' => (hP i hi').1) (fun i hi' => (hP i hi').2) near (fun i _ => by
      unfold doorClosedAt
      split_ifs
      · exact cap _
      · positivity) fit
    have u : (growthNodes (M + 1) fun i => (S i).map F) = (@Finset.univ _ (missBox X o c κ).fin).map F := by
      rw [← nodes]; exact (firstLinks_nodes_map F (M + 1) S).symm
    rw [u, firstLinks_door_zero, firstLinks_door_last] at P
    exact ⟨W, τ, _, P, le_rfl, Or.inl ((fit.long (by omega)).trans ho)⟩

/-- **Every copy of a row at the root has a plan with the ratio `fullCutsRatio`.** -/
theorem doorLadderCuts_root_plan (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorLadderCutsTree Ord o (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) {m : ℕ} (e : (missBox X o c κ).V ≃ Fin m)
    {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ (missBox X o c κ).G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = (missBox X o c κ).lo s(a, b) ∧ hi s(e a, e b) = (missBox X o c κ).hi s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e ((missBox X o c κ).port false)) (e ((missBox X o c κ).port true)) fullCutsRatio T := by
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ.kinds (le_refl (9 / 5 * o))
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
  have hF : DoorLadderCutsCopy (missBox X o c κ) G lo hi e.toEmbedding := fun x y => ⟨h1 x y, fun _ => h2 x y⟩
  have R := fun i (hi' : i ≤ M + 1) => doorLadderCuts_box_part (fun j => (h j).box) h0 e0 e1 parts hF hi'
  have nest : ∀ i ≤ M + 1, DoorPairsNest Ord G lo hi ((S i).map e.toEmbedding) (e (firstDoor X false i)) (e (firstDoor X true i)) o := fun i hi' => doorLadderCuts_box_nest (fun j => (h j).pairs) h0 e0 e1 parts hF hi'
  have mem : ∀ i ≤ M + 1, firstDoor X false i ∈ S i ∧ firstDoor X true i ∈ S i := fun i hi' =>
    ⟨(Finset.mem_map' e.toEmbedding).1 (nest i hi').mem.1, (Finset.mem_map' e.toEmbedding).1 (nest i hi').mem.2⟩
  have Z := K.old.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) mem fun x _ y _ => hF x y
  have hs : OneSidedMixSpan G lo hi := fun a b hab => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨a1, a2, a3⟩ := doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc a b ((h1 a b).1 hab)
    rw [(h2 a b).1, (h2 a b).2]
    exact ⟨a1, a2, by linarith⟩
  have M1 := hκ.some
  have leg := doorShort_row_leg (Q := DoorLadderFit G lo hi o) (fun h => h.flip) (fun h => h.1) (fun Y M0 h => doorLadder_run Y M0 h) hs ⟨Z.frame, Z.high, fun i i0 i1 e' => K.two i i0 i1 (e.injective e'), trivial⟩ (by omega) hκ.first hκ.final
    (fun i i0 i1 => hκ.inner i i0 (by omega)) (by simp only [e0]; exact Finset.map_singleton _ _) (by simp only [e1]; exact Finset.map_singleton _ _) (fun i hi' => (nest i hi').mem) fun i _ i2 => by
      obtain ⟨Z, τ, e, h1, -, h3⟩ := R i i2.le
      exact ⟨(nest i i2.le).good snd hs, Z, τ, e, h1, h3.imp_right fun h => h o le_rfl⟩
  have P := leg.plan
  have u : (growthNodes (M + 1) fun i => (S i).map e.toEmbedding) = Finset.univ := by
    refine (firstLinks_nodes_map (V := (missBox X o c κ).V) e.toEmbedding (M + 1) S).symm.trans ?_
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, iff_true]
    exact ⟨e.symm v, nodes.ge (@Finset.mem_univ _ fR _), e.apply_symm_apply v⟩
  rw [u, firstLinks_door_zero, firstLinks_door_last] at P
  exact P

/-- **Chains of two-door runs of every length `M ≥ 1`, at the root, over these trees.**  As `doorLadder_tree`, but the trees may contain ladders of any length with pairs, `into`, `out` and single cuts inside (`DoorLadderCutsTree`).
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorLadderCuts_tree (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorLadderCutsTree Ord o (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) :
    (∃ K : Known, FirstCopy (missBox X o c κ) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (missBox X o c κ) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  refine ⟨doorPairs_known_of (doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc) (fun h => by cases h) (fun e _ _ _ h1 h2 => ?_) (rowLengths_link _ _ _), fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorLadderCuts_root_plan snd h0 h hc hκ e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorLadderCuts_root_plan snd h0 h hc hκ e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Every ladder of `5` single links or more at growth `9/5` whose inner cuts are pairs, `into`, `out` or single is such a tree**, at any length if the factors `c` of the cuts are `1`, and up to `10^8` links with any factors up to `1 + 10^-10`.
The end cuts may be of any kind that `DoorPairsPattern` allows, and the links of the ladder may be as light as they like. -/
theorem doorLadderCuts_tree_links (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorPairsTree Ord o₁ (X j)) (link : ∀ j (v : (X j).V), v = (X j).port false ∨ v = (X j).port true)
    {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) (M5 : 5 ≤ M) (hM : (∀ e, c e = 1) ∨ M ≤ 10 ^ 8) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) (kind : ∀ i, 0 < i → i < M → DoorLadderCutsKind (κ i)) (ho : 9 / 5 * o ≤ o') :
    DoorLadderCutsTree Ord o' (9 / 5 * o) (missBox X o c κ) := by
  rcases hM with one | M8
  · exact .ladder (g := 0) M5 h1 h0 le h link hc le_rfl (fun e => by rw [one e]; linarith) (by rw [mul_zero]; exact h0.le) hκ kind ho
  · have M8 : (M : ℝ) ≤ 10 ^ 8 := by exact_mod_cast M8
    refine .ladder (g := 1 / 5000000000 * o) M5 h1 h0 le h link hc (by positivity) (fun e => ?_) ?_ hκ kind ho
    · have := mul_le_mul_of_nonneg_right (hc e).2 h0.le
      unfold fullCutsBand at this
      linarith
    · have := mul_le_mul_of_nonneg_right M8 h0.le
      linarith

/-- **A row over such trees is one** if at most `7` boxes save more than `o` and no two neighbours save more than `2 o` together.  If no box saves more than `o` nothing else is asked. -/
theorem doorLadderCuts_tree_row (M1 : 1 ≤ M) (h0 : 0 < o) (h : ∀ j, DoorLadderCutsTree Ord o (E j) (X j)) (hE : ∀ j, E j ≤ 10 / 9 * fullCutsBand * o) (J : Finset (Fin M)) (hJ : J.card ≤ 7) (hD : ∀ j ∉ J, E j ≤ o) (near : ∀ i < M + 1, doorClosedAt E i + doorClosedAt E (i + 1) ≤ 2 * o)
    {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) (ho : 9 / 5 * o ≤ o') : DoorLadderCutsTree Ord o' (9 / 5 * o) (missBox X o c κ) := by
  have fit := doorClosed_few h0 hE J hJ hD
  rw [show doorGrowthDrop (M + 1) o = 9 / 5 * o from ite_eq_right (by omega)] at fit
  exact .row M1 h0 h0 le_rfl h hc hκ near (fun j => (hE j).trans (mul_le_mul_of_nonneg_right (by unfold fullCutsBand; norm_num) h0.le)) fit ho

/-- **These trees occur**: a ladder of any number `m ≥ 5` of single links `[1, 2]` with cuts `[o, 2 o]`, `o ≥ 9/5`, full cuts at its ends, and inside any word of pairs and `into` cuts, or any word of pairs and `out` cuts.  It stands `n + 1` levels below a root run of `M ≥ 2` parts: the `n` levels between are rows of any lengths `m' i ≥ 1` with any cuts that `DoorPairsPattern` allows, at growth `9/5` or more. -/
theorem doorLadderCuts_exists {o : ℕ → ℝ} (g0 : 9 / 5 ≤ o 0) (g1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {m : ℕ} (m5 : 5 ≤ m) {κ₀ : ℕ → MissKind} (k0 : κ₀ 0 = .full) (k1 : κ₀ m = .full)
    (kind : (∀ i, 0 < i → i < m → κ₀ i = .pair ∨ κ₀ i = .into) ∨ ∀ i, 0 < i → i < m → κ₀ i = .pair ∨ κ₀ i = .out) {m' : ℕ → ℕ} (m1 : ∀ n, 1 ≤ m' n) {κ₁ : ℕ → ℕ → MissKind} (h₁ : ∀ n, DoorPairsPattern DoorNoFullOrder (m' n) (κ₁ n)) (hM : 2 ≤ M) (n : ℕ) :
    ∃ Y : ℕ → GrowthBox, Y 0 = missBox (fun _ : Fin m => oneSidedBase) (o 0) (fun _ => 1) κ₀ ∧ (∀ i, Y (i + 1) = missBox (fun _ : Fin (m' i) => Y i) (o (i + 1)) (fun _ => 1) (κ₁ i)) ∧ (∀ i, DoorLadderCutsTree DoorNoFullOrder (o (i + 1)) (9 / 5 * o i) (Y i)) ∧
    ∃ κ : ℕ → MissKind, DoorShortPattern M κ ∧ (∀ i, 0 < i → i < M → κ i = .pair) ∧
    ∃ K : Known, FirstCopy (missBox (fun _ : Fin M => Y n) (o (n + 1)) (fun _ => 1) κ) K ∧ K.vartheta = 2 ∧ ∀ I : Instance, I.known = K → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have snd := doorNoFull_sound
  have pos := rowLengths_pos g0 g1
  obtain ⟨z1, -, -⟩ := doorClosed_tree_few (Ord := DoorNoFullOrder) (M := 0) (X := fun j => j.elim0) (E := fun j => j.elim0) (o' := o 0) one_pos (fun j => j.elim0) (fun j => j.elim0) ∅ (by simp) (fun j => j.elim0) (c := fun _ => 1) (fun _ => rowLengths_one) (κ := fun _ => .full) ⟨fun _ _ => Or.inl rfl, snd.full _⟩ (by rw [mul_one]; exact g0)
  -- without `out` cuts, or without `into` cuts, no run has a door at both ends
  have pat₀ : DoorPairsPattern DoorNoFullOrder m κ₀ := by
    have val : ∀ i ≤ m, κ₀ i = .full ∨ 0 < i ∧ i < m := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact Or.inl k0
      rcases hi.eq_or_lt with rfl | i1
      exacts [Or.inl k1, Or.inr ⟨i0, i1⟩]
    rcases kind with kind | kind
    · have v : ∀ i ≤ m, κ₀ i ≠ .out ∧ κ₀ i ≠ .one := fun i hi => by
        rcases val i hi with h | ⟨i0, i1⟩
        · rw [h]; exact ⟨nofun, nofun⟩
        · rcases kind i i0 i1 with h | h <;> rw [h] <;> exact ⟨nofun, nofun⟩
      exact doorNoFull_pattern k0 k1 (Or.inl fun i hi => (v i hi).1) fun i j hj r => (r.2.1.elim (v j hj).2 (v j hj).1).elim
    · have v : ∀ i ≤ m, κ₀ i ≠ .into ∧ κ₀ i ≠ .one := fun i hi => by
        rcases val i hi with h | ⟨i0, i1⟩
        · rw [h]; exact ⟨nofun, nofun⟩
        · rcases kind i i0 i1 with h | h <;> rw [h] <;> exact ⟨nofun, nofun⟩
      exact doorNoFull_pattern k0 k1 (Or.inr fun i hi => (v i hi).1) fun i j hj r => (r.1.elim (v i (by have := r.2.2.1; omega)).2 (v i (by have := r.2.2.1; omega)).1).elim
  have kind₀ : ∀ i, 0 < i → i < m → DoorLadderCutsKind (κ₀ i) := fun i i0 i1 => by
    rcases kind with kind | kind
    exacts [(kind i i0 i1).imp_right Or.inl, (kind i i0 i1).imp_right fun h => Or.inr (Or.inl h)]
  let Y : ℕ → GrowthBox := fun n => Nat.rec (missBox (fun _ : Fin m => oneSidedBase) (o 0) (fun _ => 1) κ₀) (fun i Z => missBox (fun _ : Fin (m' i) => Z) (o (i + 1)) (fun _ => 1) (κ₁ i)) n
  have tree : ∀ n, DoorLadderCutsTree DoorNoFullOrder (o (n + 1)) (9 / 5 * o n) (Y n) := fun n => by
    induction n with
    | zero =>
      refine doorLadderCuts_tree_links (X := fun _ : Fin m => oneSidedBase) (pos 0) (pos 0) le_rfl (fun _ => z1.pairs) (fun _ v => ?_) (c := fun _ => 1) (fun _ => rowLengths_one) m5 (Or.inl fun _ => rfl) pat₀ kind₀ (g1 0)
      rcases v with (b | ⟨j, -⟩)
      · cases b
        exacts [Or.inl rfl, Or.inr rfl]
      · exact j.elim0
    | succ n ih =>
      have op := pos (n + 1)
      have b1 : o (n + 1) ≤ 10 / 9 * fullCutsBand * o (n + 1) := le_mul_of_one_le_left op.le (by unfold fullCutsBand; norm_num)
      have le : ∀ i, doorClosedAt (fun _ : Fin (m' n) => 9 / 5 * o n) i ≤ o (n + 1) := fun i => by
        unfold doorClosedAt
        split_ifs
        exacts [g1 n, op.le]
      exact doorLadderCuts_tree_row (X := fun _ : Fin (m' n) => Y n) (m1 _) op (fun _ => ih) (fun _ => (g1 n).trans b1) ∅ (by simp) (fun _ _ => g1 n) (fun i _ => by linarith [le i, le (i + 1)]) (c := fun _ => 1) (fun _ => rowLengths_one) (h₁ n) (g1 (n + 1))
  obtain ⟨κ, a0, a1, a2⟩ : ∃ κ : ℕ → MissKind, κ 0 = .into ∧ κ M = .out ∧ ∀ i, 0 < i → i < M → κ i = .pair :=
    ⟨fun i => if i = 0 then .into else if i = M then .out else .pair, by simp, by simp [show M ≠ 0 by omega], fun i i0 i1 => by simp [show i ≠ 0 by omega, show i ≠ M by omega]⟩
  have pat : DoorShortPattern M κ := ⟨by omega, a0, a1, fun i i0 i1 => Or.inl (Or.inr (Or.inl (a2 i i0 i1)))⟩
  obtain ⟨⟨K, K1, K2⟩, r⟩ := doorLadderCuts_tree (X := fun _ : Fin M => Y n) (E := fun _ => 9 / 5 * o n) snd (pos (n + 1)) (fun _ => tree n) (c := fun _ => 1) (fun _ => rowLengths_one) pat
  exact ⟨Y, rfl, fun _ => rfl, tree, κ, pat, a2, K, K1, K2, fun I hI => r I (hI ▸ K1)⟩

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorLadderCuts_no_family (snd : DoorPairsSound Ord) {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (M : ℕ) (X : Fin M → GrowthBox) (E : Fin M → ℝ) (o : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (κ : ℕ → MissKind),
    0 < o ∧ (∀ j, DoorLadderCutsTree Ord o (E j) (X j)) ∧ (∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) ∧ DoorShortPattern M κ ∧ FirstCopy (missBox X o c κ) I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨M, X, E, o, c, κ, h0, h1, h2, h3, h4⟩, h5⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h5.trans ((doorLadderCuts_tree snd h0 h1 h2 h3).2 I h4)

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorLadderCuts
