module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorBoth

@[expose] public section

/-!
# Online exploration, variant `estimates`: two-door runs with one full cut, at every length, and without a full cut, at `ϑ = 2`

Hub task #7675 (continues #7672, `EstimatesDoorBoth`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

A cut is *open* if it is full, a pair or has three links.  A *two-door run* (`DoorBothRun`) has two parts or more, open cuts between them, and a door at both ends; it has a single link of its own in front of it or behind it.
`EstimatesDoorBoth` asks for a full cut and at most `10^6 + 1000 f` cuts, `f` of them full.  `o` is the lower end of the cuts, `t = 2 (1 + 10^-10) o` the upper end, `M` the number of cuts of the run.

## Results

1. **Item (2) of the task, in full** (`doorNoFull_full`): a two-door run with **one** full cut and a single link behind it is a block with the reserve `6/10^5 o`, for **every** length, parts of any depth and any kinds of the other cuts.
2. **Item (1), for long runs** (`doorNoFull_block`): the same **without a full cut**, all cuts may be pairs, if `M ≥ 10^10`.  Parts of any depth.
3. **Item (1), at every length `M ≥ 1`, if one part is cheap** (`doorNoFull_cheap`): any kinds of cuts, if one of the parts `0, …, M - 1` has a round trip that costs little more than a walk (`DoorNoFullCheap`).  A single link is such a part (`doorNoFull_link_cheap`, `doorNoFull_links`).  This is a theorem on one run; it is not carried to rows and trees.
4. **Rows, trees and levels for 1 and 2** (`DoorNoFullOrder`, `doorNoFull_sound`, `doorNoFull_tree`, `doorNoFull_levels`): `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, a constant that does not depend on the length or the depth, at any growth `≥ 9/5`.  All trees of `EstimatesDoorBoth` are among them (`doorNoFull_tree_both`).
5. **The new rows exist, at every depth** (`doorNoFull_repeat`, `doorNoFull_exists`): any number of runs in a row between single links, each with one full cut and any number of pairs, or each with `10^10` pairs or more and nothing else.  They are no patterns of `EstimatesDoorBoth` if there is no full cut, or if the runs have more than `1001000` cuts.
6. **No family of these instances proves row E2 at `ϑ = 2`** (`doorNoFull_no_family`).

**Item (1) is not decided for all lengths.**  Open is a run of fewer than `10^10` cuts, none of them full, in which no part `0, …, M - 1` is known to be cheap.  The invariant `OneSidedMixInv` allows a part with `L` much larger than `o` and `κ = 0`; then the turn in this part costs more than a short run gains.
No box with such numbers is known to occur, and this is not a counterexample.

## Why it works

*Walks through a long run.*  In a long run the robot does not look for the cheapest link of each cut, but follows the port costs of `EstimatesThreeRow`, and gains `3/100 o` in each cut (`doorNoFull_through`, `doorNoFull_walks`).  From a full cut one link is left out first (`doorNoFullThin`), so that all cuts are pairs or have three links.
This needs parts that *fit*: a round trip costs at most `23/20 o` more than a walk online, and at least `3/10 o` more offline.  The others are charged (`doorNoFullLoss`).  The offline bound is `portTour` for the run with the second link of `EstimatesDoorBoth` and a node before the door (`doorNoFullTour`).

*Few or many parts that do not fit.*  If the charge is at most `M o / 400`, the gain pays it, and the run is a block (`doorNoFull_long`).  Otherwise the parts that do not fit gain more than their share of `2/10^5 o` (`doorNoFull_gain`), and the plain walks of `EstimatesDoorBoth` are enough.

*Turning without a full cut.*  If all cuts are pairs, the way of the robot is forced, and it has to make a round trip in one part `j` (`doorNoFull_home`, `doorNoFull_circle`).  This costs `u = L j + g j`.  Take the part with the least `u`: then `M u` is at most the sum of all `L i + g i`, so for `M ≥ 10^10` the gains of all parts pay `u`.
A part with `u ≤ 98/100 o` pays for itself, at every length.

*Round trips against closed tours.*  A walk through a part costs at most `β` times two closed tours there and `ρ = β o - 75/10^7 o` more (`EstimatesOneSidedMix.oneSidedMix_against_any` with this `ρ`; the older files have `9/8 o`).  So a cut may cost up to twice the dearer port, and the single link pays the cut behind the turn (`doorNoFull_round`).

All bounds are proved; no computation or search was used for this file.

## Status

"Fits", "Run", "Link" and "Pieces" are as in `EstimatesDoorBoth`: weights with `GrowthOk`; `DoorRunsCuts` with parts `MixedRun` and nodes in `B`; `DoorBothLink`; parts with `OneSidedMixPiece` and numbers with `OneSidedMixInv`.  "Good" is: parts `OneSidedMixGood`.  "Thin" is: the graph `doorNoFullThin`.

| Source | Lean | Status |
|---|---|---|
| (none) port costs of a row inside a longer one | `doorNoFull_shift` | PROVED (hypotheses: `κ₂ 0 ≥ 0`, `c` at most the first cost of the longer row, all costs of the shorter row at most those one cut later) |
| (none) a walk that gains `3/100 o` in each cut | `doorNoFull_through`, `doorNoFull_go` | PROVED (hypotheses: `DoorRunsCuts`, `0 < M`, a graph `T` with fewer links whose cuts are pairs or have three links, parts `MixedRun` in `T`, nodes in `B`; for the first `L i + g i ≤ 23/20 o` and `κ i ≥ 3/10 o` for the inner parts, `κ i ≥ 0`, and a plan for the end (`ThreeRowStop`); for the second the numbers `0`, `23/20 o` in all parts and a port of the last part) |
| (none) `portTour` against the least links | `doorNoFull_tour_le` | PROVED (hypotheses: `MissFrame`, ports in the parts, weights that fit, links `≤ t ≤ 201/100 o`, `9/5 o ≤ H'`, `κ i ≥ 0`, a link in each cut) |
| (none) the thinner graph | `doorNoFull_thin_adj`, `doorNoFull_kind`, `doorNoFull_thin_inside`, `doorNoFull_thin_cut`, `doorNoFull_thin_weight`, `doorNoFull_thin_links` | PROVED (hypotheses: none; an open cut; else link and indices in the run, for the last two also weights that fit) |
| (none) the run with the second link and a node before the door | `doorNoFull_mem`, `doorNoFull_layout`, `doorNoFull_ok`, `doorNoFull_num_sum`, `doorNoFull_bonus_sum` | PROVED (hypotheses: link; for the second also weights that fit) |
| (none) the offline bound of a long run | `doorNoFull_tour_walk`, `doorNoFull_tour_low`, `doorNoFull_tour_shift` | PROVED (hypotheses: link; weights that fit for the first two; for the first parts `ClosedPart`, `Z i ≤ Y i`, `Z i + 3/10 o ≤ Y i + κ i`, an odd use; for the third `Z i ≤ Z' i + a i`) |
| (none) port costs against this bound, in both directions | `doorNoFull_arrive`, `doorNoFull_return` | PROVED (hypotheses: link, weights that fit, `Zq i ≤ Z i`, or `Zq i ≤ Z (M - i)`, for `i < M`) |
| (none) the walks through a long run | `doorNoFull_walks` | PROVED (hypotheses: link, `0 < M`, nodes in `B`, parts `MixedRun`, `e i ≥ 0`, `L i ≤ 2 e i + 23/20 o`, `f` at least the cost named in the statement) |
| (none) a long run with few parts that do not fit | `doorNoFull_long` | PROVED (hypotheses: link, `M ≥ 10^6`, pieces, `κ (M + 1) = 0`, bonus of the full cuts `≤ M/20000`, charge `≤ M o/400`, round trips with an extra cost `≤ 100 M o`, `DoorBothRound`) |
| (none) what a part gains | `doorNoFull_gain`, `doorNoFull_gain_gap` | PROVED (hypotheses: `0 < o`, `OneSidedMixInv`) |
| (none) **item (2): one full cut, every length** | `doorNoFull_full` | PROVED (hypotheses: link, a full cut, good) |
| (none) home from both ports, with one turn in a part | `doorNoFull_turn`, `doorNoFull_home` | PROVED (hypotheses: run, open cuts, `i ≤ N`, a port of part `i`, or of part `N`) |
| (none) a round trip through pairs, with the turn in part `j` | `doorNoFull_out`, `doorNoFull_circle` | PROVED (hypotheses: for the first a plan through the part, two links that `K i` pays, and a way home behind them; for the second `DoorRunsWay`, all cuts pairs, `j ≤ N`, `W j` pays a round trip in part `j`, `K i` pays the other cuts (`DoorRunsPays`), `K j` any two links of cut `j`) |
| (none) walks over the single link; round trips of a run of pairs | `doorNoFull_light`, `doorNoFull_loops`, `doorNoFull_trips` | PROVED (hypotheses: link, parts `MixedRun`, nodes in `B`, `j ≤ M` for the first, else `j < M` and all cuts pairs; `f` at least the cost named in the statement; for the second payments as for `doorNoFull_circle`) |
| (none) payments against closed tours | `doorNoFull_cost_le`, `doorNoFull_pair_port`, `doorNoFull_pays` | PROVED (hypotheses: `0 < o`, both links in `[o, 201/100 o]`, `m` at least the least of them with the cap `9/5 o`; for the other two `DoorRunsCuts`, ports in the parts, nodes in `B`, pairs, weights that fit) |
| (none) round trips with a ratio, turn in part `j` | `doorNoFull_round` | PROVED (hypotheses: link, all cuts pairs, `j < M`, pieces, `L j + g j ≤ (∑ g i)/2 + 98/100 o`) |
| (none) the same for any open cuts; no bonus without a full cut | `doorNoFull_trips_any`, `doorNoFull_round_any`, `doorNoFull_bonus` | PROVED (hypotheses: as for `doorNoFull_trips` and `doorNoFull_round` without the condition on the kinds; for the first the sum of the bonuses is `0` and `L j + g j ≥ 0`; for the third no full cut) |
| (none) **item (1): any kinds, at least `10^10` cuts** | `doorNoFull_block` | PROVED (hypotheses: link, `M ≥ 10^10`, good) |
| (none) **item (1): any kinds, every length, one cheap part** | `doorNoFull_cheap` | PROVED (hypotheses: link, good, `j < M`, part `j` is `DoorNoFullCheap`) |
| (none) a single link is cheap; a run with such a part | `doorNoFull_link_cheap`, `doorNoFull_links` | PROVED (hypotheses: a link with its interval in `[o', 2 (1 + 10^-10) o']`, `o' > 0`, `9/5 o' ≤ o`; for the second also link, good, `j < M`, part `j` is this link) |
| (none) a full cut, or `10^10` cuts, is enough | `doorNoFull_fits`, `doorNoFull_sound` | PROVED (no hypothesis) |
| (none) `DoorBothOrder` implies `DoorNoFullOrder`; the trees | `doorNoFull_order`, `doorNoFull_tree_both` | PROVED (hypotheses: `DoorBothOrder`; `DoorPairsTree DoorBothOrder`) |
| (none) **trees, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorNoFull_tree` | PROVED (hypothesis: `DoorPairsTree DoorNoFullOrder`) |
| (none) **levels** | `doorNoFull_levels` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `DoorPairsLevels DoorNoFullOrder`) |
| (none) rows without `out` cuts, or without `into` cuts | `doorNoFull_pattern` | PROVED (hypotheses: first and last cut full; no `out`, or no `into`; each two-door run has a full cut or `10^10` cuts) |
| (none) runs of pairs between single links, and that they are new | `doorNoFull_repeat` | PROVED (hypotheses: the kind `z` of the first cut is open; a pattern if `z` is full or `m + 1 ≥ 10^10`; new if `z` is not full or `m + 1 > 1001000`) |
| (none) the rows occur at every depth | `doorNoFull_exists` | PROVED (hypotheses: growth as for the levels, `1 ≤ M`, a pattern with `DoorNoFullOrder`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorNoFull_no_family` | PROVED (hypothesis: every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) item (1) for fewer than `10^10` cuts, none full, no part known to be cheap | none | NOT STATED |
| (none) item (3): two-door runs that share a single link | none | NOT STATED |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Two-door runs with fewer than `10^10` cuts, none of them full (pairs and cuts with three links), if none of the parts `0, …, M - 1` is `DoorNoFullCheap`.  This includes runs with one or two such cuts and large parts.
* Rows, trees and levels for `doorNoFull_cheap`: `DoorNoFullOrder` does not look at the parts, so it asks for a full cut or `10^10` cuts also if a part is cheap.
* Two-door runs that would have to share a single link: a run from an `into` cut to a single link, followed by a run from this link to an `out` cut, and longer chains of this sort (item (3)).
* A two-door run from an inner `into` cut to an inner `out` cut, without a single link beside it (item (c) of #7672, not part of this task).
* Growth below `9/5` from one level to the next.
* Intervals of a cut outside `[o, 2 (1 + 10^-10) o]`, cuts of different weights in one row, and links other than those between the ports of neighbouring parts.
* `ϑ` other than `2`.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorNoFull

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

/-! ## Port costs in a longer row -/

section Shift

variable {κ z κ₂ z₂ : ℕ → ℝ} {W W₂ : ℕ → Bool → Bool → ℝ} {c : ℝ}

/-- **A row that is part of a longer one, one cut later**: its port costs are lower, by at least what the first cut of the longer row costs. -/
theorem doorNoFull_shift (h0 : 0 ≤ κ₂ 0) (hc : ∀ x y, c ≤ z₂ 0 + W₂ 0 x y) : ∀ n, (∀ i < n, κ i ≤ κ₂ (i + 1) ∧ z i ≤ z₂ (i + 1) ∧ ∀ x y, W i x y ≤ W₂ (i + 1) x y) →
    ∀ y, portCost κ z W n y + c ≤ portCost κ₂ z₂ W₂ (n + 1) y
  | 0, _, y => by
    have a := hc false y
    have b := hc true y
    simp only [portCost]
    refine port_le_next ?_ ?_ ?_ ?_ <;> linarith
  | n + 1, h, y => by
    have ih := doorNoFull_shift h0 hc n fun i hi => h i (by omega)
    obtain ⟨h1, h2, h3⟩ := h n (Nat.lt_succ_self n)
    have a := ih false
    have b := ih true
    have u := h3 false y
    have v := h3 true y
    rw [port_cost_next false, port_cost_next (W := W₂) false, Bool.not_false]
    generalize portCost κ z W n false = p at *
    generalize portCost κ z W n true = q at *
    have s : portNext (κ n) (z n) p q (W n false y) (W n true y) ≤ min q (p + κ n) + z n + W n false y := min_le_left _ _
    have s' : portNext (κ n) (z n) p q (W n false y) (W n true y) ≤ min p (q + κ n) + z n + W n true y := min_le_right _ _
    have := min_le_left q (p + κ n)
    have := min_le_right q (p + κ n)
    have := min_le_left p (q + κ n)
    have := min_le_right p (q + κ n)
    refine port_le_next ?_ ?_ ?_ ?_ <;> linarith

end Shift

/-! ## A walk through a long run, from one port to a target behind the last part -/

section Through

variable {V : Type} [DecidableEq V] {G T : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {A L g κ : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {e : V}

/-- **From the port `p 0` through a run whose cuts are pairs or have three links, to any target behind the last part**, in a graph `T` with fewer links between the parts: the robot gains `3/100 o` in each cut against the port costs. -/
theorem doorNoFull_through (X : DoorRunsCuts G lo hi M S p q o k) (M0 : 0 < M) (hT : ∀ x y, T.Adj x y → G.Adj x y) (cut : ∀ i < M, MissCut T p q i (k i)) (kind : ∀ i < M, k i = .pair ∨ k i = .three)
    (P : ∀ i < M, MixedRun T B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Z i)) (mem : ∀ i ≤ M, p i ∈ B ∧ q i ∈ B) (hκ : ∀ i < M, 0 ≤ κ i) (loop : ∀ i, 0 < i → i < M → L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i)
    (st : ThreeRowStop T B lo hi M S p q A g Z e) :
    GrowthPlan T B (GrowthOk T B lo hi) (p 0) e (growthNodes M S) fun w => 2 * (portArrive T p q κ Z o w M + Z M w) - portPaid M A g 0 - (3 / 100 * M - 6 / 25) * o := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have op : ∀ i < M, ThreeOpen (k i) := fun i hi => (kind i hi).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h)
  have R : ThreeRowCore T B lo hi M S p q A L g Z (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o) :=
    ⟨P, fun i hi a ha => by rcases ha with rfl | rfl; exacts [(mem i hi).1, (mem i hi).2], fun _ _ => o0, fun _ _ => ⟨by linarith, by linarith⟩, cut, fun i hi a ha => (closed_open_ends (cut i hi) (op i hi)).1 a ha,
      fun i hi x y hx hy h => ⟨X.low i hi x y hx hy (hT _ _ h), X.high i hi x y hx hy (hT _ _ h)⟩, fun _ _ => le_rfl⟩
  exact PortCore.through (κ := κ) ⟨R, t1, hκ, loop, fun i _ hi => kind i (by omega)⟩ st M0

end Through

/-! ## The offline bound of a long run with its single link -/

section Bound

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o t H' : ℝ} {k : ℕ → MissKind} {H κ : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ}

/-- **The bound `portTour` is not much larger than the least links.**  This is `fullCuts_core_walk_le` without plans: only the frame and the upper ends of the links are used. -/
theorem doorNoFull_tour_le (F : MissFrame G lo N S p q H (fun _ => o) k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w) (up : t ≤ 201 / 100 * o) (cap : 9 / 5 * o ≤ H')
    (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → w s(x, y) ≤ t) (kap : ∀ i ≤ N, 0 ≤ κ i) (link : ∀ i < N, ∃ x y, G.Adj (closedPort p q i x) (closedPort p q (i + 1) y)) :
    portTour G N p q H' o Z κ w ≤ missLow G N p q H' (fun _ => o) Z w + ∑ i ∈ Finset.range (N + 1), κ i + 21 / 100 * (N * o) := by
  have o0 : 0 < o := F.pos 0 F.some
  have low : ∀ i < N, ∀ {x y}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ w s(x, y) := fun i hi x y hx hy h => by
    refine (F.low i hi x y hx hy h).trans (hw x y ⟨h, growth_sub hi.le S ?_, growth_sub hi S ?_⟩).1
    · rcases hx with rfl | rfl; exacts [(hm i hi.le).1, (hm i hi.le).2]
    · rcases hy with rfl | rfl; exacts [(hm _ hi).1, (hm _ hi).2]
  have ex : ∀ i, ∃ x y, i < N → closedLink G p q (missCut G p q H' (fun _ => o) i w) w i x y ≤ missCut G p q H' (fun _ => o) i w + 21 / 100 * o := fun i => by
    by_cases hN : i < N
    · obtain ⟨-, h⟩ := miss_spec (ω := fun _ => o) o0 cap (fun hx hy hxy => low i hN hx hy hxy) (port_pair p q i false) (port_pair p q (i + 1) false)
      have lk : ∀ x y, PortLink G p q i x y → closedLink G p q (missCut G p q H' (fun _ => o) i w) w i x y = w s(closedPort p q i x, closedPort p q (i + 1) y) := fun x y h => missWeight_adj h
      rcases h with h | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
      · obtain ⟨x, y, h2⟩ := link i hN
        have : w s(closedPort p q i x, closedPort p q (i + 1) y) ≤ t := high i hN _ _ (port_pair p q i x).left (port_pair p q (i + 1) y).left h2
        exact ⟨x, y, fun _ => by rw [lk _ _ h2]; linarith⟩
      all_goals exact ⟨_, _, fun _ => by rw [lk _ _ h1, h]; linarith⟩
    · exact ⟨false, false, fun h => absurd h hN⟩
  choose x y hxy using ex
  let c : ℕ → ClosedCross := fun i => match i with | 0 => .one false false | i + 1 => .one (x i) (y i)
  have hc : ∀ i ≤ N, c i ∈ closedStates true := fun i _ => closed_mem.2 (by cases i <;> rfl)
  have key := closed_least_le (P := fun i => closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i)) (K := fun i => closedCut G p q true N (missCut G p q H' (fun _ => o) i w) w i) hc
  have pay : ∀ i ≤ N, ∀ σ σ', closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i) σ σ' ≤ Z i w + κ i := fun i hi' σ σ' => by
    have := kap i hi'
    unfold closedPay; split_ifs <;> linarith
  have s : closedSum (fun i => closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i)) (fun i => closedCut G p q true N (missCut G p q H' (fun _ => o) i w) w i) c N ≤
      ∑ i ∈ Finset.range N, ((Z i w + κ i) + (missCut G p q H' (fun _ => o) i w + 21 / 100 * o)) := Finset.sum_le_sum fun i hi' => by
    have := Finset.mem_range.1 hi'
    exact add_le_add (pay i this.le _ _) (hxy i this)
  have := pay N le_rfl (c N) .zero
  unfold portTour closedWalk closedRow missLow
  refine key.trans ((add_le_add s this).trans (le_of_eq ?_))
  simp only [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end Bound

section Long

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {κ : ℕ → ℝ} {Y Z Z' : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ}

/-- **The offline bound of a long run with its single link**: `portTour` for the run with the second link (`doorBothGraph`) and a node before the door (`doorRunsGraph`), less the link to this node. -/
noncomputable def doorNoFullTour (G : SimpleGraph V) (M : ℕ) (p q : ℕ → V) (o : ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  portTour (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (M + 1 + 1) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) o (doorRunsNum fun i _ => if i ≤ M then Z i w else 0) (portKap (M + 1 + 1) o)
    (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) - o

/-- The graph without one link of each full cut of the run. -/
def doorNoFullThin (G : SimpleGraph V) (M : ℕ) (q : ℕ → V) (k : ℕ → MissKind) : SimpleGraph V := G.deleteEdges {e | ∃ i < M, k i = .full ∧ e = s(q i, q (i + 1))}

omit [DecidableEq V] in
theorem doorNoFull_thin_adj {x y : V} : (doorNoFullThin G M q k).Adj x y ↔ G.Adj x y ∧ ¬ ∃ i < M, k i = .full ∧ s(x, y) = s(q i, q (i + 1)) := SimpleGraph.deleteEdges_adj

variable (X : DoorBothLink G lo hi M S p q o k)

include X

omit [DecidableEq V] in
/-- The ports, with the node behind the link. -/
theorem doorNoFull_mem : ∀ i ≤ M + 1, p i ∈ S i ∧ q i ∈ S i := fun i hi => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with c | rfl
  · exact X.mem i (by omega)
  · rw [← X.last, X.node]; exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩

/-- The run with the second link and a node before the door, for one weight. -/
theorem doorNoFull_layout (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) :
    DoorWalksLayout (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) (M + 1 + 1)
      (doorRunsParts S) (doorRunsPort p) (doorRunsPort q) o (doorRunsKind fun i => if i < M then k i else .full) :=
  doorPairs_layout (X.layout hw) (fun i _ => by split_ifs with c; exacts [X.opened i c, Or.inl rfl]) (Nat.succ_pos M) (doorNoFull_mem X)

omit [DecidableEq V] X in
theorem doorNoFull_ok {U : Finset (Option V)} {G' : SimpleGraph (Option V)} (w' : Sym2 (Option V) → ℝ) : GrowthOk G' U w' w' w' := fun _ _ _ => ⟨le_rfl, le_rfl⟩

/-- **Every offline walk costs at least `doorNoFullTour`**, if a round trip in a part costs `3/10 o` more than `Z`. -/
theorem doorNoFull_tour_walk (P : ∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Y i) (fun w => Y i w + max 0 (κ i)) (fun w => Y i w + κ i)) (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) (hZ : ∀ i ≤ M, Z i w ≤ Y i w ∧ Z i w + 3 / 10 * o ≤ Y i w + κ i)
    {μ : Sym2 V → ℕ} (U : ClosedUse G (growthNodes (M + 1) S) (p 0) (p (M + 1)) μ) (ho : Odd (closedDeg (growthNodes (M + 1) S) μ (p 0))) : doorNoFullTour G M p q o Z w ≤ closedCost (growthNodes (M + 1) S) μ w := by
  have o0 := X.pos
  obtain ⟨u1, u2⟩ := X.tour (w := w) U (2 * fullCutsBand * o)
  rw [← u2]
  have weak : ∀ {W : Type} [DecidableEq W] {G' : SimpleGraph W} {l h : Sym2 W → ℝ} {T : Finset W} {a b : W} {A C D A' C' D' : (Sym2 W → ℝ) → ℝ}, ClosedPart G' l h T a b A C D → (∀ v, A' v ≤ A v ∧ C' v ≤ C v ∧ D' v ≤ D v) → ClosedPart G' l h T a b A' C' D' :=
    fun Q h => ⟨Q.memp, Q.memq, fun v hv μ U o => (h v).1.trans (Q.walk v hv μ U o), fun v hv μ U e J => (h v).2.1.trans (Q.round v hv μ U e J), fun v hv μ U e => (h v).2.2.trans (Q.split v hv μ U e)⟩
  refine doorAlone_walk_ge (hi := doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) (doorAlone_frame (X.layout hw) (doorNoFull_mem X) le_rfl) (fun i hi' => ?_) (growth_sub (Nat.zero_le _) S (X.mem 0 (Nat.zero_le _)).1) (fun _ _ _ => ⟨le_rfl, le_rfl⟩) u1 ho
  cases i with
  | zero => exact weak (closed_node _) fun v => by simp [doorRunsNum, portKap]
  | succ i =>
    refine weak (doorRuns_part (o := o) (c := p 0) (X.parts hw P (2 * fullCutsBand * o) i (by omega))) fun v => ?_
    have k1 : portKap (M + 1 + 1) o (i + 1) ≤ 3 / 10 * o := by unfold portKap; split_ifs <;> linarith
    by_cases c : i ≤ M
    · obtain ⟨a, b⟩ := hZ i c
      have := le_max_right 0 (κ i)
      simp only [doorRunsNum, ite_eq_left c]
      refine ⟨a, ?_, ?_⟩ <;> linarith
    · obtain rfl : i = M + 1 := by omega
      simp [doorRunsNum, portKap]

omit [DecidableEq V] X in
theorem doorNoFull_num_sum (f : ℕ → (Sym2 V → ℝ) → ℝ) (v : Sym2 V → ℝ) : ∑ i ∈ Finset.range (M + 1 + 1 + 1), doorRunsNum (fun i _ => if i ≤ M then f i w else 0) i (doorRunsUp o v) = ∑ i ∈ Finset.range (M + 1), f i w := by
  rw [doorAlone_num_up, Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left (by have := Finset.mem_range.1 hi; omega)

/-- **The bound against the least links**, from below and from above. -/
theorem doorNoFull_tour_low (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) :
    doorBothLow G M p q o Z w ≤ doorNoFullTour G M p q o Z w ∧ doorNoFullTour G M p q o Z w ≤ doorBothLow G M p q o Z w + 51 / 100 * (M * o + 2 * o) + 2 * o := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have K := doorNoFull_layout X hw
  have F := K.frame
  have hm := doorAlone_ports (doorNoFull_mem X)
  have ok : GrowthOk (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (growthNodes (M + 1 + 1) (doorRunsParts S)) (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) := doorNoFull_ok _
  have u0 : ∀ i, 0 ≤ portKap (M + 1 + 1) o i ∧ portKap (M + 1 + 1) o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
  have a := (closed_ge_low (Z := doorRunsNum fun i _ => if i ≤ M then Z i w else 0) (X := doorRunsNum fun i _ => if i ≤ M then Z i w else 0) (C := fun i v => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) i v + portKap (M + 1 + 1) o i)
    (D := fun i v => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) i v + portKap (M + 1 + 1) o i) F hm ok fun i _ => ⟨le_rfl, by linarith [(u0 i).1], by linarith [(u0 i).1]⟩).1
  have b := doorNoFull_tour_le (κ := portKap (M + 1 + 1) o) (Z := doorRunsNum fun i _ => if i ≤ M then Z i w else 0) F hm ok t1 le_rfl K.high (fun i _ => (u0 i).1) fun i hi => by
    have c := F.cut i hi
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [K.door] at c
      obtain ⟨b, b', c1, c2⟩ := c
      obtain ⟨y, hy, -⟩ := closed_port c1.left
      exact ⟨false, y, by rw [hy]; exact (c2 _ (Or.inl rfl)).1⟩
    · obtain ⟨b, hb, h⟩ := (closed_open_ends c (K.opened i i0 hi)).1 _ (Or.inl rfl)
      obtain ⟨y, hy, -⟩ := closed_port hb
      exact ⟨false, y, by rw [hy]; exact h⟩
  have c0 := closed_miss_ge F hm ok (Nat.succ_pos (M + 1))
  have c1 : missCut (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) 0 (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) ≤ 9 / 5 * o := (min_le_right _ _).trans (min_le_left _ _)
  have c2 : missCut (doorBothGraph G (p M) (p (M + 1))) p q (9 / 5 * o) (fun _ => o) M (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) ≤ 9 / 5 * o := (min_le_right _ _).trans (min_le_left _ _)
  have c3 := doorBoth_low_le X (Z := Z) w
  have x0 : o ≤ min (w s(q M, p (M + 1))) (9 / 5 * o) := le_min (X.bound hw le_rfl (Or.inr rfl) (Or.inl rfl) X.link).1 (by linarith)
  have sumκ : ∑ i ∈ Finset.range (M + 1 + 1 + 1), portKap (M + 1 + 1) o i ≤ 3 / 10 * (M * o + 2 * o) := by
    rw [Finset.sum_range_succ', show portKap (M + 1 + 1) o 0 = 0 by simp [portKap], add_zero]
    have := Finset.sum_le_card_nsmul (Finset.range (M + 1 + 1)) (fun i => portKap (M + 1 + 1) o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
    rw [Finset.card_range, nsmul_eq_mul] at this
    push_cast at this; linarith
  have e : missLow (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (M + 1 + 1) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) (doorRunsNum fun i _ => if i ≤ M then Z i w else 0) (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) =
      missLow (doorBothGraph G (p M) (p (M + 1))) (M + 1) p q (9 / 5 * o) (fun _ => o) (fun i _ => if i ≤ M then Z i w else 0) (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) +
        missCut (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) 0 (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) := by
    unfold missLow
    rw [doorAlone_num_up, Finset.sum_range_succ' (fun i => missCut _ _ _ _ _ i _)]
    simp only [doorAlone_cut_up]; ring
  have e2 : missLow (doorBothGraph G (p M) (p (M + 1))) (M + 1) p q (9 / 5 * o) (fun _ => o) (fun i _ => if i ≤ M then Z i w else 0) (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) =
      missLow G M p q (9 / 5 * o) (fun _ => o) Z w + missCut (doorBothGraph G (p M) (p (M + 1))) p q (9 / 5 * o) (fun _ => o) M (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w) := by
    have e1 : ∑ i ∈ Finset.range (M + 1), (if i ≤ M then Z i w else 0) = ∑ i ∈ Finset.range (M + 1), Z i w := Finset.sum_congr rfl fun i hi => ite_eq_left (by have := Finset.mem_range.1 hi; omega)
    have e2 := Finset.sum_congr rfl fun i (hi' : i ∈ Finset.range M) => X.miss (w := w) (Finset.mem_range.1 hi') (2 * fullCutsBand * o)
    unfold missLow
    rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ (fun j => missCut (doorBothGraph G (p M) (p (M + 1))) p q (9 / 5 * o) (fun _ => o) j (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) M, e1, e2]
    simp only [ite_eq_right (by omega : ¬ M + 1 ≤ M)]; ring
  rw [e] at a b
  unfold doorNoFullTour portTour at *
  constructor
  · linarith
  · rw [e2] at b
    push_cast at b
    unfold doorBothLow
    linarith

omit X in
/-- If the parts cost less, the bound falls by at most as much. -/
theorem doorNoFull_tour_shift {a : ℕ → ℝ} (h : ∀ i ≤ M, Z i w ≤ Z' i w + a i) : doorNoFullTour G M p q o Z w ≤ doorNoFullTour G M p q o Z' w + ∑ i ∈ Finset.range (M + 1), a i := by
  have key := rowLengths_shift (G := doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (p := doorRunsPort p) (q := doorRunsPort q) (H' := 9 / 5 * o) (ω := fun _ => o) (w := doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w))
    (X := doorRunsNum fun i _ => if i ≤ M then Z i w else 0) (C := fun i v => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) i v + portKap (M + 1 + 1) o i) (D := fun i v => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) i v + portKap (M + 1 + 1) o i)
    (X' := doorRunsNum fun i _ => if i ≤ M then Z' i w else 0) (C' := fun i v => doorRunsNum (fun i _ => if i ≤ M then Z' i w else 0) i v + portKap (M + 1 + 1) o i) (D' := fun i v => doorRunsNum (fun i _ => if i ≤ M then Z' i w else 0) i v + portKap (M + 1 + 1) o i)
    (a := fun i => doorRunsNum (fun i _ => if i ≤ M then a i else 0) i (doorRunsUp o w)) (N := M + 1 + 1) fun i _ => by
      have : doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) i (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) ≤ doorRunsNum (fun i _ => if i ≤ M then Z' i w else 0) i (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) + doorRunsNum (fun i _ => if i ≤ M then a i else 0) i (doorRunsUp o w) := by
        cases i with
        | zero => simp [doorRunsNum]
        | succ i =>
          simp only [doorRunsNum]
          split_ifs with c
          exacts [h i c, by linarith]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [doorNoFull_num_sum (w := w) (fun i _ => a i) w] at key
  unfold doorNoFullTour portTour
  linarith

end Long

section Compare

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {Z Zq : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ}

variable (X : DoorBothLink G lo hi M S p q o k)

include X

/-- The links of the thinner graph weigh at most what the bound counts for them. -/
theorem doorNoFull_thin_weight (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) {i : ℕ} (hN : i < M) {a b : V} (ha : a = p i ∨ a = q i) (hb : b = p (i + 1) ∨ b = q (i + 1)) :
    missWeight (doorNoFullThin G M q k) (4 * o) w s(a, b) ≤ missWeight (fullCutsThin (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (M + 1 + 1) (doorRunsPort q) (doorRunsKind fun i => if i < M then k i else .full)) (4 * o)
      (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) s(some a, some b) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have ne : s(a, b) ≠ s(p M, p (M + 1)) := X.ne hN.le hN (by rcases ha with rfl | rfl; exacts [(X.mem i hN.le).1, (X.mem i hN.le).2]) (by rcases hb with rfl | rfl; exacts [(X.mem _ hN).1, (X.mem _ hN).2])
  by_cases h : (fullCutsThin (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (M + 1 + 1) (doorRunsPort q) (doorRunsKind fun i => if i < M then k i else .full)).Adj (some a) (some b)
  · obtain ⟨h1, h2⟩ := fullCuts_thin_adj.1 h
    have g := (doorBoth_old ne).1 (doorRuns_adj.1 h1)
    have l : (doorNoFullThin G M q k).Adj a b := doorNoFull_thin_adj.2 ⟨g, fun ⟨j, hj, kj, e⟩ => h2 ⟨j + 1, Nat.succ_pos j, by omega, by simp only [doorRunsKind, ite_eq_left hj]; exact kj, by
      have := congrArg (Sym2.map some) e
      simpa [doorRunsPort] using this⟩⟩
    rw [missWeight_adj h, missWeight_adj l, doorRuns_up_some, doorBoth_weight_old ne]
  · rw [missWeight_not h]
    by_cases l : (doorNoFullThin G M q k).Adj a b
    · rw [missWeight_adj l]
      linarith [(X.bound hw hN.le ha hb (doorNoFull_thin_adj.1 l).1).2]
    · rw [missWeight_not l]

/-- What the comparison needs of the thinner graph with both new links: links at every port, and lower ends. -/
theorem doorNoFull_thin_links (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) {i : ℕ} (hN : i < M + 1 + 1) :
    (∀ x y, o ≤ portWeight (fullCutsThin (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (M + 1 + 1) (doorRunsPort q) (doorRunsKind fun i => if i < M then k i else .full)) (doorRunsPort p) (doorRunsPort q) o
      (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) i x y ∧ portWeight (fullCutsThin (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (M + 1 + 1) (doorRunsPort q) (doorRunsKind fun i => if i < M then k i else .full)) (doorRunsPort p) (doorRunsPort q) o
      (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) i x y ≤ 4 * o) ∧
    (0 < i → (∀ x, ∃ y, portWeight (fullCutsThin (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (M + 1 + 1) (doorRunsPort q) (doorRunsKind fun i => if i < M then k i else .full)) (doorRunsPort p) (doorRunsPort q) o
      (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) i x y ≤ 2 * fullCutsBand * o) ∧ ∀ y, ∃ x, portWeight (fullCutsThin (doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)) (M + 1 + 1) (doorRunsPort q) (doorRunsKind fun i => if i < M then k i else .full)) (doorRunsPort p) (doorRunsPort q) o
      (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)) i x y ≤ 2 * fullCutsBand * o) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have K := doorNoFull_layout X hw
  have F := K.frame
  have hm := doorAlone_ports (doorNoFull_mem X)
  set G₂ := doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)
  set k₂ := doorRunsKind fun i => if i < M then k i else .full
  set w₂ := doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)
  set T := fullCutsThin G₂ (M + 1 + 1) (doorRunsPort q) k₂ with hT
  have two : ∀ i, 0 < i → i < M + 1 + 1 → doorRunsPort p i ≠ doorRunsPort q i := fun i i0 hi => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0.ne'
    exact fun e => X.two n (by omega) (Option.some_injective _ e)
  have wt : ∀ x y, PortLink T (doorRunsPort p) (doorRunsPort q) i x y → o ≤ portWeight T (doorRunsPort p) (doorRunsPort q) o w₂ i x y ∧ portWeight T (doorRunsPort p) (doorRunsPort q) o w₂ i x y ≤ 2 * fullCutsBand * o := fun x y l => by
    have g := (fullCuts_thin_adj.1 l).1
    have e : portWeight T (doorRunsPort p) (doorRunsPort q) o w₂ i x y = w₂ s(closedPort (doorRunsPort p) (doorRunsPort q) i x, closedPort (doorRunsPort p) (doorRunsPort q) (i + 1) y) := missWeight_adj l
    rw [e]
    exact ⟨K.low i hN _ _ (port_pair _ _ i x).left (port_pair _ _ (i + 1) y).left g, K.high i hN _ _ (port_pair _ _ i x).left (port_pair _ _ (i + 1) y).left g⟩
  refine ⟨fun x y => ?_, fun i0 => ?_⟩
  · by_cases l : PortLink T (doorRunsPort p) (doorRunsPort q) i x y
    · obtain ⟨a, b⟩ := wt x y l
      exact ⟨a, by linarith⟩
    · rw [port_weight_not l]; constructor <;> linarith
  · have op : ThreeOpen (fullCutsKind (M + 1 + 1) k₂ i) := by
      by_cases c : 0 < i ∧ i + 1 < M + 1 + 1 ∧ k₂ i = .full
      · rw [fullCuts_kind_full c.2.2 ⟨c.1, c.2.1⟩]; exact Or.inr (Or.inr rfl)
      · rw [fullCuts_kind_same c]; exact K.opened i i0 hN
    obtain ⟨c1, c2⟩ := closed_open_ends (fullCuts_thin_cut F hm two hN) op
    refine ⟨fun x => ?_, fun y => ?_⟩
    · obtain ⟨v, hv, l⟩ := c1 _ (port_pair _ _ i x).left
      obtain ⟨y, rfl, -⟩ := closed_port hv
      exact ⟨y, (wt x y l).2⟩
    · obtain ⟨v, hv, l⟩ := c2 _ (port_pair _ _ (i + 1) y).left
      obtain ⟨x, rfl, -⟩ := closed_port hv
      exact ⟨x, (wt x y l).2⟩

omit [DecidableEq V] X in
theorem doorNoFull_bonus_sum : ∑ i ∈ Finset.range (M + 1 + 1), fullCutsBonus (doorRunsKind (fun i => if i < M then k i else .full) i) = ∑ i ∈ Finset.range M, fullCutsBonus (k i) + 1 / 20 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => show fullCutsBonus (doorRunsKind (fun i => if i < M then k i else .full) (i + 1)) = fullCutsBonus (k i) by simp only [doorRunsKind, ite_eq_left (Finset.mem_range.1 hi)]]
  simp [doorRunsKind, fullCutsBonus]

/-- **The port costs of the run against the offline bound**, from the first part to the last and back. -/
theorem doorNoFull_arrive (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) (hz : ∀ i < M, Zq i w ≤ Z i w) :
    portArrive (doorNoFullThin G M q k) p q (fun _ => 3 / 10 * o) Zq o w M + Z M w ≤ doorNoFullTour G M p q o Z w + 40 * o * (∑ i ∈ Finset.range M, fullCutsBonus (k i) + 1 / 20) + o := by
  have o0 := X.pos
  have K := doorNoFull_layout X hw
  have hm := doorAlone_ports (doorNoFull_mem X)
  have link := fun {i} (hi : i < M + 1 + 1) => doorNoFull_thin_links X hw hi
  have weight := fun {i} (hi : i < M) (x y : Bool) => doorNoFull_thin_weight X hw hi (port_pair p q i x).left (port_pair p q (i + 1) y).left
  have u0 : ∀ i, 0 ≤ portKap (M + 1 + 1) o i ∧ portKap (M + 1 + 1) o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
  have key := doorWalks_arrive_le K (Y := doorRunsNum fun i _ => if i ≤ M then Z i w else 0) (κ' := portKap (M + 1 + 1) o) hm (doorNoFull_ok (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w))) (fun i _ => (u0 i).1) (fun i _ => by linarith [(u0 i).2])
    (fun i i0 hi => ((link hi).2 i0).2) fun x y => ((link (Nat.succ_pos _)).1 x y).2
  rw [doorNoFull_bonus_sum] at key
  unfold doorNoFullTour
  set G₂ := doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)
  set k₂ := doorRunsKind fun i => if i < M then k i else .full
  set w₂ := doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)
  have cp : ∀ i x, closedPort (doorRunsPort p) (doorRunsPort q) (i + 1) x = some (closedPort p q i x) := fun i x => by cases x <;> rfl
  have a := fun y => doorNoFull_shift (κ := fun _ => 3 / 10 * o) (z := fun j => Zq j w) (W := portWeight (doorNoFullThin G M q k) p q o w) (κ₂ := portKap (M + 1 + 1) o) (z₂ := fun j => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) j w₂)
    (W₂ := portWeight (fullCutsThin G₂ (M + 1 + 1) (doorRunsPort q) k₂) (doorRunsPort p) (doorRunsPort q) o w₂) (c := o) (u0 0).1 (fun x y => by simp only [doorRunsNum, zero_add]; exact ((link (Nat.succ_pos _)).1 x y).1) M (fun i hi => ⟨by
      unfold portKap; rw [ite_eq_left ⟨Nat.succ_pos i, by omega⟩], by simp only [doorRunsNum, ite_eq_left hi.le]; exact hz i hi, fun x y => by
      unfold portWeight; rw [cp, cp]; exact weight hi x y⟩) y
  have b : portArrive (doorNoFullThin G M q k) p q (fun _ => 3 / 10 * o) Zq o w M + o ≤ portMin (portKap (M + 1 + 1) o) (fun j => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) j w₂) (portWeight (fullCutsThin G₂ (M + 1 + 1) (doorRunsPort q) k₂) (doorRunsPort p) (doorRunsPort q) o w₂) (M + 1) :=
    port_le_min false ((add_le_add_left (port_min_le false) o).trans (a false)) ((add_le_add_left (port_min_le true) o).trans (a true))
  have c := port_min_ge (κ := portKap (M + 1 + 1) o) (z := fun j => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) j w₂) (W := portWeight (fullCutsThin G₂ (M + 1 + 1) (doorRunsPort q) k₂) (doorRunsPort p) (doorRunsPort q) o w₂) (n := M + 1)
    (l := portArrive (doorNoFullThin G M q k) p q (fun _ => 3 / 10 * o) Zq o w M + o + Z M w + o) (u0 _).1 fun x y => by
      have := ((link (Nat.lt_succ_self (M + 1))).1 x y).1
      have e : doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) (M + 1) w₂ = Z M w := by simp [doorRunsNum]
      rw [e]; linarith
  have d : doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) (M + 1 + 1) w₂ = 0 := by simp [doorRunsNum]
  rw [d] at key
  unfold portArrive at key c ⊢
  linarith

/-- The same from the last part to the first. -/
theorem doorNoFull_return (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) (hz : ∀ i < M, Zq i w ≤ Z (M - i) w) :
    portArrive (doorNoFullThin G M q k) (fun j => q (M - j)) (fun j => p (M - j)) (fun _ => 3 / 10 * o) Zq o w M + Z 0 w + o ≤ doorNoFullTour G M p q o Z w + 40 * o * (∑ i ∈ Finset.range M, fullCutsBonus (k i) + 1 / 20) := by
  have o0 := X.pos
  have K := doorNoFull_layout X hw
  have hm := doorAlone_ports (doorNoFull_mem X)
  have link := fun {i} (hi : i < M + 1 + 1) => doorNoFull_thin_links X hw hi
  have u0 : ∀ i, 0 ≤ portKap (M + 1 + 1) o i ∧ portKap (M + 1 + 1) o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
  have key := doorWalks_return_le K (Y := doorRunsNum fun i _ => if i ≤ M then Z i w else 0) (z := fun i => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) (M + 1 + 1 - i)) (κ' := portKap (M + 1 + 1) o) rfl hm
    (doorNoFull_ok (doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w))) (fun i _ => (u0 i).1) (fun i _ => by linarith [(u0 i).2]) (fun _ _ => rfl) (fun i i0 hi => ((link hi).2 i0).1)
  rw [doorNoFull_bonus_sum] at key
  unfold doorNoFullTour
  set G₂ := doorRunsGraph (doorBothGraph G (p M) (p (M + 1))) (p 0)
  set k₂ := doorRunsKind fun i => if i < M then k i else .full
  set w₂ := doorRunsUp o (doorBothWeight (p M) (p (M + 1)) (2 * fullCutsBand * o) w)
  have sh : ∀ i ≤ M, M + 1 + 1 - (i + 1) = M - i + 1 := fun i hi => by omega
  have cp : ∀ i ≤ M, ∀ x, closedPort (fun j => doorRunsPort q (M + 1 + 1 - j)) (fun j => doorRunsPort p (M + 1 + 1 - j)) (i + 1) x = some (closedPort (fun j => q (M - j)) (fun j => p (M - j)) i x) := fun i hi x => by
    unfold closedPort; beta_reduce; rw [sh i hi]; cases x <;> rfl
  have a := fun y => doorNoFull_shift (κ := fun _ => 3 / 10 * o) (z := fun j => Zq j w) (W := portWeight (doorNoFullThin G M q k) (fun j => q (M - j)) (fun j => p (M - j)) o w) (κ₂ := fun j => portKap (M + 1 + 1) o (M + 1 + 1 - j)) (z₂ := fun j => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) (M + 1 + 1 - j) w₂)
    (W₂ := portWeight (fullCutsThin G₂ (M + 1 + 1) (doorRunsPort q) k₂) (fun j => doorRunsPort q (M + 1 + 1 - j)) (fun j => doorRunsPort p (M + 1 + 1 - j)) o w₂) (c := o) (u0 _).1 (fun x y => by
      rw [port_weight_rev (Nat.succ_pos _)]
      have := ((link (by omega : M + 1 + 1 - 1 - 0 < M + 1 + 1)).1 (!y) (!x)).1
      have z0 : doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) (M + 1 + 1 - 0) w₂ = 0 := by simp [doorRunsNum]
      rw [z0]; linarith) M (fun i hi => ⟨by
      unfold portKap; rw [ite_eq_left ⟨by omega, by omega⟩], by rw [sh i hi.le]; simp only [doorRunsNum, ite_eq_left (Nat.sub_le M i)]; exact hz i hi, fun x y => by
      unfold portWeight; rw [cp i hi.le, cp (i + 1) hi, Sym2.eq_swap, Sym2.eq_swap (a := some _)]
      have e1 : M - i = M - (i + 1) + 1 := by omega
      refine doorNoFull_thin_weight X hw (i := M - (i + 1)) (by omega) ?_ ?_
      · exact (port_pair (fun j => q (M - j)) (fun j => p (M - j)) (i + 1) y).left.symm
      · rw [← e1]; exact (port_pair (fun j => q (M - j)) (fun j => p (M - j)) i x).left.symm⟩) y
  have b : portArrive (doorNoFullThin G M q k) (fun j => q (M - j)) (fun j => p (M - j)) (fun _ => 3 / 10 * o) Zq o w M + o ≤ portMin (fun j => portKap (M + 1 + 1) o (M + 1 + 1 - j)) (fun j => doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) (M + 1 + 1 - j) w₂)
      (portWeight (fullCutsThin G₂ (M + 1 + 1) (doorRunsPort q) k₂) (fun j => doorRunsPort q (M + 1 + 1 - j)) (fun j => doorRunsPort p (M + 1 + 1 - j)) o w₂) (M + 1) :=
    port_le_min false ((add_le_add_left (port_min_le false) o).trans (a false)) ((add_le_add_left (port_min_le true) o).trans (a true))
  have d : doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) 0 w₂ = 0 := rfl
  have d1 : doorRunsNum (fun i _ => if i ≤ M then Z i w else 0) 1 w₂ = Z 0 w := by simp [doorRunsNum]
  rw [d, d1] at key
  unfold portArrive at key b ⊢
  linarith

end Compare

/-- The kinds of the cuts in the thinner graph. -/
def doorNoFullKind : MissKind → MissKind
  | .full => .three
  | x => x

theorem doorNoFull_kind {κ : MissKind} (h : ThreeOpen κ) : doorNoFullKind κ = .pair ∨ doorNoFullKind κ = .three := by
  rcases h with h | h | h <;> rw [h] <;> simp [doorNoFullKind]

section Walks

variable {V : Type} [DecidableEq V] {G T : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {A L g e : ℕ → ℝ} {Y Z : ℕ → (Sym2 V → ℝ) → ℝ} {d : V}

/-- **From the first port to a given port of the last part**, through cuts that are pairs or have three links: at the end the robot needs one round trip at most. -/
theorem doorNoFull_go (X : DoorRunsCuts G lo hi M S p q o k) (M0 : 0 < M) (hT : ∀ x y, T.Adj x y → G.Adj x y) (cut : ∀ i < M, MissCut T p q i (k i)) (kind : ∀ i < M, k i = .pair ∨ k i = .three)
    (hB : ∀ i ≤ M, S i ⊆ B) (P : ∀ i ≤ M, MixedRun T B lo hi (S i) (p i) (q i) (A i) (threeW 0) (23 / 20 * o) (Z i)) (hd : d = p M ∨ d = q M) :
    GrowthPlan T B (GrowthOk T B lo hi) (p 0) d (growthNodes M S) fun w => 2 * (portArrive T p q (fun _ => 3 / 10 * o) (fun i w => Z i w + if i = M then 23 / 40 * o else 0) o w M + Z M w) - (∑ i ∈ Finset.range (M + 1), A i) / 5000 - 3 / 100 * (M * o) + 7 / 5 * o := by
  have o0 := X.pos
  refine (doorNoFull_through (A := A) (L := fun _ => 23 / 20 * o) (g := fun _ => 0) (κ := fun _ => 3 / 10 * o) (Z := fun i w => Z i w + if i = M then 23 / 40 * o else 0) X M0 hT cut kind (fun i hi => ?_) (fun i hi => ⟨hB i hi (P i hi).memp, hB i hi (P i hi).memq⟩)
    (fun _ _ => by linarith) (fun _ _ _ => ⟨by linarith, le_rfl⟩) fun a ha => ?_).mono (fun _ h => h) subset_rfl fun w _ => ?_
  · simpa only [ite_eq_right hi.ne, add_zero] using P i hi.le
  · have Q := P M le_rfl
    simp only [ite_true]
    have W := fun {a a'} (h : GrowthPair p q M a a') => doorWalks_last_walk (S := S) (A := A) (g := fun _ => 0) (L := fun _ => 23 / 20 * o) (Y := Z) Q h
    rcases ha with rfl | rfl <;> rcases hd with rfl | rfl
    · exact Q.loop.mono (fun _ h => h) subset_rfl fun w _ => by linarith
    · exact (W (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) subset_rfl fun w _ => by linarith
    · exact (W (Or.inr ⟨rfl, rfl⟩)).mono (fun _ h => h) subset_rfl fun w _ => by linarith
    · exact Q.pool.mono (fun _ h => h) subset_rfl fun w _ => by linarith
  · have paid : portPaid M A (fun _ => 0) 0 = (∑ j ∈ Finset.range (M + 1), A j) / 5000 := by
      unfold portPaid; rw [← Finset.range_eq_Ico, Finset.sum_div]; simp
    rw [paid]; simp only [ite_true]; linarith

variable (X : DoorBothLink G lo hi M S p q o k)

include X

omit [DecidableEq V] in
/-- Inside the parts, and at the single link, no link is missing in the thinner graph. -/
theorem doorNoFull_thin_inside {i : ℕ} {x y : V} (hi' : i ≤ M) (hx : x ∈ S i) (hy : y ∈ S i) (h : G.Adj x y) : (doorNoFullThin G M q k).Adj x y := by
  refine doorNoFull_thin_adj.2 ⟨h, fun ⟨j, hj, _, e⟩ => ?_⟩
  have key : ∀ {x y}, x ∈ S i → y ∈ S i → x = q j → y = q (j + 1) → False := fun {x y} hx hy ex ey => by
    subst ex; subst ey
    have a : i = j := by_contra fun c => Finset.disjoint_left.1 (X.apart i hi' j hj.le c) hx (X.mem j hj.le).2
    have b : i = j + 1 := by_contra fun c => Finset.disjoint_left.1 (X.apart i hi' (j + 1) hj c) hy (X.mem (j + 1) hj).2
    omega
  rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  exacts [key hx hy e1 e2, key hy hx e2 e1]

omit [DecidableEq V] in
/-- Without one link a full cut has three links. -/
theorem doorNoFull_thin_cut {i : ℕ} (hN : i < M) : MissCut (doorNoFullThin G M q k) p q i (doorNoFullKind (k i)) := by
  have c := X.cut i hN
  have pt : ∀ {j x}, j ≤ M → (x = p j ∨ x = q j) → x ∈ S j := fun hj hx => by rcases hx with rfl | rfl; exacts [(X.mem _ hj).1, (X.mem _ hj).2]
  -- a link of cut `i` is only missing if it is the one that is left out there
  have adj : ∀ {x y}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → ((doorNoFullThin G M q k).Adj x y ↔ G.Adj x y ∧ ¬ (k i = .full ∧ x = q i ∧ y = q (i + 1))) := fun {x y} hx hy => by
    rw [doorNoFull_thin_adj]
    refine and_congr_right fun _ => not_congr ⟨fun ⟨j, hj, kj, e⟩ => ?_, fun ⟨kj, e1, e2⟩ => ⟨i, hN, kj, by rw [e1, e2]⟩⟩
    have mx := pt hN.le hx
    have my := pt hN hy
    have same : ∀ {a b z}, a ≤ M → b ≤ M → z ∈ S a → z ∈ S b → a = b := fun ha hb h1 h2 => by_contra fun c => Finset.disjoint_left.1 (X.apart _ ha _ hb c) h1 h2
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := same hN.le hj.le mx (X.mem j hj.le).2
      exact ⟨kj, rfl, rfl⟩
    · have := same hN.le hj mx (X.mem (j + 1) hj).2
      have := same hN hj.le my (X.mem j hj.le).2
      omega
  by_cases kf : k i = .full
  · have ek : doorNoFullKind (k i) = .three := by rw [kf]; rfl
    rw [ek]
    rw [kf] at c
    refine ⟨p i, q i, p (i + 1), q (i + 1), Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · exact (adj (Or.inl rfl) (Or.inl rfl)).2 ⟨c _ _ (Or.inl rfl) (Or.inl rfl), fun h => X.two i hN.le h.2.1⟩
    · exact (adj (Or.inl rfl) (Or.inr rfl)).2 ⟨c _ _ (Or.inl rfl) (Or.inr rfl), fun h => X.two i hN.le h.2.1⟩
    · exact (adj (Or.inr rfl) (Or.inl rfl)).2 ⟨c _ _ (Or.inr rfl) (Or.inl rfl), fun h => X.two (i + 1) hN h.2.2⟩
    · exact fun h => ((adj (Or.inr rfl) (Or.inr rfl)).1 h).2 ⟨kf, rfl, rfl⟩
  · have ek : doorNoFullKind (k i) = k i := by cases h : k i <;> first | rfl | exact absurd h kf
    rw [ek]
    have adj : ∀ {x y}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → ((doorNoFullThin G M q k).Adj x y ↔ G.Adj x y) := fun hx hy => (adj hx hy).trans (and_iff_left fun h => kf h.1)
    rcases X.opened i hN with h | h | h
    · exact absurd h kf
    all_goals
      rw [h] at c ⊢
      obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
      refine ⟨u, u', b, b', h1, h2, ?_⟩
      rw [adj h1.left h2.left, adj h1.left h2.right, adj h1.right h2.left, adj h1.right h2.right]
      exact ⟨h3, h4, h5, h6⟩

/-- **The walks through a long run and over its single link, in both directions**, against the offline bound: the robot gains `3/100 o` in each cut.  A part with `L i > 23/20 o` is charged `e i`. -/
theorem doorNoFull_walks (M0 : 0 < M) (hB : growthNodes (M + 1) S ⊆ B) (P : ∀ i ≤ M, MixedRun G (S i) lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (he : ∀ i ≤ M, 0 ≤ e i ∧ L i ≤ 2 * e i + 23 / 20 * o) {f : (Sym2 V → ℝ) → ℝ}
    (hf : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → 2 * doorNoFullTour G M p q o (fun i w => Y i w + e i) w + 80 * o * ∑ i ∈ Finset.range M, fullCutsBonus (k i) - (∑ i ∈ Finset.range (M + 1), A i) / 5000 - 3 / 100 * (M * o) + 10 * o ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p (M + 1)) (growthNodes (M + 1) S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p 0) (growthNodes (M + 1) S) f := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have sub : ∀ i ≤ M, S i ⊆ B := fun i hi' => (growth_sub (by omega) S).trans hB
  have hT : ∀ x y, (doorNoFullThin G M q k).Adj x y → G.Adj x y := fun x y h => (doorNoFull_thin_adj.1 h).1
  have back : ∀ x y, BranchLink (doorNoFullThin G M q k) B x y → BranchLink G B x y := fun x y h => ⟨hT _ _ h.1, h.2⟩
  have wT : ∀ w, GrowthOk G B lo hi w → GrowthOk (doorNoFullThin G M q k) B lo hi w := fun w hw => fullCuts_ok_sub back hw
  have Q : ∀ i ≤ M, MixedRun (doorNoFullThin G M q k) B lo hi (S i) (p i) (q i) (A i) (threeW 0) (23 / 20 * o) (fun w => Y i w + e i) := fun i hi' => by
    have K := P i hi'
    have g0 : 0 ≤ g i := by have := K.posW; unfold threeW at this; linarith
    obtain ⟨e0, e1⟩ := he i hi'
    have hG : ∀ x y, BranchLink G (S i) x y → BranchLink (doorNoFullThin G M q k) B x y := fun x y l => ⟨doorNoFull_thin_inside X hi' l.2.1 l.2.2 l.1, sub i hi' l.2.1, sub i hi' l.2.2⟩
    have ok : ∀ w, GrowthOk (doorNoFullThin G M q k) B lo hi w → GrowthOk G (S i) lo hi w := fun w hw => fullCuts_ok_sub hG hw
    have w1 : ∀ w, growthThru (A i) (threeW (g i)) (Y i) w ≤ growthThru (A i) (threeW 0) (fun w => Y i w + e i) w := fun w => by rw [threeRow_thru, threeRow_thru]; linarith
    exact ⟨K.memp, K.memq, K.posA, by unfold threeW; norm_num, by linarith, (fullCuts_plan_sub K.thru hG (sub i hi') ok).mono (fun _ h => h) subset_rfl fun w _ => w1 w, (fullCuts_plan_sub K.back hG (sub i hi') ok).mono (fun _ h => h) subset_rfl fun w _ => w1 w,
      (fullCuts_plan_sub K.loop hG (sub i hi') ok).mono (fun _ h => h) subset_rfl fun w _ => by linarith, (fullCuts_plan_sub K.pool hG (sub i hi') ok).mono (fun _ h => h) subset_rfl fun w _ => by linarith⟩
  have cut := fun {i} (hi : i < M) => doorNoFull_thin_cut X hi
  have kind : ∀ i < M, doorNoFullKind (k i) = .pair ∨ doorNoFullKind (k i) = .three := fun i hi => doorNoFull_kind (X.opened i hi)
  have op : ∀ i < M, ThreeOpen (doorNoFullKind (k i)) := fun i hi => (kind i hi).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h)
  have XT : DoorRunsCuts (doorNoFullThin G M q k) lo hi M S p q o (fun i => doorNoFullKind (k i)) :=
    ⟨o0, fun i hi => cut hi, fun i hi => Or.inl (op i hi), fun i hi x y hx hy h => X.low i hi x y hx hy (hT _ _ h), fun i hi x y hx hy h => X.high i hi x y hx hy (hT _ _ h), X.apart, fun i j hij hj x hx y hy h => X.only i j hij hj x hx y hy (hT _ _ h)⟩
  have b := X.branch hB
  have lk : ∀ w, GrowthOk G B lo hi w → w s(q M, p (M + 1)) ≤ 2 * fullCutsBand * o := fun w hw => (X.bound (oneSidedNest_ok hB hw) le_rfl (Or.inr rfl) (Or.inl rfl) X.link).2
  have go := doorNoFull_go XT M0 (fun _ _ h => h) (fun i hi => cut hi) kind sub Q (Or.inr rfl)
  have ret := doorNoFull_go (A := fun j => A (M - j)) (Z := fun j w => Y (M - j) w + e (M - j)) (d := p 0) (XT.rev op) M0 (fun _ _ h => h) (XT.rev op).cut (fun i hi => by
      rcases kind (M - 1 - i) (by omega) with h | h <;> simp only [h]
      exacts [Or.inl rfl, Or.inr rfl]) (fun i _ => sub _ (Nat.sub_le _ _)) (fun i _ => by
      have K := Q (M - i) (Nat.sub_le _ _)
      exact ⟨K.memq, K.memp, K.posA, K.posW, K.posL, K.back, K.thru, K.pool, K.loop⟩) (Or.inr (by rw [Nat.sub_self]))
  rw [firstLinks_nodes_rev] at ret
  simp only [Nat.sub_zero, Nat.sub_self] at ret
  constructor
  · refine oneSidedNest_then (fullCuts_plan_sub go back subset_rfl wT) (oneSidedNest_cross b) (fun v hv => (X.nodes v hv).symm.imp_right fun h => by rwa [Finset.pair_comm]) fun w hw => le_trans ?_ (hf w (oneSidedNest_ok hB hw))
    have a := doorNoFull_arrive (Z := fun i w => Y i w + e i) (Zq := fun i w => Y i w + e i + if i = M then 23 / 40 * o else 0) X (oneSidedNest_ok hB hw) fun i hi => by simp only [ite_eq_right hi.ne, add_zero]; exact le_rfl
    have := lk w hw
    linarith
  · refine oneSidedNest_then (oneSidedNest_cross ⟨b.1.symm, b.2.2, b.2.1⟩) (fullCuts_plan_sub ret back subset_rfl wT) X.nodes fun w hw => le_trans ?_ (hf w (oneSidedNest_ok hB hw))
    have a := doorNoFull_return (Z := fun i w => Y i w + e i) (Zq := fun i w => Y (M - i) w + e (M - i) + if i = M then 23 / 40 * o else 0) X (oneSidedNest_ok hB hw) fun i hi => by simp only [ite_eq_right hi.ne, add_zero]; exact le_rfl
    have := lk w hw
    have rf : ∑ j ∈ Finset.range (M + 1), A (M - j) = ∑ j ∈ Finset.range (M + 1), A j := by simpa using Finset.sum_range_reflect A (M + 1)
    rw [Sym2.eq_swap (a := p (M + 1)), rf]
    linarith

end Walks

section LongBlock

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ}

open Classical in
/-- What the part `i` is charged in a long run if it does not fit: `L / 2` on the walk of the robot, and `13/10 o` offline.  A part fits if a round trip costs at most `23/20 o` more than a walk online, and at least `3/10 o` more offline. -/
noncomputable def doorNoFullLoss (o : ℝ) (L g κ : ℕ → ℝ) (i : ℕ) : ℝ := if L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i then 0 else L i / 2 + 13 / 10 * o

/-- **A long run in which few cuts are full and few parts do not fit is a block**, if it has round trips: plans that cost at most `100 M o` more than the least links, and plans with a ratio against closed tours.
The walks gain `1/100 o` in each cut, which pays for much longer round trips than there are. -/
theorem doorNoFull_long (X : DoorBothLink G lo hi M S p q o k) (big : 1000000 ≤ M) (W : ∀ i ≤ M, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (κ0 : κ (M + 1) = 0)
    (hs : ∑ i ∈ Finset.range M, fullCutsBonus (k i) ≤ M / 20000) (hl : ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i ≤ M * o / 400)
    (trips : ∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes (M + 1) S) (fun w => 2 * doorBothLow G M p q o Y w - (∑ i ∈ Finset.range (M + 1), A i) / 5000 + 100 * (M * o)) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) (fun w => 2 * doorBothLow G M p q o Y w - (∑ i ∈ Finset.range (M + 1), A i) / 5000 + 100 * (M * o)))
    (round : DoorBothRound G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1))) : OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  classical
  have o0 := X.pos
  have M0 : 0 < M := by omega
  have Mo : 1000000 * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast big) o0.le
  let s : ℕ → ℝ := fun i => if L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i then 0 else 13 / 10 * o
  let e : ℕ → ℝ := fun i => if L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i then 0 else L i / 2
  have le : ∀ {i}, i ∈ Finset.range (M + 1) → i ≤ M := fun hi => by have := Finset.mem_range.1 hi; omega
  have num : ∀ i ≤ M, 0 ≤ s i ∧ 0 ≤ e i ∧ e i + s i = doorNoFullLoss o L g κ i ∧ L i ≤ 2 * e i + 23 / 20 * o ∧ 3 / 10 * o - s i ≤ κ i ∧ max 0 (-κ i) ≤ s i := fun i hi => by
    obtain ⟨h1, h2, -, h4⟩ := (W i hi).1
    have g0 : 0 ≤ g i := by linarith
    by_cases c : L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i
    · simp only [s, e, doorNoFullLoss, ite_eq_left c]
      exact ⟨le_rfl, le_rfl, by ring, by linarith [c.1], by linarith [c.2], max_le le_rfl (by linarith [c.2])⟩
    · simp only [s, e, doorNoFullLoss, ite_eq_right c]
      exact ⟨by linarith, by linarith, trivial, by linarith, by linarith, max_le (by linarith) (by linarith)⟩
  have sums0 : 0 ≤ ∑ i ∈ Finset.range (M + 1), s i := Finset.sum_nonneg fun i hi => (num i (le hi)).1
  have sums1 : ∑ i ∈ Finset.range (M + 1), s i ≤ M * o / 400 := (Finset.sum_le_sum fun i hi => by obtain ⟨-, a, b, -⟩ := num i (le hi); linarith).trans hl
  have sumκ : ∑ i ∈ Finset.range (M + 1), max 0 (-κ i) ≤ M * o / 400 := (Finset.sum_le_sum fun i hi => (num i (le hi)).2.2.2.2.2).trans sums1
  have κ0' : 0 ≤ ∑ i ∈ Finset.range (M + 1), max 0 (-κ i) := Finset.sum_nonneg fun i _ => le_max_left _ _
  have lowZ : ∀ (Z : ℕ → (Sym2 V → ℝ) → ℝ) w, doorBothLow G M p q o (fun i w => Z i w - s i) w = doorBothLow G M p q o Z w - ∑ i ∈ Finset.range (M + 1), s i := fun Z w => by
    unfold doorBothLow missLow; rw [Finset.sum_sub_distrib]; ring
  have jn : doorRunsJoin (M + 1) o κ = M * o + o - ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) := by unfold doorRunsJoin; rw [Finset.sum_range_succ, κ0]; push_cast; simp; ring
  -- the offline numbers, for both bounds of the parts
  have off : ∀ {Z : ℕ → (Sym2 V → ℝ) → ℝ}, (∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Z i) (fun w => Z i w + max 0 (κ i)) (fun w => Z i w + κ i)) →
      ClosedPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (doorNoFullTour G M p q o fun i w => Z i w - s i) (fun w => doorNoFullTour G M p q o (fun i w => Z i w - s i) w + 48 / 100 * (M * o))
        (fun w => doorNoFullTour G M p q o (fun i w => Z i w - s i) w + (48 / 100 * (M * o) - 4 * o)) := fun {Z} P => by
    have C := doorBoth_off X M0 (Z := Z) (κ := κ) (fun i hi => (W i hi).1.2.2.2) κ0 P
    have up : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → doorNoFullTour G M p q o (fun i w => Z i w - s i) w ≤ doorBothLow G M p q o Z w + 51 / 100 * (M * o + 2 * o) + 2 * o := fun w hw => by
      have := (doorNoFull_tour_low X (Z := fun i w => Z i w - s i) hw).2
      rw [lowZ] at this; linarith
    refine ⟨C.memp, C.memq, fun w hw μ U h => doorNoFull_tour_walk X P hw (fun i hi => ?_) U h, fun w hw μ U h J => ?_, fun w hw μ U h => ?_⟩
    · obtain ⟨a, -, -, -, b, -⟩ := num i hi
      constructor <;> linarith
    · have a := C.round w hw μ U h J
      have b := up w hw
      rw [jn] at a; linarith
    · have a := C.split w hw μ U h
      have b := up w hw
      have c := le_max_right (-o) (doorRunsJoin (M + 1) o κ - 4 * o)
      rw [jn] at a c; linarith
  refine doorBoth_make_of o0 (fun i hi => (W i hi).2) (Φ := doorNoFullTour G M p q o fun i w => Y i w - s i) (Φh := doorNoFullTour G M p q o fun i w => Yh i w - s i) (g' := 1 / 100 * (M * o)) (C := 101 * (M * o)) (κc := 48 / 100 * (M * o)) (κ' := 48 / 100 * (M * o) - 4 * o)
    (a := 1 / 1000000 * (M * o + o)) (b := 3 * (M * o + o)) (by linarith) (by linarith) (fun w hw => ?_) (off fun i hi => (W i hi).2.off) (off fun i hi => (W i hi).2.low) (fun B hB => ?_) (fun B hB => ?_) round (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
  · have a := doorNoFull_tour_shift (G := G) (M := M) (p := p) (q := q) (o := o) (Z := fun i w => Y i w - s i) (Z' := fun i w => Yh i w - s i) (a := fun i => Y i w - Yh i w) (w := w) fun i _ => by linarith
    obtain ⟨b1, b2⟩ := doorNoFull_tour_low X (Z := fun i w => Yh i w - s i) hw
    obtain ⟨c1, c2⟩ := doorBoth_low_sum X (Z := Yh) hw
    rw [Finset.sum_sub_distrib] at a
    rw [lowZ] at b1 b2
    refine ⟨a, ?_, ?_⟩ <;> linarith
  · refine doorNoFull_walks X M0 hB (e := e) (fun i hi => (W i hi).2.run _ subset_rfl) (fun i hi => ⟨(num i hi).2.1, (num i hi).2.2.2.1⟩) fun w _ => ?_
    have a := (doorNoFull_tour_shift (G := G) (M := M) (p := p) (q := q) (o := o) (Z := fun i w => Y i w + e i) (Z' := fun i w => Y i w - s i) (a := doorNoFullLoss o L g κ) (w := w) fun i hi => by linarith [(num i hi).2.2.1]).trans (add_le_add_right hl _)
    have := mul_le_mul_of_nonneg_left hs o0.le
    linarith
  · have a : ∀ w, GrowthOk G B lo hi w → 2 * doorBothLow G M p q o Y w - (∑ i ∈ Finset.range (M + 1), A i) / 5000 + 100 * (M * o) ≤
        2 * doorNoFullTour G M p q o (fun i w => Y i w - s i) w - (∑ i ∈ Finset.range (M + 1), A i + 1 / 1000000 * (M * o + o)) / 5000 + 101 * (M * o) := fun w hw => by
      have := (doorNoFull_tour_low X (Z := fun i w => Y i w - s i) (oneSidedNest_ok hB hw)).1
      rw [lowZ] at this; linarith
    exact ⟨(trips B hB).1.mono (fun _ h => h) subset_rfl a, (trips B hB).2.mono (fun _ h => h) subset_rfl a⟩

end LongBlock

/-! ## Runs with a full cut, of any length -/

section Full

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {L g κ : ℕ → ℝ}

/-- **What a part gains if it does not fit in a long run**: more than its share, and more the longer its round trips are. -/
theorem doorNoFull_gain {i : ℕ} (h0 : 0 < o) (h : OneSidedMixInv o (L i) (g i) (κ i)) :
    (2 / 100000 - 24 / 100000000000) * o + 5 / 10000000 * doorNoFullLoss o L g κ i + 5 / 100000000 * max 0 (L i + g i - 23 / 20 * o) ≤ rowLengthsGain o (2 * fullCutsBand * o) (L i) (g i) + 2 / 100000 * g i := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o (L i) (g i)
  unfold doorNoFullLoss
  split_ifs with u
  · rw [max_eq_left (by linarith [u.1])]
    by_cases c : L i ≤ (1 - 2 / 100000) * o <;> linarith
  · rcases max_choice 0 (L i + g i - 23 / 20 * o) with e | e
    · rw [e]
      have e := max_eq_left_iff.1 e
      have : κ i < 3 / 10 * o := not_le.1 fun v => u ⟨by linarith, v⟩
      by_cases c : L i ≤ 97 / 100 * o <;> linarith
    · rw [e]
      have e := max_eq_right_iff.1 e
      by_cases c : L i ≤ 1149 / 1000 * o <;> linarith

/-- **A two-door run with a full cut and a single link behind it is a block, for any length**, parts of any depth and any kinds of the other cuts. -/
theorem doorNoFull_full (X : DoorBothLink G lo hi M S p q o k) (full : ∃ f < M, k f = .full) (P : ∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) : OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  have o0 := X.pos
  by_cases size : M ≤ 1000000 + 1000 * ∑ j ∈ Finset.range M, doorBothOne (k j)
  · exact doorBoth_block X full P size
  have size := not_le.1 size
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', W, κ0⟩ := doorBoth_choose P
  have np : ∃ f < M, k f ≠ .pair := by obtain ⟨f, hf, e⟩ := full; exact ⟨f, hf, by rw [e]; exact fun h => by cases h⟩
  have inv := fun j (hj : j ∈ Finset.range (M + 1)) => (W j (by have := Finset.mem_range.1 hj; omega)).1
  have run : ∀ {B}, growthNodes (M + 1) S ⊆ B → ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub (by omega) S).trans hB)
  obtain ⟨n, hn⟩ : ∃ n, n = ∑ j ∈ Finset.range M, doorBothOne (k j) := ⟨_, rfl⟩
  rw [← hn] at size
  have bonus : ∑ j ∈ Finset.range M, fullCutsBonus (k j) = n / 20 := by
    rw [hn, Finset.sum_congr rfl fun j _ => (doorBoth_one_bonus (k j)).1, ← Finset.sum_div]; push_cast; ring
  have size' : 1000000 + 1000 * (n : ℝ) ≤ M := by exact_mod_cast size.le
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have Mo : 1000000 * o ≤ M * o := mul_le_mul_of_nonneg_right (by linarith) o0.le
  have no : 0 ≤ n * o := mul_nonneg n0 o0.le
  have b1 : M * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o) := by unfold fullCutsBand; ring
  have b2 : 4 * fullCutsBand * o - 18 / 5 * o = (2 / 5 + 1 / 2500000000) * o := by unfold fullCutsBand; ring
  have Q0 : 0 ≤ ∑ j ∈ Finset.range (M + 1), g j := Finset.sum_nonneg fun j hj => by obtain ⟨a, b, -, -⟩ := inv j hj; linarith
  by_cases hl : ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i ≤ M * o / 400
  · refine doorNoFull_long X (by omega) W κ0 (by rw [bonus]; linarith) hl (fun B hB => doorBoth_trips X hB (run hB) np fun w => ?_) (doorBoth_round X np fun i hi => (W i hi).2)
    rw [b1, b2, bonus]
    linarith
  · have hl := not_le.1 hl
    have c1 : ∀ c : ℝ, ∑ _j ∈ Finset.range (M + 1), c * o = c * (M * o + o) := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have s1 := Finset.sum_le_sum fun j hj => doorNoFull_gain o0 (inv j hj)
    have s2 := Finset.sum_le_sum fun j hj => (inv j hj).gain_gap o0
    have s3 : 0 ≤ ∑ j ∈ Finset.range (M + 1), max 0 (L j + g j - 23 / 20 * o) := Finset.sum_nonneg fun j _ => le_max_left _ _
    have s4 : 0 ≤ ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) := Finset.sum_nonneg fun j _ => le_max_left _ _
    simp only [Finset.sum_add_distrib, c1, ← Finset.mul_sum] at s1 s2
    refine doorBoth_make X W full κ0 (Or.inl le_rfl) (le_max_right 0 _) (le_max_left _ _) ?_ ?_ <;> rw [b1, b2, bonus] <;>
      rcases max_choice 0 ((1 + 1 / 5000000000) * (M * o) - n / 20 * o + 4 * o + (2 / 5 + 1 / 2500000000) * o - ∑ j ∈ Finset.range (M + 1), g j + (M + 1) * o / 10000000000) with e | e <;> rw [e] <;> linarith

end Full

/-! ## Turning inside a part -/

section Turn

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Y W K : ℕ → (Sym2 V → ℝ) → ℝ} {o θ : ℝ} {k : ℕ → MissKind} {i j : ℕ} {a b c e h z : V}

/-- **Home to the door from both ports of any part**: at one port the robot makes a round trip through the part, which costs `L i + g i` more than a walk, or it does not need to turn. -/
theorem doorNoFull_turn (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B) (T : ∀ i < N, ThreeOpen (k i)) (hi' : i ≤ N) (ha : a = p i ∨ a = q i) :
    GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes i S) fun w => doorAloneBack G p q A L g Y o i w + max o (L i + g i) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have mem : ∀ i ≤ N, ∀ a, (a = p i ∨ a = q i) → a ∈ B := fun i hi a ha => hB i hi (by rcases ha with rfl | rfl; exacts [(P i hi).memp, (P i hi).memq])
  have part : ∀ {h h' : V} {U : Finset V} {T : (Sym2 V → ℝ) → ℝ} (_ : GrowthPair p q i h h') (_ : ∀ v ∈ growthNodes i S, v ∈ S i ∨ v ∈ U) (_ : GrowthPlan G B (GrowthOk G B lo hi) h (p 0) U T)
      (_ : ∀ w, GrowthOk G B lo hi w → T w + (2 * Y i w - A i / 5000 - o / 5000 - threeGain o (2 * fullCutsBand * o) (L i) (g i)) ≤ doorAloneBack G p q A L g Y o i w),
      GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes i S) fun w => doorAloneBack G p q A L g Y o i w + max o (L i + g i) := by
    intro h h' U T hp cov F hT
    have Q := P i hi'
    obtain ⟨w1, w2⟩ := doorWalks_run_walk Q
    have walk : GrowthPlan G B (GrowthOk G B lo hi) h' h (S i) fun w => 2 * Y i w - A i / 5000 - g i := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have round : GrowthPlan G B (GrowthOk G B lo hi) h h (S i) fun w => 2 * Y i w - A i / 5000 + L i := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Q.loop; exact Q.pool]
    have g0 : 0 ≤ g i := by have := Q.posW; unfold threeW at this; linarith
    have L0 := Q.posL
    have m1 := le_max_left o (L i + g i)
    have m2 := le_max_right o (L i + g i)
    have e : threeGain o (2 * fullCutsBand * o) (L i) (g i) + o / 5000 + L i ≤ max o (L i + g i) := by
      unfold threeGain
      rcases max_choice (g i - (2 * fullCutsBand * o - 2 * o)) ((4 * o - 2 * fullCutsBand * o + g i - 2 * L i) / 3) with e | e <;> rw [e] <;> linarith
    rcases miss_port hp ha with rfl | rfl
    · refine round.seq (U₂ := U) (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) cov
      linarith [hT w hw.1]
    · refine walk.seq (U₂ := U) (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) cov
      linarith [hT w hw.1]
  rcases i with _ | i
  · refine part (h := p 0) (h' := q 0) (U := ∅) (T := fun _ => 0) (Or.inl ⟨rfl, rfl⟩) (fun v hv => Or.inl (by simpa [growthNodes] using hv)) (growth_stay (mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (by simp) fun _ _ => le_rfl) fun w _ => ?_
    simp only [doorAloneBack, zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty]; linarith
  · have hN : i < N := by omega
    have low := fun x y (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) h => And.intro (X.low i hN x y hx hy h) (X.high i hN x y hx hy h)
    rcases doorAlone_back X P hB T i hN with ⟨h, hh, F⟩ | F
    · obtain ⟨y, hy, hhy⟩ := X.link hN hh
      obtain ⟨y', h1⟩ : ∃ y', GrowthPair p q (i + 1) y y' := by rcases hy with rfl | rfl; exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]
      refine part h1 (doorWalks_nodes_succ S) (doorRuns_back ⟨hhy, mem i hN.le _ hh, mem _ hi' _ hy⟩ F) fun w hw => ?_
      have lim : ∀ {x y}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ w s(x, y) ∧ w s(x, y) ≤ 2 * fullCutsBand * o := fun {x y} hx hy h => by
        have := hw x y ⟨h, mem i hN.le _ hx, mem _ hi' _ hy⟩
        obtain ⟨a, b⟩ := low x y hx hy h
        exact ⟨a.trans this.1, this.2.trans b⟩
      have l := (lim hh hy hhy).2
      have m := (miss_spec (ω := fun _ => o) o0 (le_refl (9 / 5 * o)) (fun hx hy hxy => (lim hx hy hxy).1) (Or.inl ⟨rfl, rfl⟩ : GrowthPair p q i _ _) h1).1
      rw [doorAlone_back_succ]
      beta_reduce at l m ⊢
      linarith
    · refine (doorWalks_back_both (S := S) o0 (T i hN) (X.cut i hN) low (fun a h => mem _ hN.le a h) (hB _ hi') (P _ hi') F ha).mono (fun _ h => h) (fun v hv => Finset.mem_union.2 (doorWalks_nodes_succ S v hv)) fun w _ => ?_
      rw [doorAlone_back_succ (i := i)]; linarith [le_max_left o (L (i + 1) + g (i + 1))]

/-- **Home to the door from both ports of the last part**, with one turn in part `i`: every part gains as much as it can. -/
theorem doorNoFull_home (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B) (T : ∀ i < N, ThreeOpen (k i)) (hi' : i ≤ N) (ha : a = p N ∨ a = q N) :
    GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes N S) fun w =>
      2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 - ∑ j ∈ Finset.range (N + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) + max o (L i + g i) := by
  have o0 := X.pos
  have mem : ∀ i ≤ N, ∀ a, (a = p i ∨ a = q i) → a ∈ B := fun i hi a ha => hB i hi (by rcases ha with rfl | rfl; exacts [(P i hi).memp, (P i hi).memq])
  have up : ∀ d j, j = i + d → j ≤ N → ∀ a, (a = p j ∨ a = q j) → GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes j S) fun w => doorAloneBack G p q A L g Y o j w + max o (L i + g i) := by
    intro d
    induction d with
    | zero => rintro j rfl hj a ha; exact doorNoFull_turn X P hB T hj ha
    | succ d ih =>
      rintro j rfl hj a ha
      have hN : i + d < N := by omega
      refine (doorWalks_back_both (S := S) (i := i + d) o0 (T _ hN) (X.cut _ hN) (fun x y hx hy h => ⟨X.low _ hN x y hx hy h, X.high _ hN x y hx hy h⟩) (fun a h => mem _ hN.le a h) (hB _ hj) (P _ hj) (ih _ rfl hN.le) ha).mono (fun _ h => h) (fun v hv => Finset.mem_union.2 (doorWalks_nodes_succ S v hv)) fun w _ => ?_
      rw [show i + (d + 1) = i + d + 1 by omega, doorAlone_back_succ (i := i + d)]; linarith
  refine (up (N - i) N (by omega) le_rfl a ha).mono (fun _ h => h) subset_rfl fun w _ => ?_
  have e : ∑ j ∈ Finset.range (N + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) = ∑ j ∈ Finset.range (N + 1), (o / 5000 + threeGain o (2 * fullCutsBand * o) (L j) (g j)) - (N + 1) * o / 50000000000 := by
    simp only [rowLengthsGain, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have n0 : 0 ≤ (N : ℝ) * o := by positivity
  rw [e]
  unfold doorAloneBack missLow
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  linarith

/-- **Any plan through the part, then out and back**: on over the link from `b` to `z`, home over the link from `c` to `h`. -/
theorem doorNoFull_out (mem : ∀ x ∈ ({b, h} : Set V), x ∈ B) (hz : z ∈ B) (hc : c ∈ B) (hN : i < N) (D : GrowthPlan G B (GrowthOk G B lo hi) a b (S i) (W i)) (h1 : G.Adj b z) (h2 : G.Adj h c)
    (hK : ∀ w, GrowthOk G B lo hi w → w s(b, z) + w s(h, c) ≤ K i w) (F : DoorRunsHome G B lo hi N S W K e (i + 1) z c) : DoorRunsHome G B lo hi N S W K e i a h := by
  intro Kn hk U T P
  refine (D.mono hk subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
  refine growth_cross ⟨h1, mem b (by simp), hz⟩ fun ν₂ => ?_
  refine (F _ (fun w hw => hk w hw.1.1) U _ (doorRuns_back ⟨h2, mem h (by simp), hc⟩ (P.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl))).mono (fun _ h => h) subset_rfl fun w hw => ?_
  have := hK w (hk w hw.1.1)
  rw [doorRuns_rest_succ hN]; linarith

/-- **A round trip through a run of pairs, with the turn in part `j`**: `W j` pays a round trip through this part as well as a walk, and `K j` pays any two links of the cut behind it. -/
theorem doorNoFull_circle (way : DoorRunsWay G B lo hi N S p q W) (cut : ∀ i < N, MissCut G p q i .pair) (hj : j ≤ N) (loop : ∀ a, (a = p j ∨ a = q j) → GrowthPlan G B (GrowthOk G B lo hi) a a (S j) (W j))
    (pays : ∀ i < N, i ≠ j → DoorRunsPays G B lo hi p q (K i) θ i)
    (big : j < N → ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' → w s(u, v) + w s(u', v') ≤ K j w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ i ∈ Finset.range (N + 1), W i w + ∑ i ∈ Finset.range N, K i w := by
  let Same : ℕ → Prop := fun i => ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K (p 0) i a a
  let Other : ℕ → Prop := fun i => ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K (p 0) i a a'
  have pair : ∀ {i}, i < N → ∀ {a a'}, GrowthPair p q i a a' → ∃ b b', GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a' b' ∧ ¬ G.Adj a b' ∧ ¬ G.Adj a' b := fun {i} hN {a a'} h => by
    obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := cut i hN
    rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨b, b', h2, h3, h4, h5, h6⟩, ⟨b', b, miss_swap h2, h4, h3, h6, h5⟩]
  have atEnd : ∀ {a b}, (GrowthPlan G B (GrowthOk G B lo hi) a b (S N) (W N)) → DoorRunsHome G B lo hi N S W K (p 0) N a b := fun D Kn hK U T P =>
    ((D.mono hK subset_rfl fun _ _ => le_rfl).seq (U := U ∪ S N) (U₂ := U) (C := fun w => T w + W N w) (fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith) fun v hv => (Finset.mem_union.1 hv).symm).mono (fun _ h => h) (by simp) fun w _ => by simp [doorRunsRest]
  have tail : ∀ d i, i + d = N → j < i → Same i ∨ Other i := by
    intro d
    induction d with
    | zero =>
      intro i hd _
      obtain rfl : i = N := by omega
      exact Or.inr fun h => atEnd (way.walk i le_rfl h)
    | succ d ih =>
      intro i hd hi'
      have hN : i < N := by omega
      rcases ih (i + 1) (by omega) (by omega) with F | F
      · exact Or.inr fun h => way.other hN (pays i hN hi'.ne') F h
      · refine Or.inl fun {a a'} h => ?_
        obtain ⟨b, b', h2, h3, h4, h5, h6⟩ := pair hN h
        exact way.first hN h h2.right h2.left h.left h4 h3 (fun w hw => by
          have := (pays i hN hi'.ne' w hw h b b' h2.left h2.right h3 h4 (fun v hv hav => by rcases miss_port h2 hv with rfl | rfl; exacts [le_rfl, absurd hav h5]) fun v hv hav => by
            rcases miss_port h2 hv with rfl | rfl; exacts [absurd hav h6, le_rfl]).1
          linarith) (F (miss_swap h2))
  have both : ∀ {a a'}, GrowthPair p q j a a' → DoorRunsHome G B lo hi N S W K (p 0) j a a ∧ DoorRunsHome G B lo hi N S W K (p 0) j a a' := by
    rcases hj.lt_or_eq with hN | rfl
    · intro a a' h
      obtain ⟨b, b', h2, h3, h4, -, -⟩ := pair hN h
      have ma := way.mem j hN.le _ h.left
      have ma' := way.mem j hN.le _ h.right
      have mb := way.mem _ hN _ h2.left
      have mb' := way.mem _ hN _ h2.right
      have mm : ∀ {x y : V}, x ∈ B → y ∈ B → ∀ z ∈ ({x, y} : Set V), z ∈ B := fun hx hy z hz => by rcases hz with rfl | rfl <;> assumption
      rcases tail (N - (j + 1)) (j + 1) (by omega) (by omega) with F | F
      · exact ⟨doorNoFull_out (mm ma ma) mb mb hN (loop a h.left) h3 h3 (fun w hw => big hN w hw _ _ _ _ h.left h.left h2.left h2.left h3 h3) (F h2),
          doorNoFull_out (mm ma' ma') mb' mb' hN (way.walk j hN.le h) h4 h4 (fun w hw => big hN w hw _ _ _ _ h.right h.right h2.right h2.right h4 h4) (F (miss_swap h2))⟩
      · exact ⟨doorNoFull_out (mm ma' ma) mb' mb hN (way.walk j hN.le h) h4 h3 (fun w hw => big hN w hw _ _ _ _ h.right h.left h2.right h2.left h4 h3) (F (miss_swap h2)),
          doorNoFull_out (mm ma ma') mb mb' hN (loop a h.left) h3 h4 (fun w hw => big hN w hw _ _ _ _ h.left h.right h2.left h2.right h3 h4) (F h2)⟩
    · exact fun {a a'} h => ⟨atEnd (loop a h.left), atEnd (way.walk j le_rfl h)⟩
  have down : ∀ d i, i + d = j → ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K (p 0) i a a ∧ DoorRunsHome G B lo hi N S W K (p 0) i a a' := by
    intro d
    induction d with
    | zero => intro i hd; obtain rfl : i = j := by omega
              exact both
    | succ d ih =>
      intro i hd
      have F := fun {a a'} => ih (i + 1) (by omega) (a := a) (a' := a')
      have hN : i < N := by omega
      exact fun {a a'} h => ⟨way.same hN (pays i hN (by omega)) F h, way.other hN (pays i hN (by omega)) (fun h => (F h).1) h⟩
  have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay (way.mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (by simp) fun _ _ => le_rfl
  refine ((down j 0 (by omega) (Or.inl ⟨rfl, rfl⟩)).1 _ (fun _ h => h) ∅ _ st).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
  simp only [doorRunsRest, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib]
  linarith

end Turn

/-! ## The plans of a run without a full cut -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o θ : ℝ} {k : ℕ → MissKind} {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' K K' : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ} {i j : ℕ}

variable (X : DoorBothLink G lo hi M S p q o k)

include X

/-- **The walks through a run and over its single link, in both directions, without a full cut**: the robot turns once, in part `j`, and the single link pays `o` of this. -/
theorem doorNoFull_light (hB : growthNodes (M + 1) S ⊆ B) (P : ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hj : j ≤ M) {f : (Sym2 V → ℝ) → ℝ}
    (hf : ∀ w, 2 * doorBothLow G M p q o Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) + (max o (L j + g j) - o) ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p (M + 1)) (growthNodes (M + 1) S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p 0) (growthNodes (M + 1) S) f := by
  have o0 := X.pos
  have b := X.branch hB
  have sub : ∀ i ≤ M, S i ⊆ B := fun i hi' => (growth_sub (by omega) S).trans hB
  have rf : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (M + 1), f (M - j) = ∑ j ∈ Finset.range (M + 1), f j := fun f => by simpa using Finset.sum_range_reflect f (M + 1)
  have home := doorNoFull_home (a := q M) X.toDoorRunsCuts P sub X.opened hj (Or.inr rfl)
  have out := doorNoFull_home (a := p 0) (i := M - j) (X.toDoorRunsCuts.rev X.opened) (doorBoth_back P) (fun i _ => sub _ (Nat.sub_le _ _)) (fun i hi' => threeOpen_rev (X.opened _ (by omega))) (Nat.sub_le _ _) (Or.inr (by rw [Nat.sub_self]))
  rw [firstLinks_nodes_rev] at out
  simp only [doorBoth_low_rev, Nat.sub_zero] at out
  rw [rf A, rf fun j => rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j), show M - (M - j) = j by omega] at out
  constructor
  · refine oneSidedNest_then out (oneSidedNest_cross b) (fun v hv => (X.nodes v hv).symm.imp_right fun h => by rwa [Finset.pair_comm]) fun w hw => le_trans ?_ (hf w)
    have := (X.pays hB hw).1
    unfold doorBothLow; linarith
  · refine oneSidedNest_then (oneSidedNest_cross ⟨b.1.symm, b.2.2, b.2.1⟩) home X.nodes fun w hw => le_trans ?_ (hf w)
    have := (X.pays hB hw).1
    rw [Sym2.eq_swap (a := p (M + 1))]
    unfold doorBothLow; linarith

/-- **The round trips of a run of pairs, from both ends, for any payments** `K i` (and `K' i` for the run read from the other end): the robot turns in part `j`, and passes the single link twice. -/
theorem doorNoFull_loops (kp : ∀ i < M, k i = .pair) (hB : growthNodes (M + 1) S ⊆ B) (P : ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hj : j < M)
    (pays : ∀ i < M, i ≠ j → DoorRunsPays G B lo hi p q (K i) θ i) (pays' : ∀ i < M, i ≠ M - j → DoorRunsPays G B lo hi (fun j => q (M - j)) (fun j => p (M - j)) (K' i) θ i)
    (big : ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' → w s(u, v) + w s(u', v') ≤ K j w)
    (big' : M - j < M → ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = q (M - (M - j)) ∨ u = p (M - (M - j))) → (u' = q (M - (M - j)) ∨ u' = p (M - (M - j))) → (v = q (M - (M - j + 1)) ∨ v = p (M - (M - j + 1))) →
      (v' = q (M - (M - j + 1)) ∨ v' = p (M - (M - j + 1))) → G.Adj u v → G.Adj u' v' → w s(u, v) + w s(u', v') ≤ K' (M - j) w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes (M + 1) S) (fun w => ∑ i ∈ Finset.range (M + 1), (2 * Y i w - A i / 5000 - g i) + (L j + g j) + 2 * w s(q M, p (M + 1)) + ∑ i ∈ Finset.range M, K i w) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) (fun w => ∑ i ∈ Finset.range (M + 1), (2 * Y i w - A i / 5000 - g i) + (L j + g j) + 2 * w s(q M, p (M + 1)) + ∑ i ∈ Finset.range M, K' i w) := by
  have o0 := X.pos
  have sub : ∀ i ≤ M, S i ⊆ B := fun i hi' => (growth_sub (by omega) S).trans hB
  have pos : ∀ i ≤ M, 0 ≤ L i + g i := fun i hi => by
    have a := (P i hi).posW
    have b := (P i hi).posL
    unfold threeW at a; linarith
  have mem : ∀ i ≤ M, ∀ x, (x = p i ∨ x = q i) → x ∈ B := fun i hi x hx => sub i hi (by rcases hx with rfl | rfl; exacts [(X.mem i hi).1, (X.mem i hi).2])
  have walk : ∀ i ≤ M, ∀ {a a'}, GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) fun w => 2 * Y i w - A i / 5000 - g i + if i = j then L j + g j else 0 := fun i hi {a a'} h => by
    refine (doorWalks_last_walk (S := S) (P i hi) h).mono (fun _ h => h) subset_rfl fun w _ => ?_
    have := pos j hj.le
    split_ifs <;> linarith
  have loop : ∀ a, (a = p j ∨ a = q j) → GrowthPlan G B (GrowthOk G B lo hi) a a (S j) fun w => 2 * Y j w - A j / 5000 - g j + (L j + g j) := fun a ha => by
    rcases ha with rfl | rfl
    · exact (P j hj.le).loop.mono (fun _ h => h) subset_rfl fun w _ => by linarith
    · exact (P j hj.le).pool.mono (fun _ h => h) subset_rfl fun w _ => by linarith
  have s1 : ∑ i ∈ Finset.range (M + 1), (if i = j then L j + g j else 0) = L j + g j := by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
  constructor
  · have T := doorNoFull_circle (S := fun i => if i = M then insert (p (M + 1)) (S i) else S i) (W := fun i w => (2 * Y i w - A i / 5000 - g i + if i = j then L j + g j else 0) + if i = M then 2 * w s(q M, p (M + 1)) else 0) (K := K) (θ := θ)
      ⟨fun i hi {a a'} h => by
        by_cases c : i = M
        · subst c; simp only [ite_true]; exact X.detour hB h (walk i hi h)
        · simp only [ite_eq_right c, add_zero]; exact walk i hi h, mem, fun i hi x hx => X.toDoorRunsCuts.link hi hx⟩ (fun i hi => by have := X.cut i hi; rwa [kp i hi] at this) hj.le (fun a ha => by
        simp only [ite_eq_right hj.ne, add_zero, ite_true]; exact loop a ha) pays fun _ => big
    rw [X.joined] at T
    refine T.mono (fun _ h => h) subset_rfl fun w _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, s1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self M))]
  · have T := doorNoFull_circle (N := M) (j := M - j) (p := fun j => q (M - j)) (q := fun j => p (M - j)) (S := fun i => S (M - i)) (W := fun i w => 2 * Y (M - i) w - A (M - i) / 5000 - g (M - i) + if M - i = j then L j + g j else 0) (K := K') (θ := θ)
      ⟨fun i _ {a a'} h => walk _ (Nat.sub_le _ _) h.symm, fun i _ x hx => mem _ (Nat.sub_le _ _) x hx.symm, fun i hi x hx => (X.toDoorRunsCuts.rev X.opened).link hi hx⟩ (fun i hi => by
        have := (X.toDoorRunsCuts.rev X.opened).cut i hi
        rwa [kp _ (by omega)] at this) (Nat.sub_le _ _) (fun a ha => by
        have e : M - (M - j) = j := by omega
        simp only [e, ite_true] at ha ⊢; exact loop a ha.symm) pays' big'
    rw [firstLinks_nodes_rev] at T
    refine (X.outside hB T).mono (fun _ h => h) subset_rfl fun w _ => ?_
    have := Finset.sum_range_reflect (fun i => 2 * Y i w - A i / 5000 - g i + if i = j then L j + g j else 0) (M + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, Finset.sum_add_distrib, s1]; linarith

/-- **The round trips of a run of pairs, against the least links**: in each cut `t - o` more, less what the parts gain, and one turn. -/
theorem doorNoFull_trips (kp : ∀ i < M, k i = .pair) (hB : growthNodes (M + 1) S ⊆ B) (P : ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hj : j < M) {f : (Sym2 V → ℝ) → ℝ}
    (hf : ∀ w, 2 * doorBothLow G M p q o Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), g j + M * (2 * fullCutsBand * o - o) + (L j + g j) + 3 / 2 * o ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes (M + 1) S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) f := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have sub : ∀ i ≤ M, S i ⊆ B := fun i hi' => (growth_sub (by omega) S).trans hB
  have R := doorAlone_core X.toDoorRunsCuts P sub
  have R' := doorAlone_core (X.toDoorRunsCuts.rev X.opened) (doorBoth_back P) fun i _ => sub _ (Nat.sub_le _ _)
  have pay : ∀ {p q : ℕ → V} {A L g : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {S : ℕ → Finset V} {k : ℕ → MissKind} {m : ℕ}, ThreeRowCore G B lo hi M S p q A L g Y (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o) → (∀ i < M, k i = .pair) → ∀ i < M, i ≠ m →
      DoorRunsPays G B lo hi p q (fun w => doorWalksCut G p q o (2 * fullCutsBand * o) k (9 / 5 * o) i w + if i = m then 2 * fullCutsBand * o - o else 0) ((2 * fullCutsBand * o + o) / 2) i := fun R kp i hi ne => by
    have := doorWalks_pays R t1 hi (by rw [kp i hi]; rfl)
    simpa only [ite_eq_right ne, add_zero] using this
  have big : ∀ {p q : ℕ → V} {A L g : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {S : ℕ → Finset V} {k : ℕ → MissKind} {m : ℕ}, ThreeRowCore G B lo hi M S p q A L g Y (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o) → (∀ i < M, k i = .pair) → m < M → ∀ w, GrowthOk G B lo hi w →
      ∀ u u' v v', (u = p m ∨ u = q m) → (u' = p m ∨ u' = q m) → (v = p (m + 1) ∨ v = q (m + 1)) → (v' = p (m + 1) ∨ v' = q (m + 1)) → G.Adj u v → G.Adj u' v' →
      w s(u, v) + w s(u', v') ≤ doorWalksCut G p q o (2 * fullCutsBand * o) k (9 / 5 * o) m w + if m = m then 2 * fullCutsBand * o - o else 0 := fun {p q _ _ _ _ _ _ m} R kp hm w hw u u' v v' hu hu' hv hv' h1 h2 => by
    have a1 := (R.lim hm hw hu hv h1).2
    have a2 := (R.lim hm hw hu' hv' h2).2
    have m0 : o ≤ missCut G p q (9 / 5 * o) (fun _ => o) m w := doorAlone_cut_ge (by linarith) (by linarith) fun x y hx hy h => (R.lim hm hw hx hy h).1
    unfold doorWalksCut
    rw [kp m hm]
    simp only [fullCutsBonus, ite_true]
    beta_reduce at a1 a2 ⊢
    linarith
  have kr : ∀ i < M, (k (M - 1 - i)).rev = .pair := fun i hi => by rw [kp _ (by omega)]; rfl
  have T := doorNoFull_loops X kp hB P hj (pay R kp) (pay (m := M - j) R' kr) (big R kp hj) fun h => big (m := M - j) R' kr h
  have cuts : ∀ (p q : ℕ → V) (k : ℕ → MissKind) (m : ℕ) (w : Sym2 V → ℝ), (∀ i < M, k i = .pair) → ∑ i ∈ Finset.range M, (doorWalksCut G p q o (2 * fullCutsBand * o) k (9 / 5 * o) i w + if i = m then 2 * fullCutsBand * o - o else 0) ≤
      2 * ∑ i ∈ Finset.range M, missCut G p q (9 / 5 * o) (fun _ => o) i w + M * (2 * fullCutsBand * o - o) + (2 * fullCutsBand * o - o) := fun p q k m w kp => by
    have e : ∑ i ∈ Finset.range M, doorWalksCut G p q o (2 * fullCutsBand * o) k (9 / 5 * o) i w = ∑ i ∈ Finset.range M, (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w + (2 * fullCutsBand * o - o)) :=
      Finset.sum_congr rfl fun i hi => by unfold doorWalksCut; rw [kp i (Finset.mem_range.1 hi)]; simp [fullCutsBonus]
    rw [Finset.sum_add_distrib, e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_ite_eq']
    split_ifs <;> linarith
  have t2 : 2 * fullCutsBand * o - o + (4 * fullCutsBand * o - 18 / 5 * o) ≤ 3 / 2 * o := by unfold fullCutsBand; linarith
  have se : ∀ w, ∑ i ∈ Finset.range (M + 1), (2 * Y i w - A i / 5000 - g i) = 2 * ∑ i ∈ Finset.range (M + 1), Y i w - (∑ i ∈ Finset.range (M + 1), A i) / 5000 - ∑ i ∈ Finset.range (M + 1), g i := fun w => by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_div]
  constructor
  · refine T.1.mono (fun _ h => h) subset_rfl fun w hw => le_trans ?_ (hf w)
    have a := (X.pays hB hw).2
    have b := cuts p q k j w kp
    rw [se]
    unfold doorBothLow missLow; linarith
  · refine T.2.mono (fun _ h => h) subset_rfl fun w hw => le_trans ?_ (hf w)
    have a := (X.pays hB hw).2
    have b := cuts (fun j => q (M - j)) (fun j => p (M - j)) (fun i => (k (M - 1 - i)).rev) (M - j) w kr
    have c := doorBoth_low_rev (G := G) (M := M) (p := p) (q := q) (o := o) (Y := fun _ _ => 0) (w := w)
    unfold missLow at c
    simp only [Finset.sum_const_zero, zero_add] at c
    rw [c] at b
    rw [se]
    unfold doorBothLow missLow; linarith

end Plans

/-! ## The round trips of a run of pairs, against closed tours -/

section Round

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {M N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ} {i j : ℕ}

/-- **What a cut costs there and back, beside a part that is left early**: as `doorRuns_cost_le`, with nearly `2 o` in place of `9/8 o`. -/
theorem doorNoFull_cost_le {x z m : ℝ} (o0 : 0 < o) (hx : o ≤ x) (hz : o ≤ z) (hx' : x ≤ 201 / 100 * o) (hz' : z ≤ 201 / 100 * o) (hm : min (min x z) (9 / 5 * o) ≤ m) :
    doorRunsCost o x z ≤ oneSidedMixRatio * (2 * m) ∧ doorRunsCost o x z ≤ oneSidedMixRatio * (x + z) - (oneSidedMixRatio * o - 3 / 400000 * o) := by
  have m0 : o ≤ m := le_trans (le_min (le_min hx hz) (by linarith)) hm
  unfold doorRunsCost oneSidedMixRatio
  rcases le_total x z with h | h
  · rw [min_eq_left h] at hm ⊢
    rw [max_eq_right h]
    rcases min_choice x (9 / 5 * o) with e | e <;> rw [e] at hm <;> split_ifs with c <;> (try rw [not_and_or, not_le, not_lt] at c) <;> (try rcases c with c | c) <;> constructor <;> linarith
  · rw [min_eq_right h] at hm ⊢
    rw [max_eq_left h]
    rcases min_choice z (9 / 5 * o) with e | e <;> rw [e] at hm <;> split_ifs with c <;> (try rw [not_and_or, not_le, not_lt] at c) <;> (try rcases c with c | c) <;> constructor <;> linarith

/-- In a cut that is a pair, every link is the least one at its port. -/
theorem doorNoFull_pair_port (X : DoorRunsCuts G lo hi N S p q o k) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hB : growthNodes N S ⊆ B) (hw : GrowthOk G B lo hi w) (hN : i < N) (kp : k i = .pair) {u v : V} (hu : u = p i ∨ u = q i) (hv : v = p (i + 1) ∨ v = q (i + 1)) (h : G.Adj u v) :
    oneSidedMixPort G p q o i w u = w s(u, v) := by
  refine (X.port hm hB hw hN hu).2 v hv h fun v' hv' h' => ?_
  have c := X.cut i hN
  rw [kp] at c
  obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := c
  rcases miss_port h1 hu with rfl | rfl <;> rcases miss_port h2 hv with rfl | rfl <;> rcases miss_port h2 hv' with rfl | rfl <;> first | exact le_rfl | contradiction

/-- **The payments of a run of pairs against closed tours**: what a cut costs there and back pays the walk, and `101/100 o` more pays the cut behind the turn. -/
theorem doorNoFull_pays (X : DoorRunsCuts G lo hi N S p q o k) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hB : growthNodes N S ⊆ B) (kp : ∀ i < N, k i = .pair) :
    (∀ i < N, i ≠ j → DoorRunsPays G B lo hi p q (fun w => doorRunsCut G p q o i w + if i = j then 101 / 100 * o else 0) (13 / 10 * o) i) ∧
      (j < N → ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' →
        w s(u, v) + w s(u', v') ≤ doorRunsCut G p q o j w + if j = j then 101 / 100 * o else 0) := by
  constructor
  · intro i hN ne w hw a a' ha y y' hy hy' h h' _ _
    beta_reduce
    rw [ite_eq_right ne, add_zero, ← doorNoFull_pair_port X hm hB hw hN (kp i hN) ha.left hy h, ← doorNoFull_pair_port X hm hB hw hN (kp i hN) ha.right hy' h']
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact doorRuns_cost_pay _ _ _
    · unfold doorRunsCut; rw [doorRuns_cost_symm]; exact doorRuns_cost_pay _ _ _
  · intro hN w hw u u' v v' hu hu' hv hv' h h'
    rw [← doorNoFull_pair_port X hm hB hw hN (kp j hN) hu hv h, ← doorNoFull_pair_port X hm hB hw hN (kp j hN) hu' hv' h']
    have a := (X.port hm hB hw hN (Or.inl rfl)).1
    have b := (X.port hm hB hw hN (Or.inr rfl)).1
    have c := (doorRuns_cost_pay o (oneSidedMixPort G p q o j w (p j)) (oneSidedMixPort G p q o j w (q j))).1
    simp only [ite_true]
    unfold doorRunsCut
    rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> linarith

/-- **The round trips of a run of pairs, with a ratio against closed tours**: the turn is in part `j`, and half of what the parts gain pays it, and `98/100 o` more is free. -/
theorem doorNoFull_round (X : DoorBothLink G lo hi M S p q o k) (kp : ∀ i < M, k i = .pair) (hj : j < M)
    (P : ∀ i ≤ M, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (turn : L j + g j ≤ (∑ i ∈ Finset.range (M + 1), g i) / 2 + 98 / 100 * o) :
    DoorBothRound G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have sub : ∀ i ≤ M, S i ⊆ growthNodes (M + 1) S := fun i hi => growth_sub (by omega) S
  have hBM : growthNodes M S ⊆ growthNodes (M + 1) S := fun v hv => by
    obtain ⟨i, hi', h⟩ := closed_nodes.1 hv
    exact sub i hi' h
  have Z := X.toDoorRunsCuts.rev X.opened
  have hmr : ∀ i ≤ M, q (M - i) ∈ S (M - i) ∧ p (M - i) ∈ S (M - i) := fun i _ => (X.mem _ (Nat.sub_le _ _)).symm
  have hBr : growthNodes M (fun j => S (M - j)) ⊆ growthNodes (M + 1) S := by rw [firstLinks_nodes_rev]; exact hBM
  have kr : ∀ i < M, (k (M - 1 - i)).rev = .pair := fun i hi => by rw [kp _ (by omega)]; rfl
  have sj : ∀ m, ∑ i ∈ Finset.range M, (if i = m then 101 / 100 * o else 0) ≤ 101 / 100 * o := fun m => by rw [Finset.sum_ite_eq']; split_ifs <;> linarith
  refine ⟨_, _, fun B hB => doorNoFull_loops X kp hB (fun i hi => (P i hi).2.run _ ((sub i hi).trans hB)) hj (doorNoFull_pays (j := j) X.toDoorRunsCuts X.mem (hBM.trans hB) kp).1 (doorNoFull_pays (j := M - j) Z hmr (hBr.trans hB) kr).1
    ((doorNoFull_pays (j := j) X.toDoorRunsCuts X.mem (hBM.trans hB) kp).2 hj) (doorNoFull_pays (j := M - j) Z hmr (hBr.trans hB) kr).2, fun w hw μ U E J => ?_⟩
  obtain ⟨x0, x1⟩ := X.bound hw le_rfl (Or.inr rfl) (Or.inl rfl) X.link
  have m0 : o ≤ min (w s(q M, p (M + 1))) (9 / 5 * o) := le_min x0 (by linarith)
  have key := doorBoth_ratio_any X (ρ := oneSidedMixRatio * o - 3 / 400000 * o) (c := 199 / 100 * o) (Yh := Yh) (κ := κ) (D := fun i w => Yh i w + κ i) (W := fun i => 2 * Y i w - A i / 5000 - g i / 2) (K := fun i => doorRunsCut G p q o i w)
    (K' := fun i => doorRunsCut G (fun j => q (M - j)) (fun j => p (M - j)) o i w) (by unfold oneSidedMixRatio; linarith) (by linarith) (fun i hi => (P i hi).2.low) hw (fun i hi => by
      obtain ⟨a, b, c, d⟩ := (P i hi).1
      have h := (P i hi).2.one w (port_row_sub (by omega) hw)
      unfold oneSidedMixRatio at h ⊢
      constructor <;> linarith)
    (fun i hN => doorNoFull_cost_le o0 (X.toDoorRunsCuts.port X.mem hBM hw hN (Or.inl rfl)).1.1 (X.toDoorRunsCuts.port X.mem hBM hw hN (Or.inr rfl)).1.1 (X.toDoorRunsCuts.port X.mem hBM hw hN (Or.inl rfl)).1.2 (X.toDoorRunsCuts.port X.mem hBM hw hN (Or.inr rfl)).1.2 (doorRuns_miss o0))
    (fun i hN => doorNoFull_cost_le o0 (Z.port hmr hBr hw hN (Or.inl rfl)).1.1 (Z.port hmr hBr hw hN (Or.inr rfl)).1.1 (Z.port hmr hBr hw hN (Or.inl rfl)).1.2 (Z.port hmr hBr hw hN (Or.inr rfl)).1.2 (doorRuns_miss o0)) (by
      unfold oneSidedMixRatio
      rcases min_choice (w s(q M, p (M + 1))) (9 / 5 * o) with h | h <;> rw [h] at m0 ⊢ <;> linarith) (by
      unfold oneSidedMixRatio; linarith) U E J
  have e : ∑ i ∈ Finset.range (M + 1), (2 * Y i w - A i / 5000 - g i / 2) = ∑ i ∈ Finset.range (M + 1), (2 * Y i w - A i / 5000 - g i) + (∑ i ∈ Finset.range (M + 1), g i) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at key
  simp only [Finset.sum_add_distrib]
  constructor <;> linarith [key.1, key.2, sj j, sj (M - j)]

end Round

/-! ## Long runs, with or without a full cut -/

section Long

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind}

/-- **What a part gains, whatever its numbers are**: enough for the third number of a block, and for its share of one turn. -/
theorem doorNoFull_gain_gap {L g κ : ℝ} (o0 : 0 < o) (h : OneSidedMixInv o L g κ) :
    165 / 10000000 * o + 15 / 1000000 * max 0 (-κ) + 1 / 1000000 * (L + g) ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  rcases max_choice 0 (-κ) with e | e <;> rw [e] <;> by_cases u : L ≤ 99 / 100 * o <;> linarith

/-- **The round trips of any two-door run**, against the least links, with the turn at the last cut that is no pair, or in part `j`. -/
theorem doorNoFull_trips_any (X : DoorBothLink G lo hi M S p q o k) (bonus : ∑ j ∈ Finset.range M, fullCutsBonus (k j) = 0) {B : Finset V} {A L g : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {j : ℕ} (hB : growthNodes (M + 1) S ⊆ B) (P : ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hj : j < M) (u0 : 0 ≤ L j + g j) {f : (Sym2 V → ℝ) → ℝ}
    (hf : ∀ w, 2 * doorBothLow G M p q o Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), g j + (1 + 1 / 5000000000) * (M * o) + (L j + g j) + 5 * o ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes (M + 1) S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) f := by
  have o0 := X.pos
  have b1 : M * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o) := by unfold fullCutsBand; ring
  have b2 : 4 * fullCutsBand * o - 18 / 5 * o = (2 / 5 + 1 / 2500000000) * o := by unfold fullCutsBand; ring
  by_cases np : ∃ f < M, k f ≠ .pair
  · refine doorBoth_trips X hB P np fun w => le_trans ?_ (hf w)
    rw [b1, b2, bonus]; linarith
  · refine doorNoFull_trips X (fun i hi => by_contra fun h => np ⟨i, hi, h⟩) hB P hj fun w => le_trans ?_ (hf w)
    rw [b1]; linarith

omit [DecidableEq V] in
/-- Only full cuts have a bonus. -/
theorem doorNoFull_bonus (full : ¬ ∃ f < M, k f = .full) : ∑ j ∈ Finset.range M, fullCutsBonus (k j) = 0 := Finset.sum_eq_zero fun j hj => by
  have : k j ≠ .full := fun e => full ⟨j, Finset.mem_range.1 hj, e⟩
  revert this; cases k j <;> simp [fullCutsBonus]

/-- The round trips of any two-door run, against closed tours. -/
theorem doorNoFull_round_any (X : DoorBothLink G lo hi M S p q o k) {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ} {j : ℕ} (hj : j < M)
    (P : ∀ i ≤ M, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (turn : L j + g j ≤ (∑ i ∈ Finset.range (M + 1), g i) / 2 + 98 / 100 * o) :
    DoorBothRound G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) := by
  by_cases np : ∃ f < M, k f ≠ .pair
  · exact doorBoth_round X np fun i hi => (P i hi).2
  · exact doorNoFull_round X (fun i hi => by_contra fun h => np ⟨i, hi, h⟩) hj P turn

/-- **A two-door run with a single link behind it is a block if it has at least `10^10` cuts**, whatever its cuts are: all may be pairs.  Parts of any depth. -/
theorem doorNoFull_block (X : DoorBothLink G lo hi M S p q o k) (big : 10 ^ 10 ≤ M) (P : ∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) : OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  have o0 := X.pos
  by_cases full : ∃ f < M, k f = .full
  · exact doorNoFull_full X full P
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', W, κ0⟩ := doorBoth_choose P
  have inv := fun j (hj : j ∈ Finset.range (M + 1)) => (W j (by have := Finset.mem_range.1 hj; omega)).1
  have run : ∀ {B}, growthNodes (M + 1) S ⊆ B → ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub (by omega) S).trans hB)
  have bonus := doorNoFull_bonus full
  have big' : (10 : ℝ) ^ 10 ≤ M := by exact_mod_cast big
  have Mo : 10 ^ 10 * o ≤ M * o := mul_le_mul_of_nonneg_right big' o0.le
  -- the part where the robot turns: its round trip is the cheapest
  obtain ⟨j, hj, least⟩ := Finset.exists_min_image (Finset.range M) (fun i => L i + g i) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hj := Finset.mem_range.1 hj
  obtain ⟨u, hu⟩ : ∃ u, u = L j + g j := ⟨_, rfl⟩
  have pos := fun i hi => (show 0 ≤ g i ∧ 0 ≤ L i by obtain ⟨a, b, -, -⟩ := inv i hi; exact ⟨by linarith, a⟩)
  have u0 : 0 ≤ u := by have := pos j (Finset.mem_range.2 (by omega)); linarith [this.1, this.2]
  have share : ∀ f : ℕ → ℝ, (∀ i ∈ Finset.range (M + 1), 0 ≤ f i) → ∀ c : ℝ, (∀ i ∈ Finset.range M, c ≤ f i) → M * c ≤ ∑ i ∈ Finset.range (M + 1), f i := fun f f0 c hc => by
    have := Finset.card_nsmul_le_sum _ _ _ hc
    rw [Finset.card_range, nsmul_eq_mul] at this
    rw [Finset.sum_range_succ]
    linarith [f0 M (Finset.mem_range.2 (Nat.lt_succ_self M))]
  have h1 := share (fun i => L i + g i) (fun i hi => add_nonneg (pos i hi).2 (pos i hi).1) u fun i hi => by rw [hu]; exact least i hi
  have h2 := share (fun i => max 0 (L i + g i - 23 / 20 * o)) (fun i _ => le_max_left _ _) (u - 23 / 20 * o) fun i hi => (sub_le_sub_right (by rw [hu]; exact least i hi) _).trans (le_max_right _ _)
  have h3 : ∑ i ∈ Finset.range (M + 1), (L i + g i) ≤ 50001 * ∑ i ∈ Finset.range (M + 1), g i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => by obtain ⟨a, b, -, -⟩ := inv i hi; linarith
  have uM : 10 ^ 10 * u ≤ M * u := mul_le_mul_of_nonneg_right big' u0
  have Q0 : 0 ≤ ∑ i ∈ Finset.range (M + 1), g i := Finset.sum_nonneg fun i hi => (pos i hi).1
  have trips : ∀ B, growthNodes (M + 1) S ⊆ B → ∀ f : (Sym2 V → ℝ) → ℝ, (∀ w, 2 * doorBothLow G M p q o Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), g j + (1 + 1 / 5000000000) * (M * o) + u + 5 * o ≤ f w) →
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes (M + 1) S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p (M + 1)) (growthNodes (M + 1) S) f := fun B hB f hf =>
    doorNoFull_trips_any X bonus hB (run hB) hj (hu ▸ u0) (hu ▸ hf)
  have round := doorNoFull_round_any X hj W (by rw [← hu]; linarith)
  by_cases hl : ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i ≤ M * o / 400
  · exact doorNoFull_long X (by omega) W κ0 (by rw [bonus]; positivity) hl (fun B hB => trips B hB _ fun w => by linarith) round
  have hl := not_le.1 hl
  have c1 : ∀ c : ℝ, ∑ _j ∈ Finset.range (M + 1), c * o = c * (M * o + o) := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have s1 := Finset.sum_le_sum fun j hj => doorNoFull_gain o0 (inv j hj)
  have s2 := Finset.sum_le_sum fun j hj => doorNoFull_gain_gap o0 (inv j hj)
  have s4 : 0 ≤ ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) := Finset.sum_nonneg fun j _ => le_max_left _ _
  have s5 : ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) ≤ M * o + o := by
    have := Finset.sum_le_sum fun j hj => (max_le (by linarith) (by linarith [(inv j hj).2.2.2]) : max 0 (-κ j) ≤ 1 * o)
    rw [c1] at this; linarith
  simp only [Finset.sum_add_distrib, c1, ← Finset.mul_sum] at s1 s2 h1 h3
  have s3 : 0 ≤ ∑ i ∈ Finset.range (M + 1), max 0 (L i + g i - 23 / 20 * o) := Finset.sum_nonneg fun j _ => le_max_left _ _
  have h2' : u - 23 / 20 * o ≤ 1 / 10 ^ 10 * ∑ i ∈ Finset.range (M + 1), max 0 (L i + g i - 23 / 20 * o) := by
    by_cases c : 0 ≤ u - 23 / 20 * o
    · have := mul_le_mul_of_nonneg_right big' c
      linarith
    · linarith
  refine doorBoth_make_low X (by omega) W κ0 (g' := ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) - u - 1 / 10000000000 * (M * o + o))
    (C := max 0 ((1 + 1 / 5000000000) * (M * o) + u + 5 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o))) (fun B hB => doorNoFull_light X hB (run hB) hj.le fun w => by
      rw [← hu]
      have : max o u - o ≤ u := by rcases max_choice o u with e | e <;> rw [e] <;> linarith
      linarith)
    (fun B hB => trips B hB _ fun w => ?_) round (le_max_left _ _) ?_ ?_
  · have := le_max_right 0 ((1 + 1 / 5000000000) * (M * o) + u + 5 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o))
    linarith
  all_goals
    rcases max_choice 0 ((1 + 1 / 5000000000) * (M * o) + u + 5 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o)) with e | e <;> rw [e] <;> linarith

/-- **A part with a cheap round trip**, beside cuts that weigh at least `H`: `OneSidedMixGood` with `L + g ≤ 98/100 H`. -/
def DoorNoFullCheap (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H : ℝ) : Prop :=
  ∃ A Ah L g κ Y Yh F R R', (OneSidedMixInv H L g κ ∧ L + g ≤ 98 / 100 * H) ∧ OneSidedMixPiece G lo hi S p q (9 / 8 * H) A Ah L g (max 0 κ) κ Y Yh F R R'

/-- **A two-door run with a single link behind it is a block at every length `M ≥ 1`, whatever its cuts are, if one of the parts `0, …, M - 1` has a cheap round trip**: the robot turns there for nothing. -/
theorem doorNoFull_cheap {j : ℕ} (X : DoorBothLink G lo hi M S p q o k) (P : ∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) (hj : j < M) (hc : DoorNoFullCheap G lo hi (S j) (p j) (q j) o) : OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
  have o0 := X.pos
  by_cases full : ∃ f < M, k f = .full
  · exact doorNoFull_full X full P
  have bonus := doorNoFull_bonus full
  have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', (i ≤ M → OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R') ∧ (M < i → κ = 0) ∧ (i = j → L + g ≤ 98 / 100 * o) := fun i => by
    rcases Nat.lt_or_ge M i with h | h
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h' => absurd h' (by omega), fun _ => rfl, fun e => absurd e (by omega)⟩
    · by_cases e : i = j
      · subst e
        obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := hc
        exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I.1, Q⟩, fun h' => absurd h' (by omega), fun _ => I.2⟩
      · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := P i h
        exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I, Q⟩, fun h' => absurd h' (by omega), fun h' => absurd h' e⟩
  choose A Ah L g κ Y Yh F R R' H using all
  have W := fun i hi => (H i).1 hi
  have κ0 : κ (M + 1) = 0 := (H (M + 1)).2.1 (Nat.lt_succ_self M)
  have hu : L j + g j ≤ 98 / 100 * o := (H j).2.2 rfl
  have inv := fun j (hj : j ∈ Finset.range (M + 1)) => (W j (by have := Finset.mem_range.1 hj; omega)).1
  have run : ∀ {B}, growthNodes (M + 1) S ⊆ B → ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub (by omega) S).trans hB)
  have pos := fun i hi => (show 0 ≤ g i ∧ 0 ≤ L i by obtain ⟨a, b, -, -⟩ := inv i hi; exact ⟨by linarith, a⟩)
  have u0 : 0 ≤ L j + g j := by have := pos j (Finset.mem_range.2 (by omega)); linarith [this.1, this.2]
  have M1 : 1 * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ M)) o0.le
  have Q0 : 0 ≤ ∑ i ∈ Finset.range (M + 1), g i := Finset.sum_nonneg fun i hi => (pos i hi).1
  have l0 : ∀ i ∈ Finset.range (M + 1), 0 ≤ doorNoFullLoss o L g κ i := fun i hi => by
    have := (pos i hi).2
    unfold doorNoFullLoss; split_ifs <;> linarith
  have L0 := Finset.sum_nonneg l0
  have round := doorNoFull_round_any X hj W (by linarith)
  have small : ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i ≤ M * o / 400 → M * o ≤ 1000000 * o ∨ OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := fun hl => by
    rcases Nat.lt_or_ge M 1000000 with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) o0.le)
    · refine Or.inr (doorNoFull_long X h W κ0 (by rw [bonus]; positivity) hl (fun B hB => doorNoFull_trips_any X bonus hB (run hB) hj u0 fun w => by linarith) round)
  have size : M * o ≤ 1000000 * o ∨ M * o / 400 < ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i ∨ OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) := by
    by_cases hl : ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i ≤ M * o / 400
    · exact (small hl).imp_right Or.inr
    · exact Or.inr (Or.inl (not_le.1 hl))
  rw [← or_assoc] at size
  refine size.elim (fun size => ?_) id
  have c1 : ∀ c : ℝ, ∑ _j ∈ Finset.range (M + 1), c * o = c * (M * o + o) := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have extra : ∀ c : ℝ, ∑ i ∈ Finset.range (M + 1), (if i = j then c else 0) = c := fun c => by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
  -- the part with the cheap round trip gains `1/100 o` more than its share
  have s1 := Finset.sum_le_sum fun i hi => (show (2 / 100000 - 24 / 100000000000) * o + 5 / 10000000 * doorNoFullLoss o L g κ i + (if i = j then 1 / 100 * o else 0) ≤ rowLengthsGain o (2 * fullCutsBand * o) (L i) (g i) + 2 / 100000 * g i by
    split_ifs with e
    · subst e
      obtain ⟨-, g2⟩ := rowLengths_gain_ge o (L i) (g i)
      obtain ⟨p1, p2⟩ := pos i hi
      have : doorNoFullLoss o L g κ i ≤ L i / 2 + 13 / 10 * o := by unfold doorNoFullLoss; split_ifs <;> linarith
      linarith
    · have := doorNoFull_gain o0 (inv i hi)
      linarith [le_max_left 0 (L i + g i - 23 / 20 * o)])
  have s2 := Finset.sum_le_sum fun i hi => (show 165 / 10000000 * o + 15 / 1000000 * max 0 (-κ i) + (if i = j then 1 / 100 * o else 0) ≤ rowLengthsGain o (2 * fullCutsBand * o) (L i) (g i) by
    obtain ⟨p1, p2⟩ := pos i hi
    split_ifs with e
    · subst e
      obtain ⟨-, g2⟩ := rowLengths_gain_ge o (L i) (g i)
      have : max 0 (-κ i) ≤ o := max_le o0.le (by linarith [(inv i hi).2.2.2])
      linarith
    · have := doorNoFull_gain_gap o0 (inv i hi)
      linarith)
  have s4 : 0 ≤ ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) := Finset.sum_nonneg fun j _ => le_max_left _ _
  simp only [Finset.sum_add_distrib, c1, extra, ← Finset.mul_sum] at s1 s2
  refine doorBoth_make_low X (by omega) W κ0 (g' := ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) - 1 / 10000000000 * (M * o + o))
    (C := max 0 ((1 + 1 / 5000000000) * (M * o) + 6 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o))) (fun B hB => doorNoFull_light X hB (run hB) hj.le fun w => by rw [max_eq_left (by linarith)]; linarith)
    (fun B hB => doorNoFull_trips_any X bonus hB (run hB) hj u0 fun w => ?_) round (le_max_left _ _) ?_ ?_
  · have := le_max_right 0 ((1 + 1 / 5000000000) * (M * o) + 6 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o))
    linarith
  all_goals
    rcases max_choice 0 ((1 + 1 / 5000000000) * (M * o) + 6 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o)) with e | e <;> rw [e] <;> rcases size with size | size <;> linarith

end Long

/-! ## Runs in which one part is a single link -/

section Link

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o : ℝ}

/-- **A single link has a cheap round trip** beside cuts at least `9/5` as heavy.  The plans and the proof are those of `oneSidedMix_link`; that theorem hides its numbers, and here `L + g = o` is needed. -/
theorem doorNoFull_link_cheap {c h : V} {H : ℝ} (hab : G.Adj c h) (o0 : 0 < o) (h1 : o ≤ lo s(c, h)) (h2 : hi s(c, h) ≤ 2 * fullCutsBand * o) (hH : 9 / 5 * o ≤ H) : DoorNoFullCheap G lo hi {c, h} c h H := by
  have ne := hab.ne
  have mc : c ∈ ({c, h} : Finset V) := by simp
  have mh : h ∈ ({c, h} : Finset V) := by simp
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have bd : ∀ {B}, {c, h} ⊆ B → ∀ {w}, GrowthOk G B lo hi w → o ≤ w s(c, h) ∧ w s(c, h) ≤ 2 * o + 2 / 10000000000 * o := fun hB w hw => by
    have := hw c h ⟨hab, hB mc, hB mh⟩
    exact ⟨h1.trans this.1, oneSidedMix_band (this.2.trans h2)⟩
  have num : ∀ {w : Sym2 V → ℝ}, o ≤ w s(c, h) → o ≤ min (w s(c, h)) (9 / 5 * o) ∧ min (w s(c, h)) (9 / 5 * o) ≤ w s(c, h) ∧ min (w s(c, h)) (9 / 5 * o) ≤ 9 / 5 * o ∧ (min (w s(c, h)) (9 / 5 * o) = w s(c, h) ∨ min (w s(c, h)) (9 / 5 * o) = 9 / 5 * o) := fun hw =>
    ⟨le_min hw (by linarith), min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  have go : ∀ {B Kn}, {c, h} ⊆ B → GrowthPlan G B Kn c h {c, h} fun w => w s(c, h) := fun hB => oneSidedNest_cross ⟨hab, hB mc, hB mh⟩
  have hom : ∀ {B Kn}, {c, h} ⊆ B → GrowthPlan G B Kn h c {c, h} fun w => w s(c, h) := fun {B Kn} hB => by
    have := oneSidedNest_cross (Kn := Kn) (⟨hab.symm, hB mh, hB mc⟩ : BranchLink G B h c)
    rwa [Finset.pair_comm, Sym2.eq_swap] at this
  have cost : ∀ {w μ}, GrowthOk G {c, h} lo hi w → ClosedUse G {c, h} c h μ → closedCost {c, h} μ w = closedDeg {c, h} μ c * w s(c, h) := fun {w μ} hw U => by
    have z1 := oneSidedNest_loop U mc
    have z2 := oneSidedNest_loop U mh
    unfold closedCost closedDeg
    rw [Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, z1, z2, Sym2.eq_swap (a := h) (b := c)]
    push_cast; ring
  have joined : ∀ {μ}, ClosedUse G {c, h} c h μ → ClosedJoin {c, h} c h μ → closedDeg {c, h} μ c ≠ 0 := fun {μ} U J h0 => by
    have := J {c} (by simp) (fun x hx y hy _ => by
      rw [Finset.mem_singleton] at hx; subst hx
      exact Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (f := fun y => μ s(x, y)) (fun _ _ => Nat.zero_le _) hy)) (Finset.mem_singleton_self c)
    exact ne (Finset.mem_singleton.1 this).symm
  have off : ClosedPart G lo hi {c, h} c h (fun w => min (w s(c, h)) (9 / 5 * o)) (fun w => min (w s(c, h)) (9 / 5 * o) + max 0 (-(9 / 5 * o))) fun w => min (w s(c, h)) (9 / 5 * o) + -(9 / 5 * o) := by
    rw [max_eq_left (by linarith : -(9 / 5 * o) ≤ 0)]
    refine ⟨mc, mh, fun w hw μ U O => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩ <;> obtain ⟨a1, a2⟩ := bd subset_rfl hw <;> obtain ⟨b1, b2, b3, -⟩ := num a1 <;> rw [cost hw U]
    · have := oneSidedNest_pass O.pos (by linarith : 0 ≤ w s(c, h))
      push_cast at *; linarith
    · have := joined U J
      have := oneSidedNest_pass (by rw [Nat.even_iff] at E; omega : 2 ≤ closedDeg {c, h} μ c) (by linarith : 0 ≤ w s(c, h))
      push_cast at *; linarith
    · have : 0 ≤ (closedDeg {c, h} μ c : ℝ) * w s(c, h) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
  have trip : ∀ w, GrowthOk G {c, h} lo hi w → ∀ μ, ClosedUse G {c, h} c h μ → Even (closedDeg {c, h} μ c) → ClosedJoin {c, h} c h μ → 2 * w s(c, h) ≤ oneSidedMixRatio * closedCost {c, h} μ w := fun w hw μ U E J => by
    obtain ⟨a1, a2⟩ := bd subset_rfl hw
    have := joined U J
    have := oneSidedNest_pass (by rw [Nat.even_iff] at E; omega : 2 ≤ closedDeg {c, h} μ c) (by linarith : 0 ≤ w s(c, h))
    rw [cost hw U, eβ]
    push_cast at *; linarith
  have loop1 : ∀ B, {c, h} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) c c {c, h} fun w => 2 * w s(c, h) := fun B hB => oneSidedNest_then (go hB) (hom hB) (fun v hv => Or.inl hv) fun w _ => by linarith
  have loop2 : ∀ B, {c, h} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) h h {c, h} fun w => 2 * w s(c, h) := fun B hB => oneSidedNest_then (hom hB) (go hB) (fun v hv => Or.inl hv) fun w _ => by linarith
  refine ⟨o / 100, o / 100, 1 / 2 * o, 1 / 2 * o, -(9 / 5 * o), fun w => min (w s(c, h)) (9 / 5 * o), fun w => min (w s(c, h)) (9 / 5 * o), fun w => w s(c, h), fun w => 2 * w s(c, h), fun w => 2 * w s(c, h),
    ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩, fun B hB => ⟨mc, mh, by linarith, by unfold threeW; linarith, by linarith, (go hB).mono (fun _ h => h) subset_rfl fun w hw => ?_,
      (hom hB).mono (fun _ h => h) subset_rfl fun w hw => ?_, (loop1 B hB).mono (fun _ h => h) subset_rfl fun w hw => ?_, (loop2 B hB).mono (fun _ h => h) subset_rfl fun w hw => ?_⟩, off, fun w hw => ?_, off, by linarith, fun w hw => ?_, fun w _ => le_rfl, fun w hw => ?_,
    fun B hB => go hB, fun B hB => hom hB, fun w hw => ?_, fun w hw μ U E => ?_, loop1, loop2, trip, trip⟩
  · obtain ⟨a1, a2⟩ := bd hB hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rw [threeRow_thru]; rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd hB hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rw [threeRow_thru]; rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd hB hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd hB hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rw [eβ]; linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rw [eβ]; rcases b4 with e | e <;> rw [e] <;> linarith
  · obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    have : 0 ≤ (closedDeg {c, h} μ c : ℝ) * w s(c, h) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [cost hw U, eβ]; linarith

/-- **A two-door run with a single link behind it is a block at every length, whatever its cuts are, if one of its parts `0, …, M - 1` is a single link** with an interval in `[o', t']`, `o' ≤ 5/9 o`: also if all cuts are pairs. -/
theorem doorNoFull_links {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {k : ℕ → MissKind} {j : ℕ} {o' : ℝ} (X : DoorBothLink G lo hi M S p q o k) (P : ∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) (hj : j < M)
    (e : S j = {p j, q j}) (h : G.Adj (p j) (q j)) (o0 : 0 < o') (h1 : o' ≤ lo s(p j, q j)) (h2 : hi s(p j, q j) ≤ 2 * fullCutsBand * o') (ho : 9 / 5 * o' ≤ o) : OneSidedMixBlock G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) (6 / 100000 * o) :=
  doorNoFull_cheap X P hj (by rw [e]; exact doorNoFull_link_cheap h o0 h1 h2 ho)

end Link

/-! ## Rows, trees and levels -/

section Rows

/-- **The condition of this file on a two-door run**: a full cut, or at least `10^10` cuts. -/
theorem doorNoFull_fits : DoorBothFits fun M f => 0 < f ∨ 10 ^ 10 ≤ M := fun {_ _ _ _ _ _ _ _ _ _ k} X _ P h => by
  rcases h with h | h
  · obtain ⟨f, hf, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact doorNoFull_full X ⟨f, Finset.mem_range.1 hf, by cases u : k f <;> rw [u] at e <;> first | rfl | exact absurd rfl e⟩ P
  · exact doorNoFull_block X h P

/-- **The order of the cuts of a row**: as `DoorBothOrder`, but its field `full` is replaced by `rich`: a run with a door at both ends has a full cut, or at least `10^10` cuts of any kinds.  The field `link` is that of `DoorBothOrder`. -/
abbrev DoorNoFullOrder : ℕ → (ℕ → MissKind) → Prop := DoorBothOrderOf fun M f => 0 < f ∨ 10 ^ 10 ≤ M

/-- `DoorBothOrder` implies it. -/
theorem doorNoFull_order {M : ℕ} {k : ℕ → MissKind} (h : DoorBothOrder M k) : DoorNoFullOrder M k := ⟨fun i j hj r => Or.inl (h.full i j hj r).1, h.link⟩

/-- **It is enough for all layers above a row.** -/
theorem doorNoFull_sound : DoorPairsSound DoorNoFullOrder := doorBoth_sound_of doorNoFull_fits

/-- **Trees of rows, at growth at least `9/5`**, with runs that have a door at both ends as in `DoorNoFullOrder`: the box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorNoFull_tree {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorNoFullOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorPairs_tree_of doorNoFull_sound h

/-- **Every tree of `EstimatesDoorBoth` is a tree of this file.** -/
theorem doorNoFull_tree_both {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorBothOrder o X) : DoorPairsTree DoorNoFullOrder o X := h.mono fun _ _ => doorNoFull_order

/-- **Levels, any depth, rows of any lengths, any growth `≥ 9/5`.** -/
theorem doorNoFull_levels {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels DoorNoFullOrder o n X) : FullCutsSolved n X := doorPairs_levels_of doorNoFull_sound h0 h1 h

/-- **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`.** -/
theorem doorNoFull_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (DoorPairsNested DoorNoFullOrder I.known ∨ OneSidedNestAll I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 :=
  doorPairs_no_family_of doorNoFull_sound h

/-- **Rows without `out` cuts, or without `into` cuts**, whose two-door runs have a full cut or at least `10^10` cuts, are patterns of this file. -/
theorem doorNoFull_pattern {M : ℕ} {κ : ℕ → MissKind} (h0 : κ 0 = .full) (hM : κ M = .full) (side : (∀ i ≤ M, κ i ≠ .out) ∨ ∀ i ≤ M, κ i ≠ .into)
    (rich : ∀ i j, j ≤ M → DoorBothRun κ i j → 0 < doorBothCount κ i j ∨ 10 ^ 10 ≤ j - (i + 1)) : DoorPairsPattern DoorNoFullOrder M κ := by
  refine ⟨fun i hi => ?_, rich, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inl h0
    · rcases Nat.lt_or_ge i M with u | u
      · exact Or.inr (Or.inr (Or.inr ⟨i0, u⟩))
      · obtain rfl : i = M := by omega
        exact Or.inl hM
  · rcases side with s | s
    · refine ⟨fun _ => false, fun i j hj r => ?_⟩
      rw [ite_eq_right Bool.false_ne_true]
      exact ⟨Or.inl (r.2.1.resolve_right (s j hj)), fun _ _ _ => rfl⟩
    · refine ⟨fun _ => true, fun i j hj r => ?_⟩
      rw [ite_eq_left rfl]
      exact Or.inl (r.1.resolve_right (s i (by have := r.2.2.1; omega)))

/-- The cuts of a row in which every `m + 2`nd inner cut is a single link, the first cut of each run behind such a link has the kind `z`, and all other inner cuts are pairs. -/
def doorNoFullRepeat (z : MissKind) (m M i : ℕ) : MissKind := if i = 0 ∨ i = M then .full else if i % (m + 2) = 0 then .one else if i % (m + 2) = 1 then z else .pair

/-- **Runs of pairs between two single links, any number of times in a row**: `n + 1` runs with `m + 1` cuts each, all of them pairs but the first one, which has the kind `z`.  The row is a pattern of this file
if `z` is full (item (2), every length), or if the runs have at least `10^10` cuts (item (1); with `z = .pair` all cuts are pairs).  If `z` is not full, or the runs have more than `1001000` cuts, it is no pattern of `EstimatesDoorBoth`. -/
theorem doorNoFull_repeat (z : MissKind) (hz : ThreeOpen z) (m n : ℕ) :
    (z = .full ∨ 10 ^ 10 ≤ m + 1 → DoorPairsPattern DoorNoFullOrder ((n + 3) * (m + 2)) (doorNoFullRepeat z m ((n + 3) * (m + 2)))) ∧
      (∀ r < n + 1, DoorBothRun (doorNoFullRepeat z m ((n + 3) * (m + 2))) ((r + 1) * (m + 2)) ((r + 2) * (m + 2))) ∧
      (z ≠ .full ∨ 1001000 < m + 1 → ¬ DoorPairsPattern DoorBothOrder ((n + 3) * (m + 2)) (doorNoFullRepeat z m ((n + 3) * (m + 2)))) := by
  obtain ⟨T, hT⟩ : ∃ T, T = (n + 3) * (m + 2) := ⟨_, rfl⟩
  have T3 : 3 * (m + 2) ≤ T := by rw [hT]; exact Nat.mul_le_mul_right _ (by omega)
  have TT : T % (m + 2) = 0 := by rw [hT]; exact Nat.mul_mod_left _ _
  rw [← hT]
  have inner : ∀ i, 0 < i → i < T → doorNoFullRepeat z m T i = if i % (m + 2) = 0 then .one else if i % (m + 2) = 1 then z else .pair := fun i h1 h2 => ite_eq_right (by omega)
  have kinds : ∀ i, (doorNoFullRepeat z m T i = .one ∧ 0 < i ∧ i % (m + 2) = 0) ∨ ThreeOpen (doorNoFullRepeat z m T i) := fun i => by
    unfold doorNoFullRepeat
    split_ifs with a b c
    exacts [Or.inr (Or.inl rfl), Or.inl ⟨rfl, by omega, b⟩, Or.inr hz, Or.inr (by unfold ThreeOpen; simp)]
  have no : ∀ {κ}, ThreeOpen κ → κ ≠ .one ∧ κ ≠ .into ∧ κ ≠ .out := fun h => by rcases h with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> exact fun e => by cases e
  have no' : ∀ i, doorNoFullRepeat z m T i ≠ .into ∧ doorNoFullRepeat z m T i ≠ .out := fun i => by
    rcases kinds i with h | h
    · rw [h.1]; exact ⟨(by simp), (by simp)⟩
    · exact (no h).2
  have at0 : ∀ i, doorNoFullRepeat z m T i = .one → 0 < i ∧ i % (m + 2) = 0 := fun i h => ((kinds i).resolve_right fun c => (no c).1 h).2
  have run : ∀ r < n + 1, DoorBothRun (doorNoFullRepeat z m T) ((r + 1) * (m + 2)) ((r + 2) * (m + 2)) := fun r hr => by
    have a : (r + 2) * (m + 2) = (r + 1) * (m + 2) + (m + 2) := by ring
    have b : (r + 2) * (m + 2) + (m + 2) ≤ T := by rw [hT, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have c : 0 < (r + 1) * (m + 2) := Nat.mul_pos (by omega) (by omega)
    have one : ∀ s, 0 < s * (m + 2) → s * (m + 2) < T → doorNoFullRepeat z m T (s * (m + 2)) = .one := fun s h1 h2 => by rw [inner _ h1 h2]; exact ite_eq_left (Nat.mul_mod_left _ _)
    refine ⟨Or.inl (one _ c (by omega)), Or.inl (one _ (by omega) (by omega)), by omega, fun l h1 h2 => (kinds l).resolve_left fun h => ?_⟩
    obtain ⟨s, rfl⟩ := Nat.dvd_of_mod_eq_zero h.2.2
    rw [Nat.mul_comm (m + 2)] at h1 h2
    have := Nat.lt_of_mul_lt_mul_right h1
    have := Nat.lt_of_mul_lt_mul_right h2
    omega
  refine ⟨fun h => doorNoFull_pattern (ite_eq_left (Or.inl rfl)) (ite_eq_left (Or.inr rfl)) (Or.inl fun i _ => (no' i).2) fun i j hj r => ?_, run, fun h b => ?_⟩
  · obtain ⟨i0, im⟩ := at0 i (r.1.resolve_right (no' i).1)
    have ij := r.2.2.1
    rcases h with rfl | h
    · left
      have e : doorNoFullRepeat .full m T (i + 1 + 0) = .full := by
        rw [Nat.add_zero, inner _ (by omega) (by omega), Nat.add_mod, im, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]; rfl
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun n => doorBothOne (doorNoFullRepeat .full m T (i + 1 + n))) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : 0 < j - (i + 1))))
      rw [e]; exact Nat.one_pos
    · right
      have jm : j % (m + 2) = 0 := (at0 j (r.2.1.resolve_right (no' j).2)).2
      obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero im
      obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero jm
      have : a < b := Nat.lt_of_mul_lt_mul_left (by omega : (m + 2) * a < (m + 2) * b)
      have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt this)
      rw [Nat.mul_succ] at this
      omega
  · have b1 : 2 * (m + 2) ≤ T := by omega
    obtain ⟨c1, c2⟩ := b.order.full ((0 + 1) * (m + 2)) ((0 + 2) * (m + 2)) (by omega) (run 0 (by omega))
    have len : (0 + 2) * (m + 2) - ((0 + 1) * (m + 2) + 1) = m + 1 := by omega
    have cnt : doorBothCount (doorNoFullRepeat z m T) ((0 + 1) * (m + 2)) ((0 + 2) * (m + 2)) = doorBothOne z := by
      rw [doorBothCount, len]
      have e : ∀ l ∈ Finset.range (m + 1), doorBothOne (doorNoFullRepeat z m T ((0 + 1) * (m + 2) + 1 + l)) = if l = 0 then doorBothOne z else 0 := fun l hl => by
        have := Finset.mem_range.1 hl
        have e : ((0 + 1) * (m + 2) + 1 + l) % (m + 2) = 1 + l := by
          rw [show (0 + 1) * (m + 2) + 1 + l = (1 + l) + (m + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [inner _ (by omega) (by omega), e, ite_eq_right (by omega)]
        by_cases c : l = 0
        · rw [ite_eq_left c, ite_eq_left (by omega)]
        · rw [ite_eq_right c, ite_eq_right (by omega)]; rfl
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (Nat.succ_pos m))]
    rw [cnt] at c1 c2
    rw [len] at c2
    have : doorBothOne z ≤ 1 := (doorBoth_one_bonus z).2
    rcases h with h | h
    · rcases hz with rfl | rfl | rfl
      · exact h rfl
      all_goals exact absurd c1 (by decide)
    · omega

/-- **The new rows occur at every depth**: for every `n`, and every pattern `κ` of this file (`doorNoFull_pattern`, `doorNoFull_repeat`) in a row of `M` rows of `M` boxes, there is a box of level `n + 2` in which every one of these rows, and the row of the rows, has the cuts `κ`.  It is an instance with `ϑ = 2`, and it is solved. -/
theorem doorNoFull_exists {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) {κ : ℕ → MissKind} (h : DoorPairsPattern DoorNoFullOrder M κ) :
    ∃ Y : Fin M → Fin M → GrowthBox, (∀ j i, DoorPairsLevels DoorNoFullOrder o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) :=
  doorPairs_exists_of doorNoFull_sound h0 h1 n hM (fun _ => M) (fun _ => hM) (fun _ => κ) (fun _ => h) h

end Rows

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorNoFull
