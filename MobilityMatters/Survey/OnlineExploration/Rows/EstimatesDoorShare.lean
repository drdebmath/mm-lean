module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorNoFull

@[expose] public section

/-!
# Online exploration, variant `estimates`: chains of two-door runs that share single links, at `ϑ = 2`

Hub task #7683 (continues #7675, `EstimatesDoorNoFull`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

A cut is *open* if it is full, a pair or has three links.  A *two-door run* (`DoorBothRun`) has two parts or more, open cuts between them, and a door at both ends.  `EstimatesDoorBoth` and `EstimatesDoorNoFull` ask that each such run has a single link of its own beside it.
Here `n + 1` runs may have only `n` single links, the ones between them: the chain begins behind an `into` cut and ends before an `out` cut.  `o` is the lower end of the cuts, `2 (1 + 10^-10) o` the upper end, `M` the number of cuts of a run.

## Results

1. **A chain of two runs or more is a block, with the reserve `96/100 o` for every number of runs** (`doorShare_chain`, `doorShare_chain_block`), if each run has a full cut, or at least `10^10` cuts of any kinds.  Parts of any depth, runs of any lengths, which may differ.
2. **A run without a single link beside it owes little** (`doorShare_full`, `doorShare_many`): at most `1/100 o` on a walk and `1/5 o` on a round trip (`DoorShareRun`), under the same condition.
3. **Rows, trees and levels** (`DoorShareOrder`, `doorShare_sound`, `doorShare_tree`, `doorShare_levels`): `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, a constant that does not depend on the number of runs, their length or the depth, at any growth `≥ 9/5`.
   It is enough that each two-door run has *some* single link beside it, in front of it or behind it (`DoorShareOrderOf.beside`).  All trees of `EstimatesDoorNoFull` are among them (`doorShare_tree_own`).
4. **The new rows exist, for every number of runs and at every depth** (`doorShare_repeat`, `doorShare_exists`): `into`, then `n + 2` runs with `n + 1` single links between them, then `out`.  They are no patterns of `EstimatesDoorNoFull`.
5. **No family of these instances proves row E2 at `ϑ = 2`** (`doorShare_no_family`).

**Item (c) of #7672 does not follow**: one run from an inner `into` cut to an inner `out` cut, with no single link beside it.  Result 2 holds for it, but nothing pays its debts.  It is not refuted either.

## Why it works

*Debts.*  `DoorShareBlock` is a block of a row whose bounds may be missed by constants: `r` on a walk, `D` on a round trip, `s` and `E` against closed tours that join its ends or do not.  Debts add up in a series (`DoorShareBlock.series`).
A single link has `98/100 o` to spare on a walk and `19/10 o` on a round trip (`doorShare_link`).  So one link pays for a run on each side of it, and more links only add to the reserve.

*Offline.*  The run without its link is compared with the run and a link of weight `o` behind it, for one weight function at a time (`doorSharePoint`, `doorShareUse`): this link costs as much as `EstimatesDoorBoth` counts for it (`doorShare_off`, `doorShare_ratio_any`).

*Round trips.*  In `EstimatesDoorBoth` the last cut that is no pair pays any two of its links, `6/5 o` too much.  Here the robot looks first and goes out over the least link at its port, so that one of the two links is a least one (`doorShare_out`, `doorShare_turn`).  Then `1/5 o` is missing (`doorShare_pay_le`).
If all cuts are pairs, the turn is in the part with the cheapest round trip, which the gains of `10^10` parts pay (`doorShare_round_pairs`).

*Walks.*  With a full cut there are two plans, one that gains what every part can gain, less `o`, and one that walks once through every part.  If the parts have short round trips, the first is good enough, otherwise the second; a run with many cuts and few parts that do not fit follows the port costs, as in `EstimatesDoorNoFull` (`doorShare_far`, `doorShare_long`).

*Rows.*  A chain hangs in its row at two nodes, the end of the `into` cut and the start of the `out` cut.  The parts before it and behind it are shorter rows (`doorShare_front`, `doorShare_rear`), and the three pieces are put together there.  A row without such a chain has a link for each run (`doorShare_own`), and `doorBoth_good_of` applies.

All bounds are proved; no computation or search was used for this file.

## Status

"Link" is `DoorBothLink`, "run" is `DoorRunsCuts`, "pieces" are parts with `OneSidedMixPiece`, "numbers" are `OneSidedMixInv`, "good" is: parts `OneSidedMixGood`.  "Weights that fit" are weights with `GrowthOk`.  "Row" is `DoorPairsLayout (DoorShareOrderOf C)`.

| Source | Lean | Status |
|---|---|---|
| (none) blocks with debts: weaker numbers, ends, a block without debts | `DoorShareBlock.mono`, `DoorShareBlock.mem`, `DoorShareBlock.block` | PROVED (hypotheses: such a block; for the first the inequalities between the numbers; for the third `r ≥ 0`, `D ≤ 0`, `E ≤ 81/40 o`, `m ≤ 9/5 o`) |
| (none) two such blocks in a series | `DoorShareBlock.series` | PROVED (hypotheses: two blocks with one common node `h`, all links between them end at `h`, `E₁ - s₂ ≤ E`, `E₂ - s₁ ≤ E`, `m₂ - c₁ ≤ m`, `m₁ - c₂ ≤ m`) |
| (none) what a single link has to spare | `doorShare_link` | PROVED (hypotheses: a link with its interval in `[o, 2 (1 + 10^-10) o]`, `0 < o`) |
| (none) a tour with `m` passages over one more link | `doorShare_use_link`, `doorShare_use_old`, `doorShare_use_none`, `doorShare_use_deg`, `doorShare_use_cost`, `doorShare_use` | PROVED (hypotheses: the new node `h` is not in the part and `d` is; for the last also `a ≠ d` in the part, a link from `d` to `h`, a tour, `m ≠ 0`, `m` even if and only if the degree at `a` is) |
| (none) the nodes of the run and the node behind it | `doorShare_nodes`, `doorShare_away`, `doorShare_ports`, `doorShare_ends` | PROVED (hypotheses: link; an index `≤ M` and a port for the third, `0 < M` for the last) |
| (none) one weight function, with `o` on the single link | `doorShare_point_old`, `doorShare_point_link`, `doorShare_point`, `doorShare_point_ok`, `doorShare_point_part`, `doorShare_point_weight`, `doorShare_point_cut`, `doorShare_point_port`, `doorShare_point_low` | PROVED (hypotheses: link; nodes, indices and ports in the run; weights that fit for `doorShare_point` and `doorShare_point_part`, for the latter also a `ClosedPart`; none for `doorShare_point_ok`) |
| (none) any payments against closed tours | `doorShare_ratio_any` | PROVED (hypotheses: link, `0 < M`, `0 ≤ ρ ≤ β o`, parts `ClosedPart`, weights that fit, the bounds of `W i`, `K i`, `K' i` named in the statement, a closed tour that joins the ends) |
| (none) the offline numbers | `doorShare_off` | PROVED (hypotheses: link, `0 < M`, `κ i ≥ -o`, `κ (M + 1) = 0`, parts `ClosedPart`) |
| (none) out over the least link and home; the turn | `doorShare_out`, `doorShare_tail`, `doorShare_turn`, `doorShare_circle` | PROVED (hypotheses: `DoorRunsWay`, or `DoorRunsRow` for the last; all cuts `MissCut`; cut `j` open and no pair, all cuts behind it pairs; `K i` pays the cuts (`DoorRunsPays`), `K j` as in `DoorShareTwo`; for the first a way home from behind the cut for each link) |
| (none) payments at the turn | `doorShare_pay_le`, `doorShare_two_le` | PROVED (hypotheses: `0 < o`, both port weights in `[o, 201/100 o]`, `m` at least the least of them with the cap `9/5 o`) |
| (none) round trips, a cut that is no pair | `doorShare_trip`, `doorShare_round` | PROVED (hypotheses: for the first a run, ports in the parts, nodes in `B`, walks through the parts, `j` as above; for the second link, pieces, a cut that is no pair) |
| (none) round trips, all cuts pairs | `doorShare_loop`, `doorShare_loop_low`, `doorShare_round_pairs` | PROVED (hypotheses: run, or link for the last; all cuts pairs; nodes in `B` and parts `MixedRun`, for the last pieces with numbers; `j ≤ N`, for the last `j < M` and `L j + g j ≤ (∑ g i)/2`; for the first payments as for `doorNoFull_circle`) |
| (none) walks and round trips against the least links | `doorShare_walks`, `doorShare_trips` | PROVED (hypotheses: link, nodes in `B`, parts `MixedRun`, `f` at least the cost named in the statement; for the walks a full cut in the first two cases; for the trips a cut that is no pair, or a part with `L j + g j ≤ u`, and `u ≥ 0`) |
| (none) port costs, and the walks of a long run | `doorShare_cost_congr`, `doorShare_arrive_point`, `doorShare_far` | PROVED (hypotheses: equal costs before the part; link and ports among the nodes; for the last link, `0 < M`, nodes in `B`, parts `MixedRun`, `e i ≥ 0`, `L i ≤ 2 e i + 23/20 o`, `f` at least the cost named in the statement) |
| (none) the run from its plans | `doorShare_make_of`, `doorShare_make_low`, `doorShare_low_sum` | PROVED (hypotheses: pieces, walks, round trips, `DoorShareRound`, and the inequalities between the numbers named in the statements; the second also link, `0 < M`, numbers, `κ (M + 1) = 0`; the third link and weights that fit) |
| (none) a long run with few parts that do not fit | `doorShare_long` | PROVED (hypotheses: link, `M ≥ 10^6`, pieces with numbers, `κ (M + 1) = 0`, bonus of the full cuts `≤ M/20000`, charge `≤ M o/400`, round trips with an extra cost `≤ 100 M o`, `DoorShareRound`) |
| (none) what a part gains | `doorShare_gain` | PROVED (hypotheses: `0 < o`, numbers) |
| (none) **a run without a link, one full cut, every length** | `doorShare_full` | PROVED (hypotheses: link, of which only the place of the last node is used, a full cut, good) |
| (none) **a run without a link, any kinds, at least `10^10` cuts** | `doorShare_many` | PROVED (hypotheses: link as before, `M ≥ 10^10`, good) |
| (none) both conditions are enough | `doorShare_fits` | PROVED (no hypothesis) |
| (none) a run inside a row | `doorShare_window`, `doorShare_run_row` | PROVED (hypotheses: for the first the data of a run with two ports in each part, open cuts, good, and a node `h` with one link into the run; for the second `DoorShareFits C`, row, good, a two-door run before cut `j < N`, a link out of its door `d` to a port `h` behind it that no other port of the part has) |
| (none) a run, a link and a chain are a chain | `doorShare_join`, `DoorShareLinked.block` | PROVED (hypotheses: `0 < o`, the two pieces, disjoint, joined by one link with its interval in `[o, 2 (1 + 10^-10) o]` only; for the second a chain) |
| (none) **chains of any number of runs** | `DoorShareChain.lt`, `doorShare_chain`, `doorShare_chain_block` | PROVED (hypotheses: a chain; for the others also `DoorShareFits C`, row, good, a port behind cut `i`, the door before the `out` cut `j`; for the last not one run only) |
| (none) order of the cuts | `doorShare_order_of`, `doorShare_own`, `doorShare_order` | PROVED (hypotheses: `DoorBothOrderOf C`; `DoorShareOrderOf C` and no chain behind an inner `into` cut; `DoorNoFullOrder`) |
| (none) the rows before and behind a chain | `doorShare_front`, `doorShare_rear`, `doorShare_again` | PROVED (hypotheses: row, a port at which all links of cut `i` end, or of cut `j` begin, with `i + 1 < N`, or `0 < j` and `j + 1 < N`; for the last a part beside cuts of weight `9/5 o`, `0 < o`) |
| (none) **a row with such chains is a part** | `doorShare_good_of` | PROVED (hypotheses: `DoorBothFits C`, `DoorShareFits C`, intervals `OneSidedMixSpan`, row, good) |
| (none) enough for all layers above a row | `doorShare_sound_of`, `doorShare_sound` | PROVED (hypotheses: `DoorBothFits C`, `DoorShareFits C`; none for the second) |
| (none) **trees, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorShare_tree` | PROVED (hypothesis: `DoorPairsTree DoorShareOrder`) |
| (none) the trees of `EstimatesDoorNoFull` | `doorShare_tree_own` | PROVED (hypothesis: `DoorPairsTree DoorNoFullOrder`) |
| (none) **levels** | `doorShare_levels` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `DoorPairsLevels DoorShareOrder`) |
| (none) the rows of this file | `doorShare_pattern` | PROVED (hypotheses: first and last cut full; each two-door run has a full cut or `10^10` cuts, and a cut `one` in front of it or behind it) |
| (none) chains of `n + 2` runs, and that they are new | `doorShare_repeat` | PROVED (hypotheses: the kind `z` of the first cut of each run is open; a pattern if `z` is full or `m + 1 ≥ 10^10`; new for all `z`, `m`, `n`) |
| (none) the rows occur at every depth | `doorShare_exists` | PROVED (hypotheses: growth as for the levels, `1 ≤ M`, a pattern with `DoorShareOrder`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorShare_no_family` | PROVED (hypothesis: every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) one run from an inner `into` cut to an inner `out` cut, no single link (item (c) of #7672) | none | NOT STATED |
| (none) runs of fewer than `10^10` cuts, none of them full | none | NOT STATED here; see `doorNoFull_cheap` for one run with a link of its own |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* A two-door run from an inner `into` cut to an inner `out` cut without a single link beside it (item (c) of #7672).
* Rows with a two-door run of fewer than `10^10` cuts, none of them full, alone or in a chain; also if one of its parts is cheap (`DoorNoFullCheap`), as `DoorShareOrder` does not look at the parts.
* Growth below `9/5` from one level to the next.
* Intervals of a cut outside `[o, 2 (1 + 10^-10) o]`, cuts of different weights in one row, and links other than those between the ports of neighbouring parts.
* `ϑ` other than `2`.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorShare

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

/-! ## Pieces with debts -/

section Debts

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S T : Finset V} {p q a b c h : V} {o : ℝ}
  {A Ah L g κc κ r D s E A₁ Ah₁ L₁ g₁ κc₁ κ₁ r₁ D₁ s₁ E₁ A₂ Ah₂ L₂ g₂ κc₂ κ₂ r₂ D₂ s₂ E₂ c₁ c₂ m m₁ m₂ : ℝ} {Y Yh F R R' Y₁ Yh₁ F₁ R₁ R₁' Y₂ Yh₂ F₂ R₂ R₂' : (Sym2 V → ℝ) → ℝ}

/-- **A piece of a row that may owe something**: as `OneSidedMixPiece`, but `g` may have any sign, and the ratio bounds have a term of their own, which is a debt or a surplus.

* `walk`: a walk costs `r` less than `oneSidedMixRatio` times the offline bound;
* `tour`: it costs `s` less than the ratio allows against every closed tour that joins the ports;
* `split`: it costs at most `E` more than the ratio allows against the other closed tours;
* `lr`, `pr`: a round trip costs at most `D` more than the ratio allows. -/
structure DoorSharePiece (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (A Ah L g κc κ r D s E : ℝ) (Y Yh F R R' : (Sym2 V → ℝ) → ℝ) : Prop where
  thru : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p q S fun w => 2 * Y w - A / 5000 - g
  back : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q p S fun w => 2 * Y w - A / 5000 - g
  loop : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S fun w => 2 * Y w - A / 5000 + L
  pool : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q q S fun w => 2 * Y w - A / 5000 + L
  off : ClosedPart G lo hi S p q Y (fun w => Y w + κc) (fun w => Y w + κ)
  low : ClosedPart G lo hi S p q Yh (fun w => Yh w + κc) (fun w => Yh w + κ)
  posA : 0 ≤ A
  posAh : 0 ≤ Ah
  two : ∀ w, GrowthOk G S lo hi w → Y w ≤ 30000000 * A
  cap : ∀ w, GrowthOk G S lo hi w → Yh w ≤ 30000000 * Ah
  gap : ∀ w, GrowthOk G S lo hi w → 2 * Y w - A / 5000 ≤ 2 * Yh w - Ah / 5000
  one : ∀ w, GrowthOk G S lo hi w → 2 * Y w - A / 5000 ≤ oneSidedMixRatio * Yh w
  go : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p q S F
  come : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q p S F
  walk : ∀ w, GrowthOk G S lo hi w → F w ≤ oneSidedMixRatio * Yh w - r
  tour : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → ClosedJoin S p q μ → F w ≤ oneSidedMixRatio * closedCost S μ w - s
  split : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → F w ≤ oneSidedMixRatio * closedCost S μ w + E
  trip : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S R
  trop : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q q S R'
  lr : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → ClosedJoin S p q μ → R w ≤ oneSidedMixRatio * closedCost S μ w + D
  pr : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → ClosedJoin S p q μ → R' w ≤ oneSidedMixRatio * closedCost S μ w + D

/-- **A block that may owe something.**  `r` is the reserve of the walks (a debt if it is negative), `D` the debt of the round trips, `s` and `E` are as in `DoorSharePiece`.  A closed tour that joins the ports costs at least `c` more than the offline bound, and any other one at most `m` less. -/
def DoorShareBlock (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (S : Finset V) (p q : V) (r D s E c m : ℝ) : Prop :=
  ∃ A Ah L g κc κ Y Yh F R R', (0 ≤ L ∧ 2 / 100000 * L + r ≤ g ∧ 3 / 100000 * (L - κc / 2) + r ≤ g ∧ 0 ≤ κc ∧ c ≤ κc ∧ κ ≤ κc ∧ κc - 4 * o ≤ κ ∧ -m ≤ κ) ∧ DoorSharePiece G lo hi S p q A Ah L g κc κ r D s E Y Yh F R R'

omit [DecidableEq V] in
theorem DoorShareBlock.mono (P : DoorShareBlock G lo hi o S p q r₁ D₁ s₁ E₁ c₁ m₁) (hr : r ≤ r₁) (hD : D₁ ≤ D) (hs : s ≤ s₁) (hE : E₁ ≤ E) (hc : c₂ ≤ c₁) (hm : m₁ ≤ m) : DoorShareBlock G lo hi o S p q r D s E c₂ m := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, P⟩ := P
  exact ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨a1, by linarith, by linarith, a4, by linarith, a6, a7, by linarith⟩, P.thru, P.back, P.loop, P.pool, P.off, P.low, P.posA, P.posAh, P.two, P.cap, P.gap, P.one, P.go, P.come,
    fun w hw => by linarith [P.walk w hw], fun w hw μ U e J => by linarith [P.tour w hw μ U e J], fun w hw μ U e => by linarith [P.split w hw μ U e], P.trip, P.trop, fun w hw μ U e J => by linarith [P.lr w hw μ U e J],
    fun w hw μ U e J => by linarith [P.pr w hw μ U e J]⟩

omit [DecidableEq V] in
theorem DoorShareBlock.mem (P : DoorShareBlock G lo hi o S p q r D s E c₁ m) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, P⟩ := P
  exact ⟨P.off.memp, P.off.memq⟩

omit [DecidableEq V] in
/-- **Without debts it is a block of a row**, with the reserve `r`. -/
theorem DoorShareBlock.block (P : DoorShareBlock G lo hi o S p q r D s E c₁ m) (hr : 0 ≤ r) (hD : D ≤ 0) (hE : E ≤ 81 / 40 * o) (hm : m ≤ 9 / 5 * o) : OneSidedMixBlock G lo hi o S p q r := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨a1, a2, a3, a4, -, a6, a7, a8⟩, P⟩ := P
  exact ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨a1, by linarith, a3, a4, a6, a7, by linarith⟩, fun B hB => ⟨P.off.memp, P.off.memq, P.posA, by unfold threeW; linarith, a1,
      (P.thru B hB).mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru], (P.back B hB).mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru], P.loop B hB, P.pool B hB⟩,
    P.off, P.two, P.low, P.posAh, P.cap, P.gap, P.one, P.go, P.come, fun w hw => by linarith [P.walk w hw], fun w hw μ U e => by linarith [P.split w hw μ U e], P.trip, P.trop, fun w hw μ U e J => by linarith [P.lr w hw μ U e J],
    fun w hw μ U e J => by linarith [P.pr w hw μ U e J]⟩

/-- **Two blocks one after the other**: debts and reserves add up.  A closed tour that does not join the ports of one block joins those of the other one, whose surplus `s` is then left. -/
theorem DoorShareBlock.series (P : DoorShareBlock G lo hi o S a h r₁ D₁ s₁ E₁ c₁ m₁) (Q : DoorShareBlock G lo hi o T h b r₂ D₂ s₂ E₂ c₂ m₂) (hi' : ∀ v ∈ S, v ∈ T → v = h) (ho : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → x = h ∨ y = h)
    (e1 : E₁ - s₂ ≤ E) (e2 : E₂ - s₁ ≤ E) (n1 : m₂ - c₁ ≤ m) (n2 : m₁ - c₂ ≤ m) : DoorShareBlock G lo hi o (S ∪ T) a b (r₁ + r₂) (D₁ + D₂) (s₁ + s₂) E (c₁ + c₂) m := by
  obtain ⟨A₁, Ah₁, L₁, g₁, κc₁, κ₁, Y₁, Yh₁, F₁, R₁, R₁', ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, P⟩ := P
  obtain ⟨A₂, Ah₂, L₂, g₂, κc₂, κ₂, Y₂, Yh₂, F₂, R₂, R₂', ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, Q⟩ := Q
  have s1 : S ⊆ S ∪ T := Finset.subset_union_left
  have s2 : T ⊆ S ∪ T := Finset.subset_union_right
  have cov : ∀ v ∈ S ∪ T, v ∈ S ∨ v ∈ T := fun v => Finset.mem_union.1
  have cov' : ∀ v ∈ S ∪ T, v ∈ T ∨ v ∈ S := fun v hv => (cov v hv).symm
  have ok1 : ∀ {w}, GrowthOk G (S ∪ T) lo hi w → GrowthOk G S lo hi w := fun hw => oneSidedNest_ok s1 hw
  have ok2 : ∀ {w}, GrowthOk G (S ∪ T) lo hi w → GrowthOk G T lo hi w := fun hw => oneSidedNest_ok s2 hw
  have halves := fun {μ} (U : ClosedUse G (S ∪ T) a b μ) => oneSidedMix_halves (G := G) ⟨P.off.memp, P.off.memq⟩ ⟨Q.off.memp, Q.off.memq⟩ hi' ho U
  refine ⟨A₁ + A₂, Ah₁ + Ah₂, L₁ + L₂, g₁ + g₂, κc₁ + κc₂, min (κc₁ + κ₂) (κ₁ + κc₂), fun w => Y₁ w + Y₂ w, fun w => Yh₁ w + Yh₂ w, fun w => F₁ w + F₂ w, fun w => R₁ w + R₂ w, fun w => R₂' w + R₁' w,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, (min_le_left _ _).trans (by linarith), le_min (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩, ?_⟩
  refine ⟨fun B hB => oneSidedNest_then (P.thru B (s1.trans hB)) (Q.thru B (s2.trans hB)) cov fun w _ => by linarith, fun B hB => oneSidedNest_then (Q.back B (s2.trans hB)) (P.back B (s1.trans hB)) cov' fun w _ => by linarith,
    fun B hB => oneSidedNest_insert (P.loop B (s1.trans hB)) (Q.loop B (s2.trans hB)) P.off.memq cov fun w _ => by linarith, fun B hB => oneSidedNest_insert (Q.pool B (s2.trans hB)) (P.pool B (s1.trans hB)) Q.off.memp cov' fun w _ => by linarith,
    oneSidedMix_off P.off Q.off a4 b4 hi' ho, oneSidedMix_off P.low Q.low a4 b4 hi' ho, add_nonneg P.posA Q.posA, add_nonneg P.posAh Q.posAh, fun w hw => by linarith [P.two w (ok1 hw), Q.two w (ok2 hw)], fun w hw => by linarith [P.cap w (ok1 hw), Q.cap w (ok2 hw)],
    fun w hw => by linarith [P.gap w (ok1 hw), Q.gap w (ok2 hw)], fun w hw => by linarith [P.one w (ok1 hw), Q.one w (ok2 hw)],
    fun B hB => oneSidedNest_then (P.go B (s1.trans hB)) (Q.go B (s2.trans hB)) cov fun w _ => le_rfl, fun B hB => oneSidedNest_then (Q.come B (s2.trans hB)) (P.come B (s1.trans hB)) cov' fun w _ => by linarith,
    fun w hw => by linarith [P.walk w (ok1 hw), Q.walk w (ok2 hw)], fun w hw μ U e J => ?_, fun w hw μ U e => ?_,
    fun B hB => oneSidedNest_insert (P.trip B (s1.trans hB)) (Q.trip B (s2.trans hB)) P.off.memq cov fun w _ => le_rfl,
    fun B hB => oneSidedNest_insert (Q.trop B (s2.trans hB)) (P.trop B (s1.trans hB)) Q.off.memp cov' fun w _ => le_rfl, fun w hw μ U e J => ?_, fun w hw μ U e J => ?_⟩
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, -⟩ := halves U
    rw [e']; linarith [P.tour w (ok1 hw) μ U1 (E1 e) (J1 J), Q.tour w (ok2 hw) μ U2 (E2 e) (J2 J)]
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, J⟩ := halves U
    rw [e']
    rcases J with J | J
    · linarith [P.tour w (ok1 hw) μ U1 (E1 e) J, Q.split w (ok2 hw) μ U2 (E2 e)]
    · linarith [Q.tour w (ok2 hw) μ U2 (E2 e) J, P.split w (ok1 hw) μ U1 (E1 e)]
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, -⟩ := halves U
    rw [e']; linarith [P.lr w (ok1 hw) μ U1 (E1 e) (J1 J), Q.lr w (ok2 hw) μ U2 (E2 e) (J2 J)]
  · obtain ⟨e', ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, -⟩ := halves U
    rw [e']; linarith [P.pr w (ok1 hw) μ U1 (E1 e) (J1 J), Q.pr w (ok2 hw) μ U2 (E2 e) (J2 J)]

/-- **What a single link has to spare**: `98/100 o` on a walk, `19/10 o` on a round trip, and `29/10 o` if the robot passes it once and the closed tour twice. -/
theorem doorShare_link (hab : G.Adj c h) (o0 : 0 < o) (h1 : o ≤ lo s(c, h)) (h2 : hi s(c, h) ≤ 2 * fullCutsBand * o) :
    DoorShareBlock G lo hi o {c, h} c h (98 / 100 * o) (-(19 / 10 * o)) (29 / 10 * o) (201 / 100 * o) o (9 / 5 * o) := by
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
  have cost : ∀ {w μ}, ClosedUse G {c, h} c h μ → closedCost {c, h} μ w = closedDeg {c, h} μ c * w s(c, h) := fun {w μ} U => by
    have z1 := oneSidedNest_loop U mc
    have z2 := oneSidedNest_loop U mh
    unfold closedCost closedDeg
    rw [Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, z1, z2, Sym2.eq_swap (a := h) (b := c)]
    push_cast; ring
  have twice : ∀ {w μ}, 0 ≤ w s(c, h) → ClosedUse G {c, h} c h μ → Even (closedDeg {c, h} μ c) → ClosedJoin {c, h} c h μ → 2 * w s(c, h) ≤ closedCost {c, h} μ w := fun {w μ} w0 U E J => by
    have : closedDeg {c, h} μ c ≠ 0 := fun h0 => by
      have := J {c} (by simp) (fun x hx y hy _ => by
        rw [Finset.mem_singleton] at hx; subst hx
        exact Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (f := fun y => μ s(x, y)) (fun _ _ => Nat.zero_le _) hy)) (Finset.mem_singleton_self c)
      exact ne (Finset.mem_singleton.1 this).symm
    rw [cost U]
    have := oneSidedNest_pass (by rw [Nat.even_iff] at E; omega : 2 ≤ closedDeg {c, h} μ c) w0
    push_cast at this; linarith
  have off : ClosedPart G lo hi {c, h} c h (fun w => min (w s(c, h)) (9 / 5 * o)) (fun w => min (w s(c, h)) (9 / 5 * o) + o) fun w => min (w s(c, h)) (9 / 5 * o) + -(9 / 5 * o) := by
    refine ⟨mc, mh, fun w hw μ U O => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩ <;> obtain ⟨a1, a2⟩ := bd subset_rfl hw <;> obtain ⟨b1, b2, b3, -⟩ := num a1
    · have := oneSidedNest_pass O.pos (by linarith : 0 ≤ w s(c, h))
      rw [cost U]; push_cast at *; linarith
    · linarith [twice (by linarith) U E J]
    · have : 0 ≤ (closedDeg {c, h} μ c : ℝ) * w s(c, h) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      rw [cost U]; linarith
  have loop1 : ∀ B, {c, h} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) c c {c, h} fun w => 2 * w s(c, h) := fun B hB => oneSidedNest_then (go hB) (hom hB) (fun v hv => Or.inl hv) fun w _ => by linarith
  have loop2 : ∀ B, {c, h} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) h h {c, h} fun w => 2 * w s(c, h) := fun B hB => oneSidedNest_then (hom hB) (go hB) (fun v hv => Or.inl hv) fun w _ => by linarith
  have one : ∀ {B}, {c, h} ⊆ B → ∀ w, GrowthOk G B lo hi w → w s(c, h) ≤ 2 * min (w s(c, h)) (9 / 5 * o) - o / 100 / 5000 - 99 / 100 * o ∧ 2 * w s(c, h) ≤ 2 * min (w s(c, h)) (9 / 5 * o) - o / 100 / 5000 + 1 / 2 * o := fun hB w hw => by
    obtain ⟨a1, a2⟩ := bd hB hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
    rcases b4 with e | e <;> rw [e] <;> constructor <;> linarith
  refine ⟨o / 100, o / 100, 1 / 2 * o, 99 / 100 * o, o, -(9 / 5 * o), fun w => min (w s(c, h)) (9 / 5 * o), fun w => min (w s(c, h)) (9 / 5 * o), fun w => w s(c, h), fun w => 2 * w s(c, h), fun w => 2 * w s(c, h),
    ⟨by linarith, by linarith, by linarith, o0.le, le_rfl, by linarith, by linarith, le_rfl⟩, fun B hB => (go hB).mono (fun _ h => h) subset_rfl fun w hw => (one hB w hw).1, fun B hB => (hom hB).mono (fun _ h => h) subset_rfl fun w hw => (one hB w hw).1,
    fun B hB => (loop1 B hB).mono (fun _ h => h) subset_rfl fun w hw => (one hB w hw).2, fun B hB => (loop2 B hB).mono (fun _ h => h) subset_rfl fun w hw => (one hB w hw).2, off, off, by linarith, by linarith, fun w hw => ?_, fun w hw => ?_, fun w _ => le_rfl,
    fun w hw => ?_, fun B hB => go hB, fun B hB => hom hB, fun w hw => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_, loop1, loop2, fun w hw μ U E J => ?_, fun w hw μ U E J => ?_⟩
  all_goals
    obtain ⟨a1, a2⟩ := bd subset_rfl hw
    obtain ⟨b1, b2, b3, b4⟩ := num a1
  · linarith
  · linarith
  · rw [eβ]; linarith
  · rw [eβ]; rcases b4 with e | e <;> rw [e] <;> linarith
  · have := twice (by linarith) U E J
    rw [eβ]; linarith
  · have : 0 ≤ closedCost {c, h} μ w := by rw [cost U]; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [eβ]; linarith
  · have := twice (by linarith) U E J
    rw [eβ]; linarith
  · have := twice (by linarith) U E J
    rw [eβ]; linarith

end Debts

/-! ## The offline side of a run without its single link -/

section Extend

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {a d h : V} {μ : Sym2 V → ℕ} {m : ℕ}

/-- The passages `μ`, and `m` passages over the link from `d` to a node `h` outside. -/
def doorShareUse (d h : V) (m : ℕ) (μ : Sym2 V → ℕ) : Sym2 V → ℕ := by
  classical exact fun e => if e = s(d, h) then m else if h ∈ e then 0 else μ e

theorem doorShare_use_link : doorShareUse d h m μ s(d, h) = m := ite_eq_left rfl

theorem doorShare_use_old {x y : V} (hx : x ≠ h) (hy : y ≠ h) : doorShareUse d h m μ s(x, y) = μ s(x, y) := by
  have : h ∉ s(x, y) := fun e => (Sym2.mem_iff.1 e).elim (fun e => hx e.symm) fun e => hy e.symm
  unfold doorShareUse
  rw [ite_eq_right fun e => this (by rw [e]; exact Sym2.mem_mk_right d h), ite_eq_right this]

theorem doorShare_use_none {x : V} (hx : x ≠ d) : doorShareUse d h m μ s(x, h) = 0 := by
  unfold doorShareUse
  rw [ite_eq_right fun e => ?_, ite_eq_left (Sym2.mem_mk_right x h)]
  rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e, e'⟩
  exacts [hx e, hx (e.trans e')]

variable (hT : h ∉ T)

include hT

theorem doorShare_use_deg {v : V} (hv : v ∈ T) : closedDeg (insert h T) (doorShareUse d h m μ) v = closedDeg T μ v + if v = d then m else 0 := by
  unfold closedDeg
  rw [Finset.sum_insert hT, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun y hy => doorShare_use_old (fun e : v = h => hT (e ▸ hv)) fun e : y = h => hT (e ▸ hy)
  · split_ifs with e
    · rw [e]; exact doorShare_use_link
    · exact doorShare_use_none e

/-- The new link costs `m` times its weight. -/
theorem doorShare_use_cost (hd : d ∈ T) (w : Sym2 V → ℝ) : closedCost (insert h T) (doorShareUse d h m μ) w = closedCost T μ w + m * w s(d, h) := by
  have dh : d ≠ h := fun e => hT (e ▸ hd)
  have hh : doorShareUse d h m μ s(h, h) = 0 := doorShare_use_none dh.symm
  rw [oneSidedNest_cost_insert hT hh]
  congr 1
  · unfold closedCost
    congr 1
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [doorShare_use_old (fun e : x = h => hT (e ▸ hx)) fun e : y = h => hT (e ▸ hy)]
  · rw [Finset.sum_eq_single_of_mem d hd fun y _ hy => by rw [Sym2.eq_swap, doorShare_use_none hy]; simp, Sym2.eq_swap, doorShare_use_link]

/-- **A closed tour of the run, continued over the link**, is one of the run with its link. -/
theorem doorShare_use (hd : d ∈ T) (ha : a ∈ T) (ne : a ≠ d) (l : G.Adj d h) (U : ClosedUse G T a d μ) (m0 : m ≠ 0) (par : Even (closedDeg T μ a) ↔ Even m) :
    ClosedUse G (insert h T) a h (doorShareUse d h m μ) ∧ closedDeg (insert h T) (doorShareUse d h m μ) a = closedDeg T μ a ∧ (ClosedJoin T a d μ → ClosedJoin (insert h T) a h (doorShareUse d h m μ)) := by
  have nh : ∀ {x}, x ∈ T → x ≠ h := fun hx e => hT (e ▸ hx)
  have off : ∀ {W}, W ⊆ insert h T → ClosedOff (doorShareUse d h m μ) (insert h T) W → ClosedOff μ T (W ∩ T) := fun {W} _ c x hx y hy n => by
    obtain ⟨x1, x2⟩ := Finset.mem_inter.1 hx
    rw [← doorShare_use_old (d := d) (m := m) (μ := μ) (nh x2) (nh hy)]
    exact c x x1 y (Finset.mem_insert_of_mem hy) fun u => n (Finset.mem_inter.2 ⟨u, hy⟩)
  have cross : ∀ {W}, ClosedOff (doorShareUse d h m μ) (insert h T) W → d ∈ W → h ∈ W := fun c u => by_contra fun n => m0 (doorShare_use_link.symm.trans (c d u h (Finset.mem_insert_self _ _) n))
  refine ⟨⟨fun x hx y hy n => ?_, fun v hv va vh => ?_, fun W hW ne' c => ?_⟩, ?_, fun J W hW c aW => ?_⟩
  · by_cases ex : x = h
    · subst ex
      by_cases ey : y = d
      · rw [ey]; exact l.symm
      · exact absurd (by rw [Sym2.eq_swap]; exact doorShare_use_none ey) n
    · by_cases ey : y = h
      · subst ey
        by_cases e : x = d
        · rw [e]; exact l
        · exact absurd (doorShare_use_none e) n
      · rw [doorShare_use_old ex ey] at n
        exact U.link x ((Finset.mem_insert.1 hx).resolve_left ex) y ((Finset.mem_insert.1 hy).resolve_left ey) n
  · have hv := (Finset.mem_insert.1 hv).resolve_left vh
    rw [doorShare_use_deg hT hv]
    split_ifs with e
    · rw [Nat.even_add, ← par, e]; exact (U.ports ha hd ne).symm
    · rw [Nat.add_zero]; exact U.even v hv va e
  · by_cases hw : h ∈ W
    · exact Or.inr hw
    · obtain ⟨x, hx⟩ := ne'
      have xT := (Finset.mem_insert.1 (hW hx)).resolve_left fun e => hw (e ▸ hx)
      rcases U.cov (W ∩ T) Finset.inter_subset_right ⟨x, Finset.mem_inter.2 ⟨hx, xT⟩⟩ (off hW c) with u | u
      · exact Or.inl (Finset.mem_inter.1 u).1
      · exact absurd (cross c (Finset.mem_inter.1 u).1) hw
  · rw [doorShare_use_deg hT ha, ite_eq_right ne, Nat.add_zero]
  · exact cross c (Finset.mem_inter.1 (J (W ∩ T) Finset.inter_subset_right (off hW c) (Finset.mem_inter.2 ⟨aW, ha⟩))).1

end Extend

section Point

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ} {i : ℕ}

/-- The weights `w`, but `o` on the single link behind the run. -/
def doorSharePoint (p q : ℕ → V) (M : ℕ) (o : ℝ) (w : Sym2 V → ℝ) : Sym2 V → ℝ := Function.update w s(q M, p (M + 1)) o

variable (X : DoorBothLink G lo hi M S p q o k)

include X

/-- The nodes are those of the run, and the node behind it. -/
theorem doorShare_nodes : growthNodes (M + 1) S = insert (p (M + 1)) (growthNodes M S) := by
  ext v
  rw [Finset.mem_insert]
  constructor
  · intro hv
    rcases doorWalks_nodes_succ S v hv with u | u
    · rw [X.node] at u; exact Or.inl (Finset.mem_singleton.1 u)
    · exact Or.inr u
  · rintro (rfl | hv)
    · exact growth_sub le_rfl S (by rw [X.node]; exact Finset.mem_singleton_self _)
    · obtain ⟨i, hi', u⟩ := closed_nodes.1 hv
      exact growth_sub (by omega) S u

theorem doorShare_away : p (M + 1) ∉ growthNodes M S := fun h => by
  obtain ⟨i, hi', u⟩ := closed_nodes.1 h
  exact X.away i hi' u

omit [DecidableEq V] in
theorem doorShare_ports {x : V} (hi' : i ≤ M) (hx : x = p i ∨ x = q i) : x ∈ S i := by
  rcases hx with rfl | rfl
  exacts [(X.mem i hi').1, (X.mem i hi').2]

theorem doorShare_ends (M0 : 0 < M) : p 0 ∈ growthNodes M S ∧ q M ∈ growthNodes M S ∧ p 0 ≠ q M :=
  ⟨growth_sub (Nat.zero_le _) S (X.mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (X.mem M le_rfl).2, fun e => Finset.disjoint_left.1 (X.apart 0 (Nat.zero_le _) M le_rfl (by omega)) (X.mem 0 (Nat.zero_le _)).1 (e ▸ (X.mem M le_rfl).2)⟩

/-- Inside the run nothing changes. -/
theorem doorShare_point_old {x y : V} (hx : x ∈ growthNodes M S) (hy : y ∈ growthNodes M S) : doorSharePoint p q M o w s(x, y) = w s(x, y) :=
  Function.update_of_ne (fun e => by
    have n := doorShare_away X
    rcases Sym2.eq_iff.1 e with ⟨-, e⟩ | ⟨e, -⟩
    exacts [n (e ▸ hy), n (e ▸ hx)]) _ _

omit X in
theorem doorShare_point_link : doorSharePoint p q M o w s(q M, p (M + 1)) = o := Function.update_self _ _ _

/-- **For one weight `w` of the run, the single link may weigh `o`.** -/
theorem doorShare_point (hw : GrowthOk G (growthNodes M S) lo hi w) : DoorBothLink G (doorSharePoint p q M o w) (doorSharePoint p q M o w) M S p q o k := by
  have sub : ∀ {i x}, i ≤ M → (x = p i ∨ x = q i) → x ∈ growthNodes M S := fun hi hx => growth_sub hi S (doorShare_ports X hi hx)
  obtain ⟨t0, -⟩ := doorWalks_band X.pos
  have o0 := X.pos
  exact ⟨⟨o0, X.cut, X.kind, fun i hi x y hx hy h => by
      rw [doorShare_point_old X (sub hi.le hx) (sub hi hy)]
      exact (X.low i hi x y hx hy h).trans (hw x y ⟨h, sub hi.le hx, sub hi hy⟩).1, fun i hi x y hx hy h => by
      rw [doorShare_point_old X (sub hi.le hx) (sub hi hy)]
      exact (hw x y ⟨h, sub hi.le hx, sub hi hy⟩).2.trans (X.high i hi x y hx hy h), X.apart, X.only⟩, X.opened, X.two, X.mem, X.node, X.last, X.away, X.link, X.lone, by rw [doorShare_point_link], by rw [doorShare_point_link]; linarith⟩

omit X [DecidableEq V] in
theorem doorShare_point_ok {B : Finset V} (w : Sym2 V → ℝ) : GrowthOk G B w w w := fun _ _ _ => ⟨le_rfl, le_rfl⟩

/-- A part, for the one weight `w`. -/
theorem doorShare_point_part (hw : GrowthOk G (growthNodes M S) lo hi w) (hi' : i ≤ M) {a b : V} {Y C D : (Sym2 V → ℝ) → ℝ} (P : ClosedPart G lo hi (S i) a b Y C D) :
    ClosedPart G (doorSharePoint p q M o w) (doorSharePoint p q M o w) (S i) a b (fun _ => Y w) (fun _ => C w) fun _ => D w := by
  have ok := port_row_sub hi' hw
  have cost : ∀ {v μ}, GrowthOk G (S i) (doorSharePoint p q M o w) (doorSharePoint p q M o w) v → ClosedUse G (S i) a b μ → closedCost (S i) μ v = closedCost (S i) μ w := fun {v μ} hv U => doorBoth_cost fun x hx y hy n => by
    have := hv x y ⟨U.link x hx y hy n, hx, hy⟩
    rw [doorShare_point_old X (growth_sub hi' S hx) (growth_sub hi' S hy)] at this
    exact le_antisymm this.2 this.1
  exact ⟨P.memp, P.memq, fun v hv μ U O => by rw [cost hv U]; exact P.walk w ok μ U O, fun v hv μ U E J => by rw [cost hv U]; exact P.round w ok μ U E J, fun v hv μ U E => by rw [cost hv U]; exact P.split w ok μ U E⟩

theorem doorShare_point_weight (hN : i < M) (m : ℝ) {x y : V} (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) : missWeight G m (doorSharePoint p q M o w) s(x, y) = missWeight G m w s(x, y) := by
  by_cases h : G.Adj x y
  · rw [missWeight_adj h, missWeight_adj h, doorShare_point_old X (growth_sub hN.le S (doorShare_ports X hN.le hx)) (growth_sub hN S (doorShare_ports X hN hy))]
  · rw [missWeight_not h, missWeight_not h]

theorem doorShare_point_cut (hN : i < M) : missCut G p q (9 / 5 * o) (fun _ => o) i (doorSharePoint p q M o w) = missCut G p q (9 / 5 * o) (fun _ => o) i w := by
  unfold missCut firstCut growthCut
  rw [doorShare_point_weight X hN _ (Or.inl rfl) (Or.inl rfl), doorShare_point_weight X hN _ (Or.inl rfl) (Or.inr rfl), doorShare_point_weight X hN _ (Or.inr rfl) (Or.inl rfl), doorShare_point_weight X hN _ (Or.inr rfl) (Or.inr rfl)]

theorem doorShare_point_port (hN : i < M) {x : V} (hx : x = p i ∨ x = q i) : oneSidedMixPort G p q o i (doorSharePoint p q M o w) x = oneSidedMixPort G p q o i w x := by
  unfold oneSidedMixPort
  rw [doorShare_point_weight X hN _ hx (Or.inl rfl), doorShare_point_weight X hN _ hx (Or.inr rfl)]

/-- The least links of the run, with the numbers of the parts for the one weight `w`; the single link counts `o`. -/
theorem doorShare_point_low (Y : ℕ → (Sym2 V → ℝ) → ℝ) : doorBothLow G M p q o (fun i _ => Y i w) (doorSharePoint p q M o w) = missLow G M p q (9 / 5 * o) (fun _ => o) Y w + o := by
  unfold doorBothLow missLow
  rw [doorShare_point_link, min_eq_left (by linarith [X.pos]), Finset.sum_congr rfl fun i hi => doorShare_point_cut X (Finset.mem_range.1 hi)]

variable {κ : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ}

/-- **Any payments for the run without its link, against every closed tour that joins its ends** (`doorBoth_ratio_any` with a link of weight `o`, which costs as much as it counts). -/
theorem doorShare_ratio_any (M0 : 0 < M) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ oneSidedMixRatio * o) {D : ℕ → (Sym2 V → ℝ) → ℝ} {W K K' : ℕ → ℝ} (P : ∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Y i) (fun w => Y i w + max 0 (κ i)) (D i))
    (hw : GrowthOk G (growthNodes M S) lo hi w) (hP : ∀ i ≤ M, W i ≤ oneSidedMixRatio * Y i w ∧ W i ≤ oneSidedMixRatio * D i w + ρ)
    (h1 : ∀ i < M, K i ≤ oneSidedMixRatio * (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w) ∧ K i ≤ oneSidedMixRatio * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - ρ)
    (h2 : ∀ i < M, K' i ≤ oneSidedMixRatio * (2 * missCut G (fun j => q (M - j)) (fun j => p (M - j)) (9 / 5 * o) (fun _ => o) i w) ∧
      K' i ≤ oneSidedMixRatio * (oneSidedMixPort G (fun j => q (M - j)) (fun j => p (M - j)) o i w (q (M - i)) + oneSidedMixPort G (fun j => q (M - j)) (fun j => p (M - j)) o i w (p (M - i))) - ρ)
    {μ : Sym2 V → ℕ} (U : ClosedUse G (growthNodes M S) (p 0) (q M) μ) (E : Even (closedDeg (growthNodes M S) μ (p 0))) (J : ClosedJoin (growthNodes M S) (p 0) (q M) μ) :
    ∑ i ∈ Finset.range (M + 1), W i + ∑ i ∈ Finset.range M, K i ≤ oneSidedMixRatio * closedCost (growthNodes M S) μ w ∧ ∑ i ∈ Finset.range (M + 1), W i + ∑ i ∈ Finset.range M, K' i ≤ oneSidedMixRatio * closedCost (growthNodes M S) μ w := by
  have o0 := X.pos
  have X' := doorShare_point X hw
  obtain ⟨m1, m2, ne⟩ := doorShare_ends X M0
  obtain ⟨U1, U2, U3⟩ := doorShare_use (m := 2) (doorShare_away X) m2 m1 ne X.link U (by decide) (iff_of_true E (by decide))
  have c := doorShare_use_cost (m := 2) (μ := μ) (doorShare_away X) m2 (doorSharePoint p q M o w)
  have c' : closedCost (growthNodes M S) μ (doorSharePoint p q M o w) = closedCost (growthNodes M S) μ w := doorBoth_cost fun x hx y hy _ => doorShare_point_old X hx hy
  rw [doorShare_point_link, c', ← doorShare_nodes X] at c
  rw [← doorShare_nodes X] at U1 U2 U3
  have r1 : ∀ {i}, i < M → M - (i + 1) < M := fun h => by omega
  have rc : ∀ i < M, missCut G (fun j => q (M - j)) (fun j => p (M - j)) (9 / 5 * o) (fun _ => o) i (doorSharePoint p q M o w) = missCut G (fun j => q (M - j)) (fun j => p (M - j)) (9 / 5 * o) (fun _ => o) i w := fun i hi => by
    rw [doorWalks_cut_rev hi, doorWalks_cut_rev hi, doorShare_point_cut X (by omega)]
  have rp : ∀ i < M, ∀ x, (x = p (M - i) ∨ x = q (M - i)) → oneSidedMixPort G (fun j => q (M - j)) (fun j => p (M - j)) o i (doorSharePoint p q M o w) x = oneSidedMixPort G (fun j => q (M - j)) (fun j => p (M - j)) o i w x := fun i hi x hx => by
    have e1 : M - i = M - (i + 1) + 1 := by omega
    rw [e1] at hx
    unfold oneSidedMixPort
    rw [Sym2.eq_swap, Sym2.eq_swap (a := x) (b := p _), doorShare_point_weight X (r1 hi) _ (Or.inr rfl) hx, doorShare_point_weight X (r1 hi) _ (Or.inl rfl) hx]
  have key := doorBoth_ratio_any X' (ρ := ρ) (c := oneSidedMixRatio * (2 * o) - 2 * o) (κ := κ) (Yh := fun i _ => Y i w) (D := fun i _ => D i w) (W := W) (K := K) (K' := K') ρ0 ρ1 (fun i hi => doorShare_point_part X hw hi (P i hi)) (doorShare_point_ok _) hP
    (fun i hi => by rw [doorShare_point_cut X hi, doorShare_point_port X hi (Or.inl rfl), doorShare_point_port X hi (Or.inr rfl)]; exact h1 i hi) (fun i hi => by rw [rc i hi, rp i hi _ (Or.inr rfl), rp i hi _ (Or.inl rfl)]; exact h2 i hi)
    (by rw [doorShare_point_link, min_eq_left (by linarith)]; linarith) (by rw [doorShare_point_link]; linarith) U1 (by rw [U2]; exact E) (U3 J)
  rw [doorShare_point_link, c] at key
  push_cast at key
  constructor <;> linarith [key.1, key.2]

/-- **The offline numbers of a run without its link.**  A closed tour that joins its ends costs at least the bound: there are as many cuts as can be left out, and one cut has two more links. -/
theorem doorShare_off (M0 : 0 < M) (hκ : ∀ i ≤ M, -o ≤ κ i) (κ0 : κ (M + 1) = 0) (P : ∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Y i) (fun w => Y i w + max 0 (κ i)) fun w => Y i w + κ i) :
    ClosedPart G lo hi (growthNodes M S) (p 0) (q M) (missLow G M p q (9 / 5 * o) (fun _ => o) Y) (fun w => missLow G M p q (9 / 5 * o) (fun _ => o) Y w + max 0 (doorRunsJoin (M + 1) o κ - o))
      fun w => missLow G M p q (9 / 5 * o) (fun _ => o) Y w + (max (-o) (doorRunsJoin (M + 1) o κ - 4 * o) - o) := by
  have o0 := X.pos
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  obtain ⟨m1, m2, ne⟩ := doorShare_ends X M0
  have all := fun {w} (hw : GrowthOk G (growthNodes M S) lo hi w) => doorBoth_off (doorShare_point X hw) M0 (Z := fun i _ => Y i w) (κ := κ) hκ κ0 fun i hi => doorShare_point_part X hw hi (P i hi)
  have ext := fun {w : Sym2 V → ℝ} (m : ℕ) (m0 : m ≠ 0) (μ : Sym2 V → ℕ) (U : ClosedUse G (growthNodes M S) (p 0) (q M) μ) par => doorShare_use (m := m) (doorShare_away X) m2 m1 ne X.link U m0 par
  have cost : ∀ (m : ℕ) (μ : Sym2 V → ℕ) (w : Sym2 V → ℝ), closedCost (growthNodes (M + 1) S) (doorShareUse (q M) (p (M + 1)) m μ) (doorSharePoint p q M o w) = closedCost (growthNodes M S) μ w + m * o := fun m μ w => by
    have c := doorShare_use_cost (m := m) (μ := μ) (doorShare_away X) m2 (doorSharePoint p q M o w)
    have c' : closedCost (growthNodes M S) μ (doorSharePoint p q M o w) = closedCost (growthNodes M S) μ w := doorBoth_cost fun x hx y hy _ => doorShare_point_old X hx hy
    rwa [doorShare_point_link, c', ← doorShare_nodes X] at c
  refine ⟨m1, m2, fun w hw μ U O => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩
  · obtain ⟨U1, U2, -⟩ := ext (w := w) 1 one_ne_zero μ U (iff_of_false (Nat.not_even_iff_odd.2 O) (by decide))
    rw [← doorShare_nodes X] at U1 U2
    have a := (all hw).walk _ (doorShare_point_ok _) _ U1 (by rw [U2]; exact O)
    rw [cost, doorShare_point_low X] at a
    push_cast at a; linarith
  · obtain ⟨U1, U2, U3⟩ := ext (w := w) 2 two_ne_zero μ U (iff_of_true E (by decide))
    rw [← doorShare_nodes X] at U1 U2 U3
    have a := (all hw).round _ (doorShare_point_ok _) _ U1 (by rw [U2]; exact E) (U3 J)
    rw [cost, doorShare_point_low X] at a
    push_cast at a
    rcases max_choice 0 (doorRunsJoin (M + 1) o κ - o) with e | e <;> rw [e]
    · -- the ratio with `ρ = β o`, every part paid in full, and one least link in each cut
      have sub : ∀ i ≤ M, S i ⊆ growthNodes M S := fun i hi => growth_sub hi S
      have Z := X.toDoorRunsCuts.rev X.opened
      have hmr : ∀ i ≤ M, q (M - i) ∈ S (M - i) ∧ p (M - i) ∈ S (M - i) := fun i _ => (X.mem _ (Nat.sub_le _ _)).symm
      have hBr : growthNodes M (fun j => S (M - j)) ⊆ growthNodes M S := by rw [firstLinks_nodes_rev]
      have le : ∀ {p q : ℕ → V} {i : ℕ} {x y : V}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ w s(x, y) := fun {p q i x y} hx hy h => by
        rw [← missWeight_adj (m := 2 * o) (w := w) h]
        unfold missCut firstCut growthCut
        refine (min_le_left _ _).trans ?_
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)]
      have pay : ∀ {p q : ℕ → V} {S' : ℕ → Finset V} {k : ℕ → MissKind} (_ : DoorRunsCuts G lo hi M S' p q o k) (_ : ∀ i ≤ M, p i ∈ S' i ∧ q i ∈ S' i) (_ : growthNodes M S' ⊆ growthNodes M S), ∀ i < M,
          oneSidedMixRatio * missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ oneSidedMixRatio * (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w) ∧
          oneSidedMixRatio * missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ oneSidedMixRatio * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - oneSidedMixRatio * o := fun {p q S' k} X hm hB i hN => by
        have r := fun {x y} hx hy h => (X.range hm hB hw hN (x := x) (y := y) hx hy h).1
        have m0 : o ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w := doorAlone_cut_ge (by linarith) (by linarith) fun x y hx hy h => r hx hy h
        obtain ⟨y, hy, l⟩ := X.link hN (Or.inl rfl : p i = p i ∨ p i = q i)
        have a := (X.port hm hB hw hN (Or.inr rfl)).1.1
        have b : missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ oneSidedMixPort G p q o i w (p i) := oneSidedMix_port_ge (fun y hy h => le (Or.inl rfl) hy h) ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
        constructor
        · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have key := (doorShare_ratio_any X M0 (ρ := oneSidedMixRatio * o) (κ := κ) (D := fun i w => Y i w + κ i) (W := fun i => oneSidedMixRatio * Y i w) (mul_nonneg (by linarith) o0.le) le_rfl P hw (fun i hi => ⟨le_rfl, by
        have := mul_le_mul_of_nonneg_left (hκ i hi) (by linarith : 0 ≤ oneSidedMixRatio)
        rw [mul_add]; linarith⟩) (pay X.toDoorRunsCuts X.mem subset_rfl) (pay Z hmr hBr) U E J).1
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at key
      rw [add_zero]
      exact le_of_mul_le_mul_left key (by linarith)
    · linarith
  · obtain ⟨U1, U2, -⟩ := ext (w := w) 2 two_ne_zero μ U (iff_of_true E (by decide))
    rw [← doorShare_nodes X] at U1 U2
    have a := (all hw).split _ (doorShare_point_ok _) _ U1 (by rw [U2]; exact E)
    rw [cost, doorShare_point_low X] at a
    push_cast at a; linarith

end Point

/-! ## A cheaper turn at a cut that is no pair -/

section Turn

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {W K : ℕ → (Sym2 V → ℝ) → ℝ} {θ : ℝ} {k : ℕ → MissKind} {i j : ℕ} {a a' e h : V}

/-- `K` pays two links of a cut, if one of them is the least link at its port before the cut. -/
def DoorShareTwo (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (p q : ℕ → V) (K : (Sym2 V → ℝ) → ℝ) (j : ℕ) : Prop :=
  ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' →
    (∀ y, (y = p (j + 1) ∨ y = q (j + 1)) → G.Adj u y → w s(u, v) ≤ w s(u, y)) → w s(u, v) + w s(u', v') ≤ K w

/-- **Out over the cheaper link**: the robot walks through the part, looks, goes on over the least link there, and comes home to the port `h` over any link. -/
theorem doorShare_out (R : DoorRunsWay G B lo hi N S p q W) (hN : i < N) (ha : GrowthPair p q i a a') (hh : h = p i ∨ h = q i) (big : DoorShareTwo G B lo hi p q (K i) i)
    (F : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a' y → ∃ c, (c = p (i + 1) ∨ c = q (i + 1)) ∧ G.Adj h c ∧ DoorRunsHome G B lo hi N S W K e (i + 1) y c) : DoorRunsHome G B lo hi N S W K e i a h := by
  intro Kn hK U T P
  refine ((R.walk i hN.le ha).mono hK subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
  obtain ⟨z, z', hz, laz, near'⟩ := R.near hN ha.right ν₁
  obtain ⟨c, hc, lc, H⟩ := F z hz.left laz.1
  refine growth_cross laz fun ν₂ => ?_
  refine (H _ (fun w hw => hK w hw.1.1) U _ (doorRuns_back ⟨lc, R.mem i hN.le h hh, R.mem _ hN c hc⟩ (P.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl))).mono (fun _ h => h) subset_rfl fun w hw => ?_
  obtain ⟨⟨hw, hν₁⟩, -⟩ := hw
  have := big w (hK w hw) a' h z c ha.right hh hz.left hc laz.1 lc fun v hv hav => by rw [hν₁ _ (Sym2.mem_mk_left a' z), hν₁ _ (Sym2.mem_mk_left a' v)]; exact near' v hv hav
  rw [doorRuns_rest_succ hN]; linarith

/-- Behind the last cut that is no pair the way of the robot is forced: it comes home at the port of entry, or at the other one. -/
theorem doorShare_tail (way : DoorRunsWay G B lo hi N S p q W) (cut : ∀ i < N, MissCut G p q i (k i)) (after : ∀ i, j < i → i < N → k i = .pair) (pays : ∀ i, j < i → i < N → DoorRunsPays G B lo hi p q (K i) θ i) :
    ∀ d i, i + d = N → j < i → (∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K e i a a) ∨ ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K e i a a' := by
  intro d
  induction d with
  | zero =>
    intro i hd _
    obtain rfl : i = N := by omega
    refine Or.inr fun {a a'} h Kn hK U T P => ?_
    exact (((way.walk i le_rfl h).mono hK subset_rfl fun _ _ => le_rfl).seq (U := U ∪ S i) (U₂ := U) (C := fun w => T w + W i w) (fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith)
      fun v hv => (Finset.mem_union.1 hv).symm).mono (fun _ h => h) (by simp) fun w _ => by simp [doorRunsRest]
  | succ d ih =>
    intro i hd hi'
    have hN : i < N := by omega
    rcases ih (i + 1) (by omega) (by omega) with F | F
    · exact Or.inr fun h => way.other hN (pays i hi' hN) F h
    · refine Or.inl fun {a a'} h => ?_
      have c := cut i hN
      rw [after i hi' hN] at c
      obtain ⟨b, b', h2, h3, h4, h5, h6⟩ : ∃ b b', GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a' b' ∧ ¬ G.Adj a b' ∧ ¬ G.Adj a' b := by
        obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
        rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨b, b', h2, h3, h4, h5, h6⟩, ⟨b', b, miss_swap h2, h4, h3, h6, h5⟩]
      exact way.first hN h h2.right h2.left h.left h4 h3 (fun w hw => by
        have := (pays i hi' hN w hw h b b' h2.left h2.right h3 h4 (fun v hv hav => by rcases miss_port h2 hv with rfl | rfl; exacts [le_rfl, absurd hav h5]) fun v hv hav => by
          rcases miss_port h2 hv with rfl | rfl; exacts [absurd hav h6, le_rfl]).1
        linarith) (F (miss_swap h2))

/-- **At the last cut `j` that is no pair the way home may begin at either port**, as in `doorBoth_turn`, but `K j` only pays two links of which one is the least at its port. -/
theorem doorShare_turn (way : DoorRunsWay G B lo hi N S p q W) (cut : ∀ i < N, MissCut G p q i (k i)) (hj : j < N) (kj : ThreeOpen (k j)) (hjk : k j ≠ .pair) (after : ∀ i, j < i → i < N → k i = .pair)
    (pays : ∀ i, j < i → i < N → DoorRunsPays G B lo hi p q (K i) θ i) (big : DoorShareTwo G B lo hi p q (K j) j) :
    ∀ {a a'}, GrowthPair p q j a a' → DoorRunsHome G B lo hi N S W K e j a a ∧ DoorRunsHome G B lo hi N S W K e j a a' := by
  have tail := doorShare_tail (e := e) way cut after pays (N - (j + 1)) (j + 1) (by omega) (by omega)
  have c := cut j hj
  rcases kj with hk | hk | hk
  · -- a full cut: the cheaper link of the port, and any link home
    rw [hk] at c
    have all : ∀ {a a' h}, GrowthPair p q j a a' → (h = p j ∨ h = q j) → DoorRunsHome G B lo hi N S W K e j a h := fun {a a' h} ha hh => doorShare_out way hj ha hh big fun y hy _ => by
      obtain ⟨y', hp⟩ := oneSided_other hy
      rcases tail with F | F
      exacts [⟨y, hy, c h y hh hy, F hp⟩, ⟨y', hp.right, c h y' hh hp.right, F hp⟩]
    intro a a' h
    exact ⟨all h h.left, all h h.right⟩
  · exact (hjk hk).elim
  · rw [hk] at c
    obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
    -- the link from `u'` is the only one there; of the two links from `u` one is the least
    have only : ∀ {w : Sym2 V → ℝ} y, (y = p (j + 1) ∨ y = q (j + 1)) → G.Adj u' y → w s(u', b) ≤ w s(u', y) := fun y hy l => by
      rcases miss_port h2 hy with rfl | rfl
      exacts [le_rfl, absurd l h6]
    have one : ∀ w, GrowthOk G B lo hi w → ∀ x y, (x = p j ∨ x = q j) → (y = p (j + 1) ∨ y = q (j + 1)) → G.Adj x y → w s(u', b) + w s(x, y) ≤ K j w := fun w hw x y hx hy l => big w hw _ _ _ _ h1.right hx h2.left hy h5 l only
    have two : ∀ w, GrowthOk G B lo hi w → w s(u, b) + w s(u, b') ≤ K j w := fun w hw => by
      rcases le_total (w s(u, b)) (w s(u, b')) with c | c
      · exact big w hw _ _ _ _ h1.left h1.left h2.left h2.right h3 h4 fun y hy _ => by rcases miss_port h2 hy with rfl | rfl <;> [exact le_rfl; exact c]
      · rw [add_comm]
        exact big w hw _ _ _ _ h1.left h1.left h2.right h2.left h4 h3 fun y hy _ => by rcases miss_port h2 hy with rfl | rfl <;> [exact c; exact le_rfl]
    have nb : ∀ {y}, (y = p (j + 1) ∨ y = q (j + 1)) → G.Adj u' y → y = b := fun hy l => (miss_port h2 hy).resolve_right fun e => h6 (e ▸ l)
    intro a a' h
    rcases tail with F | F <;> rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨way.first hj h h2.left h2.left h.left h5 h3 (fun w hw => one w hw _ _ h.left h2.left h3) (F h2), way.first hj h h2.left h2.left h.right h5 h5 (fun w hw => one w hw _ _ h.right h2.left h5) (F h2)⟩
    · exact ⟨way.first hj h h2.left h2.left h.left h3 h5 (fun w hw => by rw [add_comm]; exact one w hw _ _ h.right h2.left h3) (F h2), doorShare_out way hj h h.right big fun y hy l => by
        obtain ⟨y', hp⟩ := oneSided_other hy
        exact ⟨y, hy, l, F hp⟩⟩
    · exact ⟨way.first hj h h2.left h2.right h.left h5 h4 (fun w hw => one w hw _ _ h.left h2.right h4) (F h2), way.final hj h h2.left h2.right h3 h4 two (F h2)⟩
    · exact ⟨way.first hj h h2.right h2.left h.left h4 h5 (fun w hw => by rw [add_comm]; exact one w hw _ _ h.right h2.right h4) (F (miss_swap h2)), way.first hj h h2.left h2.right h.right h3 h4 two (F h2)⟩

/-- **A round trip from one port of the first part**, with these payments (compare `doorBoth_circle`). -/
theorem doorShare_circle (R : DoorRunsRow G B lo hi N S p q W K θ) (cut : ∀ i < N, MissCut G p q i (k i)) (hj : j < N) (kj : ThreeOpen (k j)) (hjk : k j ≠ .pair) (after : ∀ i, j < i → i < N → k i = .pair) (big : DoorShareTwo G B lo hi p q (K j) j) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ j ∈ Finset.range (N + 1), W j w + ∑ j ∈ Finset.range N, K j w := by
  have both := fun {a a'} => doorShare_turn (e := p 0) (a := a) (a' := a') R.way cut hj kj hjk after (fun i _ hN => R.pay i hN) big
  have down : ∀ d i, i + d = j → ∀ {a a'}, GrowthPair p q i a a' → DoorRunsHome G B lo hi N S W K (p 0) i a a ∧ DoorRunsHome G B lo hi N S W K (p 0) i a a' := by
    intro d
    induction d with
    | zero => intro i hd; obtain rfl : i = j := by omega
              exact both
    | succ d ih =>
      intro i hd
      have F := fun {a a'} => ih (i + 1) (by omega) (a := a) (a' := a')
      exact fun {a a'} h => ⟨R.same (by omega) F h, R.other (by omega) (fun h => (F h).1) h⟩
  have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay (R.mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (by simp) fun _ _ => le_rfl
  refine ((down j 0 (by omega) (Or.inl ⟨rfl, rfl⟩)).1 _ (fun _ h => h) ∅ _ st).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
  simp only [doorRunsRest, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib]
  linarith

end Turn

section Ratio

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ} {i j : ℕ} {W : ℕ → (Sym2 V → ℝ) → ℝ}
  {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ}

/-- What cut `i` costs there and back; at the last cut `j` that is no pair, one link that is the least at its port, and any other one. -/
noncomputable def doorSharePay (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (j i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  if i = j then 201 / 100 * o + max (oneSidedMixPort G p q o i w (p i)) (oneSidedMixPort G p q o i w (q i)) else doorRunsCut G p q o i w

omit [DecidableEq V] in
/-- **With `1/5 o` less at cut `j` these payments have the two bounds against closed tours** (`doorBoth_pay_le` needs `6/5 o`). -/
theorem doorShare_pay_le {m : ℝ} (o0 : 0 < o) (hx : o ≤ oneSidedMixPort G p q o i w (p i) ∧ oneSidedMixPort G p q o i w (p i) ≤ 201 / 100 * o) (hz : o ≤ oneSidedMixPort G p q o i w (q i) ∧ oneSidedMixPort G p q o i w (q i) ≤ 201 / 100 * o)
    (hm : min (min (oneSidedMixPort G p q o i w (p i)) (oneSidedMixPort G p q o i w (q i))) (9 / 5 * o) ≤ m) :
    (doorSharePay G p q o j i w - if i = j then 1 / 5 * o else 0) ≤ oneSidedMixRatio * (2 * m) ∧
      (doorSharePay G p q o j i w - if i = j then 1 / 5 * o else 0) ≤ oneSidedMixRatio * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - 9 / 8 * o := by
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have c := doorRuns_cost_le o0 β1 hx.1 hz.1 hx.2 hz.2 hm
  have m0 : o ≤ m := le_trans (le_min (le_min hx.1 hz.1) (by linarith)) hm
  unfold doorSharePay
  split_ifs
  · generalize oneSidedMixPort G p q o i w (p i) = x at *
    generalize oneSidedMixPort G p q o i w (q i) = z at *
    have b1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ x + z)
    have b2 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ 2 * m)
    rcases max_choice x z with e | e <;> rw [e] <;> constructor <;> linarith
  · rw [sub_zero]; exact c

/-- **The round trip of a run with these payments.** -/
theorem doorShare_trip (X : DoorRunsCuts G lo hi N S p q o k) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hB : growthNodes N S ⊆ B) (hW : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (W i))
    (hj : j < N) (kj : ThreeOpen (k j)) (hjk : k j ≠ .pair) (after : ∀ i, j < i → i < N → k i = .pair) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ i ∈ Finset.range (N + 1), W i w + ∑ i ∈ Finset.range N, doorSharePay G p q o j i w := by
  have o0 := X.pos
  have base := X.row (B := B) (W := W) hm hB hW
  have row : DoorRunsRow G B lo hi N S p q W (doorSharePay G p q o j) (13 / 10 * o) := by
    refine ⟨hW, base.mem, base.link, fun i hi w hw a a' h y y' hy hy' h1 h2 n1 n2 => ?_⟩
    unfold doorSharePay
    by_cases c : i = j
    · simp only [ite_eq_left c]
      have a1 := (X.port hm hB hw hi h.left).2 y hy h1 n1
      have a2 := (X.port hm hB hw hi h.right).2 y' hy' h2 n2
      have b1 := (X.range hm hB hw hi h.left hy h1).2
      have b2 := (X.range hm hB hw hi h.right hy' h2).2
      have m : w s(a, y) ≤ max (oneSidedMixPort G p q o i w (p i)) (oneSidedMixPort G p q o i w (q i)) ∧ w s(a', y') ≤ max (oneSidedMixPort G p q o i w (p i)) (oneSidedMixPort G p q o i w (q i)) := by
        rw [← a1, ← a2]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨le_max_left _ _, le_max_right _ _⟩, ⟨le_max_right _ _, le_max_left _ _⟩]
      exact ⟨by linarith [m.1], fun _ => by linarith [m.1], fun _ => by linarith [m.2]⟩
    · simp only [ite_eq_right c]
      exact base.pay i hi w hw h y y' hy hy' h1 h2 n1 n2
  refine doorShare_circle row X.cut hj kj hjk after fun w hw u u' v v' hu hu' hv hv' h1 h2 n => ?_
  have a1 := (X.port hm hB hw hj hu).2 v hv h1 n
  have a2 := (X.range hm hB hw hj hu' hv' h2).2
  simp only [doorSharePay, ite_true]
  have : w s(u, v) ≤ max (oneSidedMixPort G p q o j w (p j)) (oneSidedMixPort G p q o j w (q j)) := by
    rw [← a1]
    rcases hu with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  linarith

/-- What a block that may owe `D` needs for its round trips (compare `DoorBothRound`). -/
def DoorShareRound (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (T : Finset V) (a b : V) (D : ℝ) : Prop :=
  ∃ R R' : (Sym2 V → ℝ) → ℝ, (∀ B, T ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) a a T R ∧ GrowthPlan G B (GrowthOk G B lo hi) b b T R') ∧
    ∀ w, GrowthOk G T lo hi w → ∀ μ, ClosedUse G T a b μ → Even (closedDeg T μ a) → ClosedJoin T a b μ → R w ≤ oneSidedMixRatio * closedCost T μ w + D ∧ R' w ≤ oneSidedMixRatio * closedCost T μ w + D

/-- **The round trips of a run without its link, with a cut that is no pair**: they owe `1/5 o`. -/
theorem doorShare_round (X : DoorBothLink G lo hi M S p q o k) (full : ∃ f < M, k f ≠ .pair) (P : ∀ i ≤ M, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) :
    DoorShareRound G lo hi (growthNodes M S) (p 0) (q M) (1 / 5 * o) := by
  have o0 := X.pos
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have βo := mul_le_mul_of_nonneg_right β1 o0.le
  have M0 : 0 < M := by obtain ⟨f, hf, -⟩ := full; omega
  have sub : ∀ i ≤ M, S i ⊆ growthNodes M S := fun i hi => growth_sub hi S
  obtain ⟨j, hj, hjk, after⟩ := doorBoth_last full
  obtain ⟨j', hj', hjk', after'⟩ : ∃ j < M, (k (M - 1 - j)).rev ≠ .pair ∧ ∀ i, j < i → i < M → (k (M - 1 - i)).rev = .pair := doorBoth_last (k := fun j => (k (M - 1 - j)).rev) (by
    obtain ⟨n, hn, kn⟩ := full
    exact ⟨M - 1 - n, by omega, by rw [show M - 1 - (M - 1 - n) = n by omega]; exact doorBoth_rev_pair kn⟩)
  have Z := X.toDoorRunsCuts.rev X.opened
  have hmr : ∀ i ≤ M, q (M - i) ∈ S (M - i) ∧ p (M - i) ∈ S (M - i) := fun i _ => (X.mem _ (Nat.sub_le _ _)).symm
  have hBr : growthNodes M (fun j => S (M - j)) ⊆ growthNodes M S := by rw [firstLinks_nodes_rev]
  have FW : ∀ {B}, growthNodes M S ⊆ B → ∀ i ≤ M, ∀ {a a'}, GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (F i) := fun hB i hi a a' h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(P i hi).thru _ ((sub i hi).trans hB), (P i hi).back _ ((sub i hi).trans hB)]
  have sj : ∀ {j}, j < M → ∑ i ∈ Finset.range M, (if i = j then 1 / 5 * o else 0) = 1 / 5 * o := fun hj => by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hj)]
  refine ⟨fun w => ∑ i ∈ Finset.range (M + 1), F i w + ∑ i ∈ Finset.range M, doorSharePay G p q o j i w, fun w => ∑ i ∈ Finset.range (M + 1), F i w + ∑ i ∈ Finset.range M, doorSharePay G (fun j => q (M - j)) (fun j => p (M - j)) o j' i w, fun B hB => ⟨?_, ?_⟩, fun w hw μ U E J => ?_⟩
  · exact doorShare_trip X.toDoorRunsCuts X.mem hB (FW hB) hj (X.opened j hj) hjk after
  · have T := doorShare_trip (W := fun i => F (M - i)) Z hmr (hBr.trans hB) (fun i _ {a a'} h => FW hB _ (Nat.sub_le _ _) h.symm) hj' (threeOpen_rev (X.opened _ (by omega))) hjk' after'
    rw [firstLinks_nodes_rev] at T
    simp only [Nat.sub_zero] at T
    refine T.mono (fun _ h => h) subset_rfl fun w _ => ?_
    have : ∑ i ∈ Finset.range (M + 1), F (M - i) w = ∑ i ∈ Finset.range (M + 1), F i w := by simpa using Finset.sum_range_reflect (fun i => F i w) (M + 1)
    rw [this]
  · have key := doorShare_ratio_any X M0 (ρ := 9 / 8 * o) (Y := Yh) (κ := κ) (D := fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) (W := fun i => F i w) (K := fun i => doorSharePay G p q o j i w - if i = j then 1 / 5 * o else 0)
      (K' := fun i => doorSharePay G (fun j => q (M - j)) (fun j => p (M - j)) o j' i w - if i = j' then 1 / 5 * o else 0) (by linarith) (by linarith) (fun i hi' => by
        have Q := P i hi'
        exact ⟨Q.low.memp, Q.low.memq, Q.low.walk, Q.low.round, fun w hw μ U E => by
          rw [div_le_iff₀' (by linarith)]
          linarith [Q.split w hw μ U E]⟩) hw (fun i hi' => ⟨(P i hi').walk w (port_row_sub hi' hw), by rw [mul_div_cancel₀ _ (by linarith : oneSidedMixRatio ≠ 0)]; linarith⟩)
      (fun i hN => doorShare_pay_le o0 (X.toDoorRunsCuts.port X.mem subset_rfl hw hN (Or.inl rfl)).1 (X.toDoorRunsCuts.port X.mem subset_rfl hw hN (Or.inr rfl)).1 (doorRuns_miss o0))
      (fun i hN => doorShare_pay_le o0 (Z.port hmr hBr hw hN (Or.inl rfl)).1 (Z.port hmr hBr hw hN (Or.inr rfl)).1 (doorRuns_miss o0)) U E J
    simp only [Finset.sum_sub_distrib, sj hj, sj hj'] at key
    constructor <;> linarith [key.1, key.2]

end Ratio

/-! ## The plans of a run without its link -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {M N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o θ : ℝ} {k : ℕ → MissKind} {A Ah L g κ e : ℕ → ℝ} {Y Yh F R R' K : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ} {i j : ℕ}

/-- The round trip of a run of pairs, for any payments `K i`: the robot turns in part `j` (`doorNoFull_circle` with the numbers of the parts). -/
theorem doorShare_loop (X : DoorRunsCuts G lo hi N S p q o k) (kp : ∀ i < N, k i = .pair) (hB : ∀ i ≤ N, S i ⊆ B) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hj : j ≤ N)
    (pays : ∀ i < N, i ≠ j → DoorRunsPays G B lo hi p q (K i) θ i)
    (big : j < N → ∀ w, GrowthOk G B lo hi w → ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' → w s(u, v) + w s(u', v') ≤ K j w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ i ∈ Finset.range (N + 1), (2 * Y i w - A i / 5000 - g i) + (L j + g j) + ∑ i ∈ Finset.range N, K i w := by
  have a := (P j hj).posW
  have b := (P j hj).posL
  unfold threeW at a
  have T := doorNoFull_circle (S := S) (W := fun i w => 2 * Y i w - A i / 5000 - g i + if i = j then L j + g j else 0) (K := K) (θ := θ) (way := ⟨fun i hi {a a'} h => (doorWalks_last_walk (S := S) (P i hi) h).mono (fun _ h => h) subset_rfl fun w _ => by split_ifs <;> linarith,
    fun i hi x hx => hB i hi (by rcases hx with rfl | rfl; exacts [(P i hi).memp, (P i hi).memq]), fun i hi x hx => X.link hi hx⟩) (fun i hi => by have := X.cut i hi; rwa [kp i hi] at this) hj (fun a ha => by
      simp only [ite_true]
      rcases ha with rfl | rfl
      · exact (P j hj).loop.mono (fun _ h => h) subset_rfl fun w _ => by linarith
      · exact (P j hj).pool.mono (fun _ h => h) subset_rfl fun w _ => by linarith) pays big
  refine T.mono (fun _ h => h) subset_rfl fun w _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]

/-- The same against the least links. -/
theorem doorShare_loop_low (X : DoorRunsCuts G lo hi N S p q o k) (kp : ∀ i < N, k i = .pair) (hB : ∀ i ≤ N, S i ⊆ B) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hj : j ≤ N) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 - ∑ j ∈ Finset.range (N + 1), g j + N * (2 * fullCutsBand * o - o) + (L j + g j) + 3 / 2 * o := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  refine (doorShare_loop (θ := (2 * fullCutsBand * o + o) / 2) (K := fun i w => doorWalksCut G p q o (2 * fullCutsBand * o) k (9 / 5 * o) i w + if i = j then 2 * fullCutsBand * o - o else 0) X kp hB P hj (fun i hi ne => ?_) fun hm w hw u u' v v' hu hu' hv hv' h1 h2 => ?_).mono (fun _ h => h) subset_rfl fun w _ => ?_
  · have := doorWalks_pays R t1 hi (by rw [kp i hi]; rfl)
    simpa only [ite_eq_right ne, add_zero] using this
  · have a1 := (R.lim hm hw hu hv h1).2
    have a2 := (R.lim hm hw hu' hv' h2).2
    have m0 : o ≤ missCut G p q (9 / 5 * o) (fun _ => o) j w := doorAlone_cut_ge (by linarith) (by linarith) fun x y hx hy h => (R.lim hm hw hx hy h).1
    unfold doorWalksCut
    rw [kp j hm]
    simp only [fullCutsBonus, ite_true]
    beta_reduce at a1 a2 ⊢
    linarith
  · have e : ∑ i ∈ Finset.range N, doorWalksCut G p q o (2 * fullCutsBand * o) k (9 / 5 * o) i w = ∑ i ∈ Finset.range N, (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w + (2 * fullCutsBand * o - o)) :=
      Finset.sum_congr rfl fun i hi => by unfold doorWalksCut; rw [kp i (Finset.mem_range.1 hi)]; simp [fullCutsBonus]
    have s : ∑ i ∈ Finset.range N, (if i = j then 2 * fullCutsBand * o - o else 0) ≤ 2 * fullCutsBand * o - o := by rw [Finset.sum_ite_eq']; split_ifs <;> linarith
    unfold missLow
    rw [Finset.sum_add_distrib, e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_div]
    linarith

variable (X : DoorBothLink G lo hi M S p q o k)

include X

/-- **The walks through a run, in both directions**: a full cut lets the robot gain what every part can gain, less `o`, or walk once through every part; without a full cut it turns in part `j`. -/
theorem doorShare_walks (hB : growthNodes M S ⊆ B) (P : ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) {f : (Sym2 V → ℝ) → ℝ}
    (hf : ((∃ f < M, k f = .full) ∧ ∀ w, 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) + o ≤ f w) ∨
      ((∃ f < M, k f = .full) ∧ ∀ w, 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), g j + M * (2 * fullCutsBand * o - 2 * o) ≤ f w) ∨
      ∃ j ≤ M, ∀ w, 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) + max o (L j + g j) ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (q M) (growthNodes M S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (q M) (p 0) (growthNodes M S) f := by
  have sub : ∀ i ≤ M, S i ⊆ B := fun i hi' => (growth_sub hi' S).trans hB
  have rf : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (M + 1), f (M - j) = ∑ j ∈ Finset.range (M + 1), f j := fun f => by simpa using Finset.sum_range_reflect f (M + 1)
  have Z := X.toDoorRunsCuts.rev X.opened
  have T : ∀ i < M, ThreeOpen (k (M - 1 - i)).rev := fun i hi' => threeOpen_rev (X.opened _ (by omega))
  have both : (∃ f < M, k f = .full) → _ := fun ⟨n, hn, kn⟩ => And.intro (doorBoth_home X.toDoorRunsCuts P sub X.opened hn kn (Or.inr rfl))
    (doorBoth_home (a := p 0) Z (doorBoth_back P) (fun i _ => sub _ (Nat.sub_le _ _)) T (f := M - 1 - n) (by omega) (by rw [show M - 1 - (M - 1 - n) = n by omega, kn]; rfl) (Or.inr (by rw [Nat.sub_self])))
  rw [firstLinks_nodes_rev] at both
  simp only [doorBoth_low_rev, Nat.sub_zero] at both
  rw [rf A, rf g, rf fun j => rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)] at both
  rcases hf with ⟨full, hf⟩ | ⟨full, hf⟩ | ⟨j, hj, hf⟩
  · obtain ⟨home, out⟩ := both full
    exact ⟨out.1.mono (fun _ h => h) subset_rfl fun w _ => hf w, home.1.mono (fun _ h => h) subset_rfl fun w _ => hf w⟩
  · obtain ⟨home, out⟩ := both full
    exact ⟨out.2.mono (fun _ h => h) subset_rfl fun w _ => hf w, home.2.mono (fun _ h => h) subset_rfl fun w _ => hf w⟩
  · have home := doorNoFull_home (a := q M) X.toDoorRunsCuts P sub X.opened hj (Or.inr rfl)
    have out := doorNoFull_home (a := p 0) (i := M - j) Z (doorBoth_back P) (fun i _ => sub _ (Nat.sub_le _ _)) T (Nat.sub_le _ _) (Or.inr (by rw [Nat.sub_self]))
    rw [firstLinks_nodes_rev] at out
    simp only [doorBoth_low_rev, Nat.sub_zero] at out
    rw [rf A, rf fun j => rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j), show M - (M - j) = j by omega] at out
    exact ⟨out.mono (fun _ h => h) subset_rfl fun w _ => hf w, home.mono (fun _ h => h) subset_rfl fun w _ => hf w⟩

/-- **The round trips from both ends, against the least links**, for any kinds of the cuts; the numbers of part `j` count only if all cuts are pairs. -/
theorem doorShare_trips (hB : growthNodes M S ⊆ B) (P : ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) {u : ℝ} (u0 : 0 ≤ u) (hu : (∃ f < M, k f ≠ .pair) ∨ ∃ j ≤ M, L j + g j ≤ u) {f : (Sym2 V → ℝ) → ℝ}
    (hf : ∀ w, 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), g j + (M * (2 * fullCutsBand * o - o) - (∑ j ∈ Finset.range M, fullCutsBonus (k j)) * o) + 4 * o + u ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes M S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (q M) (q M) (growthNodes M S) f := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have sub : ∀ i ≤ M, S i ⊆ B := fun i hi' => (growth_sub hi' S).trans hB
  have rf : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (M + 1), f (M - j) = ∑ j ∈ Finset.range (M + 1), f j := fun f => by simpa using Finset.sum_range_reflect f (M + 1)
  have Z := X.toDoorRunsCuts.rev X.opened
  have bf : ∑ j ∈ Finset.range M, fullCutsBonus (k (M - 1 - j)).rev = ∑ j ∈ Finset.range M, fullCutsBonus (k j) := by
    rw [← Finset.sum_range_reflect (fun j => fullCutsBonus (k j)) M]
    exact Finset.sum_congr rfl fun j _ => fullCuts_bonus_rev _
  by_cases full : ∃ f < M, k f ≠ .pair
  · constructor
    · refine (doorBoth_reach (doorAlone_core X.toDoorRunsCuts P sub) (fun {a a'} h => doorWalks_last_walk (P M le_rfl) h) t1 X.opened full).mono (fun _ h => h) subset_rfl fun w _ => le_trans ?_ (hf w)
      rw [doorAlone_rest_sum]; linarith
    · obtain ⟨n, hn, kn⟩ := full
      have T := doorBoth_reach (doorAlone_core Z (doorBoth_back P) fun i _ => sub _ (Nat.sub_le _ _)) (fun {a a'} h => doorWalks_last_walk (p := fun j => q (M - j)) (q := fun j => p (M - j)) (S := fun j => S (M - j)) (A := fun j => A (M - j)) (g := fun j => g (M - j)) (L := fun j => L (M - j)) (Y := fun j => Y (M - j)) (doorBoth_back P M le_rfl) h) t1
        (fun i hi' => threeOpen_rev (X.opened _ (by omega))) ⟨M - 1 - n, by omega, by rw [show M - 1 - (M - 1 - n) = n by omega]; exact doorBoth_rev_pair kn⟩
      rw [firstLinks_nodes_rev] at T
      refine T.mono (fun _ h => h) subset_rfl fun w _ => le_trans ?_ (hf w)
      rw [doorAlone_rest_sum, doorBoth_low_rev, rf A, rf g, bf]; linarith
  · obtain ⟨j, hj, hu⟩ := hu.resolve_left full
    have kp : ∀ i < M, k i = .pair := fun i hi => by_contra fun h => full ⟨i, hi, h⟩
    have bonus : ∑ j ∈ Finset.range M, fullCutsBonus (k j) = 0 := Finset.sum_eq_zero fun j hj => by rw [kp j (Finset.mem_range.1 hj)]; rfl
    rw [bonus] at hf
    constructor
    · exact (doorShare_loop_low X.toDoorRunsCuts kp sub P hj).mono (fun _ h => h) subset_rfl fun w _ => le_trans (by linarith) (hf w)
    · have T := doorShare_loop_low (j := M - j) Z (fun i hi => by rw [kp _ (by omega)]; rfl) (fun i _ => sub _ (Nat.sub_le _ _)) (doorBoth_back P) (Nat.sub_le _ _)
      rw [firstLinks_nodes_rev] at T
      refine T.mono (fun _ h => h) subset_rfl fun w _ => le_trans ?_ (hf w)
      rw [doorBoth_low_rev, rf A, rf g, show M - (M - j) = j by omega]; linarith

omit [DecidableEq V] X in
/-- What the two links behind the turn cost, less `1/5 o`. -/
theorem doorShare_two_le {x z m : ℝ} (o0 : 0 < o) (hx : o ≤ x ∧ x ≤ 201 / 100 * o) (hz : o ≤ z ∧ z ≤ 201 / 100 * o) (hm : min (min x z) (9 / 5 * o) ≤ m) :
    2 * max x z - 1 / 5 * o ≤ oneSidedMixRatio * (2 * m) ∧ 2 * max x z - 1 / 5 * o ≤ oneSidedMixRatio * (x + z) - (oneSidedMixRatio * o - 3 / 400000 * o) := by
  have m0 : o ≤ m := le_trans (le_min (le_min hx.1 hz.1) (by linarith)) hm
  unfold oneSidedMixRatio
  rcases max_choice x z with e | e <;> rw [e] <;> constructor <;> linarith

/-- **The round trips of a run of pairs, against closed tours**: half of what the parts gain pays the turn. -/
theorem doorShare_round_pairs (kp : ∀ i < M, k i = .pair) (hj : j < M)
    (P : ∀ i ≤ M, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (turn : L j + g j ≤ (∑ i ∈ Finset.range (M + 1), g i) / 2) :
    DoorShareRound G lo hi (growthNodes M S) (p 0) (q M) (1 / 5 * o) := by
  have o0 := X.pos
  have sub : ∀ i ≤ M, S i ⊆ growthNodes M S := fun i hi => growth_sub hi S
  have Z := X.toDoorRunsCuts.rev X.opened
  have hmr : ∀ i ≤ M, q (M - i) ∈ S (M - i) ∧ p (M - i) ∈ S (M - i) := fun i _ => (X.mem _ (Nat.sub_le _ _)).symm
  have hBr : growthNodes M (fun j => S (M - j)) ⊆ growthNodes M S := by rw [firstLinks_nodes_rev]
  have kr : ∀ i < M, (k (M - 1 - i)).rev = .pair := fun i hi => by rw [kp _ (by omega)]; rfl
  have rf : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (M + 1), f (M - j) = ∑ j ∈ Finset.range (M + 1), f j := fun f => by simpa using Finset.sum_range_reflect f (M + 1)
  -- the payments: behind the turn two links of any port, elsewhere those of `doorNoFull_pays`
  let Kj : (ℕ → V) → (ℕ → V) → ℕ → ℕ → (Sym2 V → ℝ) → ℝ := fun p q j i w => if i = j then 2 * max (oneSidedMixPort G p q o i w (p i)) (oneSidedMixPort G p q o i w (q i)) else doorRunsCut G p q o i w
  have pays : ∀ {B : Finset V} {p q : ℕ → V} {S : ℕ → Finset V} {k : ℕ → MissKind} {j : ℕ}, DoorRunsCuts G lo hi M S p q o k → (∀ i ≤ M, p i ∈ S i ∧ q i ∈ S i) → growthNodes M S ⊆ B → (∀ i < M, k i = .pair) → ∀ i < M, i ≠ j → DoorRunsPays G B lo hi p q (Kj p q j i) (13 / 10 * o) i :=
    fun X hm hB kp i hi ne => by
      have := (doorNoFull_pays (j := _) X hm hB kp).1 i hi ne
      simpa only [Kj, ite_eq_right ne, add_zero] using this
  have big : ∀ {B : Finset V} {p q : ℕ → V} {S : ℕ → Finset V} {k : ℕ → MissKind} {j : ℕ}, DoorRunsCuts G lo hi M S p q o k → (∀ i ≤ M, p i ∈ S i ∧ q i ∈ S i) → growthNodes M S ⊆ B → (∀ i < M, k i = .pair) → j < M → ∀ w, GrowthOk G B lo hi w →
      ∀ u u' v v', (u = p j ∨ u = q j) → (u' = p j ∨ u' = q j) → (v = p (j + 1) ∨ v = q (j + 1)) → (v' = p (j + 1) ∨ v' = q (j + 1)) → G.Adj u v → G.Adj u' v' → w s(u, v) + w s(u', v') ≤ Kj p q j j w :=
    fun {B p q S k j} X hm hB kp hj w hw u u' v v' hu hu' hv hv' h h' => by
      have le : ∀ {u}, (u = p j ∨ u = q j) → oneSidedMixPort G p q o j w u ≤ max (oneSidedMixPort G p q o j w (p j)) (oneSidedMixPort G p q o j w (q j)) := fun hu => by
        rcases hu with rfl | rfl
        exacts [le_max_left _ _, le_max_right _ _]
      rw [← doorNoFull_pair_port X hm hB hw hj (kp j hj) hu hv h, ← doorNoFull_pair_port X hm hB hw hj (kp j hj) hu' hv' h']
      simp only [Kj, ite_true]
      linarith [le hu, le hu']
  have num : ∀ {p q : ℕ → V} {S' : ℕ → Finset V} {k : ℕ → MissKind} {j : ℕ} {w : Sym2 V → ℝ}, DoorRunsCuts G lo hi M S' p q o k → (∀ i ≤ M, p i ∈ S' i ∧ q i ∈ S' i) → growthNodes M S' ⊆ growthNodes M S → GrowthOk G (growthNodes M S) lo hi w → ∀ i < M,
      (Kj p q j i w - if i = j then 1 / 5 * o else 0) ≤ oneSidedMixRatio * (2 * missCut G p q (9 / 5 * o) (fun _ => o) i w) ∧
        (Kj p q j i w - if i = j then 1 / 5 * o else 0) ≤ oneSidedMixRatio * (oneSidedMixPort G p q o i w (p i) + oneSidedMixPort G p q o i w (q i)) - (oneSidedMixRatio * o - 3 / 400000 * o) := fun {p q S' k j w} X hm hB hw i hN => by
    have a := (X.port hm hB hw hN (Or.inl rfl)).1
    have b := (X.port hm hB hw hN (Or.inr rfl)).1
    by_cases c : i = j
    · simp only [Kj, ite_eq_left c]; exact doorShare_two_le o0 a b (doorRuns_miss o0)
    · simp only [Kj, ite_eq_right c, sub_zero]; exact doorNoFull_cost_le o0 a.1 b.1 a.2 b.2 (doorRuns_miss o0)
  have sj : ∀ m, ∑ i ∈ Finset.range M, (if i = m then 1 / 5 * o else 0) ≤ 1 / 5 * o := fun m => by rw [Finset.sum_ite_eq']; split_ifs <;> linarith
  refine ⟨fun w => ∑ i ∈ Finset.range (M + 1), (2 * Y i w - A i / 5000 - g i) + (L j + g j) + ∑ i ∈ Finset.range M, Kj p q j i w,
    fun w => ∑ i ∈ Finset.range (M + 1), (2 * Y i w - A i / 5000 - g i) + (L j + g j) + ∑ i ∈ Finset.range M, Kj (fun j => q (M - j)) (fun j => p (M - j)) (M - j) i w, fun B hB => ⟨?_, ?_⟩, fun w hw μ U E J => ?_⟩
  · exact doorShare_loop X.toDoorRunsCuts kp (fun i hi => (sub i hi).trans hB) (fun i hi => (P i hi).2.run _ ((sub i hi).trans hB)) hj.le (pays X.toDoorRunsCuts X.mem hB kp) (big X.toDoorRunsCuts X.mem hB kp)
  · have T := doorShare_loop (j := M - j) Z kr (fun i _ => (sub _ (Nat.sub_le _ _)).trans hB) (doorBoth_back fun i hi => (P i hi).2.run _ ((sub i hi).trans hB)) (Nat.sub_le _ _) (pays Z hmr (hBr.trans hB) kr) (big Z hmr (hBr.trans hB) kr)
    rw [firstLinks_nodes_rev] at T
    refine T.mono (fun _ h => h) subset_rfl fun w _ => ?_
    rw [rf fun i => 2 * Y i w - A i / 5000 - g i, show M - (M - j) = j by omega]
  · have key := doorShare_ratio_any X (by omega) (ρ := oneSidedMixRatio * o - 3 / 400000 * o) (Y := Yh) (κ := κ) (D := fun i w => Yh i w + κ i) (W := fun i => 2 * Y i w - A i / 5000 - g i / 2) (K := fun i => Kj p q j i w - if i = j then 1 / 5 * o else 0)
      (K' := fun i => Kj (fun j => q (M - j)) (fun j => p (M - j)) (M - j) i w - if i = M - j then 1 / 5 * o else 0) (by unfold oneSidedMixRatio; linarith) (by linarith) (fun i hi => (P i hi).2.low) hw (fun i hi => by
        obtain ⟨a, b, c, d⟩ := (P i hi).1
        have h := (P i hi).2.one w (port_row_sub hi hw)
        unfold oneSidedMixRatio at h ⊢
        constructor <;> linarith) (num X.toDoorRunsCuts X.mem subset_rfl hw) (num Z hmr hBr hw) U E J
    have e : ∑ i ∈ Finset.range (M + 1), (2 * Y i w - A i / 5000 - g i / 2) = ∑ i ∈ Finset.range (M + 1), (2 * Y i w - A i / 5000 - g i) + (∑ i ∈ Finset.range (M + 1), g i) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have sd : ∀ (K : ℕ → ℝ) (m : ℕ), ∑ i ∈ Finset.range M, (K i - if i = m then 1 / 5 * o else 0) = ∑ i ∈ Finset.range M, K i - ∑ i ∈ Finset.range M, (if i = m then 1 / 5 * o else 0) := fun K m => by rw [Finset.sum_sub_distrib]
    rw [e, sd, sd] at key
    constructor <;> linarith [key.1, key.2, sj j, sj (M - j)]

end Plans

/-! ## The walks of a long run without its link -/

section Far

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {A L g e : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ}

omit [DecidableEq V] in
/-- Port costs only depend on the cuts before the part. -/
theorem doorShare_cost_congr {κ z : ℕ → ℝ} {W W₂ : ℕ → Bool → Bool → ℝ} : ∀ n, (∀ i < n, ∀ x y, W i x y = W₂ i x y) → ∀ y, portCost κ z W n y = portCost κ z W₂ n y
  | 0, _, _ => rfl
  | n + 1, h, y => by
    have ih := doorShare_cost_congr (κ := κ) (z := z) n fun i hi => h i (by omega)
    rw [port_cost_next false, port_cost_next (W := W₂) false, ih, ih, h n (Nat.lt_succ_self n), h n (Nat.lt_succ_self n)]

variable (X : DoorBothLink G lo hi M S p q o k)

include X

/-- The port costs of the run do not see the weight of the single link behind it. -/
theorem doorShare_arrive_point {T : SimpleGraph V} {p' q' : ℕ → V} {κ : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} (hm : ∀ i ≤ M, p' i ∈ growthNodes M S ∧ q' i ∈ growthNodes M S) :
    portArrive T p' q' κ Z o w M = portArrive T p' q' κ (fun i _ => Z i w) o (doorSharePoint p q M o w) M := by
  have c := doorShare_cost_congr (κ := κ) (z := fun j => Z j w) (W := portWeight T p' q' o w) (W₂ := portWeight T p' q' o (doorSharePoint p q M o w)) M fun i hi x y => by
    have m : ∀ i ≤ M, ∀ x, closedPort p' q' i x ∈ growthNodes M S := fun i hi x => by cases x; exacts [(hm i hi).1, (hm i hi).2]
    unfold portWeight
    by_cases h : T.Adj (closedPort p' q' i x) (closedPort p' q' (i + 1) y)
    · rw [missWeight_adj h, missWeight_adj h, doorShare_point_old X (m i hi.le x) (m _ hi y)]
    · rw [missWeight_not h, missWeight_not h]
  unfold portArrive portMin
  rw [c, c]

/-- **The walks through a long run, in both directions**, against the offline bound: `doorNoFull_walks` without the single link. -/
theorem doorShare_far (M0 : 0 < M) (hB : growthNodes M S ⊆ B) (P : ∀ i ≤ M, MixedRun G (S i) lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (he : ∀ i ≤ M, 0 ≤ e i ∧ L i ≤ 2 * e i + 23 / 20 * o) {f : (Sym2 V → ℝ) → ℝ}
    (hf : ∀ w, GrowthOk G (growthNodes M S) lo hi w → 2 * doorNoFullTour G M p q o (fun i _ => Y i w + e i) (doorSharePoint p q M o w) + 80 * o * ∑ i ∈ Finset.range M, fullCutsBonus (k i) - (∑ i ∈ Finset.range (M + 1), A i) / 5000 - 3 / 100 * (M * o) + 10 * o ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (q M) (growthNodes M S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (q M) (p 0) (growthNodes M S) f := by
  have o0 := X.pos
  have sub : ∀ i ≤ M, S i ⊆ B := fun i hi' => (growth_sub hi' S).trans hB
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
  have go := doorNoFull_go XT M0 (fun _ _ h => h) (fun i hi => cut hi) kind sub Q (Or.inr rfl)
  have ret := doorNoFull_go (A := fun j => A (M - j)) (Z := fun j w => Y (M - j) w + e (M - j)) (d := p 0) (XT.rev op) M0 (fun _ _ h => h) (XT.rev op).cut (fun i hi => by
      rcases kind (M - 1 - i) (by omega) with h | h <;> simp only [h]
      exacts [Or.inl rfl, Or.inr rfl]) (fun i _ => sub _ (Nat.sub_le _ _)) (fun i _ => by
      have K := Q (M - i) (Nat.sub_le _ _)
      exact ⟨K.memq, K.memp, K.posA, K.posW, K.posL, K.back, K.thru, K.pool, K.loop⟩) (Or.inr (by rw [Nat.sub_self]))
  rw [firstLinks_nodes_rev] at ret
  simp only [Nat.sub_zero, Nat.sub_self] at ret
  have mem : ∀ i ≤ M, p i ∈ growthNodes M S ∧ q i ∈ growthNodes M S := fun i hi => ⟨growth_sub hi S (X.mem i hi).1, growth_sub hi S (X.mem i hi).2⟩
  constructor
  · refine (fullCuts_plan_sub go back subset_rfl wT).mono (fun _ h => h) subset_rfl fun w hw => le_trans ?_ (hf w (oneSidedNest_ok hB hw))
    have a := doorNoFull_arrive (w := doorSharePoint p q M o w) (Z := fun i _ => Y i w + e i) (Zq := fun i _ => Y i w + e i + if i = M then 23 / 40 * o else 0) (doorShare_point X (oneSidedNest_ok hB hw)) (doorShare_point_ok _) fun i hi => by simp only [ite_eq_right hi.ne, add_zero]; exact le_rfl
    rw [doorShare_arrive_point X mem]
    linarith
  · refine (fullCuts_plan_sub ret back subset_rfl wT).mono (fun _ h => h) subset_rfl fun w hw => le_trans ?_ (hf w (oneSidedNest_ok hB hw))
    have a := doorNoFull_return (w := doorSharePoint p q M o w) (Z := fun i _ => Y i w + e i) (Zq := fun i _ => Y (M - i) w + e (M - i) + if i = M then 23 / 40 * o else 0) (doorShare_point X (oneSidedNest_ok hB hw)) (doorShare_point_ok _) fun i hi => by simp only [ite_eq_right hi.ne, add_zero]; exact le_rfl
    have rf : ∑ j ∈ Finset.range (M + 1), A (M - j) = ∑ j ∈ Finset.range (M + 1), A j := by simpa using Finset.sum_range_reflect A (M + 1)
    rw [doorShare_arrive_point X (p' := fun j => q (M - j)) (q' := fun j => p (M - j)) fun i _ => (mem _ (Nat.sub_le _ _)).symm, rf]
    linarith

end Far

/-! ## The run without its link, as a block with debts -/

section Make

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ} {c d : V} {w : Sym2 V → ℝ}

/-- **What a run owes without a single link beside it**: `1/100 o` on a walk and `1/5 o` on a round trip. -/
def DoorShareRun (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (T : Finset V) (a b : V) : Prop := DoorShareBlock G lo hi o T a b (-(1 / 100 * o)) (1 / 5 * o) 0 (41 / 10 * o) 0 (2 * o)

/-- **The run without its link, from its plans** (compare `doorBoth_make_of`): for any offline bound `Φ`, and `Φh` for the second numbers of the parts. -/
theorem doorShare_make_of (o0 : 0 < o) (W : ∀ i ≤ M, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i))
    {Φ Φh : (Sym2 V → ℝ) → ℝ} {g' C κc κ' a b : ℝ} (b0 : 0 ≤ b) (hab : b ≤ 4000000 * a) (cmp : ∀ w, GrowthOk G (growthNodes M S) lo hi w → Φ w ≤ Φh w + (∑ i ∈ Finset.range (M + 1), Y i w - ∑ i ∈ Finset.range (M + 1), Yh i w) ∧
      ∑ i ∈ Finset.range (M + 1), Yh i w ≤ Φh w + b ∧ Φh w ≤ ∑ i ∈ Finset.range (M + 1), Yh i w + b)
    (off : ClosedPart G lo hi (growthNodes M S) c d Φ (fun w => Φ w + κc) (fun w => Φ w + κ')) (ofh : ClosedPart G lo hi (growthNodes M S) c d Φh (fun w => Φh w + κc) (fun w => Φh w + κ'))
    (walks : ∀ B, growthNodes M S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) c d (growthNodes M S) (fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 - g') ∧
      GrowthPlan G B (GrowthOk G B lo hi) d c (growthNodes M S) (fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 - g'))
    (trips : ∀ B, growthNodes M S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) c c (growthNodes M S) (fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 + C) ∧
      GrowthPlan G B (GrowthOk G B lo hi) d d (growthNodes M S) (fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 + C))
    (round : DoorShareRound G lo hi (growthNodes M S) c d (1 / 5 * o))
    (C0 : 0 ≤ C) (n2 : 2 / 100000 * C - 1 / 100 * o ≤ g') (n3 : 3 / 100000 * (C - κc / 2) - 1 / 100 * o ≤ g') (n4 : -g' ≤ κc) (k0 : 0 ≤ κc) (k1 : κ' ≤ κc) (k2 : κc - 4 * o ≤ κ') (k3 : -(2 * o) ≤ κ') :
    DoorShareRun G lo hi o (growthNodes M S) c d := by
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have le : ∀ {i}, i ∈ Finset.range (M + 1) → i ≤ M := fun hi => by have := Finset.mem_range.1 hi; omega
  have posA : 0 ≤ ∑ i ∈ Finset.range (M + 1), A i := Finset.sum_nonneg fun i hi => ((W i (le hi)).run _ subset_rfl).posA
  have posAh : 0 ≤ ∑ i ∈ Finset.range (M + 1), Ah i := Finset.sum_nonneg fun i hi => (W i (le hi)).posAh
  have ok' : ∀ {w}, GrowthOk G (growthNodes M S) lo hi w → ∀ i ∈ Finset.range (M + 1), GrowthOk G (S i) lo hi w := fun hw i hi => port_row_sub (le hi) hw
  have two : ∀ w, GrowthOk G (growthNodes M S) lo hi w → Φ w ≤ 30000000 * (∑ i ∈ Finset.range (M + 1), A i + a) := fun w hw => by
    have := Finset.sum_le_sum fun i hi => (W i (le hi)).two w (ok' hw i hi)
    rw [← Finset.mul_sum] at this
    obtain ⟨c1, c2, c3⟩ := cmp w hw
    linarith
  have cap : ∀ w, GrowthOk G (growthNodes M S) lo hi w → Φh w ≤ 30000000 * (∑ i ∈ Finset.range (M + 1), Ah i + a) := fun w hw => by
    have := Finset.sum_le_sum fun i hi => (W i (le hi)).cap w (ok' hw i hi)
    rw [← Finset.mul_sum] at this
    linarith [(cmp w hw).2.2]
  have gap : ∀ w, GrowthOk G (growthNodes M S) lo hi w → 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 ≤ 2 * Φh w - (∑ i ∈ Finset.range (M + 1), Ah i + a) / 5000 := fun w hw => by
    have a := Finset.sum_le_sum fun i hi => (W i (le hi)).gap w (ok' hw i hi)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at a
    linarith [(cmp w hw).1]
  have one : ∀ w, GrowthOk G (growthNodes M S) lo hi w → 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 ≤ oneSidedMixRatio * Φh w := fun w hw => by
    have a := Finset.sum_le_sum fun i hi => (W i (le hi)).one w (ok' hw i hi)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at a
    obtain ⟨c1, c2, c3⟩ := cmp w hw
    rw [eβ] at *; linarith
  obtain ⟨Rl, Rp, r1, r2⟩ := round
  refine ⟨∑ i ∈ Finset.range (M + 1), A i + a, ∑ i ∈ Finset.range (M + 1), Ah i + a, C, g', κc, κ', Φ, Φh, fun w => 2 * Φ w - (∑ i ∈ Finset.range (M + 1), A i + a) / 5000 - g', Rl, Rp, ⟨C0, by linarith, by linarith, k0, k0, k1, k2, k3⟩,
    fun B hB => (walks B hB).1, fun B hB => (walks B hB).2, fun B hB => (trips B hB).1, fun B hB => (trips B hB).2, off, ofh, by linarith, by linarith, two, cap, gap, one, fun B hB => (walks B hB).1, fun B hB => (walks B hB).2, fun w hw => by linarith [one w hw], fun w hw μ U E J => ?_, fun w hw μ U E => ?_,
    fun B hB => (r1 B hB).1, fun B hB => (r1 B hB).2, fun w hw μ U E J => (r2 w hw μ U E J).1, fun w hw μ U E J => (r2 w hw μ U E J).2⟩
  · have a := one w hw
    have b := mul_le_mul_of_nonneg_left (ofh.round w hw μ U E J) (by rw [eβ]; norm_num : 0 ≤ oneSidedMixRatio)
    rw [eβ] at a b ⊢; linarith
  · have a := one w hw
    have b := mul_le_mul_of_nonneg_left (ofh.split w hw μ U E) (by rw [eβ]; norm_num : 0 ≤ oneSidedMixRatio)
    rw [eβ] at a b ⊢; linarith

/-- The least-link bound counts at most `9/5 o` for each cut. -/
theorem doorShare_low_sum (X : DoorBothLink G lo hi M S p q o k) (hw : GrowthOk G (growthNodes M S) lo hi w) (Z : ℕ → (Sym2 V → ℝ) → ℝ) :
    ∑ i ∈ Finset.range (M + 1), Z i w ≤ missLow G M p q (9 / 5 * o) (fun _ => o) Z w + o ∧ missLow G M p q (9 / 5 * o) (fun _ => o) Z w + o ≤ ∑ i ∈ Finset.range (M + 1), Z i w + 9 / 5 * (M * o + o) := by
  have := doorBoth_low_sum (doorShare_point X hw) (doorShare_point_ok _) (Z := fun i _ => Z i w)
  rwa [doorShare_point_low X] at this

/-- **The same with the least-link bound**: `g'` is what a walk gains, `C` what a round trip costs more. -/
theorem doorShare_make_low (X : DoorBothLink G lo hi M S p q o k) (M0 : 0 < M) (W : ∀ i ≤ M, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (κ0 : κ (M + 1) = 0)
    {g' C : ℝ} (walks : ∀ B, growthNodes M S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (q M) (growthNodes M S) (fun w => 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (M + 1), A i + 5 / 10000000 * (M * o + o)) / 5000 - g') ∧
      GrowthPlan G B (GrowthOk G B lo hi) (q M) (p 0) (growthNodes M S) (fun w => 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (M + 1), A i + 5 / 10000000 * (M * o + o)) / 5000 - g'))
    (trips : ∀ B, growthNodes M S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes M S) (fun w => 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (M + 1), A i + 5 / 10000000 * (M * o + o)) / 5000 + C) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (q M) (q M) (growthNodes M S) (fun w => 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (M + 1), A i + 5 / 10000000 * (M * o + o)) / 5000 + C))
    (round : DoorShareRound G lo hi (growthNodes M S) (p 0) (q M) (1 / 5 * o)) (C0 : 0 ≤ C)
    (n2 : 2 / 100000 * C - 1 / 100 * o ≤ g') (n3 : 3 / 100000 * (C - (M * o - ∑ j ∈ Finset.range (M + 1), max 0 (-κ j)) / 2) - 1 / 100 * o ≤ g') (n4 : ∀ c, 0 ≤ c → M * o - ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) ≤ c → -g' ≤ c) :
    DoorShareRun G lo hi o (growthNodes M S) (p 0) (q M) := by
  have o0 := X.pos
  have M0' : (0 : ℝ) ≤ M * o := by positivity
  have off := doorShare_off X M0 (Y := Y) (κ := κ) (fun i hi => (W i hi).1.2.2.2) κ0 fun i hi => (W i hi).2.off
  have ofh := doorShare_off X M0 (Y := Yh) (κ := κ) (fun i hi => (W i hi).1.2.2.2) κ0 fun i hi => (W i hi).2.low
  have jn : doorRunsJoin (M + 1) o κ - o = M * o - ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) := by unfold doorRunsJoin; rw [Finset.sum_range_succ, κ0]; push_cast; simp; ring
  rw [← jn] at n3 n4
  set J := doorRunsJoin (M + 1) o κ with hJ
  have j0 := le_max_left 0 (J - o)
  have j1 := le_max_right 0 (J - o)
  have m1 := le_max_left (-o) (J - 4 * o)
  have m2 := le_max_right (-o) (J - 4 * o)
  exact doorShare_make_of o0 (fun i hi => (W i hi).2) (b := 9 / 5 * (M * o + o)) (by linarith) (by linarith) (fun w hw => by
    obtain ⟨c1, c2⟩ := doorShare_low_sum X hw Yh
    refine ⟨?_, by linarith, by linarith⟩
    unfold missLow; linarith) off ofh walks trips round C0 n2 (by linarith) (n4 _ j0 j1) j0 (by
      rcases max_choice (-o) (J - 4 * o) with e | e <;> rw [e] <;> linarith) (by rcases max_choice 0 (J - o) with e | e <;> rw [e] <;> linarith) (by linarith)

/-- **A long run in which few cuts are full and few parts do not fit**: the walks gain `1/100 o` in each cut (compare `doorNoFull_long`). -/
theorem doorShare_long (X : DoorBothLink G lo hi M S p q o k) (big : 1000000 ≤ M) (W : ∀ i ≤ M, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (κ0 : κ (M + 1) = 0)
    (hs : ∑ i ∈ Finset.range M, fullCutsBonus (k i) ≤ M / 20000) (hl : ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i ≤ M * o / 400)
    (trips : ∀ B, growthNodes M S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes M S) (fun w => 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (M + 1), A i) / 5000 + 100 * (M * o)) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (q M) (q M) (growthNodes M S) (fun w => 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (M + 1), A i) / 5000 + 100 * (M * o)))
    (round : DoorShareRound G lo hi (growthNodes M S) (p 0) (q M) (1 / 5 * o)) : DoorShareRun G lo hi o (growthNodes M S) (p 0) (q M) := by
  classical
  have o0 := X.pos
  have M0 : 0 < M := by omega
  have Mo : 1000000 * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast big) o0.le
  obtain ⟨m1, m2, ne⟩ := doorShare_ends X M0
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
  have jn : doorRunsJoin (M + 1) o κ = M * o + o - ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) := by unfold doorRunsJoin; rw [Finset.sum_range_succ, κ0]; push_cast; simp; ring
  -- the bound of the long run, for the point weight, against the least links
  have low : ∀ (Z : ℕ → (Sym2 V → ℝ) → ℝ) w, GrowthOk G (growthNodes M S) lo hi w → missLow G M p q (9 / 5 * o) (fun _ => o) Z w + o - ∑ i ∈ Finset.range (M + 1), s i ≤ doorNoFullTour G M p q o (fun i _ => Z i w - s i) (doorSharePoint p q M o w) ∧
      doorNoFullTour G M p q o (fun i _ => Z i w - s i) (doorSharePoint p q M o w) ≤ missLow G M p q (9 / 5 * o) (fun _ => o) Z w + o - ∑ i ∈ Finset.range (M + 1), s i + 51 / 100 * (M * o + 2 * o) + 2 * o := fun Z w hw => by
    have a := doorNoFull_tour_low (doorShare_point X hw) (Z := fun i _ => Z i w - s i) (doorShare_point_ok _)
    have b := doorShare_point_low (w := w) X fun i w => Z i w - s i
    have c : missLow G M p q (9 / 5 * o) (fun _ => o) (fun i w => Z i w - s i) w = missLow G M p q (9 / 5 * o) (fun _ => o) Z w - ∑ i ∈ Finset.range (M + 1), s i := by unfold missLow; rw [Finset.sum_sub_distrib]; ring
    rw [b, c] at a
    constructor <;> linarith [a.1, a.2]
  -- the offline numbers, for both bounds of the parts
  have off : ∀ {Z : ℕ → (Sym2 V → ℝ) → ℝ}, (∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Z i) (fun w => Z i w + max 0 (κ i)) (fun w => Z i w + κ i)) →
      ClosedPart G lo hi (growthNodes M S) (p 0) (q M) (fun w => doorNoFullTour G M p q o (fun i _ => Z i w - s i) (doorSharePoint p q M o w) - o) (fun w => doorNoFullTour G M p q o (fun i _ => Z i w - s i) (doorSharePoint p q M o w) - o + 48 / 100 * (M * o))
        (fun w => doorNoFullTour G M p q o (fun i _ => Z i w - s i) (doorSharePoint p q M o w) - o + (48 / 100 * (M * o) - 4 * o)) := fun {Z} P => by
    have C := doorShare_off X M0 (Y := Z) (κ := κ) (fun i hi => (W i hi).1.2.2.2) κ0 P
    refine ⟨m1, m2, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_⟩
    · obtain ⟨U1, U2, -⟩ := doorShare_use (m := 1) (doorShare_away X) m2 m1 ne X.link U one_ne_zero (iff_of_false (Nat.not_even_iff_odd.2 h) (by decide))
      rw [← doorShare_nodes X] at U1 U2
      have a := doorNoFull_tour_walk (Z := fun i _ => Z i w - s i) (κ := κ) (doorShare_point X hw) (fun i hi => doorShare_point_part X hw hi (P i hi)) (doorShare_point_ok _) (fun i hi => by
        obtain ⟨a, -, -, -, b, -⟩ := num i hi
        constructor <;> linarith) U1 (by rw [U2]; exact h)
      have c := doorShare_use_cost (m := 1) (μ := μ) (doorShare_away X) m2 (doorSharePoint p q M o w)
      have c' : closedCost (growthNodes M S) μ (doorSharePoint p q M o w) = closedCost (growthNodes M S) μ w := doorBoth_cost fun x hx y hy _ => doorShare_point_old X hx hy
      rw [doorShare_point_link, c', ← doorShare_nodes X] at c
      rw [c] at a
      push_cast at a; linarith
    · have a := C.round w hw μ U h J
      have b := (low Z w hw).2
      have c := le_max_right 0 (doorRunsJoin (M + 1) o κ - o)
      rw [jn] at a c; linarith
    · have a := C.split w hw μ U h
      have b := (low Z w hw).2
      have c := le_max_right (-o) (doorRunsJoin (M + 1) o κ - 4 * o)
      rw [jn] at a c; linarith
  refine doorShare_make_of o0 (fun i hi => (W i hi).2) (Φ := fun w => doorNoFullTour G M p q o (fun i _ => Y i w - s i) (doorSharePoint p q M o w) - o) (Φh := fun w => doorNoFullTour G M p q o (fun i _ => Yh i w - s i) (doorSharePoint p q M o w) - o)
    (g' := 1 / 100 * (M * o)) (C := 101 * (M * o)) (κc := 48 / 100 * (M * o)) (κ' := 48 / 100 * (M * o) - 4 * o)
    (a := 1 / 1000000 * (M * o + o)) (b := 3 * (M * o + o)) (by linarith) (by linarith) (fun w hw => ?_) (off fun i hi => (W i hi).2.off) (off fun i hi => (W i hi).2.low) (fun B hB => ?_) (fun B hB => ?_) round (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
  · have a := doorNoFull_tour_shift (G := G) (M := M) (p := p) (q := q) (o := o) (Z := fun i _ => Y i w - s i) (Z' := fun i _ => Yh i w - s i) (a := fun i => Y i w - Yh i w) (w := doorSharePoint p q M o w) fun i _ => by linarith
    obtain ⟨b1, b2⟩ := low Yh w hw
    obtain ⟨c1, c2⟩ := doorShare_low_sum X hw Yh
    rw [Finset.sum_sub_distrib] at a
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · refine doorShare_far X M0 hB (e := e) (fun i hi => (W i hi).2.run _ subset_rfl) (fun i hi => ⟨(num i hi).2.1, (num i hi).2.2.2.1⟩) fun w _ => ?_
    have a := (doorNoFull_tour_shift (G := G) (M := M) (p := p) (q := q) (o := o) (Z := fun i _ => Y i w + e i) (Z' := fun i _ => Y i w - s i) (a := doorNoFullLoss o L g κ) (w := doorSharePoint p q M o w) fun i hi => by linarith [(num i hi).2.2.1]).trans (add_le_add_right hl _)
    have := mul_le_mul_of_nonneg_left hs o0.le
    linarith
  · have a : ∀ w, GrowthOk G B lo hi w → 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (M + 1), A i) / 5000 + 100 * (M * o) ≤
        2 * (doorNoFullTour G M p q o (fun i _ => Y i w - s i) (doorSharePoint p q M o w) - o) - (∑ i ∈ Finset.range (M + 1), A i + 1 / 1000000 * (M * o + o)) / 5000 + 101 * (M * o) := fun w hw => by
      have := (low Y w (oneSidedNest_ok hB hw)).1
      linarith
    exact ⟨(trips B hB).1.mono (fun _ h => h) subset_rfl a, (trips B hB).2.mono (fun _ h => h) subset_rfl a⟩

end Make

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind} {L g κ : ℕ → ℝ}

/-- What a walk through a part gains, more if the part does not fit. -/
theorem doorShare_gain {i : ℕ} (h0 : 0 < o) (h : OneSidedMixInv o (L i) (g i) (κ i)) :
    2 / 100000 * o + 5 / 10000000 * doorNoFullLoss o L g κ i - 22 / 1000000 * max 0 (o - L i) ≤ g i ∧ 15 / 1000000 * max 0 (-κ i) ≤ g i ∧ 2 / 3 * max 0 (o - L i) - 3 / 10000000000 * o ≤ rowLengthsGain o (2 * fullCutsBand * o) (L i) (g i) := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o (L i) (g i)
  refine ⟨?_, ?_, ?_⟩
  · have m1 := le_max_left 0 (o - L i)
    have m2 := le_max_right 0 (o - L i)
    unfold doorNoFullLoss
    split_ifs with u
    · linarith
    · by_cases v : L i + g i ≤ 23 / 20 * o
      · have : κ i < 3 / 10 * o := not_le.1 fun h => u ⟨v, h⟩
        rcases max_choice 0 (o - L i) with e | e <;> rw [e] at m1 m2 ⊢ <;> by_cases x : L i ≤ 1 / 2 * o <;> linarith
      · have v := not_le.1 v
        rcases max_choice 0 (o - L i) with e | e <;> rw [e] at m1 m2 ⊢ <;> linarith
  · rcases max_choice 0 (-κ i) with e | e <;> rw [e] <;> linarith
  · rcases max_choice 0 (o - L i) with e | e <;> rw [e] <;> linarith

/-- **A run with a full cut, without a single link, for any length**: it owes `1/100 o` on a walk and `1/5 o` on a round trip. -/
theorem doorShare_full (X : DoorBothLink G lo hi M S p q o k) (full : ∃ f < M, k f = .full) (P : ∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) : DoorShareRun G lo hi o (growthNodes M S) (p 0) (q M) := by
  have o0 := X.pos
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', W, κ0⟩ := doorBoth_choose P
  have M0 : 0 < M := by obtain ⟨f, hf, -⟩ := full; omega
  have np : ∃ f < M, k f ≠ .pair := by obtain ⟨f, hf, e⟩ := full; exact ⟨f, hf, by rw [e]; exact fun h => by cases h⟩
  have inv := fun j (hj : j ∈ Finset.range (M + 1)) => (W j (by have := Finset.mem_range.1 hj; omega)).1
  have run : ∀ {B}, growthNodes M S ⊆ B → ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub hi S).trans hB)
  have round := doorShare_round X np fun i hi => (W i hi).2
  obtain ⟨n, hn⟩ : ∃ n, n = ∑ j ∈ Finset.range M, doorBothOne (k j) := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by
    obtain ⟨f, hf, e⟩ := full
    have := Finset.single_le_sum (f := fun j => doorBothOne (k j)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hf)
    rw [hn]; simpa only [e, doorBothOne] using this
  have bonus : ∑ j ∈ Finset.range M, fullCutsBonus (k j) = n / 20 := by
    rw [hn, Finset.sum_congr rfl fun j _ => (doorBoth_one_bonus (k j)).1, ← Finset.sum_div]; push_cast; ring
  have no : o ≤ n * o := le_mul_of_one_le_left o0.le (by exact_mod_cast n1)
  have M1 : o ≤ M * o := le_mul_of_one_le_left o0.le (by exact_mod_cast M0)
  have nM : (n : ℝ) * o ≤ M * o := by
    have := Finset.sum_le_card_nsmul (Finset.range M) (fun j => doorBothOne (k j)) 1 fun j _ => (doorBoth_one_bonus _).2
    rw [Finset.card_range, smul_eq_mul, mul_one, ← hn] at this
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) o0.le
  have b1 : M * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o) := by unfold fullCutsBand; ring
  have b3 : M * (2 * fullCutsBand * o - 2 * o) = 1 / 5000000000 * (M * o) := by unfold fullCutsBand; ring
  have c1 : ∀ c : ℝ, ∑ _j ∈ Finset.range (M + 1), c * o = c * (M * o + o) := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have s1 := Finset.sum_le_sum fun j hj => (doorShare_gain o0 (inv j hj)).1
  have s2 := Finset.sum_le_sum fun j hj => (doorShare_gain o0 (inv j hj)).2.1
  have s3 := Finset.sum_le_sum fun j hj => (doorShare_gain o0 (inv j hj)).2.2
  have s4 := Finset.sum_le_sum fun j hj => (inv j hj).gain_gap o0
  have s5 := Finset.sum_le_sum fun j hj => doorBoth_walk_gain (inv j hj)
  have s6 := Finset.sum_le_sum fun j hj => (max_le (by linarith) (by linarith [(inv j hj).2.2.2]) : max 0 (-κ j) ≤ 1 * o)
  have s7 : 0 ≤ ∑ j ∈ Finset.range (M + 1), max 0 (o - L j) := Finset.sum_nonneg fun j _ => le_max_left _ _
  have s8 : 0 ≤ ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) := Finset.sum_nonneg fun j _ => le_max_left _ _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, c1, ← Finset.mul_sum] at s1 s2 s3 s4 s5 s6
  have trips : ∀ B, growthNodes M S ⊆ B → ∀ f : (Sym2 V → ℝ) → ℝ, (∀ w, 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), g j + ((1 + 1 / 5000000000) * (M * o) - n / 20 * o) + 4 * o ≤ f w) →
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes M S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (q M) (q M) (growthNodes M S) f := fun B hB f hf =>
    doorShare_trips X hB (run hB) le_rfl (Or.inl np) fun w => by rw [b1, bonus]; linarith [hf w]
  by_cases long : 1000000 + 1000 * n < M ∧ ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i ≤ M * o / 400
  · obtain ⟨size, hl⟩ := long
    have size' : 1000000 + 1000 * (n : ℝ) ≤ M := by exact_mod_cast size.le
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have Q0 : 0 ≤ ∑ j ∈ Finset.range (M + 1), g j := by linarith
    exact doorShare_long X (by omega) W κ0 (by rw [bonus]; linarith) hl (fun B hB => trips B hB _ fun w => by linarith) round
  have size : (M : ℝ) * o ≤ 1000000 * o + 1000 * (n * o) ∨ M * o / 400 < ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i := by
    by_cases c : 1000000 + 1000 * n < M
    · exact Or.inr (not_le.1 fun h => long ⟨c, h⟩)
    · have : (M : ℝ) ≤ 1000000 + 1000 * n := by exact_mod_cast not_lt.1 c
      have := mul_le_mul_of_nonneg_right this o0.le
      exact Or.inl (by linarith)
  have cC := le_max_right 0 ((1 + 1 / 5000000000) * (M * o) - n / 20 * o + 4 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o))
  have tr : ∀ B, growthNodes M S ⊆ B → _ := fun B hB => trips B hB (fun w => 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (M + 1), A i + 5 / 10000000 * (M * o + o)) / 5000 +
    max 0 ((1 + 1 / 5000000000) * (M * o) - n / 20 * o + 4 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o))) fun w => by linarith
  by_cases hΛ : ∑ j ∈ Finset.range (M + 1), max 0 (o - L j) ≤ 31 / 1000000 * (M * o) + 12 * o
  · refine doorShare_make_low X M0 W κ0 (g' := ∑ j ∈ Finset.range (M + 1), g j - 1 / 5000000000 * (M * o) - 1 / 10000000000 * (M * o + o)) (fun B hB => doorShare_walks X hB (run hB) (Or.inr (Or.inl ⟨full, fun w => by rw [b3]; linarith⟩))) tr round (le_max_left _ _) ?_ ?_ fun c c0 c1 => by linarith
    all_goals
      rcases max_choice 0 ((1 + 1 / 5000000000) * (M * o) - n / 20 * o + 4 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o)) with e | e <;> rw [e] <;> rcases size with z | z <;> linarith
  · have hΛ := not_le.1 hΛ
    refine doorShare_make_low X M0 W κ0 (g' := ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) - o - 1 / 10000000000 * (M * o + o)) (fun B hB => doorShare_walks X hB (run hB) (Or.inl ⟨full, fun w => by linarith⟩)) tr round (le_max_left _ _) ?_ ?_ fun c c0 c1 => by linarith
    all_goals
      rcases max_choice 0 ((1 + 1 / 5000000000) * (M * o) - n / 20 * o + 4 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o)) with e | e <;> rw [e] <;> linarith

/-- **A run of at least `10^10` cuts, of any kinds, without a single link**: it owes no more than one with a full cut. -/
theorem doorShare_many (X : DoorBothLink G lo hi M S p q o k) (big : 10 ^ 10 ≤ M) (P : ∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) : DoorShareRun G lo hi o (growthNodes M S) (p 0) (q M) := by
  have o0 := X.pos
  by_cases full : ∃ f < M, k f = .full
  · exact doorShare_full X full P
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', W, κ0⟩ := doorBoth_choose P
  have inv := fun j (hj : j ∈ Finset.range (M + 1)) => (W j (by have := Finset.mem_range.1 hj; omega)).1
  have run : ∀ {B}, growthNodes M S ⊆ B → ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub hi S).trans hB)
  have bonus := doorNoFull_bonus full
  have big' : (10 : ℝ) ^ 10 ≤ M := by exact_mod_cast big
  have Mo : 10 ^ 10 * o ≤ M * o := mul_le_mul_of_nonneg_right big' o0.le
  have b1 : M * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o) := by unfold fullCutsBand; ring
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
  have trips : ∀ B, growthNodes M S ⊆ B → ∀ f : (Sym2 V → ℝ) → ℝ, (∀ w, 2 * missLow G M p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (M + 1), A j) / 5000 - ∑ j ∈ Finset.range (M + 1), g j + (1 + 1 / 5000000000) * (M * o) + u + 5 * o ≤ f w) →
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes M S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (q M) (q M) (growthNodes M S) f := fun B hB f hf =>
    doorShare_trips X hB (run hB) u0 (Or.inr ⟨j, hj.le, hu.ge⟩) fun w => by rw [b1, bonus]; linarith [hf w]
  have round : DoorShareRound G lo hi (growthNodes M S) (p 0) (q M) (1 / 5 * o) := by
    by_cases np : ∃ f < M, k f ≠ .pair
    · exact doorShare_round X np fun i hi => (W i hi).2
    · exact doorShare_round_pairs X (fun i hi => by_contra fun h => np ⟨i, hi, h⟩) hj W (by rw [← hu]; linarith)
  by_cases hl : ∑ i ∈ Finset.range (M + 1), doorNoFullLoss o L g κ i ≤ M * o / 400
  · exact doorShare_long X (by omega) W κ0 (by rw [bonus]; positivity) hl (fun B hB => trips B hB _ fun w => by linarith) round
  have hl := not_le.1 hl
  have c1 : ∀ c : ℝ, ∑ _j ∈ Finset.range (M + 1), c * o = c * (M * o + o) := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have s1 := Finset.sum_le_sum fun j hj => doorNoFull_gain o0 (inv j hj)
  have s2 := Finset.sum_le_sum fun j hj => doorNoFull_gain_gap o0 (inv j hj)
  have s4 : 0 ≤ ∑ j ∈ Finset.range (M + 1), max 0 (-κ j) := Finset.sum_nonneg fun j _ => le_max_left _ _
  have s5 := Finset.sum_le_sum fun j hj => (max_le (by linarith) (by linarith [(inv j hj).2.2.2]) : max 0 (-κ j) ≤ 1 * o)
  simp only [Finset.sum_add_distrib, c1, ← Finset.mul_sum] at s1 s2 s5 h1 h3
  have s3 : 0 ≤ ∑ i ∈ Finset.range (M + 1), max 0 (L i + g i - 23 / 20 * o) := Finset.sum_nonneg fun j _ => le_max_left _ _
  have h2' : u - 23 / 20 * o ≤ 1 / 10 ^ 10 * ∑ i ∈ Finset.range (M + 1), max 0 (L i + g i - 23 / 20 * o) := by
    by_cases c : 0 ≤ u - 23 / 20 * o
    · have := mul_le_mul_of_nonneg_right big' c
      linarith
    · linarith
  refine doorShare_make_low X (by omega) W κ0 (g' := ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) - u - o - 1 / 10000000000 * (M * o + o))
    (C := max 0 ((1 + 1 / 5000000000) * (M * o) + u + 5 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o))) (fun B hB => doorShare_walks X hB (run hB) (Or.inr (Or.inr ⟨j, hj.le, fun w => by
      rw [← hu]
      have : max o u ≤ u + o := by rcases max_choice o u with e | e <;> rw [e] <;> linarith
      linarith⟩)))
    (fun B hB => trips B hB _ fun w => ?_) round (le_max_left _ _) ?_ ?_ fun c c0 c1 => ?_
  · have := le_max_right 0 ((1 + 1 / 5000000000) * (M * o) + u + 5 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o))
    linarith
  · rcases max_choice 0 ((1 + 1 / 5000000000) * (M * o) + u + 5 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o)) with e | e <;> rw [e] <;> linarith
  · rcases max_choice 0 ((1 + 1 / 5000000000) * (M * o) + u + 5 * o - ∑ j ∈ Finset.range (M + 1), g j + 1 / 10000000000 * (M * o + o)) with e | e <;> rw [e] <;> linarith
  · linarith

end Run

/-! ## Chains of runs in a row -/

section Window

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o : ℝ} {S : ℕ → Finset V} {p q : ℕ → V} {k : ℕ → MissKind}

/-- **A run inside a row, read from any port `b` of its first part to the door `d` of its last part**: the ports are renamed so that `DoorBothLink` holds, with any node `h` behind the door as its last node (compare `doorBoth_link_run`). -/
theorem doorShare_window {D : ℕ} {b d h : V} (D1 : 0 < D) (hb : b = p 0 ∨ b = q 0) (hd : d = p D ∨ d = q D) (o0 : 0 < o) (P : ∀ n ≤ D, OneSidedMixGood G lo hi (S n) (p n) (q n) o) (two : ∀ n ≤ D, p n ≠ q n) (cut : ∀ n < D, MissCut G p q n (k n)) (op : ∀ n < D, ThreeOpen (k n))
    (bnd : ∀ n < D, ∀ x y, (x = p n ∨ x = q n) → (y = p (n + 1) ∨ y = q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o)
    (apart : ∀ a b, a < b → b ≤ D → Disjoint (S a) (S b)) (only : ∀ a b, a < b → b ≤ D → ∀ x ∈ S a, ∀ y ∈ S b, G.Adj x y → b = a + 1 ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b)) (hh : ∀ n ≤ D, h ∉ S n)
    (h1 : G.Adj d h) (h2 : ∀ n ≤ D, ∀ x ∈ S n, G.Adj x h → n = D ∧ x = d) (h3 : o ≤ lo s(d, h) ∧ hi s(d, h) ≤ 2 * fullCutsBand * o) :
    ∃ (Q : ℕ → Finset V) (p' q' : ℕ → V), DoorBothLink G lo hi D Q p' q' o k ∧ (∀ n ≤ D, OneSidedMixGood G lo hi (Q n) (p' n) (q' n) o) ∧ p' 0 = b ∧ q' D = d ∧ ∀ v, v ∈ growthNodes D Q ↔ ∃ n ≤ D, v ∈ S n := by
  obtain ⟨b', hbb⟩ := oneSided_other hb
  obtain ⟨d', hdd⟩ := oneSided_other hd
  obtain ⟨p', q', pq, p0, qD, pn, qn⟩ : ∃ p' q' : ℕ → V, (∀ n ≤ D, (p' n = p n ∧ q' n = q n) ∨ (p' n = q n ∧ q' n = p n)) ∧ p' 0 = b ∧ q' D = d ∧ p' (D + 1) = h ∧ q' (D + 1) = h := by
    refine ⟨fun n => if n = 0 then b else if n = D then d' else if n = D + 1 then h else p n, fun n => if n = 0 then b' else if n = D then d else if n = D + 1 then h else q n, fun n hn => ?_, by simp, by simp [D1.ne'], by simp, by simp⟩
    by_cases c0 : n = 0
    · subst c0; simpa [GrowthPair] using hbb
    · by_cases c1 : n = D
      · subst c1; simp only [ite_eq_right c0, ite_true]
        exact hdd.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩
      · have c2 : ¬ n = D + 1 := by omega
        exact Or.inl ⟨((ite_eq_right c0).trans (ite_eq_right c1)).trans (ite_eq_right c2), ((ite_eq_right c0).trans (ite_eq_right c1)).trans (ite_eq_right c2)⟩
  obtain ⟨Q, Q1, Q2⟩ : ∃ Q : ℕ → Finset V, (∀ n, n ≤ D → Q n = S n) ∧ Q (D + 1) = {h} := ⟨fun n => if n ≤ D then S n else {h}, fun _ hn => ite_eq_left hn, ite_eq_right (by omega)⟩
  have port : ∀ {n x}, n ≤ D → ((x = p' n ∨ x = q' n) ↔ (x = p n ∨ x = q n)) := fun {n x} hn => by
    rcases pq n hn with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exact or_comm
  have good : ∀ n ≤ D, OneSidedMixGood G lo hi (Q n) (p' n) (q' n) o := fun n hn => by
    rw [Q1 n hn]
    rcases pq n hn with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exacts [P n hn, (P n hn).flip]
  refine ⟨Q, p', q', ⟨⟨o0, fun n hn => doorBoth_cut_ports (cut n hn) (pq n hn.le) (pq _ hn), fun n hn => Or.inl (op n hn), fun n hn x y hx hy hxy => (bnd n hn x y ((port hn.le).1 hx) ((port hn).1 hy) hxy).1, fun n hn x y hx hy hxy => (bnd n hn x y ((port hn.le).1 hx) ((port hn).1 hy) hxy).2,
      fun a ha b hb hab => ?_, fun a b hab hb x hx y hy hxy => ?_⟩, op, fun n hn => ?_, fun n hn => (good n hn).mem, by rw [Q2, pn], by rw [pn, qn], fun n hn => by rw [Q1 n hn, pn]; exact hh n hn, by rw [qD, pn]; exact h1,
      fun n hn x hx hxh => by rw [Q1 n hn] at hx; rw [pn] at hxh; rw [qD]; exact h2 n hn x hx hxh, by rw [qD, pn]; exact h3.1, by rw [qD, pn]; exact h3.2⟩, good, p0, qD, fun v => ?_⟩
  · rw [Q1 a ha, Q1 b hb]
    rcases Nat.lt_or_gt_of_ne hab with u | u
    exacts [apart a b u hb, (apart b a u ha).symm]
  · rw [Q1 a (by omega)] at hx
    rw [Q1 b hb] at hy
    exact (only a b hab hb x hx y hy hxy).imp id (And.imp (port (by omega)).2 (port hb).2)
  · rcases pq n hn with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exacts [two n hn, (two n hn).symm]
  · rw [closed_nodes]
    exact ⟨fun ⟨n, hn, hv⟩ => ⟨n, hn, by rwa [Q1 n hn] at hv⟩, fun ⟨n, hn, hv⟩ => ⟨n, hn, by rwa [Q1 n hn]⟩⟩

end Window

/-- **What a condition `C` on two-door runs must give** for a run without a single link: `C D f` is asked of a run with `D` cuts, `f` of them full (compare `DoorBothFits`). -/
def DoorShareFits (C : ℕ → ℕ → Prop) : Prop := ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind},
  DoorBothLink G lo hi M S p q o k → (∀ i ≤ M, OneSidedMixGood G lo hi (S i) (p i) (q i) o) → C M (∑ j ∈ Finset.range M, doorBothOne (k j)) → DoorShareRun G lo hi o (growthNodes M S) (p 0) (q M)

/-- A full cut, or at least `10^10` cuts, are enough. -/
theorem doorShare_fits : DoorShareFits fun M f => 0 < f ∨ 10 ^ 10 ≤ M := fun {_ _ _ _ _ _ _ _ _ _ k} X P h => by
  rcases h with h | h
  · refine doorShare_full X (by_contra fun c => ?_) P
    refine h.ne' (Finset.sum_eq_zero fun j hj => ?_)
    have : k j ≠ .full := fun e => c ⟨j, Finset.mem_range.1 hj, e⟩
    revert this; cases k j <;> simp [doorBothOne]
  · exact doorShare_many X h P

/-- **The order of the cuts** `0, …, M` of a row, for any condition `C` on two-door runs:

* `rich`: every run with a door at both ends satisfies `C`;
* `beside`: it has a single link beside it, in front of it or behind it.  Two runs may share this link, which `DoorBothOrderOf` forbids. -/
structure DoorShareOrderOf (C : ℕ → ℕ → Prop) (M : ℕ) (k : ℕ → MissKind) : Prop where
  rich : ∀ i j, j ≤ M → DoorBothRun k i j → C (j - (i + 1)) (doorBothCount k i j)
  beside : ∀ i j, j ≤ M → DoorBothRun k i j → k i = .one ∨ i = 0 ∨ k j = .one ∨ j = M

/-- Runs with links of their own are allowed. -/
theorem doorShare_order_of {C : ℕ → ℕ → Prop} {M : ℕ} {k : ℕ → MissKind} (h : DoorBothOrderOf C M k) : DoorShareOrderOf C M k := by
  obtain ⟨c, hc⟩ := h.link
  refine ⟨h.rich, fun i j hj r => ?_⟩
  have := hc i j hj r
  split_ifs at this
  · exact this.imp id Or.inl
  · exact Or.inr (Or.inr this.1)

/-- **A chain of two-door runs with single links between them**, from cut `i` to the `out` cut `j` before the last cut `M`. -/
inductive DoorShareChain (M : ℕ) (k : ℕ → MissKind) : ℕ → ℕ → Prop
  | last {i j : ℕ} (r : DoorBothRun k i j) (h : k j = .out) (hj : j < M) : DoorShareChain M k i j
  | next {i l j : ℕ} (r : DoorBothRun k i l) (h : k l = .one) (c : DoorShareChain M k l j) : DoorShareChain M k i j

theorem DoorShareChain.lt {M i j : ℕ} {k : ℕ → MissKind} (h : DoorShareChain M k i j) : i + 1 < j ∧ j < M ∧ k j = .out := by
  induction h with
  | last r h hj => exact ⟨r.2.2.1, hj, h⟩
  | next r h c ih => exact ⟨by have := r.2.2.1; omega, ih.2⟩

/-- **If no chain begins behind an `into` cut inside the row, every run can have a link of its own.** -/
theorem doorShare_own {C : ℕ → ℕ → Prop} {M : ℕ} {k : ℕ → MissKind} (h : DoorShareOrderOf C M k) (no : ∀ i j, 0 < i → k i = .into → ¬ DoorShareChain M k i j) : DoorBothOrderOf C M k := by
  classical
  refine ⟨h.rich, fun i => decide (∃ j, DoorShareChain M k i j), fun i j hj r => ?_⟩
  by_cases c : ∃ j, DoorShareChain M k i j
  · rw [ite_eq_left (decide_eq_true c)]
    obtain ⟨j', c⟩ := c
    rcases r.1 with e | e
    · exact Or.inl e
    · exact Or.inr (Nat.eq_zero_of_not_pos fun i0 => no i j' i0 e c)
  · rw [ite_eq_right (by simpa using c)]
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact ⟨Or.inr rfl, fun j' h1 h2 => absurd h2.2.2.1 (by omega)⟩
    · have e : k j = .one := r.2.1.resolve_right fun e => c ⟨j, .last r e hj⟩
      exact ⟨Or.inl e, fun j' _ _ => decide_eq_false fun ⟨l, hl⟩ => c ⟨l, .next r e hl⟩⟩

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o H' : ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {C : ℕ → ℕ → Prop}

/-- **What a chain of at least two runs has to spare**: `96/100 o` on a walk and `3/2 o` on a round trip, whatever the number of runs is. -/
def DoorShareLinked (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (T : Finset V) (a b : V) : Prop := DoorShareBlock G lo hi o T a b (96 / 100 * o) (-(3 / 2 * o)) (29 / 10 * o) (201 / 100 * o) o (9 / 5 * o)

/-- **A run, a single link, and a run or a chain behind it are a chain.** -/
theorem doorShare_join {T T' : Finset V} {a b c h : V} (o0 : 0 < o) (P : DoorShareRun G lo hi o T a c) (Q : DoorShareRun G lo hi o T' h b ∨ DoorShareLinked G lo hi o T' h b) (hch : G.Adj c h) (h1 : o ≤ lo s(c, h)) (h2 : hi s(c, h) ≤ 2 * fullCutsBand * o)
    (dis : Disjoint T T') (ho : ∀ x ∈ T, ∀ y ∈ T', G.Adj x y → x = c ∧ y = h) : DoorShareLinked G lo hi o (T ∪ T') a b := by
  have hc : c ∈ T := P.mem.2
  have hh : h ∈ T' := by rcases Q with Q | Q <;> exact Q.mem.1
  have ne : ∀ {v}, v ∈ T → v ∈ T' → False := fun a b => Finset.disjoint_left.1 dis a b
  have U := P.series (doorShare_link hch o0 h1 h2) (E := 201 / 100 * o) (m := 9 / 5 * o) (fun v hv hv' => by
      rcases Finset.mem_insert.1 hv' with e | e
      · exact e
      · exact (ne hv (Finset.mem_singleton.1 e ▸ hh)).elim) (fun x hx y hy hxy => by
      rcases Finset.mem_insert.1 hy with e | e
      · exact Or.inr e
      · exact Or.inl (ho x hx y (Finset.mem_singleton.1 e ▸ hh) hxy).1) (by linarith) (by linarith) (by linarith) (by linarith)
  have i1 : ∀ v ∈ T ∪ {c, h}, v ∈ T' → v = h := fun v hv hv' => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with e | rfl | e
    exacts [(ne e hv').elim, (ne hc hv').elim, e]
  have i2 : ∀ x ∈ T ∪ {c, h}, ∀ y ∈ T', G.Adj x y → x = h ∨ y = h := fun x hx y hy hxy => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | rfl | e
    exacts [Or.inr (ho x e y hy hxy).2, Or.inr (ho x hc y hy hxy).2, Or.inl e]
  have e : T ∪ {c, h} ∪ T' = T ∪ T' := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((h | rfl | rfl) | h)
      exacts [Or.inl h, Or.inl hc, Or.inr hh, Or.inr h]
    · exact fun h => h.imp Or.inl id
  rw [← e]
  rcases Q with Q | Q
  · exact (U.series Q (E := 201 / 100 * o) (m := 9 / 5 * o) i1 i2 (by linarith) (by linarith) (by linarith) (by linarith)).mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl
  · exact (U.series Q (E := 201 / 100 * o) (m := 9 / 5 * o) i1 i2 (by linarith) (by linarith) (by linarith) (by linarith)).mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl

omit [DecidableEq V] in
/-- **A chain is a block of a row**, with a reserve. -/
theorem DoorShareLinked.block {T : Finset V} {a b : V} (P : DoorShareLinked G lo hi o T a b) (o0 : 0 < o) : OneSidedMixBlock G lo hi o T a b (96 / 100 * o) := DoorShareBlock.block P (by linarith) (by linarith) (by linarith) le_rfl

/-- **A run inside a row**, from any port of its first part to the door of its last part. -/
theorem doorShare_run_row (fits : DoorShareFits C) (X : DoorPairsLayout (DoorShareOrderOf C) G lo hi N S p q H o k H') (P : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) o) {i j : ℕ} (r : DoorBothRun k i j) (hj : j < N) {b d h : V} (hb : b = p (i + 1) ∨ b = q (i + 1)) (hd : d = p j ∨ d = q j)
    (hh : h = p (j + 1) ∨ h = q (j + 1)) (hdh : G.Adj d h) (one : ∀ x, (x = p j ∨ x = q j) → G.Adj x h → x = d) {E : Finset V} (hE : ∀ v, v ∈ E ↔ ∃ l, i < l ∧ l ≤ j ∧ v ∈ S l) : DoorShareRun G lo hi o E b d := by
  have F := X.frame
  have size := X.order.rich i j (by omega) r
  obtain ⟨D, rfl⟩ : ∃ D, j = i + 1 + D := ⟨j - (i + 1), by have := r.2.2.1; omega⟩
  have D1 : 0 < D := by have := r.2.2.1; omega
  have hS : h ∈ S (i + 1 + D + 1) := by rcases hh with rfl | rfl; exacts [(P _ hj).mem.1, (P _ hj).mem.2]
  have dis : ∀ {a b v}, a < b → b ≤ N → v ∈ S a → v ∉ S b := fun hab hb h1 h2 => Finset.disjoint_left.1 (F.apart _ (by omega) _ hb hab.ne) h1 h2
  obtain ⟨Q, p', q', Y, good, e0, e1, nodes⟩ := doorShare_window (S := fun n => S (i + 1 + n)) (p := fun n => p (i + 1 + n)) (q := fun n => q (i + 1 + n)) (k := fun n => k (i + 1 + n)) (b := b) (d := d) (h := h) D1 hb hd (F.pos 0 F.some) (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
    (fun n hn => F.cut _ (by omega)) (fun n hn => r.2.2.2 _ (by omega) (by omega)) (fun n hn x y hx hy hxy => ⟨F.low _ (by omega) x y hx hy hxy, X.high _ (by omega) x y hx hy hxy⟩) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
    (fun a b hab hb x hx y hy hxy => by
      obtain ⟨h1, h2⟩ := F.only (i + 1 + a) (i + 1 + b) (by omega) (by omega) x hx y hy hxy
      exact ⟨by omega, h2⟩) (fun n hn hv => dis (by omega) hj hv hS) hdh (fun n hn x hx hxh => by
      obtain ⟨h1, h2, -⟩ := F.only (i + 1 + n) (i + 1 + D + 1) (by omega) hj x hx h hS hxh
      obtain rfl : n = D := by omega
      exact ⟨rfl, one x h2 hxh⟩) ⟨F.low _ hj d h hd hh hdh, X.high _ hj d h hd hh hdh⟩
  have key := fits Y good (by rwa [doorBothCount, Nat.add_sub_cancel_left] at size)
  rw [e0, e1] at key
  rwa [show growthNodes D Q = E by
    ext v
    rw [nodes, hE]
    exact ⟨fun ⟨n, hn, hv⟩ => ⟨i + 1 + n, by omega, by omega, hv⟩, fun ⟨l, h1, h2, hv⟩ => ⟨l - (i + 1), by omega, by rwa [show i + 1 + (l - (i + 1)) = l by omega]⟩⟩] at key

/-- **A chain inside a row**, from any port of its first part to the door before its `out` cut: one run, or a chain with a reserve. -/
theorem doorShare_chain (fits : DoorShareFits C) (X : DoorPairsLayout (DoorShareOrderOf C) G lo hi N S p q H o k H') (P : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) o) {i j : ℕ} (c : DoorShareChain (N - 1) k i j) {d h : V} (hd : d = p j ∨ d = q j)
    (hh : h = p (j + 1) ∨ h = q (j + 1)) (hdh : G.Adj d h) (one : ∀ x, (x = p j ∨ x = q j) → G.Adj x h → x = d) : ∀ {b : V}, (b = p (i + 1) ∨ b = q (i + 1)) → ∀ {E : Finset V}, (∀ v, v ∈ E ↔ ∃ l, i < l ∧ l ≤ j ∧ v ∈ S l) →
      (DoorBothRun k i j ∧ DoorShareRun G lo hi o E b d) ∨ DoorShareLinked G lo hi o E b d := by
  have F := X.frame
  induction c with
  | last r e hj =>
    intro b hb E hE
    exact Or.inl ⟨r, doorShare_run_row fits X P r (by omega) hb hd hh hdh one hE⟩
  | @next i l j r e c ih =>
    intro b hb E hE
    obtain ⟨l1, l2, -⟩ := c.lt
    have lN : l < N := by omega
    have il := r.2.2.1
    obtain ⟨u, v, hu, hv, huv, only⟩ := doorBoth_single (F.cut l lN) (Or.inl e)
    obtain ⟨E₁, hE₁⟩ : ∃ T : Finset V, ∀ v, v ∈ T ↔ ∃ m, i < m ∧ m ≤ l ∧ v ∈ S m := ⟨(Finset.Ioc i l).biUnion S, fun v => by simp [and_assoc]⟩
    obtain ⟨E₂, hE₂⟩ : ∃ T : Finset V, ∀ v, v ∈ T ↔ ∃ m, l < m ∧ m ≤ j ∧ v ∈ S m := ⟨(Finset.Ioc l j).biUnion S, fun v => by simp [and_assoc]⟩
    have R := doorShare_run_row fits X P r lN hb hu hv huv (fun x hx hxv => (only x v hx hv hxv).1) hE₁
    have K := doorShare_join (F.pos 0 F.some) R ((ih hd hh one hv hE₂).imp And.right id) huv (F.low _ lN _ _ hu hv huv) (X.high _ lN _ _ hu hv huv) (Finset.disjoint_left.2 fun x h1 h2 => by
      obtain ⟨m, -, a2, a3⟩ := (hE₁ _).1 h1
      obtain ⟨n, b1, b2, b3⟩ := (hE₂ _).1 h2
      exact Finset.disjoint_left.1 (F.apart m (by omega) n (by omega) (by omega)) a3 b3) fun x hx y hy hxy => by
      obtain ⟨m, a1, a2, a3⟩ := (hE₁ _).1 hx
      obtain ⟨n, b1, b2, b3⟩ := (hE₂ _).1 hy
      obtain ⟨c1, c2, c3⟩ := F.only m n (by omega) (by omega) x a3 y b3 hxy
      obtain rfl : m = l := by omega
      subst c1
      exact only x y c2 c3 hxy
    refine Or.inr ?_
    rwa [show E₁ ∪ E₂ = E by
      ext v
      rw [Finset.mem_union, hE₁, hE₂, hE]
      constructor
      · rintro (⟨m, a1, a2, a3⟩ | ⟨m, a1, a2, a3⟩)
        exacts [⟨m, a1, by omega, a3⟩, ⟨m, by omega, a2, a3⟩]
      · rintro ⟨m, a1, a2, a3⟩
        rcases Nat.lt_or_ge l m with u | u
        exacts [Or.inr ⟨m, u, a2, a3⟩, Or.inl ⟨m, a1, u, a3⟩]] at K

omit [DecidableEq V] in
/-- A part of the next level is a block at this level, without a reserve. -/
theorem doorShare_again {T : Finset V} {a b : V} (o0 : 0 < o) (P : OneSidedMixGood G lo hi T a b (9 / 5 * o)) : OneSidedMixBlock G lo hi o T a b 0 := by
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', ⟨a1, a2, a3, a4⟩, P⟩ := P
  have m1 := le_max_left 0 κ
  have m2 := le_max_right 0 κ
  exact ⟨A, Ah, L, g, max 0 κ, κ, Y, Yh, F, R, R', ⟨a1, a2, by linarith, m1, m2, by rcases max_choice 0 κ with e | e <;> rw [e] <;> linarith, a4⟩, P.weaken (by linarith) le_rfl le_rfl⟩

omit [DecidableEq V] in
/-- **The row before a chain**: the parts `0, …, i`, and the node `b` at which all links of the `into` cut `i` end. -/
theorem doorShare_front (X : DoorPairsLayout (DoorShareOrderOf C) G lo hi N S p q H o k H') {i : ℕ} (hi' : i + 1 < N) {b : V} (hb : b = p (i + 1) ∨ b = q (i + 1)) (bS : b ∈ S (i + 1)) (all : ∀ x, (x = p i ∨ x = q i) → G.Adj x b) :
    DoorPairsLayout (DoorShareOrderOf C) G lo hi (i + 1) (fun l => if l ≤ i then S l else {b}) (fun l => if l ≤ i then p l else b) (fun l => if l ≤ i then q l else b) (fun _ => o) o (fun l => if l < i then k l else .full) (9 / 5 * o) := by
  have F := X.frame
  have old : ∀ {α : Type} (f : ℕ → α) (c : α) {l}, l ≤ i → (if l ≤ i then f l else c) = f l := fun f c l h => ite_eq_left h
  have new : ∀ {α : Type} (f : ℕ → α) (c : α), (if i + 1 ≤ i then f (i + 1) else c) = c := fun f c => ite_eq_right (by omega)
  -- a link of a cut of the new row is a link of the same cut of the old row
  have link : ∀ {l x y}, l < i + 1 → (x = (if l ≤ i then p l else b) ∨ x = if l ≤ i then q l else b) → (y = (if l + 1 ≤ i then p (l + 1) else b) ∨ y = if l + 1 ≤ i then q (l + 1) else b) → (x = p l ∨ x = q l) ∧ (y = p (l + 1) ∨ y = q (l + 1)) := fun {l x y} hl hx hy => by
    rw [old p b (by omega), old q b (by omega)] at hx
    refine ⟨hx, ?_⟩
    by_cases c : l + 1 ≤ i
    · rwa [old p b c, old q b c] at hy
    · obtain rfl : l = i := by omega
      rw [new p b, new q b, or_self] at hy
      rw [hy]; exact hb
  have sub : ∀ {l v}, l ≤ i + 1 → v ∈ (if l ≤ i then S l else {b}) → v ∈ S l := fun {l v} hl hv => by
    by_cases c : l ≤ i
    · rwa [old S _ c] at hv
    · obtain rfl : l = i + 1 := by omega
      rw [new S] at hv
      rw [Finset.mem_singleton.1 hv]; exact bS
  have kold : ∀ {l}, l < i → (if l < i then k l else MissKind.full) = k l := fun h => ite_eq_left h
  have klast : ∀ {l}, ¬ l < i → (if l < i then k l else MissKind.full) = .full := fun h => ite_eq_right h
  have run : ∀ {a c}, c ≤ i → DoorBothRun (fun l => if l < i then k l else .full) a c → c < i ∧ DoorBothRun k a c := fun {a c} hc r => by
    obtain ⟨r1, r2, r3, r4⟩ := r
    have ci : c < i := by
      by_contra u
      beta_reduce at r2
      rw [klast u] at r2
      rcases r2 with e | e <;> cases e
    beta_reduce at r1 r2 r4
    rw [kold (by omega)] at r1
    rw [kold ci] at r2
    exact ⟨ci, r1, r2, r3, fun l h1 h2 => by have := r4 l h1 h2; rwa [kold (by omega)] at this⟩
  refine ⟨⟨Nat.succ_pos i, by simpa using F.first, by simp, fun _ _ => F.pos 0 F.some, fun l hl => ?_, fun l hl x y hx hy hxy => ?_, fun a ha c hc hac => ?_, fun a c hac hc x hx y hy hxy => ?_, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => le_rfl⟩, fun l hl x y hx hy hxy => ?_, fun l h0 hl => ?_, ?_⟩
  · by_cases c : l < i
    · rw [kold c]
      exact doorBoth_cut_ports (F.cut l (by omega)) (Or.inl ⟨old p b c.le, old q b c.le⟩) (Or.inl ⟨old p b c, old q b c⟩)
    · obtain rfl : l = i := by omega
      rw [klast c]
      intro x y hx hy
      beta_reduce at hx hy
      rw [new p b, new q b, or_self] at hy
      rw [old p b le_rfl, old q b le_rfl] at hx
      rw [hy]; exact all x hx
  · obtain ⟨h1, h2⟩ := link hl hx hy
    exact F.low l (by omega) x y h1 h2 hxy
  · exact Finset.disjoint_left.2 fun v h1 h2 => Finset.disjoint_left.1 (F.apart a (by omega) c (by omega) hac) (sub ha h1) (sub hc h2)
  · obtain ⟨h1, h2, h3⟩ := F.only a c hac (by omega) x (sub (by omega) hx) y (sub hc hy) hxy
    refine ⟨h1, by rwa [old p b (by omega), old q b (by omega)], ?_⟩
    by_cases u : c ≤ i
    · rwa [old p b u, old q b u]
    · obtain rfl : c = i + 1 := by omega
      rw [new S] at hy
      rw [new p b, new q b, or_self]; exact Finset.mem_singleton.1 hy
  · obtain ⟨h1, h2⟩ := link hl hx hy
    exact X.high l (by omega) x y h1 h2 hxy
  · rw [old p b (by omega), old q b (by omega)]
    exact X.two l h0 (by omega)
  · rw [Nat.add_sub_cancel]
    refine ⟨fun a c hc r => ?_, fun a c hc r => ?_⟩ <;> obtain ⟨ci, r⟩ := run hc r
    · have := X.order.rich a c (by omega) r
      rwa [show doorBothCount (fun l => if l < i then k l else .full) a c = doorBothCount k a c from Finset.sum_congr rfl fun n hn => by
        have := Finset.mem_range.1 hn
        beta_reduce; rw [kold (by omega)]]
    · have ac := r.2.2.1
      rw [kold (by omega), kold ci]
      rcases X.order.beside a c (by omega) r with e | e | e | e
      exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e)), absurd e (by omega)]

omit [DecidableEq V] in
/-- **The row behind a chain**: the node `d` at which all links of the `out` cut `j` begin, and the parts `j + 1, …, N`. -/
theorem doorShare_rear (X : DoorPairsLayout (DoorShareOrderOf C) G lo hi N S p q H o k H') {j : ℕ} (j0 : 0 < j) (hj : j + 1 < N) {d : V} (hd : d = p j ∨ d = q j) (dS : d ∈ S j) (all : ∀ y, (y = p (j + 1) ∨ y = q (j + 1)) → G.Adj d y) :
    DoorPairsLayout (DoorShareOrderOf C) G lo hi (N - j) (fun l => if l = 0 then {d} else S (j + l)) (fun l => if l = 0 then d else p (j + l)) (fun l => if l = 0 then d else q (j + l)) (fun _ => o) o (fun l => if l = 0 then .full else k (j + l)) (9 / 5 * o) := by
  have F := X.frame
  have old : ∀ {α : Type} (f : ℕ → α) (c : α) {l}, l ≠ 0 → (if l = 0 then c else f (j + l)) = f (j + l) := fun f c l h => ite_eq_right h
  have link : ∀ {l x y}, (x = (if l = 0 then d else p (j + l)) ∨ x = if l = 0 then d else q (j + l)) → (y = (if l + 1 = 0 then d else p (j + (l + 1))) ∨ y = if l + 1 = 0 then d else q (j + (l + 1))) → (x = p (j + l) ∨ x = q (j + l)) ∧ (y = p (j + l + 1) ∨ y = q (j + l + 1)) := fun {l x y} hx hy => by
    rw [old p d (Nat.succ_ne_zero l), old q d (Nat.succ_ne_zero l)] at hy
    refine ⟨?_, hy⟩
    by_cases c : l = 0
    · subst c
      simp only [ite_true, or_self] at hx
      rw [hx]; exact hd
    · rwa [old p d c, old q d c] at hx
  have sub : ∀ {l v}, v ∈ (if l = 0 then {d} else S (j + l)) → v ∈ S (j + l) := fun {l v} hv => by
    by_cases c : l = 0
    · subst c
      simp only [ite_true] at hv
      rw [Finset.mem_singleton.1 hv]; exact dS
    · rwa [old S _ c] at hv
  have run : ∀ {a c}, DoorBothRun (fun l => if l = 0 then .full else k (j + l)) a c → a ≠ 0 ∧ DoorBothRun k (j + a) (j + c) := fun {a c} r => by
    obtain ⟨r1, r2, r3, r4⟩ := r
    have a0 : a ≠ 0 := fun u => by
      subst u
      simp only [ite_true] at r1
      rcases r1 with e | e <;> cases e
    beta_reduce at r1 r2 r4
    rw [old k _ a0] at r1
    rw [old k _ (by omega)] at r2
    exact ⟨a0, r1, r2, by omega, fun l h1 h2 => by
      have := r4 (l - j) (by omega) (by omega)
      rwa [old k _ (by omega), show j + (l - j) = l by omega] at this⟩
  refine ⟨⟨by omega, by simp, ?_, fun _ _ => F.pos 0 F.some, fun l hl => ?_, fun l hl x y hx hy hxy => ?_, fun a ha c hc hac => ?_, fun a c hac hc x hx y hy hxy => ?_, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => le_rfl⟩, fun l hl x y hx hy hxy => ?_, fun l h0 hl => ?_, ?_⟩
  · rw [old p d (by omega), old q d (by omega), show j + (N - j) = N by omega]; exact F.last
  · by_cases c : l = 0
    · subst c
      simp only [ite_true]
      intro x y hx hy
      obtain ⟨-, h2⟩ := link hx hy
      simp only [ite_true, or_self] at hx
      rw [hx]; exact all y h2
    · rw [old k _ c]
      have K := F.cut (j + l) (by omega)
      have e : ∀ {x x'}, GrowthPair (fun l => if l = 0 then d else p (j + l)) (fun l => if l = 0 then d else q (j + l)) l x x' ↔ GrowthPair p q (j + l) x x' := fun {x x'} => by
        unfold GrowthPair; beta_reduce; rw [old p d c, old q d c]
      have e' : ∀ {x x'}, GrowthPair (fun l => if l = 0 then d else p (j + l)) (fun l => if l = 0 then d else q (j + l)) (l + 1) x x' ↔ GrowthPair p q (j + l + 1) x x' := fun {x x'} => by
        unfold GrowthPair; beta_reduce; rw [old p d (Nat.succ_ne_zero l), old q d (Nat.succ_ne_zero l)]; rfl
      revert K
      cases k (j + l) <;> simp only [MissCut, e, e', ite_eq_right c, ite_eq_right (Nat.succ_ne_zero l), ← Nat.add_assoc] <;> exact id
  · obtain ⟨h1, h2⟩ := link hx hy
    exact F.low (j + l) (by omega) x y h1 h2 hxy
  · exact Finset.disjoint_left.2 fun v h1 h2 => Finset.disjoint_left.1 (F.apart (j + a) (by omega) (j + c) (by omega) (by omega)) (sub h1) (sub h2)
  · obtain ⟨h1, h2, h3⟩ := F.only (j + a) (j + c) (by omega) (by omega) x (sub hx) y (sub hy) hxy
    refine ⟨by omega, ?_, by rwa [old p d (by omega), old q d (by omega)]⟩
    by_cases u : a = 0
    · subst u
      simp only [ite_true] at hx ⊢
      exact Or.inl (Finset.mem_singleton.1 hx)
    · rwa [old p d u, old q d u]
  · obtain ⟨h1, h2⟩ := link hx hy
    exact X.high (j + l) (by omega) x y h1 h2 hxy
  · rw [old p d (by omega), old q d (by omega)]
    exact X.two (j + l) (by omega) (by omega)
  · refine ⟨fun a c hc r => ?_, fun a c hc r => ?_⟩ <;> obtain ⟨a0, r'⟩ := run r <;> have ac := r.2.2.1
    · have := X.order.rich (j + a) (j + c) (by omega) r'
      have e : doorBothCount (fun l => if l = 0 then .full else k (j + l)) a c = doorBothCount k (j + a) (j + c) := by
        unfold doorBothCount
        rw [show j + c - (j + a + 1) = c - (a + 1) by omega]
        exact Finset.sum_congr rfl fun n _ => by
          beta_reduce; rw [old k _ (by omega), show j + (a + 1 + n) = j + a + 1 + n by omega]
      rwa [e, show c - (a + 1) = j + c - (j + a + 1) by omega]
    · rw [old k _ a0, old k _ (by omega)]
      rcases X.order.beside (j + a) (j + c) (by omega) r' with e | e | e | e
      exacts [Or.inl e, absurd e (by omega), Or.inr (Or.inr (Or.inl e)), Or.inr (Or.inr (Or.inr (by omega)))]

/-- **A row in which every two-door run satisfies a condition that is enough, and has a single link beside it, is a part**, for any number of parts: the runs may share their links.
The proof goes by the length of the row.  A chain behind an `into` cut and before an `out` cut hangs in the row at two nodes, and what is before it and behind it are shorter rows.  Without such a chain, every run has a link of its own (`doorShare_own`, `doorBoth_good_of`). -/
theorem doorShare_good_of (fits : DoorBothFits C) (fits' : DoorShareFits C) (hspan : OneSidedMixSpan G lo hi) : ∀ (N : ℕ) {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ}, DoorPairsLayout (DoorShareOrderOf C) G lo hi N S p q H o k H' →
    (∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) (H i)) → OneSidedMixGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S p q H k H' X P₀
  by_cases no : ∀ i j, 0 < i → k i = .into → ¬ DoorShareChain (N - 1) k i j
  · exact doorBoth_good_of fits ⟨X.frame, X.high, X.two, doorShare_own X.order no⟩ hspan P₀
  push Not at no
  obtain ⟨i, j, i0, ki, c⟩ := no
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  obtain ⟨ij, jM, kj⟩ := c.lt
  have hH : ∀ i ≤ N, H i ≤ o := fun i hi => by
    rcases Nat.lt_or_ge i N with h | h
    · exact (F.heavy i h).1
    · have := F.some
      have := (F.heavy (N - 1) (by omega)).2
      rwa [show N - 1 + 1 = i by omega] at this
  have P : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) o := fun i hi => (P₀ i hi).mono (hH i hi)
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(P _ hi).mem.1, (P _ hi).mem.2]
  -- the two nodes at which the chain hangs
  have ci := F.cut i (by omega)
  have cj := F.cut j (by omega)
  rw [ki] at ci
  rw [kj] at cj
  obtain ⟨b, b', hb, hbx⟩ := ci
  obtain ⟨d, d', hd, hdy⟩ := cj
  have bS := port (by omega) hb.left
  have dS := port (by omega) hd.left
  have A₁ := ih (i + 1) (by omega) (doorShare_front X (by omega) hb.left bS fun x hx => (hbx x hx).1) fun l hl => by
    split_ifs with u
    exacts [P l (by omega), oneSidedMix_node b o0.le]
  have A₃ := ih (N - j) (by omega) (doorShare_rear X (by omega) (by omega) hd.left dS fun y hy => (hdy y hy).1) fun l hl => by
    split_ifs with u
    exacts [oneSidedMix_node d o0.le, P _ (by omega)]
  obtain ⟨E, hE⟩ : ∃ T : Finset V, ∀ v, v ∈ T ↔ ∃ m, i < m ∧ m ≤ j ∧ v ∈ S m := ⟨(Finset.Ioc i j).biUnion S, fun v => by simp [and_assoc]⟩
  have A₂ := ((doorShare_chain fits' X P c hd.left (Or.inl rfl) (hdy _ (Or.inl rfl)).1 (fun x hx hxh => (miss_port hd hx).resolve_right fun e => (hdy _ (Or.inl rfl)).2 (e ▸ hxh)) hb.left hE).resolve_left fun r => by
    rcases X.order.beside i j (by omega) r.1 with e | e | e | e
    · rw [ki] at e; cases e
    · omega
    · rw [kj] at e; cases e
    · omega).block o0
  simp only [Nat.zero_le, ite_true, show ¬ i + 1 ≤ i by omega, ite_false] at A₁
  simp only [ite_true, show N - j ≠ 0 by omega, ite_false, show j + (N - j) = N by omega] at A₃
  -- the nodes of the two shorter rows
  have n1 : ∀ v, v ∈ growthNodes (i + 1) (fun l => if l ≤ i then S l else {b}) ↔ (∃ l ≤ i, v ∈ S l) ∨ v = b := fun v => by
    rw [closed_nodes]
    constructor
    · rintro ⟨l, hl, hv⟩
      split_ifs at hv with u
      exacts [Or.inl ⟨l, u, hv⟩, Or.inr (Finset.mem_singleton.1 hv)]
    · rintro (⟨l, hl, hv⟩ | rfl)
      · exact ⟨l, by omega, by rwa [ite_eq_left hl]⟩
      · exact ⟨i + 1, le_rfl, by rw [ite_eq_right (by omega)]; exact Finset.mem_singleton_self v⟩
  have n3 : ∀ v, v ∈ growthNodes (N - j) (fun l => if l = 0 then {d} else S (j + l)) ↔ v = d ∨ ∃ l, j < l ∧ l ≤ N ∧ v ∈ S l := fun v => by
    rw [closed_nodes]
    constructor
    · rintro ⟨l, hl, hv⟩
      split_ifs at hv with u
      exacts [Or.inl (Finset.mem_singleton.1 hv), Or.inr ⟨j + l, by omega, by omega, hv⟩]
    · rintro (rfl | ⟨l, h1, h2, hv⟩)
      · exact ⟨0, Nat.zero_le _, by simp⟩
      · exact ⟨l - j, by omega, by rwa [ite_eq_right (by omega), show j + (l - j) = l by omega]⟩
  have dis : ∀ {a c v}, a < c → c ≤ N → v ∈ S a → v ∈ S c → False := fun hac hc h1 h2 => Finset.disjoint_left.1 (F.apart _ (by omega) _ hc hac.ne) h1 h2
  have B₁ := (doorShare_again o0 A₁).series A₂ (fun v hv hv' => by
      obtain ⟨m, a1, a2, a3⟩ := (hE v).1 hv'
      exact ((n1 v).1 hv).resolve_left fun ⟨l, hl, hvl⟩ => dis (by omega) (by omega) hvl a3) fun x hx y hy hxy => by
    obtain ⟨m, a1, a2, a3⟩ := (hE y).1 hy
    rcases (n1 x).1 hx with ⟨l, hl, hxl⟩ | e
    · obtain ⟨c1, c2, c3⟩ := F.only l m (by omega) (by omega) x hxl y a3 hxy
      obtain rfl : l = i := by omega
      subst c1
      exact Or.inr ((miss_port hb c3).resolve_right fun e => (hbx x c2).2 (e ▸ hxy))
    · exact Or.inl e
  have before : ∀ {v}, v ∈ growthNodes (i + 1) (fun l => if l ≤ i then S l else {b}) ∪ E → ∃ l ≤ j, v ∈ S l := fun {v} hv => by
    rcases Finset.mem_union.1 hv with h | h
    · rcases (n1 v).1 h with ⟨l, hl, h⟩ | rfl
      exacts [⟨l, by omega, h⟩, ⟨i + 1, by omega, bS⟩]
    · obtain ⟨m, -, a2, a3⟩ := (hE v).1 h
      exact ⟨m, a2, a3⟩
  have B := B₁.series (doorShare_again o0 A₃) (fun v hv hv' => by
      obtain ⟨l, hl, hvl⟩ := before hv
      exact ((n3 v).1 hv').resolve_right fun ⟨m, a1, a2, a3⟩ => dis (by omega) a2 hvl a3) fun x hx y hy hxy => by
    obtain ⟨l, hl, hxl⟩ := before hx
    rcases (n3 y).1 hy with e | ⟨m, a1, a2, a3⟩
    · exact Or.inr e
    · obtain ⟨c1, c2, c3⟩ := F.only l m (by omega) a2 x hxl y a3 hxy
      obtain rfl : l = j := by omega
      subst c1
      exact Or.inl ((miss_port hd c2).resolve_right fun e => (hdy y c3).2 (e ▸ hxy))
  rw [show growthNodes (i + 1) (fun l => if l ≤ i then S l else {b}) ∪ E ∪ growthNodes (N - j) (fun l => if l = 0 then {d} else S (j + l)) = growthNodes N S by
    ext v
    rw [closed_nodes]
    constructor
    · intro hv
      rcases Finset.mem_union.1 hv with h | h
      · obtain ⟨l, hl, h⟩ := before h
        exact ⟨l, by omega, h⟩
      · rcases (n3 v).1 h with rfl | ⟨l, -, h2, h⟩
        exacts [⟨j, by omega, dS⟩, ⟨l, h2, h⟩]
    · rintro ⟨l, hl, h⟩
      rw [Finset.mem_union, Finset.mem_union]
      by_cases u : l ≤ i
      · exact Or.inl (Or.inl ((n1 v).2 (Or.inl ⟨l, u, h⟩)))
      · by_cases u' : l ≤ j
        · exact Or.inl (Or.inr ((hE v).2 ⟨l, by omega, u', h⟩))
        · exact Or.inr ((n3 v).2 (Or.inr ⟨l, by omega, hl, h⟩))] at B
  exact (B.mono (by linarith)).good (F.cap 0 F.some)

end Row

/-! ## Trees, levels, and the rows that are new -/

section Rows

/-- **A chain of two runs or more is a block of a row whose reserve does not depend on the number of its runs**: `96/100 o`, from any port behind cut `i` to the door before the `out` cut `j`. -/
theorem doorShare_chain_block {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o H' : ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {C : ℕ → ℕ → Prop} (fits : DoorShareFits C) (X : DoorPairsLayout (DoorShareOrderOf C) G lo hi N S p q H o k H')
    (P : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) o) {i j : ℕ} (c : DoorShareChain (N - 1) k i j) (many : ¬ DoorBothRun k i j) {b d : V} (hb : b = p (i + 1) ∨ b = q (i + 1)) (hd : d = p j ∨ d = q j) (out : ∀ y, (y = p (j + 1) ∨ y = q (j + 1)) → G.Adj d y)
    {E : Finset V} (hE : ∀ v, v ∈ E ↔ ∃ l, i < l ∧ l ≤ j ∧ v ∈ S l) : OneSidedMixBlock G lo hi o E b d (96 / 100 * o) := by
  obtain ⟨-, jM, kj⟩ := c.lt
  have cj := X.frame.cut j (by omega)
  rw [kj] at cj
  obtain ⟨e, e', he, hey⟩ := cj
  obtain rfl : d = e := (miss_port he hd).resolve_right fun h => (hey _ (Or.inl rfl)).2 (h ▸ out _ (Or.inl rfl))
  exact ((doorShare_chain fits X P c hd (Or.inl rfl) (out _ (Or.inl rfl)) (fun x hx hxh => (miss_port he hx).resolve_right fun h => (hey _ (Or.inl rfl)).2 (h ▸ hxh)) hb hE).resolve_left fun h => many h.1).block (X.frame.pos 0 X.frame.some)

/-- **The order of the cuts in this file**: every two-door run has a full cut, or at least `10^10` cuts of any kinds, and a single link beside it, which it may share with another one. -/
def DoorShareOrder : ℕ → (ℕ → MissKind) → Prop := DoorShareOrderOf fun M f => 0 < f ∨ 10 ^ 10 ≤ M

/-- The order of `EstimatesDoorNoFull` implies it. -/
theorem doorShare_order {M : ℕ} {k : ℕ → MissKind} (h : DoorNoFullOrder M k) : DoorShareOrder M k := doorShare_order_of h

/-- **Any condition that is enough for a two-door run, with its link and without it, is enough for all layers above a row.** -/
theorem doorShare_sound_of {C : ℕ → ℕ → Prop} (fits : DoorBothFits C) (fits' : DoorShareFits C) : DoorPairsSound (DoorShareOrderOf C) :=
  ⟨fun X hspan P => doorShare_good_of fits fits' hspan _ X P, fun _ => ⟨fun _ _ _ h => (by rcases h.1 with h | h <;> cases h), fun _ _ _ h => (by rcases h.1 with h | h <;> cases h)⟩⟩

/-- **It is enough for all layers above a row.** -/
theorem doorShare_sound : DoorPairsSound DoorShareOrder := doorShare_sound_of doorNoFull_fits doorShare_fits

/-- **Trees of rows, at growth at least `9/5`**, in which two-door runs may share single links: the box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorShare_tree {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorShareOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorPairs_tree_of doorShare_sound h

/-- **Every tree of `EstimatesDoorNoFull` is a tree of this file.** -/
theorem doorShare_tree_own {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorNoFullOrder o X) : DoorPairsTree DoorShareOrder o X := h.mono fun _ _ => doorShare_order

/-- **Levels, any depth, rows of any lengths, any growth `≥ 9/5`.** -/
theorem doorShare_levels {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels DoorShareOrder o n X) : FullCutsSolved n X := doorPairs_levels_of doorShare_sound h0 h1 h

/-- **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`.** -/
theorem doorShare_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (DoorPairsNested DoorShareOrder I.known ∨ OneSidedNestAll I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 :=
  doorPairs_no_family_of doorShare_sound h

/-- **The rows of this file**: the first and the last cut are full, each two-door run has a full cut or at least `10^10` cuts, and a single link beside it. -/
theorem doorShare_pattern {M : ℕ} {κ : ℕ → MissKind} (h0 : κ 0 = .full) (hM : κ M = .full) (rich : ∀ i j, j ≤ M → DoorBothRun κ i j → 0 < doorBothCount κ i j ∨ 10 ^ 10 ≤ j - (i + 1)) (beside : ∀ i j, j ≤ M → DoorBothRun κ i j → κ i = .one ∨ κ j = .one) :
    DoorPairsPattern DoorShareOrder M κ := by
  refine ⟨fun i hi => ?_, rich, fun i j hj r => (beside i j hj r).imp id fun h => Or.inr (Or.inl h)⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact Or.inl h0
  · rcases Nat.lt_or_ge i M with u | u
    · exact Or.inr (Or.inr (Or.inr ⟨i0, u⟩))
    · obtain rfl : i = M := by omega
      exact Or.inl hM

/-- **The cuts of a row with one chain of `n + 2` runs**, `n + 1` single links between them: cut `1` is `into`, cut `1 + (n + 2)(m + 2)` is `out`, each run has `m + 1` cuts, the first of the kind `z` and all others pairs. -/
def doorShareRepeat (z : MissKind) (m n i : ℕ) : MissKind :=
  if i = 0 then .full else if i = 1 then .into else if i = 1 + (n + 2) * (m + 2) then .out else if 1 + (n + 2) * (m + 2) < i then .full else if (i - 1) % (m + 2) = 0 then .one else if (i - 1) % (m + 2) = 1 then z else .pair

/-- **Chains of any number of runs are new**: the row of `doorShareRepeat` is a pattern of this file if `z` is full or the runs have at least `10^10` cuts; it has the `n + 2` runs of the chain; and it is no pattern of `EstimatesDoorNoFull`, for any `z` and `m`, as `n + 2` runs share `n + 1` links. -/
theorem doorShare_repeat (z : MissKind) (hz : ThreeOpen z) (m n : ℕ) :
    (z = .full ∨ 10 ^ 10 ≤ m + 1 → DoorPairsPattern DoorShareOrder (1 + (n + 2) * (m + 2) + 1) (doorShareRepeat z m n)) ∧
      (∀ r < n + 2, DoorBothRun (doorShareRepeat z m n) (1 + r * (m + 2)) (1 + (r + 1) * (m + 2))) ∧ ¬ DoorPairsPattern DoorNoFullOrder (1 + (n + 2) * (m + 2) + 1) (doorShareRepeat z m n) := by
  obtain ⟨T, hT⟩ : ∃ T, T = (n + 2) * (m + 2) := ⟨_, rfl⟩
  have T2 : 2 * (m + 2) ≤ T := by rw [hT]; exact Nat.mul_le_mul_right _ (by omega)
  have def' : ∀ i, doorShareRepeat z m n i = if i = 0 then .full else if i = 1 then .into else if i = 1 + T then .out else if 1 + T < i then .full else if (i - 1) % (m + 2) = 0 then .one else if (i - 1) % (m + 2) = 1 then z else .pair := fun i => by rw [hT]; rfl
  rw [← hT]
  have no : ∀ {κ}, ThreeOpen κ → κ ≠ .one ∧ κ ≠ .into ∧ κ ≠ .out := fun h => by rcases h with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> exact fun e => by cases e
  -- the kinds: `into` at `1`, `out` at `1 + T`, single links between the runs, and open cuts
  have k1 : doorShareRepeat z m n 1 = .into := by rw [def']; simp
  have kT : doorShareRepeat z m n (1 + T) = .out := by rw [def', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have kone : ∀ i, 1 < i → i < 1 + T → (i - 1) % (m + 2) = 0 → doorShareRepeat z m n i = .one := fun i h1 h2 h3 => by rw [def', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3]
  have kopen : ∀ i, (i = 0 ∨ 1 + T < i ∨ (i - 1) % (m + 2) ≠ 0) → i ≠ 1 → i ≠ 1 + T → ThreeOpen (doorShareRepeat z m n i) := fun i h h1 h2 => by
    rw [def', ite_eq_right h1, ite_eq_right h2]
    split_ifs with a b c d
    exacts [Or.inl rfl, Or.inl rfl, by omega, hz, Or.inr (Or.inl rfl)]
  have kinds : ∀ i, (doorShareRepeat z m n i = .into ∧ i = 1) ∨ (doorShareRepeat z m n i = .out ∧ i = 1 + T) ∨ (doorShareRepeat z m n i = .one ∧ 1 < i ∧ i < 1 + T ∧ (i - 1) % (m + 2) = 0) ∨ ThreeOpen (doorShareRepeat z m n i) := fun i => by
    by_cases a : i = 1
    · subst a; exact Or.inl ⟨k1, rfl⟩
    by_cases b : i = 1 + T
    · subst b; exact Or.inr (Or.inl ⟨kT, rfl⟩)
    by_cases c : i = 0 ∨ 1 + T < i ∨ (i - 1) % (m + 2) ≠ 0
    · exact Or.inr (Or.inr (Or.inr (kopen i c a b)))
    · have c' : ¬ i = 0 ∧ ¬ 1 + T < i ∧ (i - 1) % (m + 2) = 0 := ⟨fun h => c (Or.inl h), fun h => c (Or.inr (Or.inl h)), by_contra fun h => c (Or.inr (Or.inr h))⟩
      exact Or.inr (Or.inr (Or.inl ⟨kone i (by omega) (by omega) c'.2.2, by omega, by omega, c'.2.2⟩))
  -- where a run can begin and end
  have start : ∀ i, (doorShareRepeat z m n i = .one ∨ doorShareRepeat z m n i = .into) → 1 ≤ i ∧ (i - 1) % (m + 2) = 0 ∧ (doorShareRepeat z m n i = .into → i = 1) := fun i h => by
    rcases kinds i with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, a, b, c⟩ | e
    · exact ⟨le_rfl, by simp, fun _ => rfl⟩
    · rw [e] at h; rcases h with h | h <;> cases h
    · exact ⟨by omega, c, fun h => by rw [e] at h; cases h⟩
    · rcases h with h | h
      exacts [absurd h (no e).1, absurd h (no e).2.1]
  have stop : ∀ j, (doorShareRepeat z m n j = .one ∨ doorShareRepeat z m n j = .out) → 1 ≤ j ∧ j ≤ 1 + T ∧ (j - 1) % (m + 2) = 0 ∧ (doorShareRepeat z m n j = .out → j = 1 + T) := fun j h => by
    rcases kinds j with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, a, b, c⟩ | e
    · rw [e] at h; rcases h with h | h <;> cases h
    · exact ⟨by omega, le_rfl, by rw [Nat.add_sub_cancel_left, hT]; exact Nat.mul_mod_left _ _, fun _ => rfl⟩
    · exact ⟨by omega, by omega, c, fun h => by rw [e] at h; cases h⟩
    · rcases h with h | h
      exacts [absurd h (no e).1, absurd h (no e).2.2]
  have run : ∀ r < n + 2, DoorBothRun (doorShareRepeat z m n) (1 + r * (m + 2)) (1 + (r + 1) * (m + 2)) := fun r hr => by
    have a : (r + 1) * (m + 2) = r * (m + 2) + (m + 2) := by ring
    have b : (r + 1) * (m + 2) ≤ T := by rw [hT]; exact Nat.mul_le_mul_right _ (by omega)
    refine ⟨?_, ?_, by omega, fun l h1 h2 => kopen l (Or.inr (Or.inr fun h => ?_)) (by omega) (by omega)⟩
    · rcases Nat.eq_zero_or_pos r with rfl | h
      · exact Or.inr (by simpa using k1)
      · have : 0 < r * (m + 2) := Nat.mul_pos h (by omega)
        exact Or.inl (kone _ (by omega) (by omega) (by rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _))
    · rcases Nat.eq_or_lt_of_le b with h | h
      · exact Or.inr (by rw [h]; exact kT)
      · exact Or.inl (kone _ (by omega) (by omega) (by rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _))
    · obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero h
      rw [Nat.mul_comm] at hs
      have h3 : r * (m + 2) < s * (m + 2) := by omega
      have h4 : s * (m + 2) < (r + 1) * (m + 2) := by omega
      have := Nat.lt_of_mul_lt_mul_right h3
      have := Nat.lt_of_mul_lt_mul_right h4
      omega
  refine ⟨fun h => doorShare_pattern (by rw [def']; rfl) (by rw [def', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]) (fun i j _ r => ?_) fun i j _ r => ?_, run, fun b => ?_⟩
  · obtain ⟨i1, im, -⟩ := start i r.1
    obtain ⟨j1, jT, jm, -⟩ := stop j r.2.1
    have ij := r.2.2.1
    rcases h with rfl | h
    · left
      have im' : (i + 1 + 0 - 1) % (m + 2) = 1 := by
        rw [show i + 1 + 0 - 1 = i - 1 + 1 by omega, Nat.add_mod, im, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
      have e : doorShareRepeat .full m n (i + 1 + 0) = .full := by
        rw [def', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left im']
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun n' => doorBothOne (doorShareRepeat .full m n (i + 1 + n'))) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : 0 < j - (i + 1))))
      rw [e]; exact Nat.one_pos
    · right
      obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero im
      obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero jm
      have : a < b := Nat.lt_of_mul_lt_mul_left (by omega : (m + 2) * a < (m + 2) * b)
      have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt this)
      rw [Nat.mul_succ] at this
      omega
  · rcases r.1 with e | e
    · exact Or.inl e
    rcases r.2.1 with e' | e'
    · exact Or.inr e'
    · -- a run from the `into` cut to the `out` cut would contain a single link
      obtain rfl := (start i r.1).2.2 e
      obtain rfl := (stop j r.2.1).2.2.2 e'
      have := r.2.2.2 (1 + (m + 2)) (by omega) (by omega)
      exact absurd (kone _ (by omega) (by omega) (by rw [Nat.add_sub_cancel_left]; exact Nat.mod_self _)) (no this).1
  · -- each run must take the link behind it, and the last one has none
    obtain ⟨c, hc⟩ := b.order.link
    have le : ∀ r < n + 2, 1 + (r + 1) * (m + 2) ≤ 1 + T + 1 := fun r hr => by
      have : (r + 1) * (m + 2) ≤ T := by rw [hT]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have all : ∀ r < n + 2, c (1 + r * (m + 2)) = false := fun r => by
      induction r with
      | zero =>
        intro hr
        have := hc _ _ (le 0 hr) (run 0 hr)
        by_contra h
        rw [Bool.not_eq_false] at h
        rw [ite_eq_left h, Nat.zero_mul, Nat.add_zero, k1] at this
        rcases this with h | h
        · cases h
        · omega
      | succ r ih =>
        intro hr
        have := hc _ _ (le r (by omega)) (run r (by omega))
        rw [ih (by omega), ite_eq_right Bool.false_ne_true] at this
        exact this.2 _ (le _ hr) (run _ hr)
    have := hc _ _ (le (n + 1) (by omega)) (run (n + 1) (by omega))
    rw [all _ (by omega), ite_eq_right Bool.false_ne_true, show (n + 1 + 1) * (m + 2) = T from hT.symm, kT] at this
    rcases this.1 with h | h
    · cases h
    · omega

/-- **The new rows occur at every depth**: for every `n`, and every pattern `κ` of this file (`doorShare_pattern`, `doorShare_repeat`) in a row of `M` rows of `M` boxes, there is a box of level `n + 2` in which every one of these rows, and the row of the rows, has the cuts `κ`.  It is an instance with `ϑ = 2`, and it is solved. -/
theorem doorShare_exists {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) {κ : ℕ → MissKind} (h : DoorPairsPattern DoorShareOrder M κ) :
    ∃ Y : Fin M → Fin M → GrowthBox, (∀ j i, DoorPairsLevels DoorShareOrder o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) :=
  doorPairs_exists_of doorShare_sound h0 h1 n hM (fun _ => M) (fun _ => hM) (fun _ => κ) (fun _ => h) h

end Rows

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorShare
