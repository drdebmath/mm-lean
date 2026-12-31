module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorShort
public import MobilityMatters.Survey.OnlineExploration.Shared.DupDoorcutsSeq

@[expose] public section

/-!
# Online exploration, variant `estimates`: two-door runs of every length `M ≥ 1` at the root, over trees with growth `9/5`, at `ϑ = 2`

Hub task #7692 (continues #7682, `EstimatesDoorShort`, obstacle A), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The task is solved only in part**: the growth is `9/5`, as the task asks, and the runs at the root have any length `M ≥ 1`; but in the trees of this file a row *inside* a part may have at most `9` cuts at growth `9/5` (any number at growth `2 (1 + 10^-10)`, see `DoorGrowthFits`).
`EstimatesDoorClosed` (#7696) allows rows of any length there, if at most `7` of their boxes are single links, and shows that for long ladders of single links the bound for closed tours is false.

An *open* cut is full, a pair, or has three links.  A *two-door run* has two parts or more, open cuts between them, a door at both ends, and here a single link of its own behind it.  `o` is the lower end of the cuts of a row, `M` the number of cuts of a run, `N` that of a row; `β = 1 + 10^-10`, and links lie in `[o, 2 β o]`.
`EstimatesDoorShort` compares the robot with `T`, the sum of the least links.  At growth `9/5` a walk can cost less than `T`: a link of a part may weigh `10/9 o`, and two parts beside a cut that is passed three times may both fall apart.  So `T` is replaced.

## Results

1. **A new price `X`** (`DoorGrowthPrice`): a cut counts its least link; or, if two links lead from the two ports before it to one port behind it, half their sum less `d / 2`, if this is less.  Here `d` is what the way back through the part before the cut costs at least.  `X` is the sum over parts and cuts, and the larger one of its two values from the two ends of a row.
2. **The robot goes out and back for `2 X`** (`doorGrowth_trips`), from either end, at every length and growth; and the way out alone costs at most `2 X - o` (`DoorGrowthTrip`).  This is a step for one row: it assumes such trips through each of its parts.  For nested rows of any depth it is used in `DoorGrowthNest.part`, where the lengths have to fit.
3. **No walk from port to port is below `X`** (`doorGrowth_walk`), for rows of every length at growth `9/5`.  This too is a step for one row: it assumes the bounds `ClosedPart` for each part, those for closed tours included.  So it covers a long row over parts with known bounds, not long rows inside long rows.
4. **No closed tour is below `X`, and two closed tours save at most `9/5 o`** (`2 β o` if the row is one link; `doorGrowthDrop`) (`doorGrowth_closed`), if the row fits.  `doorGrowth_closed_of` counts the savings part by part (`DoorGrowthSaves`).  At growth `9/5` rows with at most `9` cuts fit (`doorGrowth_fits_nine`), at growth `2 β` all rows (`doorGrowth_fits_all`).
5. **So every box of the trees has such a price** (`doorGrowth_row`, `DoorGrowthNest.part`), at any depth and for any kinds and orders of cuts.
6. **A two-door run of every length `M ≥ 1`** (`doorGrowth_run`), all cuts may be pairs, with such parts: a plan with ratio `2 - 1/(1.5 · 10^11)`, in both directions.
7. **Rows at the root** (`DoorGrowthRow.leg`, `doorGrowth_tree`): chains of such runs of any lengths, neighbours with one single link between them.  Over trees as in `DoorGrowthTree` they are instances with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on them.
   These trees contain those of `EstimatesDoorShort` (`doorGrowth_tree_short`) and all trees with growth `9/5` and at most `8` boxes in each row (`doorGrowth_tree_nine`).
8. **The rows occur over levels of every depth at growth `9/5`** (`doorGrowth_exists`), for example `o n = (9/5)^(n + 1)`, where the hypothesis of `doorShort_levels` does not hold.  With at most `10^10` parts and pairs only the root is no pattern of `EstimatesDoorNoFull`.
9. **No family of these instances proves row E2 at `ϑ = 2`** (`doorGrowth_no_family`).

## Why it works

*The robot.*  When it is done with part `i`, it knows all links of the cut behind it.  If the price of the cut is its least link, it takes this link out and back, and a detour through part `i` is in the price of the part.  Otherwise it goes over one of the two links to the common port, and comes home over the other one; then it does not need the way back through part `i`, which saves `d`.

*Offline.*  A part falls into two closed tours on a walk only beside a cut that is passed three times.  Such a cut has `2 o` to spare.  This is enough if only one of its neighbours falls apart.  If both do, and the cuts next to them are passed once, then the three passages use two links into one port (`doorGrowth_alone`), and these cost what the price of the cut says, with the `d / 2`.
On a closed tour all cuts but at most one are passed twice, so `N` cuts have `N o` to spare, and at most `N - 1` parts fall apart, each for at most `10/9 β o`.  This is the only place where the length counts.

*A short run.*  If a part has a cheap round trip (a single link has one), the robot turns there.  In every other part two closed tours save at most `9/5` of its own cuts, so at most `o`.  Then the robot turns in the part with the least `τ`, where `τ ≤ X ≤ 3 τ`: it pays `2 X`, offline pays at least `X`, and what another part gains pays for the ratio.

All bounds are proved; no computation or search was used for this file.

## Status

"Sound" is `DoorPairsSound Ord`.  "Span" is `OneSidedMixSpan`.  "Price" is `DoorGrowthPrice G N p q d n`: `n i` is the price of cut `i`.  "Link" is `DoorBothLink`.  "Frame" is `MissFrame` with one lower end `o`.  "Fits" is `DoorGrowthFits N s o`.

| Source | Lean | Status |
|---|---|---|
| (none) two plans in a row, the second one with all weights that the first one has seen | `doorGrowth_seq` | PROVED (hypotheses: a plan from `a` to `b` through `U₁`; for all weights at `U₁` a plan from `b` to `c` with the price that is left) |
| (none) the price of a cut exists, and depends on its links only | `doorGrowth_price`, `DoorGrowthPrice.le` | PROVED (hypotheses: each cut has a link; for the second price, and equal weights at both ports before the cut) |
| (none) trips: larger price, round trip, at a node | `DoorGrowthTrip.mono`, `DoorGrowthTrip.round`, `doorGrowth_trip_node` | PROVED (hypotheses: a trip, and for the first a larger price and a smaller `d`; for the last the node is in `B`) |
| (none) **trips through a row, out and back at `2 X`, any growth and length** | `doorGrowth_tail`, `doorGrowth_trips` | PROVED (hypotheses: parts in `B` with their ports, one port at the last end and for the second also at the first, links `≥ o ≥ 0`, `d i ≥ 0`, price (for the second from both ends), trips in both directions through each part) |
| (none) counting along a row; passages between two sets | `doorGrowth_count`, `doorGrowth_pull` | PROVED (hypotheses: `0 ≤ s`, `3 s ≤ 4 o`, and what each part and cut pays, as written there; for the second links `≥ o` and a link that is used) |
| (none) parts that fall apart | `doorGrowth_apart`, `doorGrowth_alone` | PROVED (hypotheses: ports not joined; for the second `ClosedRun`, and four links or sides without passages) |
| (none) **no walk through a row is below `X`, any length** | `doorGrowth_walk` | PROVED (hypotheses: frame, parts `ClosedPart` with `X i`, `X i`, `X i - h i`, price, `0 ≤ h i ≤ s`, `3 s ≤ 4 o`, `0 ≤ d i ≤ o`, `h i + h (i + 1) ≤ 2 o + d i / 2`, weights in their intervals, an odd number of passages at the first port) |
| (none) savings counted part by part: from the other end, smaller savings, equal savings | `doorGrowth_sum_rev`, `DoorGrowthSaves.rev`, `DoorGrowthSaves.mono`, `doorGrowth_saves`, `DoorGrowthFits.saves` | PROVED (hypotheses: `DoorGrowthSaves`, for the third with `e' i ≤ e i` at the inner parts; for the last two `o > 0`, `0 < N`, `s ≥ 0` and the two inequalities of fits, or fits) |
| (none) **closed tours of a row, savings `e i` part by part** | `doorGrowth_closed_of` | PROVED (hypotheses: frame, upper ends `≤ 2 β o`, parts, price, `0 ≤ h i ≤ 2 o`, `h i ≤ e i` at the inner parts, `DoorGrowthSaves N o e E`, weights in their intervals, an even number of passages) |
| (none) **closed tours of a row** | `doorGrowth_pay`, `doorGrowth_closed` | PROVED (hypotheses: `h ≥ 0`; for the second frame, upper ends `≤ 2 β o`, parts, price, `0 ≤ h i ≤ s`, the three inequalities of fits, weights in their intervals, an even number of passages) |
| (none) parts: read from the other end, the larger of two bounds, a node | `doorGrowth_swap`, `doorGrowth_max`, `DoorGrowthPart.flip`, `doorGrowth_node` | PROVED (hypotheses: the parts) |
| (none) **which rows fit** | `doorGrowth_fits_nine`, `doorGrowth_fits_all` | PROVED (hypotheses: `o > 0`, `0 < N`; `N ≤ 9` and `s = 10/9 β o`, or `s ≤ o` and any `N`) |
| (none) **a row of parts is a part, savings part by part** | `doorGrowth_off_of`, `doorGrowth_row_of` | PROVED (hypotheses: frame, upper ends `≤ 2 β o`, `DoorGrowthSaves N o e E'` with `E i ≤ e i` at the inner parts; for the first `ClosedPart`, price, `0 ≤ E i ≤ 6/5 o` and the inequalities on `d`, `h` of `doorGrowth_walk`; for the second parts `DoorGrowthPart` with `9/5 d i ≤ o`) |
| (none) **a row of parts is a part** | `doorGrowth_off`, `doorGrowth_row` | PROVED (hypotheses: frame, upper ends `≤ 2 β o`, fits, parts save at most `s`; for the first `ClosedPart`, price and the inequalities on `d`, `h` of `doorGrowth_walk`; for the second parts `DoorGrowthPart` with `9/5 d i ≤ o`) |
| (none) **every nested row whose lengths fit is a part** | `DoorGrowthNest.part` | PROVED (hypothesis: `DoorGrowthNest Ord`) |
| (none) these are nested rows of `EstimatesDoorPairs`; one port; copies | `DoorGrowthNest.pairs`, `DoorGrowthNest.point`, `DoorGrowthNest.copy` | PROVED (hypotheses: `DoorGrowthNest`; for the second equal ports; for the last an embedding that keeps links and intervals) |
| (none) cheap round trips and parts of a run from the other end | `doorGrowth_cheap_flip`, `DoorGrowthFit.flip` | PROVED (hypotheses: `DoorNoFullCheap`; `DoorGrowthFit`) |
| (none) a run in which the robot turns for nothing | `doorGrowth_turn` | PROVED (hypotheses: link, `0 < M`, plans `MixedRun` and bounds `ClosedPart` for the parts, `-o ≤ κ i`, `κ (M + 1) = 0`, `L j + g j ≤ o`, the gain of each part, and `2 Σ Zr ≤ fullCutsRatio Σ Zo`) |
| (none) **a two-door run of every length `M ≥ 1`, any open cuts** | `doorGrowth_run` | PROVED (hypotheses: link, `0 < M`, parts `DoorGrowthFit`) |
| (none) **a row at the root is a leg**; copies | `DoorGrowthRow.leg`, `DoorGrowthRow.copy` | PROVED (hypotheses: sound, span, `DoorGrowthRow Ord`; for the second an embedding that keeps links and intervals) |
| (none) trees | `DoorGrowthTree.mono`, `DoorGrowthTree.pairs`, `DoorGrowthTree.box`, `doorGrowth_box_part` | PROVED (hypotheses: `DoorGrowthTree Ord`, for the first `o ≤ o'`; for the last boxes `DoorGrowthBox` with index `o₁ > 0` and the layout from `doorPairs_box_layout`) |
| (none) **which trees are allowed** | `doorGrowth_tree_nine`, `doorGrowth_tree_short` | PROVED (hypotheses: `o > 0`, at most `8` boxes `DoorGrowthTree Ord o`, lower ends in `[o, β o]`, `DoorPairsPattern Ord`, growth `≥ 9/5`; for the second `DoorShortTree Ord o`, which gives the index `9/(10 β) o`) |
| (none) a plan for every copy | `doorGrowth_root_plan` | PROVED (hypotheses: those of `doorGrowth_tree`, and a copy with the same links and intervals) |
| (none) **instances with `ϑ = 2`, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorGrowth_tree` | PROVED (hypotheses: sound, `o > 0`, boxes `DoorGrowthTree Ord o`, lower ends in `[o, β o]`, `DoorShortPattern`) |
| (none) the rows occur over every level at growth `9/5` | `doorGrowth_exists` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `1 ≤ m ≤ 8`, a pattern `DoorPairsPattern DoorNoFullOrder m κ₀`, `2 ≤ M`; no pattern of `EstimatesDoorNoFull` if `M ≤ 10^10`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorGrowth_no_family` | PROVED (hypotheses: sound; every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) part rows with `10` cuts or more at growth in `[9/5, 2 β)` that do not fit | none | NOT STATED here; in part in `EstimatesDoorClosed` |
| (none) short runs without a full cut inside a further level | none | NOT STATED |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Part rows that do not fit**: at growth `9/5` rows with `10` cuts or more inside a part.  For one such row, trips (2.) and walks (3.) are covered if its parts have the bounds assumed there; the bound for closed tours is missing.  With `N` cuts these have `N o` to spare, and up to `N - 1` parts may save `10/9 β o` each.
  `EstimatesDoorClosed` proves the bound if at most `7` boxes of each row are single links, and refutes it for the price `X` if the row is a ladder of `15` single links or more.  Between these two cases, and for a price that suits long ladders, nothing is proved.
* Runs with a door at both ends inside a further level: a leg has no reserve for the level above.
* Runs that share their single link with a neighbour on the other side in a way that `DoorShortPattern` does not have; inner `into` and `out` cuts at the root; a root whose first or last cut is not one link.
* Links with intervals that do not lie in `[o, 2 β o]` with one `o` for all cuts of a row, or with a ratio of the ends other than `2`; growth below `9/5`; `ϑ ≠ 2`.
* A family of instances that forces the ratio `2`, and row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorGrowth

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

/-! ## Plans that know all they have seen -/

section Known

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {Kn : (Sym2 V → ℝ) → Prop} {a b c : V} {U U₁ U₂ : Finset V} {C C₁ : (Sym2 V → ℝ) → ℝ}

omit [DecidableEq V] in
/-- **Two plans one after the other**: the second one may depend on the weights at **all** nodes that the first one visits.  `GrowthPlan.seq` allows only those at the last node. -/
theorem doorGrowth_seq (h1 : GrowthPlan G B Kn a b U₁ C₁) (h2 : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => Kn w ∧ ∀ e, (∃ v ∈ U₁, v ∈ e) → w e = ν e) b c U₂ fun w => C w - C₁ w)
    (hU : ∀ v ∈ U, v ∈ U₁ ∨ v ∈ U₂) : GrowthPlan G B Kn a c U C := MobilityMatters.Survey.OnlineExploration.DupDoorcutsSeq.doorDup_seq h1 h2 hU

end Known

/-! ## The price of a cut -/

section Price

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi w : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {X : ℕ → (Sym2 V → ℝ) → ℝ} {m n : ℕ → (Sym2 V → ℝ) → ℝ} {d : ℕ → ℝ} {i : ℕ}

/-- **The price of a cut**: its least link `m`; or, if two links lead from the two ports before the cut to the same port behind it, half their sum less `d / 2`.  `d i` is what the way back through part `i` costs at least: over two such links the robot comes
home without this way. -/
structure DoorGrowthPrice (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (d : ℕ → ℝ) (n : ℕ → (Sym2 V → ℝ) → ℝ) : Prop where
  link : ∀ i < N, ∀ w x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → n i w ≤ w s(x, y)
  two : ∀ i < N, ∀ w u, (u = p (i + 1) ∨ u = q (i + 1)) → G.Adj (p i) u → G.Adj (q i) u → 2 * n i w + d i ≤ w s(p i, u) + w s(q i, u)
  one : ∀ i < N, ∀ w, (∃ x u, (x = p i ∨ x = q i) ∧ (u = p (i + 1) ∨ u = q (i + 1)) ∧ G.Adj x u ∧ w s(x, u) ≤ n i w) ∨
    ∃ u, (u = p (i + 1) ∨ u = q (i + 1)) ∧ G.Adj (p i) u ∧ G.Adj (q i) u ∧ w s(p i, u) + w s(q i, u) ≤ 2 * n i w + d i

omit [DecidableEq V] in
theorem doorGrowth_price (h : ∀ i < N, ∃ x y, (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y) (d : ℕ → ℝ) : ∃ n, DoorGrowthPrice G N p q d n := by
  classical
  obtain ⟨m, L⟩ := doorShort_least h
  obtain ⟨t, ht⟩ : ∃ t : ℕ → V → (Sym2 V → ℝ) → ℝ, ∀ i u w, t i u w = if G.Adj (p i) u ∧ G.Adj (q i) u then (w s(p i, u) + w s(q i, u) - d i) / 2 else m i w := ⟨_, fun _ _ _ => rfl⟩
  refine ⟨fun i w => min (m i w) (min (t i (p (i + 1)) w) (t i (q (i + 1)) w)), fun i hi' w x y hx hy hxy => (min_le_left _ _).trans ((L i hi' w).2 x y hx hy hxy), fun i hi' w u hu h1 h2 => ?_, fun i hi' w => ?_⟩
  · have : min (m i w) (min (t i (p (i + 1)) w) (t i (q (i + 1)) w)) ≤ t i u w := (min_le_right _ _).trans (by rcases hu with rfl | rfl; exacts [min_le_left _ _, min_le_right _ _])
    rw [ht i u, ite_eq_left ⟨h1, h2⟩] at this
    linarith
  · obtain ⟨⟨x, y, hx, hy, hxy, e⟩, -⟩ := L i hi' w
    have key : ∀ u, (u = p (i + 1) ∨ u = q (i + 1)) → min (m i w) (min (t i (p (i + 1)) w) (t i (q (i + 1)) w)) = t i u w → (∃ x u, (x = p i ∨ x = q i) ∧ (u = p (i + 1) ∨ u = q (i + 1)) ∧ G.Adj x u ∧ w s(x, u) ≤ min (m i w) (min (t i (p (i + 1)) w) (t i (q (i + 1)) w))) ∨
        ∃ u, (u = p (i + 1) ∨ u = q (i + 1)) ∧ G.Adj (p i) u ∧ G.Adj (q i) u ∧ w s(p i, u) + w s(q i, u) ≤ 2 * min (m i w) (min (t i (p (i + 1)) w) (t i (q (i + 1)) w)) + d i := fun u hu h => by
      rw [h, ht]
      split_ifs with c
      · exact Or.inr ⟨u, hu, c.1, c.2, by linarith⟩
      · exact Or.inl ⟨x, y, hx, hy, hxy, e.ge⟩
    rcases min_choice (m i w) (min (t i (p (i + 1)) w) (t i (q (i + 1)) w)) with h | h
    · exact Or.inl ⟨x, y, hx, hy, hxy, by rw [h]; exact e.ge⟩
    · rcases min_choice (t i (p (i + 1)) w) (t i (q (i + 1)) w) with h' | h'
      · exact key _ (Or.inl rfl) (h.trans h')
      · exact key _ (Or.inr rfl) (h.trans h')

omit [DecidableEq V] in
/-- The price depends on the links of the cut only. -/
theorem DoorGrowthPrice.le (P : DoorGrowthPrice G N p q d n) (hi' : i < N) {w w' : Sym2 V → ℝ} (h : ∀ x y, (x = p i ∨ x = q i) → w s(x, y) = w' s(x, y)) : n i w ≤ n i w' := by
  rcases P.one i hi' w' with ⟨x, u, hx, hu, hxu, e⟩ | ⟨u, hu, h1, h2, e⟩
  · exact (P.link i hi' w x u hx hu hxu).trans ((h x u hx).le.trans e)
  · have := P.two i hi' w u hu h1 h2
    rw [h _ _ (Or.inl rfl), h _ _ (Or.inr rfl)] at this
    linarith

/-! ## Trips: out to the other port, and a known way back -/

/-- **A trip from `a` to `b`** through the nodes of `U`, at the price `X` for one way.  Out and back it costs at most `2 X`; the way back leads over known links; and the way out alone costs at most `2 X - d`. -/
def DoorGrowthTrip (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (a b : V) (U : Finset V) (X : (Sym2 V → ℝ) → ℝ) (d : ℝ) : Prop :=
  ∃ E : (Sym2 V → ℝ) → ℝ, GrowthPlan G B (GrowthOk G B lo hi) a b U E ∧ (∀ w, GrowthOk G B lo hi w → E w + d ≤ 2 * X w) ∧
    ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ e, (∃ v ∈ U, v ∈ e) → w e = ν e) b a ∅ fun w => 2 * X w - E w

variable {a b : V} {U : Finset V} {Y Y' : (Sym2 V → ℝ) → ℝ} {r r' o : ℝ}

omit [DecidableEq V] in
theorem DoorGrowthTrip.mono (T : DoorGrowthTrip G B lo hi a b U Y r) (h : ∀ w, GrowthOk G B lo hi w → Y w ≤ Y' w) (hr : r' ≤ r) : DoorGrowthTrip G B lo hi a b U Y' r' := by
  obtain ⟨E, h1, h2, h3⟩ := T
  exact ⟨E, h1, fun w hw => by linarith [h2 w hw, h w hw], fun ν => (h3 ν).mono (fun _ h => h) subset_rfl fun w hw => by linarith [h w hw.1]⟩

omit [DecidableEq V] in
/-- Out and back is a round trip. -/
theorem DoorGrowthTrip.round (T : DoorGrowthTrip G B lo hi a b U Y r) : GrowthPlan G B (GrowthOk G B lo hi) a a U fun w => 2 * Y w := by
  obtain ⟨E, h1, -, h3⟩ := T
  exact doorGrowth_seq h1 h3 fun v hv => Or.inl hv

omit [DecidableEq V] in
/-- A trip at a node. -/
theorem doorGrowth_trip_node {v : V} (hv : v ∈ B) : DoorGrowthTrip G B lo hi v v {v} (fun _ => 0) 0 :=
  ⟨fun _ => 0, growth_stay hv (by simp) fun _ _ => le_rfl, fun _ _ => by simp, fun _ => growth_stay hv (by simp) fun _ _ => by simp⟩

/-- **A trip through the parts `i, …, N`** from any port of part `i`.  When part `i` is done, all links of the cut behind it are known.  The robot takes the least link both ways, from the port where it is; or two links into one port of the next part,
and then it does not go back through part `i`. -/
theorem doorGrowth_tail (o0 : 0 ≤ o) (sub : ∀ i ≤ N, S i ⊆ B) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (P : DoorGrowthPrice G N p q d n) (low : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y)) (last : p N = q N)
    (d0 : ∀ i ≤ N, 0 ≤ d i) (T : ∀ i ≤ N, DoorGrowthTrip G B lo hi (p i) (q i) (S i) (X i) (d i) ∧ DoorGrowthTrip G B lo hi (q i) (p i) (S i) (X i) (d i)) :
    ∀ D i, i + D = N → ∀ a, (a = p i ∨ a = q i) → DoorGrowthTrip G B lo hi a (p N) ((Finset.Icc i N).biUnion S) (fun w => ∑ j ∈ Finset.Icc i N, X j w + ∑ j ∈ Finset.Ico i N, n j w) (if i < N then o else 0) := by
  classical
  intro D
  induction D with
  | zero =>
    intro i hi' a ha
    obtain rfl : i = N := by omega
    obtain rfl : a = p i := ha.elim id fun h => h.trans last.symm
    have := (T i le_rfl).1.mono (r' := 0) (fun w _ => le_rfl) (d0 i le_rfl)
    rw [← last] at this
    simpa using this
  | succ D ih =>
    intro i hi' a ha
    have hN : i < N := by omega
    obtain ⟨a', haa⟩ := oneSided_other ha
    have ha' : a' = p i ∨ a' = q i := by rcases haa with ⟨-, h⟩ | ⟨-, h⟩; exacts [Or.inr h, Or.inl h]
    have mem : ∀ {x}, (x = p i ∨ x = q i) → x ∈ S i := fun hx => by rcases hx with rfl | rfl; exacts [(hm i hN.le).1, (hm i hN.le).2]
    have mem' : ∀ {u}, (u = p (i + 1) ∨ u = q (i + 1)) → u ∈ S (i + 1) := fun hx => by rcases hx with rfl | rfl; exacts [(hm _ hN).1, (hm _ hN).2]
    have inB : ∀ {x}, (x = p i ∨ x = q i) → x ∈ B := fun hx => sub i hN.le (mem hx)
    have inB' : ∀ {u}, (u = p (i + 1) ∨ u = q (i + 1)) → u ∈ B := fun hx => sub (i + 1) hN (mem' hx)
    obtain ⟨E, e1, e2, e3⟩ : DoorGrowthTrip G B lo hi a a' (S i) (X i) (d i) := by rcases haa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [(T i hN.le).1, (T i hN.le).2]
    have ex : ∀ u, ∃ E' : (Sym2 V → ℝ) → ℝ, (u = p (i + 1) ∨ u = q (i + 1)) → GrowthPlan G B (GrowthOk G B lo hi) u (p N) ((Finset.Icc (i + 1) N).biUnion S) E' ∧
        (∀ w, GrowthOk G B lo hi w → E' w ≤ 2 * (∑ j ∈ Finset.Icc (i + 1) N, X j w + ∑ j ∈ Finset.Ico (i + 1) N, n j w)) ∧
        ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ e, (∃ v ∈ (Finset.Icc (i + 1) N).biUnion S, v ∈ e) → w e = ν e) (p N) u ∅ fun w => 2 * (∑ j ∈ Finset.Icc (i + 1) N, X j w + ∑ j ∈ Finset.Ico (i + 1) N, n j w) - E' w := fun u => by
      by_cases hu : u = p (i + 1) ∨ u = q (i + 1)
      · obtain ⟨E', h1, h2, h3⟩ := ih (i + 1) (by omega) u hu
        exact ⟨E', fun _ => ⟨h1, fun w hw => by
          have h := h2 w hw
          split_ifs at h <;> linarith, h3⟩⟩
      · exact ⟨fun _ => 0, fun h => absurd h hu⟩
    choose E' hE' using ex
    -- the links that the robot takes behind part `i`: out from `x`, home to `y`
    have opt : ∀ w' : Sym2 V → ℝ, ∃ x y u, (x = p i ∨ x = q i) ∧ (y = p i ∨ y = q i) ∧ (u = p (i + 1) ∨ u = q (i + 1)) ∧ G.Adj x u ∧ G.Adj y u ∧
        ((x = y ∧ w' s(x, u) ≤ n i w') ∨ (x = a' ∧ y = a ∧ w' s(x, u) + w' s(y, u) ≤ 2 * n i w' + d i)) := fun w' => by
      rcases P.one i hN w' with ⟨x, u, h1, h2, h3, h4⟩ | ⟨u, h1, h2, h3, h4⟩
      · exact ⟨x, x, u, h1, h1, h2, h3, h3, Or.inl ⟨rfl, h4⟩⟩
      · rcases haa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨_, _, u, Or.inr rfl, Or.inl rfl, h1, h3, h2, Or.inr ⟨rfl, rfl, by linarith⟩⟩, ⟨_, _, u, Or.inl rfl, Or.inr rfl, h1, h2, h3, Or.inr ⟨rfl, rfl, h4⟩⟩]
    choose x y u hx hy hu hxu hyu pay using opt
    obtain ⟨r, hr⟩ : ∃ r : (Sym2 V → ℝ) → Sym2 V → ℝ, ∀ w, r w = fun e => if ∃ v ∈ S i, v ∈ e then w e else 0 := ⟨_, fun _ => rfl⟩
    have see : ∀ w {z z'}, (z = p i ∨ z = q i) → r w s(z, z') = w s(z, z') := fun w {z z'} hz => by rw [hr]; exact ite_eq_left ⟨z, mem hz, Sym2.mem_mk_left _ _⟩
    have eqn : ∀ w, n i (r w) = n i w := fun w => le_antisymm (P.le hN fun z z' hz => see w hz) (P.le hN fun z z' hz => (see w hz).symm)
    obtain ⟨g, hg⟩ : ∃ g : V → V → (Sym2 V → ℝ) → ℝ, ∀ z z' w, g z z' w = if z = z' then 0 else 2 * X i w - E w := ⟨_, fun _ _ _ => rfl⟩
    -- the way back through part `i`, or none
    have back : ∀ {z z'} (ν : Sym2 V → ℝ), (z = a' ∧ (z' = a ∨ z' = a')) → GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ e, (∃ v ∈ S i, v ∈ e) → w e = ν e) z z' ∅ (g z' z) := fun {z z'} ν h => by
      obtain ⟨rfl, h⟩ := h
      by_cases c : z' = z
      · subst c; exact growth_stay (inB ha') (by simp) fun w _ => by rw [hg, ite_eq_left rfl]
      · obtain rfl := h.resolve_right c
        exact (e3 ν).mono (fun _ h => h) subset_rfl fun w _ => by rw [hg, ite_eq_right c]
    have back' : ∀ {z} (ν : Sym2 V → ℝ), (z = a ∨ z = a') → GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ e, (∃ v ∈ S i, v ∈ e) → w e = ν e) z a ∅ (g a z) := fun {z} ν h => by
      by_cases c : a = z
      · subst c; exact growth_stay (inB ha) (by simp) fun w _ => by rw [hg, ite_eq_left rfl]
      · obtain rfl := h.resolve_left fun h => c h.symm
        exact (e3 ν).mono (fun _ h => h) subset_rfl fun w _ => by rw [hg, ite_eq_right c]
    have Ic : ∀ a, Finset.Icc a N = Finset.Ico a (N + 1) := fun a => by ext; simp
    have s1 : ∀ w, ∑ j ∈ Finset.Icc i N, X j w = X i w + ∑ j ∈ Finset.Icc (i + 1) N, X j w := fun w => by rw [Ic, Ic]; exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have s2 : ∀ w, ∑ j ∈ Finset.Ico i N, n j w = n i w + ∑ j ∈ Finset.Ico (i + 1) N, n j w := fun w => Finset.sum_eq_sum_Ico_succ_bot hN _
    have total : ∀ w, GrowthOk G B lo hi w → g (x (r w)) a' w + g a (y (r w)) w + E w + w s(x (r w), u (r w)) + w s(y (r w), u (r w)) ≤ 2 * X i w + 2 * n i w := fun w hw => by
      have h2 := e2 w hw
      have h0 := d0 i hN.le
      have h := pay (r w)
      rw [see w (hx _), see w (hy _), eqn] at h
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · rw [← h3]
        have : g (x (r w)) a' w + g a (x (r w)) w ≤ 2 * X i w - E w := by
          rw [hg, hg]
          rcases miss_port haa (hx (r w)) with e | e <;> rw [e] <;> by_cases c : a = a' <;> simp only [c, ite_true, ite_false] <;> linarith
        linarith
      · rw [hg, hg, ite_eq_left h3, ite_eq_left h4.symm]; linarith
    have known : ∀ {w ν : Sym2 V → ℝ}, (∀ e, (∃ v ∈ S i, v ∈ e) → w e = ν e) → r w = r ν := fun {w ν} h => by
      rw [hr, hr]; funext e
      split_ifs with c
      exacts [h e c, rfl]
    refine ⟨fun w => E w + g (x (r w)) a' w + w s(x (r w), u (r w)) + E' (u (r w)) w, ?_, fun w hw => ?_, fun ν => ?_⟩
    · refine doorGrowth_seq e1 (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν => ?_) fun v hv => growth_cover hN S hv
      have h1 := (hE' (u (r ν)) (hu _)).1
      refine oneSidedNest_then (back ν (z := a') (z' := x (r ν)) ⟨rfl, miss_port haa (hx _)⟩) (oneSidedNest_then (oneSidedNest_cross ⟨hxu (r ν), inB (hx _), inB' (hu _)⟩) (h1.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl)
        (U := (Finset.Icc (i + 1) N).biUnion S) (C := fun w => w s(x (r ν), u (r ν)) + E' (u (r ν)) w) (fun v hv => Or.inr hv) fun _ _ => le_rfl) (fun v hv => Or.inr hv) fun w hw => ?_
      rw [known hw.2]; linarith
    · have h1 := total w hw
      have h2 := (hE' (u (r w)) (hu _)).2.1 w hw
      have h3 := (low i hN _ _ (hy (r w)) (hu (r w)) (hyu (r w))).trans (hw _ _ ⟨hyu (r w), inB (hy _), inB' (hu _)⟩).1
      have h4 : 0 ≤ g a (y (r w)) w := by
        rw [hg]; split_ifs
        · exact le_rfl
        · linarith [e2 w hw, d0 i hN.le]
      beta_reduce
      rw [ite_eq_left hN, s1, s2]
      linarith
    · have h1 := (hE' (u (r ν)) (hu _)).2.2 ν
      have c1 : ∀ e : Sym2 V, (∃ v ∈ S i, v ∈ e) → ∃ v ∈ (Finset.Icc i N).biUnion S, v ∈ e := fun e he => by
        obtain ⟨v, h, h'⟩ := he
        exact ⟨v, Finset.mem_biUnion.2 ⟨i, by simp [hN.le], h⟩, h'⟩
      have c2 : ∀ e : Sym2 V, (∃ v ∈ (Finset.Icc (i + 1) N).biUnion S, v ∈ e) → ∃ v ∈ (Finset.Icc i N).biUnion S, v ∈ e := fun e he => by
        obtain ⟨v, h, h'⟩ := he
        obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.1 h
        rw [Finset.mem_Icc] at hj
        exact ⟨v, Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨by omega, hj.2⟩, h⟩, h'⟩
      refine oneSidedNest_then (h1.mono (fun _ h => ⟨h.1, fun e he => h.2 e (c2 e he)⟩) subset_rfl fun _ _ => le_rfl)
        (oneSidedNest_then (U := ∅) (C := fun w => w s(u (r ν), y (r ν)) + g a (y (r ν)) w) (oneSidedNest_cross ⟨(hyu (r ν)).symm, inB' (hu _), inB (hy _)⟩) ((back' ν (miss_port haa (hy (r ν)))).mono (fun _ h => ⟨h.1, fun e he => h.2 e (c1 e he)⟩) subset_rfl fun _ _ => le_rfl)
          (by simp) fun _ _ => le_rfl) (by simp) fun w hw => ?_
      have h2 := total w hw.1
      beta_reduce
      rw [known fun e he => hw.2 e (c1 e he)] at h2 ⊢
      rw [s1, s2, Sym2.eq_swap (a := u (r ν))]
      linarith

/-- **The trips through a row, in both directions.**  `n` is the price of the cuts read from the first end, `n'` the price read from the last end. -/
theorem doorGrowth_trips {n' : ℕ → (Sym2 V → ℝ) → ℝ} (N0 : 0 < N) (sub : ∀ i ≤ N, S i ⊆ B) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (P : DoorGrowthPrice G N p q d n)
    (P' : DoorGrowthPrice G N (fun j => q (N - j)) (fun j => p (N - j)) (fun j => d (N - j)) n') (o0 : 0 ≤ o) (low : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y)) (first : p 0 = q 0) (last : p N = q N)
    (d0 : ∀ i ≤ N, 0 ≤ d i) (T : ∀ i ≤ N, DoorGrowthTrip G B lo hi (p i) (q i) (S i) (X i) (d i) ∧ DoorGrowthTrip G B lo hi (q i) (p i) (S i) (X i) (d i)) :
    DoorGrowthTrip G B lo hi (p 0) (p N) (growthNodes N S) (doorShortRow N X n) o ∧ DoorGrowthTrip G B lo hi (p N) (p 0) (growthNodes N S) (doorShortRow N (fun j => X (N - j)) n') o := by
  have e1 : Finset.Icc 0 N = Finset.range (N + 1) := by ext; simp
  have e2 : Finset.Ico 0 N = Finset.range N := by ext; simp
  constructor
  · have := doorGrowth_tail o0 sub hm P low last d0 T N 0 (by omega) (p 0) (Or.inl rfl)
    rwa [e1, e2, ite_eq_left N0] at this
  · have := doorGrowth_tail (S := fun j => S (N - j)) (X := fun j => X (N - j)) o0 (fun i _ => sub _ (Nat.sub_le _ _)) (fun i _ => (hm _ (Nat.sub_le _ _)).symm) P' (fun i hi' x y hx hy hxy => by
        rw [Sym2.eq_swap]
        rw [show N - i = N - 1 - i + 1 by omega] at hx
        rw [show N - (i + 1) = N - 1 - i by omega] at hy
        exact low (N - 1 - i) (by omega) y x hy.symm hx.symm hxy.symm) (by simpa using first.symm) (fun i _ => d0 _ (Nat.sub_le _ _)) (fun i _ => (T _ (Nat.sub_le _ _)).symm) N 0 (by omega) (p N) (Or.inr (by simp))
    rw [e1, e2, ite_eq_left N0] at this
    have nodes := firstLinks_nodes_rev N S
    unfold growthNodes at nodes ⊢
    rw [nodes] at this
    simp only [Nat.sub_self] at this
    rw [first]
    exact this

end Price

/-! ## Offline: a walk through a row -/

section Count

/-- **Counting along a row.**  `x i` is what part `i` costs more than its walk (less than `0` if it falls apart), `v i` what cut `i` costs more than its price, `b i` says that cut `i` is passed three times or more.  A part falls apart only beside such a cut; and if
the parts on both sides of a single such cut fall apart, this cut pays both. -/
theorem doorGrowth_count {x v : ℕ → ℝ} {b : ℕ → Prop} {o s : ℝ} {N : ℕ} (N0 : 0 < N) (s0 : 0 ≤ s) (so : 3 * s ≤ 4 * o) (hv : ∀ i < N, 0 ≤ v i ∧ (b i → 2 * o ≤ v i)) (hx : ∀ i ≤ N, -s ≤ x i) (h0 : 0 ≤ x 0) (hN : 0 ≤ x N)
    (hb : ∀ i, i + 1 < N → x (i + 1) < 0 → b i ∨ b (i + 1)) (hd : ∀ i, i + 2 < N → x (i + 1) < 0 → x (i + 2) < 0 → ¬ b i → b (i + 1) → ¬ b (i + 2) → 0 ≤ x (i + 1) + v (i + 1) + x (i + 2)) :
    0 ≤ ∑ i ∈ Finset.range (N + 1), x i + ∑ i ∈ Finset.range N, v i := by
  have key : ∀ n < N, (¬ b n → 0 ≤ ∑ i ∈ Finset.range (n + 1), (x i + v i)) ∧ (b n → s ≤ ∑ i ∈ Finset.range (n + 1), (x i + v i) ∨ ∃ m, n = m + 1 ∧ x n < 0 ∧ ¬ b m ∧ x n + v n ≤ ∑ i ∈ Finset.range (n + 1), (x i + v i)) := by
    intro n
    induction n with
    | zero =>
      intro h
      obtain ⟨v0, v1⟩ := hv 0 h
      simp only [zero_add, Finset.sum_range_one]
      exact ⟨fun _ => by linarith, fun c => Or.inl (by linarith [v1 c])⟩
    | succ n ih =>
      intro h
      obtain ⟨i0, i1⟩ := ih (by omega)
      obtain ⟨v0, v1⟩ := hv (n + 1) h
      obtain ⟨u0, u1⟩ := hv n (by omega)
      have x0 := hx (n + 1) h.le
      have x1 := hx n (by omega)
      rw [Finset.sum_range_succ (n := n + 1)]
      by_cases c : b n
      · have u1 := u1 c
        rcases i1 c with i1 | ⟨m, rfl, y1, y2, y3⟩
        · exact ⟨fun _ => by linarith, fun c' => Or.inl (by linarith [v1 c'])⟩
        · by_cases y : x (m + 1 + 1) < 0
          · exact ⟨fun c' => by linarith [hd m h y1 y y2 c c'], fun c' => Or.inl (by linarith [v1 c'])⟩
          · exact ⟨fun c' => by linarith, fun c' => Or.inl (by linarith [v1 c'])⟩
      · have i0 := i0 c
        by_cases y : x (n + 1) < 0
        · exact ⟨fun c' => ((hb n h y).elim c c').elim, fun _ => Or.inr ⟨n, rfl, y, c, by linarith⟩⟩
        · exact ⟨fun c' => by linarith, fun c' => Or.inl (by linarith [v1 c'])⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨k0, k1⟩ := key n (by omega)
  rw [Finset.sum_range_succ (fun i => x i) (n + 1)]
  rw [Finset.sum_add_distrib] at k0 k1
  by_cases c : b n
  · rcases k1 c with h | ⟨m, h1, h2, -, h3⟩
    · linarith
    · linarith [(hv n (by omega)).2 c, hx n (by omega)]
  · linarith [k0 c]

/-- **What the passages between two sets cost**, if every link weighs at least `o`: one link at its full weight, or two different ones. -/
theorem doorGrowth_pull {V : Type} [DecidableEq V] {A B : Finset V} {f : V → V → ℕ} {w : Sym2 V → ℝ} {o : ℝ} (h : ∀ x ∈ A, ∀ y ∈ B, f x y ≠ 0 → o ≤ w s(x, y)) {a c : V} (ha : a ∈ A) (hc : c ∈ B) (hf : f a c ≠ 0) :
    ((∑ x ∈ A, ∑ y ∈ B, f x y : ℕ) : ℝ) * o + (w s(a, c) - o) ≤ ∑ x ∈ A, ∑ y ∈ B, (f x y : ℝ) * w s(x, y) ∧
      ∀ a' ∈ A, a' ≠ a → f a' c ≠ 0 → ((∑ x ∈ A, ∑ y ∈ B, f x y : ℕ) : ℝ) * o + (w s(a, c) - o) + (w s(a', c) - o) ≤ ∑ x ∈ A, ∑ y ∈ B, (f x y : ℝ) * w s(x, y) := by
  have one : ∀ a ∈ A, ∑ x ∈ A, ∑ y ∈ B, (if x = a ∧ y = c then w s(a, c) - o else 0) = w s(a, c) - o := fun a ha => by
    rw [Finset.sum_eq_single_of_mem a ha fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx], Finset.sum_eq_single_of_mem c hc fun y _ hy => by simp [hy]]
    simp
  have big : ∀ x ∈ A, ∀ y ∈ B, 0 ≤ (f x y : ℝ) * (w s(x, y) - o) ∧ (f x y ≠ 0 → w s(x, y) - o ≤ (f x y : ℝ) * (w s(x, y) - o)) := fun x hx y hy => by
    by_cases c : f x y = 0
    · simp [c]
    · have h1 := h x hx y hy c
      have h2 : (1 : ℝ) ≤ f x y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 c
      have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h1)
      exact ⟨by linarith, fun _ => by linarith⟩
  push_cast
  simp only [Finset.sum_mul]
  refine ⟨?_, fun a' ha' hne hf' => ?_⟩
  · rw [← one a ha, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨b1, b2⟩ := big x hx y hy
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; linarith [b2 hf]
    · linarith
  · rw [← one a ha, ← one a' ha', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨b1, b2⟩ := big x hx y hy
    split_ifs with e e' e'
    · exact absurd (e'.1.symm.trans e.1) hne
    · obtain ⟨rfl, rfl⟩ := e; linarith [b2 hf]
    · obtain ⟨rfl, rfl⟩ := e'; linarith [b2 hf']
    · linarith

end Count

section Walk

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi w : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {X n : ℕ → (Sym2 V → ℝ) → ℝ} {H d h : ℕ → ℝ} {o s H' : ℝ} {k : ℕ → MissKind} {μ : Sym2 V → ℕ} {i j : ℕ}

omit [DecidableEq V] in
/-- If the ports are not joined, some set that no passage leaves holds the one and not the other, in either order. -/
theorem doorGrowth_apart [DecidableEq V] {T : Finset V} {a b : V} (hb : b ∈ T) (h : ¬ ClosedJoin T a b μ) {r r' : V} (hr : (r = a ∧ r' = b) ∨ (r = b ∧ r' = a)) : ∃ U ⊆ T, ClosedOff μ T U ∧ r ∈ U ∧ r' ∉ U := by
  unfold ClosedJoin at h; push Not at h
  obtain ⟨U, h1, h2, h3, h4⟩ := h
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨U, h1, h2, h3, h4⟩
  · exact ⟨T \ U, Finset.sdiff_subset, h2.compl, Finset.mem_sdiff.2 ⟨hb, h4⟩, fun h => (Finset.mem_sdiff.1 h).2 h3⟩

/-- **Two parts beside each other do not fall apart along the same lines**: then the one side of both would hang on nothing. -/
theorem doorGrowth_alone (R : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (hj : j + 2 < N) (J : ¬ ClosedJoin (S (j + 1)) (p (j + 1)) (q (j + 1)) μ) (J' : ¬ ClosedJoin (S (j + 2)) (p (j + 2)) (q (j + 2)) μ) {r r' u u' : V} (hr : GrowthPair p q (j + 1) r r')
    (hu : GrowthPair p q (j + 2) u u') (z1 : closedInn S μ j r' = 0) (z2 : closedOut S μ (j + 2) u' = 0) (z3 : μ s(r', u) = 0) (z4 : μ s(r, u') = 0) : False := by
  have m1 := R.mem (j + 1) (by omega)
  have m2 := R.mem (j + 2) (by omega)
  obtain ⟨U, U1, U2, U3, U4⟩ := doorGrowth_apart (r := r') (r' := r) m1.2 J (by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩])
  obtain ⟨W, W1, W2, W3, W4⟩ := doorGrowth_apart (r := u') (r' := u) m2.2 J' (by rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩])
  have none_in : ∀ x ∈ S j, μ s(x, r') = 0 := fun x hx => Finset.sum_eq_zero_iff.1 z1 x hx
  have none_out : ∀ y ∈ S (j + 2 + 1), μ s(u', y) = 0 := fun y hy => Finset.sum_eq_zero_iff.1 z2 y hy
  have port : ∀ {x}, x ∈ U → (x = p (j + 1) ∨ x = q (j + 1)) → x = r' := fun hx h => (miss_port hr h).resolve_left fun e => U4 (e ▸ hx)
  have port' : ∀ {y}, y ∈ W → (y = p (j + 2) ∨ y = q (j + 2)) → y = u' := fun hx h => (miss_port hu h).resolve_left fun e => W4 (e ▸ hx)
  have off : ClosedOff μ (growthNodes N S) (U ∪ W) := fun x hx y hy hn => by
    rw [Finset.mem_union, not_or] at hn
    obtain ⟨b, hb, hy⟩ := closed_nodes.1 hy
    by_contra c
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases lt_trichotomy b (j + 1) with t | rfl | t
      · obtain ⟨e, -, -, h⟩ := R.link t (by omega) hy (U1 hx) (by rwa [Sym2.eq_swap])
        obtain rfl : b = j := by omega
        rw [port hx h, Sym2.eq_swap] at c
        exact c (none_in y hy)
      · exact c (U2 x hx y hy hn.1)
      · obtain ⟨e, -, h, h'⟩ := R.link t hb (U1 hx) hy c
        subst e
        rcases miss_port hu h' with rfl | rfl
        · rw [port hx h] at c; exact c z3
        · exact hn.2 W3
    · rcases lt_trichotomy b (j + 2) with t | rfl | t
      · obtain ⟨e, -, h', h⟩ := R.link t (by omega) hy (W1 hx) (by rwa [Sym2.eq_swap])
        obtain rfl : b = j + 1 := by omega
        rcases miss_port hr h' with rfl | rfl
        · rw [port' hx h, Sym2.eq_swap] at c; exact c z4
        · exact hn.1 U3
      · exact c (W2 x hx y hy hn.2)
      · obtain ⟨e, -, h, -⟩ := R.link t hb (W1 hx) hy c
        subst e
        rw [port' hx h] at c
        exact c (none_out y hy)
  have ind : ∀ {x}, x ∈ U ∪ W → ∃ b, 0 < b ∧ b < N ∧ x ∈ S b := fun hx => (Finset.mem_union.1 hx).elim (fun h => ⟨j + 1, by omega, by omega, U1 h⟩) fun h => ⟨j + 2, by omega, hj, W1 h⟩
  rcases R.use.cov (U ∪ W) (Finset.union_subset (U1.trans (growth_sub (by omega) S)) (W1.trans (growth_sub hj.le S))) ⟨r', Finset.mem_union_left _ U3⟩ off with h | h
  · obtain ⟨b, b0, b1, b2⟩ := ind h
    have := R.uniq b1.le (Nat.zero_le _) b2 (R.mem 0 (Nat.zero_le _)).1; omega
  · obtain ⟨b, b0, b1, b2⟩ := ind h
    have := R.uniq b1.le le_rfl b2 (R.mem N le_rfl).1; omega

/-- **No walk through a row is below its parts and the prices of its cuts.** -/
theorem doorGrowth_walk (F : MissFrame G lo N S p q H (fun _ => o) k H') (P : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (X i) (X i) fun w => X i w - h i) (L : DoorGrowthPrice G N p q d n) (h0 : ∀ i ≤ N, 0 ≤ h i ∧ h i ≤ s) (so : 3 * s ≤ 4 * o)
    (hd : ∀ i < N, 0 ≤ d i ∧ d i ≤ o ∧ h i + h (i + 1) ≤ 2 * o + d i / 2) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (ho : Odd (closedDeg (growthNodes N S) μ (p 0))) :
    doorShortRow N X n w ≤ closedCost (growthNodes N S) μ w := by
  have o0 : 0 < o := F.pos 0 F.some
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(P i hi').memp, (P i hi').memq⟩
  have R : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨F, hm, U⟩
  obtain ⟨-, whole⟩ := R.whole (U.join_of_odd ho)
  have ok : ∀ i ≤ N, GrowthOk G (S i) lo hi w := fun i hi' => port_row_sub hi' hw
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ i, c i = closedBetween μ (S i) (S (i + 1)) := ⟨_, fun _ => rfl⟩
  have odd : ∀ i < N, Odd (c i) := fun i hi' => by rw [hc, ← Nat.not_even_iff_odd, R.parity hi', Nat.not_even_iff_odd]; exact ho
  have lk : ∀ i < N, ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) ≠ 0 → G.Adj x y ∧ (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ o ≤ w s(x, y) := fun i hi' x hx y hy hne => by
    obtain ⟨-, a, b, e⟩ := R.link (Nat.lt_succ_self i) hi' hx hy hne
    exact ⟨a, b, e, (F.low i hi' x y b e a).trans (hw x y ⟨a, growth_sub hi'.le S hx, growth_sub hi' S hy⟩).1⟩
  -- a cut
  have cut : ∀ i < N, n i w + (c i - 1) * o ≤ closedOver S μ w i := fun i hi' => by
    obtain ⟨t, ht⟩ := odd i hi'
    obtain ⟨a, ha, b, hb, h0, -⟩ := closed_pull (f := fun x y => μ s(x, y)) (n := 2 * t) (ht ▸ hc i ▸ rfl : ∑ x ∈ S i, ∑ y ∈ S (i + 1), μ s(x, y) = 2 * t + 1)
    obtain ⟨a1, a2, a3, a4⟩ := lk i hi' a ha b hb h0
    have := (doorGrowth_pull (f := fun x y => μ s(x, y)) (w := w) (o := o) (fun x hx y hy h => (lk i hi' x hx y hy h).2.2.2) ha hb h0).1
    have l := L.link i hi' w a b a2 a3 a1
    rw [show ∑ x ∈ S i, ∑ y ∈ S (i + 1), μ s(x, y) = c i from (hc i).symm] at this
    unfold closedOver
    linarith
  have many : ∀ i < N, c i ≠ 1 → 3 ≤ c i := fun i hi' h => by obtain ⟨t, ht⟩ := odd i hi'; omega
  -- the passages at the ports
  have outs : ∀ i < N, p i ≠ q i → closedOut S μ i (p i) + closedOut S μ i (q i) = c i := fun i hi' hne => by
    rw [hc, ← Finset.sum_pair hne (f := fun x => closedOut S μ i x)]
    exact Finset.sum_subset (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | hx; exacts [(hm _ hi'.le).1, Finset.mem_singleton.1 hx ▸ (hm _ hi'.le).2]) fun x hx hn => Finset.sum_eq_zero fun y hy => by
      by_contra h
      exact hn (by simpa using (lk i hi' x hx y hy h).2.1)
  have inns : ∀ i < N, p (i + 1) ≠ q (i + 1) → closedInn S μ i (p (i + 1)) + closedInn S μ i (q (i + 1)) = c i := fun i hi' hne => by
    rw [hc, ← Finset.sum_pair hne (f := fun x => closedInn S μ i x)]
    refine (Finset.sum_subset (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | hx; exacts [(hm _ hi').1, Finset.mem_singleton.1 hx ▸ (hm _ hi').2]) fun y hy hn => Finset.sum_eq_zero fun x hx => ?_).trans Finset.sum_comm
    by_contra h
    exact hn (by simpa using (lk i hi' x hx y hy h).2.2.1)
  -- a part that costs less than its walk
  have loose : ∀ i ≤ N, closedCost (S i) μ w < X i w → p i ≠ q i ∧ Even (closedDeg (S i) μ (q i)) ∧ ¬ ClosedJoin (S i) (p i) (q i) μ := fun i hi' hl => by
    have U := R.part hi'
    have ne : p i ≠ q i := fun e => by
      have U' := U
      rw [← e] at U'
      exact absurd ((P i hi').round w (ok i hi') μ U (U'.port (hm i hi').1) fun A _ _ hA => e ▸ hA) (not_le.2 hl)
    have ev : Even (closedDeg (S i) μ (p i)) := by
      by_contra h
      exact absurd ((P i hi').walk w (ok i hi') μ U (Nat.not_even_iff_odd.1 h)) (not_le.2 hl)
    exact ⟨ne, (U.ports (hm i hi').1 (hm i hi').2 ne).1 ev, fun J => absurd ((P i hi').round w (ok i hi') μ U ev J) (not_le.2 hl)⟩
  have ge : ∀ i ≤ N, -h i ≤ closedCost (S i) μ w - X i w := fun i hi' => by
    have U := R.part hi'
    by_cases e : Even (closedDeg (S i) μ (p i))
    · linarith [(P i hi').split w (ok i hi') μ U e]
    · linarith [(P i hi').walk w (ok i hi') μ U (Nat.not_even_iff_odd.1 e), (h0 i hi').1]
  have solo : ∀ i, i + 1 < N → closedCost (S (i + 1)) μ w < X (i + 1) w → ¬ ((closedInn S μ i (p (i + 1)) = 0 ∨ closedInn S μ i (q (i + 1)) = 0) ∧ (closedOut S μ (i + 1) (p (i + 1)) = 0 ∨ closedOut S μ (i + 1) (q (i + 1)) = 0)) := fun i hi' hl h => by
    obtain ⟨a, -, b⟩ := loose _ hi'.le hl
    exact whole i hi' ⟨a, h.1, h.2, b⟩
  have total := doorGrowth_count (x := fun i => closedCost (S i) μ w - X i w) (v := fun i => closedOver S μ w i - n i w) (b := fun i => c i ≠ 1) F.some ((h0 0 (Nat.zero_le _)).1.trans (h0 0 (Nat.zero_le _)).2) so (fun i hi' => ?_)
    (fun i hi' => by linarith [ge i hi', (h0 i hi').2]) (by by_contra h; exact (loose 0 (Nat.zero_le _) (by linarith)).1 F.first) (by by_contra h; exact (loose N le_rfl (by linarith)).1 F.last) (fun i hi' hl => ?_) fun i hi' hl hl' b0 b1 b2 => ?_
  · rw [R.weight w]
    simp only [Finset.sum_sub_distrib] at total
    unfold doorShortRow
    linarith
  · have h1 := cut i hi'
    have h2 : (1 : ℝ) ≤ c i := by obtain ⟨t, ht⟩ := odd i hi'; exact_mod_cast (by omega : 1 ≤ c i)
    have h3 := mul_nonneg (sub_nonneg.2 h2) o0.le
    refine ⟨by linarith, fun b => ?_⟩
    have h4 : (3 : ℝ) ≤ c i := by exact_mod_cast many i hi' b
    have h5 := mul_le_mul_of_nonneg_right h4 o0.le
    linarith
  · by_contra b
    push Not at b
    have hl : closedCost (S (i + 1)) μ w < X (i + 1) w := by linarith
    have ne := (loose _ hi'.le hl).1
    have h1 := inns i (by omega) ne
    have h2 := outs (i + 1) hi' ne
    exact solo i hi' hl ⟨by omega, by omega⟩
  · have hl : closedCost (S (i + 1)) μ w < X (i + 1) w := by linarith
    have hl' : closedCost (S (i + 2)) μ w < X (i + 2) w := by linarith
    have b0 := not_not.1 b0
    have b2 := not_not.1 b2
    have i1 : i + 1 < N := by omega
    obtain ⟨ne, e1, J⟩ := loose _ i1.le hl
    obtain ⟨ne', e2, J'⟩ := loose _ hi'.le hl'
    have a1 := inns i (by omega) ne
    have a2 := outs (i + 1) i1 ne
    have a3 := inns (i + 1) i1 ne'
    have a4 := outs (i + 2) hi' ne'
    have g1 := ge (i + 1) i1.le
    have g2 := ge (i + 2) hi'.le
    obtain ⟨d0, d1, d2⟩ := hd (i + 1) i1
    have d2 : h (i + 1) + h (i + 2) ≤ 2 * o + d (i + 1) / 2 := d2
    have c1 := cut (i + 1) i1
    by_cases five : 5 ≤ c (i + 1)
    · have h4 : (5 : ℝ) ≤ c (i + 1) := by exact_mod_cast five
      have h5 := mul_le_mul_of_nonneg_right h4 o0.le
      linarith
    have three : c (i + 1) = 3 := by
      have := many (i + 1) i1 b1
      obtain ⟨t, ht⟩ := odd (i + 1) i1
      omega
    have s1 := solo i i1 hl
    have s2 := solo (i + 1) hi' hl'
    have v1 := R.even_q i1
    have v2 := R.even_q hi'
    rw [Nat.even_iff] at e1 e2 v1 v2
    -- the four links of this cut
    have ro : ∀ x ∈ S (i + 1), closedOut S μ (i + 1) x = μ s(x, p (i + 2)) + μ s(x, q (i + 2)) := fun x hx => by
      rw [← Finset.sum_pair ne' (f := fun y => μ s(x, y))]
      exact (Finset.sum_subset (fun y hy => by rcases Finset.mem_insert.1 hy with rfl | hy; exacts [(hm _ hi'.le).1, Finset.mem_singleton.1 hy ▸ (hm _ hi'.le).2]) fun y hy hn => by
        by_contra h
        exact hn (by simpa using (lk (i + 1) i1 x hx y hy h).2.2.1)).symm
    have co : ∀ y ∈ S (i + 2), closedInn S μ (i + 1) y = μ s(p (i + 1), y) + μ s(q (i + 1), y) := fun y hy => by
      rw [← Finset.sum_pair ne (f := fun x => μ s(x, y))]
      exact (Finset.sum_subset (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | hx; exacts [(hm _ i1.le).1, Finset.mem_singleton.1 hx ▸ (hm _ i1.le).2]) fun x hx hn => by
        by_contra h
        exact hn (by simpa using (lk (i + 1) i1 x hx y hy h).2.1)).symm
    have r1 := ro _ (hm _ i1.le).1
    have r2 := ro _ (hm _ i1.le).2
    have k1 := co _ (hm _ hi'.le).1
    have k2 := co _ (hm _ hi'.le).2
    have both : ∃ u, (u = p (i + 2) ∨ u = q (i + 2)) ∧ μ s(p (i + 1), u) ≠ 0 ∧ μ s(q (i + 1), u) ≠ 0 := by
      by_contra hn
      push Not at hn
      have n1 := hn _ (Or.inl rfl)
      have n2 := hn _ (Or.inr rfl)
      rw [show i + 1 + 1 = i + 2 from rfl] at *
      by_cases z : μ s(p (i + 1), p (i + 2)) = 0
      · by_cases z' : closedInn S μ i (p (i + 1)) = 0
        · exact doorGrowth_alone R hi' J J' (r := q (i + 1)) (r' := p (i + 1)) (u := p (i + 2)) (u' := q (i + 2)) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) z' (by omega) z (by omega)
        · exact doorGrowth_alone R hi' J J' (r := p (i + 1)) (r' := q (i + 1)) (u := q (i + 2)) (u' := p (i + 2)) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) z
      · have z1 := n1 z
        by_cases z' : closedInn S μ i (p (i + 1)) = 0
        · exact doorGrowth_alone R hi' J J' (r := q (i + 1)) (r' := p (i + 1)) (u := q (i + 2)) (u' := p (i + 2)) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) z' (by omega) (by omega) z1
        · exact doorGrowth_alone R hi' J J' (r := p (i + 1)) (r' := q (i + 1)) (u := p (i + 2)) (u' := q (i + 2)) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) z1 (by omega)
    obtain ⟨u, hu, u1, u2⟩ := both
    have mu : u ∈ S (i + 1 + 1) := by rcases hu with rfl | rfl; exacts [(hm _ hi'.le).1, (hm _ hi'.le).2]
    have t := (doorGrowth_pull (f := fun x y => μ s(x, y)) (w := w) (o := o) (fun x hx y hy h => (lk _ i1 x hx y hy h).2.2.2) (hm _ i1.le).1 mu u1).2 _ (hm _ i1.le).2 (Ne.symm ne) u2
    rw [show ∑ x ∈ S (i + 1), ∑ y ∈ S (i + 1 + 1), μ s(x, y) = c (i + 1) from (hc _).symm, three] at t
    have a5 := lk _ i1 _ (hm _ i1.le).1 _ mu u1
    have a6 := lk _ i1 _ (hm _ i1.le).2 _ mu u2
    have t2 := L.two (i + 1) i1 w u hu a5.1 a6.1
    have t3 : closedOver S μ w (i + 1) = ∑ x ∈ S (i + 1), ∑ y ∈ S (i + 1 + 1), (μ s(x, y) : ℝ) * w s(x, y) := rfl
    push_cast at t
    -- `2 n + d ≤ a + b` and `2 o ≤ a + b`
    linarith [a5.2.2.2, a6.2.2.2]

end Walk

/-! ## Offline: closed tours of a row -/

section Closed

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi w : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {X n : ℕ → (Sym2 V → ℝ) → ℝ} {H d h : ℕ → ℝ} {o s H' : ℝ} {k : ℕ → MissKind} {i j : ℕ}

/-- What a part costs between two cuts: at most `h` less than a walk; nothing less if it has one port, or if one of the cuts is left out and the other one is passed twice. -/
theorem doorGrowth_pay {same cut : Prop} [Decidable same] [Decidable cut] {x h : ℝ} (h0 : 0 ≤ h) (σ σ' : ClosedCross) :
    x - h ≤ closedPay same cut x x (x - h) σ σ' ∧ (same → closedPay same cut x x (x - h) σ σ' = x) ∧ (¬ cut → (σ = .zero ∧ ∀ a b, σ' ≠ .more a b) ∨ (σ' = .zero ∧ ∀ a b, σ ≠ .more a b) → closedPay same cut x x (x - h) σ σ' = x) := by
  refine ⟨?_, fun e => ite_eq_left e, fun hc e => ?_⟩
  · unfold closedPay; split_ifs <;> linarith
  · unfold closedPay
    rcases e with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · cases σ' with
      | more a b => exact absurd rfl (e a b)
      | zero => simp [ClosedCross.head, ClosedCross.tail, ClosedCross.headSolo, ClosedCross.tailSolo, hc]
      | one a b => cases a <;> simp [ClosedCross.head, ClosedCross.tail, ClosedCross.headSolo, ClosedCross.tailSolo, hc]
      | two a b a' b' => cases a <;> cases a' <;> simp [ClosedCross.head, ClosedCross.tail, ClosedCross.headSolo, ClosedCross.tailSolo, hc]
    · cases σ with
      | more a b => exact absurd rfl (e a b)
      | zero => simp [ClosedCross.head, ClosedCross.tail, ClosedCross.headSolo, ClosedCross.tailSolo, hc]
      | one a b => cases b <;> simp [ClosedCross.head, ClosedCross.tail, ClosedCross.headSolo, ClosedCross.tailSolo, hc]
      | two a b a' b' => cases b <;> cases b' <;> simp [ClosedCross.head, ClosedCross.tail, ClosedCross.headSolo, ClosedCross.tailSolo, hc]

/-- **What two closed tours in a row of `N` cuts save at most**: one link of weight `t` if the row is one link; else `9/5 o`. -/
noncomputable def doorGrowthDrop (N : ℕ) (o : ℝ) : ℝ := if N = 1 then 2 * fullCutsBand * o else 9 / 5 * o

/-- **The savings of the parts, counted part by part.**  Part `i` saves at most `e i` when it falls into two closed tours, and two closed tours in the whole row save at most `E`.
`join`: the second passages of the `N` cuts pay for all inner parts.  `split`: if cut `j` is left out, which saves one link, then the other cuts pay for the parts that are not beside it. -/
structure DoorGrowthSaves (N : ℕ) (o : ℝ) (e : ℕ → ℝ) (E : ℝ) : Prop where
  pos : 0 ≤ E
  cap : E ≤ 2 * fullCutsBand * o
  long : N ≠ 1 → E ≤ 9 / 5 * o
  join : ∑ i ∈ Finset.range N, (if 0 < i then e i else 0) ≤ N * o
  split : ∀ j < N, ∑ i ∈ Finset.range N, (if 0 < i ∧ i ≠ j ∧ i ≠ j + 1 then e i else 0) + 2 * fullCutsBand * o ≤ (N - 1) * o + E

theorem doorGrowth_sum_rev (N : ℕ) (f : ℕ → ℝ) : ∑ i ∈ Finset.range N, (if 0 < i then f (N - i) else 0) = ∑ i ∈ Finset.range N, (if 0 < i then f i else 0) := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', ← Finset.sum_range_reflect (fun i => if 0 < i + 1 then f (i + 1) else 0) n]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [ite_eq_left (Nat.succ_pos _), ite_eq_left (Nat.succ_pos _)]
    congr 1; omega

/-- The savings read from the other end. -/
theorem DoorGrowthSaves.rev {e : ℕ → ℝ} {E : ℝ} (h : DoorGrowthSaves N o e E) : DoorGrowthSaves N o (fun i => e (N - i)) E := by
  refine ⟨h.pos, h.cap, h.long, (doorGrowth_sum_rev N e).le.trans h.join, fun j hj => le_trans (add_le_add_left (le_of_eq ?_) _) (h.split (N - 1 - j) (by omega))⟩
  have a := doorGrowth_sum_rev N fun i => if i ≠ N - 1 - j ∧ i ≠ N - 1 - j + 1 then e i else 0
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (a.trans (Finset.sum_congr rfl fun i _ => ?_))
  · have := Finset.mem_range.1 hi
    by_cases i0 : 0 < i
    · rw [ite_eq_left i0]
      exact if_congr ⟨fun c => ⟨by omega, by omega⟩, fun c => ⟨i0, by omega, by omega⟩⟩ rfl rfl
    · rw [ite_eq_right i0, ite_eq_right fun c => i0 c.1]
  · by_cases i0 : 0 < i
    · rw [ite_eq_left i0]
      exact if_congr ⟨fun c => ⟨i0, c⟩, fun c => c.2⟩ rfl rfl
    · rw [ite_eq_right i0, ite_eq_right fun c => i0 c.1]

theorem DoorGrowthSaves.mono {e e' : ℕ → ℝ} {E : ℝ} (h : DoorGrowthSaves N o e E) (he : ∀ i, 0 < i → i < N → e' i ≤ e i) : DoorGrowthSaves N o e' E := by
  refine ⟨h.pos, h.cap, h.long, (Finset.sum_le_sum fun i hi => ?_).trans h.join, fun j hj => le_trans (add_le_add_left (Finset.sum_le_sum fun i hi => ?_) _) (h.split j hj)⟩
  all_goals
    have := Finset.mem_range.1 hi
    split_ifs with c
  exacts [he i c this, le_rfl, he i c.1 this, le_rfl]

/-- **If all parts save the same `s`**: `(N - 1) s ≤ N o`, and `(N - 2) s + 2 (1 + 10^-10) o ≤ (N + 4/5) o` for `N ≥ 2`. -/
theorem doorGrowth_saves (o0 : 0 < o) (N0 : 0 < N) (fit : ((N : ℝ) - 1) * s ≤ N * o) (fit' : N ≠ 1 → ((N : ℝ) - 2) * s + 2 * fullCutsBand * o ≤ (N + 4 / 5) * o) (s0 : 0 ≤ s) :
    DoorGrowthSaves N o (fun _ => s) (doorGrowthDrop N o) := by
  have t1 := (doorWalks_band o0).2
  have t0 := (doorWalks_band o0).1
  have one : ∀ c < N, ∑ i ∈ Finset.range N, (if i = c then s else 0) = s := fun c hc => by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hc)]
  have all : ∑ _i ∈ Finset.range N, s = N * s := by simp
  refine ⟨by unfold doorGrowthDrop; split_ifs <;> linarith, by unfold doorGrowthDrop; split_ifs <;> linarith, fun h => by unfold doorGrowthDrop; rw [ite_eq_right h], ?_, fun j hj => ?_⟩
  · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => (show (if 0 < i then s else 0) ≤ s - (if i = 0 then s else 0) by split_ifs <;> first | omega | linarith)
    rw [Finset.sum_sub_distrib, all, one 0 N0] at this
    linarith
  · by_cases N1 : N = 1
    · subst N1
      obtain rfl : j = 0 := by omega
      simp [doorGrowthDrop]
    · obtain ⟨c, c0, cN, hc⟩ : ∃ c, 0 < c ∧ c < N ∧ (c = j ∨ c = j + 1) := by
        rcases Nat.eq_zero_or_pos j with e | e
        exacts [⟨1, by omega, by omega, by omega⟩, ⟨j, e, hj, Or.inl rfl⟩]
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => (show (if 0 < i ∧ i ≠ j ∧ i ≠ j + 1 then s else 0) ≤ s - (if i = 0 then s else 0) - (if i = c then s else 0) by split_ifs <;> first | omega | linarith)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, all, one 0 N0, one c cN] at this
      have := fit' N1
      unfold doorGrowthDrop
      rw [ite_eq_right N1]
      linarith

/-- **No closed tour of a row is below its parts and its least links, and two closed tours save at most `E`**, if the savings `e i` of the inner parts fit (`DoorGrowthSaves`).  Each cut is passed twice, so a closed tour has `N` extra passages for the inner parts
that fall apart; and a part beside the cut that is left out does not fall apart, or its other cut is passed four times. -/
theorem doorGrowth_closed_of (F : MissFrame G lo N S p q H (fun _ => o) k H') (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (X i) (X i) fun w => X i w - h i) (L : DoorGrowthPrice G N p q d n) (h0 : ∀ i ≤ N, 0 ≤ h i ∧ h i ≤ 2 * o) {e : ℕ → ℝ} {E : ℝ} (hs : ∀ i, 0 < i → i < N → h i ≤ e i) (sav : DoorGrowthSaves N o e E)
    (hw : GrowthOk G (growthNodes N S) lo hi w) {μ : Sym2 V → ℕ} (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (he : Even (closedDeg (growthNodes N S) μ (p 0))) :
    (ClosedJoin (growthNodes N S) (p 0) (p N) μ → doorShortRow N X n w ≤ closedCost (growthNodes N S) μ w) ∧ doorShortRow N X n w - E ≤ closedCost (growthNodes N S) μ w := by
  have o0 : 0 < o := F.pos 0 F.some
  have t1 := (doorWalks_band o0).2
  have t0 := (doorWalks_band o0).1
  have N0 := F.some
  obtain ⟨m, Lm⟩ := doorShort_least fun i hi' => oneSidedNest_some (F.cut i hi')
  have mem : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun hi' hx => growth_sub hi' S (by rcases hx with rfl | rfl; exacts [(P _ hi').memp, (P _ hi').memq])
  have num : ∀ i < N, o ≤ m i w ∧ m i w ≤ 2 * fullCutsBand * o ∧ n i w ≤ m i w := fun i hi' => by
    obtain ⟨⟨x, y, hx, hy, hxy, e⟩, -⟩ := Lm i hi' w
    have := hw x y ⟨hxy, mem hi'.le hx, mem hi' hy⟩
    rw [e]
    exact ⟨(F.low i hi' x y hx hy hxy).trans this.1, this.2.trans (high i hi' x y hx hy hxy), L.link i hi' w x y hx hy hxy⟩
  have F' : MissFrame G w N S p q H (fun i => m i w) k (4 * o) := ⟨F.some, F.first, F.last, fun i hi' => o0.trans_le (num i hi').1, F.cut, fun i hi' => (Lm i hi' w).2, F.apart, F.only,
    fun i hi' => ⟨(F.heavy i hi').1.trans (num i hi').1, (F.heavy i hi').2.trans (num i hi').1⟩, fun i hi' => by linarith [(num i hi').2.1]⟩
  have R := closed_row (lo := w) (hi := w) (X := fun i _ => X i w) (C := fun i _ => X i w) (D := fun i _ => X i w - h i) F' fun i hi' => doorBoth_part (P i hi') (port_row_sub hi' hw) fun _ _ _ _ => ⟨Iff.rfl, rfl⟩
  have ok : GrowthOk G (growthNodes N S) w w w := fun _ _ _ => ⟨le_rfl, le_rfl⟩
  have cutge : ∀ i < N, m i w ≤ missCut G p q (4 * o) (fun i => m i w) i w := fun i hi' => doorAlone_cut_ge (o := m i w) (by linarith [(num i hi').2.1]) (by linarith [(num i hi').1]) (Lm i hi' w).2
  have sn : ∑ i ∈ Finset.range N, n i w ≤ ∑ i ∈ Finset.range N, m i w := Finset.sum_le_sum fun i hi' => (num i (Finset.mem_range.1 hi')).2.2
  have sm : (N : ℝ) * o ≤ ∑ i ∈ Finset.range N, m i w := by
    have := Finset.card_nsmul_le_sum (Finset.range N) (fun i => m i w) o fun i hi' => (num i (Finset.mem_range.1 hi')).1
    rwa [Finset.card_range, nsmul_eq_mul] at this
  have join := sav.join
  -- all states: cut `j` may be left out, the row may fall apart at part `l`
  have even : ∀ j ≤ N, ∀ l, (j < N → l = 0) → doorShortRow N X n w - (if j < N then E else 0) ≤ closedRow G N p q (4 * o) (fun i => m i w) (fun i _ => X i w) (fun i _ => X i w) (fun i _ => X i w - h i) false j l w := fun j hj l hl => by
    unfold closedRow
    obtain ⟨c, hc, e'⟩ := closed_least_eq (b := false) (P := fun i => closedPay (p i = q i) (i = l) (X i w) (X i w) (X i w - h i)) (K := fun i => closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) i w) w i) (N := N)
    have hc := fun i => closed_mem.1 (hc i)
    rw [e', (doorGrowth_pay (h0 N le_rfl).1 (c N) .zero).2.1 F.last]
    unfold closedSum doorShortRow
    rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun i => X i w)]
    -- each cut and each part
    have K : ∀ i < N, 0 ≤ closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) i w) w i (c (i + 1)) ∧ (i ≠ j → 2 * m i w ≤ closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) i w) w i (c (i + 1))) := fun i hi' =>
      doorShort_cut_even (hc (i + 1)) (by linarith [(num i hi').1]) (cutge i hi') (Lm i hi' w).2
    have Q : ∀ i < N, X i w - (if 0 < i then e i else 0) ≤ closedPay (p i = q i) (i = l) (X i w) (X i w) (X i w - h i) (c i) (c (i + 1)) := fun i hi' => by
      obtain ⟨a, b, -⟩ := doorGrowth_pay (same := p i = q i) (cut := i = l) (x := X i w) (h0 i hi'.le).1 (c i) (c (i + 1))
      split_ifs with i0
      · linarith [hs i i0 hi']
      · obtain rfl : i = 0 := by omega
        rw [b F.first, sub_zero]
    have q1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => Q i (Finset.mem_range.1 hi')
    rw [Finset.sum_sub_distrib] at q1
    by_cases hjN : j < N
    · obtain rfl := hl hjN
      rw [ite_eq_left hjN]
      have E0 := sav.pos
      by_cases zj : c (j + 1) = .zero
      · -- a part beside cut `j` does not fall apart, or its other cut is passed four times
        have side : ∀ a b, 0 < a → a < N → b < N → b ≠ j → ((a = j ∧ a = b + 1) ∨ (a = j + 1 ∧ a = b)) → ∃ t, 0 ≤ t ∧ X a w - t ≤ closedPay (p a = q a) (a = 0) (X a w) (X a w) (X a w - h a) (c a) (c (a + 1)) ∧
            2 * m b w + t ≤ closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) b w) w b (c (b + 1)) := fun a b a0 aN bN bj ab => by
          by_cases more : ∃ u v, c (b + 1) = .more u v
          · obtain ⟨u, v, e⟩ := more
            refine ⟨h a, (h0 a aN.le).1, (doorGrowth_pay (h0 a aN.le).1 _ _).1, ?_⟩
            rw [e]; simp only [closedCut, Bool.false_eq_true, ite_false]; linarith [cutge b bN, (num b bN).1, (h0 a aN.le).2]
          · push Not at more
            refine ⟨0, le_rfl, ?_, by linarith [(K b bN).2 bj]⟩
            rw [(doorGrowth_pay (same := p a = q a) (cut := a = 0) (x := X a w) (h0 a aN.le).1 (c a) (c (a + 1))).2.2 a0.ne' (by
              rcases ab with ⟨e, e'⟩ | ⟨e, e'⟩
              · right; exact ⟨by rw [e]; exact zj, fun u v => by rw [e']; exact more u v⟩
              · left; exact ⟨by rw [e]; exact zj, fun u v => by rw [e']; exact more u v⟩), sub_zero]
        obtain ⟨t, t0', ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ (j = 0 → t = 0) ∧ (0 < j → X j w - t ≤ closedPay (p j = q j) (j = 0) (X j w) (X j w) (X j w - h j) (c j) (c (j + 1)) ∧
            2 * m (j - 1) w + t ≤ closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) (j - 1) w) w (j - 1) (c (j - 1 + 1))) := by
          by_cases j0 : 0 < j
          · obtain ⟨t, a, b⟩ := side j (j - 1) j0 hjN (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩)
            exact ⟨t, a, fun h => absurd h j0.ne', fun _ => b⟩
          · exact ⟨0, le_rfl, fun _ => rfl, fun h => absurd h j0⟩
        obtain ⟨u, u0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ (j + 1 < N → X (j + 1) w - u ≤ closedPay (p (j + 1) = q (j + 1)) (j + 1 = 0) (X (j + 1) w) (X (j + 1) w) (X (j + 1) w - h (j + 1)) (c (j + 1)) (c (j + 1 + 1)) ∧
            2 * m (j + 1) w + u ≤ closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) (j + 1) w) w (j + 1) (c (j + 1 + 1))) := by
          by_cases j1 : j + 1 < N
          · obtain ⟨t, a, b⟩ := side (j + 1) (j + 1) (Nat.succ_pos j) j1 j1 (by omega) (Or.inr ⟨rfl, rfl⟩)
            exact ⟨t, a, fun _ => b⟩
          · exact ⟨0, le_rfl, fun h => absurd h j1⟩
        have q2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (show X i w - (if 0 < i ∧ i ≠ j ∧ i ≠ j + 1 then e i else 0) - (if i = j then t else 0) - (if i = j + 1 then u else 0) ≤ closedPay (p i = q i) (i = 0) (X i w) (X i w) (X i w - h i) (c i) (c (i + 1)) by
          have iN := Finset.mem_range.1 hi'
          by_cases e1 : i = j
          · subst e1
            rw [ite_eq_right (fun h => h.2.1 rfl), ite_eq_left rfl, ite_eq_right (by omega)]
            rcases Nat.eq_zero_or_pos i with i0 | i0
            · have := Q i iN
              rw [ite_eq_right (by omega)] at this
              linarith [ht0 i0]
            · linarith [(ht i0).1]
          · by_cases e2 : i = j + 1
            · subst e2
              rw [ite_eq_right (fun h => h.2.2 rfl), ite_eq_right e1, ite_eq_left rfl]
              linarith [(hu iN).1]
            · have := Q i iN
              rw [ite_eq_right e1, ite_eq_right e2]
              by_cases i0 : 0 < i
              · rw [ite_eq_left i0] at this; rw [ite_eq_left ⟨i0, e1, e2⟩]; linarith
              · rw [ite_eq_right i0] at this; rw [ite_eq_right fun h => i0 h.1]; linarith)
        have k2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (show 2 * m i w - (if i = j then 2 * m j w else 0) + (if i = j - 1 then t else 0) + (if i = j + 1 then u else 0) ≤ closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) i w) w i (c (i + 1)) by
          have iN := Finset.mem_range.1 hi'
          by_cases e1 : i = j
          · subst e1
            rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ i = i + 1)]
            have : (if i = i - 1 then t else 0) = 0 := by
              split_ifs with c0
              exacts [ht0 (by omega), rfl]
            linarith [(K i iN).1]
          · have := (K i iN).2 e1
            rw [ite_eq_right e1]
            by_cases e2 : i = j + 1
            · subst e2
              rw [ite_eq_right (by omega), ite_eq_left rfl]; linarith [(hu iN).2]
            · rw [ite_eq_right e2]
              by_cases e3 : i = j - 1
              · subst e3; rw [ite_eq_left rfl]; linarith [(ht (by omega)).2]
              · rw [ite_eq_right e3]; linarith)
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hjN)] at q2
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hjN), ite_eq_left (Finset.mem_range.2 (by omega : j - 1 < N))] at k2
        -- all other cuts weigh at least `o`
        have rest : ((N : ℝ) - 1) * o ≤ ∑ i ∈ Finset.range N, m i w - m j w := by
          rw [← Finset.sum_erase_eq_sub (Finset.mem_range.2 hjN)]
          have := Finset.card_nsmul_le_sum ((Finset.range N).erase j) (fun i => m i w) o fun i hi' => (num i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi'))).1
          rwa [Finset.card_erase_of_mem (Finset.mem_range.2 hjN), Finset.card_range, nsmul_eq_mul, Nat.cast_sub N0, Nat.cast_one] at this
        have fit := sav.split j hjN
        have mj := num j hjN
        linarith
      · -- cut `j` is passed as well
        have kk := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (show 2 * m i w ≤ closedCut G p q false j (missCut G p q (4 * o) (fun i => m i w) i w) w i (c (i + 1)) by
          by_cases e : i = j
          · subst e
            have h1 := hc (i + 1)
            have h2 := (num i hjN).1
            have h3 := cutge i hjN
            cases hσ : c (i + 1) with
            | zero => exact absurd hσ zj
            | one a b => rw [hσ] at h1; simp [ClosedCross.fits] at h1
            | two a b a' b' =>
              have l1 := doorShort_link (x := a) (y := b) (by linarith) h3 (Lm i hjN w).2
              have l2 := doorShort_link (x := a') (y := b') (by linarith) h3 (Lm i hjN w).2
              simp only [closedCut]; linarith
            | more a b => simp only [closedCut]; simp; linarith
          · exact (K i (Finset.mem_range.1 hi')).2 e)
        rw [← Finset.mul_sum] at kk
        linarith
    · rw [ite_eq_right hjN]
      have k2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (K i (Finset.mem_range.1 hi')).2 (by have := Finset.mem_range.1 hi'; omega)
      rw [← Finset.mul_sum] at k2
      linarith
  have drop := sav.pos
  refine ⟨fun J => ?_, le_trans ?_ (R.split w ok μ U he)⟩
  · have := even N le_rfl 0 fun _ => rfl
    rw [ite_eq_right (lt_irrefl N), sub_zero] at this
    exact this.trans (R.round w ok μ U he J)
  · have le : ∀ j ≤ N, ∀ l, (j < N → l = 0) → doorShortRow N X n w - E ≤ closedRow G N p q (4 * o) (fun i => m i w) (fun i _ => X i w) (fun i _ => X i w) (fun i _ => X i w - h i) false j l w := fun j hj l hl => le_trans (by split_ifs <;> linarith) (even j hj l hl)
    exact le_min (Finset.le_inf' _ _ fun j hj => le j (by have := Finset.mem_range.1 hj; omega) 0 fun _ => rfl) (Finset.le_inf' _ _ fun l _ => le N le_rfl l fun h => absurd h (lt_irrefl _))

/-- **`doorGrowth_closed_of` if all parts save at most the same `s`**, with `(N - 1) s ≤ N o`, and `(N - 2) s + 2 (1 + 10^-10) o ≤ (N + 4/5) o` for `N ≥ 2`. -/
theorem doorGrowth_closed (F : MissFrame G lo N S p q H (fun _ => o) k H') (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (X i) (X i) fun w => X i w - h i) (L : DoorGrowthPrice G N p q d n) (h0 : ∀ i ≤ N, 0 ≤ h i ∧ h i ≤ s) (so : s ≤ 6 / 5 * o) (fit : ((N : ℝ) - 1) * s ≤ N * o) (fit' : N ≠ 1 → ((N : ℝ) - 2) * s + 2 * fullCutsBand * o ≤ (N + 4 / 5) * o)
    (hw : GrowthOk G (growthNodes N S) lo hi w) {μ : Sym2 V → ℕ} (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (he : Even (closedDeg (growthNodes N S) μ (p 0))) :
    (ClosedJoin (growthNodes N S) (p 0) (p N) μ → doorShortRow N X n w ≤ closedCost (growthNodes N S) μ w) ∧ doorShortRow N X n w - doorGrowthDrop N o ≤ closedCost (growthNodes N S) μ w :=
  have o0 : 0 < o := F.pos 0 F.some
  doorGrowth_closed_of F high P L (fun i hi' => ⟨(h0 i hi').1, by linarith [(h0 i hi').2]⟩) (fun i _ hi' => (h0 i hi'.le).2) (doorGrowth_saves o0 F.some fit fit' ((h0 0 (Nat.zero_le _)).1.trans (h0 0 (Nat.zero_le _)).2)) hw U he

end Closed

/-! ## Parts at any growth from `9/5` on -/

section Parts

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {d h H τ : ℝ} {X : (Sym2 V → ℝ) → ℝ} {Ord : ℕ → (ℕ → MissKind) → Prop}

/-- **A part with a price `X`**: no walk from port to port and no closed tour costs less than `X`, two closed tours save at most `h`; and out and back the robot pays at most `2 X`, in both directions.  The way out alone costs at most `2 X - d`.  `X` lies in `[τ, 3 τ]`. -/
structure DoorGrowthPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (d h : ℝ) (X : (Sym2 V → ℝ) → ℝ) (τ : ℝ) : Prop where
  pos : 0 ≤ d
  drop : 0 ≤ h ∧ h ≤ 2 * fullCutsBand * d
  off : ClosedPart G lo hi S p q X X fun w => X w - h
  go : ∀ B, S ⊆ B → DoorGrowthTrip G B lo hi p q S X d
  back : ∀ B, S ⊆ B → DoorGrowthTrip G B lo hi q p S X d
  base : 0 ≤ τ
  num : ∀ w, GrowthOk G S lo hi w → τ ≤ X w ∧ X w ≤ 3 * τ

/-- The offline bounds read from the other end. -/
theorem doorGrowth_swap {X C D : (Sym2 V → ℝ) → ℝ} (P : ClosedPart G lo hi S p q X C D) : ClosedPart G lo hi S q p X C D := by
  have ev : ∀ {μ}, ClosedUse G S q p μ → (Even (closedDeg S μ p) ↔ Even (closedDeg S μ q)) := fun U => oneSidedNest_ports (oneSidedNest_use_swap U) P.memp P.memq
  exact ⟨P.memq, P.memp, fun w hw μ U h => P.walk w hw μ (oneSidedNest_use_swap U) (by rw [← Nat.not_even_iff_odd] at h ⊢; exact fun e => h ((ev U).1 e)),
    fun w hw μ U h J => P.round w hw μ (oneSidedNest_use_swap U) ((ev U).2 h) (oneSidedNest_join_swap J P.memq), fun w hw μ U h => P.split w hw μ (oneSidedNest_use_swap U) ((ev U).2 h)⟩

omit [DecidableEq V] in
/-- The larger of two offline bounds is one. -/
theorem doorGrowth_max [DecidableEq V] {X Y : (Sym2 V → ℝ) → ℝ} (P : ClosedPart G lo hi S p q X X fun w => X w - h) (Q : ClosedPart G lo hi S p q Y Y fun w => Y w - h) :
    ClosedPart G lo hi S p q (fun w => max (X w) (Y w)) (fun w => max (X w) (Y w)) fun w => max (X w) (Y w) - h :=
  ⟨P.memp, P.memq, fun w hw μ U e => max_le (P.walk w hw μ U e) (Q.walk w hw μ U e), fun w hw μ U e J => max_le (P.round w hw μ U e J) (Q.round w hw μ U e J), fun w hw μ U e => by
    have a := P.split w hw μ U e
    have b := Q.split w hw μ U e
    rcases max_choice (X w) (Y w) with c | c <;> rw [c] <;> assumption⟩

theorem DoorGrowthPart.flip (P : DoorGrowthPart G lo hi S p q d h X τ) : DoorGrowthPart G lo hi S q p d h X τ := ⟨P.pos, P.drop, doorGrowth_swap P.off, P.back, P.go, P.base, P.num⟩

omit [DecidableEq V] in
theorem doorGrowth_node [DecidableEq V] (v : V) : DoorGrowthPart G lo hi {v} v v 0 0 (fun _ => 0) 0 := by
  have t : ∀ B, {v} ⊆ B → DoorGrowthTrip G B lo hi v v {v} (fun _ => 0) 0 := fun B hB => doorGrowth_trip_node (hB (Finset.mem_singleton_self v))
  exact ⟨le_rfl, ⟨le_rfl, by simp⟩, by simpa using closed_node (G := G) (lo := lo) (hi := hi) v, t, t, le_rfl, fun _ _ => by simp⟩

/-- **The length of a row fits what its parts can save** (`s`), for `N` cuts of weight `o`. -/
def DoorGrowthFits (N : ℕ) (s o : ℝ) : Prop := s ≤ 6 / 5 * o ∧ ((N : ℝ) - 1) * s ≤ N * o ∧ (N ≠ 1 → ((N : ℝ) - 2) * s + 2 * fullCutsBand * o ≤ (N + 4 / 5) * o)

/-- **At growth `9/5` rows with at most `9` cuts fit.** -/
theorem doorGrowth_fits_nine {N : ℕ} {o : ℝ} (o0 : 0 < o) (N0 : 0 < N) (hN : N ≤ 9) : DoorGrowthFits N (10 / 9 * fullCutsBand * o) o := by
  unfold DoorGrowthFits fullCutsBand
  refine ⟨by linarith, ?_, fun h => ?_⟩ <;> interval_cases N <;> first | exact absurd rfl h | (push_cast; linarith)

/-- **If the parts save no more than a cut weighs, rows of every length fit**: so it is at growth `2 (1 + 10^-10)`. -/
theorem doorGrowth_fits_all {N : ℕ} {s o : ℝ} (o0 : 0 < o) (N0 : 0 < N) (h : s ≤ o) : DoorGrowthFits N s o := by
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  refine ⟨by linarith, ?_, fun hN => ?_⟩
  · have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 n1); linarith
  · have n2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 n2)
    linarith [(doorWalks_band o0).2]

variable {N : ℕ} {T : ℕ → Finset V} {a b : ℕ → V} {D E Hs t : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o s H' : ℝ} {k : ℕ → MissKind}

/-- The offline bounds of a row, with the prices read from the first end; the savings are counted part by part. -/
theorem doorGrowth_off_of {n : ℕ → (Sym2 V → ℝ) → ℝ} {e : ℕ → ℝ} {E' : ℝ} (F : MissFrame G lo N T a b Hs (fun _ => o) k H') (high : ∀ i < N, ∀ x y, (x = a i ∨ x = b i) → (y = a (i + 1) ∨ y = b (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, ClosedPart G lo hi (T i) (a i) (b i) (Y i) (Y i) fun w => Y i w - E i) (L : DoorGrowthPrice G N a b D n) (h0 : ∀ i ≤ N, 0 ≤ E i ∧ E i ≤ 6 / 5 * o) (hs : ∀ i, 0 < i → i < N → E i ≤ e i) (sav : DoorGrowthSaves N o e E')
    (hd : ∀ i < N, 0 ≤ D i ∧ D i ≤ o ∧ E i + E (i + 1) ≤ 2 * o + D i / 2) : ClosedPart G lo hi (growthNodes N T) (a 0) (a N) (doorShortRow N Y n) (doorShortRow N Y n) fun w => doorShortRow N Y n w - E' := by
  have o0 : 0 < o := F.pos 0 F.some
  have cl := fun w hw μ U e => doorGrowth_closed_of (w := w) F high P L (fun i hi' => ⟨(h0 i hi').1, by linarith [(h0 i hi').2]⟩) hs sav hw (μ := μ) U e
  exact ⟨growth_sub (Nat.zero_le _) T (P 0 (Nat.zero_le _)).memp, growth_sub le_rfl T (P N le_rfl).memp, fun w hw μ U e => doorGrowth_walk F P L h0 (by linarith) hd hw U e, fun w hw μ U e J => (cl w hw μ U e).1 J, fun w hw μ U e => (cl w hw μ U e).2⟩

/-- `DoorGrowthFits` as savings. -/
theorem DoorGrowthFits.saves (h : DoorGrowthFits N s o) (o0 : 0 < o) (N0 : 0 < N) (s0 : 0 ≤ s) : DoorGrowthSaves N o (fun _ => s) (doorGrowthDrop N o) := doorGrowth_saves o0 N0 h.2.1 h.2.2 s0

/-- `doorGrowth_off_of` if all parts save at most the same `s`. -/
theorem doorGrowth_off {n : ℕ → (Sym2 V → ℝ) → ℝ} (F : MissFrame G lo N T a b Hs (fun _ => o) k H') (high : ∀ i < N, ∀ x y, (x = a i ∨ x = b i) → (y = a (i + 1) ∨ y = b (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, ClosedPart G lo hi (T i) (a i) (b i) (Y i) (Y i) fun w => Y i w - E i) (L : DoorGrowthPrice G N a b D n) (h0 : ∀ i ≤ N, 0 ≤ E i ∧ E i ≤ s) (fit : DoorGrowthFits N s o)
    (hd : ∀ i < N, 0 ≤ D i ∧ D i ≤ o ∧ E i + E (i + 1) ≤ 2 * o + D i / 2) : ClosedPart G lo hi (growthNodes N T) (a 0) (a N) (doorShortRow N Y n) (doorShortRow N Y n) fun w => doorShortRow N Y n w - doorGrowthDrop N o :=
  doorGrowth_off_of F high P L (fun i hi' => ⟨(h0 i hi').1, (h0 i hi').2.trans fit.1⟩) (fun i _ hi' => (h0 i hi'.le).2) (fit.saves (F.pos 0 F.some) F.some ((h0 0 (Nat.zero_le _)).1.trans (h0 0 (Nat.zero_le _)).2)) hd

/-- **A row of parts is a part**, at growth `9/5`: its price is the larger one of the prices read from its two ends.  The savings of the parts are counted part by part. -/
theorem doorGrowth_row_of {e : ℕ → ℝ} {E' : ℝ} (F : MissFrame G lo N T a b Hs (fun _ => o) k H') (high : ∀ i < N, ∀ x y, (x = a i ∨ x = b i) → (y = a (i + 1) ∨ y = b (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorGrowthPart G lo hi (T i) (a i) (b i) (D i) (E i) (Y i) (t i)) (grow : ∀ i ≤ N, 9 / 5 * D i ≤ o) (hs : ∀ i, 0 < i → i < N → E i ≤ e i) (sav : DoorGrowthSaves N o e E') :
    ∃ X τ, DoorGrowthPart G lo hi (growthNodes N T) (a 0) (a N) o E' X τ := by
  have o0 : 0 < o := F.pos 0 F.some
  have t1 := (doorWalks_band o0)
  have N0 := F.some
  have hm : ∀ i ≤ N, a i ∈ T i ∧ b i ∈ T i := fun i hi' => ⟨(P i hi').off.memp, (P i hi').off.memq⟩
  have some := fun i hi' => oneSidedNest_some (F.cut i hi')
  have F' := doorRuns_frame_rev F
  obtain ⟨n, L⟩ := doorGrowth_price some D
  obtain ⟨n', L'⟩ := doorGrowth_price (fun i hi' => oneSidedNest_some (F'.cut i hi')) fun j => D (N - j)
  have save : ∀ i ≤ N, 0 ≤ D i ∧ D i ≤ o ∧ ∀ j ≤ N, E i + E j ≤ 2 * o + D i / 2 := fun i hi' => ⟨(P i hi').pos, by linarith [grow i hi', (P i hi').pos], fun j hj => by
    have h1 := (P i hi').drop.2
    have h2 := (P j hj).drop.2
    have g1 := grow i hi'
    have g2 := grow j hj
    unfold fullCutsBand at h1 h2
    linarith⟩
  have h0 : ∀ i ≤ N, 0 ≤ E i ∧ E i ≤ 6 / 5 * o := fun i hi' => ⟨(P i hi').drop.1, by
    have h1 := (P i hi').drop.2
    have h2 := grow i hi'
    unfold fullCutsBand at h1
    linarith⟩
  have A := doorGrowth_off_of F high (fun i hi' => (P i hi').off) L h0 hs sav fun i hi' => ⟨(save i hi'.le).1, (save i hi'.le).2.1, (save i hi'.le).2.2 _ hi'⟩
  have high' : ∀ i < N, ∀ x y, (x = b (N - i) ∨ x = a (N - i)) → (y = b (N - (i + 1)) ∨ y = a (N - (i + 1))) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o := fun i hi' x y hx hy hxy => by
    rw [Sym2.eq_swap]
    rw [show N - i = N - 1 - i + 1 by omega] at hx
    rw [show N - (i + 1) = N - 1 - i by omega] at hy
    exact high (N - 1 - i) (by omega) y x hy.symm hx.symm hxy.symm
  have A' := doorGrowth_off_of (Y := fun j => Y (N - j)) (E := fun j => E (N - j)) F' high' (fun i _ => doorGrowth_swap (P _ (Nat.sub_le _ _)).off) L' (fun i _ => h0 _ (Nat.sub_le _ _)) (fun i i0 i1 => hs _ (by omega) (by omega)) sav.rev
    fun i _ => ⟨(save _ (Nat.sub_le _ _)).1, (save _ (Nat.sub_le _ _)).2.1, (save _ (Nat.sub_le _ _)).2.2 _ (Nat.sub_le _ _)⟩
  rw [firstLinks_nodes_rev] at A'
  simp only [Nat.sub_self, Nat.sub_zero] at A'
  rw [← F.first, ← F.last] at A'
  have trips := fun B (hB : growthNodes N T ⊆ B) => doorGrowth_trips (B := B) (X := Y) (o := o) N0 (fun i hi' => (growth_sub hi' T).trans hB) hm L L' o0.le F.low F.first F.last (fun i hi' => (P i hi').pos)
    fun i hi' => ⟨(P i hi').go B ((growth_sub hi' T).trans hB), (P i hi').back B ((growth_sub hi' T).trans hB)⟩
  -- the numbers of a cut and of the row
  have cut : ∀ {p q : ℕ → V} {D : ℕ → ℝ} {n : ℕ → (Sym2 V → ℝ) → ℝ}, DoorGrowthPrice G N p q D n → ∀ i < N, ∀ w, (∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ w s(x, y) ∧ w s(x, y) ≤ 2 * fullCutsBand * o) → 0 ≤ D i → 9 / 5 * D i ≤ o →
      7 / 10 * o ≤ n i w ∧ n i w ≤ 3 * (7 / 10 * o) := fun {p q D n} L i hi' w lim d0 d1 => by
    rcases L.one i hi' w with ⟨x, u, hx, hu, hxu, e⟩ | ⟨u, hu, h1, h2, e⟩
    · have := lim x u hx hu hxu
      exact ⟨by linarith, by linarith [L.link i hi' w x u hx hu hxu]⟩
    · have l1 := lim _ u (Or.inl rfl) hu h1
      have l2 := lim _ u (Or.inr rfl) hu h2
      exact ⟨by linarith, by linarith [L.link i hi' w _ u (Or.inl rfl) hu h1]⟩
  have num : ∀ w, GrowthOk G (growthNodes N T) lo hi w → ∑ i ∈ Finset.range (N + 1), t i ≤ ∑ i ∈ Finset.range (N + 1), Y i w ∧ ∑ i ∈ Finset.range (N + 1), Y i w ≤ 3 * ∑ i ∈ Finset.range (N + 1), t i := fun w hw => by
    rw [Finset.mul_sum]
    have := fun i (hi' : i ∈ Finset.range (N + 1)) => (P i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi'))).num w (port_row_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')) hw)
    exact ⟨Finset.sum_le_sum fun i hi' => (this i hi').1, Finset.sum_le_sum fun i hi' => (this i hi').2⟩
  have cuts : ∀ (f : ℕ → ℝ), (∀ i < N, 7 / 10 * o ≤ f i ∧ f i ≤ 3 * (7 / 10 * o)) → N * (7 / 10 * o) ≤ ∑ i ∈ Finset.range N, f i ∧ ∑ i ∈ Finset.range N, f i ≤ 3 * (N * (7 / 10 * o)) := fun f hf => by
    have h1 := Finset.card_nsmul_le_sum (Finset.range N) f _ fun i hi' => (hf i (Finset.mem_range.1 hi')).1
    have h2 := Finset.sum_le_card_nsmul (Finset.range N) f _ fun i hi' => (hf i (Finset.mem_range.1 hi')).2
    rw [Finset.card_range, nsmul_eq_mul] at h1 h2
    exact ⟨h1, by linarith⟩
  have lim : ∀ w, GrowthOk G (growthNodes N T) lo hi w → ∀ i < N, ∀ x y, (x = a i ∨ x = b i) → (y = a (i + 1) ∨ y = b (i + 1)) → G.Adj x y → o ≤ w s(x, y) ∧ w s(x, y) ≤ 2 * fullCutsBand * o := fun w hw i hi' x y hx hy hxy => by
    have := hw x y ⟨hxy, growth_sub hi'.le T (by rcases hx with rfl | rfl; exacts [(hm _ hi'.le).1, (hm _ hi'.le).2]), growth_sub hi' T (by rcases hy with rfl | rfl; exacts [(hm _ hi').1, (hm _ hi').2])⟩
    exact ⟨(F.low i hi' x y hx hy hxy).trans this.1, this.2.trans (high i hi' x y hx hy hxy)⟩
  refine ⟨fun w => max (doorShortRow N Y n w) (doorShortRow N (fun j => Y (N - j)) n' w), ∑ i ∈ Finset.range (N + 1), t i + N * (7 / 10 * o), o0.le, ?_, doorGrowth_max A (doorGrowth_swap A'), fun B hB => (trips B hB).1.mono (fun w _ => le_max_left _ _) le_rfl,
    fun B hB => (trips B hB).2.mono (fun w _ => le_max_right _ _) le_rfl, add_nonneg (Finset.sum_nonneg fun i hi' => (P i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi'))).base) (by positivity), fun w hw => ?_⟩
  · exact ⟨sav.pos, sav.cap⟩
  · obtain ⟨n1, n2⟩ := num w hw
    obtain ⟨c1, c2⟩ := cuts (fun i => n i w) fun i hi' => cut L i hi' w (lim w hw i hi') (P i hi'.le).pos (grow i hi'.le)
    obtain ⟨c3, c4⟩ := cuts (fun i => n' i w) fun i hi' => cut L' i hi' w (fun x y hx hy hxy => by
      rw [Sym2.eq_swap]
      rw [show N - i = N - 1 - i + 1 by omega] at hx
      rw [show N - (i + 1) = N - 1 - i by omega] at hy
      exact lim w hw (N - 1 - i) (by omega) y x hy.symm hx.symm hxy.symm) (P _ (Nat.sub_le _ _)).pos (grow _ (Nat.sub_le _ _))
    unfold doorShortRow
    rw [growth_sum_rev N fun j => Y j w]
    exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩

/-- `doorGrowth_row_of` if all parts save at most the same `s`. -/
theorem doorGrowth_row (F : MissFrame G lo N T a b Hs (fun _ => o) k H') (high : ∀ i < N, ∀ x y, (x = a i ∨ x = b i) → (y = a (i + 1) ∨ y = b (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (P : ∀ i ≤ N, DoorGrowthPart G lo hi (T i) (a i) (b i) (D i) (E i) (Y i) (t i)) (grow : ∀ i ≤ N, 9 / 5 * D i ≤ o) (hs : ∀ i ≤ N, E i ≤ s) (fit : DoorGrowthFits N s o) :
    ∃ X τ, DoorGrowthPart G lo hi (growthNodes N T) (a 0) (a N) o (doorGrowthDrop N o) X τ :=
  doorGrowth_row_of F high P grow (fun i _ hi' => hs i hi'.le) (fit.saves (F.pos 0 F.some) F.some ((P 0 (Nat.zero_le _)).drop.1.trans (hs 0 (Nat.zero_le _))))

/-- **Nested rows at growth `9/5` whose lengths fit** (`DoorGrowthFits`), otherwise as `DoorPairsNest`: any kinds and orders of cuts, any depth. -/
inductive DoorGrowthNest (Ord : ℕ → (ℕ → MissKind) → Prop) (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorGrowthNest Ord G lo hi {v} v v H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorGrowthNest Ord G lo hi S p q H) : DoorGrowthNest Ord G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o s : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (hs : ∀ i ≤ N, 10 / 9 * fullCutsBand * H i ≤ s) (fit : DoorGrowthFits N s o)
      (h : ∀ i, i ≤ N → DoorGrowthNest Ord G lo hi (S i) (p i) (q i) (H i)) : DoorGrowthNest Ord G lo hi (growthNodes N S) (p 0) (p N) H'

theorem DoorGrowthNest.pairs (h : DoorGrowthNest Ord G lo hi S p q H) : DoorPairsNest Ord G lo hi S p q H := by
  induction h with
  | node v hH => exact .node v hH
  | flip _ ih => exact .flip ih
  | row X _ _ _ ih => exact .row X ih

/-- A nested row with one port is a node. -/
theorem DoorGrowthNest.point (h : DoorGrowthNest Ord G lo hi S p q H) : p = q → S = {p} := by
  induction h with
  | node v _ => exact fun _ => rfl
  | flip _ ih => exact fun e => by rw [ih e.symm, e]
  | @row N S p q H o s k H' X _ _ h _ =>
    intro e
    have h0 := (h 0 (Nat.zero_le _)).pairs.mem.1
    have hN := (h N le_rfl).pairs.mem.1
    rw [← e] at hN
    exact absurd hN (Finset.disjoint_left.1 (X.frame.apart 0 (Nat.zero_le _) N le_rfl X.frame.some.ne) h0)

omit [DecidableEq V] in
theorem doorGrowth_cheap_flip [DecidableEq V] (h : DoorNoFullCheap G lo hi S p q H) : DoorNoFullCheap G lo hi S q p H := by
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, P⟩ := h
  exact ⟨A, Ah, L, g, κ, Y, Yh, F, R', R, I, P.flip⟩

/-- **Every such box has a price.**  Two closed tours save at most what a cut beside it weighs, or the box is one link, and then it has a cheap round trip. -/
theorem DoorGrowthNest.part (h : DoorGrowthNest Ord G lo hi S p q H) : ∃ X τ d e, DoorGrowthPart G lo hi S p q d e X τ ∧ 9 / 5 * d ≤ H ∧ (e ≤ H ∨ ∀ o, H ≤ o → DoorNoFullCheap G lo hi S p q o) := by
  induction h with
  | node v hH => exact ⟨_, _, _, _, doorGrowth_node v, by linarith, Or.inl hH⟩
  | flip _ ih =>
    obtain ⟨X, τ, d, e, h1, h2, h3⟩ := ih
    exact ⟨X, τ, d, e, h1.flip, h2, h3.imp_right fun c o ho => doorGrowth_cheap_flip (c o ho)⟩
  | @row N S p q H o s k H' X hs fit h ih =>
    have F := X.frame
    have o0 : 0 < o := F.pos 0 F.some
    have ex : ∀ i, ∃ Y t d e, i ≤ N → DoorGrowthPart G lo hi (S i) (p i) (q i) d e Y t ∧ 9 / 5 * d ≤ H i := fun i => by
      by_cases c : i ≤ N
      · obtain ⟨Y, t, d, e, h1, h2, -⟩ := ih i c; exact ⟨Y, t, d, e, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨fun _ => 0, 0, 0, 0, fun h => absurd h c⟩
    choose Y t D E hP using ex
    have heavy : ∀ i ≤ N, H i ≤ o := fun i hi' => by
      rcases hi'.lt_or_eq with c | rfl
      · exact (F.heavy i c).1
      · have := (F.heavy (i - 1) (by have := F.some; omega)).2
        rwa [Nat.sub_add_cancel F.some] at this
    obtain ⟨Z, τ, h⟩ := doorGrowth_row F X.high (fun i hi' => (hP i hi').1) (fun i hi' => (hP i hi').2.trans (heavy i hi')) (s := s) (fun i hi' => by
      have h1 := (hP i hi').1.drop.2
      have h2 := (hP i hi').2
      have h3 := hs i hi'
      unfold fullCutsBand at h1 h3
      linarith) fit
    refine ⟨Z, τ, o, _, h, F.cap 0 F.some, ?_⟩
    by_cases N1 : N = 1
    · refine Or.inr fun o' ho' => ?_
      subst N1
      have e0 := (‹∀ i, i ≤ 1 → DoorGrowthNest Ord G lo hi (S i) (p i) (q i) (H i)› 0 (Nat.zero_le _)).point F.first
      have e1 := (‹∀ i, i ≤ 1 → DoorGrowthNest Ord G lo hi (S i) (p i) (q i) (H i)› 1 le_rfl).point F.last
      obtain ⟨x, y, hx, hy, hxy⟩ := oneSidedNest_some (F.cut 0 Nat.one_pos)
      obtain rfl : x = p 0 := hx.elim id fun e => e.trans F.first.symm
      obtain rfl : y = p 1 := hy.elim id fun e => e.trans F.last.symm
      have := doorNoFull_link_cheap hxy o0 (F.low 0 Nat.one_pos _ _ hx hy hxy) (X.high 0 Nat.one_pos _ _ hx hy hxy) ((F.cap 0 Nat.one_pos).trans ho')
      rwa [show growthNodes 1 S = {p 0, p 1} by ext v; simp [closed_nodes, Nat.le_one_iff_eq_zero_or_eq_one, e0, e1]]
    · left
      unfold doorGrowthDrop
      rw [ite_eq_right N1]; exact F.cap 0 F.some

/-- A copy of such rows inside another graph. -/
theorem DoorGrowthNest.copy (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorGrowthNest Ord G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorGrowthNest Ord G' lo' hi' (S.map f) (f p) (f q) H := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H o s k H' X hs fit h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).pairs.mem) hf
    rw [firstLinks_nodes_map]
    exact DoorGrowthNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ hs fit
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Parts

/-! ## A two-door run of any length `M ≥ 1` -/

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o : ℝ} {k : ℕ → MissKind}

/-- **What a part of a run at the root has to offer**, beside cuts of weight `o`: a price as in `DoorGrowthPart` against which two closed tours save at most `o`, or a cheap round trip. -/
def DoorGrowthFit (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (S : Finset V) (p q : V) : Prop :=
  OneSidedMixGood G lo hi S p q o ∧ ∃ X τ d e, DoorGrowthPart G lo hi S p q d e X τ ∧ (e ≤ o ∨ DoorNoFullCheap G lo hi S p q o)

theorem DoorGrowthFit.flip {S : Finset V} {p q : V} (h : DoorGrowthFit G lo hi o S p q) : DoorGrowthFit G lo hi o S q p := by
  obtain ⟨h1, X, τ, d, e, h2, h3⟩ := h
  exact ⟨h1.flip, X, τ, d, e, h2.flip, h3.imp_right doorGrowth_cheap_flip⟩

/-- **A run in which the robot turns for nothing in part `j` is a leg**, if the numbers of its parts leave the ratio. -/
theorem doorGrowth_turn (X : DoorBothLink G lo hi M S p q o k) (M0 : 0 < M) {j : ℕ} (hj : j ≤ M) {g L κ : ℕ → ℝ} {Zr Zo : ℕ → (Sym2 V → ℝ) → ℝ}
    (run : ∀ B, growthNodes (M + 1) S ⊆ B → ∀ i ≤ M, MixedRun G B lo hi (S i) (p i) (q i) ((fun _ => (0 : ℝ)) i) (threeW (g i)) (L i) (Zr i))
    (parts : ∀ i ≤ M, ClosedPart G lo hi (S i) (p i) (q i) (Zo i) (fun w => Zo i w + max 0 (κ i)) (fun w => Zo i w + κ i)) (κ1 : κ (M + 1) = 0) (κ0 : ∀ i ≤ M, -o ≤ κ i) (turn : L j + g j ≤ o)
    (gain : ∀ i ≤ M, 165 / 10000000 * o ≤ rowLengthsGain o (2 * fullCutsBand * o) (L i) (g i)) (pay : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → ∑ i ∈ Finset.range (M + 1), 2 * Zr i w ≤ fullCutsRatio * ∑ i ∈ Finset.range (M + 1), Zo i w) :
    DoorShortLeg G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) := by
  have o0 := X.pos
  refine ⟨doorRunsJoin (M + 1) o κ, _, _, fun w => 2 * doorBothLow G M p q o Zr w - ∑ i ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L i) (g i), ?_, doorBoth_off X M0 κ0 κ1 parts, fun B hB => doorNoFull_light X hB (run B hB) hj fun w => ?_, fun w hw => ?_⟩
  · refine doorRuns_join_nonneg (fun i hi' => ?_) o0.le κ1.ge
    rcases Nat.lt_or_ge M i with c | c
    · obtain rfl : i = M + 1 := by omega
      rw [κ1]; linarith
    · exact κ0 i c
  · rw [max_eq_left turn]; simp
  · have s1 := pay w hw
    have s2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (M + 1)) => gain i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi'))
    have s3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range M) => (show missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ 9 / 5 * o from (min_le_right _ _).trans (min_le_left _ _))
    have s4 := min_le_right (w s(q M, p (M + 1))) (9 / 5 * o)
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2 s3
    push_cast at s2
    unfold doorBothLow missLow
    rw [show fullCutsRatio = 2 - 1 / 150000000000 from rfl] at s1 ⊢
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) o0.le
    linarith

/-- **A two-door run with a single link behind it is a leg at every length `M ≥ 1`**, whatever its open cuts are (all may be pairs), for parts as in `DoorGrowthFit`.
If a part has a cheap round trip, the robot turns there.  Otherwise it turns in the part `j` with the least `τ`; out and back cost at most `2 X j` there, no tour of the part is below `X j`, and what another part gains pays for the ratio. -/
theorem doorGrowth_run (X : DoorBothLink G lo hi M S p q o k) (M0 : 0 < M) (P : ∀ i ≤ M, DoorGrowthFit G lo hi o (S i) (p i) (q i)) : DoorShortLeg G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) := by
  have o0 := X.pos
  have ex : ∀ i, ∃ T τ d e, i ≤ M → DoorGrowthPart G lo hi (S i) (p i) (q i) d e T τ ∧ (e ≤ o ∨ DoorNoFullCheap G lo hi (S i) (p i) (q i) o) := fun i => by
    by_cases c : i ≤ M
    · obtain ⟨-, T, τ, d, e, h⟩ := P i c; exact ⟨T, τ, d, e, fun _ => h⟩
    · exact ⟨fun _ => 0, 0, 0, 0, fun h => absurd h c⟩
  choose T τ d e hT using ex
  obtain ⟨β1, β2, β3⟩ := oneSidedMix_ratio
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have eγ : fullCutsRatio = 2 - 1 / 150000000000 := rfl
  have ok : ∀ {w i}, GrowthOk G (growthNodes (M + 1) S) lo hi w → i ≤ M → GrowthOk G (S i) lo hi w := fun hw hi' => port_row_sub (by omega) hw
  have T0 : ∀ {w i}, GrowthOk G (S i) lo hi w → i ≤ M → 0 ≤ T i w := fun hw hi' => (hT _ hi').1.base.trans ((hT _ hi').1.num _ hw).1
  -- the plans of a part cost at least `T`
  have low : ∀ {i A Ah L g κ E Y Yh F R R'}, i ≤ M → OneSidedMixPiece G lo hi (S i) (p i) (q i) E A Ah L g (max 0 κ) κ Y Yh F R R' → ∀ {w}, GrowthOk G (S i) lo hi w → T i w ≤ oneSidedMixRatio * Yh w := fun {i A Ah L g κ E Y Yh F R R'} hi' W {w} hw => by
    obtain ⟨t, -, t2⟩ := W.thru (S i) subset_rfl
    exact ((closed_walk_le (hT i hi').1.off (X.two i hi') hw ((t2 w).1.tour (t2 w).2.1)).trans ((t2 w).2.2 hw)).trans (W.walk w hw)
  -- a part with its own numbers
  have own : ∀ {i A Ah L g κ E Y Yh F R R'}, i ≤ M → OneSidedMixPiece G lo hi (S i) (p i) (q i) E A Ah L g (max 0 κ) κ Y Yh F R R' → ∀ B, growthNodes (M + 1) S ⊆ B → MixedRun G B lo hi (S i) (p i) (q i) 0 (threeW g) L fun w => oneSidedMixRatio / 2 * Yh w := fun {i A Ah L g κ E Y Yh F R R'} hi' W B hB => by
    have sB : S i ⊆ B := (growth_sub (by omega) S).trans hB
    have m := X.mem i hi'
    have r := W.run B sB
    have w1 := fun w (hw : GrowthOk G B lo hi w) => W.one w fun a b h => hw a b ⟨h.1, sB h.2.1, sB h.2.2⟩
    refine ⟨m.1, m.2, le_rfl, r.posW, r.posL, r.thru.mono (fun _ h => h) subset_rfl fun w hw => ?_, r.back.mono (fun _ h => h) subset_rfl fun w hw => ?_, r.loop.mono (fun _ h => h) subset_rfl fun w hw => ?_, r.pool.mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
    · rw [threeRow_thru, threeRow_thru]; linarith [w1 w hw]
    · rw [threeRow_thru, threeRow_thru]; linarith [w1 w hw]
    · linarith [w1 w hw]
    · linarith [w1 w hw]
  by_cases ch : ∃ j ≤ M, DoorNoFullCheap G lo hi (S j) (p j) (q j) o
  · obtain ⟨j, hj, hc⟩ := ch
    have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', (i ≤ M → OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R') ∧ (M < i → κ = 0) ∧ (i = j → L + g ≤ 98 / 100 * o) := fun i => by
      rcases Nat.lt_or_ge M i with h | h
      · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h' => absurd h' (by omega), fun _ => rfl, fun e => absurd e (by omega)⟩
      · by_cases c : i = j
        · subst c
          obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := hc
          exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I.1, Q⟩, fun h' => absurd h' (by omega), fun _ => I.2⟩
        · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := (P i h).1
          exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I, Q⟩, fun h' => absurd h' (by omega), fun h' => absurd h' c⟩
    choose A Ah L g κ Y Yh F R R' H using all
    have W := fun i hi => (H i).1 hi
    refine doorGrowth_turn X M0 hj (g := g) (L := L) (κ := κ) (Zo := Yh) (fun B hB i hi' => own hi' (W i hi').2 B hB) (fun i hi' => (W i hi').2.low) ((H (M + 1)).2.1 (Nat.lt_succ_self M)) (fun i hi' => (W i hi').1.2.2.2) (by linarith [(H j).2.2 rfl]) (fun i hi' => ?_) fun w hw => ?_
    · obtain ⟨a, b, -, -⟩ := (W i hi').1
      linarith [doorNoFull_gain_gap o0 (W i hi').1, le_max_left 0 (-κ i)]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi' => ?_
      have hi' : i ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
      have := nonneg_of_mul_nonneg_right ((T0 (ok hw hi') hi').trans (low hi' (W i hi').2 (ok hw hi'))) (by linarith)
      have := mul_le_mul_of_nonneg_right β3 this
      linarith
  have hT : ∀ i ≤ M, DoorGrowthPart G lo hi (S i) (p i) (q i) (d i) (e i) (T i) (τ i) ∧ e i ≤ o := fun i hi' => ⟨(hT i hi').1, (hT i hi').2.resolve_right fun h => ch ⟨i, hi', h⟩⟩
  obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', W, κ0⟩ := doorBoth_choose fun i hi' => (P i hi').1
  obtain ⟨j, hj, least⟩ := Finset.exists_min_image (Finset.range (M + 1)) τ ⟨0, by simp⟩
  have hj : j ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  obtain ⟨l, hl, lj⟩ : ∃ l ≤ M, l ≠ j := by
    by_cases c : j = 0
    · exact ⟨1, M0, by omega⟩
    · exact ⟨0, Nat.zero_le _, fun e => c e.symm⟩
  have Y0 : ∀ {w i}, GrowthOk G (S i) lo hi w → i ≤ M → 0 ≤ Yh i w := fun hw hi' => nonneg_of_mul_nonneg_right ((T0 hw hi').trans (low hi' (W _ hi').2 hw)) (by linarith)
  -- the numbers of the robot (`Zr`) and those of the offline bound (`Zo`)
  obtain ⟨Zr, hZr⟩ : ∃ Zr : ℕ → (Sym2 V → ℝ) → ℝ, ∀ i, Zr i = if i = j then fun w => max (oneSidedMixRatio / 2 * Yh j w) (T j w) else fun w => oneSidedMixRatio / 2 * Yh i w := ⟨_, fun _ => rfl⟩
  obtain ⟨Zo, hZo⟩ : ∃ Zo : ℕ → (Sym2 V → ℝ) → ℝ, ∀ i, Zo i = if i = j then fun w => max (Yh j w) (T j w) else Yh i := ⟨_, fun _ => rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℕ → ℝ, ∀ i, g' i = if i = j then 0 else g i := ⟨_, fun _ => rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : ℕ → ℝ, ∀ i, L' i = if i = j then 0 else L i := ⟨_, fun _ => rfl⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℕ → ℝ, ∀ i, κ' i = if i = j then -o else κ i := ⟨_, fun _ => rfl⟩
  refine doorGrowth_turn X M0 hj (g := g') (L := L') (κ := κ') (Zr := Zr) (Zo := Zo) (fun B hB i hi' => ?_) (fun i hi' => ?_) (by rw [hκ', ite_eq_right (by omega)]; exact κ0) (fun i hi' => ?_) (by rw [hL', hg', ite_eq_left rfl, ite_eq_left rfl]; linarith) (fun i hi' => ?_) fun w hw => ?_
  · rw [hZr, hg', hL']
    by_cases c : i = j
    · subst c
      simp only [ite_true]
      have sB : S i ⊆ B := (growth_sub (by omega) S).trans hB
      have m := X.mem i hi'
      have w1 := fun w (hw : GrowthOk G B lo hi w) => (W i hi').2.walk w fun a b h => hw a b ⟨h.1, sB h.2.1, sB h.2.2⟩
      refine ⟨m.1, m.2, le_rfl, by simp [threeW], le_rfl, ((W i hi').2.thru B sB).mono (fun _ h => h) subset_rfl fun w hw => ?_, ((W i hi').2.back B sB).mono (fun _ h => h) subset_rfl fun w hw => ?_, ((hT i hi').1.go B sB).round.mono (fun _ h => h) subset_rfl fun w hw => ?_, ((hT i hi').1.back B sB).round.mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
      · rw [threeRow_thru]; linarith [w1 w hw, le_max_left (oneSidedMixRatio / 2 * Yh i w) (T i w)]
      · rw [threeRow_thru]; linarith [w1 w hw, le_max_left (oneSidedMixRatio / 2 * Yh i w) (T i w)]
      · linarith [le_max_right (oneSidedMixRatio / 2 * Yh i w) (T i w)]
      · linarith [le_max_right (oneSidedMixRatio / 2 * Yh i w) (T i w)]
    · simp only [ite_eq_right c]
      exact own hi' (W i hi').2 B hB
  · have a := (W i hi').2.low
    have b := (hT i hi').1.off
    rw [hZo, hκ']
    by_cases c : i = j
    · subst c
      simp only [ite_true]
      refine ⟨a.memp, a.memq, fun w hw μ U h => max_le (a.walk w hw μ U h) (b.walk w hw μ U h), fun w hw μ U h J => ?_, fun w hw μ U h => ?_⟩
      · rw [max_eq_left (by linarith : -o ≤ 0), add_zero]
        exact max_le ((le_add_of_nonneg_right (le_max_left 0 (κ i))).trans (a.round w hw μ U h J)) (b.round w hw μ U h J)
      · have h1 := a.split w hw μ U h
        have h2 := b.split w hw μ U h
        have h3 := (W i hi').1.2.2.2
        have h4 := (hT i hi').2
        rcases max_choice (Yh i w) (T i w) with e | e <;> rw [e] <;> linarith
    · simp only [ite_eq_right c]; exact a
  · rw [hκ']; split_ifs
    exacts [le_rfl, (W i hi').1.2.2.2]
  · rw [hL', hg']
    split_ifs with c
    · linarith [rowLengths_gain_zero o0]
    · have h1 := doorNoFull_gain_gap o0 (W i hi').1
      obtain ⟨a, b, -, -⟩ := (W i hi').1
      linarith [le_max_left 0 (-κ i)]
  · have tj : T j w ≤ 6 * Yh l w := by
      have h1 := ((hT j hj).1.num w (ok hw hj)).2
      have h2 := least l (Finset.mem_range.2 (by omega))
      have h3 := ((hT l hl).1.num w (ok hw hl)).1
      have h4 := low hl (W l hl).2 (ok hw hl)
      have h5 := mul_le_mul_of_nonneg_right β2 (Y0 (ok hw hl) hl)
      linarith
    have tj0 := T0 (ok hw hj) hj
    have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range (M + 1)) => (show 2 * Zr i w ≤ fullCutsRatio * Zo i w + ((if i = j then 1 / 150000000000 * T j w else 0) - if i = l then 1 / 150000000000 * T j w else 0) by
      have hi' : i ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
      have y0 := Y0 (ok hw hi') hi'
      rw [hZr, hZo, eγ]
      by_cases c : i = j
      · subst c
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun e => lj e.symm)]
        have m1 := le_max_left (Yh i w) (T i w)
        have m2 := le_max_right (Yh i w) (T i w)
        rw [eβ]
        rcases max_choice ((2 - 1 / 20000000000) / 2 * Yh i w) (T i w) with e | e <;> simp only [e] <;> linarith
      · rw [ite_eq_right c, ite_eq_right c, ite_eq_right c, eβ]
        by_cases c' : i = l
        · subst c'; rw [ite_eq_left rfl]; linarith
        · rw [ite_eq_right c']; linarith)
    have mj : j ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    have ml : l ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left mj, ite_eq_left ml] at s1
    rw [Finset.mul_sum]
    linarith

end Run

/-! ## Rows at the root -/

section Root

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {Ord : ℕ → (ℕ → MissKind) → Prop}

/-- **A row at the root**, as `DoorShortRow`: a chain of two-door runs of any lengths, neighbours with one single link between them; but its parts are nested rows at growth `9/5` whose lengths fit (`DoorGrowthNest`). -/
structure DoorGrowthRow (Ord : ℕ → (ℕ → MissKind) → Prop) (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  layout : DoorPairsLayout (fun _ _ => True) G lo hi N S p q H o k H'
  long : 2 ≤ N
  first : k 0 = .into
  final : k (N - 1) = .out
  inner : ∀ i, 0 < i → i + 1 < N → ThreeOpen (k i) ∨ k i = .one
  start : S 0 = {p 0}
  stop : S N = {p N}
  parts : ∀ i ≤ N, DoorGrowthNest Ord G lo hi (S i) (p i) (q i) (H i)

/-- **A row at the root is a leg.** -/
theorem DoorGrowthRow.leg (snd : DoorPairsSound Ord) (hs : OneSidedMixSpan G lo hi) (X : DoorGrowthRow Ord G lo hi N S p q H o k H') : DoorShortLeg G lo hi (growthNodes N S) (p 0) (p N) :=
  doorShort_row_leg (Q := DoorGrowthFit G lo hi o) (fun h => h.flip) (fun h => h.1) (fun Y M0 h => doorGrowth_run Y M0 h) hs X.layout X.long X.first X.final X.inner X.start X.stop (fun i hi' => (X.parts i hi').pairs.mem) fun i _ h2 => by
    have hv := (X.layout.frame.heavy i h2).1
    obtain ⟨Z, τ, d, e, h1, -, h3⟩ := (X.parts i h2.le).part
    exact ⟨((X.parts i h2.le).pairs.good snd hs).mono hv, Z, τ, d, e, h1, h3.imp (fun h => h.trans hv) fun h => h o hv⟩

/-- A copy of such a row inside another graph. -/
theorem DoorGrowthRow.copy (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (X : DoorGrowthRow Ord G lo hi N S p q H o k H')
    (hf : ∀ x ∈ growthNodes N S, ∀ y ∈ growthNodes N S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) :
    DoorGrowthRow Ord G' lo' hi' N (fun i => (S i).map f) (fun i => f (p i)) (fun i => f (q i)) H o k H' := by
  have Z := X.layout.old.copy f (fun i hi => (X.parts i hi).pairs.mem) hf
  exact ⟨⟨Z.frame, Z.high, fun i h0 h1 e => X.layout.two i h0 h1 (f.injective e), trivial⟩, X.long, X.first, X.final, X.inner, by simp only [X.start, Finset.map_singleton], by simp only [X.stop, Finset.map_singleton],
    fun i hi => (X.parts i hi).copy f fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)⟩

end Root

/-! ## Boxes, trees and the strategy -/

section Boxes

variable {Ord : ℕ → (ℕ → MissKind) → Prop} {M : ℕ} {X : Fin M → GrowthBox} {o o₁ o' : ℝ}

/-- **Trees with growth at least `9/5` whose row lengths fit**, compare `DoorPairsTree`, which has no condition on the length: a row of `M` boxes with index `o₁ ≤ o` has `M + 1` cuts of weight `o`, and `DoorGrowthFits` holds for them.
With `M ≤ 8` it always does (`doorGrowth_tree_nine`). -/
inductive DoorGrowthTree (Ord : ℕ → (ℕ → MissKind) → Prop) : ℝ → GrowthBox → Prop
  | flip {o : ℝ} {X : GrowthBox} (h : DoorGrowthTree Ord o X) : DoorGrowthTree Ord o (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o₁ o o' : ℝ} (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorGrowthTree Ord o₁ (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ)
      (fit : DoorGrowthFits (M + 1) (10 / 9 * fullCutsBand * o₁) o) (ho : 9 / 5 * o ≤ o') : DoorGrowthTree Ord o' (missBox X o c κ)

theorem DoorGrowthTree.mono {X : GrowthBox} (h : DoorGrowthTree Ord o X) : o ≤ o' → DoorGrowthTree Ord o' X := by
  induction h with
  | flip _ ih => exact fun h => .flip (ih h)
  | row h1 h0 le h hc hκ fit ho _ => exact fun h' => .row h1 h0 le h hc hκ fit (ho.trans h')

theorem DoorGrowthTree.pairs {X : GrowthBox} (h : DoorGrowthTree Ord o X) : DoorPairsTree Ord o X := by
  have mono : ∀ {o X}, DoorPairsTree Ord o X → ∀ {o'}, o ≤ o' → DoorPairsTree Ord o' X := fun h => by
    induction h with
    | flip _ ih => exact fun h => .flip (ih h)
    | row h0 h hc hκ ho _ => exact fun h' => .row h0 h hc hκ (ho.trans h')
  induction h with
  | flip _ ih => exact .flip ih
  | row _ h0 le _ hc hκ _ ho ih => exact .row h0 (fun j => mono (ih j) le) hc hκ ho

/-- **Rows of at most `8` boxes at growth `9/5`.** -/
theorem doorGrowth_tree_nine (h0 : 0 < o) (hM : M ≤ 8) (h : ∀ j, DoorGrowthTree Ord o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) (ho : 9 / 5 * o ≤ o') : DoorGrowthTree Ord o' (missBox X o c κ) :=
  .row h0 h0 le_rfl h hc hκ (doorGrowth_fits_nine h0 (Nat.succ_pos M) (by omega)) ho

/-- **The trees of `EstimatesDoorShort` are such trees**, with rows of every length. -/
theorem doorGrowth_tree_short {X : GrowthBox} (h : DoorShortTree Ord o X) : DoorGrowthTree Ord (o * (9 / 10 / fullCutsBand)) X := by
  have b0 : (0 : ℝ) < fullCutsBand := by unfold fullCutsBand; norm_num
  have b1 : 9 / 10 / fullCutsBand ≤ 1 := by unfold fullCutsBand; norm_num
  have b2 : 0 < 9 / 10 / fullCutsBand := by positivity
  induction h with
  | flip _ ih => exact .flip ih
  | @row M X o o' h0 h c hc κ hκ ho ih =>
    refine .row (mul_pos h0 b2) h0 (mul_le_of_le_one_right h0.le b1) ih hc hκ (doorGrowth_fits_all h0 (Nat.succ_pos M) (le_of_eq (by field_simp))) ?_
    have := mul_le_mul_of_nonneg_right ho b2.le
    rwa [show 2 * fullCutsBand * o * (9 / 10 / fullCutsBand) = 9 / 5 * o by field_simp; norm_num] at this

/-- The nested rows of such a tree. -/
def DoorGrowthBox (Ord : ℕ → (ℕ → MissKind) → Prop) (X : GrowthBox) (o : ℝ) : Prop :=
  @DoorGrowthNest X.V X.dec Ord X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) o

/-- Part `i` of a row of boxes. -/
theorem doorGrowth_box_part (h : ∀ j, DoorGrowthBox Ord (X j) o₁) (h0 : 0 < o₁) {c : Sym2 (GrowthSum X) → ℝ} {κ : ℕ → MissKind} {S : ℕ → Finset (GrowthSum X)} (e0 : S 0 = {firstDoor X false 0}) (e1 : S (M + 1) = {firstDoor X false (M + 1)})
    (parts : ∀ j : Fin M, ∃ f : (X j).V ↪ GrowthSum X, S (j + 1) = (@Finset.univ _ (X j).fin).map f ∧ firstDoor X false (j + 1) = f ((X j).port false) ∧ firstDoor X true (j + 1) = f ((X j).port true) ∧
      ∀ x y, ((missBox X o c κ).G.Adj (f x) (f y) ↔ (X j).G.Adj x y) ∧ (missBox X o c κ).lo s(f x, f y) = (X j).lo s(x, y) ∧ (missBox X o c κ).hi s(f x, f y) = (X j).hi s(x, y)) {i : ℕ} (hi : i ≤ M + 1) :
    @DoorGrowthNest (GrowthSum X) (missBox X o c κ).dec Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o₁ := by
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
  · rw [e0]; exact .node _ h0.le
  · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ h0.le
  · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
    let fj := (X j).fin
    let dj := (X j).dec
    rw [f1, f2, f3]; exact (h j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩

theorem DoorGrowthTree.box {X : GrowthBox} (h : DoorGrowthTree Ord o X) : DoorGrowthBox Ord X o := by
  induction h with
  | @flip o X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorGrowthNest.flip ih
  | @row M X o₁ o o' h1 h0 le h c hc κ hκ fit ho ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ ho
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have F := K.frame
    have K' : DoorPairsLayout Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o₁) o κ o' :=
      ⟨⟨F.some, F.first, F.last, F.pos, F.cut, F.low, F.apart, F.only, fun _ _ => ⟨le, le⟩, F.cap⟩, K.high, K.two, K.order⟩
    have := DoorGrowthNest.row K' (fun _ _ => le_rfl) fit fun i hi => doorGrowth_box_part ih h1 e0 e1 parts hi
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Every copy of a row at the root has a plan with the ratio `fullCutsRatio`.** -/
theorem doorGrowth_root_plan (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorGrowthTree Ord o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) {m : ℕ} (e : (missBox X o c κ).V ≃ Fin m)
    {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ (missBox X o c κ).G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = (missBox X o c κ).lo s(a, b) ∧ hi s(e a, e b) = (missBox X o c κ).hi s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e ((missBox X o c κ).port false)) (e ((missBox X o c κ).port true)) fullCutsRatio T := by
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ.kinds (le_refl (9 / 5 * o))
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
  have R : DoorGrowthRow Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o) o κ (9 / 5 * o) :=
    ⟨K, by have := hκ.some; omega, hκ.first, hκ.final, fun i i0 i1 => hκ.inner i i0 (by omega), e0, e1, fun i hi => doorGrowth_box_part (fun j => (h j).box) h0 e0 e1 parts hi⟩
  have Z := R.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  have hs : OneSidedMixSpan G lo hi := fun a b hab => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨a1, a2, a3⟩ := doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc a b ((h1 a b).1 hab)
    rw [(h2 a b).1, (h2 a b).2]
    exact ⟨a1, a2, by linarith⟩
  have P := (Z.leg snd hs).plan
  have u : (growthNodes (M + 1) fun i => (S i).map e.toEmbedding) = Finset.univ := by
    refine (firstLinks_nodes_map (V := (missBox X o c κ).V) e.toEmbedding (M + 1) S).symm.trans ?_
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, iff_true]
    exact ⟨e.symm v, nodes.ge (@Finset.mem_univ _ fR _), e.apply_symm_apply v⟩
  rw [u, firstLinks_door_zero, firstLinks_door_last] at P
  exact P

/-- **Chains of two-door runs of every length `M ≥ 1`, at the root, over trees with growth `9/5`.**  The row goes from a node to a node, its first and last cut are one link, and its inner cuts are full, pairs, cuts with three links, or single links, in any order.
So a run may have one cut or two, and all its cuts may be pairs.  The parts are trees of any depth as in `DoorGrowthTree`.  The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorGrowth_tree (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorGrowthTree Ord o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) :
    (∃ K : Known, FirstCopy (missBox X o c κ) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (missBox X o c κ) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  refine ⟨doorPairs_known_of (doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc) (fun h => by cases h) (fun e _ _ _ h1 h2 => ?_) (rowLengths_link _ _ _), fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorGrowth_root_plan snd h0 h hc hκ e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorGrowth_root_plan snd h0 h hc hκ e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **These rows occur over levels of every depth, at growth `9/5`** (for example `o n = (9/5)^(n + 1)`): each level is a row of `m ≤ 8` boxes with any pattern `κ₀`, and the root has `M ≥ 2` parts and pairs only between them, one run of `M - 1` cuts.
With `M ≤ 10^10` parts the root is no pattern of `EstimatesDoorNoFull`. -/
theorem doorGrowth_exists {o : ℕ → ℝ} (g0 : 9 / 5 ≤ o 0) (g1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {m : ℕ} (m1 : 1 ≤ m) (m8 : m ≤ 8) {κ₀ : ℕ → MissKind} (h₀ : DoorPairsPattern DoorNoFullOrder m κ₀) (hM : 2 ≤ M) (n : ℕ) :
    ∃ (Y : Fin M → GrowthBox) (κ : ℕ → MissKind), (∀ j, DoorPairsLevels DoorNoFullOrder o n (Y j) ∧ DoorGrowthTree DoorNoFullOrder (o n) (Y j)) ∧ DoorShortPattern M κ ∧ (∀ i, 0 < i → i < M → κ i = .pair) ∧ (M ≤ 10 ^ 10 → ¬ DoorPairsPattern DoorNoFullOrder M κ) ∧
    ∃ K : Known, FirstCopy (missBox Y (o n) (fun _ => 1) κ) K ∧ K.vartheta = 2 ∧ ∀ I : Instance, I.known = K → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have snd := doorNoFull_sound
  have pos := rowLengths_pos g0 g1
  have ex : ∀ n, ∃ Y, DoorPairsLevels DoorNoFullOrder o n Y ∧ DoorGrowthTree DoorNoFullOrder (o n) Y := fun n => by
    induction n with
    | zero => exact ⟨_, .zero, doorGrowth_tree_nine one_pos (by omega) (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, snd.full _⟩ (by rw [mul_one]; exact g0)⟩
    | succ n ih =>
      obtain ⟨Y, h, h'⟩ := ih
      exact ⟨_, .succ m1 (X := fun _ => Y) (fun _ => h) (c := fun _ => 1) (fun _ => rowLengths_one) h₀, doorGrowth_tree_nine (pos n) m8 (fun _ => h') (fun _ => rowLengths_one) h₀ (g1 n)⟩
  obtain ⟨Y, hY⟩ := ex n
  obtain ⟨κ, k0, k1, k2⟩ : ∃ κ : ℕ → MissKind, κ 0 = .into ∧ κ M = .out ∧ ∀ i, 0 < i → i < M → κ i = .pair :=
    ⟨fun i => if i = 0 then .into else if i = M then .out else .pair, by simp, by simp [show M ≠ 0 by omega], fun i i0 i1 => by simp [show i ≠ 0 by omega, show i ≠ M by omega]⟩
  have pat : DoorShortPattern M κ := ⟨by omega, k0, k1, fun i i0 i1 => Or.inl (Or.inr (Or.inl (k2 i i0 i1)))⟩
  obtain ⟨⟨K, K1, K2⟩, r⟩ := doorGrowth_tree (X := fun _ : Fin M => Y) snd (pos n) (fun _ => hY.2) (c := fun _ => 1) (fun _ => rowLengths_one) pat
  refine ⟨fun _ => Y, κ, fun _ => hY, pat, k2, fun small bad => ?_, K, K1, K2, fun I hI => r I (hI ▸ K1)⟩
  rcases bad.order.rich 0 M le_rfl ⟨Or.inr k0, Or.inr k1, by omega, fun l l0 l1 => Or.inr (Or.inl (k2 l l0 l1))⟩ with h | h
  · refine h.ne' (Finset.sum_eq_zero fun n hn => ?_)
    have := Finset.mem_range.1 hn
    rw [k2 _ (by omega) (by omega)]; rfl
  · omega

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorGrowth_no_family (snd : DoorPairsSound Ord) {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (M : ℕ) (X : Fin M → GrowthBox) (o : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (κ : ℕ → MissKind),
    0 < o ∧ (∀ j, DoorGrowthTree Ord o (X j)) ∧ (∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) ∧ DoorShortPattern M κ ∧ FirstCopy (missBox X o c κ) I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨M, X, o, c, κ, h0, h1, h2, h3, h4⟩, h5⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h5.trans ((doorGrowth_tree snd h0 h1 h2 h3).2 I h4)

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorGrowth
