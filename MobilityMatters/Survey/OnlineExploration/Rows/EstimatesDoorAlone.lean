module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorPairs

@[expose] public section

/-!
# Online exploration, variant `estimates`: a run of open cuts right behind an inner `into` cut, up to a node, at `ϑ = 2`, for any length and any depth

Hub task #7646 (continues #7639, `EstimatesDoorPairs`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  Item (1) of the task is proved in full, with the theorems for trees and levels.  **Item (2), a run with a single link at both ends, is not proved.**  No statement of this file is in the paper.

A cut is *open* if it is full, a pair or has three links (`ThreeOpen`).  A *door* is a port at which a part with two ports is entered by a single link, or a port right behind an inner `into` cut (right before an inner `out` cut) without a link of its own.  A *run* has the parts `0, …, N`: part `0` has the door `p 0`, part `N` is a node, and its
cuts are open.  `o` is the lower end of the cuts, `t = 2 (1 + 10^-10) o` the upper end.  Part `i` costs `L i` more on a round trip and `g i` less on a walk; offline, a closed tour that joins its ports costs `κ i` more than a walk.

## Results

1. **The run is a block without a loss** (`doorAlone_run`): for any `N ≥ 2` and parts of any depth, a run from a door without a link to a node is a `OneSidedMixBlock` with reserve `0`.  `EstimatesDoorPairs.doorPairs_tail` lacks `9/20 o` here.
2. **Rows** (`doorAlone_good`): of the three conditions of `DoorPairsOrder` only `once` is left (`DoorAloneOrder`).  So a run may begin right behind an inner `into` cut and end at a node, or begin at a node and end right before an inner `out` cut, at every length, any number of times in a row.
3. **Trees and levels** (`doorAlone_tree`, `doorAlone_levels`): `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on all of them, at any depth and any growth `≥ 9/5`.  Every tree of `EstimatesDoorPairs` is one of them (`doorAlone_tree_pairs`).
4. **The new rows exist** (`doorAlone_into`, `doorAlone_outward`, `doorAlone_exists`): for all lengths of the runs and at every depth; they are no patterns of `EstimatesDoorPairs`.
5. **No family of these instances proves row E2 at `ϑ = 2`** (`doorAlone_no_family`).

## Why it works

*Home to the door.*  While all parts are critical, `t - o ≤ L + g`, the robot uses one fixed port of each part, and a cut costs at most `t`.  At the first part that is not critical a round trip lets it come from both ports; this costs at most `o` (`doorAlone_back`).  At the node it sees the links to both ports and takes the least one, which gains `o`.

*Round trips.*  From the door they cost at most `t - o` in every cut more than twice the least links, and no constant (`doorAlone_circle`).  From the node there is a constant.  It is only `2 (t - 2 o)`, if the offline bound counts the last cut with the cap `2 o` (`doorAlone_from_node`), and about `2/5 o` with the cap `9/5 o` of `missLow`.

*The constant.*  A part gains at least `2/10^5 o`, up to `23/10^11 o`, and this pays for its cut.  So a constant must come from somewhere else.  One of three things holds.

* Some part is shorter than about a cut.  Then it gains `19/10^6 o` more (`doorAlone_gain_short`), and this pays for the constant `2/5 o`.
* Some `κ i ≤ o/10^4`.  Then this part gains almost `10^-5 o` more (`doorAlone_gain_low`), and the cap `2 o` is used (`doorAlone_near`).
* All `κ i ≥ 0`, and `κ 0 ≥ o/10^4`.  Then the robot walks once through every part, and gains `2/10^4 o` in both directions (`doorAlone_straight`).  Offline, `doorAloneTour` counts the first cut at `min (o + o/10^4)` of the links at `q 0`: a tour that uses a link at the door `p 0` there has to join the ports of part `0`, or to pay for more passages.

*Long runs.*  From `N = 32000` on the small errors add up.  If many parts do not fit (`rowLengthsLoss`), they pay.  Else, if many cuts are full, their bonus pays.  Else `doorWalks_long` gains `149/10000 o` in every cut (`doorAlone_long`).

*The row.*  The proof goes from the last part to the first.  A single link has the reserve `6/10^5 o`; a run between two nodes is `doorAny_run`; a run between a door and a node needs no reserve.  By `once` no run has a door at both ends.

## Status

"Run" is: `DoorRunsCuts`, all cuts open, parts `MixedRun` with nodes in `B`, `p N = q N`.  "Run of pieces" is: `DoorRunsLayout`, all cuts open, `N ≥ 2`, parts with `OneSidedMixInv` and `OneSidedMixPiece`, `g N = 0`, `κ N = 0`.  "Layout" is `DoorRunsLayout`.

| Source | Lean | Status |
|---|---|---|
| (none) the row of the plans | `doorAlone_core` | PROVED (hypotheses: `DoorRunsCuts`, parts `MixedRun` with nodes in `B`) |
| (none) the budget of the way home, one part more | `doorAlone_back_succ` | PROVED (no hypothesis) |
| (none) home from part `i` to the door, from one port or from both | `doorAlone_back` | PROVED (hypotheses: run, without `p N = q N`; `i < N`) |
| (none) from the node to the door; from the door to the node; no constant lost | `doorAlone_home`, `doorAlone_out` | PROVED (hypotheses: run; for the first `0 < N`; for the second the cuts may have all kinds of `DoorRunsCuts`) |
| (none) the caps `9/5 o` and `2 o`; lower bounds of a cut | `doorAlone_caps`, `doorAlone_cut_ge`, `doorAlone_node_cut` | PROVED (hypotheses: `0 < o`; `m` at most the cap, `2 o` and all links of the cut; for the third `p 0 = q 0`, `2 o ≤ t`, a least link at the node, at most `t`) |
| (none) what a cut costs there and back: sum; least links | `doorAlone_cut_sum`, `doorAlone_least` | PROVED (hypotheses: `j < N`, `0 < o`; for the second `DoorRunsCuts`, parts `MixedRun` in `B`, `i < N`, weights in the intervals, least links at the two ports) |
| (none) round trip from the door, no constant | `doorAlone_circle` | PROVED (hypotheses: run; the cuts may have all kinds of `DoorRunsCuts`) |
| (none) round trip from a node to a last part with two ports; from the node of a run | `doorAlone_reach`, `doorAlone_from_node` | PROVED (hypotheses: run, for the first without `p N = q N`, but `p 0 = q 0`; `0 < N`) |
| (none) round trip from the door with the bonus of full cuts, `2 o` more | `doorAlone_circle_bonus`, `doorAlone_rest_sum` | PROVED (hypotheses: run; none for the second) |
| (none) both round trips of a run | `doorAlone_trips` | PROVED (hypotheses: run; `0 < N`; `C` at least one of the two constants; `f` at least the cost with `C`) |
| (none) the first cut of the longer bound | `doorAlone_first_least`, `doorAlone_first_ge` | PROVED (hypotheses: `0 < o`; `2 τ ≤ o`, `2 o ≤ t`, a least link at `q 0` in `[o, t]`; for the second `0 ≤ τ`, links at `q 0` at least `o`) |
| (none) straight walks through all parts, with a gain of `2 τ` | `doorAlone_keep_succ`, `doorAlone_pass`, `doorAlone_keep_back`, `doorAlone_keep_home`, `doorAlone_keep_out` | PROVED (hypotheses: none for the first; for the second a plan from the next part on; else run, for `doorAlone_keep_back` without `p N = q N`; `N = n + 2`, `0 ≤ τ`, `2 τ ≤ o`) |
| (none) the longer row: frame, cuts, numbers, ports, walks | `doorAlone_walk_ge`, `doorAlone_frame`, `doorAlone_cut_up`, `doorAlone_num_up`, `doorAlone_ports` | PROVED (hypotheses: layout, ports in the parts, cap at least `9/5 o`; for the first the parts of the longer row are `ClosedPart`, weights in the intervals, an odd use) |
| (none) an offline walk costs at least `missLow`, with any cap `≥ 9/5 o` | `doorAlone_low_walk` | PROVED (hypotheses: layout, parts `ClosedPart` with `κ i ≥ -o`, weights in the intervals, an odd use) |
| (none) an offline walk costs at least `doorAloneTour` | `doorAlone_tour_walk` | PROVED (hypotheses: the same, with `κ i ≥ 0` and `κ 0 ≥ τ`) |
| (none) `doorAloneTour` against other numbers, `missLow` and the first cut | `doorAlone_tour_shift`, `doorAlone_tour_low`, `doorAlone_tour_ge` | PROVED (hypotheses: none for the first; else layout, ports in the parts, `0 ≤ τ`, weights in the intervals; for the third `N = n + 1`, `2 τ ≤ o`) |
| (none) the gain of one part, and of all parts | `doorAlone_gain`, `doorAlone_gain_short`, `doorAlone_gain_low`, `doorAlone_gain_lack`, `doorAlone_sum_one` | PROVED (hypotheses: `0 < o`, `OneSidedMixInv`; for the second `L ≤ (1 - 5/10^5) o`; for the third `κ ≤ o/10^4`; the last is on sums) |
| (none) a long run with few full cuts, as a door block with reserve `0` | `doorAlone_long` | PROVED (hypotheses: run of pieces, without `g N = 0`; `N ≥ 30000`, two ports at the parts before the last, bonus sum `≤ (N + 1) / 8000`, sum of `rowLengthsLoss` `≤ (N + 1) o / 400`) |
| (none) a door block without a loss is a block of a row | `doorAlone_block` | PROVED (hypotheses: `0 < o`, `DoorPairsBlock` with reserve `≥ 0`) |
| (none) a block from the plans of a run and one offline bound | `doorAlone_make` | PROVED (hypotheses: run of pieces, without `g N = 0`, `κ N = 0`; the bounds, numbers and plans named in the statement) |
| (none) sums, bounds and plans for the next three | `doorAlone_band`, `doorAlone_sums`, `doorAlone_low_both`, `doorAlone_low_shift`, `doorAlone_low_plans`, `doorAlone_low_trips`, `doorAlone_join` | PROVED (hypotheses: none for `doorAlone_band` and `doorAlone_low_shift`, and only `κ N = 0` for `doorAlone_join`; layout `X` and parts `W` (invariants and pieces) for `doorAlone_sums`; the same plus a cap `H ≥ 9/5 o`, weights in the intervals and an odd use for `doorAlone_low_both`; the same plus all cuts `ThreeOpen` (`T`), `N ≥ 2`, `g N = 0`, `growthNodes N S ⊆ B` and a bound `hf` on the cost `f` for `doorAlone_low_plans`; the same plus the lower bound `hC` on the constant `C` (two disjuncts, the second using the bonus of the full cuts) for `doorAlone_low_trips`) |
| (none) the three plans as blocks | `doorAlone_light`, `doorAlone_near`, `doorAlone_straight` | PROVED (hypotheses: layout `X`, all cuts `ThreeOpen` (`T`), `N ≥ 2`, parts `W`, `g N = 0` and `κ N = 0`; for `doorAlone_light` the lower bound `hC` on the constant `C` (two disjuncts, the second using the bonus of the full cuts) and the inequalities `c1`, `c2` between the sums over the parts; for `doorAlone_near` the inequalities `c1` and `j`; for the third `N ≤ 100000`, `L i ≥ (1 - 5/10^5) o` and `κ i ≥ 0` for `i < N`, `κ 0 ≥ o/10^4`) |
| (none) **a run from a door without a link to a node: reserve `0`, any length** | `doorAlone_run` | PROVED (hypotheses: layout, open cuts, `N ≥ 2`, parts before the last `OneSidedMixGood` with two ports, the last a single node) |
| (none) the same inside a row, from any port of the first part, also for one part | `doorAlone_port_run`, `doorAlone_door_run` | PROVED (hypotheses: `0 < o`, parts `OneSidedMixGood` with two ports, open cuts with intervals in `[o, t]`, disjoint parts with edges between neighbours at the ports only, all ports of the last part linked to the node `h`) |
| (none) **item (1): a row with `DoorAloneOrder` is a part** | `doorAlone_good`, `doorAlone_sound` | PROVED (hypotheses: `DoorPairsLayout DoorAloneOrder`, `OneSidedMixSpan`, parts `OneSidedMixGood`; none for the second) |
| (none) `DoorPairsOrder` implies `DoorAloneOrder`; the trees | `doorAlone_order`, `doorAlone_tree_pairs` | PROVED (hypotheses: `DoorPairsOrder`; `DoorPairsTree DoorPairsOrder`) |
| (none) **item (1): trees, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorAlone_tree` | PROVED (hypothesis: `DoorPairsTree DoorAloneOrder`) |
| (none) **item (1): levels** | `doorAlone_levels` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `DoorPairsLevels DoorAloneOrder`) |
| (none) the new patterns, and that they are new | `doorAlone_into`, `doorAlone_outward` | PROVED (hypotheses: first and last cut full, one inner cut `j` `into` (`out`), all others open; new if `j + 2 ≤ M` (`2 ≤ j`)) |
| (none) they occur at every depth and length | `doorAlone_exists` | PROVED (hypotheses: growth as for the levels; the pattern of one of the last two) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorAlone_no_family` | PROVED (hypothesis: every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) item (2): a run with a single link at both ends (`once`) | none | NOT STATED |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* A run with two or more parts and a door at both ends: with a single link at both ends (item (2)), with no link at both ends (from an `into` cut to an `out` cut), or with a single link at one end and none at the other.  This is what `once` excludes.
* Growth below `9/5` from one level to the next.
* Intervals of a cut outside `[o, 2 (1 + 10^-10) o]`, cuts of different weights in one row, and links other than those between the ports of neighbouring parts.
* `ϑ` other than `2`.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorAlone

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

/-! ## The walks -/

section Walk

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ} {k : ℕ → MissKind} {i : ℕ} {a a' x y : V} {w : Sym2 V → ℝ}

omit [DecidableEq V] in
/-- The row that the plans use, for a run whose first part may have two ports. -/
theorem doorAlone_core (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B) :
    ThreeRowCore G B lo hi N S p q A L g Y (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o) := by
  obtain ⟨t0, t1⟩ := doorWalks_band X.pos
  have o0 := X.pos
  exact ⟨fun i hi => P i hi.le, fun i hi a h => hB i hi (by rcases h with rfl | rfl; exacts [(P i hi).memp, (P i hi).memq]), fun _ _ => X.pos, fun _ _ => ⟨t0, by linarith⟩, X.cut, fun i hi a h => X.link hi h,
    fun i hi x y hx hy h => ⟨X.low i hi x y hx hy h, X.high i hi x y hx hy h⟩, fun _ _ => le_rfl⟩

/-- **The budget of the way home from part `i` to the door**: the least links twice, less what the parts `0, …, i` gain. -/
noncomputable def doorAloneBack (G : SimpleGraph V) (p q : ℕ → V) (A L g : ℕ → ℝ) (Y : ℕ → (Sym2 V → ℝ) → ℝ) (o : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), (2 * Y j w - A j / 5000 - o / 5000 - threeGain o (2 * fullCutsBand * o) (L j) (g j)) + ∑ j ∈ Finset.range i, 2 * missCut G p q (9 / 5 * o) (fun _ => o) j w

omit [DecidableEq V] in
theorem doorAlone_back_succ : doorAloneBack G p q A L g Y o (i + 1) w =
    doorAloneBack G p q A L g Y o i w + 2 * missCut G p q (9 / 5 * o) (fun _ => o) i w + (2 * Y (i + 1) w - A (i + 1) / 5000 - o / 5000 - threeGain o (2 * fullCutsBand * o) (L (i + 1)) (g (i + 1))) := by
  unfold doorAloneBack; simp only [Finset.sum_range_succ]; ring

variable (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B)

include X P hB

/-- **Home to the door**, by induction from the door.  As long as all parts are critical, `t - o ≤ L + g`, the robot uses one port of each part and has `t - 2 o` to spare.  At the first part that is not critical it can come from both ports, at the price of `o` for the round trip there. -/
theorem doorAlone_back (T : ∀ i < N, ThreeOpen (k i)) (i : ℕ) (hi' : i < N) :
    (∃ h, (h = p i ∨ h = q i) ∧ GrowthPlan G B (GrowthOk G B lo hi) h (p 0) (growthNodes i S) fun w => doorAloneBack G p q A L g Y o i w - (2 * fullCutsBand * o - 2 * o)) ∨
      ∀ a, (a = p i ∨ a = q i) → GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes i S) fun w => doorAloneBack G p q A L g Y o i w + o := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  have part : ∀ {i} (_ : i ≤ N) {h h' : V} {U : Finset V} {T : (Sym2 V → ℝ) → ℝ} (_ : GrowthPair p q i h h') (_ : ∀ v ∈ growthNodes i S, v ∈ S i ∨ v ∈ U) (_ : GrowthPlan G B (GrowthOk G B lo hi) h (p 0) U T)
      (_ : ∀ w, GrowthOk G B lo hi w → T w + (2 * Y i w - A i / 5000 - o / 5000 - threeGain o (2 * fullCutsBand * o) (L i) (g i)) ≤ doorAloneBack G p q A L g Y o i w),
      (∃ h, (h = p i ∨ h = q i) ∧ GrowthPlan G B (GrowthOk G B lo hi) h (p 0) (growthNodes i S) fun w => doorAloneBack G p q A L g Y o i w - (2 * fullCutsBand * o - 2 * o)) ∨
        ∀ a, (a = p i ∨ a = q i) → GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes i S) fun w => doorAloneBack G p q A L g Y o i w + o := by
    intro i hj h h' U T hp cov F hT
    have Q := P i hj
    obtain ⟨w1, w2⟩ := doorWalks_run_walk Q
    have walk : GrowthPlan G B (GrowthOk G B lo hi) h' h (S i) fun w => 2 * Y i w - A i / 5000 - g i := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have round : GrowthPlan G B (GrowthOk G B lo hi) h h (S i) fun w => 2 * Y i w - A i / 5000 + L i := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Q.loop; exact Q.pool]
    have g0 : 0 ≤ g i := by have := Q.posW; unfold threeW at this; linarith
    have L0 := Q.posL
    by_cases c : 2 * fullCutsBand * o - o ≤ L i + g i
    · refine Or.inl ⟨h', hp.right, walk.seq (U₂ := U) (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) cov⟩
      have := hT w hw.1
      have e : threeGain o (2 * fullCutsBand * o) (L i) (g i) = g i - (2 * fullCutsBand * o - 2 * o) - o / 5000 := by unfold threeGain; rw [max_eq_left (by linarith)]
      rw [e] at this; linarith
    · have c := not_le.1 c
      have e : threeGain o (2 * fullCutsBand * o) (L i) (g i) + o / 5000 + L i ≤ o ∧ threeGain o (2 * fullCutsBand * o) (L i) (g i) + o / 5000 - g i ≤ o := by
        unfold threeGain
        rcases max_choice (g i - (2 * fullCutsBand * o - 2 * o)) ((4 * o - 2 * fullCutsBand * o + g i - 2 * L i) / 3) with e | e <;> rw [e] <;> constructor <;> linarith
      refine Or.inr fun a ha => ?_
      rcases miss_port hp ha with rfl | rfl
      · refine round.seq (U₂ := U) (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) cov
        linarith [hT w hw.1]
      · refine walk.seq (U₂ := U) (fun _ => F.mono (fun _ h => h.1) subset_rfl fun w hw => ?_) cov
        linarith [hT w hw.1]
  induction i with
  | zero =>
    refine part hi'.le (h := p 0) (h' := q 0) (U := ∅) (T := fun _ => 0) (Or.inl ⟨rfl, rfl⟩) (fun v hv => Or.inl (by simpa [growthNodes] using hv)) (growth_stay (R.mem 0 hi'.le _ (Or.inl rfl)) (by simp) fun _ _ => le_rfl) fun w _ => ?_
    simp only [doorAloneBack, zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty]; linarith
  | succ i ih =>
    have hN : i < N := by omega
    have low := fun x y hx hy h => R.range i hN x y hx hy h
    rcases ih hN with ⟨h, hh, F⟩ | F
    · obtain ⟨y, hy, hhy⟩ := R.start i hN h hh
      obtain ⟨y', h1⟩ : ∃ y', GrowthPair p q (i + 1) y y' := by rcases hy with rfl | rfl; exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]
      refine part hi'.le h1 (doorWalks_nodes_succ S) (doorRuns_back (R.link hN hh hy hhy) F) fun w hw => ?_
      have l := (R.lim hN hw hh hy hhy).2
      have m := (miss_spec (ω := fun _ => o) (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN hw hx hy hxy).1) (Or.inl ⟨rfl, rfl⟩ : GrowthPair p q i _ _) h1).1
      rw [doorAlone_back_succ]
      beta_reduce at l m ⊢
      linarith
    · refine Or.inr fun a ha => ?_
      refine (doorWalks_back_both (S := S) o0 (T i hN) (X.cut i hN) low (fun a h => R.mem _ hN.le a h) (hB _ hi'.le) (P _ hi'.le) F ha).mono (fun _ h => h) (fun v hv => Finset.mem_union.2 (doorWalks_nodes_succ S v hv)) fun w _ => ?_
      rw [doorAlone_back_succ (i := i)]; linarith

/-- **From the node home to the door**: every part gains as on the way out, and no constant is lost.  At the node the robot sees the links to both ports, and this pays for the round trip at the first part that is not critical. -/
theorem doorAlone_home (T : ∀ i < N, ThreeOpen (k i)) (l : p N = q N) (N0 : 0 < N) :
    GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) fun w => ∑ j ∈ Finset.range N, (2 * Y j w - A j / 5000 - o / 5000 - threeGain o (2 * fullCutsBand * o) (L j) (g j)) +
      ∑ j ∈ Finset.range N, 2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + (2 * Y N w - A N / 5000 - g N) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : M < M + 1 := Nat.lt_succ_self M
  have node := (doorWalks_run_walk (P (M + 1) le_rfl)).1
  rw [← l] at node
  have mN : p (M + 1) ∈ B := R.mem _ le_rfl _ (Or.inl rfl)
  have adj : ∀ x, (x = p M ∨ x = q M) → BranchLink G B x (p (M + 1)) := fun x hx => by
    obtain ⟨y, hy, h⟩ := R.start M hM x hx
    obtain rfl : y = p (M + 1) := hy.elim id fun e => e.trans l.symm
    exact R.link hM hx (Or.inl rfl) h
  have e : ∀ w, ∑ j ∈ Finset.range (M + 1), (2 * Y j w - A j / 5000 - o / 5000 - threeGain o (2 * fullCutsBand * o) (L j) (g j)) + ∑ j ∈ Finset.range (M + 1), 2 * missCut G p q (9 / 5 * o) (fun _ => o) j w =
      doorAloneBack G p q A L g Y o M w + 2 * missCut G p q (9 / 5 * o) (fun _ => o) M w := fun w => by
    unfold doorAloneBack; rw [Finset.sum_range_succ (fun j => 2 * missCut _ _ _ _ _ j w)]; ring
  refine (node.seq (c := p 0) (U := growthNodes (M + 1) S) (U₂ := growthNodes M S) (C := fun w => (2 * Y (M + 1) w - A (M + 1) / 5000 - g (M + 1)) + (doorAloneBack G p q A L g Y o M w + 2 * missCut G p q (9 / 5 * o) (fun _ => o) M w))
    (fun ν₀ => ?_) (doorWalks_nodes_succ S)).mono (fun _ h => h) subset_rfl fun w _ => by rw [e]; linarith
  have m := fun {w} (hw : GrowthOk G B lo hi w) => miss_spec (ω := fun _ => o) (R.pos M hM) (R.cap M hM) (fun hx hy hxy => (R.lim hM hw hx hy hxy).1) (Or.inl ⟨rfl, rfl⟩ : GrowthPair p q M _ _) (Or.inl ⟨rfl, rfl⟩ : GrowthPair p q (M + 1) _ _)
  have lim := fun {w} (hw : GrowthOk G B lo hi w) x hx => R.lim hM hw hx (Or.inl rfl) (adj x hx).1
  rcases doorAlone_back X P hB T M hM with ⟨h, hh, F⟩ | F
  · refine growth_cross ⟨(adj h hh).1.symm, mN, (adj h hh).2.1⟩ fun _ => F.mono (fun _ h => h.1.1) subset_rfl fun w hw => ?_
    have a1 := (lim hw.1.1 h hh).2
    have a2 := (m hw.1.1).1
    rw [Sym2.eq_swap (a := p (M + 1))]
    beta_reduce at a1 a2 ⊢; linarith
  · refine growth_look mN fun ν => ?_
    obtain ⟨u, u', hu, near⟩ : ∃ u u', GrowthPair p q M u u' ∧ ν s(p (M + 1), u) ≤ ν s(p (M + 1), u') := by
      rcases le_total (ν s(p (M + 1), p M)) (ν s(p (M + 1), q M)) with h | h
      exacts [⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩, ⟨_, _, Or.inr ⟨rfl, rfl⟩, h⟩]
    refine growth_cross ⟨(adj u hu.left).1.symm, mN, (adj u hu.left).2.1⟩ fun _ => (F u hu.left).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, -⟩, hν⟩, -⟩ := hw
    rw [← hν _ (Sym2.mem_mk_left _ u), ← hν _ (Sym2.mem_mk_left _ u'), Sym2.eq_swap (a := p (M + 1)), Sym2.eq_swap (a := p (M + 1)) (b := u')] at near
    have a1 := lim hw u hu.left
    have all : ∀ x, (x = p M ∨ x = q M) → w s(u, p (M + 1)) ≤ w s(x, p (M + 1)) := fun x hx => by
      rcases miss_port hu hx with rfl | rfl
      exacts [le_rfl, near]
    have a2 : 9 / 5 * o ≤ missCut G p q (9 / 5 * o) (fun _ => o) M w ∨ w s(u, p (M + 1)) ≤ missCut G p q (9 / 5 * o) (fun _ => o) M w := by
      rcases (m hw).2 with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr (h ▸ all _ (Or.inl rfl))
      · exact Or.inr (by rw [h, ← l]; exact all _ (Or.inl rfl))
      · exact Or.inr (h ▸ all _ (Or.inr rfl))
      · exact Or.inr (by rw [h, ← l]; exact all _ (Or.inr rfl))
    rw [Sym2.eq_swap (a := p (M + 1))]
    beta_reduce at a1 ⊢
    rcases a2 with h | h <;> linarith

/-- **From the door to the node**: the plan of `ThreeRowCore.onward`. -/
theorem doorAlone_out (l : p N = q N) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) fun w => ∑ j ∈ Finset.range N, (2 * Y j w - A j / 5000 - o / 5000 - threeGain o (2 * fullCutsBand * o) (L j) (g j)) +
      ∑ j ∈ Finset.range N, 2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + (2 * Y N w - A N / 5000 - g N) := by
  have st : ThreeRowStop G B lo hi N S p q A g Y (p N) := fun a ha => by
    have W := doorWalks_run_walk (P N le_rfl)
    rcases ha with rfl | rfl
    · have := W.1
      rwa [← l] at this
    · exact W.2
  refine ((doorAlone_core X P hB).onward st N 0 (by omega) _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => ?_
  simp only [threeRowOn, ← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

end Walk

/-! ## The round trips -/

section Trips

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ} {k : ℕ → MissKind} {i j : ℕ} {a a' x y : V} {w : Sym2 V → ℝ}

omit [DecidableEq V] in
/-- With the cap `2 o` a cut counts at most `o/5` more than with the cap `9/5 o`. -/
theorem doorAlone_caps (o0 : 0 < o) : missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ missCut G p q (2 * o) (fun _ => o) i w ∧ missCut G p q (2 * o) (fun _ => o) i w ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w + o / 5 := by
  unfold missCut firstCut mixedCap
  rw [min_eq_left (by linarith : 9 / 5 * o ≤ 2 * o), min_self]
  refine ⟨min_le_min le_rfl (by linarith), ?_⟩
  rcases min_choice (growthCut p q i (missWeight G (2 * o) w)) (9 / 5 * o) with e | e <;> rw [e]
  · linarith [min_le_left (growthCut p q i (missWeight G (2 * o) w)) (2 * o)]
  · linarith [min_le_right (growthCut p q i (missWeight G (2 * o) w)) (2 * o)]

omit [DecidableEq V] in
/-- A cut counts at least `m` offline, if all its links do and `m` is at most `H` and `2 o`. -/
theorem doorAlone_cut_ge {H m : ℝ} (h1 : m ≤ H) (h2 : m ≤ 2 * o) (h : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → m ≤ w s(x, y)) : m ≤ missCut G p q H (fun _ => o) i w := by
  have one : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → m ≤ missWeight G (2 * o) w s(x, y) := fun x y hx hy => by
    by_cases a : G.Adj x y
    · rw [missWeight_adj a]; exact h x y hx hy a
    · rw [missWeight_not a]; exact h2
  unfold missCut firstCut growthCut mixedCap
  exact le_min (le_min (le_min (one _ _ (Or.inl rfl) (Or.inl rfl)) (one _ _ (Or.inl rfl) (Or.inr rfl))) (le_min (one _ _ (Or.inr rfl) (Or.inl rfl)) (one _ _ (Or.inr rfl) (Or.inr rfl)))) (le_min h1 h2)

omit [DecidableEq V] in
/-- At a node, twice the least link costs at most `2 (t - 2 o)` more than the cut with the cap `2 o` counts twice. -/
theorem doorAlone_node_cut {t : ℝ} (ha : a = p 0) (e0 : p 0 = q 0) (ht : 2 * o ≤ t) (x1 : w s(a, x) ≤ t) (n1 : ∀ v, (v = p (0 + 1) ∨ v = q (0 + 1)) → G.Adj a v → w s(a, x) ≤ w s(a, v)) :
    2 * w s(a, x) ≤ 2 * missCut G p q (2 * o) (fun _ => o) 0 w + 2 * (t - 2 * o) := by
  have m := doorAlone_cut_ge (G := G) (p := p) (q := q) (i := 0) (w := w) (o := o) (H := 2 * o) (m := min (w s(a, x)) (2 * o)) (min_le_right _ _) (min_le_right _ _) fun u v hu hv huv => by
    obtain rfl : u = a := ha ▸ hu.elim id fun h => h.trans e0.symm
    exact (min_le_left _ _).trans (n1 v hv huv)
  rcases min_choice (w s(a, x)) (2 * o) with e | e <;> rw [e] at m <;> linarith

/-- What cut `i` may cost there and back.  Cut `j` is the last one that is no pair, seen from the node; there any two links are paid.  If `j ≠ 0`, the robot uses its least link at the node twice. -/
noncomputable def doorAloneCut (G : SimpleGraph V) (p q : ℕ → V) (o : ℝ) (j i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  2 * missCut G p q (9 / 5 * o) (fun _ => o) i w + (2 * fullCutsBand * o - o) + (if i = j then (if j = 0 then 0 else 2 * fullCutsBand * o - o) else 0) + if i = 0 then (if j = 0 then 0 else (2 * (missCut G p q (2 * o) (fun _ => o) 0 w - missCut G p q (9 / 5 * o) (fun _ => o) 0 w) + 2 * (2 * fullCutsBand * o - 2 * o)) - (2 * fullCutsBand * o - o)) else 0

omit [DecidableEq V] in
theorem doorAlone_cut_sum (hj : j < N) (o0 : 0 < o) : ∑ i ∈ Finset.range N, doorAloneCut G p q o j i w ≤ ∑ i ∈ Finset.range N, 2 * missCut G p q (9 / 5 * o) (fun _ => o) i w + N * (2 * fullCutsBand * o - o) + (2 * (missCut G p q (2 * o) (fun _ => o) 0 w - missCut G p q (9 / 5 * o) (fun _ => o) 0 w) + 2 * (2 * fullCutsBand * o - 2 * o)) := by
  obtain ⟨t0, -⟩ := doorWalks_band o0
  have c := (doorAlone_caps (G := G) (p := p) (q := q) (i := 0) (w := w) o0).1
  simp only [doorAloneCut, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hj, (by omega : 0 < N), ite_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  split_ifs <;> linarith

variable (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B)

include X P hB

omit [DecidableEq V] in
/-- The least link of a cut, seen from the least links at its two ports. -/
theorem doorAlone_least (hN : i < N) (hw : GrowthOk G B lo hi w) (h : GrowthPair p q i a a') (n1 : ∀ v, (v = p (i + 1) ∨ v = q (i + 1)) → G.Adj a v → w s(a, x) ≤ w s(a, v)) (n2 : ∀ v, (v = p (i + 1) ∨ v = q (i + 1)) → G.Adj a' v → w s(a', y) ≤ w s(a', v)) :
    o ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w ∧ (9 / 5 * o ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w ∨ w s(a, x) ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w ∨ w s(a', y) ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w) := by
  have R := doorAlone_core X P hB
  obtain ⟨m, l⟩ := miss_spec (ω := fun _ => o) (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN hw hx hy hxy).1) h (b := p (i + 1)) (b' := q (i + 1)) (Or.inl ⟨rfl, rfl⟩)
  refine ⟨m, ?_⟩
  rcases l with l | ⟨l, e⟩ | ⟨l, e⟩ | ⟨l, e⟩ | ⟨l, e⟩
  exacts [Or.inl l, Or.inr (Or.inl (e ▸ n1 _ (Or.inl rfl) l)), Or.inr (Or.inl (e ▸ n1 _ (Or.inr rfl) l)), Or.inr (Or.inr (e ▸ n2 _ (Or.inl rfl) l)), Or.inr (Or.inr (e ▸ n2 _ (Or.inr rfl) l))]

/-- **A round trip from the door**, against the least links: at most `t - o` more in every cut, and no constant. -/
theorem doorAlone_circle (l : p N = q N) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ j ∈ Finset.range (N + 1), (2 * Y j w - A j / 5000 - g j) + ∑ j ∈ Finset.range N, (2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + (2 * fullCutsBand * o - o)) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  have row : DoorRunsRow G B lo hi N S p q (fun j w => 2 * Y j w - A j / 5000 - g j) (fun j w => 2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + (2 * fullCutsBand * o - o)) ((2 * fullCutsBand * o + o) / 2) := by
    refine ⟨fun i hi {a a'} h => ?_, R.mem, R.start, fun i hi w hw a a' h y y' hy hy' h1 h2 n1 n2 => ?_⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(doorWalks_run_walk (P i hi)).1, (doorWalks_run_walk (P i hi)).2]
    · obtain ⟨x0, x1⟩ := R.lim hi hw h.left hy h1
      obtain ⟨z0, z1⟩ := R.lim hi hw h.right hy' h2
      obtain ⟨m, c⟩ := doorAlone_least X P hB hi hw h n1 n2
      rcases c with c | c | c <;> refine ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩
  exact row.circle l

/-- **A round trip from a node to a last part with two ports**: only `2 (t - 2 o)` more than `t - o` in every cut, if the offline bound counts the first cut with the cap `2 o`; that is at most `2 t - 18/5 o` with the cap `9/5 o`.  Compare `doorWalks_reach`, which has `4 o`, but counts the bonus of the full cuts. -/
theorem doorAlone_reach (T : ∀ i < N, ThreeOpen (k i)) (e0 : p 0 = q 0) (N0 : 0 < N) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => ∑ j ∈ Finset.range (N + 1), (2 * Y j w - A j / 5000 - g j) +
      (∑ j ∈ Finset.range N, 2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + N * (2 * fullCutsBand * o - o) + (2 * (missCut G p q (2 * o) (fun _ => o) 0 w - missCut G p q (9 / 5 * o) (fun _ => o) 0 w) + 2 * (2 * fullCutsBand * o - 2 * o))) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  have np : k 0 ≠ .pair := fun h => by
    have c := X.cut 0 N0
    rw [h] at c
    obtain ⟨u, u', b, b', h1, h2, h3, h4, h5, h6⟩ := c
    obtain rfl : u = u' := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact e0; exact e0.symm]
    exact h5 h4
  obtain ⟨j, hj, hjk, after⟩ : ∃ j < N, k j ≠ .pair ∧ ∀ i, j < i → i < N → k i = .pair := by
    classical
    have hs : ((Finset.range N).filter fun i => k i ≠ .pair).Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 N0, np⟩⟩
    obtain ⟨j, h1, h2⟩ := Finset.exists_max_image _ id hs
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    refine ⟨j, Finset.mem_range.1 h3, h4, fun i hi hi' => by_contra fun hn => ?_⟩
    have := h2 i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi', hn⟩)
    simp only [id] at this
    omega
  have row : DoorRunsRow G B lo hi N S p q (fun j w => 2 * Y j w - A j / 5000 - g j) (doorAloneCut G p q o j) ((2 * fullCutsBand * o + o) / 2) := by
    refine ⟨fun i hi {a a'} h => ?_, R.mem, R.start, fun i hi w hw a a' h y y' hy hy' h1 h2 n1 n2 => ?_⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(doorWalks_run_walk (P i hi)).1, (doorWalks_run_walk (P i hi)).2]
    · obtain ⟨x0, x1⟩ := R.lim hi hw h.left hy h1
      obtain ⟨z0, z1⟩ := R.lim hi hw h.right hy' h2
      obtain ⟨m, c⟩ := doorAlone_least X P hB hi hw h n1 n2
      unfold doorAloneCut
      by_cases i0 : i = 0
      · subst i0
        obtain rfl : a = a' := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact e0; exact e0.symm]
        have e : w s(a, y) = w s(a, y') := le_antisymm (n1 _ hy' h2) (n2 _ hy h1)
        have nd := doorAlone_node_cut (G := G) (p := p) (q := q) (o := o) (x := y) (t := 2 * fullCutsBand * o) (h.left.elim id fun u => u.trans e0.symm) e0 t0 x1 n1
        beta_reduce at nd
        rw [← e] at c z0 z1 ⊢
        split_ifs <;> first | omega | (rcases c with c | c | c <;> refine ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩)
      · split_ifs <;> first | omega | (rcases c with c | c | c <;> refine ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩)
  refine (row.reach e0 X.cut T hj hjk after (fun j0 w hw u u' v v' hu hu' hv hv' h1 h2 => ?_) fun j0 w hw => ?_).mono (fun _ h => h) subset_rfl fun w _ => by linarith [doorAlone_cut_sum (G := G) (p := p) (q := q) (w := w) hj o0]
  · have a1 := (R.lim hj hw hu hv h1).2
    have a2 := (R.lim hj hw hu' hv' h2).2
    have m := (miss_spec (ω := fun _ => o) (R.pos j hj) (R.cap j hj) (fun hx hy hxy => (R.lim hj hw hx hy hxy).1) (Or.inl ⟨rfl, rfl⟩ : GrowthPair p q j _ _) (b := p (j + 1)) (b' := q (j + 1)) (Or.inl ⟨rfl, rfl⟩)).1
    simp only [doorAloneCut, ite_true, ite_eq_right j0]
    beta_reduce at a1 a2 m ⊢
    linarith
  · subst j0
    have all : ∀ v, (v = p (0 + 1) ∨ v = q (0 + 1)) → G.Adj (p 0) v := fun v hv => by
      obtain ⟨x, hx, h⟩ := (closed_open_ends (X.cut 0 hj) (T 0 hj)).2 v hv
      obtain rfl : x = p 0 := hx.elim id fun e => e.trans e0.symm
      exact h
    have h0 : GrowthPair p q 0 (p 0) (p 0) := Or.inl ⟨rfl, e0⟩
    have b1 := (R.lim hj hw (Or.inl rfl) (Or.inl rfl) (all _ (Or.inl rfl))).2
    have b2 := (R.lim hj hw (Or.inl rfl) (Or.inr rfl) (all _ (Or.inr rfl))).2
    obtain ⟨m, l⟩ := miss_spec (ω := fun _ => o) (R.pos 0 hj) (R.cap 0 hj) (fun hx hy hxy => (R.lim hj hw hx hy hxy).1) h0 (b := p (0 + 1)) (b' := q (0 + 1)) (Or.inl ⟨rfl, rfl⟩)
    simp only [doorAloneCut, ite_true, zero_add] at *
    rcases l with l | ⟨-, l⟩ | ⟨-, l⟩ | ⟨-, l⟩ | ⟨-, l⟩ <;> linarith

end Trips

/-! ## The round trips from both ends, with the constants of both kinds of plans -/

section Both

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ}

/-- **A round trip from the door that uses the full cuts**: `2 o` more than `fullCutsRest`, which counts the bonus of every full cut. -/
theorem doorAlone_circle_bonus (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B) (T : ∀ i < N, ThreeOpen (k i)) (l : p N = q N) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * o + fullCutsRest G N p q A g Y o (2 * fullCutsBand * o) k (9 / 5 * o) 0 w := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  have last := fun {a a'} (h : GrowthPair p q N a a') => doorWalks_last_walk (P N le_rfl) h
  have go : ∀ d i, i + d = N → DoorWalksOne G B lo hi N S p q A g Y o (2 * fullCutsBand * o) k (9 / 5 * o) (p 0) (2 * o) i ∧ DoorWalksTwo G B lo hi N S p q A g Y o (2 * fullCutsBand * o) k (9 / 5 * o) (p 0) 0 i := by
    intro d
    induction d with
    | zero =>
      intro i hd
      obtain rfl : i = N := by omega
      have eq : ∀ {a a'}, GrowthPair p q i a a' → a = a' := fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact l; exact l.symm]
      refine ⟨fun a a' h c hc Kn hK U T P => ?_, fun a a' h Kn hK U T EA EB P => ?_⟩
      · obtain rfl := eq h
        obtain rfl : c = a := by rcases hc with h | h <;> exact h
        exact (doorWalks_home last h hK P).mono (fun _ h => h) subset_rfl fun w _ => by linarith
      · obtain rfl := eq h
        exact (doorWalks_home last h hK P.home).mono (fun _ h => h) subset_rfl fun w _ => by linarith
    | succ d ih => exact fun i hd => doorWalks_step R last t1 le_rfl (by linarith) (by omega) (T i (by omega)) (ih (i + 1) (by omega))
  exact doorWalks_start (R.mem 0 (Nat.zero_le _) _ (Or.inl rfl)) (go N 0 (by omega)).1 fun w => le_rfl

omit [DecidableEq V] in
theorem doorAlone_rest_sum : fullCutsRest G N p q A g Y o (2 * fullCutsBand * o) k (9 / 5 * o) 0 w = 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 - ∑ j ∈ Finset.range (N + 1), g j +
    (N * (2 * fullCutsBand * o - o) - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o) := by
  simp only [fullCutsRest, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The reversed row, with its parts, cuts and sums read from the other end; shared by `doorAlone_from_node` and the second branch of `doorAlone_trips`. -/
private theorem doorAlone_rev_setup (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B) (T : ∀ i < N, ThreeOpen (k i)) (l : p N = q N) (N0 : 0 < N) :
    (∃ Z : DoorRunsCuts G lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j)) o (fun j => (k (N - 1 - j)).rev),
      ∃ nr : growthNodes N (fun j => S (N - j)) = growthNodes N S, ∃ T' : ∀ i < N, ThreeOpen (k (N - 1 - i)).rev,
      ∃ P' : ∀ i ≤ N, MixedRun G B lo hi (S (N - i)) (q (N - i)) (p (N - i)) (A (N - i)) (threeW (g (N - i))) (L (N - i)) (Y (N - i)),
      ∃ hB' : ∀ i ≤ N, S (N - i) ⊆ B, ∃ rf : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (N + 1), f (N - j) = ∑ j ∈ Finset.range (N + 1), f j,
      ∃ cf : ∀ w, (∑ j ∈ Finset.range N, missCut G (fun j => q (N - j)) (fun j => p (N - j)) (9 / 5 * o) (fun _ => o) j w = ∑ j ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) j w),
      ∃ rg : (∑ j ∈ Finset.range (N + 1), g (N - j) = ∑ j ∈ Finset.range (N + 1), g j),
      ∃ ra : (∑ j ∈ Finset.range (N + 1), A (N - j) = ∑ j ∈ Finset.range (N + 1), A j),
      ∃ start : q (N - 0) = p N, ∃ bf : (∑ j ∈ Finset.range N, fullCutsBonus (k (N - 1 - j)).rev = ∑ j ∈ Finset.range N, fullCutsBonus (k j)), True) := by
  have Z := X.rev T
  have nr := firstLinks_nodes_rev N S
  have T' : ∀ i < N, ThreeOpen (k (N - 1 - i)).rev := fun i hi => threeOpen_rev (T _ (by omega))
  have P' : ∀ i ≤ N, MixedRun G B lo hi (S (N - i)) (q (N - i)) (p (N - i)) (A (N - i)) (threeW (g (N - i))) (L (N - i)) (Y (N - i)) := fun i _ => by
    have Q := P (N - i) (Nat.sub_le _ _)
    exact ⟨Q.memq, Q.memp, Q.posA, Q.posW, Q.posL, Q.back, Q.thru, Q.pool, Q.loop⟩
  have hB' : ∀ i ≤ N, S (N - i) ⊆ B := fun i _ => hB _ (Nat.sub_le _ _)
  have rf : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (N + 1), f (N - j) = ∑ j ∈ Finset.range (N + 1), f j := fun f => by simpa using Finset.sum_range_reflect f (N + 1)
  have cf : ∀ w, ∑ j ∈ Finset.range N, missCut G (fun j => q (N - j)) (fun j => p (N - j)) (9 / 5 * o) (fun _ => o) j w = ∑ j ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) j w := fun w => by
    rw [← Finset.sum_range_reflect (fun j => missCut G p q (9 / 5 * o) (fun _ => o) j w) N]
    exact Finset.sum_congr rfl fun j hj => doorWalks_cut_rev (Finset.mem_range.1 hj)
  have bf : ∑ j ∈ Finset.range N, fullCutsBonus (k (N - 1 - j)).rev = ∑ j ∈ Finset.range N, fullCutsBonus (k j) := by
    rw [← Finset.sum_range_reflect (fun j => fullCutsBonus (k j)) N]
    exact Finset.sum_congr rfl fun j _ => fullCuts_bonus_rev _
  exact ⟨Z, nr, T', P', hB', rf, cf, rf g, rf A, l.symm, bf, trivial⟩

/-- **A round trip from the node to the door part**: `doorAlone_reach` read from the other end. -/
theorem doorAlone_from_node (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B) (T : ∀ i < N, ThreeOpen (k i)) (l : p N = q N) (N0 : 0 < N) :
    GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) fun w => 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 - ∑ j ∈ Finset.range (N + 1), g j + N * (2 * fullCutsBand * o - o) +
      (2 * (missCut G p q (2 * o) (fun _ => o) (N - 1) w - missCut G p q (9 / 5 * o) (fun _ => o) (N - 1) w) + 2 * (2 * fullCutsBand * o - 2 * o)) := by
  have o0 := X.pos
  obtain ⟨Z, nr, T', P', hB', rf, cf, rg, ra, start, _, _⟩ := doorAlone_rev_setup X P hB T l N0
  have c := doorAlone_reach Z P' hB' T' l.symm N0
  rw [nr] at c
  rw [start] at c
  refine c.mono (fun _ h => h) subset_rfl fun w _ => ?_
  have ry := rf fun j => Y j w
  have rc := cf w
  have r1 := doorWalks_cut_rev (G := G) (p := p) (q := q) (H := 9 / 5 * o) (o := o) (w := w) N0
  have r2 := doorWalks_cut_rev (G := G) (p := p) (q := q) (H := 2 * o) (o := o) (w := w) N0
  simp only [missLow, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Nat.sub_zero] at *
  linarith

/-- **The round trips of a run between a door and a node**, from both ends.  The constant `C` over the least links is about `N o + 2/5 o`, or `N o + 4 o` less the bonus of the full cuts. -/
theorem doorAlone_trips (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B) (T : ∀ i < N, ThreeOpen (k i)) (l : p N = q N) (N0 : 0 < N)
    {C : ℝ} (hC : N * (2 * fullCutsBand * o - o) + (4 * fullCutsBand * o - 18 / 5 * o) ≤ C ∨ N * (2 * fullCutsBand * o - o) - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o + 4 * o ≤ C) {f : (Sym2 V → ℝ) → ℝ}
    (hf : ∀ w, 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 - ∑ j ∈ Finset.range (N + 1), g j + C ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) f := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  constructor
  · rcases hC with hC | hC
    · refine (doorAlone_circle X P hB l).mono (fun _ h => h) subset_rfl fun w _ => le_trans ?_ (hf w)
      simp only [missLow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    · refine (doorAlone_circle_bonus X P hB T l).mono (fun _ h => h) subset_rfl fun w _ => le_trans ?_ (hf w)
      rw [doorAlone_rest_sum]; linarith
  · rcases hC with hC | hC
    · refine (doorAlone_from_node X P hB T l N0).mono (fun _ h => h) subset_rfl fun w _ => le_trans ?_ (hf w)
      have := (doorAlone_caps (G := G) (p := p) (q := q) (i := N - 1) (w := w) o0).2
      linarith
    · obtain ⟨Z, nr, T', P', hB', rf, cf, rg, ra, start, bf, _⟩ := doorAlone_rev_setup X P hB T l N0
      have c := doorWalks_reach (doorAlone_core Z P' hB') (fun {a a'} h => doorWalks_last_walk (p := fun j => q (N - j)) (q := fun j => p (N - j)) (S := fun j => S (N - j)) (A := fun j => A (N - j)) (g := fun j => g (N - j)) (L := fun j => L (N - j)) (Y := fun j => Y (N - j)) (P' N le_rfl) h) t1 N0 l.symm T'
      rw [nr] at c
      rw [start] at c
      refine c.mono (fun _ h => h) subset_rfl fun w _ => le_trans ?_ (hf w)
      rw [doorAlone_rest_sum, bf]
      have ry := rf fun j => Y j w
      have rc := cf w
      simp only [missLow] at *
      linarith

end Both

/-! ## A constant gain, if a round trip in the first part costs the offline walk something -/

section Keep

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o τ : ℝ} {k : ℕ → MissKind} {i n : ℕ} {a a' x y : V} {w : Sym2 V → ℝ}
  {U : Finset V} {F : (Sym2 V → ℝ) → ℝ}

/-- **What the first cut costs offline**, with the round trip in part `0`: the walk leaves part `0` by a link of `q 0`, or it comes back to `p 0`, and then it pays `τ` and any link. -/
noncomputable def doorAloneFirst (G : SimpleGraph V) (p q : ℕ → V) (o τ : ℝ) (w : Sym2 V → ℝ) : ℝ := min (o + τ) (min (missWeight G (4 * o) w s(q 0, p 1)) (missWeight G (4 * o) w s(q 0, q 1)))

omit [DecidableEq V] in
/-- If the robot uses the least link of `q 0`, it pays `2 τ - (t - 2 o)` less than twice this number. -/
theorem doorAlone_first_least {t : ℝ} (o0 : 0 < o) (h1 : 2 * τ ≤ o) (t0 : 2 * o ≤ t) (x0 : o ≤ w s(q 0, y)) (x1 : w s(q 0, y) ≤ t)
    (n : ∀ v, (v = p 1 ∨ v = q 1) → G.Adj (q 0) v → w s(q 0, y) ≤ w s(q 0, v)) : w s(q 0, y) ≤ 2 * doorAloneFirst G p q o τ w + (t - 2 * o) - 2 * τ := by
  have one : ∀ v, (v = p 1 ∨ v = q 1) → w s(q 0, y) ≤ missWeight G (4 * o) w s(q 0, v) ∨ 4 * o ≤ missWeight G (4 * o) w s(q 0, v) := fun v hv => by
    by_cases h : G.Adj (q 0) v
    · rw [missWeight_adj h]; exact Or.inl (n v hv h)
    · rw [missWeight_not h]; exact Or.inr le_rfl
  have a := one _ (Or.inl rfl)
  have b := one _ (Or.inr rfl)
  unfold doorAloneFirst
  rcases min_choice (o + τ) (min (missWeight G (4 * o) w s(q 0, p 1)) (missWeight G (4 * o) w s(q 0, q 1))) with e | e <;> rw [e]
  · linarith
  · rcases min_choice (missWeight G (4 * o) w s(q 0, p 1)) (missWeight G (4 * o) w s(q 0, q 1)) with e | e <;> rw [e]
    · rcases a with a | a <;> linarith
    · rcases b with b | b <;> linarith

omit [DecidableEq V] in
theorem doorAlone_first_ge (o0 : 0 < o) (h0 : 0 ≤ τ) (n : ∀ v, (v = p 1 ∨ v = q 1) → G.Adj (q 0) v → o ≤ w s(q 0, v)) : o ≤ doorAloneFirst G p q o τ w := by
  have one : ∀ v, (v = p 1 ∨ v = q 1) → o ≤ missWeight G (4 * o) w s(q 0, v) := fun v hv => by
    by_cases h : G.Adj (q 0) v
    · rw [missWeight_adj h]; exact n v hv h
    · rw [missWeight_not h]; linarith
  exact le_min (by linarith) (le_min (one _ (Or.inl rfl)) (one _ (Or.inr rfl)))

/-- **The budget between the door and part `n + 1`**, if the robot walks once through every part: `t - 2 o` for every cut, against `doorAloneFirst` at the first cut. -/
noncomputable def doorAloneKeep (G : SimpleGraph V) (p q : ℕ → V) (A g : ℕ → ℝ) (Y : ℕ → (Sym2 V → ℝ) → ℝ) (o τ : ℝ) (n : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 2), (2 * Y j w - A j / 5000 - g j) + (2 * doorAloneFirst G p q o τ w + (2 * fullCutsBand * o - 2 * o)) + ∑ j ∈ Finset.range n, (2 * missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w + (2 * fullCutsBand * o - 2 * o))

omit [DecidableEq V] in
theorem doorAlone_keep_succ : doorAloneKeep G p q A g Y o τ (n + 1) w =
    doorAloneKeep G p q A g Y o τ n w + (2 * missCut G p q (9 / 5 * o) (fun _ => o) (n + 1) w + (2 * fullCutsBand * o - 2 * o)) + (2 * Y (n + 2) w - A (n + 2) / 5000 - g (n + 2)) := by
  unfold doorAloneKeep; rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ n]; ring

variable (X : DoorRunsCuts G lo hi N S p q o k) (P : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i)) (hB : ∀ i ≤ N, S i ⊆ B)

include P in
/-- One part and the cut behind it, on the way home. -/
theorem doorAlone_pass (hi' : i + 1 ≤ N) (h : GrowthPair p q (i + 1) a a') (l : BranchLink G B x a') (R : GrowthPlan G B (GrowthOk G B lo hi) x (p 0) U F) (cov : ∀ v ∈ growthNodes (i + 1) S, v ∈ S (i + 1) ∨ v ∈ U) :
    GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes (i + 1) S) fun w => (2 * Y (i + 1) w - A (i + 1) / 5000 - g (i + 1)) + (w s(x, a') + F w) := by
  have walk : GrowthPlan G B (GrowthOk G B lo hi) a a' (S (i + 1)) fun w => 2 * Y (i + 1) w - A (i + 1) / 5000 - g (i + 1) := by
    obtain ⟨w1, w2⟩ := doorWalks_run_walk (P (i + 1) hi')
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  exact walk.seq (fun _ => (doorRuns_back l R).mono (fun _ h => h.1) subset_rfl fun w _ => by linarith) cov

include X P hB

/-- **Home from part `n + 1`, with one walk through every part.**  If `q 0` has one link into the row, there is a port from which the robot comes to `q 0` over this link, and it keeps `2 τ`.  If `q 0` has two links, the robot comes home from every port. -/
theorem doorAlone_keep_back (T : ∀ i < N, ThreeOpen (k i)) (h0 : 0 ≤ τ) (h1 : 2 * τ ≤ o) (n : ℕ) (hn : n + 1 ≤ N) :
    (∃ h, (h = p (n + 1) ∨ h = q (n + 1)) ∧ GrowthPlan G B (GrowthOk G B lo hi) h (p 0) (growthNodes (n + 1) S) fun w => doorAloneKeep G p q A g Y o τ n w - 2 * τ) ∨
      ∀ a, (a = p (n + 1) ∨ a = q (n + 1)) → GrowthPlan G B (GrowthOk G B lo hi) a (p 0) (growthNodes (n + 1) S) (doorAloneKeep G p q A g Y o τ n) := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  induction n with
  | zero =>
    have node := (doorWalks_run_walk (P 0 (Nat.zero_le _))).2
    have cov : ∀ v ∈ growthNodes (0 + 1) S, v ∈ S (0 + 1) ∨ v ∈ S 0 := fun v hv => (doorWalks_nodes_succ S v hv).imp id fun h => by simpa [growthNodes] using h
    have e : ∀ w, doorAloneKeep G p q A g Y o τ 0 w = (2 * Y 0 w - A 0 / 5000 - g 0) + (2 * Y 1 w - A 1 / 5000 - g 1) + (2 * doorAloneFirst G p q o τ w + (2 * fullCutsBand * o - 2 * o)) := fun w => by
      simp only [doorAloneKeep, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
    by_cases both : ∀ y, (y = p (0 + 1) ∨ y = q (0 + 1)) → G.Adj (q 0) y
    · refine Or.inr fun a ha => ?_
      obtain ⟨a', h⟩ := oneSided_other ha
      refine (doorAlone_pass P hn h (R.link hn (Or.inr rfl) h.right (both a' h.right)) node cov).mono (fun _ h => h) subset_rfl fun w hw => ?_
      have b := (R.lim hn hw (Or.inr rfl) h.right (both a' h.right)).2
      have c := doorAlone_first_ge (G := G) (p := p) (q := q) (w := w) o0 h0 fun v hv l => (R.lim hn hw (Or.inr rfl) hv l).1
      rw [e]; beta_reduce at b; simp only [zero_add] at *; linarith
    · obtain ⟨y, hy, l⟩ := R.start 0 hn (q 0) (Or.inr rfl)
      obtain ⟨y', h⟩ := oneSided_other hy
      have no : ¬ G.Adj (q 0) y' := fun u => both fun z hz => by rcases miss_port h hz with rfl | rfl <;> assumption
      refine Or.inl ⟨y', h.right, (doorAlone_pass P hn (miss_swap h) (R.link hn (Or.inr rfl) hy l) node cov).mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
      obtain ⟨b0, b⟩ := R.lim hn hw (Or.inr rfl) hy l
      have c := doorAlone_first_least (G := G) (p := p) (q := q) (w := w) o0 h1 t0 b0 b fun v hv l' => by
        rcases miss_port h hv with rfl | rfl
        exacts [le_rfl, absurd l' no]
      rw [e]; simp only [zero_add] at *; linarith
  | succ n ih =>
    have hN : n + 1 < N := by omega
    have cost : ∀ {x a'}, (x = p (n + 1) ∨ x = q (n + 1)) → (a' = p (n + 1 + 1) ∨ a' = q (n + 1 + 1)) → G.Adj x a' → ∀ w, GrowthOk G B lo hi w → w s(x, a') ≤ 2 * missCut G p q (9 / 5 * o) (fun _ => o) (n + 1) w + (2 * fullCutsBand * o - 2 * o) := fun hx hy l w hw => by
      have b := (R.lim hN hw hx hy l).2
      have m := doorAlone_cut_ge (G := G) (p := p) (q := q) (i := n + 1) (w := w) (o := o) (H := 9 / 5 * o) (m := o) (by linarith) (by linarith) fun u v hu hv l => (R.lim hN hw hu hv l).1
      beta_reduce at b; linarith
    rcases ih (by omega) with ⟨h, hh, F⟩ | F
    · obtain ⟨y, hy, l⟩ := R.start (n + 1) hN h hh
      obtain ⟨y', h'⟩ := oneSided_other hy
      refine Or.inl ⟨y', h'.right, (doorAlone_pass P hn (miss_swap h') (R.link hN hh hy l) F (doorWalks_nodes_succ S)).mono (fun _ h => h) subset_rfl fun w hw => ?_⟩
      have := cost hh hy l w hw
      rw [doorAlone_keep_succ]; linarith
    · refine Or.inr fun a ha => ?_
      obtain ⟨a', h⟩ := oneSided_other ha
      obtain ⟨x, hx, l⟩ := (closed_open_ends (X.cut (n + 1) hN) (T _ hN)).2 a' h.right
      refine (doorAlone_pass P hn h (R.link hN hx h.right l) (F x hx) (doorWalks_nodes_succ S)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      have := cost hx h.right l w hw
      rw [doorAlone_keep_succ]; linarith

/-- **From the node home to the door, with the constant gain `2 τ`.**  If the robot can come home from both ports of the last part, the least link of the node gains `o`. -/
theorem doorAlone_keep_home (hN : N = n + 2) (T : ∀ i < N, ThreeOpen (k i)) (l : p N = q N) (h0 : 0 ≤ τ) (h1 : 2 * τ ≤ o) :
    GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) fun w => doorAloneKeep G p q A g Y o τ (n + 1) w - 2 * τ := by
  subst hN
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  have hM : n + 1 < n + 2 := Nat.lt_succ_self _
  have mN : p (n + 2) ∈ B := R.mem _ le_rfl _ (Or.inl rfl)
  have adj : ∀ x, (x = p (n + 1) ∨ x = q (n + 1)) → BranchLink G B x (p (n + 2)) := fun x hx => by
    obtain ⟨y, hy, h⟩ := R.start (n + 1) hM x hx
    obtain rfl : y = p (n + 2) := hy.elim id fun e => e.trans l.symm
    exact R.link hM hx (Or.inl rfl) h
  have lim := fun {w} (hw : GrowthOk G B lo hi w) x hx => R.lim hM hw hx (Or.inl rfl) (adj x hx).1
  rcases doorAlone_keep_back X P hB T h0 h1 n (by omega) with ⟨h, hh, F⟩ | F
  · have ll := adj h hh
    rw [l] at ll
    refine (doorAlone_pass P le_rfl (Or.inl ⟨rfl, rfl⟩) ll F (doorWalks_nodes_succ S)).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have b := (lim hw h hh).2
    have m := doorAlone_cut_ge (G := G) (p := p) (q := q) (i := n + 1) (w := w) (o := o) (H := 9 / 5 * o) (m := o) (by linarith) (by linarith) fun u v hu hv l => (R.lim hM hw hu hv l).1
    rw [doorAlone_keep_succ, ← l]; beta_reduce at b; linarith
  · have node := (doorWalks_run_walk (P (n + 2) le_rfl)).1
    rw [← l] at node
    refine node.seq (U₂ := growthNodes (n + 1) S) (fun ν₀ => growth_look mN fun ν => ?_) (doorWalks_nodes_succ S)
    obtain ⟨u, u', hu, near⟩ : ∃ u u', GrowthPair p q (n + 1) u u' ∧ ν s(p (n + 2), u) ≤ ν s(p (n + 2), u') := by
      rcases le_total (ν s(p (n + 2), p (n + 1))) (ν s(p (n + 2), q (n + 1))) with h | h
      exacts [⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩, ⟨_, _, Or.inr ⟨rfl, rfl⟩, h⟩]
    refine growth_cross ⟨(adj u hu.left).1.symm, mN, (adj u hu.left).2.1⟩ fun _ => (F u hu.left).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, -⟩, hν⟩, -⟩ := hw
    rw [← hν _ (Sym2.mem_mk_left _ u), ← hν _ (Sym2.mem_mk_left _ u'), Sym2.eq_swap (a := p (n + 2)), Sym2.eq_swap (a := p (n + 2)) (b := u')] at near
    obtain ⟨b0, b⟩ := lim hw u hu.left
    have m := doorAlone_cut_ge (G := G) (p := p) (q := q) (i := n + 1) (w := w) (o := o) (H := 9 / 5 * o) (m := min (w s(u, p (n + 2))) (9 / 5 * o)) (min_le_right _ _) ((min_le_right _ _).trans (by linarith)) fun x v hx hv _ => by
      obtain rfl : v = p (n + 2) := hv.elim id fun e => e.trans l.symm
      refine (min_le_left _ _).trans ?_
      rcases miss_port hu hx with rfl | rfl
      exacts [le_rfl, near]
    rw [Sym2.eq_swap (a := p (n + 2)), doorAlone_keep_succ]
    rcases min_choice (w s(u, p (n + 2))) (9 / 5 * o) with e | e <;> rw [e] at m <;> linarith

/-- **From the door to the node, with the constant gain `2 τ`**: the robot leaves part `0` by the least link of `q 0`. -/
theorem doorAlone_keep_out (hN : N = n + 2) (l : p N = q N) (h1 : 2 * τ ≤ o) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) fun w => doorAloneKeep G p q A g Y o τ (n + 1) w - 2 * τ := by
  have o0 := X.pos
  obtain ⟨t0, t1⟩ := doorWalks_band o0
  have R := doorAlone_core X P hB
  have N0 : 0 < N := by omega
  have st : ThreeRowStop G B lo hi N S p q A g Y (p N) := fun a ha => by
    have W := doorWalks_run_walk (P N le_rfl)
    rcases ha with rfl | rfl
    · have := W.1
      rwa [← l] at this
    · exact W.2
  refine (doorWalks_run_walk (P 0 (Nat.zero_le _))).1.seq (U₂ := (Finset.Icc 1 N).biUnion S) (fun ν₀ => growth_look (R.mem 0 (Nat.zero_le _) _ (Or.inr rfl)) fun ν => ?_) fun v hv => ?_
  · obtain ⟨y, hy, ly, near⟩ : ∃ y, (y = p (0 + 1) ∨ y = q (0 + 1)) ∧ G.Adj (q 0) y ∧ ∀ v, (v = p (0 + 1) ∨ v = q (0 + 1)) → G.Adj (q 0) v → ν s(q 0, y) ≤ ν s(q 0, v) := by
      obtain ⟨y, hy, ly⟩ := R.start 0 N0 (q 0) (Or.inr rfl)
      obtain ⟨y', h⟩ := oneSided_other hy
      by_cases c : G.Adj (q 0) y' ∧ ν s(q 0, y') ≤ ν s(q 0, y)
      · refine ⟨y', h.right, c.1, fun v hv _ => ?_⟩
        rcases miss_port h hv with rfl | rfl
        exacts [c.2, le_rfl]
      · refine ⟨y, hy, ly, fun v hv lv => ?_⟩
        rcases miss_port h hv with rfl | rfl
        exacts [le_rfl, le_of_not_ge fun u => c ⟨lv, u⟩]
    obtain ⟨y', h⟩ := oneSided_other hy
    refine growth_cross (R.link N0 (Or.inr rfl) hy ly) fun _ => (R.onward st (n + 1) 1 (by omega) y y' h).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, -⟩, hν⟩, -⟩ := hw
    obtain ⟨b0, b⟩ := R.lim N0 hw (Or.inr rfl) hy ly
    have c := doorAlone_first_least (G := G) (p := p) (q := q) (w := w) o0 h1 t0 b0 b fun v hv lv => by
      rw [hν _ (Sym2.mem_mk_left _ _), hν _ (Sym2.mem_mk_left _ _)]; exact near v hv lv
    subst hN
    have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (n + 1)) => show 2 * Y (1 + j) w + 2 * missCut G p q (9 / 5 * o) (fun _ => o) (1 + j) w - A (1 + j) / 5000 - o / 5000 - threeGain o (2 * fullCutsBand * o) (L (1 + j)) (g (1 + j)) ≤
        (2 * Y (j + 1) w - A (j + 1) / 5000 - g (j + 1)) + (2 * missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w + (2 * fullCutsBand * o - 2 * o)) by
      rw [add_comm 1 j]
      have := le_max_left (g (j + 1) - (2 * fullCutsBand * o - 2 * o)) ((4 * o - 2 * fullCutsBand * o + g (j + 1) - 2 * L (j + 1)) / 3)
      unfold threeGain; linarith
    rw [Finset.sum_add_distrib (g := fun j => 2 * missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w + (2 * fullCutsBand * o - 2 * o))] at s
    unfold threeRowOn doorAloneKeep
    rw [Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega, Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ' _ (n + 1)]
    beta_reduce at s ⊢
    linarith
  · rw [growth_nodes_Icc] at hv
    obtain ⟨j, hj, u⟩ := Finset.mem_biUnion.1 hv
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · exact Or.inl u
    · exact Or.inr (Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨j0, (Finset.mem_Icc.1 hj).2⟩, u⟩)

end Keep

/-! ## Offline bounds of the run with a door -/

section Tour

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → ℝ} {Z Zh : ℕ → (Sym2 V → ℝ) → ℝ} {o τ : ℝ} {k : ℕ → MissKind} {n : ℕ} {w : Sym2 V → ℝ} {μ : Sym2 V → ℕ}

/-- **An offline walk from the door to the node is one of the longer row**, less the new link. -/
theorem doorAlone_walk_ge {H' : ℝ} (F : MissFrame (doorRunsGraph G (p 0)) (doorRunsUp o lo) (N + 1) (doorRunsParts S) (doorRunsPort p) (doorRunsPort q) (fun _ => o) (fun _ => o) (doorRunsKind k) H') {X C D : ℕ → (Sym2 (Option V) → ℝ) → ℝ}
    (K : ∀ i ≤ N + 1, ClosedPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsParts S i) (doorRunsPort p i) (doorRunsPort q i) (X i) (C i) (D i)) (m0 : p 0 ∈ growthNodes N S) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (ho : Odd (closedDeg (growthNodes N S) μ (p 0))) :
    closedWalk (doorRunsGraph G (p 0)) (N + 1) (doorRunsPort p) (doorRunsPort q) H' (fun _ => o) X C D (doorRunsUp o w) - o ≤ closedCost (growthNodes N S) μ w := by
  have ne : p 0 ≠ p N := fun e => by
    rw [← e] at U
    exact (Nat.not_even_iff_odd.2 ho) (U.port m0)
  obtain ⟨u1, -⟩ := doorRuns_use (n := 1) m0 one_ne_zero U (fun _ => iff_of_false (by decide) (Nat.not_even_iff_odd.2 ho)) fun e => absurd e ne
  have ok : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [doorRuns_nodes]; exact doorRuns_ok hw
  have low := (closed_row F K).walk _ ok (doorRunsUse (p 0) 1 μ) (by rw [doorRuns_nodes]; exact u1) (by rw [doorRuns_nodes]; exact (doorRuns_deg_none m0).symm ▸ odd_one)
  rw [doorRuns_nodes, doorRuns_cost m0] at low
  push_cast at low
  linarith

variable (X : DoorRunsLayout G lo hi N S p q o k)
include X

omit [DecidableEq V] in
/-- The frame of the longer row, with any cap from `9/5 o` on. -/
theorem doorAlone_frame (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) {H : ℝ} (cap : 9 / 5 * o ≤ H) :
    MissFrame (doorRunsGraph G (p 0)) (doorRunsUp o lo) (N + 1) (doorRunsParts S) (doorRunsPort p) (doorRunsPort q) (fun _ => o) (fun _ => o) (doorRunsKind k) H := by
  have F := X.frame hm
  exact ⟨F.some, F.first, F.last, F.pos, F.cut, F.low, F.apart, F.only, F.heavy, fun _ _ => cap⟩

omit [DecidableEq V] X in
theorem doorAlone_cut_up {H : ℝ} (i : ℕ) : missCut (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) H (fun _ => o) (i + 1) (doorRunsUp o w) = missCut G p q H (fun _ => o) i w := by
  simp only [missCut, firstCut, growthCut, mixedCap, doorRunsPort, doorRuns_missWeight]

omit [DecidableEq V] X in
theorem doorAlone_num_up : ∑ i ∈ Finset.range (N + 1 + 1), doorRunsNum Z i (doorRunsUp o w) = ∑ i ∈ Finset.range (N + 1), Z i w := by
  rw [Finset.sum_range_succ']; simp only [doorRunsNum, doorRuns_down, add_zero]

omit [DecidableEq V] X in
/-- The ports of the longer row. -/
theorem doorAlone_ports (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) : ∀ i ≤ N + 1, doorRunsPort p i ∈ doorRunsParts S i ∧ doorRunsPort q i ∈ doorRunsParts S i := fun i hi => by
  cases i with
  | zero => exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
  | succ i => exact ⟨Finset.mem_map_of_mem _ (hm i (by omega)).1, Finset.mem_map_of_mem _ (hm i (by omega)).2⟩

/-- **The least-link bound for walks, with any cap from `9/5 o` on.**  `doorRuns_off` has it with the cap `9/5 o`. -/
theorem doorAlone_low_walk (hκ : ∀ i ≤ N, -o ≤ κ i) (P : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Z i) (fun w => Z i w + max 0 (κ i)) (fun w => Z i w + κ i)) {H : ℝ} (cap : 9 / 5 * o ≤ H) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (ho : Odd (closedDeg (growthNodes N S) μ (p 0))) : missLow G N p q H (fun _ => o) Z w ≤ closedCost (growthNodes N S) μ w := by
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).memp, (P i hi).memq⟩
  have F := doorAlone_frame X hm cap
  have ok : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [doorRuns_nodes]; exact doorRuns_ok hw
  have o0 := X.pos
  have a := (closed_ge_low (Z := doorRunsNum Z) (X := doorRunsNum Z) (C := doorRunsNum fun i w => Z i w + max 0 (κ i)) (D := doorRunsNum fun i w => Z i w + κ i) F (doorAlone_ports hm) ok fun i hi' => by
    cases i with
    | zero => exact ⟨le_rfl, le_rfl, by simp only [doorRunsNum]; linarith⟩
    | succ i => simp only [doorRunsNum]; exact ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [hκ i (by omega)]⟩).1
  have b := doorAlone_walk_ge F (X := doorRunsNum Z) (C := doorRunsNum fun i w => Z i w + max 0 (κ i)) (D := doorRunsNum fun i w => Z i w + κ i) (fun i hi' => by
    cases i with
    | zero => exact closed_node _
    | succ i => exact doorRuns_part (P i (by omega))) (growth_sub (Nat.zero_le N) S (hm 0 (Nat.zero_le _)).1) hw U ho
  have c := closed_miss_ge F (doorAlone_ports hm) ok (Nat.succ_pos N)
  unfold missLow at a ⊢
  rw [doorAlone_num_up, Finset.sum_range_succ' (fun i => missCut _ _ _ _ _ i _)] at a
  simp only [doorAlone_cut_up] at a
  linarith

omit X in
/-- What the longer row counts for a round trip at part `i`: `τ` at the door part, nothing elsewhere. -/
noncomputable def doorAloneKap (τ : ℝ) (i : ℕ) : ℝ := if i = 1 then τ else 0

omit X [DecidableEq V] in
/-- **The bound `portTour` of the longer row**, less the new link, with a round trip counted at part `0` only. -/
noncomputable def doorAloneTour (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (o τ : ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  portTour (doorRunsGraph G (p 0)) (N + 1) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) o (doorRunsNum Z) (doorAloneKap τ) (doorRunsUp o w) - o

/-- **An offline walk costs at least `doorAloneTour`**, if a round trip in part `0` costs `τ` more than a walk. -/
theorem doorAlone_tour_walk (h1 : τ ≤ κ 0) (hκ : ∀ i ≤ N, 0 ≤ κ i) (P : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Z i) (fun w => Z i w + max 0 (κ i)) (fun w => Z i w + κ i)) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (ho : Odd (closedDeg (growthNodes N S) μ (p 0))) : doorAloneTour G N p q o τ Z w ≤ closedCost (growthNodes N S) μ w := by
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).memp, (P i hi).memq⟩
  refine doorAlone_walk_ge (doorAlone_frame X hm le_rfl) (fun i hi' => ?_) (growth_sub (Nat.zero_le N) S (hm 0 (Nat.zero_le _)).1) hw U ho
  cases i with
  | zero =>
    have e : (fun w : Sym2 (Option V) → ℝ => doorRunsNum Z 0 w + doorAloneKap τ 0) = fun _ => 0 := funext fun w => by simp [doorRunsNum, doorAloneKap]
    rw [e]; exact closed_node _
  | succ i =>
    have Q := doorRuns_part (o := o) (c := p 0) (P i (by omega))
    have le : doorAloneKap τ (i + 1) ≤ κ i := by
      unfold doorAloneKap; split_ifs with u
      · obtain rfl : i = 0 := by omega
        exact h1
      · exact hκ i (by omega)
    exact ⟨Q.memp, Q.memq, Q.walk, fun w hw μ U E J => le_trans (by simp only [doorRunsNum]; linarith [le_max_right 0 (κ i)]) (Q.round w hw μ U E J), fun w hw μ U E => le_trans (by simp only [doorRunsNum]; linarith) (Q.split w hw μ U E)⟩

omit X in
/-- The same difference of the parts changes the bound by at most as much. -/
theorem doorAlone_tour_shift : doorAloneTour G N p q o τ Z w ≤ doorAloneTour G N p q o τ Zh w + ∑ i ∈ Finset.range (N + 1), (Z i w - Zh i w) := by
  have a := rowLengths_shift (G := doorRunsGraph G (p 0)) (p := doorRunsPort p) (q := doorRunsPort q) (H' := 9 / 5 * o) (ω := fun _ => o) (w := doorRunsUp o w) (X := doorRunsNum Z) (C := fun i w => doorRunsNum Z i w + doorAloneKap τ i) (D := fun i w => doorRunsNum Z i w + doorAloneKap τ i)
    (X' := doorRunsNum Zh) (C' := fun i w => doorRunsNum Zh i w + doorAloneKap τ i) (D' := fun i w => doorRunsNum Zh i w + doorAloneKap τ i) (a := fun i => doorRunsNum Z i (doorRunsUp o w) - doorRunsNum Zh i (doorRunsUp o w)) (N := N + 1) fun i _ => by refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [Finset.sum_sub_distrib, doorAlone_num_up, doorAlone_num_up] at a
  unfold doorAloneTour portTour
  rw [Finset.sum_sub_distrib]; linarith

/-- The bound is at least the least-link bound. -/
theorem doorAlone_tour_low (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (h0 : 0 ≤ τ) (hw : GrowthOk G (growthNodes N S) lo hi w) : missLow G N p q (9 / 5 * o) (fun _ => o) Z w ≤ doorAloneTour G N p q o τ Z w := by
  have ok : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [doorRuns_nodes]; exact doorRuns_ok hw
  have F := doorAlone_frame X hm le_rfl
  have o0 := X.pos
  have u : ∀ i, 0 ≤ doorAloneKap τ i := fun i => by unfold doorAloneKap; split_ifs <;> linarith
  have a := (closed_ge_low (Z := doorRunsNum Z) (X := doorRunsNum Z) (C := fun i w => doorRunsNum Z i w + doorAloneKap τ i) (D := fun i w => doorRunsNum Z i w + doorAloneKap τ i) F (doorAlone_ports hm) ok fun i _ => ⟨le_rfl, by linarith [u i], by linarith [u i]⟩).1
  have c := closed_miss_ge F (doorAlone_ports hm) ok (Nat.succ_pos N)
  unfold doorAloneTour portTour
  unfold missLow at a ⊢
  rw [doorAlone_num_up, Finset.sum_range_succ' (fun i => missCut _ _ _ _ _ i _)] at a
  simp only [doorAlone_cut_up] at a
  linarith

/-- **The bound counts `doorAloneFirst` at the first cut**, and the least link at every other cut. -/
theorem doorAlone_tour_ge (hN : N = n + 1) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (h0 : 0 ≤ τ) (h1 : 2 * τ ≤ o) (hw : GrowthOk G (growthNodes N S) lo hi w) :
    ∑ j ∈ Finset.range (N + 1), Z j w + doorAloneFirst G p q o τ w + ∑ j ∈ Finset.range n, missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w ≤ doorAloneTour G N p q o τ Z w := by
  subst hN
  have o0 := X.pos
  have ok : GrowthOk (doorRunsGraph G (p 0)) (growthNodes (n + 1 + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsUp o w) := by rw [doorRuns_nodes]; exact doorRuns_ok hw
  obtain ⟨e, c, K, c0, c1, K1, K2, eq⟩ := port_walk_route (Z := doorRunsNum Z) (κ := doorAloneKap τ) (doorAlone_frame X hm le_rfl) (doorAlone_ports hm) ok fun i _ => by unfold doorAloneKap; split_ifs <;> linarith
  have f1 : doorAloneFirst G p q o τ w ≤ o + τ := min_le_left _ _
  have up : ∀ (m : ℝ) (x y : V), missWeight (doorRunsGraph G (p 0)) m (doorRunsUp o w) s(some x, some y) = missWeight G m w s(x, y) := fun m x y => doorRuns_missWeight x y
  -- every cut counts at least its least link
  have cut : ∀ j ∈ Finset.range n, missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w ≤ K (j + 1 + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have cap : missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w ≤ 2 * o := (min_le_right _ _).trans (min_le_right _ _)
    cases u : e (j + 1 + 1) with
    | none => linarith [K2 (j + 1 + 1) (by omega) u]
    | some z =>
      obtain ⟨x, y⟩ := z
      refine le_trans ?_ (K1 (j + 1 + 1) (by omega) x y u)
      have le : ∀ a b, (a = p (j + 1) ∨ a = q (j + 1)) → (b = p (j + 1 + 1) ∨ b = q (j + 1 + 1)) → missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w ≤ missWeight G (4 * o) w s(a, b) := fun a b ha hb => by
        by_cases l : G.Adj a b
        · rw [missWeight_adj l]
          refine (min_le_left _ _).trans ((growthCut_le p q ha hb _).trans (le_of_eq (missWeight_adj l)))
        · rw [missWeight_not l]; linarith
      unfold portWeight
      cases x <;> cases y <;> simp only [closedPort, doorRunsPort, Bool.false_eq_true, ite_true, ite_false, up] <;> exact le _ _ (by simp) (by simp)
  -- the door part and the first cut
  have door : doorAloneFirst G p q o τ w + o + Z 0 w ≤ K 0 + c 1 + K 1 := by
    have c1' : Z 0 w ≤ c 1 := by simpa [doorRunsNum] using c0 1 (by omega)
    have k0 : o ≤ K 0 ∧ (∀ x, e 0 = some (x, true) → 4 * o ≤ K 0) ∧ (e 0 = none → 3 * o ≤ K 0) := by
      have far : ∀ x, portWeight (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) o (doorRunsUp o w) 0 x true = 4 * o := fun x => by
        refine missWeight_not ?_
        cases x <;> simpa [closedPort, doorRunsPort, doorRunsGraph] using X.door.symm
      have near : ∀ x, portWeight (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) o (doorRunsUp o w) 0 x false = o := fun x => by
        have : (doorRunsGraph G (p 0)).Adj none (some (p 0)) := by simp [doorRunsGraph]
        cases x <;> simp [portWeight, closedPort, doorRunsPort, missWeight_adj this]
      refine ⟨?_, fun x u => far x ▸ K1 0 (by omega) x true u, K2 0 (by omega)⟩
      cases u : e 0 with
      | none => linarith [K2 0 (by omega) u]
      | some z =>
        obtain ⟨x, y⟩ := z
        have := K1 0 (by omega) x y u
        cases y
        · rwa [near] at this
        · rw [far] at this; linarith
    cases u : e 1 with
    | none => linarith [K2 1 (by omega) u]
    | some z =>
      obtain ⟨x, y⟩ := z
      have k1 := K1 1 (by omega) x y u
      cases x with
      | true =>
        have : doorAloneFirst G p q o τ w ≤ K 1 := by
          refine le_trans ?_ k1
          unfold portWeight doorAloneFirst
          cases y <;> simp only [closedPort, doorRunsPort, Bool.false_eq_true, ite_true, ite_false, up]
          exacts [(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)]
        linarith [k0.1]
      | false =>
        have k1' : o ≤ K 1 := by
          refine le_trans ?_ k1
          have le : ∀ b, (b = p 1 ∨ b = q 1) → o ≤ missWeight G (4 * o) w s(p 0, b) := fun b hb => by
            by_cases l : G.Adj (p 0) b
            · rw [missWeight_adj l]
              refine (X.low 0 (by omega) _ _ (Or.inl rfl) hb l).trans (hw _ _ ⟨l, growth_sub (Nat.zero_le _) S (hm 0 (Nat.zero_le _)).1, growth_sub (by omega : 1 ≤ n + 1) S ?_⟩).1
              rcases hb with rfl | rfl
              exacts [(hm 1 (by omega)).1, (hm 1 (by omega)).2]
            · rw [missWeight_not l]; linarith
          unfold portWeight
          cases y <;> simp only [closedPort, doorRunsPort, Bool.false_eq_true, ite_true, ite_false, up] <;> exact le _ (by simp)
        cases u0 : e 0 with
        | none => linarith [k0.2.2 u0]
        | some z =>
          obtain ⟨x0, y0⟩ := z
          cases y0 with
          | true => linarith [k0.2.1 x0 u0]
          | false =>
            have := c1 0 (by omega) x0 false false y u0 u rfl
            simp only [doorRunsNum, doorRuns_down, doorAloneKap, zero_add, ite_true] at this
            linarith [k0.1]
  have parts : ∑ j ∈ Finset.range n, Z (j + 1) w ≤ ∑ j ∈ Finset.range n, c (j + 1 + 1) := Finset.sum_le_sum fun j hj => by
    have := Finset.mem_range.1 hj
    simpa [doorRunsNum] using c0 (j + 1 + 1) (by omega)
  have last : Z (n + 1) w ≤ c (n + 1 + 1) := by simpa [doorRunsNum] using c0 (n + 1 + 1) (by omega)
  have first : 0 ≤ c 0 := by simpa [doorRunsNum] using c0 0 (by omega)
  have cuts := Finset.sum_le_sum cut
  unfold doorAloneTour
  have s1 : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (n + 1 + 1), f j = ∑ j ∈ Finset.range n, f (j + 1 + 1) + f 1 + f 0 := fun f => by rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have s2 : ∑ j ∈ Finset.range (n + 1 + 1), Z j w = ∑ j ∈ Finset.range n, Z (j + 1) w + Z 0 w + Z (n + 1) w := by rw [Finset.sum_range_succ, Finset.sum_range_succ']
  rw [eq, s2]
  simp only [Finset.sum_add_distrib, s1] at *
  linarith

end Tour

/-! ## What the parts gain -/

section Gain

variable {N : ℕ} {o : ℝ}

/-- One of the parts gains `s` more than the others have to. -/
theorem doorAlone_sum_one {f : ℕ → ℝ} {a s : ℝ} {j : ℕ} (hj : j < N) (h : ∀ i < N, a ≤ f i) (h' : a + s ≤ f j) : N * a + s ≤ ∑ i ∈ Finset.range N, f i := by
  have := Finset.sum_le_sum (s := Finset.range N) (f := fun i => a + if i = j then s else 0) (g := f) fun i hi => by
    split_ifs with e
    · rw [e]; exact h'
    · rw [add_zero]; exact h i (Finset.mem_range.1 hi)
  rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hj)] at this

/-- **A part shorter than a cut** gains much more than its share. -/
theorem doorAlone_gain_short {L g κ : ℝ} (h0 : 0 < o) (h : OneSidedMixInv o L g κ) (c : L ≤ (1 - 5 / 100000) * o) :
    (2 / 100000 - 23 / 100000000000 + 19 / 1000000) * o ≤ rowLengthsGain o (2 * fullCutsBand * o) L g + 2 / 100000 * g ∧ 28 / 1000000 * o + 15 / 1000000 * max 0 (-κ) ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, b, d, f⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  refine ⟨by linarith, ?_⟩
  rcases max_choice 0 (-κ) with e | e <;> rw [e] <;> linarith

/-- **A part in which a round trip costs hardly more than a walk** gains more than its share. -/
theorem doorAlone_gain_low {L g κ : ℝ} (h0 : 0 < o) (h : OneSidedMixInv o L g κ) (u : κ ≤ o / 10000) :
    (2 / 100000 - 23 / 100000000000 + 999 / 100000000) * o ≤ rowLengthsGain o (2 * fullCutsBand * o) L g + 2 / 100000 * g := by
  obtain ⟨a, b, d, f⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  linarith

/-- What a part gains, with what it lacks on a round trip. -/
theorem doorAlone_gain_lack {L g κ : ℝ} (h0 : 0 < o) (h : OneSidedMixInv o L g κ) : 199 / 10000000 * o + 25 / 1000000 * max 0 (-κ) ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, b, d, f⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  rcases max_choice 0 (-κ) with e | e <;> rw [e] <;> linarith

end Gain

/-! ## The run as a block of a row -/

section Tail

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ} {k : ℕ → MissKind}

/-- **What a part gains, with what it saves on a round trip**: at least its share `2/10^5 o`, up to `23/10^11 o`. -/
theorem doorAlone_gain {L g κ : ℝ} (h0 : 0 < o) (h : OneSidedMixInv o L g κ) : (2 / 100000 - 23 / 100000000000) * o ≤ rowLengthsGain o (2 * fullCutsBand * o) L g + 2 / 100000 * g := by
  obtain ⟨a, b, -, -⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  by_cases c : L ≤ (1 - 2 / 100000) * o <;> linarith

/-- **A long run with few full cuts, in which few parts do not fit**, as a door block: the walk gains a fixed share of `o` in every cut.  The plan is that of `doorWalks_long` in the graph with one more node, without the detour to this node. -/
theorem doorAlone_long (X : DoorRunsLayout G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i)) (big : 30000 ≤ N) (ne : ∀ i < N, p i ≠ q i)
    {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ} (W : ∀ i ≤ N, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (κN : κ N = 0)
    (hs : ∑ j ∈ Finset.range (N + 1), fullCutsBonus (doorRunsKind k j) ≤ ((N + 1 : ℕ) : ℝ) / 8000)
    (hl : ∑ j ∈ Finset.range (N + 1 + 1), rowLengthsLoss (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) j ≤ ((N + 1 : ℕ) : ℝ) * o / 400) : DoorPairsBlock G lo hi o (growthNodes N S) (p 0) (p N) 0 := by
  have o0 := X.pos
  have eN' : ((N + 1 : ℕ) : ℝ) = N + 1 := by push_cast; ring
  have bigR : 30000 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast big) o0.le
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(W i hi).2.off.memp, (W i hi).2.off.memq⟩
  have m0 : p 0 ∈ growthNodes N S := growth_sub (Nat.zero_le N) S (hm 0 (Nat.zero_le _)).1
  have mN : p N ∈ growthNodes N S := growth_sub le_rfl S (hm N le_rfl).1
  have n0N : p 0 ≠ p N := fun e => Finset.disjoint_left.1 (X.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (hm 0 (Nat.zero_le _)).1 (e ▸ (hm N le_rfl).1)
  have K := doorPairs_layout X T (by omega) hm
  have node : FullCutsPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) {none} none none 0 0 0 0 o fun _ => 0 := (oneSidedMix_point (none : Option V) o0.le).full o0.le (by linarith)
  have PY : ∀ i ≤ N + 1, FullCutsPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsParts S i) (doorRunsPort p i) (doorRunsPort q i) (doorPairsNum A i) (doorPairsNum L i) (doorPairsNum g i) (doorPairsNum κ i) o (doorRunsNum Y i) := fun i hi => by
    cases i with
    | zero => exact node
    | succ i => exact doorPairs_part ((W i (by omega)).2.full o0.le (W i (by omega)).1.2.2.2)
  have PH : ∀ i ≤ N + 1, FullCutsPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsParts S i) (doorRunsPort p i) (doorRunsPort q i) (doorPairsNum Ah i) (doorPairsNum L i) (doorPairsNum g i) (doorPairsNum κ i) o (doorRunsNum Yh i) := fun i hi => by
    cases i with
    | zero => exact node
    | succ i => exact doorPairs_part ((W i (by omega)).2.fullh o0.le (W i (by omega)).1.2.2.2)
  have two : ∀ i, 0 < i → i < N + 1 → doorRunsPort p i ≠ doorRunsPort q i := fun i i0 hi => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0.ne'
    exact fun e => ne n (by omega) (Option.some_injective _ e)
  have band : 2 * fullCutsBand * o - o = (1 + 1 / 5000000000) * o := by unfold fullCutsBand; ring
  have num := fun {A : ℕ → ℝ} {Y : ℕ → (Sym2 (Option V) → ℝ) → ℝ} (P : ∀ i ≤ N + 1, FullCutsPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (doorRunsParts S i) (doorRunsPort p i) (doorRunsPort q i) (A i) (doorPairsNum L i) (doorPairsNum g i) (doorPairsNum κ i) o (Y i)) =>
    doorWalks_long (g' := (149 / 10000 * ((N + 1 : ℕ) : ℝ) - 5) * o) (κ' := (4875 / 10000 * ((N + 1 : ℕ) : ℝ) - 4) * o) (L' := (1 + 1 / 4000000000) * (N * o + o) + (N * o + o) / 200 + 4 * o)
      K P two hs hl le_rfl κN.ge (by rw [eN']; linarith) le_rfl (by linarith) (by rw [band, eN']; linarith) (by rw [eN']; linarith) le_rfl
  have FY := num PY
  have FH := num PH
  set Y' := portTour (doorRunsGraph G (p 0)) (N + 1) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) o (rowLengthsLow (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) (doorRunsNum Y)) (portKap (N + 1) o) with hY'
  set Yh' := portTour (doorRunsGraph G (p 0)) (N + 1) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) o (rowLengthsLow (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) (doorRunsNum Yh)) (portKap (N + 1) o) with hYh'
  have cuts : ∀ w, ∑ j ∈ Finset.range (N + 1), missCut (doorRunsGraph G (p 0)) (doorRunsPort p) (doorRunsPort q) (9 / 5 * o) (fun _ => o) j w ≤ 2 * (N * o + o) := fun w => by
    refine (Finset.sum_le_card_nsmul _ _ (2 * o) fun j _ => (min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have cmp : ∀ w, GrowthOk (doorRunsGraph G (p 0)) (growthNodes (N + 1) (doorRunsParts S)) (doorRunsUp o lo) (doorRunsUp o hi) w →
      Y' w ≤ Yh' w + ∑ i ∈ Finset.range (N + 1 + 1), (doorRunsNum Y i w - doorRunsNum Yh i w) ∧ Yh' w ≤ ∑ i ∈ Finset.range (N + 1 + 1), doorRunsNum Yh i w + 26 / 10 * (N * o + o) := fun w hw => by
    constructor
    · refine rowLengths_shift (a := fun i => doorRunsNum Y i w - doorRunsNum Yh i w) fun i _ => ?_
      simp only [rowLengthsLow]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have u0 : ∀ i, 0 ≤ portKap (N + 1) o i ∧ portKap (N + 1) o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
      have a := rowLengths_shift (G := doorRunsGraph G (p 0)) (p := doorRunsPort p) (q := doorRunsPort q) (H' := 9 / 5 * o) (ω := fun _ => o) (w := w) (X := rowLengthsLow (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) (doorRunsNum Yh))
        (C := fun i w => rowLengthsLow (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) (doorRunsNum Yh) i w + portKap (N + 1) o i) (D := fun i w => rowLengthsLow (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) (doorRunsNum Yh) i w + portKap (N + 1) o i)
        (X' := doorRunsNum Yh) (C' := fun i w => doorRunsNum Yh i w + portKap (N + 1) o i) (D' := fun i w => doorRunsNum Yh i w + portKap (N + 1) o i) (a := fun _ => 0) (N := N + 1) fun i _ => by
          classical
          have : (0 : ℝ) ≤ if RowLengthsOdd (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) i then 13 / 10 * o else 0 := by split_ifs <;> linarith
          simp only [rowLengthsLow]
          refine ⟨?_, ?_, ?_⟩ <;> linarith
      have b := fullCuts_core_walk_le (κ := portKap (N + 1) o) (K.core (B := growthNodes (N + 1) (doorRunsParts S)) (fun i hi => (PH i hi).run _ (growth_sub hi _)) fun i hi => growth_sub hi _) (doorWalks_band o0).2 (fun i _ => (u0 i).1) hw
      have sumκ : ∑ i ∈ Finset.range (N + 1 + 1), portKap (N + 1) o i ≤ 3 / 10 * (N * o + o) := by
        rw [Finset.sum_range_succ', show portKap (N + 1) o 0 = 0 by simp [portKap], add_zero]
        have := Finset.sum_le_card_nsmul (Finset.range (N + 1)) (fun i => portKap (N + 1) o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
        rw [Finset.card_range, nsmul_eq_mul] at this
        push_cast at this; linarith
      have c := cuts w
      rw [Finset.sum_const_zero, add_zero] at a
      rw [eN'] at b
      rw [hYh']
      unfold portTour missLow at *
      linarith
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
    have s1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (N + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.gap w (ok' i hi)
    have s2 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (N + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.one w (ok' i hi)
    simp only [Finset.sum_sub_distrib, nums, ← Finset.mul_sum, ← Finset.sum_div] at s1 s2 c1 c2
    rw [eA, eA, eβ] at *
    constructor <;> linarith
  obtain ⟨T1, t1, t2⟩ := doorRuns_loop X fun i hi => (W i hi).2
  obtain ⟨T2, t3, t4⟩ := doorRuns_pool X T fun i hi => (W i hi).2
  have big' : ∀ {B}, growthNodes N S ⊆ B → growthNodes (N + 1) (doorRunsParts S) ⊆ insert none (B.map Function.Embedding.some) := fun hB => by
    rw [doorRuns_nodes]; exact Finset.insert_subset_insert _ (Finset.map_subset_map.2 hB)
  have in0 : none ∈ growthNodes (N + 1) (doorRunsParts S) := by rw [doorRuns_nodes]; exact Finset.mem_insert_self _ _
  have ins : ∀ v ∈ growthNodes N S, some v ∈ growthNodes (N + 1) (doorRunsParts S) := fun v hv => by rw [doorRuns_nodes]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hv)
  have κ1 : o ≤ (4875 / 10000 * ((N + 1 : ℕ) : ℝ) - 4) * o := by rw [eN']; linarith
  set κ' := (4875 / 10000 * ((N + 1 : ℕ) : ℝ) - 4) * o with hκ'
  have e : ∀ Z : (Sym2 (Option V) → ℝ) → ℝ, (fun w : Sym2 V → ℝ => Z (doorRunsUp o w) + κ' - 2 * o) = fun w => Z (doorRunsUp o w) - o + (κ' - o) := fun Z => funext fun w => by ring
  have dn := fun {Z : (Sym2 (Option V) → ℝ) → ℝ} (P : ClosedPart (doorRunsGraph G (p 0)) (doorRunsUp o lo) (doorRunsUp o hi) (growthNodes (N + 1) (doorRunsParts S)) none (some (p N)) Z (fun w => Z w + max 0 κ') fun w => Z w + κ') =>
    doorPairs_down m0 mN n0N (by rw [← doorRuns_nodes]; exact P)
  have off := dn FY.off
  have low := dn FH.off
  simp only [max_eq_right (by linarith : 0 ≤ κ'), e] at off low
  have sub := fun {B} (hB : growthNodes N S ⊆ B) {w} (hw : GrowthOk G B lo hi w) => oneSidedNest_ok hB hw
  refine ⟨fullCutsAll (N + 1) (doorPairsNum A) o + 5000 * ((N * o + o) / 1000000000), fullCutsAll (N + 1) (doorPairsNum Ah) o + 5000 * ((N * o + o) / 1000000000), (1 + 1 / 4000000000) * (N * o + o) + (N * o + o) / 200 + 4 * o + (N * o + o) / 1000000000,
    (149 / 10000 * ((N + 1 : ℕ) : ℝ) - 5) * o - (N * o + o) / 1000000000 - o, κ' - o, κ' - o, fun w => Y' (doorRunsUp o w) - o, fun w => Yh' (doorRunsUp o w) - o, T1, T2,
    ⟨by linarith, by rw [eN']; linarith, by rw [eN']; linarith, by linarith, le_rfl, by linarith, by linarith⟩, by linarith [(FY.run _ subset_rfl).posA], by linarith [(FH.run _ subset_rfl).posA], fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, off, low, fun w hw => ?_, fun w hw => ?_,
    fun w hw => ?_, fun w hw => ?_, fun w hw μ U E => by linarith [low.split w hw μ U E], t1, t3, t2, t4⟩
  · refine (doorPairs_strip (n := 1) o0.le (hB m0) (FY.run _ (big' hB)).thru (fun l c a b _ => ((doorPairs_pass_ge l c).1 _ b).1 a) ins).mono (fun _ h => h) subset_rfl fun w hw => ?_
    rw [threeRow_thru]; push_cast; linarith
  · refine (doorPairs_strip (n := 1) o0.le (hB m0) (FY.run _ (big' hB)).back (fun l c a b _ => ((doorPairs_pass_ge l c).2 b).1 (by rw [a]; simp [doorRunsPort])) ins).mono (fun _ h => h) subset_rfl fun w hw => ?_
    rw [threeRow_thru]; push_cast; linarith
  · refine (doorPairs_strip (n := 2) o0.le (hB m0) (FY.run _ (big' hB)).loop (fun l c a b h => ((doorPairs_pass_ge l c).2 b).2 a (p 0) (h _ (ins _ m0))) ins).mono (fun _ h => h) subset_rfl fun w hw => ?_
    push_cast; linarith
  · refine (doorPairs_strip (n := 2) o0.le (hB m0) (FY.run _ (big' hB)).pool (fun l c a b h => ((doorPairs_pass_ge l c).1 _ b).2 (by rw [a]; simp [doorRunsPort]) (h _ in0)) ins).mono (fun _ h => h) subset_rfl fun w hw => ?_
    push_cast; linarith
  · linarith [FY.two _ (ok hw)]
  · linarith [FH.two _ (ok hw)]
  · linarith [(hsum w hw).1]
  · have := (hsum w hw).2
    rw [eβ] at this ⊢; linarith

omit [DecidableEq V] in
/-- A door block without a loss is a block of a row. -/
theorem doorAlone_block {S : Finset V} {a b : V} {r : ℝ} (o0 : 0 < o) (r0 : 0 ≤ r) (P : DoorPairsBlock G lo hi o S a b r) : OneSidedMixBlock G lo hi o S a b r := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, R, R', ⟨n1, n2, n3, n4, n5, n6, n7⟩, P⟩ := P
  have g0 : 0 ≤ g := by linarith
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have le : ∀ w, growthThru A (threeW g) Y w = 2 * Y w - A / 5000 - g := fun w => threeRow_thru A g Y w
  refine ⟨A, Ah, L, g, κc, κ, Y, Yh, fun w => 2 * Y w - A / 5000 - g, R, R', ⟨n1, by linarith, n3, n4, n5, n6, n7⟩,
    fun B hB => ⟨P.off.memp, P.off.memq, P.posA, by unfold threeW; linarith, n1, (P.thru B hB).mono (fun _ h => h) subset_rfl fun w _ => (le w).ge, (P.back B hB).mono (fun _ h => h) subset_rfl fun w _ => (le w).ge, P.loop B hB, P.pool B hB⟩,
    P.off, P.two, P.low, P.posAh, P.cap, P.gap, P.one, P.thru, P.back, fun w hw => by linarith [P.one w hw], fun w hw μ U e => ?_, P.tour, P.tour', P.lr, P.pr⟩
  have a := P.one w hw
  have b := mul_le_mul_of_nonneg_left (P.split w hw μ U e) (by linarith [oneSidedMix_ratio.1] : 0 ≤ oneSidedMixRatio)
  have c := mul_le_mul_of_nonneg_right oneSidedMix_ratio.2.1 o0.le
  linarith

/-- **A run as a block, from its plans and one offline bound `Φ`** for a walk.  Next to `Φ` there is always the least-link bound `missLow`, for round trips.  The offline bound of the block is the smaller of `Φ` and `missLow + e`; the plans through the run may use `missLow + d` only, so that two closed tours pay for them. -/
theorem doorAlone_make (X : DoorRunsLayout G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i)) (N2 : 2 ≤ N)
    {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ} (W : ∀ i ≤ N, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i))
    {d e L' g' : ℝ} {Φ Φh : (Sym2 V → ℝ) → ℝ} (d0 : 0 ≤ d) (de : d ≤ e) (d1 : d ≤ o / 100) (e1 : e ≤ 2 / 5 * o) (ej : e ≤ doorRunsJoin N o κ)
    (walk : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Odd (closedDeg (growthNodes N S) μ (p 0)) → Φ w ≤ closedCost (growthNodes N S) μ w ∧ Φh w ≤ closedCost (growthNodes N S) μ w)
    (shift : ∀ w, Φ w ≤ Φh w + ∑ i ∈ Finset.range (N + 1), (Y i w - Yh i w))
    (n1 : 0 ≤ L') (n2 : 2 / 100000 * L' ≤ g') (n3 : 3 / 100000 * (L' - (doorRunsJoin N o κ - e) / 2) ≤ g')
    (thru : ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) fun w => 2 * min (Φ w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + d) - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 - g')
    (back : ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) fun w => 2 * min (Φ w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + d) - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 - g')
    (loop : ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * min (Φ w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + e) - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 + L')
    (pool : ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) fun w => 2 * min (Φ w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + e) - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 + L') :
    OneSidedMixBlock G lo hi o (growthNodes N S) (p 0) (p N) 0 := by
  have o0 := X.pos
  have No : 2 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N2) o0.le
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have g0 : 0 ≤ g' := by linarith
  obtain ⟨T1, t1, t2⟩ := doorRuns_loop X fun i hi => (W i hi).2
  obtain ⟨T2, t3, t4⟩ := doorRuns_pool X T fun i hi => (W i hi).2
  have cuts : ∀ w, ∑ j ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) j w ≤ 9 / 5 * (N * o) := fun w => by
    refine (Finset.sum_le_card_nsmul _ _ (9 / 5 * o) fun j _ => (min_le_right _ _).trans (min_le_left _ _)).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; ring
  have le : ∀ {i}, i ∈ Finset.range (N + 1) → i ≤ N := fun hi => by have := Finset.mem_range.1 hi; omega
  have ok' : ∀ {w}, GrowthOk G (growthNodes N S) lo hi w → ∀ i ∈ Finset.range (N + 1), GrowthOk G (S i) lo hi w := fun hw i hi => port_row_sub (le hi) hw
  have posA : 0 ≤ ∑ i ∈ Finset.range (N + 1), A i := Finset.sum_nonneg fun i hi => ((W i (le hi)).2.run _ subset_rfl).posA
  have posAh : 0 ≤ ∑ i ∈ Finset.range (N + 1), Ah i := Finset.sum_nonneg fun i hi => (W i (le hi)).2.posAh
  have off := doorRuns_off X N2 (fun i hi => (W i hi).1.2.2.2) fun i hi => (W i hi).2.off
  have ofh := doorRuns_off X N2 (fun i hi => (W i hi).1.2.2.2) fun i hi => (W i hi).2.low
  set A' := ∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o) with hA
  set Ah' := ∑ i ∈ Finset.range (N + 1), Ah i + 5 / 10000000 * (N * o) with hAh
  set J := doorRunsJoin N o κ with hJ
  set M := missLow G N p q (9 / 5 * o) (fun _ => o) Y with hM
  set Mh := missLow G N p q (9 / 5 * o) (fun _ => o) Yh with hMh
  have m1 := le_max_left (-o) (J - 4 * o)
  have m2 := le_max_right (-o) (J - 4 * o)
  -- the difference of the two bounds
  have diff : ∀ w, M w = Mh w + ∑ i ∈ Finset.range (N + 1), (Y i w - Yh i w) := fun w => by rw [hM, hMh, Finset.sum_sub_distrib]; unfold missLow; ring
  have sh : ∀ w, min (Φ w) (M w + e) ≤ min (Φh w) (Mh w + e) + ∑ i ∈ Finset.range (N + 1), (Y i w - Yh i w) := fun w => by
    rcases min_choice (Φh w) (Mh w + e) with u | u <;> rw [u]
    · exact (min_le_left _ _).trans (shift w)
    · linarith [min_le_right (Φ w) (M w + e), diff w]
  have two : ∀ w, GrowthOk G (growthNodes N S) lo hi w → min (Φ w) (M w + e) ≤ 30000000 * A' := fun w hw => by
    have := Finset.sum_le_sum fun i hi => (W i (le hi)).2.two w (ok' hw i hi)
    rw [← Finset.mul_sum] at this
    refine (min_le_right _ _).trans ?_
    rw [hM, hA]; unfold missLow; linarith [cuts w]
  have cap : ∀ w, GrowthOk G (growthNodes N S) lo hi w → min (Φh w) (Mh w + e) ≤ 30000000 * Ah' := fun w hw => by
    have := Finset.sum_le_sum fun i hi => (W i (le hi)).2.cap w (ok' hw i hi)
    rw [← Finset.mul_sum] at this
    refine (min_le_right _ _).trans ?_
    rw [hMh, hAh]; unfold missLow; linarith [cuts w]
  have gap : ∀ w, GrowthOk G (growthNodes N S) lo hi w → 2 * min (Φ w) (M w + e) - A' / 5000 ≤ 2 * min (Φh w) (Mh w + e) - Ah' / 5000 := fun w hw => by
    have a := Finset.sum_le_sum fun i hi => (W i (le hi)).2.gap w (ok' hw i hi)
    have b := sh w
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at a b
    rw [hA, hAh]; linarith
  have ones : ∀ w, GrowthOk G (growthNodes N S) lo hi w → 2 * ∑ i ∈ Finset.range (N + 1), Y i w - (∑ i ∈ Finset.range (N + 1), A i) / 5000 ≤ oneSidedMixRatio * ∑ i ∈ Finset.range (N + 1), Yh i w := fun w hw => by
    have a := Finset.sum_le_sum fun i hi => (W i (le hi)).2.one w (ok' hw i hi)
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] using a
  have one : ∀ w, GrowthOk G (growthNodes N S) lo hi w → 2 * min (Φ w) (M w + e) - A' / 5000 ≤ oneSidedMixRatio * min (Φh w) (Mh w + e) := fun w hw => by
    have a := ones w hw
    have b := sh w
    have c : min (Φh w) (Mh w + e) ≤ ∑ i ∈ Finset.range (N + 1), Yh i w + 2 * (N * o) := (min_le_right _ _).trans (by rw [hMh]; unfold missLow; linarith [cuts w])
    simp only [Finset.sum_sub_distrib] at b
    rw [eβ] at a ⊢; rw [hA]; linarith
  have part : ∀ {Z Ψ : (Sym2 V → ℝ) → ℝ}, (∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Odd (closedDeg (growthNodes N S) μ (p 0)) → Ψ w ≤ closedCost (growthNodes N S) μ w) →
      ClosedPart G lo hi (growthNodes N S) (p 0) (p N) Z (fun w => Z w + J) (fun w => Z w + max (-o) (J - 4 * o)) →
      ClosedPart G lo hi (growthNodes N S) (p 0) (p N) (fun w => min (Ψ w) (Z w + e)) (fun w => min (Ψ w) (Z w + e) + (J - e)) fun w => min (Ψ w) (Z w + e) + (max (-o) (J - 4 * o) - e) := fun {Z Ψ} h Q =>
    ⟨Q.memp, Q.memq, fun w hw μ U u => (min_le_left _ _).trans (h w hw μ U u), fun w hw μ U u j => le_trans (by linarith [min_le_right (Ψ w) (Z w + e)]) (Q.round w hw μ U u j), fun w hw μ U u => le_trans (by linarith [min_le_right (Ψ w) (Z w + e)]) (Q.split w hw μ U u)⟩
  have small : ∀ w, min (Φ w) (M w + d) ≤ min (Φ w) (M w + e) := fun w => min_le_min le_rfl (by linarith)
  refine ⟨A', Ah', L', g', J - e, max (-o) (J - 4 * o) - e, fun w => min (Φ w) (M w + e), fun w => min (Φh w) (Mh w + e), fun w => 2 * min (Φ w) (M w + d) - A' / 5000 - g', T1, T2,
    ⟨n1, n2, by linarith, by linarith, by linarith [max_le (by linarith : -o ≤ J) (by linarith : J - 4 * o ≤ J)], by linarith, by linarith⟩,
    fun B hB => ⟨off.memp, off.memq, by linarith, by unfold threeW; linarith, n1, (thru B hB).mono (fun _ h => h) subset_rfl fun w _ => ?_, (back B hB).mono (fun _ h => h) subset_rfl fun w _ => ?_, loop B hB, pool B hB⟩,
    part (fun w hw μ U u => (walk w hw μ U u).1) off, two, part (fun w hw μ U u => (walk w hw μ U u).2) ofh, by linarith, cap, gap, one, thru, back, fun w hw => by linarith [one w hw, small w], fun w hw μ U u => ?_, t1, t3, t2, t4⟩
  · rw [threeRow_thru]; linarith [small w]
  · rw [threeRow_thru]; linarith [small w]
  · have a := ones w hw
    have b := mul_le_mul_of_nonneg_left (ofh.split w hw μ U u) (by linarith [oneSidedMix_ratio.1] : 0 ≤ oneSidedMixRatio)
    have c := diff w
    have c' : Mh w = ∑ i ∈ Finset.range (N + 1), Yh i w + ∑ j ∈ Finset.range N, missCut G p q (9 / 5 * o) (fun _ => o) j w := by rw [hMh]; unfold missLow; rfl
    have m := min_le_right (Φ w) (M w + d)
    simp only [Finset.sum_sub_distrib] at c
    beta_reduce at b
    rw [eβ] at a b ⊢; rw [hA]; linarith [cuts w]

end Tail

section Tail

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ} {k : ℕ → MissKind}

variable {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ}

/-- The numbers that the cuts leave over. -/
theorem doorAlone_band (o : ℝ) : 2 * fullCutsBand * o - o = (1 + 1 / 5000000000) * o ∧ 4 * fullCutsBand * o - 18 / 5 * o = (2 / 5 + 1 / 2500000000) * o ∧ 2 * fullCutsBand * o - 2 * o = 1 / 5000000000 * o := by
  unfold fullCutsBand; refine ⟨?_, ?_, ?_⟩ <;> ring

variable (X : DoorRunsLayout G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i)) (N2 : 2 ≤ N)
  (W : ∀ i ≤ N, OneSidedMixInv o (L i) (g i) (κ i) ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) (gN : g N = 0) (κN : κ N = 0)

include X W

/-- **A walk of an offline tour costs at least the least-link bound**, with any cap from `9/5 o` on, in the numbers of both kinds. -/
theorem doorAlone_low_both {H : ℝ} (cap : 9 / 5 * o ≤ H) (w : Sym2 V → ℝ) (hw : GrowthOk G (growthNodes N S) lo hi w) (μ : Sym2 V → ℕ) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (u : Odd (closedDeg (growthNodes N S) μ (p 0))) :
    missLow G N p q H (fun _ => o) Y w ≤ closedCost (growthNodes N S) μ w ∧ missLow G N p q H (fun _ => o) Yh w ≤ closedCost (growthNodes N S) μ w :=
  ⟨doorAlone_low_walk X (fun i hi => (W i hi).1.2.2.2) (fun i hi => (W i hi).2.off) cap hw U u, doorAlone_low_walk X (fun i hi => (W i hi).1.2.2.2) (fun i hi => (W i hi).2.low) cap hw U u⟩

omit [DecidableEq V] X W in
theorem doorAlone_low_shift (H : ℝ) (w : Sym2 V → ℝ) : missLow G N p q H (fun _ => o) Y w ≤ missLow G N p q H (fun _ => o) Yh w + ∑ i ∈ Finset.range (N + 1), (Y i w - Yh i w) := by
  rw [Finset.sum_sub_distrib]; unfold missLow; linarith

include T N2 gN in
/-- **The walks through the run in both directions**, against the least links. -/
theorem doorAlone_low_plans {B : Finset V} (hB : growthNodes N S ⊆ B) {f : (Sym2 V → ℝ) → ℝ} (hf : ∀ w, 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 - ((∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)) - 8 / 100000000000 * (N * o)) ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) f := by
  have o0 := X.pos
  have run : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub hi S).trans hB)
  have sub : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, S i ⊆ B := fun hB i hi => (growth_sub hi S).trans hB
  have card : ∀ c : ℝ, ∑ _j ∈ Finset.range N, c = N * c := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have walk : ∀ w, ∑ j ∈ Finset.range N, (2 * Y j w - A j / 5000 - o / 5000 - threeGain o (2 * fullCutsBand * o) (L j) (g j)) + ∑ j ∈ Finset.range N, 2 * missCut G p q (9 / 5 * o) (fun _ => o) j w + (2 * Y N w - A N / 5000 - g N) ≤
      2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 - ((∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)) - 8 / 100000000000 * (N * o)) := fun w => by
    simp only [rowLengthsGain, missLow, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, card, gN]
    linarith
  exact ⟨(doorAlone_out X.toDoorRunsCuts (run hB) (sub hB) X.last).mono (fun _ h => h) subset_rfl fun w _ => (walk w).trans (hf w), (doorAlone_home X.toDoorRunsCuts (run hB) (sub hB) T X.last (by omega)).mono (fun _ h => h) subset_rfl fun w _ => (walk w).trans (hf w)⟩

include T N2 gN in
/-- **The round trips from both ends**, if they cost `C` more than the least links. -/
theorem doorAlone_low_trips {B : Finset V} (hB : growthNodes N S ⊆ B) {C : ℝ} (hC : N * (2 * fullCutsBand * o - o) + (4 * fullCutsBand * o - 18 / 5 * o) ≤ C ∨ N * (2 * fullCutsBand * o - o) - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o + 4 * o ≤ C)
    {f : (Sym2 V → ℝ) → ℝ} (hf : ∀ w, GrowthOk G B lo hi w → 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 + max 0 (C - (∑ j ∈ Finset.range N, g j) + N * o / 10000000000) ≤ f w) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) f ∧ GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) f := by
  have run : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub hi S).trans hB)
  have sub : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, S i ⊆ B := fun hB i hi => (growth_sub hi S).trans hB
  have := doorAlone_trips X.toDoorRunsCuts (run hB) (sub hB) T X.last (by omega) (C := C) hC (f := fun w => 2 * missLow G N p q (9 / 5 * o) (fun _ => o) Y w - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 + max 0 (C - (∑ j ∈ Finset.range N, g j) + N * o / 10000000000)) fun w => by
    rw [Finset.sum_range_succ g, gN]; linarith [le_max_right 0 (C - (∑ j ∈ Finset.range N, g j) + N * o / 10000000000)]
  exact ⟨this.1.mono (fun _ h => h) subset_rfl hf, this.2.mono (fun _ h => h) subset_rfl hf⟩

omit [DecidableEq V] X W in
include κN in
/-- What a round trip through the run costs more than a walk. -/
theorem doorAlone_join : doorRunsJoin N o κ = N * o - (∑ j ∈ Finset.range N, max 0 (-κ j)) := by unfold doorRunsJoin; rw [Finset.sum_range_succ, κN]; simp

omit [DecidableEq V] in
/-- The sums over the parts: the gains `g`, what the parts lack on a round trip, and what they gain together. -/
theorem doorAlone_sums : 0 ≤ (∑ j ∈ Finset.range N, g j) ∧ 0 ≤ (∑ j ∈ Finset.range N, max 0 (-κ j)) ∧ 17 / 1000000 * (N * o) + 15 / 1000000 * (∑ j ∈ Finset.range N, max 0 (-κ j)) ≤ (∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)) := by
  refine ⟨Finset.sum_nonneg fun j hj => ?_, Finset.sum_nonneg fun j _ => le_max_left _ _, ?_⟩
  · obtain ⟨a, b, -⟩ := (W j (Finset.mem_range.1 hj).le).1
    linarith
  · have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range N) => (W j (Finset.mem_range.1 hj).le).1.gain_gap X.pos
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this; linarith

include T N2 gN κN in
/-- **The run as a block, by the least links**, if round trips cost `C` more. -/
theorem doorAlone_light {C : ℝ} (hC : N * (2 * fullCutsBand * o - o) + (4 * fullCutsBand * o - 18 / 5 * o) ≤ C ∨ N * (2 * fullCutsBand * o - o) - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o + 4 * o ≤ C)
    (c1 : 2 / 100000 * (C - (∑ j ∈ Finset.range N, g j) + N * o / 10000000000) ≤ (∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)) - 8 / 100000000000 * (N * o)) (c2 : 3 / 100000 * (C + N * o / 10000000000 - (N * o - (∑ j ∈ Finset.range N, max 0 (-κ j))) / 2) ≤ (∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)) - 8 / 100000000000 * (N * o)) :
    OneSidedMixBlock G lo hi o (growthNodes N S) (p 0) (p N) 0 := by
  have o0 := X.pos
  have No : 2 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N2) o0.le
  have jn := doorAlone_join (N := N) (o := o) κN
  have J0 : 0 ≤ doorRunsJoin N o κ := doorRuns_join_nonneg (fun i hi => (W i hi).1.2.2.2) o0.le κN.ge
  set Γ : ℝ := ∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range N, max 0 (-κ j) with hD
  set Q : ℝ := ∑ j ∈ Finset.range N, g j with hQ
  obtain ⟨Q0, D0, f2⟩ : 0 ≤ Q ∧ 0 ≤ D ∧ 17 / 1000000 * (N * o) + 15 / 1000000 * D ≤ Γ := doorAlone_sums X W
  have M : ∀ w, min (missLow G N p q (9 / 5 * o) (fun _ => o) Y w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + 0) = missLow G N p q (9 / 5 * o) (fun _ => o) Y w := fun w => by rw [add_zero, min_self]
  have plans := fun {B} (hB : growthNodes N S ⊆ B) => doorAlone_low_plans X T N2 W gN hB (f := fun w => 2 * min (missLow G N p q (9 / 5 * o) (fun _ => o) Y w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + 0) - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 - (Γ - 8 / 100000000000 * (N * o))) fun w => by rw [M]
  have trips := fun {B} (hB : growthNodes N S ⊆ B) => doorAlone_low_trips X T N2 W gN hB hC (f := fun w => 2 * min (missLow G N p q (9 / 5 * o) (fun _ => o) Y w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + 0) - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 + max 0 (C - Q + N * o / 10000000000)) fun w _ => by rw [M]
  refine doorAlone_make X T N2 W (d := 0) (e := 0) (L' := max 0 (C - Q + N * o / 10000000000)) (g' := Γ - 8 / 100000000000 * (N * o)) le_rfl le_rfl (by linarith) (by linarith) J0 (doorAlone_low_both X W le_rfl) (doorAlone_low_shift _) (le_max_left _ _) ?_ ?_
    (fun B hB => (plans hB).1) (fun B hB => (plans hB).2) (fun B hB => (trips hB).1) fun B hB => (trips hB).2
  · rcases max_choice 0 (C - Q + N * o / 10000000000) with e | e <;> rw [e] <;> linarith
  · rw [jn] at J0 ⊢
    rcases max_choice 0 (C - Q + N * o / 10000000000) with e | e <;> rw [e] <;> linarith

include T N2 gN κN in
/-- **The run as a block, by the least links with the larger cap `2 o`**: a round trip from the node begins with the nearest link and has no constant. -/
theorem doorAlone_near (j : o / 5 ≤ N * o - (∑ j ∈ Finset.range N, max 0 (-κ j))) (c1 : 2 / 100000 * (N * (2 * fullCutsBand * o - o) + 2 * (2 * fullCutsBand * o - 2 * o) - (∑ j ∈ Finset.range N, g j) + N * o / 10000000000) ≤ (∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)) - 8 / 100000000000 * (N * o)) :
    OneSidedMixBlock G lo hi o (growthNodes N S) (p 0) (p N) 0 := by
  have o0 := X.pos
  have No : 2 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N2) o0.le
  have band := doorAlone_band o
  have jn := doorAlone_join (N := N) (o := o) κN
  have card : ∀ c : ℝ, ∑ _j ∈ Finset.range N, c = N * c := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have run : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub hi S).trans hB)
  have sub : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, S i ⊆ B := fun hB i hi => (growth_sub hi S).trans hB
  set Γ : ℝ := ∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range N, max 0 (-κ j) with hD
  set Q : ℝ := ∑ j ∈ Finset.range N, g j with hQ
  obtain ⟨Q0, D0, f2⟩ : 0 ≤ Q ∧ 0 ≤ D ∧ 17 / 1000000 * (N * o) + 15 / 1000000 * D ≤ Γ := doorAlone_sums X W
  have sQ : ∑ j ∈ Finset.range (N + 1), g j = Q := by rw [Finset.sum_range_succ, gN, add_zero]
  have caps := fun i (w : Sym2 V → ℝ) => doorAlone_caps (G := G) (p := p) (q := q) (i := i) (w := w) o0
  have low : ∀ w, missLow G N p q (9 / 5 * o) (fun _ => o) Y w ≤ missLow G N p q (2 * o) (fun _ => o) Y w := fun w => add_le_add_right (Finset.sum_le_sum fun i _ => (caps i w).1) _
  have more : ∀ i < N, ∀ w, missCut G p q (2 * o) (fun _ => o) i w - missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ min (missLow G N p q (2 * o) (fun _ => o) Y w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + o / 5) - missLow G N p q (9 / 5 * o) (fun _ => o) Y w := fun i hi w => by
    have a := Finset.single_le_sum (f := fun i => missCut G p q (2 * o) (fun _ => o) i w - missCut G p q (9 / 5 * o) (fun _ => o) i w) (fun i _ => sub_nonneg.2 (caps i w).1) (Finset.mem_range.2 hi)
    rw [Finset.sum_sub_distrib] at a
    refine le_sub_iff_add_le.2 (le_min ?_ (by linarith [(caps i w).2]))
    unfold missLow; linarith
  have M : ∀ w, min (missLow G N p q (2 * o) (fun _ => o) Y w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + 0) = missLow G N p q (9 / 5 * o) (fun _ => o) Y w := fun w => by rw [add_zero, min_eq_right (low w)]
  have plans := fun {B} (hB : growthNodes N S ⊆ B) => doorAlone_low_plans X T N2 W gN hB (f := fun w => 2 * min (missLow G N p q (2 * o) (fun _ => o) Y w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + 0) - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 - (Γ - 8 / 100000000000 * (N * o))) fun w => by rw [M]
  refine doorAlone_make X T N2 W (d := 0) (e := o / 5) (L' := max 0 (N * (2 * fullCutsBand * o - o) + 2 * (2 * fullCutsBand * o - 2 * o) - Q + N * o / 10000000000)) (g' := Γ - 8 / 100000000000 * (N * o)) le_rfl (by linarith) (by linarith) (by linarith) (by rw [jn]; exact j)
    (doorAlone_low_both X W (H := 2 * o) (by linarith)) (doorAlone_low_shift _) (le_max_left _ _) ?_ ?_
    (fun B hB => (plans hB).1) (fun B hB => (plans hB).2)
    (fun B hB => (doorAlone_circle X.toDoorRunsCuts (run hB) (sub hB) X.last).mono (fun _ h => h) subset_rfl fun w _ => ?_)
    fun B hB => (doorAlone_from_node X.toDoorRunsCuts (run hB) (sub hB) T X.last (by omega)).mono (fun _ h => h) subset_rfl fun w _ => ?_
  · rcases max_choice 0 (N * (2 * fullCutsBand * o - o) + 2 * (2 * fullCutsBand * o - 2 * o) - Q + N * o / 10000000000) with e | e <;> rw [e] <;> linarith
  · rw [jn, band.1, band.2.2]
    rcases max_choice 0 (N * ((1 + 1 / 5000000000) * o) + 2 * (1 / 5000000000 * o) - Q + N * o / 10000000000) with e | e <;> rw [e] <;> linarith
  · have := more 0 (by omega) w
    have c := (caps 0 w).1
    have u := le_max_right 0 (N * (2 * fullCutsBand * o - o) + 2 * (2 * fullCutsBand * o - 2 * o) - Q + N * o / 10000000000)
    have b0 := band.2.2
    simp only [missLow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, card, sQ] at this ⊢
    linarith
  · have := more (N - 1) (by omega) w
    rw [sQ]; linarith [le_max_right 0 (N * (2 * fullCutsBand * o - o) + 2 * (2 * fullCutsBand * o - 2 * o) - Q + N * o / 10000000000)]

include T N2 gN κN in
/-- **The run as a block, by a walk straight through all parts**, against `doorAloneTour`.  A round trip in the door part must cost `o/10000` more than a walk, and no part may be shorter than about a cut. -/
theorem doorAlone_straight (hN : (N : ℝ) ≤ 100000) (lk : ∀ i < N, (1 - 5 / 100000) * o ≤ L i ∧ 0 ≤ κ i) (k0 : o / 10000 ≤ κ 0) :
    OneSidedMixBlock G lo hi o (growthNodes N S) (p 0) (p N) 0 := by
  have o0 := X.pos
  have No : 2 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N2) o0.le
  have band := doorAlone_band o
  have jn := doorAlone_join (N := N) (o := o) κN
  have card : ∀ c : ℝ, ∑ _j ∈ Finset.range N, c = N * c := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have run : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub hi S).trans hB)
  have sub : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, S i ⊆ B := fun hB i hi => (growth_sub hi S).trans hB
  set Γ : ℝ := ∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range N, max 0 (-κ j) with hD
  set Q : ℝ := ∑ j ∈ Finset.range N, g j with hQ
  obtain ⟨Q0, D0, f2⟩ : 0 ≤ Q ∧ 0 ≤ D ∧ 17 / 1000000 * (N * o) + 15 / 1000000 * D ≤ Γ := doorAlone_sums X W
  have sQ : ∑ j ∈ Finset.range (N + 1), g j = Q := by rw [Finset.sum_range_succ, gN, add_zero]
  have hN' := mul_le_mul_of_nonneg_right hN o0.le
  obtain ⟨n, hn⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(W i hi).2.off.memp, (W i hi).2.off.memq⟩
  have κ0 : ∀ i ≤ N, 0 ≤ κ i := fun i hi => by
    rcases hi.lt_or_eq with h | rfl
    exacts [(lk i h).2, κN.ge]
  have D1 : D = 0 := Finset.sum_eq_zero fun i hi => max_eq_left (by linarith [(lk i (Finset.mem_range.1 hi)).2])
  have Q1 : N * ((2 / 100000 - 1 / 1000000000) * o) ≤ Q := by
    rw [← card]; exact Finset.sum_le_sum fun i hi => by linarith [(lk i (Finset.mem_range.1 hi)).1, (W i (Finset.mem_range.1 hi).le).1.2.1]
  have h1 : 2 * (o / 10000) ≤ o := by linarith
  have low : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ Z, missLow G N p q (9 / 5 * o) (fun _ => o) Z w ≤ doorAloneTour G N p q o (o / 10000) Z w := fun w hw Z => doorAlone_tour_low X hm (by linarith) hw
  have keep : ∀ w, GrowthOk G (growthNodes N S) lo hi w → doorAloneKeep G p q A g Y o (o / 10000) (n + 1) w - 2 * (o / 10000) ≤
      2 * min (doorAloneTour G N p q o (o / 10000) Y w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + o / 10000) - (∑ i ∈ Finset.range (N + 1), A i + 5 / 10000000 * (N * o)) / 5000 - (Q - N * (2 * fullCutsBand * o - 2 * o) + 2 * (o / 10000) - N * o / 10000000000) := fun w hw => by
    have a := doorAlone_tour_ge (Z := Y) (n := n + 1) X hn hm (by linarith) h1 hw
    have m := closed_miss_ge (X.frame hm) (doorAlone_ports hm) (by rw [doorRuns_nodes]; exact doorRuns_ok hw) (by omega : 0 + 1 < N + 1)
    rw [doorAlone_cut_up] at m
    have f : doorAloneFirst G p q o (o / 10000) w ≤ o + o / 10000 := min_le_left _ _
    have s : missLow G N p q (9 / 5 * o) (fun _ => o) Y w = ∑ j ∈ Finset.range (N + 1), Y j w + (∑ j ∈ Finset.range (n + 1), missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w + missCut G p q (9 / 5 * o) (fun _ => o) 0 w) := by
      unfold missLow; rw [hn, Finset.sum_range_succ' _ (n + 1)]
    have b : ∑ j ∈ Finset.range (N + 1), Y j w + doorAloneFirst G p q o (o / 10000) w + ∑ j ∈ Finset.range (n + 1), missCut G p q (9 / 5 * o) (fun _ => o) (j + 1) w ≤ min (doorAloneTour G N p q o (o / 10000) Y w) (missLow G N p q (9 / 5 * o) (fun _ => o) Y w + o / 10000) := le_min a (by rw [s]; linarith)
    have e : ((n + 1 : ℕ) : ℝ) = N - 1 := by rw [hn]; push_cast; ring
    have sq := sQ
    unfold doorAloneKeep
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul, e]
    rw [show n + 1 + 2 = N + 1 by omega, sq]
    linarith
  refine doorAlone_make X T N2 W (d := o / 10000) (e := o / 10000) (Φ := doorAloneTour G N p q o (o / 10000) Y) (Φh := doorAloneTour G N p q o (o / 10000) Yh) (L' := max 0 (N * (2 * fullCutsBand * o - o) + (4 * fullCutsBand * o - 18 / 5 * o) - Q + N * o / 10000000000))
    (g' := Q - N * (2 * fullCutsBand * o - 2 * o) + 2 * (o / 10000) - N * o / 10000000000) (by linarith) le_rfl (by linarith) (by linarith) (by rw [jn, D1]; linarith)
    (fun w hw μ U u => ⟨doorAlone_tour_walk X k0 κ0 (fun i hi => (W i hi).2.off) hw U u, doorAlone_tour_walk X k0 κ0 (fun i hi => (W i hi).2.low) hw U u⟩) (fun w => doorAlone_tour_shift) (le_max_left _ _) ?_ ?_
    (fun B hB => (doorAlone_keep_out X.toDoorRunsCuts (run hB) (sub hB) hn X.last h1).mono (fun _ h => h) subset_rfl fun w hw => keep w (oneSidedNest_ok hB hw))
    (fun B hB => (doorAlone_keep_home X.toDoorRunsCuts (run hB) (sub hB) hn T X.last (by linarith) h1).mono (fun _ h => h) subset_rfl fun w hw => keep w (oneSidedNest_ok hB hw))
    (fun B hB => (doorAlone_low_trips X T N2 W gN hB (Or.inl le_rfl) fun w hw => ?_).1) fun B hB => (doorAlone_low_trips X T N2 W gN hB (Or.inl le_rfl) fun w hw => ?_).2
  · rw [band.1, band.2.1, band.2.2]
    rcases max_choice 0 (N * ((1 + 1 / 5000000000) * o) + (2 / 5 + 1 / 2500000000) * o - Q + N * o / 10000000000) with e | e <;> rw [e] <;> linarith
  · rw [jn, D1, band.1, band.2.1, band.2.2]
    rcases max_choice 0 (N * ((1 + 1 / 5000000000) * o) + (2 / 5 + 1 / 2500000000) * o - Q + N * o / 10000000000) with e | e <;> rw [e] <;> linarith
  all_goals
    have := le_min (low w (oneSidedNest_ok hB hw) Y) (by linarith : missLow G N p q (9 / 5 * o) (fun _ => o) Y w ≤ missLow G N p q (9 / 5 * o) (fun _ => o) Y w + o / 10000)
    linarith

omit X W in
/-- **A run of open cuts from a door without a link to a node, for any number `N ≥ 2` of cuts and parts of any depth, is a block of a row**, in both directions and without a loss.  `EstimatesDoorPairs.doorPairs_tail` lacks `9/20 o` here. -/
theorem doorAlone_run (X : DoorRunsLayout G lo hi N S p q o k) (T : ∀ i < N, ThreeOpen (k i)) (N2 : 2 ≤ N) (P : ∀ i < N, OneSidedMixGood G lo hi (S i) (p i) (q i) o) (eN : S N = {p N}) (ne : ∀ i < N, p i ≠ q i) :
    OneSidedMixBlock G lo hi o (growthNodes N S) (p 0) (p N) 0 := by
  have o0 := X.pos
  have No : 2 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N2) o0.le
  have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', i ≤ N → (OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R') ∧ (i = N → g = 0 ∧ κ = 0) := fun i => by
    rcases lt_trichotomy i N with h | h | h
    · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := P i h
      exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨⟨I, Q⟩, fun e => absurd e h.ne⟩⟩
    · subst h
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨⟨⟨le_rfl, by norm_num, by norm_num, by linarith⟩, by rw [← X.last, eN]; exact oneSidedMix_point _ o0.le⟩, fun _ => ⟨rfl, rfl⟩⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h' => absurd h' (by omega)⟩
  choose A Ah L g κ Y Yh F R R' W' using all
  have W := fun i hi => (W' i hi).1
  obtain ⟨gN, κN⟩ := (W' N le_rfl).2 rfl
  have run : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Y i) := fun hB i hi => (W i hi).2.run _ ((growth_sub hi S).trans hB)
  have sub : ∀ {B}, growthNodes N S ⊆ B → ∀ i ≤ N, S i ⊆ B := fun hB i hi => (growth_sub hi S).trans hB
  have g0 : ∀ i ≤ N, 0 ≤ g i := fun i hi => by have := (run subset_rfl i hi).posW; unfold threeW at this; linarith
  set Γ : ℝ := ∑ j ∈ Finset.range N, rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range N, max 0 (-κ j) with hD
  set Q : ℝ := ∑ j ∈ Finset.range N, g j with hQ
  set E : ℝ := ∑ j ∈ Finset.range (N + 1 + 1), rowLengthsLoss (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) j with hE
  have sQ : ∑ j ∈ Finset.range (N + 1), g j = Q := by rw [Finset.sum_range_succ, gN, add_zero]
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun j hj => g0 j (Finset.mem_range.1 hj).le
  have D0 : 0 ≤ D := Finset.sum_nonneg fun j _ => le_max_left _ _
  have jn : doorRunsJoin N o κ = N * o - D := by unfold doorRunsJoin; rw [Finset.sum_range_succ, κN]; simp [hD]
  have J0 : 0 ≤ doorRunsJoin N o κ := doorRuns_join_nonneg (fun i hi => (W i hi).1.2.2.2) o0.le κN.ge
  have card : ∀ c : ℝ, ∑ _j ∈ Finset.range N, c = N * c := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- what the parts gain together
  have f0 : (2 / 100000 - 23 / 100000000000) * (N * o) ≤ Γ + 2 / 100000 * Q := by
    have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range N) => doorAlone_gain o0 (W j (Finset.mem_range.1 hj).le).1
    rw [card, Finset.sum_add_distrib, ← Finset.mul_sum] at this; linarith
  have f2 : 17 / 1000000 * (N * o) + 15 / 1000000 * D ≤ Γ := by
    have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range N) => (W j (Finset.mem_range.1 hj).le).1.gain_gap o0
    rw [Finset.sum_add_distrib, card, ← Finset.mul_sum] at this; linarith
  have f1 : (2 / 100000 - 63 / 100000000000) * (N * o) + 1 / 1000000 * E ≤ Γ := by
    have e : E = ∑ j ∈ Finset.range N, rowLengthsLoss (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) (j + 1) := by
      rw [hE, Finset.sum_range_succ, Finset.sum_range_succ']; simp [rowLengthsLoss, RowLengthsOdd]
    have := Finset.sum_le_sum (s := Finset.range N) (f := fun j => (2 / 100000 - 63 / 100000000000) * o + 1 / 1000000 * rowLengthsLoss (N + 1) o (doorPairsNum L) (doorPairsNum g) (doorPairsNum κ) (j + 1)) fun j hj => by
      have J := (W j (Finset.mem_range.1 hj).le).1
      show _ ≤ rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j)
      unfold rowLengthsLoss
      split_ifs with u
      · exact J.gain_odd o0 u.2
      · rw [mul_zero, add_zero]; exact J.gain o0
    rw [Finset.sum_add_distrib, card, ← Finset.mul_sum] at this
    rw [e]; linarith
  have band := doorAlone_band o
  have gain := fun i (hi : i < N) => doorAlone_gain o0 (W i hi.le).1
  have sum : ∑ i ∈ Finset.range N, (rowLengthsGain o (2 * fullCutsBand * o) (L i) (g i) + 2 / 100000 * g i) = Γ + 2 / 100000 * Q := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the parts decide which plan is used
  have short : (∃ i < N, L i ≤ (1 - 5 / 100000) * o) → (N * ((2 / 100000 - 23 / 100000000000) * o) + 19 / 1000000 * o ≤ Γ + 2 / 100000 * Q) ∧ N * (17 / 1000000 * o) + 15 / 1000000 * D + 11 / 1000000 * o ≤ Γ := fun ⟨i, hi, c⟩ => by
    obtain ⟨a, b⟩ := doorAlone_gain_short o0 (W i hi.le).1 c
    refine ⟨sum ▸ doorAlone_sum_one hi gain (by linarith), ?_⟩
    have := doorAlone_sum_one (N := N) (f := fun j => rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) - 15 / 1000000 * max 0 (-κ j)) (a := 17 / 1000000 * o) (s := 11 / 1000000 * o) hi (fun j hj => by linarith [(W j hj.le).1.gain_gap o0]) (by linarith)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this; linarith
  have lack : (∃ i < N, κ i ≤ o / 10000) → (N * ((2 / 100000 - 23 / 100000000000) * o) + 999 / 100000000 * o ≤ Γ + 2 / 100000 * Q) ∧ N * (199 / 10000000 * o) + 25 / 1000000 * D ≤ Γ := fun ⟨i, hi, c⟩ => by
    refine ⟨sum ▸ doorAlone_sum_one hi gain (by linarith [doorAlone_gain_low o0 (W i hi.le).1 c]), ?_⟩
    have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range N) => doorAlone_gain_lack o0 (W j (Finset.mem_range.1 hj).le).1
    rw [Finset.sum_add_distrib, card, ← Finset.mul_sum] at this; linarith
  have cases3 : (∃ i < N, L i ≤ (1 - 5 / 100000) * o) ∨ (∃ i < N, κ i ≤ o / 10000) ∨ ((∀ i < N, (1 - 5 / 100000) * o ≤ L i ∧ 0 ≤ κ i) ∧ o / 10000 ≤ κ 0) := by
    by_cases c : ∃ i < N, L i ≤ (1 - 5 / 100000) * o
    · exact Or.inl c
    push Not at c
    by_cases c' : ∃ i < N, κ i ≤ o / 10000
    · exact Or.inr (Or.inl c')
    push Not at c'
    exact Or.inr (Or.inr ⟨fun i hi => ⟨(c i hi).le, by linarith [c' i hi]⟩, (c' 0 (by omega)).le⟩)
  by_cases hN : N < 32000
  · have hN' : (N : ℝ) * o ≤ 32000 * o := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) o0.le
    rcases cases3 with c | c | ⟨c, c'⟩
    · obtain ⟨a, b⟩ := short c
      exact doorAlone_light X T N2 W gN κN (Or.inl le_rfl) (by rw [band.1, band.2.1]; linarith) (by rw [band.1, band.2.1]; linarith)
    · obtain ⟨a, b⟩ := lack c
      by_cases j : o / 5 ≤ N * o - D
      · exact doorAlone_near X T N2 W gN κN j (by rw [band.1, band.2.2]; linarith)
      · have j := not_le.1 j
        exact doorAlone_light X T N2 W gN κN (Or.inl le_rfl) (by rw [band.1, band.2.1]; linarith) (by rw [band.1, band.2.1]; linarith)
    · exact doorAlone_straight X T N2 W gN κN (by exact_mod_cast (by omega : N ≤ 100000)) c c'
  have big : 32000 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hN) o0.le
  have eN' : ((N + 1 : ℕ) : ℝ) = N + 1 := by push_cast; ring
  by_cases hl : E ≤ ((N + 1 : ℕ) : ℝ) * o / 400
  swap
  · have hl := not_le.1 hl
    rw [eN'] at hl
    exact doorAlone_light X T N2 W gN κN (Or.inl le_rfl) (by rw [band.1, band.2.1]; linarith) (by rw [band.1, band.2.1]; linarith)
  have eb : ∑ j ∈ Finset.range (N + 1), fullCutsBonus (doorRunsKind k j) = ∑ j ∈ Finset.range N, fullCutsBonus (k j) := by
    rw [Finset.sum_range_succ']; simp [doorRunsKind, fullCutsBonus]
  by_cases hs : ∑ j ∈ Finset.range (N + 1), fullCutsBonus (doorRunsKind k j) ≤ ((N + 1 : ℕ) : ℝ) / 8000
  · exact doorAlone_block o0 le_rfl (doorAlone_long X T (by omega) ne W κN hs hl)
  have hs := mul_le_mul_of_nonneg_right (not_le.1 hs).le o0.le
  rw [eb, eN'] at hs
  have full := doorAlone_light X T N2 W gN κN (C := N * (2 * fullCutsBand * o - o) - (N + 1) / 8000 * o + 4 * o) (Or.inr (by linarith))
  rw [band.1] at full
  by_cases hN2 : N < 37000
  · rcases cases3 with c | c | ⟨c, c'⟩
    · exact full (by linarith [(short c).1]) (by linarith)
    · exact full (by linarith [(lack c).1]) (by linarith)
    · exact doorAlone_straight X T N2 W gN κN (by exact_mod_cast (by omega : N ≤ 100000)) c c'
  · have big : 37000 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hN2) o0.le
    exact full (by linarith) (by linarith)

end Tail

/-! ## A run inside a row -/

section Window

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o : ℝ} {S : ℕ → Finset V} {p q : ℕ → V} {k : ℕ → MissKind}

/-- **A run from the port `p 0` to a node `h`**, inside a row, with any number of open cuts before the last one. -/
theorem doorAlone_port_run {D : ℕ} {h : V} (o0 : 0 < o) (P : ∀ n ≤ D, OneSidedMixGood G lo hi (S n) (p n) (q n) o) (two : ∀ n ≤ D, p n ≠ q n) (cut : ∀ n < D, MissCut G p q n (k n)) (op : ∀ n < D, ThreeOpen (k n))
    (bnd : ∀ n < D, ∀ x y, (x = p n ∨ x = q n) → (y = p (n + 1) ∨ y = q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o)
    (apart : ∀ a b, a < b → b ≤ D → Disjoint (S a) (S b)) (only : ∀ a b, a < b → b ≤ D → ∀ x ∈ S a, ∀ y ∈ S b, G.Adj x y → b = a + 1 ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b)) (hh : ∀ n ≤ D, h ∉ S n)
    (h1 : ∀ x, (x = p D ∨ x = q D) → G.Adj x h) (h2 : ∀ n ≤ D, ∀ x ∈ S n, G.Adj x h → n = D ∧ (x = p D ∨ x = q D) ∧ o ≤ lo s(x, h) ∧ hi s(x, h) ≤ 2 * fullCutsBand * o)
    {E : Finset V} (hE : ∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S n) ∨ v = h) : OneSidedMixBlock G lo hi o E (p 0) h 0 := by
  rcases Nat.eq_zero_or_pos D with rfl | D1
  · have b0 := fun y hy => (h2 0 le_rfl y (by rcases hy with rfl | rfl; exacts [(P 0 le_rfl).mem.1, (P 0 le_rfl).mem.2]) (h1 y hy)).2.2
    have R := (P 0 le_rfl).fan (c := h) le_rfl (hh 0 le_rfl) (two 0 le_rfl) (h1 _ (Or.inl rfl)).symm (h1 _ (Or.inr rfl)).symm (fun y hy hyh => (h2 0 le_rfl y hy hyh.symm).2.1) o0 fun y hy => by rw [Sym2.eq_swap]; exact b0 y hy
    have e : insert h (S 0) = E := by
      ext v
      rw [hE, Finset.mem_insert]
      constructor
      · rintro (u | u)
        exacts [Or.inr u, Or.inl ⟨0, le_rfl, u⟩]
      · rintro (⟨n, hn, u⟩ | u)
        · obtain rfl : n = 0 := by omega
          exact Or.inr u
        · exact Or.inl u
    rw [e] at R
    exact R.flip.mono (by linarith)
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
  have key := doorAlone_run X opn (by omega) (fun n hn => by rw [Q1 n (by omega), f1 p n (by omega), f1 q n (by omega)]; exact P n (by omega)) (by rw [Q2, f2]) fun n hn => by rw [f1 p n (by omega), f1 q n (by omega)]; exact two n (by omega)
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

/-- **A run from a door to a node `h`**, inside a row: it begins at any port `b` of its first part, has any number of open cuts, and no loss. -/
theorem doorAlone_door_run {D : ℕ} {b h : V} (hb : b = p 0 ∨ b = q 0) (o0 : 0 < o) (P : ∀ n ≤ D, OneSidedMixGood G lo hi (S n) (p n) (q n) o) (two : ∀ n ≤ D, p n ≠ q n) (cut : ∀ n < D, MissCut G p q n (k n)) (op : ∀ n < D, ThreeOpen (k n))
    (bnd : ∀ n < D, ∀ x y, (x = p n ∨ x = q n) → (y = p (n + 1) ∨ y = q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o)
    (apart : ∀ a b, a < b → b ≤ D → Disjoint (S a) (S b)) (only : ∀ a b, a < b → b ≤ D → ∀ x ∈ S a, ∀ y ∈ S b, G.Adj x y → b = a + 1 ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b)) (hh : ∀ n ≤ D, h ∉ S n)
    (h1 : ∀ x, (x = p D ∨ x = q D) → G.Adj x h) (h2 : ∀ n ≤ D, ∀ x ∈ S n, G.Adj x h → n = D ∧ (x = p D ∨ x = q D) ∧ o ≤ lo s(x, h) ∧ hi s(x, h) ≤ 2 * fullCutsBand * o)
    {E : Finset V} (hE : ∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S n) ∨ v = h) : OneSidedMixBlock G lo hi o E b h 0 := by
  rcases hb with rfl | rfl
  · exact doorAlone_port_run o0 P two cut op bnd apart only hh h1 h2 hE
  · exact doorAlone_port_run (p := q) (q := p) o0 (fun n hn => (P n hn).flip) (fun n hn => (two n hn).symm) (fun n hn => doorPairs_cut_swap (cut n hn)) op (fun n hn x y hx hy => bnd n hn x y hx.symm hy.symm) apart
      (fun a b hab hb x hx y hy hxy => (only a b hab hb x hx y hy hxy).imp id (And.imp Or.symm Or.symm)) hh (fun x hx => h1 x hx.symm) (fun n hn x hx hxh => (h2 n hn x hx hxh).imp id (And.imp Or.symm id)) hE

end Window

/-! ## Rows with one condition on the order of the cuts -/

/-- **The order of the cuts** `0, …, M` of a row: `DoorPairsOrder` with the field `once` only.  A run of open cuts does not have a door at both ends: if there is no link, or a single link, into one of its first ports (`into`, `one`), then its last cut does not end before a door (`one`, `out`), unless the run has one part only. -/
structure DoorAloneOrder (M : ℕ) (k : ℕ → MissKind) : Prop where
  once : ∀ i j, i < j → j ≤ M → (k i = .one ∨ k i = .into) → (k j = .one ∨ k j = .out) → (∀ l, i < l → l < j → ThreeOpen (k l)) → j = i + 1

theorem doorAlone_order {M : ℕ} {k : ℕ → MissKind} (h : DoorPairsOrder M k) : DoorAloneOrder M k := ⟨h.once⟩

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o H' : ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind}

/-- **A row in which a run of open cuts may begin at a door without a link, or end at one, is a part**, for any number of parts.  The proof goes from the last part to the first: a run between two nodes is `doorAny_run`, a run between a door and a node is `doorAlone_door_run`, and every single link keeps the reserve `6/10^5 o`. -/
theorem doorAlone_good (X : DoorPairsLayout DoorAloneOrder G lo hi N S p q H o k H') (hspan : OneSidedMixSpan G lo hi) (P₀ : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) (H i)) : OneSidedMixGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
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
  -- a run of open cuts that begins at part `i`: it ends before a node, or at a door
  let Q : ℕ → Prop := fun i => ∃ D h, i + D < N ∧ (∀ n < D, ThreeOpen (k (i + n))) ∧ OneSidedMixHub G p q (i + D) h ∧ (i + D + 1 < N → k (i + D) = .into)
  let J : ℕ → Prop := fun i => ∃ D, 0 < D ∧ i + D < N ∧ (∀ n < D, ThreeOpen (k (i + n))) ∧ (k (i + D) = .out ∨ k (i + D) = .one)
  -- from a port of part `i` to the end, and from a node before part `i` to the end
  let A : ℕ → Prop := fun i => ¬ J i → ∀ b, (b = p i ∨ b = q i) → OneSidedMixBlock G lo hi o (T i) b (p N) 0
  let B : ℕ → Prop := fun i => ∀ c, c ∉ T i → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
    OneSidedMixBlock G lo hi o ({c} ∪ T i) c (p N) (6 / 100000 * o)
  have stop : ∀ d i, i + 1 + d = N → (ThreeOpen (k i) ∨ k i = .into) → Q i ∨ J i := by
    intro d
    induction d with
    | zero =>
      intro i hd hk
      have e : p (i + 1) = q (i + 1) := by rw [show i + 1 = N by omega]; exact F.last
      obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (hk.symm.imp id fun h => ⟨h, e⟩)
      exact Or.inl ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun u => by omega⟩
    | succ d ih =>
      intro i hd hk
      have more : ∀ {D}, ThreeOpen (k i) → (∀ n < D, ThreeOpen (k (i + 1 + n))) → ∀ n < D + 1, ThreeOpen (k (i + n)) := fun {D} h0 h n hn => by
        rcases n with _ | n
        · exact h0
        · rw [show i + (n + 1) = i + 1 + n by omega]; exact h n (by omega)
      rcases hk with hk | hk
      · have r : (ThreeOpen (k (i + 1)) ∨ k (i + 1) = .into) ∨ (k (i + 1) = .out ∨ k (i + 1) = .one) := by unfold ThreeOpen; cases k (i + 1) <;> simp
        rcases r with r | r
        · rcases ih (i + 1) (by omega) r with ⟨D, h, a1, a2, a3, a4⟩ | ⟨D, a0, a1, a2, a3⟩
          · rw [show i + 1 + D = i + (D + 1) by omega] at a1 a3 a4
            exact Or.inl ⟨D + 1, h, a1, more hk a2, a3, a4⟩
          · rw [show i + 1 + D = i + (D + 1) by omega] at a1 a3
            exact Or.inr ⟨D + 1, by omega, a1, more hk a2, a3⟩
        · exact Or.inr ⟨1, one_pos, by omega, fun n hn => by obtain rfl : n = 0 := by omega
                                                             exact hk, r⟩
      · obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (Or.inl hk)
        exact Or.inl ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun _ => hk⟩
  -- behind a single link, or a door without a link, no run ends at a door
  have ends : ∀ i, (k i = .one ∨ k i = .into) → ¬ J (i + 1) := fun i hk ⟨D, a0, a1, a2, a3⟩ => by
    have := X.order.once i (i + 1 + D) (by omega) (by omega) hk a3.symm fun l l1 l2 => by
      have := a2 (l - (i + 1)) (by omega)
      rwa [show i + 1 + (l - (i + 1)) = l by omega] at this
    omega
  have up : ∀ {i j v}, i ≤ j → v ∈ T j → v ∈ T i := fun hij hv => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv
    exact (hT _ _).2 ⟨l, by omega, b2, b3⟩
  have away : ∀ {i j v}, i < j → i ≤ N → v ∈ S i → v ∉ T j := fun hij hi hv hv' => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv'
    exact Finset.disjoint_left.1 (F.apart _ hi l b2 (by omega)) hv b3
  -- a piece `E` with the parts `i, …, i + D`, and then on from its node `z`
  have glue : ∀ {i D : ℕ} {z a : V} {r₁ r₂ : ℝ} {C E : Finset V}, i + D < N → (∀ c ∈ C, c ∉ T i ∧ ∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → (∀ v, v ∈ E ↔ v ∈ C ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = z) → (z ∈ S (i + D) ∨ z ∈ T (i + D + 1)) →
      (∀ x y, (x = p (i + D) ∨ x = q (i + D)) → (y = p (i + D + 1) ∨ y = q (i + D + 1)) → G.Adj x y → x = z ∨ y = z) → OneSidedMixBlock G lo hi o E a z r₁ → OneSidedMixBlock G lo hi o (insert z (T (i + D + 1))) z (p N) r₂ →
      OneSidedMixBlock G lo hi o (C ∪ T i) a (p N) (r₁ + r₂) := by
    intro i D z a r₁ r₂ C E a1 hC hE hz onl hR hA
    have zT : z ∈ T i := hz.elim (fun u => (hT _ _).2 ⟨_, by omega, by omega, u⟩) (up (by omega))
    have := hR.series hA (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
    · rwa [show E ∪ insert z (T (i + D + 1)) = C ∪ T i by
        ext v
        rw [Finset.mem_union, hE, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ((u | ⟨n, hn, u⟩ | rfl) | rfl | u)
          exacts [Or.inl u, Or.inr ((hT _ _).2 ⟨i + n, by omega, by omega, u⟩), Or.inr zT, Or.inr zT, Or.inr (up (by omega) u)]
        · rintro (u | u)
          · exact Or.inl (Or.inl u)
          · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 u
            by_cases hl : l ≤ i + D
            · exact Or.inl (Or.inr (Or.inl ⟨l - i, by omega, by rwa [show i + (l - i) = l by omega]⟩))
            · exact Or.inr (Or.inr ((hT _ _).2 ⟨l, by omega, b2, b3⟩))] at this
    · rcases Finset.mem_insert.1 hvT with u | hvT
      · exact u
      · rcases (hE v).1 hv with u | ⟨n, hn, u⟩ | u
        exacts [absurd (up (by omega) hvT) (hC v u).1, absurd hvT (away (by omega) (by omega) u), u]
    · rcases Finset.mem_insert.1 hy with u | hy
      · exact Or.inr u
      · rcases (hE x).1 hx with u | ⟨n, hn, u⟩ | u
        · exact absurd hy (away (by omega) (by omega) (port (by omega) ((hC x u).2 y (up (by omega) hy) hxy)))
        · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hy
          obtain ⟨e, e1, e2⟩ := F.only (i + n) l (by omega) b2 x u y b3 hxy
          obtain rfl : n = D := by omega
          obtain rfl : l = i + n + 1 := by omega
          exact onl x y e1 e2 hxy
        · exact Or.inl u
  have piece : ∀ (C : Finset V) i D z, ∃ E : Finset V, ∀ v, v ∈ E ↔ v ∈ C ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = z := fun C i D z =>
    ⟨C ∪ ((Finset.range (D + 1)).biUnion (fun n => S (i + n)) ∪ {z}), fun v => by
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
      simp only [Finset.mem_range, Nat.lt_succ_iff]⟩
  -- from a node with links to the next part to the end
  have cont : ∀ i < N, A (i + 1) → B (i + 1) → ∀ c, (c = p i ∨ c = q i) → (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) → ((∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y) ∨ ¬ J (i + 1)) →
      OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o) := by
    intro i hi hA hB c hc ⟨h, hh, hch⟩ nx
    have cS := port hi.le hc
    have cT := disj hi cS
    by_cases all : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y
    · exact hB c cT (fun y hy => ⟨all y hy, bnd hi hc hy (all y hy)⟩) fun y hy hcy => (edge cS hy hcy).2
    · obtain ⟨h', hhh⟩ := oneSided_other hh
      have no : ¬ G.Adj c h' := fun u => all fun z hz => by
        rcases miss_port hhh hz with rfl | rfl <;> assumption
      exact ((hA (nx.resolve_left all) h hh).hang cT hch (fun y hy hcy => (miss_port hhh (edge cS hy hcy).2).resolve_right fun e => no (e ▸ hcy)) o0 (bnd hi hc hh hch).1 (bnd hi hc hh hch).2).mono (by linarith)
  -- the same from the door of a cut
  have exit : ∀ i < N, A (i + 1) → B (i + 1) → (k i = .out ∨ k i = .one) → ∃ c c', GrowthPair p q i c c' ∧ (∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → x = c) ∧ OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o) := by
    intro i hi hA hB hk
    obtain ⟨c, c', hcc, hy, no, out⟩ := oneSidedMix_door (F.cut i hi) hk
    exact ⟨c, c', hcc, fun x y hx hy hxy => (miss_port hcc hx).resolve_right fun e => no y hy (e ▸ hxy), cont i hi hA hB c hcc.left hy (hk.imp (fun e => out e) fun e => ends i (Or.inl e))⟩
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
  -- a run that ends before a node, from any port `b` of its first part
  have alone : ∀ {i D b h}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → OneSidedMixHub G p q (i + D) h → (b = p i ∨ b = q i) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h) → OneSidedMixBlock G lo hi o E b h 0 := by
    intro i D b h i0 a1 a2 a3 hb E hE
    have hhS : h ∈ S (i + D + 1) := port a1 a3.1
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    refine doorAlone_door_run (S := fun n => S (i + n)) (p := fun n => p (i + n)) (q := fun n => q (i + n)) (k := fun n => k (i + n)) hb o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => oneSidedMix_cut_congr (F.cut (i + n) (by omega)) rfl rfl rfl rfl) a2 (fun n hn x y hx hy hxy => bnd (i := i + n) (by omega) hx hy hxy) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun n hn u => away (by omega) (by omega) u hhT) a3.2.1 (fun n hn x hx hxh => ?_) hE
    · obtain ⟨e, e1, e2⟩ := F.only _ _ (by omega) (by omega) x hx y hy hxy
      exact ⟨by omega, e1, e2⟩
    · obtain ⟨e, e1, e2⟩ := F.only (i + n) (i + D + 1) (by omega) a1 x hx h hhS hxh
      obtain rfl : n = D := by omega
      exact ⟨rfl, e1, bnd a1 e1 e2 hxh⟩
  -- a run from a node `c` that ends at a door: the same, read from any port `d` of its last part
  have astern : ∀ {i D c d}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → (d = p (i + D) ∨ d = q (i + D)) → c ∉ T i →
      (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = c) → OneSidedMixBlock G lo hi o E c d 0 := by
    intro i D c d i0 a1 a2 hd h0 h2 lim E hE
    have eq0 : i + (D - D) = i := by omega
    refine (doorAlone_door_run (D := D) (S := fun n => S (i + (D - n))) (p := fun n => p (i + (D - n))) (q := fun n => q (i + (D - n))) (k := fun n => (k (i + (D - 1 - n))).rev) hd o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => ?_) (fun n hn => threeOpen_rev (a2 _ (by omega))) (fun n hn x y hx hy hxy => ?_) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun n hn u => h0 ((hT _ _).2 ⟨i + (D - n), by omega, by omega, u⟩)) (fun x hx => ?_) (fun n hn x hx hxc => ?_) (h := c) (E := E) fun v => ?_).flip
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      exact doorAny_cut_rev (F.cut (i + (D - 1 - n)) (by omega)) (congrArg p e) (congrArg q e) (congrArg p e') (congrArg q e')
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      simp only [e, e'] at hx hy
      rw [Sym2.eq_swap]; exact bnd (by omega) hy hx hxy.symm
    · obtain ⟨e, e1, e2⟩ := F.only (i + (D - b)) (i + (D - a)) (by omega) (by omega) y hy x hx hxy.symm
      exact ⟨by omega, e2, e1⟩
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
      exact or_congr_left ⟨fun ⟨n, hn, u⟩ => ⟨D - n, by omega, by rwa [show D - (D - n) = n by omega]⟩, fun ⟨n, hn, u⟩ => ⟨D - n, by omega, u⟩⟩
  have main : ∀ d i, N ≤ i + d → i ≤ N → 0 < i → A i ∧ B i := by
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
      exact ⟨fun _ b hb => one hb ▸ PN, fun c hc h1 h2 => (PN.hang hc (h1 _ (Or.inl rfl)).1 (fun y hy h => one (h2 y hy h)) o0 (h1 _ (Or.inl rfl)).2.1 (h1 _ (Or.inl rfl)).2.2).mono (by linarith)⟩
    | succ d ih =>
      intro i hd hle i0
      rcases Nat.lt_or_ge i N with hiN | hiN
      swap
      · exact ih i (by omega) hle i0
      have none' : ∀ c ∈ (∅ : Finset V), c ∉ T i ∧ ∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i := fun c hc => absurd hc (Finset.notMem_empty c)
      have single : ∀ {c}, c ∉ T i → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → ∀ c' ∈ ({c} : Finset V), c' ∉ T i ∧ ∀ y ∈ T i, G.Adj c' y → y = p i ∨ y = q i := fun h0 h2 c' hc' => by
        rw [Finset.mem_singleton.1 hc']; exact ⟨h0, h2⟩
      -- on from the node behind a run
      have onward : ∀ {D h}, i + D < N → OneSidedMixHub G p q (i + D) h → (i + D + 1 < N → k (i + D) = .into) → h ∈ T (i + D + 1) ∧ OneSidedMixBlock G lo hi o (insert h (T (i + D + 1))) h (p N) 0 := fun {D h} a1 a3 a4 => by
        have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, port a1 a3.1⟩
        rw [Finset.insert_eq_self.2 hhT]
        refine ⟨hhT, (ih (i + D + 1) (by omega) a1 (by omega)).1 (fun u => ?_) h a3.1⟩
        by_cases v : i + D + 1 < N
        · exact ends (i + D) (Or.inr (a4 v)) u
        · obtain ⟨D', _, u, -⟩ := u; omega
      have kinds : (k i = .out ∨ k i = .one) ∨ (ThreeOpen (k i) ∨ k i = .into) := by
        unfold ThreeOpen; cases k i <;> simp
      rcases kinds with hk | hk
      · -- the part has a door
        obtain ⟨hA, hB⟩ := ih (i + 1) (by omega) (by omega) (by omega)
        obtain ⟨c, c', hcc, out, K⟩ := exit i hiN hA hB hk
        have cS := port hiN.le hcc.left
        refine ⟨fun _ b hb => ?_, fun c₀ h0 h1 h2 => ?_⟩
        · have R : OneSidedMixBlock G lo hi o (S i) b c 0 := by
            rcases miss_port hcc hb with rfl | rfl
            exacts [((P' i hiN.le hcc).block le_rfl o0.le).close hspan o0, (P' i hiN.le (miss_swap hcc)).block le_rfl o0.le]
          have := glue (D := 0) (C := ∅) hiN none' (fun v => ?_) (Or.inl cS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) R K
          · rw [Finset.empty_union] at this
            exact this.mono (by linarith)
          · exact ⟨fun u => Or.inr (Or.inl ⟨0, le_rfl, u⟩), fun u => by
              rcases u with u | ⟨n, hn, u⟩ | rfl
              · exact absurd u (Finset.notMem_empty v)
              · obtain rfl : n = 0 := by omega
                exact u
              · exact cS⟩
        · have ne : c ≠ c' := by
            rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [X.two i i0 hiN, (X.two i i0 hiN).symm]
          have hsub : S i ⊆ T i := by rw [split i hiN]; exact Finset.subset_union_left
          have R := (P' i hiN.le hcc).fan (c := c₀) le_rfl (fun h => h0 (hsub h)) ne (h1 _ hcc.left).1 (h1 _ hcc.right).1 (fun y hy h => miss_port hcc (h2 y (hsub hy) h)) o0 fun y hy => (h1 y (by
            rcases hy with rfl | rfl
            exacts [hcc.left, hcc.right])).2
          refine (glue (D := 0) (C := {c₀}) hiN (single h0 h2) (fun v => ?_) (Or.inl cS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) R K).mono (by linarith)
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact or_congr_right ⟨fun u => Or.inl ⟨0, le_rfl, u⟩, fun u => by
            rcases u with ⟨n, hn, u⟩ | rfl
            · obtain rfl : n = 0 := by omega
              exact u
            · exact cS⟩
      · refine ⟨fun hn b hb => ?_, fun c h0 h1 h2 => ?_⟩
        · -- a run from the port `b` to a node
          obtain ⟨D, h, a1, a2, a3, a4⟩ := (stop (N - (i + 1)) i (by omega) hk).resolve_right hn
          obtain ⟨hhT, K⟩ := onward a1 a3 a4
          obtain ⟨E, hE⟩ := piece ∅ i D h
          have := glue a1 none' hE (Or.inr hhT) (fun x y hx hy hxy => Or.inr (a3.2.2 x y hx hy hxy)) (alone i0 a1 a2 a3 hb E fun v => (hE v).trans (or_iff_right (Finset.notMem_empty v))) K
          rwa [Finset.empty_union, add_zero] at this
        · rcases stop (N - (i + 1)) i (by omega) hk with ⟨D, h, a1, a2, a3, a4⟩ | ⟨D, a0, a1, a2, a3⟩
          · -- a run between two nodes
            obtain ⟨hhT, K⟩ := onward a1 a3 a4
            obtain ⟨E, hE⟩ := piece {c} i D h
            have := glue a1 (single h0 h2) hE (Or.inr hhT) (fun x y hx hy hxy => Or.inr (a3.2.2 x y hx hy hxy))
              (ahead i0 a1 a2 a3 h0 h2 (Or.inl fun y hy => (h1 y hy).1) (fun y hy _ => (h1 y hy).2) E fun v => by rw [hE, Finset.mem_singleton]) K
            rwa [add_zero] at this
          · -- a run from the node `c` to a door
            obtain ⟨hA, hB⟩ := ih (i + D + 1) (by omega) (by omega) (by omega)
            obtain ⟨d, d', hdd, out, K⟩ := exit (i + D) a1 hA hB a3
            have dS := port a1.le hdd.left
            obtain ⟨E, hE⟩ := piece {c} i D d
            refine (glue a1 (single h0 h2) hE (Or.inl dS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) (astern i0 a1 a2 hdd.left h0 h2 h1 E fun v => ?_) K).mono (by linarith)
            rw [hE, Finset.mem_singleton]
            exact ⟨fun u => by
              rcases u with u | u | rfl
              exacts [Or.inr u, Or.inl u, Or.inl ⟨D, le_rfl, dS⟩], fun u => u.elim (fun u => Or.inr (Or.inl u)) Or.inl⟩
  -- the first part has one port only
  have N0 := F.some
  obtain ⟨hA, hB⟩ := main N 1 (by omega) (by omega) one_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := oneSidedNest_some (F.cut 0 N0)
  have e0 := F.first
  have one : ∀ {x}, (x = p 0 ∨ x = q 0) → x = p 0 := fun h => h.elim id fun h => h.trans e0.symm
  have kinds : (ThreeOpen (k 0) ∨ k 0 = .out) ∨ (k 0 = .one ∨ k 0 = .into) := by
    unfold ThreeOpen; cases k 0 <;> simp
  have K := cont 0 N0 hA hB (p 0) (Or.inl rfl) ⟨y, hy, one hx ▸ hxy⟩ (kinds.imp (fun h => oneSidedMix_first (F.cut 0 N0) e0 h) (ends 0))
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

/-- **The condition `DoorAloneOrder` is enough for all layers above a row.** -/
theorem doorAlone_sound : DoorPairsSound DoorAloneOrder :=
  ⟨doorAlone_good, fun _ => ⟨fun _ _ _ _ h => by rcases h with h | h <;> cases h⟩⟩

end Row

/-! ## Trees and levels -/

/-- **Trees of rows, at growth at least `9/5`**, in which a run of open cuts may begin right behind an inner `into` cut and end at a node, or the other way round: the box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorAlone_tree {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorAloneOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorPairs_tree_of doorAlone_sound h

/-- **Every tree of `EstimatesDoorPairs` is a tree of this file**, and so is every tree of `EstimatesDoorAny` (`doorPairs_tree_any`). -/
theorem doorAlone_tree_pairs {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorPairsOrder o X) : DoorPairsTree DoorAloneOrder o X := h.mono fun _ _ => doorAlone_order

/-- **Levels, any depth, rows of any lengths, any growth `≥ 9/5`.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` for all true weights. -/
theorem doorAlone_levels {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels DoorAloneOrder o n X) : FullCutsSolved n X := doorPairs_levels_of doorAlone_sound h0 h1 h

/-- **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`.** -/
theorem doorAlone_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (DoorPairsNested DoorAloneOrder I.known ∨ OneSidedNestAll I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 :=
  doorPairs_no_family_of doorAlone_sound h

/-- **A run of any length behind an inner `into` cut, up to the last node**: full or other open cuts, one `into` cut `j`, then open cuts to the end.  This is a pattern of this file, and it is no pattern of `EstimatesDoorPairs` if the run has an inner cut. -/
theorem doorAlone_into {M j : ℕ} {κ : ℕ → MissKind} (h0 : κ 0 = .full) (hM : κ M = .full) (j0 : 0 < j) (jM : j < M) (hj : κ j = .into) (ho : ∀ i ≤ M, i ≠ j → ThreeOpen (κ i)) :
    DoorPairsPattern DoorAloneOrder M κ ∧ (j + 2 ≤ M → ¬ DoorPairsPattern DoorPairsOrder M κ) := by
  refine ⟨⟨fun i hi => ?_, ⟨fun i j' hij hj' _ b _ => ?_⟩⟩, fun b h => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inl h0
    · rcases Nat.lt_or_ge i M with u | u
      · exact Or.inr (Or.inr (Or.inr ⟨i0, u⟩))
      · obtain rfl : i = M := by omega
        exact Or.inl hM
  · by_cases e : j' = j
    · rw [e, hj] at b
      rcases b with b | b <;> cases b
    · rcases ho j' hj' e with e | e | e <;> rw [e] at b <;> rcases b with b | b <;> cases b
  · rcases h.order.before j (by omega) (ho (j + 1) (by omega) (by omega)) with (e | e | e) | e | e | ⟨e, -⟩
    · rw [hj] at e; cases e
    · rw [hj] at e; cases e
    · rw [hj] at e; cases e
    · rw [hj] at e; cases e
    · rw [hj] at e; cases e
    · omega

/-- **The mirror image**: a run of any length from the first node up to an inner `out` cut `j`, then open cuts to the end. -/
theorem doorAlone_outward {M j : ℕ} {κ : ℕ → MissKind} (h0 : κ 0 = .full) (hM : κ M = .full) (j0 : 0 < j) (jM : j < M) (hj : κ j = .out) (ho : ∀ i ≤ M, i ≠ j → ThreeOpen (κ i)) :
    DoorPairsPattern DoorAloneOrder M κ ∧ (2 ≤ j → ¬ DoorPairsPattern DoorPairsOrder M κ) := by
  refine ⟨⟨fun i hi => ?_, ⟨fun i j' hij hj' a _ _ => ?_⟩⟩, fun b h => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inl h0
    · rcases Nat.lt_or_ge i M with u | u
      · exact Or.inr (Or.inr (Or.inr ⟨i0, u⟩))
      · obtain rfl : i = M := by omega
        exact Or.inl hM
  · by_cases e : i = j
    · rw [e, hj] at a
      rcases a with a | a <;> cases a
    · rcases ho i (by omega) e with e | e | e <;> rw [e] at a <;> rcases a with a | a <;> cases a
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rcases h.order.after n (by omega) (by omega) (ho n (by omega) (by omega)) with (e | e | e) | e | e | ⟨e, -⟩
    · rw [hj] at e; cases e
    · rw [hj] at e; cases e
    · rw [hj] at e; cases e
    · rw [hj] at e; cases e
    · rw [hj] at e; cases e
    · omega

/-- **The new rows occur at every depth, for all lengths of the runs**: for every `n`, and every pattern `κ` of `doorAlone_into` or `doorAlone_outward` in a row of `M` rows of `M` boxes, there is a box of level `n + 2` in which every one of these rows, and the row of the rows, has the cuts `κ`.
It is an instance with `ϑ = 2`, and it is solved. -/
theorem doorAlone_exists {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M j : ℕ} {κ : ℕ → MissKind} (k0 : κ 0 = .full) (kM : κ M = .full) (j0 : 0 < j) (jM : j < M) (hj : κ j = .into ∨ κ j = .out) (ho : ∀ i ≤ M, i ≠ j → ThreeOpen (κ i)) :
    ∃ Y : Fin M → Fin M → GrowthBox, (∀ j i, DoorPairsLevels DoorAloneOrder o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) :=
  have h : DoorPairsPattern DoorAloneOrder M κ := hj.elim (fun hj => (doorAlone_into k0 kM j0 jM hj ho).1) fun hj => (doorAlone_outward k0 kM j0 jM hj ho).1
  doorPairs_exists_of doorAlone_sound h0 h1 n (by omega) (fun _ => M) (fun _ => by omega) (fun _ => κ) (fun _ => h) h

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorAlone
