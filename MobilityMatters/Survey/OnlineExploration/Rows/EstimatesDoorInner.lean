module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorShort

@[expose] public section

/-!
# Online exploration, variant `estimates`: short two-door runs of pair cuts in every row of trees of any depth, with growth at least `2 (1 + 10^-10)`, at `ϑ = 2`

Hub task #7693 (continues #7682, `EstimatesDoorShort`, obstacle (B) there), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The task is solved in part**: the runs may stand in every row of every level, with one constant for all depths, but their inner cuts are pairs only (no full cuts, no cuts with three links), and a row has at most `10^9` cuts.

A *pair cut* has two links that join the ports of two neighbouring parts one to one.  A *two-door run* here is a chain of parts with pair cuts between them and one single link at both ends.  `o` is the lower end of the cuts of a row.
In `EstimatesDoorShort` a run with fewer than `10^10` cuts, none of them full, was allowed in the outermost row only.

## Results

1. **A row is a part again** (`doorInner_row`, `doorInner_layout`).  The row has a single link at both ends, and between them pairs and single links in any order, at most `10^9` cuts.  So it is a chain of two-door runs of any lengths, and two neighbours share one single link.
2. **So for nested rows of any depth** (`doorInner_nest`, `doorInner_plan`), for growth at least `2 (1 + 10^-10)` from level to level.  `DoorInnerOrder` is a new sound order for `DoorShortNest`.  It is no instance of `DoorPairsSound`, because rows of full cuts are not in it, and the invariant is another one.
3. **Instances** (`doorInner_tree`, `doorInner_levels`): each such tree is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights.  The constant does not depend on the depth.
4. **They exist at every depth**, with short runs in every row above level `0` (`doorInner_exists`), for example one pair cut in each row.  With two parts or more these rows are no patterns of `EstimatesDoorNoFull` (`doorInner_run_new`).
5. **No family of these instances proves row E2 at `ϑ = 2`** (`doorInner_no_family`).

## Why it works

*The invariant* (`DoorInnerCosts`).  Let `F` be the price of a walk through a part and `R` that of a round trip.  Both are compared with twice the cost `c` of what offline does there, and offline may do the same or the other thing:

| | offline walks | offline goes round | offline makes two closed tours |
|---|---|---|---|
| the robot walks | `F + g ≤ 2 c` | `F + g + Q ≤ 2 c` | `F + g + Q ≤ 2 c + (2 + 10^-10) H` |
| the robot goes round | `R + g ≤ 2 c + Q` | `R + g ≤ 2 c` | `R + g ≤ 2 c + (2 + 10^-10) H` |

`g ≥ 0` is the gain, and `F, R ≤ 10^11 g`.  **The number `Q` may have any sign**: a part may be cheap to walk or cheap to go round.  `H` is what a cut beside the part weighs at least.

*Sides* (`DoorInnerSides`).  With the ports named so that each pair joins like to like (`doorInner_align`), a tour has a side at each cut.  Two links keep the side.  A single link fixes it: for a walk by the ports of the link, and for a closed tour by parity.  A part is walked if its two sides differ.
So the parts that offline walks are not free, and the robot takes the best choice among all choices that offline has (`doorInner_best`).  Then its sum of the numbers `Q i` is at least that of offline, and **the turn in a run costs no gain**: the gain of a row is the sum of the gains of its parts and `o / 4`.
This is where the older invariants lost a part of the gain at each level.

*Round trips* (`doorInner_threshold`, `doorInner_round_tail`).  At a pair cut the robot can see to the rest of the row over either link.  It takes the first one if this weighs at most `3/2 o`, and else the other one.  This costs at most `2 min + o` and a little, and at most `2 max` (`doorInnerPay`).

*Two closed tours* in a part save at most `(2 + 10^-10) o`.  The cuts beside the part then have at least `2 o` of passages to spare (`doorInner_charge`), but for one place in the row, and there the next cut of the level above pays.  Here the growth `2 (1 + 10^-10)` is used.

All bounds are proved; no computation or search was used for this file.

## Status

"Costs" is `DoorInnerCosts`, "good" is `DoorInnerGood` (costs with some numbers, and `Q = 0` if both ports are the same node), "cuts" is `DoorInnerCuts` (links in aligned names with weights in `[o, 2 (1 + 10^-10) o]`), "thin" is `DoorInnerThin` (no other links, and two ports beside two links), "run" is `ClosedRun` with one lower end `o`, "growth" is `2 (1 + 10^-10) ≤ o 0` and `2 (1 + 10^-10) o n ≤ o (n + 1)`.

| Source | Lean | Status |
|---|---|---|
| (none) ways to pass a pair cut or a single link, in numbers | `doorInner_cap_nonneg`, `doorInner_times`, `doorInner_ways`, `doorInner_pair_odd`, `doorInner_pair_even`, `doorInner_single_num` | PROVED (hypotheses: `o > 0`, weights at least `o`, but for the first three also at most `2 (1 + 10^-10) o`; the parity; for `doorInner_ways` some passage; for `doorInner_times` only `x ≥ 0` and `n ≤ A`) |
| (none) costs from the other end, for larger `H`, of a node, of a link | `DoorInnerCosts.flip`, `DoorInnerCosts.mono`, `doorInner_node`, `doorInner_link` | PROVED (hypotheses: costs; `H ≤ H₁`; `H ≥ 0`; for a link its interval in `[o, 2 (1 + 10^-10) o]`, `o > 0`, and `2 (1 + 10^-10) o ≤ H`) |
| (none) ports; plans through one part | `doorInner_port_self`, `doorInner_port_of`, `doorInner_port_ne`, `doorInner_port_xor`, `doorInner_pair_port`, `DoorInnerCosts.go`, `DoorInnerCosts.port` | PROVED (hypotheses: `x` is a port; the two ports differ; a `GrowthPair`; costs, the part in `B`) |
| (none) **round the rest of the row over the better link** | `doorInner_detour`, `doorInner_pay_comm`, `doorInner_pay_sum`, `doorInner_threshold` | PROVED (hypotheses: links in `B`; a plan that visits both ports; round trips behind both links at the same price; both weights in `[o, 2 (1 + 10^-10) o]`, `o > 0`) |
| (none) plans through a row | `doorInner_tail_step`, `doorInner_tail_last`, `doorInner_tail_zero`, `doorInner_branch`, `DoorInnerCuts.known`, `doorInner_walk_tail`, `doorInner_round_tail`, `doorInner_plans`, `doorInner_plans_all` | PROVED (hypotheses: cuts, costs of all parts, the row in `B`, sides for a walk and for a closed tour, one node as port at both ends, and `o > 0` for round trips) |
| (none) the row read from the other end | `DoorInnerCuts.rev`, `DoorInnerSides.rev`, `doorInner_rev_cost` | PROVED (hypotheses: cuts; sides; none for the last) |
| (none) passages of the cuts | `doorInner_sum_two`, `doorInner_sum_one`, `doorInner_member`, `doorInner_support`, `doorInner_two`, `doorInner_one`, `doorInner_cut` | PROVED (hypotheses: for sums, all other places are `0`; for the others a run, and for the last three thin and the kind of the cut; for `doorInner_cut` also `o > 0` and weights in `[o, 2 (1 + 10^-10) o]`) |
| (none) **who pays for two closed tours in a part** | `doorInner_save_nonneg`, `doorInner_save_eq`, `doorInner_charge`, `doorInner_even_p`, `doorInner_loss_le`, `doorInner_loss_end`, `doorInner_loss_sum` | PROVED (hypotheses: `o > 0`, run, thin, inner parts have two ports; for `doorInner_charge` equal parities at each port and one side with both ports in use) |
| (none) a row falls apart at one place at most | `doorInner_once_sum`, `doorInner_apart` | PROVED (hypotheses: run, `o > 0`; for the first at most one place) |
| (none) the parts against offline, for all sides of the robot | `doorInner_parts` | PROVED (hypotheses: run, thin, costs of all parts, inner parts have two ports, `Q = 0` at both ends, weights in the intervals) |
| (none) best sides; two single links at the ends | `doorInner_best`, `doorInner_ends` | PROVED (hypotheses: none; for the second `c ≥ 0`, `2 ≤ N`, the first and the last cut are single links) |
| (none) **a row of parts is a part** | `doorInner_row` | PROVED (hypotheses: `MissFrame` with one lower end `o`, cuts, thin, costs of all parts, `2 ≤ N ≤ 10^9` cuts, single links at both ends, inner parts have two ports, `Q = 0` at both ends, `2 (1 + 10^-10) o ≤ H'`) |
| (none) names for the ports | `DoorInnerGood.flip`, `doorInner_align`, `doorInner_frame` | PROVED (hypotheses: good; the cuts have the kinds `k i`; a `MissFrame`) |
| (none) **the same for the layout of `EstimatesDoorPairs`** | `doorInner_layout` | PROVED (hypotheses: `DoorPairsLayout DoorInnerOrder`, `2 ≤ N`, `2 (1 + 10^-10) o ≤ H'`, good parts) |
| (none) **nested rows of any depth; the plan** | `doorInner_nest_node`, `doorInner_nest`, `doorInner_plan` | PROVED (hypothesis: `DoorShortNest DoorInnerOrder`, which contains the growth; for the first any order and `p = q`) |
| (none) **instances with `ϑ = 2`, ratio `≤ 2 - 1/(1.5 · 10^11)`, any depth** | `doorInner_tree_plan`, `doorInner_tree` | PROVED (hypothesis: `DoorShortTree DoorInnerOrder o X`; for the first a copy on `Fin m`) |
| (none) levels | `doorInner_levels_tree`, `doorInner_levels` | PROVED (hypotheses: growth, `DoorPairsLevels DoorInnerOrder o n X`) |
| (none) **short runs in all rows of all levels**, and they are new | `doorInner_run_pattern`, `doorInner_run_new`, `doorInner_exists` | PROVED (hypotheses: `1 ≤ M` and `M + 1 ≤ 10^9`, for the second `2 ≤ M`; for the last growth and the same bounds for all `ℓ n`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorInner_no_family` | PROVED (hypothesis: every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) the same with full cuts or cuts with three links in a row | none | NOT STATED |
| (none) the same for rows with more than `10^9` cuts | none | NOT STATED |
| (none) the same for growth in `[9/5, 2 (1 + 10^-10))` | none | NOT STATED |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Inner cuts that are full or have three links**, in any row.  Offline can then join both ports of a part to the rest with two passages through one cut, and the account per cut (`doorInner_charge`) fails.  Such rows are neither solved nor refuted here.
* Rows with more than `10^9` cuts.  The bound is used in `doorInner_row` only: each cut loses up to `4 · 10^-10 o`, and the single links at the ends pay for it.
* Rows whose first cut is not `into` or whose last cut is not `out`, but for the single link between two nodes; and inner `into` and `out` cuts.  So a run without a single link at both of its ends is not covered.
* Trees that mix these rows with rows of the older orders (`DoorPairsOrder`, `DoorNoFullOrder`) at other levels.  The older files use another invariant, and no step from one to the other is proved.
* Growth in `[9/5, 2 (1 + 10^-10))` from one level to the next.
* Intervals of a cut outside `[o, 2 (1 + 10^-10) o]`, cuts of different weights in one row, and links other than those between the ports of neighbouring parts.
* `ϑ` other than `2`.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorInner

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

/-! ## One pair cut, in numbers -/

section Numbers

variable {o x y : ℝ} {A B : ℕ}

/-- **What a pair cut costs there and back**, with the links `x` and `y`: at most twice the dearer link, and at most twice the cheaper one and a little more than `o`. -/
noncomputable def doorInnerPay (o x y : ℝ) : ℝ := min (2 * max x y) (2 * min x y + (1 + 4 / 10000000000) * o)

/-- What two closed tours in a part may save at the cut beside it, if the links are passed `A` and `B` times. -/
noncomputable def doorInnerCap (o : ℝ) (A B : ℕ) : ℝ := if A = 0 ∨ B = 0 then 0 else if Odd A ∧ Odd B then o else 2 * o

theorem doorInner_cap_nonneg (o0 : 0 < o) : 0 ≤ doorInnerCap o A B := by unfold doorInnerCap; split_ifs <;> linarith

theorem doorInner_times {n : ℕ} (h : n ≤ A) (x0 : 0 ≤ x) : n * x ≤ A * x := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) x0

/-- The four ways to pass a pair cut: over one link only, or over both. -/
theorem doorInner_ways (o0 : 0 < o) (hx : o ≤ x) (hy : o ≤ y) (n0 : A + B ≠ 0) :
    (doorInnerCap o A B = 0 ∧ ((Odd (A + B) ∧ (x ≤ A * x + B * y ∨ y ≤ A * x + B * y)) ∨ (Even (A + B) ∧ (2 * x ≤ A * x + B * y ∨ 2 * y ≤ A * x + B * y)))) ∨
      (doorInnerCap o A B = o ∧ Even (A + B) ∧ x + y ≤ A * x + B * y) ∨ (doorInnerCap o A B = 2 * o ∧ Odd (A + B) ∧ x + y + min x y ≤ A * x + B * y) ∨
      (doorInnerCap o A B = 2 * o ∧ Even (A + B) ∧ 2 * x + 2 * y ≤ A * x + B * y) := by
  have x0 : 0 ≤ x := by linarith
  have y0 : 0 ≤ y := by linarith
  have ax : 0 ≤ A * x := mul_nonneg (Nat.cast_nonneg _) x0
  have ay : 0 ≤ B * y := mul_nonneg (Nat.cast_nonneg _) y0
  unfold doorInnerCap
  by_cases c : A = 0 ∨ B = 0
  · refine Or.inl ⟨ite_eq_left c, ?_⟩
    rcases Nat.even_or_odd (A + B) with e | e
    · refine Or.inr ⟨e, ?_⟩
      rcases c with rfl | rfl
      · have := doorInner_times (x := y) (show 2 ≤ B by rw [zero_add] at e n0; obtain ⟨m, hm⟩ := e; omega) y0
        push_cast at *; right; linarith
      · have := doorInner_times (x := x) (show 2 ≤ A by rw [add_zero] at e n0; obtain ⟨m, hm⟩ := e; omega) x0
        push_cast at *; left; linarith
    · refine Or.inl ⟨e, ?_⟩
      rcases c with rfl | rfl
      · have := doorInner_times (x := y) (show 1 ≤ B by omega) y0
        push_cast at *; right; linarith
      · have := doorInner_times (x := x) (show 1 ≤ A by omega) x0
        push_cast at *; left; linarith
  · rw [ite_eq_right c]
    rw [not_or] at c
    have a1 := doorInner_times (x := x) (show 1 ≤ A by omega) x0
    have b1 := doorInner_times (x := y) (show 1 ≤ B by omega) y0
    push_cast at a1 b1
    by_cases d : Odd A ∧ Odd B
    · exact Or.inr (Or.inl ⟨ite_eq_left d, d.1.add_odd d.2, by linarith⟩)
    · rw [ite_eq_right d]
      have two : Even A → 2 * x ≤ A * x := fun e => by
        have := doorInner_times (x := x) (show 2 ≤ A by obtain ⟨m, hm⟩ := e; omega) x0
        push_cast at this; exact this
      have two' : Even B → 2 * y ≤ B * y := fun e => by
        have := doorInner_times (x := y) (show 2 ≤ B by obtain ⟨m, hm⟩ := e; omega) y0
        push_cast at this; exact this
      rcases Nat.even_or_odd A with e | e <;> rcases Nat.even_or_odd B with f | f
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, e.add f, by linarith [two e, two' f]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, e.add_odd f, by linarith [two e, min_le_left x y]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, e.add_even f, by linarith [two' f, min_le_right x y]⟩))
      · exact absurd ⟨e, f⟩ d

/-- **A pair cut that offline passes an odd number of times**: what the robot pays on a walk and on a round trip. -/
theorem doorInner_pair_odd (o0 : 0 < o) (hx : o ≤ x) (hy : o ≤ y) (hx' : x ≤ 2 * fullCutsBand * o) (hy' : y ≤ 2 * fullCutsBand * o) (h : Odd (A + B)) :
    max x y + 2 * doorInnerCap o A B ≤ 2 * (A * x + B * y) + 2 / 10000000000 * o ∧ doorInnerPay o x y + 2 * doorInnerCap o A B ≤ 2 * (A * x + B * y) + (1 + 4 / 10000000000) * o := by
  have n0 : A + B ≠ 0 := fun e => by rw [e] at h; exact absurd h (by decide)
  have ne : ¬ Even (A + B) := Nat.not_even_iff_odd.2 h
  have hm := min_add_max x y
  have m1 := le_min hx hy
  have m2 := max_le hx' hy'
  have m3 := min_le_left x y
  have m4 := min_le_right x y
  have p1 : doorInnerPay o x y ≤ _ := min_le_left _ _
  have p2 : doorInnerPay o x y ≤ _ := min_le_right _ _
  unfold fullCutsBand at m2
  rcases doorInner_ways o0 hx hy n0 with ⟨c, ⟨-, e⟩ | ⟨e, -⟩⟩ | ⟨-, e, -⟩ | ⟨c, -, e⟩ | ⟨-, e, -⟩
  · rw [c]; rcases e with e | e <;> constructor <;> linarith
  · exact absurd e ne
  · exact absurd e ne
  · rw [c]; constructor <;> linarith
  · exact absurd e ne

/-- **A pair cut that offline passes an even number of times**; `61/10 o` is the price of leaving it out. -/
theorem doorInner_pair_even (o0 : 0 < o) (hx : o ≤ x) (hy : o ≤ y) (hx' : x ≤ 2 * fullCutsBand * o) (hy' : y ≤ 2 * fullCutsBand * o) (h : Even (A + B)) :
    max x y + 2 * doorInnerCap o A B + (1 + 4 / 10000000000) * o ≤ 2 * (A * x + B * y) + 4 / 10000000000 * o + (if A + B = 0 then 61 / 10 * o else 0) ∧
      doorInnerPay o x y + 2 * doorInnerCap o A B ≤ 2 * (A * x + B * y) + (if A + B = 0 then 61 / 10 * o else 0) := by
  have ne : ¬ Odd (A + B) := Nat.not_odd_iff_even.2 h
  have hm := min_add_max x y
  have m1 := le_min hx hy
  have m2 := max_le hx' hy'
  have m3 := min_le_left x y
  have m4 := min_le_right x y
  have p1 : doorInnerPay o x y ≤ _ := min_le_left _ _
  have p2 : doorInnerPay o x y ≤ _ := min_le_right _ _
  unfold fullCutsBand at m2
  by_cases n0 : A + B = 0
  · obtain ⟨rfl, rfl⟩ : A = 0 ∧ B = 0 := by omega
    simp only [doorInnerCap, true_or, ite_true, Nat.cast_zero, zero_mul, add_zero, mul_zero]
    constructor <;> linarith
  rw [ite_eq_right n0]
  rcases doorInner_ways o0 hx hy n0 with ⟨c, ⟨e, -⟩ | ⟨-, e⟩⟩ | ⟨c, -, e⟩ | ⟨-, e, -⟩ | ⟨c, -, e⟩
  · exact absurd e ne
  · rw [c]; rcases e with e | e <;> constructor <;> linarith
  · rw [c]; constructor <;> linarith
  · exact absurd e ne
  · rw [c]; constructor <;> linarith

/-- A single link of weight `x` that offline passes `n` times. -/
theorem doorInner_single_num {n : ℕ} (o0 : 0 < o) (hx : o ≤ x) (hx' : x ≤ 2 * fullCutsBand * o) :
    (Odd n → x + o ≤ 2 * (n * x) ∧ 2 * x ≤ 2 * (n * x)) ∧ (Even n → x + 3 * o ≤ 2 * (n * x) + (if n = 0 then 61 / 10 * o else 0) ∧ 2 * x + 2 * o ≤ 2 * (n * x) + if n = 0 then 61 / 10 * o else 0) := by
  have x0 : 0 ≤ x := by linarith
  unfold fullCutsBand at hx'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := doorInner_times (x := x) (show 1 ≤ n from h.pos) x0
    push_cast at this
    constructor <;> linarith
  · by_cases c : n = 0
    · subst c; simp only [Nat.cast_zero, zero_mul, ite_true]; constructor <;> linarith
    · have := doorInner_times (x := x) (show 2 ≤ n by obtain ⟨m, hm⟩ := h; omega) x0
      push_cast at this
      rw [ite_eq_right c]
      constructor <;> linarith

end Numbers

/-! ## The four numbers of a part -/

section Parts

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H H₁ g Q : ℝ} {F R : (Sym2 V → ℝ) → ℝ}

/-- **What a part costs**: `F` is the price of a walk from port to port, `R` that of a round trip, both for all weights.
The robot walks or goes round, and offline walks (`Odd`) or goes round (`Even`, ports joined).  `g` is the gain against twice the offline cost if both do the same.  If only offline goes round, the gain is `Q` more; if only the robot goes round, it is `Q` less.
**`Q` may have any sign.**  Two closed offline tours that are not joined save a little more than `2 H` at most.  The gain is a fixed part of all costs (`capF`, `capR`), so it stays at every level. -/
structure DoorInnerCosts (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H g Q : ℝ) (F R : (Sym2 V → ℝ) → ℝ) : Prop where
  memp : p ∈ S
  memq : q ∈ S
  posg : 0 ≤ g
  thru : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p q S F
  back : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q p S F
  loop : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S R
  pool : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q q S R
  odd : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Odd (closedDeg S μ p) → F w + g ≤ 2 * closedCost S μ w ∧ R w + g ≤ 2 * closedCost S μ w + Q
  even : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → ClosedJoin S p q μ → F w + g + Q ≤ 2 * closedCost S μ w ∧ R w + g ≤ 2 * closedCost S μ w
  split : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) →
    F w + g + Q ≤ 2 * closedCost S μ w + (2 + 1 / 10000000000) * H ∧ R w + g ≤ 2 * closedCost S μ w + (2 + 1 / 10000000000) * H
  capF : ∀ w, GrowthOk G S lo hi w → F w ≤ 100000000000 * g
  capR : ∀ w, GrowthOk G S lo hi w → R w ≤ 100000000000 * g

theorem DoorInnerCosts.flip (P : DoorInnerCosts G lo hi S p q H g Q F R) : DoorInnerCosts G lo hi S q p H g Q F R := by
  have ev : ∀ {μ}, ClosedUse G S q p μ → (Even (closedDeg S μ p) ↔ Even (closedDeg S μ q)) := fun U => oneSidedNest_ports (oneSidedNest_use_swap U) P.memp P.memq
  exact ⟨P.memq, P.memp, P.posg, P.back, P.thru, P.pool, P.loop, fun w hw μ U h => P.odd w hw μ (oneSidedNest_use_swap U) (by rw [← Nat.not_even_iff_odd] at h ⊢; exact fun e => h ((ev U).1 e)),
    fun w hw μ U h J => P.even w hw μ (oneSidedNest_use_swap U) ((ev U).2 h) (oneSidedNest_join_swap J P.memq), fun w hw μ U h => P.split w hw μ (oneSidedNest_use_swap U) ((ev U).2 h), P.capF, P.capR⟩

omit [DecidableEq V] in
theorem DoorInnerCosts.mono (P : DoorInnerCosts G lo hi S p q H g Q F R) (h : H ≤ H₁) : DoorInnerCosts G lo hi S p q H₁ g Q F R :=
  ⟨P.memp, P.memq, P.posg, P.thru, P.back, P.loop, P.pool, P.odd, P.even, fun w hw μ U e => by obtain ⟨a, b⟩ := P.split w hw μ U e; constructor <;> linarith, P.capF, P.capR⟩

omit [DecidableEq V] in
/-- A single node. -/
theorem doorInner_node (v : V) (h0 : 0 ≤ H) : DoorInnerCosts G lo hi {v} v v H 0 0 (fun _ => 0) fun _ => 0 := by
  have c := closed_node (G := G) (lo := lo) (hi := hi) v
  have st : ∀ B, {v} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) v v {v} fun _ => (0 : ℝ) := fun B hB => growth_stay (hB (Finset.mem_singleton_self v)) (by simp) fun _ _ => le_rfl
  refine ⟨c.memp, c.memq, le_rfl, st, st, st, st, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun _ _ => by simp, fun _ _ => by simp⟩
  · have := c.walk w hw μ U h; constructor <;> linarith
  · have := c.round w hw μ U h J; constructor <;> linarith
  · have := c.split w hw μ U h; constructor <;> linarith

/-- **A part that is one link.** -/
theorem doorInner_link {a b : V} {o : ℝ} (hab : G.Adj a b) (o0 : 0 < o) (h1 : o ≤ lo s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * o) (hH : 2 * fullCutsBand * o ≤ H) :
    DoorInnerCosts G lo hi {a, b} a b H (1 / 10000000000 * o) (1 / 10000000000 * o) (fun w => w s(a, b)) fun w => 2 * w s(a, b) := by
  have ne := hab.ne
  have ma : a ∈ ({a, b} : Finset V) := by simp
  have mb : b ∈ ({a, b} : Finset V) := by simp
  have num : ∀ {w}, GrowthOk G {a, b} lo hi w → o ≤ w s(a, b) ∧ w s(a, b) ≤ 2 * fullCutsBand * o := fun hw => by
    have := hw a b ⟨hab, ma, mb⟩
    exact ⟨h1.trans this.1, this.2.trans h2⟩
  have cost : ∀ {μ} (w : Sym2 V → ℝ), ClosedUse G {a, b} a b μ → closedCost {a, b} μ w = μ s(a, b) * w s(a, b) ∧ closedDeg {a, b} μ a = μ s(a, b) := fun {μ} w U => by
    have z1 := oneSidedNest_loop U ma
    have z2 := oneSidedNest_loop U mb
    constructor
    · unfold closedCost
      rw [Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, z1, z2, Sym2.eq_swap (a := b) (b := a)]; push_cast; ring
    · unfold closedDeg; rw [Finset.sum_pair ne, z1, zero_add]
  have go : ∀ {B : Finset V} {x y : V}, x ∈ B → y ∈ B → G.Adj x y → s(x, y) = s(a, b) → (∀ v ∈ ({a, b} : Finset V), v ∈ ({x, y} : Finset V)) →
      GrowthPlan G B (GrowthOk G B lo hi) x y {a, b} (fun w => w s(a, b)) ∧ GrowthPlan G B (GrowthOk G B lo hi) x x {a, b} fun w => 2 * w s(a, b) := fun {B x y} hx hy h e cov => by
    have c1 := oneSidedNest_cross (Kn := GrowthOk G B lo hi) (show BranchLink G B x y from ⟨h, hx, hy⟩)
    have c2 := oneSidedNest_cross (Kn := GrowthOk G B lo hi) (show BranchLink G B y x from ⟨h.symm, hy, hx⟩)
    exact ⟨c1.mono (fun _ h => h) cov fun w _ => by rw [e], oneSidedNest_then c1 c2 (fun v hv => Or.inl (cov v hv)) fun w _ => by rw [Sym2.eq_swap (a := y), e]; linarith⟩
  have b1 : (2 : ℝ) * fullCutsBand * o = 2 * o + 2 / 10000000000 * o := by unfold fullCutsBand; ring
  refine ⟨ma, mb, by positivity, fun B hB => (go (hB ma) (hB mb) hab rfl fun _ h => h).1, fun B hB => (go (hB mb) (hB ma) hab.symm Sym2.eq_swap fun v hv => by simpa [or_comm] using hv).1, fun B hB => (go (hB ma) (hB mb) hab rfl fun _ h => h).2,
    fun B hB => (go (hB mb) (hB ma) hab.symm Sym2.eq_swap fun v hv => by simpa [or_comm] using hv).2, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨e1, e2⟩ := cost w U
    obtain ⟨n1, n2⟩ := num hw
    rw [e2] at h; rw [e1]
    obtain ⟨u1, u2⟩ := (doorInner_single_num o0 n1 n2).1 h
    constructor <;> linarith
  · obtain ⟨e1, e2⟩ := cost w U
    obtain ⟨n1, n2⟩ := num hw
    rw [e2] at h; rw [e1]
    obtain ⟨u1, u2⟩ := (doorInner_single_num o0 n1 n2).2 h
    have : μ s(a, b) ≠ 0 := fun z => ne.symm (Finset.mem_singleton.1 (J {a} (by simp) (fun x hx y hy hn => by
      rw [Finset.mem_singleton] at hx hn
      obtain rfl : y = b := by simpa [hn] using hy
      rw [hx]; exact z) (by simp)))
    rw [ite_eq_right this] at u1 u2
    constructor <;> linarith
  · obtain ⟨e1, e2⟩ := cost w U
    obtain ⟨n1, n2⟩ := num hw
    have : 0 ≤ closedCost {a, b} μ w := by rw [e1]; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    constructor <;> linarith
  · obtain ⟨n1, n2⟩ := num hw; linarith
  · obtain ⟨n1, n2⟩ := num hw; linarith

end Parts

/-! ## A row in aligned names: plans of the robot -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V} {Kn : (Sym2 V → ℝ) → Prop} {o : ℝ}

/-- The port `p` (`false`) or `q` (`true`). -/
def doorInnerPort (p q : V) (b : Bool) : V := bif b then q else p

omit [DecidableEq V] in
theorem doorInner_port_self (v : V) (b : Bool) : doorInnerPort v v b = v := by cases b <;> rfl

omit [DecidableEq V] in
/-- From port to port of a part, or round from one port. -/
theorem DoorInnerCosts.go {S : Finset V} {p q : V} {H g Q : ℝ} {F R : (Sym2 V → ℝ) → ℝ} (P : DoorInnerCosts G lo hi S p q H g Q F R) (hB : S ⊆ B) (a b : Bool) :
    GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort p q a) (doorInnerPort p q b) S fun w => if a = b then R w else F w := by
  cases a <;> cases b
  · exact (P.loop B hB).mono (fun _ h => h) subset_rfl fun w _ => by simp
  · exact (P.thru B hB).mono (fun _ h => h) subset_rfl fun w _ => by simp
  · exact (P.back B hB).mono (fun _ h => h) subset_rfl fun w _ => by simp
  · exact (P.pool B hB).mono (fun _ h => h) subset_rfl fun w _ => by simp

omit [DecidableEq V] in
theorem DoorInnerCosts.port {S : Finset V} {p q : V} {H g Q : ℝ} {F R : (Sym2 V → ℝ) → ℝ} (P : DoorInnerCosts G lo hi S p q H g Q F R) (b : Bool) : doorInnerPort p q b ∈ S := by
  cases b
  exacts [P.memp, P.memq]

/-- Over a link, round behind it, and back. -/
theorem doorInner_detour {a b : V} {U : Finset V} {C : (Sym2 V → ℝ) → ℝ} (hab : BranchLink G B a b) (T : GrowthPlan G B Kn b b U C) : GrowthPlan G B Kn a a U fun w => 2 * w s(a, b) + C w := by
  refine oneSidedNest_then (oneSidedNest_then (oneSidedNest_cross hab) T (U := U) (C := fun w => w s(a, b) + C w) (fun _ h => Or.inr h) fun _ _ => le_rfl) (oneSidedNest_cross hab.symm) (fun _ h => Or.inl h) fun w _ => ?_
  rw [Sym2.eq_swap (a := b)]; linarith

theorem doorInner_pay_comm (o x y : ℝ) : doorInnerPay o x y = doorInnerPay o y x := by unfold doorInnerPay; rw [max_comm, min_comm x y]

theorem doorInner_pay_sum {x y : ℝ} (o0 : 0 < o) (hx : o ≤ x) (hy : o ≤ y) (hx' : x ≤ 2 * fullCutsBand * o) (hy' : y ≤ 2 * fullCutsBand * o) : x + y ≤ doorInnerPay o x y := by
  have m1 := min_add_max x y
  have m2 := le_min hx hy
  have m3 := max_le hx' hy'
  have m4 := min_le_max (a := x) (b := y)
  unfold fullCutsBand at m3
  exact le_min (by linarith) (by linarith)

/-- **When to see to the rest of the row**: at the port `a` where the robot stands if the link there weighs at most `3/2 o`, else at the other port, whenever the robot is there. -/
theorem doorInner_threshold {a a' b b' c : V} {U U₁ U₂ : Finset V} {C₁ C₂ : (Sym2 V → ℝ) → ℝ} (o0 : 0 < o) (hab : BranchLink G B a b) (hab' : BranchLink G B a' b') (P : GrowthPlan G B Kn a c U₁ C₁) (ha : a ∈ U₁) (ha' : a' ∈ U₁)
    (T : GrowthPlan G B Kn b b U₂ C₂) (T' : GrowthPlan G B Kn b' b' U₂ C₂) (hU : ∀ v ∈ U, v ∈ U₁ ∨ v ∈ U₂)
    (num : ∀ w, Kn w → (o ≤ w s(a, b) ∧ w s(a, b) ≤ 2 * fullCutsBand * o) ∧ o ≤ w s(a', b') ∧ w s(a', b') ≤ 2 * fullCutsBand * o) :
    GrowthPlan G B Kn a c U fun w => C₁ w + (doorInnerPay o (w s(a, b)) (w s(a', b')) + C₂ w) := by
  refine growth_look hab.2.1 fun ν => ?_
  have P' := P.mono (Kn' := fun w => Kn w ∧ ∀ e, a ∈ e → w e = ν e) (fun _ h => h.1) subset_rfl fun _ _ => le_rfl
  by_cases h : ν s(a, b) ≤ 3 / 2 * o
  · refine oneSidedNest_insert P' ((doorInner_detour hab T).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl) ha hU fun w hw => ?_
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := num w hw.1
    rw [← hw.2 _ (Sym2.mem_mk_left a b)] at h
    have : 2 * w s(a, b) ≤ doorInnerPay o (w s(a, b)) (w s(a', b')) := le_min (by linarith [le_max_left (w s(a, b)) (w s(a', b'))]) (by linarith [le_min n1 n3])
    linarith
  · refine oneSidedNest_insert P' ((doorInner_detour hab' T').mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl) ha' hU fun w hw => ?_
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := num w hw.1
    rw [← hw.2 _ (Sym2.mem_mk_left a b), not_le] at h
    unfold fullCutsBand at n4
    have : 2 * w s(a', b') ≤ doorInnerPay o (w s(a, b)) (w s(a', b')) := by
      refine le_min (by linarith [le_max_right (w s(a, b)) (w s(a', b'))]) ?_
      rcases min_cases (w s(a, b)) (w s(a', b')) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    linarith

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {z α β l r : ℕ → Bool} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {c : Bool}

/-- **The cuts of a row in aligned names**: a single link (`z i`) from the port `α i` to the port `β i`, or two links from like to like. -/
structure DoorInnerCuts (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (p q : ℕ → V) (o : ℝ) (z α β : ℕ → Bool) : Prop where
  single : ∀ i < N, z i = true → G.Adj (doorInnerPort (p i) (q i) (α i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (β i))
  pair : ∀ i < N, z i = false → ∀ b, G.Adj (doorInnerPort (p i) (q i) b) (doorInnerPort (p (i + 1)) (q (i + 1)) b)
  num : ∀ i < N, ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) →
    o ≤ lo s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) ∧ hi s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) ≤ 2 * fullCutsBand * o

/-- **The sides of a tour**: it enters part `i` at the port `l i` and leaves it at `r i`.  Two links keep the side; a single link fixes both sides if the tour walks (`c`), and a closed tour is at `p` there. -/
def DoorInnerSides (N : ℕ) (z α β : ℕ → Bool) (c : Bool) (l r : ℕ → Bool) : Prop :=
  ∀ i < N, (z i = true → r i = (c && α i) ∧ l (i + 1) = (c && β i)) ∧ (z i = false → r i = l (i + 1))

/-- What part `i` costs with these sides. -/
noncomputable def doorInnerMode (F R : ℕ → (Sym2 V → ℝ) → ℝ) (l r : ℕ → Bool) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := if l i = r i then R i w else F i w

/-- The link of cut `i` at the port `b`. -/
def doorInnerRung (p q : ℕ → V) (i : ℕ) (b : Bool) : Sym2 V := s(doorInnerPort (p i) (q i) b, doorInnerPort (p (i + 1)) (q (i + 1)) b)

/-- The single link of cut `i`. -/
def doorInnerOne (p q : ℕ → V) (α β : ℕ → Bool) (i : ℕ) : Sym2 V := s(doorInnerPort (p i) (q i) (α i), doorInnerPort (p (i + 1)) (q (i + 1)) (β i))

/-- What cut `i` costs a walk. -/
noncomputable def doorInnerOnce (p q : ℕ → V) (z α β : ℕ → Bool) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  if z i = true then w (doorInnerOne p q α β i) else max (w (doorInnerRung p q i false)) (w (doorInnerRung p q i true))

/-- What cut `i` costs a round trip. -/
noncomputable def doorInnerTwice (o : ℝ) (p q : ℕ → V) (z α β : ℕ → Bool) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  if z i = true then 2 * w (doorInnerOne p q α β i) else doorInnerPay o (w (doorInnerRung p q i false)) (w (doorInnerRung p q i true))

/-- The row from part `i` on. -/
def doorInnerTail (N : ℕ) (S : ℕ → Finset V) (i : ℕ) : Finset V := (Finset.Icc i N).biUnion S

theorem doorInner_tail_step {i : ℕ} {v : V} (h : v ∈ doorInnerTail N S i) : v ∈ S i ∨ v ∈ doorInnerTail N S (i + 1) := by
  obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  rcases h1.eq_or_lt with rfl | h1
  · exact Or.inl hv
  · exact Or.inr (Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨h1, h2⟩, hv⟩)

theorem doorInner_tail_last : doorInnerTail N S N = S N := by simp [doorInnerTail]

theorem doorInner_tail_zero : doorInnerTail N S 0 = growthNodes N S := by
  ext v; simp [doorInnerTail, growthNodes]

section Row

variable (K : DoorInnerCuts G lo hi N p q o z α β) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)

include K P hB

omit K in
theorem doorInner_branch {i : ℕ} (hi' : i < N) {a b : Bool} (h : G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b)) :
    BranchLink G B (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) :=
  ⟨h, hB (growth_sub hi'.le S ((P i hi'.le).port a)), hB (growth_sub hi' S ((P (i + 1) hi').port b))⟩

theorem DoorInnerCuts.known {i : ℕ} (hi' : i < N) {a b : Bool} (h : G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b)) {w : Sym2 V → ℝ} (hw : GrowthOk G B lo hi w) :
    o ≤ w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) ∧ w s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) ≤ 2 * fullCutsBand * o := by
  have h1 := hw _ _ (doorInner_branch P hB hi' h)
  have h2 := K.num i hi' a b h
  exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-- **The walk**: from the port `l i` of part `i` to the last node. -/
theorem doorInner_walk_tail (T : DoorInnerSides N z α β true l r) (hN : p N = q N) : ∀ n i, i + n = N →
    GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) (l i)) (p N) (doorInnerTail N S i)
      fun w => ∑ j ∈ Finset.Ico i (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.Ico i N, doorInnerOnce p q z α β j w
  | 0, i, hi' => by
    obtain rfl : i = N := hi'
    have h := (P i le_rfl).go ((growth_sub le_rfl S).trans hB) (l i) (r i)
    rw [doorInner_tail_last]
    rw [← hN, doorInner_port_self, doorInner_port_self] at *
    exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorInnerMode]
  | n + 1, i, hi' => by
    have hi'' : i < N := by omega
    have ih := doorInner_walk_tail T hN n (i + 1) (by omega)
    have h := (P i hi''.le).go ((growth_sub hi''.le S).trans hB) (l i) (r i)
    obtain ⟨t1, t2⟩ := T i hi''
    have step : ∃ e : Sym2 V, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) (r i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (l (i + 1))) ∅ (fun w => w e) ∧ ∀ w, w e ≤ doorInnerOnce p q z α β i w := by
      cases hz : z i
      · have L := doorInner_branch P hB hi'' (K.pair i hi'' hz (r i))
        rw [← t2 hz]
        refine ⟨_, (oneSidedNest_cross L).mono (fun _ h => h) (Finset.empty_subset _) fun _ _ => le_rfl, fun w => ?_⟩
        rw [doorInnerOnce, hz, ite_eq_right (by simp)]
        cases r i
        exacts [le_max_left _ _, le_max_right _ _]
      · obtain ⟨e1, e2⟩ := t1 hz
        rw [Bool.true_and] at e1 e2
        rw [e1, e2]
        exact ⟨_, (oneSidedNest_cross (doorInner_branch P hB hi'' (K.single i hi'' hz))).mono (fun _ h => h) (Finset.empty_subset _) fun _ _ => le_rfl, fun w => by rw [doorInnerOnce, ite_eq_left hz]; rfl⟩
    obtain ⟨e, s1, s2⟩ := step
    refine oneSidedNest_then (oneSidedNest_then h s1 (U := S i) (C := fun w => doorInnerMode F R l r i w + w e) (fun _ h => Or.inl h) fun _ _ => le_rfl) ih (fun _ h => doorInner_tail_step h) fun w _ => ?_
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < N + 1), Finset.sum_eq_sum_Ico_succ_bot hi'']
    linarith [s2 w]

include o0

/-- **The round trip**: from the port `b` of part `i` round the rest of the row, back to `b` if `l i` is `p`, and to the other port if not. -/
theorem doorInner_round_tail (T : DoorInnerSides N z α β false l r) (hN : p N = q N) : ∀ n i, i + n = N → ∀ b,
    GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) b) (doorInnerPort (p i) (q i) (b ^^ l i)) (doorInnerTail N S i)
      fun w => ∑ j ∈ Finset.Ico i (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.Ico i N, doorInnerTwice o p q z α β j w
  | 0, i, hi', b => by
    obtain rfl : i = N := hi'
    have h := (P i le_rfl).go ((growth_sub le_rfl S).trans hB) (l i) (r i)
    rw [doorInner_tail_last]
    rw [← hN, doorInner_port_self, doorInner_port_self] at *
    exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorInnerMode]
  | n + 1, i, hi', b => by
    have hi'' : i < N := by omega
    have ih := doorInner_round_tail T hN n (i + 1) (by omega)
    have h := fun a b => (P i hi''.le).go ((growth_sub hi''.le S).trans hB) a b
    have hS := (P i hi''.le).port
    obtain ⟨t1, t2⟩ := T i hi''
    have cov : ∀ v ∈ doorInnerTail N S i, v ∈ S i ∨ v ∈ doorInnerTail N S (i + 1) := fun _ h => doorInner_tail_step h
    have split : ∀ w, ∑ j ∈ Finset.Ico i (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.Ico i N, doorInnerTwice o p q z α β j w =
        doorInnerMode F R l r i w + (doorInnerTwice o p q z α β i w + (∑ j ∈ Finset.Ico (i + 1) (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.Ico (i + 1) N, doorInnerTwice o p q z α β j w)) := fun w => by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < N + 1), Finset.sum_eq_sum_Ico_succ_bot hi'']; ring
    simp only [split]
    cases hz : z i
    · have L := fun b => doorInner_branch P hB hi'' (K.pair i hi'' hz b)
      have num := fun b w (hw : GrowthOk G B lo hi w) => K.known P hB hi'' (K.pair i hi'' hz b) hw
      have pay : ∀ b w, doorInnerPay o (w (doorInnerRung p q i b)) (w (doorInnerRung p q i !b)) = doorInnerTwice o p q z α β i w := fun b w => by
        rw [doorInnerTwice, hz, ite_eq_right (by simp)]
        cases b
        exacts [rfl, doorInner_pay_comm _ _ _]
      have e := t2 hz
      cases hr : r i
      · rw [hr] at e
        rw [← e] at ih
        simp only [Bool.xor_false] at ih
        refine (doorInner_threshold o0 (L b) (L !b) (h b (b ^^ l i)) (hS _) (hS _) (ih b) (ih !b) cov fun w hw => ⟨num b w hw, num (!b) w hw⟩).mono (fun _ h => h) subset_rfl fun w _ => ?_
        rw [← pay b w, doorInnerMode, hr]
        refine add_le_add (le_of_eq ?_) le_rfl
        cases b <;> cases l i <;> rfl
      · rw [hr] at e
        rw [← e] at ih
        simp only [Bool.xor_true] at ih
        -- through the part if `l i` is `p`, then over one link, round the rest, and back over the other
        have fin := fun a => oneSidedNest_then (oneSidedNest_then (oneSidedNest_cross (Kn := GrowthOk G B lo hi) (L a)) (ih a) (U := doorInnerTail N S (i + 1)) (C := fun w => w (doorInnerRung p q i a) + (∑ j ∈ Finset.Ico (i + 1) (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.Ico (i + 1) N, doorInnerTwice o p q z α β j w)) (fun _ h => Or.inr h) fun _ _ => le_rfl)
          (oneSidedNest_cross (L !a).symm) (U := doorInnerTail N S (i + 1)) (C := fun w => doorInnerTwice o p q z α β i w + (∑ j ∈ Finset.Ico (i + 1) (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.Ico (i + 1) N, doorInnerTwice o p q z α β j w)) (fun _ h => Or.inl h) fun w hw => by
            have := doorInner_pay_sum o0 (num a w hw).1 (num (!a) w hw).1 (num a w hw).2 (num (!a) w hw).2
            have e' := pay a w
            unfold doorInnerRung at e' ⊢
            rw [Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) !a)]
            rw [e'] at this
            linarith
        have hb : (!(b ^^ !l i)) = (b ^^ l i) := by cases b <;> cases l i <;> rfl
        have f := fin (b ^^ !l i)
        rw [hb] at f
        refine oneSidedNest_then (h b (b ^^ !l i)) f cov fun w _ => ?_
        rw [doorInnerMode, hr]
        refine add_le_add (le_of_eq ?_) le_rfl
        cases b <;> cases l i <;> rfl
    · obtain ⟨e1, e2⟩ := t1 hz
      rw [Bool.false_and] at e1 e2
      rw [e2] at ih
      simp only [Bool.xor_false] at ih
      refine oneSidedNest_insert (h b (b ^^ l i)) (doorInner_detour (doorInner_branch P hB hi'' (K.single i hi'' hz)) (ih (β i))) (hS _) cov fun w _ => ?_
      rw [doorInnerMode, e1, doorInnerTwice, ite_eq_left hz]
      refine add_le_add (le_of_eq ?_) le_rfl
      cases b <;> cases l i <;> rfl

end Row

/-- What the row costs a walk with these sides. -/
noncomputable def doorInnerWalk (N : ℕ) (p q : ℕ → V) (z α β l r : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.range N, doorInnerOnce p q z α β j w

/-- What the row costs a round trip with these sides. -/
noncomputable def doorInnerRound (o : ℝ) (N : ℕ) (p q : ℕ → V) (z α β l r : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.range N, doorInnerTwice o p q z α β j w

/-- **Walk and round trip from the first node.** -/
theorem doorInner_plans {l' r' : ℕ → Bool} (K : DoorInnerCuts G lo hi N p q o z α β) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)
    (h0 : p 0 = q 0) (hN : p N = q N) (T : DoorInnerSides N z α β true l r) (T' : DoorInnerSides N z α β false l' r') :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (doorInnerWalk N p q z α β l r F R) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) (doorInnerRound o N p q z α β l' r' F R) := by
  have a := doorInner_walk_tail K P hB T hN N 0 (by omega)
  have b := doorInner_round_tail K P hB o0 T' hN N 0 (by omega) false
  rw [doorInner_tail_zero, ← h0, doorInner_port_self] at a b
  rw [doorInner_port_self] at b
  simp only [← Finset.range_eq_Ico] at a b
  exact ⟨a, b⟩

omit [DecidableEq V] in
/-- The same row read from the other end. -/
theorem DoorInnerCuts.rev (K : DoorInnerCuts G lo hi N p q o z α β) :
    DoorInnerCuts G lo hi N (fun j => p (N - j)) (fun j => q (N - j)) o (fun j => z (N - 1 - j)) (fun j => β (N - 1 - j)) fun j => α (N - 1 - j) := by
  have e : ∀ {i}, i < N → N - i = N - 1 - i + 1 ∧ N - (i + 1) = N - 1 - i ∧ N - 1 - i < N := fun hi => ⟨by omega, by omega, by omega⟩
  refine ⟨fun i hi' h => ?_, fun i hi' h b => ?_, fun i hi' a b h => ?_⟩ <;> obtain ⟨e1, e2, e3⟩ := e hi'
  · simp only [e1, e2]; exact (K.single _ e3 h).symm
  · simp only [e1, e2]; exact (K.pair _ e3 h b).symm
  · simp only [e1, e2] at h ⊢
    rw [Sym2.eq_swap]; exact K.num _ e3 b a h.symm

theorem DoorInnerSides.rev (T : DoorInnerSides N z α β c l r) : DoorInnerSides N (fun j => z (N - 1 - j)) (fun j => β (N - 1 - j)) (fun j => α (N - 1 - j)) c (fun j => r (N - j)) fun j => l (N - j) := by
  intro i hi'
  have e1 : N - i = N - 1 - i + 1 := by omega
  have e2 : N - (i + 1) = N - 1 - i := by omega
  obtain ⟨a, b⟩ := T (N - 1 - i) (by omega)
  simp only [e1, e2]
  exact ⟨fun h => ⟨(a h).2, (a h).1⟩, fun h => (b h).symm⟩

omit [DecidableEq V] in
theorem doorInner_rev_cost (w : Sym2 V → ℝ) :
    doorInnerWalk N (fun j => p (N - j)) (fun j => q (N - j)) (fun j => z (N - 1 - j)) (fun j => β (N - 1 - j)) (fun j => α (N - 1 - j)) (fun j => r (N - j)) (fun j => l (N - j)) (fun j => F (N - j)) (fun j => R (N - j)) w =
        doorInnerWalk N p q z α β l r F R w ∧
      doorInnerRound o N (fun j => p (N - j)) (fun j => q (N - j)) (fun j => z (N - 1 - j)) (fun j => β (N - 1 - j)) (fun j => α (N - 1 - j)) (fun j => r (N - j)) (fun j => l (N - j)) (fun j => F (N - j)) (fun j => R (N - j)) w =
        doorInnerRound o N p q z α β l r F R w := by
  have m : ∑ j ∈ Finset.range (N + 1), doorInnerMode (fun j => F (N - j)) (fun j => R (N - j)) (fun j => r (N - j)) (fun j => l (N - j)) j w = ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w := by
    rw [← growth_sum_rev N fun j => doorInnerMode F R l r j w]
    exact Finset.sum_congr rfl fun j _ => by simp only [doorInnerMode, eq_comm]
  have e : ∀ {i}, i < N → N - i = N - 1 - i + 1 ∧ N - (i + 1) = N - 1 - i := fun hi => ⟨by omega, by omega⟩
  unfold doorInnerWalk doorInnerRound
  constructor <;> rw [m] <;> congr 1
  · rw [← Finset.sum_range_reflect (fun j => doorInnerOnce p q z α β j w) N]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨e1, e2⟩ := e (Finset.mem_range.1 hj)
    simp only [doorInnerOnce, doorInnerOne, doorInnerRung, e1, e2, Sym2.eq_swap (a := doorInnerPort (p (N - 1 - j + 1)) (q (N - 1 - j + 1)) _)]
  · rw [← Finset.sum_range_reflect (fun j => doorInnerTwice o p q z α β j w) N]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨e1, e2⟩ := e (Finset.mem_range.1 hj)
    simp only [doorInnerTwice, doorInnerOne, doorInnerRung, e1, e2, Sym2.eq_swap (a := doorInnerPort (p (N - 1 - j + 1)) (q (N - 1 - j + 1)) _)]

/-- **All four plans of a row.** -/
theorem doorInner_plans_all {l' r' : ℕ → Bool} (K : DoorInnerCuts G lo hi N p q o z α β) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)
    (h0 : p 0 = q 0) (hN : p N = q N) (T : DoorInnerSides N z α β true l r) (T' : DoorInnerSides N z α β false l' r') :
    (GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (doorInnerWalk N p q z α β l r F R) ∧ GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) (doorInnerWalk N p q z α β l r F R)) ∧
      GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) (doorInnerRound o N p q z α β l' r' F R) ∧ GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) (doorInnerRound o N p q z α β l' r' F R) := by
  obtain ⟨a, b⟩ := doorInner_plans K P hB o0 h0 hN T T'
  obtain ⟨a', b'⟩ := doorInner_plans (B := B) (S := fun j => S (N - j)) (H := fun j => H (N - j)) (g := fun j => g (N - j)) (Q := fun j => Q (N - j)) (F := fun j => F (N - j)) (R := fun j => R (N - j)) K.rev (fun i _ => P (N - i) (by omega))
    (by rw [firstLinks_nodes_rev]; exact hB) o0 (by simpa using hN) (by simpa using h0) T.rev T'.rev
  rw [firstLinks_nodes_rev] at a' b'
  simp only [Nat.sub_zero, Nat.sub_self] at a' b'
  exact ⟨⟨a, a'.mono (fun _ h => h) subset_rfl fun w _ => (doorInner_rev_cost (o := o) w).1.le⟩, b, b'.mono (fun _ h => h) subset_rfl fun w _ => (doorInner_rev_cost w).2.le⟩

end Plans

/-! ## Offline: what a tour leaves in the cuts and parts -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {z α β l r : ℕ → Bool}
  {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

/-- **Only these links**: a single link stands alone, two links join like to like, and parts beside two links have two ports. -/
structure DoorInnerThin (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (z α β : ℕ → Bool) : Prop where
  solo : ∀ i < N, z i = true → ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) →
    doorInnerPort (p i) (q i) a = doorInnerPort (p i) (q i) (α i) ∧ doorInnerPort (p (i + 1)) (q (i + 1)) b = doorInnerPort (p (i + 1)) (q (i + 1)) (β i)
  same : ∀ i < N, z i = false → ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) → a = b
  two : ∀ i < N, z i = false → p i ≠ q i ∧ p (i + 1) ≠ q (i + 1)

omit [DecidableEq V] in
theorem doorInner_port_of {p q x : V} (h : x = p ∨ x = q) : ∃ b, x = doorInnerPort p q b := h.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩

/-- A double sum with two places that count. -/
theorem doorInner_sum_two {M : Type} [AddCommMonoid M] (f : V → V → M) {A B : Finset V} {a b c d : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ B) (hd : d ∈ B) (ne : a ≠ b) (h : ∀ x ∈ A, ∀ y ∈ B, ¬ (x = a ∧ y = c) → ¬ (x = b ∧ y = d) → f x y = 0) :
    ∑ x ∈ A, ∑ y ∈ B, f x y = f a c + f b d := by
  rw [← Finset.sum_product', ← Finset.sum_pair (f := fun u : V × V => f u.1 u.2) (a := (a, c)) (b := (b, d)) fun e => ne (Prod.mk.inj e).1]
  refine (Finset.sum_subset (fun u hu => ?_) fun u hu hn => ?_).symm
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · exact Finset.mk_mem_product ha hc
    · rw [Finset.mem_singleton.1 hu]; exact Finset.mk_mem_product hb hd
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Prod.ext_iff] at hn
    exact h _ h1 _ h2 hn.1 hn.2

omit [DecidableEq V] in
/-- A double sum with one place that counts. -/
theorem doorInner_sum_one {M : Type} [AddCommMonoid M] (f : V → V → M) {A B : Finset V} {a c : V} (ha : a ∈ A) (hc : c ∈ B) (h : ∀ x ∈ A, ∀ y ∈ B, ¬ (x = a ∧ y = c) → f x y = 0) : ∑ x ∈ A, ∑ y ∈ B, f x y = f a c := by
  rw [Finset.sum_eq_single_of_mem a ha fun x hx hn => Finset.sum_eq_zero fun y hy => h x hx y hy fun e => hn e.1]
  exact Finset.sum_eq_single_of_mem c hc fun y hy hn => h a ha y hy fun e => hn e.2

variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : DoorInnerThin G N p q z α β)

include C in
theorem doorInner_member {i : ℕ} (hi' : i ≤ N) (b : Bool) : doorInnerPort (p i) (q i) b ∈ S i := by cases b; exacts [(C.mem i hi').1, (C.mem i hi').2]

include C in
theorem doorInner_support {i : ℕ} (hi' : i < N) {x y : V} (hx : x ∈ S i) (hy : y ∈ S (i + 1)) (h : μ s(x, y) ≠ 0) :
    ∃ a b, x = doorInnerPort (p i) (q i) a ∧ y = doorInnerPort (p (i + 1)) (q (i + 1)) b ∧ G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) := by
  obtain ⟨-, h1, h2, h3⟩ := C.link (Nat.lt_succ_self i) hi' hx hy h
  obtain ⟨a, rfl⟩ := doorInner_port_of h2
  obtain ⟨b, rfl⟩ := doorInner_port_of h3
  exact ⟨a, b, rfl, rfl, h1⟩

omit [DecidableEq V] in
theorem doorInner_port_ne {p q : V} (ne : p ≠ q) {a b : Bool} (h : doorInnerPort p q a = doorInnerPort p q b) : a = b := by
  cases a <;> cases b
  exacts [rfl, absurd h ne, absurd h.symm ne, rfl]

include C T in
/-- **The passages of two links.** -/
theorem doorInner_two {i : ℕ} (hi' : i < N) (hz : z i = false) (w : Sym2 V → ℝ) :
    ((∀ b, closedOut S μ i (doorInnerPort (p i) (q i) b) = μ (doorInnerRung p q i b)) ∧ ∀ b, closedInn S μ i (doorInnerPort (p (i + 1)) (q (i + 1)) b) = μ (doorInnerRung p q i b)) ∧
      closedBetween μ (S i) (S (i + 1)) = μ (doorInnerRung p q i false) + μ (doorInnerRung p q i true) ∧
      closedOver S μ w i = μ (doorInnerRung p q i false) * w (doorInnerRung p q i false) + μ (doorInnerRung p q i true) * w (doorInnerRung p q i true) := by
  obtain ⟨n1, n2⟩ := T.two i hi' hz
  have m1 := doorInner_member C hi'.le
  have m2 := doorInner_member C hi'
  have off : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) ≠ 0 → ∃ a, x = doorInnerPort (p i) (q i) a ∧ y = doorInnerPort (p (i + 1)) (q (i + 1)) a := fun x hx y hy h => by
    obtain ⟨a, b, h1, h2, h3⟩ := doorInner_support C hi' hx hy h
    obtain rfl := T.same i hi' hz a b h3
    exact ⟨a, h1, h2⟩
  have off' : ∀ x ∈ S i, ∀ y ∈ S (i + 1), ¬ (x = doorInnerPort (p i) (q i) false ∧ y = doorInnerPort (p (i + 1)) (q (i + 1)) false) → ¬ (x = doorInnerPort (p i) (q i) true ∧ y = doorInnerPort (p (i + 1)) (q (i + 1)) true) → μ s(x, y) = 0 :=
    fun x hx y hy h1 h2 => by_contra fun h => by
      obtain ⟨a, ha⟩ := off x hx y hy h
      cases a
      exacts [h1 ha, h2 ha]
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, ?_, ?_⟩
  · refine Finset.sum_eq_single_of_mem _ (m2 b) fun y hy hn => by_contra fun h => ?_
    obtain ⟨a, h1, h2⟩ := off _ (m1 b) y hy h
    exact hn (doorInner_port_ne n1 h1 ▸ h2)
  · refine Finset.sum_eq_single_of_mem _ (m1 b) fun x hx hn => by_contra fun h => ?_
    obtain ⟨a, h1, h2⟩ := off x hx _ (m2 b) h
    exact hn (doorInner_port_ne n2 h2 ▸ h1)
  · exact doorInner_sum_two (fun x y => μ s(x, y)) (m1 false) (m1 true) (m2 false) (m2 true) n1 off'
  · exact doorInner_sum_two (fun x y => (μ s(x, y) : ℝ) * w s(x, y)) (m1 false) (m1 true) (m2 false) (m2 true) n1 fun x hx y hy h1 h2 => by rw [off' x hx y hy h1 h2]; simp

include C T in
/-- **The passages of a single link.** -/
theorem doorInner_one {i : ℕ} (hi' : i < N) (hz : z i = true) (w : Sym2 V → ℝ) :
    ((∀ b, doorInnerPort (p i) (q i) b ≠ doorInnerPort (p i) (q i) (α i) → closedOut S μ i (doorInnerPort (p i) (q i) b) = 0) ∧
        ∀ b, doorInnerPort (p (i + 1)) (q (i + 1)) b ≠ doorInnerPort (p (i + 1)) (q (i + 1)) (β i) → closedInn S μ i (doorInnerPort (p (i + 1)) (q (i + 1)) b) = 0) ∧
      (closedOut S μ i (doorInnerPort (p i) (q i) (α i)) = closedBetween μ (S i) (S (i + 1)) ∧ closedInn S μ i (doorInnerPort (p (i + 1)) (q (i + 1)) (β i)) = closedBetween μ (S i) (S (i + 1))) ∧
      closedOver S μ w i = closedBetween μ (S i) (S (i + 1)) * w (doorInnerOne p q α β i) := by
  have m1 := doorInner_member C hi'.le
  have m2 := doorInner_member C hi'
  have off : ∀ x ∈ S i, ∀ y ∈ S (i + 1), ¬ (x = doorInnerPort (p i) (q i) (α i) ∧ y = doorInnerPort (p (i + 1)) (q (i + 1)) (β i)) → μ s(x, y) = 0 := fun x hx y hy h => by_contra fun h' => by
    obtain ⟨a, b, h1, h2, h3⟩ := doorInner_support C hi' hx hy h'
    obtain ⟨e1, e2⟩ := T.solo i hi' hz a b h3
    exact h ⟨h1.trans e1, h2.trans e2⟩
  have e : closedBetween μ (S i) (S (i + 1)) = μ (doorInnerOne p q α β i) := doorInner_sum_one (fun x y => μ s(x, y)) (m1 (α i)) (m2 (β i)) off
  rw [e]
  refine ⟨⟨fun b hb => Finset.sum_eq_zero fun y hy => off _ (m1 b) y hy fun h => hb h.1, fun b hb => Finset.sum_eq_zero fun x hx => off x hx _ (m2 b) fun h => hb h.2⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Finset.sum_eq_single_of_mem _ (m2 (β i)) fun y hy hn => off _ (m1 _) y hy fun h => hn h.2
  · exact Finset.sum_eq_single_of_mem _ (m1 (α i)) fun x hx hn => off x hx _ (m2 _) fun h => hn h.1
  · exact doorInner_sum_one (fun x y => (μ s(x, y) : ℝ) * w s(x, y)) (m1 (α i)) (m2 (β i)) fun x hx y hy h => by rw [off x hx y hy h]; simp

/-- What closed tours may save at cut `i`. -/
noncomputable def doorInnerSave (o : ℝ) (p q : ℕ → V) (z : ℕ → Bool) (μ : Sym2 V → ℕ) (i : ℕ) : ℝ := if z i = true then 0 else doorInnerCap o (μ (doorInnerRung p q i false)) (μ (doorInnerRung p q i true))

omit [DecidableEq V] in
theorem doorInner_save_nonneg (o0 : 0 < o) (i : ℕ) : 0 ≤ doorInnerSave o p q z μ i := by
  unfold doorInnerSave; split_ifs
  exacts [le_rfl, doorInner_cap_nonneg o0]

include C T in
/-- The same saving, read off at the part before the cut and at the part behind it. -/
theorem doorInner_save_eq {i : ℕ} (hi' : i < N) : (p i ≠ q i → doorInnerSave o p q z μ i = doorInnerCap o (closedOut S μ i (p i)) (closedOut S μ i (q i))) ∧
    (p (i + 1) ≠ q (i + 1) → doorInnerSave o p q z μ i = doorInnerCap o (closedInn S μ i (p (i + 1))) (closedInn S μ i (q (i + 1)))) := by
  unfold doorInnerSave
  cases hz : z i
  · obtain ⟨⟨h1, h2⟩, -⟩ := doorInner_two C T hi' hz fun _ => 0
    rw [ite_eq_right (by simp), ← h1 false, ← h1 true]
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    rw [h1, h1, ← h2 false, ← h2 true]; rfl
  · obtain ⟨⟨h1, h2⟩, -⟩ := doorInner_one C T hi' hz fun _ => 0
    rw [ite_eq_left rfl]
    refine ⟨fun ne => ?_, fun ne => ?_⟩ <;> unfold doorInnerCap <;> rw [ite_eq_left]
    · cases ha : α i
      · right; exact h1 true fun e => by rw [ha] at e; exact ne e.symm
      · left; exact h1 false fun e => by rw [ha] at e; exact ne e
    · cases ha : β i
      · right; exact h2 true fun e => by rw [ha] at e; exact ne e.symm
      · left; exact h2 false fun e => by rw [ha] at e; exact ne e

/-- **Who pays for two closed tours in a part**: the two cuts beside it, together `2 o`. -/
theorem doorInner_charge {a b c d : ℕ} (o0 : 0 < o) (h1 : Even (a + c)) (h2 : Even (b + d)) (h : (a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ d ≠ 0)) : 2 * o ≤ doorInnerCap o a b + doorInnerCap o c d := by
  have big : ∀ {a b c d : ℕ}, Even (a + c) → Even (b + d) → a ≠ 0 ∧ b ≠ 0 → 2 * o ≤ doorInnerCap o a b + doorInnerCap o c d := fun {a b c d} h1 h2 h => by
    have h0 := doorInner_cap_nonneg o0 (A := c) (B := d)
    by_cases e : Odd a ∧ Odd b
    · have c1 : Odd c := (Nat.even_add'.1 h1).1 e.1
      have d1 : Odd d := (Nat.even_add'.1 h2).1 e.2
      unfold doorInnerCap
      rw [ite_eq_right (by omega), ite_eq_left e, ite_eq_right (by have := c1.pos; have := d1.pos; omega), ite_eq_left ⟨c1, d1⟩]; linarith
    · have : doorInnerCap o a b = 2 * o := by unfold doorInnerCap; rw [ite_eq_right (by omega), ite_eq_right e]
      linarith
  rcases h with h | h
  · exact big h1 h2 h
  · rw [add_comm]; exact big (by rwa [add_comm]) (by rwa [add_comm]) h

include C in
/-- The parity at the port `p` of an inner part. -/
theorem doorInner_even_p {i : ℕ} (hi' : i + 1 < N) : Even (closedDeg (S (i + 1)) μ (p (i + 1)) + closedInn S μ i (p (i + 1)) + closedOut S μ (i + 1) (p (i + 1))) := by
  have hq := (C.mem (i + 1) hi'.le).1
  rw [← C.deg hi' hq]
  refine C.use.even _ (growth_sub hi'.le S hq) (fun e => ?_) fun e => ?_
  · have := C.uniq hi'.le (Nat.zero_le _) (e ▸ hq) (C.mem 0 (Nat.zero_le _)).1; omega
  · have := C.uniq hi'.le le_rfl (e ▸ hq) (C.mem N le_rfl).1; omega

open Classical in
/-- What two closed tours in part `i` save. -/
noncomputable def doorInnerLoss (o : ℝ) (S : ℕ → Finset V) (p q : ℕ → V) (μ : Sym2 V → ℕ) (i : ℕ) : ℝ :=
  if Even (closedDeg (S i) μ (p i)) ∧ ¬ ClosedJoin (S i) (p i) (q i) μ then (2 + 1 / 10000000000) * o else 0

open Classical in
include C T in
/-- An inner part: its cuts pay, unless the row falls apart there. -/
theorem doorInner_loss_le (o0 : 0 < o) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) {i : ℕ} (hi' : i + 1 < N) :
    doorInnerLoss o S p q μ (i + 1) ≤ doorInnerSave o p q z μ i + doorInnerSave o p q z μ (i + 1) + 1 / 10000000000 * o + if ClosedBad S p q μ i then 2 * o else 0 := by
  have s1 := doorInner_save_nonneg (p := p) (q := q) (z := z) (μ := μ) o0 i
  have s2 := doorInner_save_nonneg (p := p) (q := q) (z := z) (μ := μ) o0 (i + 1)
  unfold doorInnerLoss
  split_ifs with h hb hb
  · linarith
  · have ne := hne (i + 1) (by omega) hi'
    rw [(doorInner_save_eq C T (by omega : i < N)).2 ne, (doorInner_save_eq C T hi').1 ne]
    have e1 := doorInner_even_p C hi'
    have e2 := C.even_q hi'
    rw [add_assoc, Nat.even_add] at e1 e2
    have h2 := ((C.part hi'.le).ports (C.mem _ hi'.le).1 (C.mem _ hi'.le).2 ne).1 h.1
    have := doorInner_charge o0 (e1.1 h.1) (e2.1 h2) (by
      by_contra c
      rw [not_or, not_and_or, not_and_or, not_not, not_not, not_not, not_not] at c
      exact hb ⟨ne, c.1, c.2, h.2⟩)
    linarith
  · positivity
  · positivity

omit [DecidableEq V] in
theorem doorInner_loss_end {i : ℕ} (e : p i = q i) : doorInnerLoss o S p q μ i = 0 := by
  unfold doorInnerLoss
  rw [ite_eq_right fun h => h.2 fun A _ _ hA => e ▸ hA]

open Classical in
include C T in
/-- **All savings of a row**: twice what the cuts pay, a little for each part, and `2 o` for each part at which the row falls apart. -/
theorem doorInner_loss_sum (o0 : 0 < o) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) :
    ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i ≤ 2 * ∑ i ∈ Finset.range N, doorInnerSave o p q z μ i + N * (1 / 10000000000 * o) + ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := C.frame.some; omega⟩
  have sum := Finset.sum_le_sum fun i (h : i ∈ Finset.range n) => doorInner_loss_le C T o0 hne (by have := Finset.mem_range.1 h; omega : i + 1 < n + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ', doorInner_loss_end C.frame.first, doorInner_loss_end C.frame.last, Nat.add_sub_cancel]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have s1 := doorInner_save_nonneg (p := p) (q := q) (z := z) (μ := μ) o0 0
  have s2 := doorInner_save_nonneg (p := p) (q := q) (z := z) (μ := μ) o0 n
  have a1 := Finset.sum_range_succ (doorInnerSave o p q z μ) n
  have a2 := Finset.sum_range_succ' (doorInnerSave o p q z μ) n
  push_cast
  linarith

/-! ### The cuts, in sum -/

open Classical in
include C T in
/-- **One cut**, for a tour of either parity. -/
theorem doorInner_cut (o0 : 0 < o) (num : ∀ i < N, (z i = true → o ≤ w (doorInnerOne p q α β i) ∧ w (doorInnerOne p q α β i) ≤ 2 * fullCutsBand * o) ∧
      (z i = false → ∀ b, o ≤ w (doorInnerRung p q i b) ∧ w (doorInnerRung p q i b) ≤ 2 * fullCutsBand * o)) {i : ℕ} (hi' : i < N) :
    (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorInnerOnce p q z α β i w + 2 * doorInnerSave o p q z μ i + (if z i = true then o else 0) ≤ 2 * closedOver S μ w i + 4 / 10000000000 * o ∧
      doorInnerTwice o p q z α β i w + 2 * doorInnerSave o p q z μ i ≤ 2 * closedOver S μ w i + if z i = true then 0 else (1 + 4 / 10000000000) * o) ∧
    (Even (closedDeg (growthNodes N S) μ (p 0)) → doorInnerOnce p q z α β i w + 2 * doorInnerSave o p q z μ i + ((if z i = true then 3 * o else 0) + if z i = true then 0 else (1 + 4 / 10000000000) * o) ≤
        2 * closedOver S μ w i + 4 / 10000000000 * o + (if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) ∧
      doorInnerTwice o p q z α β i w + 2 * doorInnerSave o p q z μ i + (if z i = true then 2 * o else 0) ≤ 2 * closedOver S μ w i + if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) := by
  rw [← C.parity hi', ← Nat.not_even_iff_odd, ← C.parity hi', Nat.not_even_iff_odd]
  unfold doorInnerOnce doorInnerTwice doorInnerSave
  cases hz : z i
  · obtain ⟨-, e1, e2⟩ := doorInner_two C T hi' hz w
    obtain ⟨n1, n2⟩ := (num i hi').2 hz false
    obtain ⟨n3, n4⟩ := (num i hi').2 hz true
    rw [e1, e2]
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨a, b⟩ := doorInner_pair_odd o0 n1 n3 n2 n4 h
      constructor <;> linarith
    · obtain ⟨a, b⟩ := doorInner_pair_even o0 n1 n3 n2 n4 h
      constructor <;> linarith
  · obtain ⟨-, -, e2⟩ := doorInner_one C T hi' hz w
    obtain ⟨n1, n2⟩ := (num i hi').1 hz
    rw [e2]
    simp only [ite_true]
    obtain ⟨a, b⟩ := doorInner_single_num (n := closedBetween μ (S i) (S (i + 1))) o0 n1 n2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨a1, a2⟩ := a h
      constructor <;> linarith
    · obtain ⟨a1, a2⟩ := b h
      constructor <;> linarith

/-- At most one of many costs `c`. -/
theorem doorInner_once_sum {n : ℕ} {P : ℕ → Prop} [DecidablePred P] {c : ℝ} (c0 : 0 ≤ c) (h : ∀ i j, i < j → j < n → P i → P j → False) : ∑ i ∈ Finset.range n, (if P i then c else 0) ≤ c := by
  by_cases e : ∃ i < n, P i
  · obtain ⟨i, hi', hP⟩ := e
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi') fun j hj hne => ite_eq_right fun hP' => ?_, ite_eq_left hP]
    rcases Nat.lt_or_gt_of_ne hne with t | t
    exacts [h j i t hi' hP' hP, h i j t (Finset.mem_range.1 hj) hP hP']
  · rw [Finset.sum_eq_zero fun i hi' => ite_eq_right fun hP => e ⟨i, Finset.mem_range.1 hi', hP⟩]; exact c0

open Classical in
include C in
/-- **What a row that falls apart saves**: nothing if its ends are joined, else at most `61/10 o`. -/
theorem doorInner_apart (o0 : 0 < o) :
    (ClosedJoin (growthNodes N S) (p 0) (p N) μ → (∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) + (∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0) = 0) ∧
      (∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) + (∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0) ≤ 61 / 10 * o := by
  refine ⟨fun J => ?_, ?_⟩
  · obtain ⟨a, b⟩ := C.whole J
    rw [Finset.sum_eq_zero fun i hi' => ite_eq_right (a i (Finset.mem_range.1 hi')), Finset.sum_eq_zero fun i hi' => ite_eq_right (b i (by have := Finset.mem_range.1 hi'; omega)), add_zero]
  · have two : ∀ i j, i + 1 < N → j < N → ClosedBad S p q μ i → closedBetween μ (S j) (S (j + 1)) = 0 → False := fun i j hi' hj hB hZ => by
      obtain ⟨A, a1, a2, a3, ⟨v, v1, v2⟩, u, u1, u2⟩ := C.off_bad hi' hB
      have hO := C.off_cut hj hZ
      by_cases c : j < i + 1
      · exact C.same (a3.trans (ClosedRun.sub_pre hi'.le)) hO a1 C.start (fun h => C.stop hi' (a3 h)) v2 fun h => by have := (C.pre hi'.le hj.le v1).1 h; omega
      · exact C.same (ClosedRun.sub_pre hj.le) a1 hO (a2 C.start) (C.stop hj) ((C.pre hi'.le hj.le u1).2 (by omega)) u2
    have cuts : ∀ i j, i < j → j < N → closedBetween μ (S i) (S (i + 1)) = 0 → closedBetween μ (S j) (S (j + 1)) = 0 → False := fun i j hij hj h1 h2 => by
      obtain ⟨-, c2, c3⟩ := C.mono hij hj.le
      exact C.same (ClosedRun.sub_pre hj.le) (C.off_cut (hij.trans hj) h1) (C.off_cut hj h2) C.start (C.stop hj) c2 c3
    have bads : ∀ i j, i < j → j < N - 1 → ClosedBad S p q μ i → ClosedBad S p q μ j → False := fun i j hij hj' h1 h2 => by
      have hj : j + 1 < N := by omega
      obtain ⟨A, a1, a2, a3, -⟩ := C.off_bad (by omega) h1
      obtain ⟨A', b1, -, b3, ⟨v, v1, v2⟩, -⟩ := C.off_bad hj h2
      exact C.same (b3.trans (ClosedRun.sub_pre hj.le)) a1 b1 (a2 C.start) (fun h => C.stop hj (b3 h)) v2 fun h => by have := (C.pre hj.le (by omega) v1).1 (a3 h); omega
    by_cases c : ∃ j < N, closedBetween μ (S j) (S (j + 1)) = 0
    · obtain ⟨j, hj, hZ⟩ := c
      rw [Finset.sum_eq_zero (s := Finset.range (N - 1)) fun i hi' => ite_eq_right fun h => two i j (by have := Finset.mem_range.1 hi'; omega) hj h hZ, add_zero]
      exact doorInner_once_sum (c := 61 / 10 * o) (by positivity) cuts
    · rw [Finset.sum_eq_zero (s := Finset.range N) fun i hi' => ite_eq_right fun h => c ⟨i, Finset.mem_range.1 hi', h⟩, zero_add]
      exact (doorInner_once_sum (c := 2 * o) (by positivity) bads).trans (by linarith)

/-! ### The parts, in sum -/

/-- What walks add up to: the numbers `Q i` of all parts that are walked with these sides. -/
noncomputable def doorInnerAim (N : ℕ) (Q : ℕ → ℝ) (l r : ℕ → Bool) : ℝ := ∑ i ∈ Finset.range (N + 1), if l i = r i then 0 else Q i

open Classical in
include C T in
/-- **The parts of a row**: whatever sides the robot takes (`l`, `r`), the tour takes sides of its own, and the difference counts with `Q`. -/
theorem doorInner_parts (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (hw : GrowthOk G (growthNodes N S) lo hi w) :
    ∃ l' r', DoorInnerSides N z α β (decide (Odd (closedDeg (growthNodes N S) μ (p 0)))) l' r' ∧ ∀ l r,
      ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w + ∑ i ∈ Finset.range (N + 1), g i + doorInnerAim N Q l r ≤
        2 * ∑ i ∈ Finset.range (N + 1), closedCost (S i) μ w + ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i + doorInnerAim N Q l' r' := by
  let c := decide (Odd (closedDeg (growthNodes N S) μ (p 0)))
  let r' : ℕ → Bool := fun i => if z i = true then (c && α i) else decide (Odd (closedOut S μ i (q i)))
  let l' : ℕ → Bool := fun i => match i with
    | 0 => false
    | i + 1 => if z i = true then (c && β i) else decide (Odd (closedInn S μ i (q (i + 1))))
  -- the sides of the tour are the parities at `q`
  have par : ∀ i < N, Odd (closedBetween μ (S i) (S (i + 1))) ↔ c = true := fun i hi' => by
    rw [← Nat.not_even_iff_odd, C.parity hi', Nat.not_even_iff_odd]; simp [c]
  have out : ∀ i < N, p i ≠ q i → (r' i = true ↔ Odd (closedOut S μ i (q i))) := fun i hi' ne => by
    cases hz : z i
    · simp [r', hz]
    · obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := doorInner_one C T hi' hz fun _ => 0
      cases ha : α i
      · have : closedOut S μ i (q i) = 0 := h1 true fun e => by rw [ha] at e; exact ne e.symm
        simp [r', hz, ha, this]
      · rw [ha] at h2
        rw [show closedOut S μ i (q i) = _ from h2, par i hi']; simp [r', hz, ha]
  have inn : ∀ i < N, p (i + 1) ≠ q (i + 1) → (l' (i + 1) = true ↔ Odd (closedInn S μ i (q (i + 1)))) := fun i hi' ne => by
    cases hz : z i
    · simp [l', hz]
    · obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩ := doorInner_one C T hi' hz fun _ => 0
      cases ha : β i
      · have : closedInn S μ i (q (i + 1)) = 0 := h1 true fun e => by rw [ha] at e; exact ne e.symm
        simp [l', hz, ha, this]
      · rw [ha] at h2
        rw [show closedInn S μ i (q (i + 1)) = _ from h2, par i hi']; simp [l', hz, ha]
  refine ⟨l', r', fun i hi' => ⟨fun hz => ⟨by simp [r', hz, c], by simp [l', hz, c]⟩, fun hz => ?_⟩, fun l r => ?_⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := doorInner_two C T hi' hz fun _ => 0
    have e : closedOut S μ i (q i) = closedInn S μ i (q (i + 1)) := (h1 true).trans (h2 true).symm
    simp [r', l', hz, e]
  · have one : ∀ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w + g i + (if l i = r i then 0 else Q i) ≤ 2 * closedCost (S i) μ w + doorInnerLoss o S p q μ i + if l' i = r' i then 0 else Q i := fun i hi' => by
      have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
      have hw' := port_row_sub hi' hw
      have U := C.part hi'
      have hH : H i ≤ o := by
        rcases hi'.eq_or_lt with rfl | h
        · have := (C.frame.heavy (i - 1) (by have := C.frame.some; omega)).2
          rwa [Nat.sub_add_cancel C.frame.some] at this
        · exact (C.frame.heavy i h).1
      by_cases ne : p i = q i
      · have q0 : Q i = 0 := by
          rcases Nat.eq_zero_or_pos i with rfl | h
          · exact hQ.1
          · rcases hi'.eq_or_lt with rfl | h'
            exacts [hQ.2, absurd ne (hne i h h')]
        have ev : Even (closedDeg (S i) μ (p i)) := by have := U; rw [← ne] at this; exact this.port (C.mem i hi').1
        obtain ⟨a, b⟩ := (P i hi').even w hw' μ U ev fun A _ _ hA => ne ▸ hA
        rw [doorInner_loss_end ne, q0]
        unfold doorInnerMode
        split_ifs <;> linarith
      · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by
          have : i ≠ 0 := fun e => ne (by rw [e]; exact C.frame.first)
          omega⟩
        have hN : n + 1 < N := lt_of_le_of_ne hi' fun e => ne (by rw [e]; exact C.frame.last)
        have od := closed_xor_even (C.even_q hN) (inn n (by omega) ne) (out (n + 1) hN ne)
        have por := U.ports (C.mem _ hi').1 (C.mem _ hi').2 ne
        have sw : l' (n + 1) = r' (n + 1) ↔ Even (closedDeg (S (n + 1)) μ (p (n + 1))) := by
          rw [por, ← Nat.not_odd_iff_even, ← od]
          cases l' (n + 1) <;> cases r' (n + 1) <;> simp
        unfold doorInnerMode doorInnerLoss
        by_cases ev : Even (closedDeg (S (n + 1)) μ (p (n + 1)))
        · rw [ite_eq_left (sw.2 ev)]
          by_cases J : ClosedJoin (S (n + 1)) (p (n + 1)) (q (n + 1)) μ
          · obtain ⟨a, b⟩ := (P _ hi').even w hw' μ U ev J
            have hJ : ¬ (Even (closedDeg (S (n + 1)) μ (p (n + 1))) ∧ ¬ ClosedJoin (S (n + 1)) (p (n + 1)) (q (n + 1)) μ) := fun h => h.2 J
            rw [ite_eq_right hJ]
            split_ifs <;> linarith
          · obtain ⟨a, b⟩ := (P _ hi').split w hw' μ U ev
            have hJ : Even (closedDeg (S (n + 1)) μ (p (n + 1))) ∧ ¬ ClosedJoin (S (n + 1)) (p (n + 1)) (q (n + 1)) μ := ⟨ev, J⟩
            rw [ite_eq_left hJ]
            split_ifs <;> linarith
        · obtain ⟨a, b⟩ := (P _ hi').odd w hw' μ U (Nat.not_even_iff_odd.1 ev)
          have hJ : ¬ (Even (closedDeg (S (n + 1)) μ (p (n + 1))) ∧ ¬ ClosedJoin (S (n + 1)) (p (n + 1)) (q (n + 1)) μ) := fun h => ev h.1
          have hs : ¬ l' (n + 1) = r' (n + 1) := fun h => ev (sw.1 h)
          rw [ite_eq_right hs, ite_eq_right hJ]
          split_ifs <;> linarith
    have := Finset.sum_le_sum one
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    unfold doorInnerAim
    linarith

end Offline

/-! ## A row is a part -/

section Rows

variable {V : Type} {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {z α β : ℕ → Bool}

/-- **The best sides**: among all sides that a tour of one parity can take there are some with the largest sum `doorInnerAim`. -/
theorem doorInner_best (N : ℕ) (Q : ℕ → ℝ) (z α β : ℕ → Bool) (c : Bool) : ∃ l r, DoorInnerSides N z α β c l r ∧ ∀ l' r', DoorInnerSides N z α β c l' r' → doorInnerAim N Q l' r' ≤ doorInnerAim N Q l r := by
  classical
  let W : (ℕ → Bool) → (ℕ → Bool) → Finset ℕ := fun l r => (Finset.range (N + 1)).filter fun i => ¬ l i = r i
  have aim : ∀ l r, doorInnerAim N Q l r = ∑ i ∈ W l r, Q i := fun l r => by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by by_cases h : l i = r i <;> simp [h]
  let A := (Finset.range (N + 1)).powerset.filter fun X => ∃ l r, DoorInnerSides N z α β c l r ∧ X = W l r
  have mem : ∀ {l r}, DoorInnerSides N z α β c l r → W l r ∈ A := fun {l r} h => Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), l, r, h, rfl⟩
  have some : DoorInnerSides N z α β c (fun i => match i with | 0 => false | i + 1 => if z i = true then (c && β i) else false) fun i => if z i = true then (c && α i) else false :=
    fun i _ => ⟨fun h => by simp [h], fun h => by simp [h]⟩
  obtain ⟨X, hX, best⟩ := Finset.exists_max_image A (fun X => ∑ i ∈ X, Q i) ⟨_, mem some⟩
  obtain ⟨-, l, r, h, rfl⟩ := Finset.mem_filter.1 hX
  exact ⟨l, r, h, fun l' r' h' => by rw [aim, aim]; exact best _ (mem h')⟩

/-- Two single links at the ends of a row. -/
theorem doorInner_ends {c : ℝ} (c0 : 0 ≤ c) (N2 : 2 ≤ N) (z0 : z 0 = true) (z1 : z (N - 1) = true) : 2 * c ≤ ∑ i ∈ Finset.range N, if z i = true then c else 0 := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (s := {0, N - 1}) (t := Finset.range N) (f := fun i => if z i = true then c else 0) (fun i hi' => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'; exact Finset.mem_range.2 (by omega)) fun i _ _ => by split_ifs <;> [exact c0; exact le_rfl]
  rw [Finset.sum_pair (by omega)] at this
  simp only [z0, z1, ite_true] at this
  linarith

/-- **A row of parts is a part**, in aligned names: inner cuts are two links or a single link in any order, at most `10^9` cuts in all, and the next cut weighs at least `2 (1 + 10^-10) o`. -/
theorem doorInner_row [DecidableEq V] (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorInnerCuts G lo hi N p q o z α β) (T : DoorInnerThin G N p q z α β) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i))
    (N2 : 2 ≤ N) (hN : N ≤ 10 ^ 9) (z0 : z 0 = true) (z1 : z (N - 1) = true) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (grow : 2 * fullCutsBand * o ≤ H') :
    ∃ g' Q' F' R', DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' := by
  classical
  have o0 : 0 < o := E.pos 0 E.some
  have hN' : (N : ℝ) ≤ 1000000000 := by exact_mod_cast hN
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(P i hi').memp, (P i hi').memq⟩
  obtain ⟨l, r, s1, b1⟩ := doorInner_best N Q z α β true
  obtain ⟨l', r', s2, b2⟩ := doorInner_best N Q z α β false
  have plans := fun (B : Finset V) (hB : growthNodes N S ⊆ B) => doorInner_plans_all K P hB o0 E.first E.last s1 s2
  have num : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ i < N, (z i = true → o ≤ w (doorInnerOne p q α β i) ∧ w (doorInnerOne p q α β i) ≤ 2 * fullCutsBand * o) ∧ (z i = false → ∀ b, o ≤ w (doorInnerRung p q i b) ∧ w (doorInnerRung p q i b) ≤ 2 * fullCutsBand * o) :=
    fun w hw i hi' => ⟨fun hz => K.known P subset_rfl hi' (K.single i hi' hz) hw, fun hz b => K.known P subset_rfl hi' (K.pair i hi' hz b) hw⟩
  have e1 := doorInner_ends o0.le N2 z0 z1
  have e2 := doorInner_ends (c := 2 * o) (by positivity) N2 z0 z1
  have e3 := doorInner_ends (c := 3 * o) (by positivity) N2 z0 z1
  have small : (N : ℝ) * (4 / 10000000000 * o) ≤ 4 / 10 * o := by nlinarith
  have small' : (N : ℝ) * (1 / 10000000000 * o) ≤ 1 / 10 * o := by nlinarith
  have h2 : 2 * o ≤ H' := (doorWalks_band o0).1.trans grow
  have pairs : 0 ≤ ∑ i ∈ Finset.range N, if z i = true then 0 else (1 + 4 / 10000000000) * o := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have g0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).posg
  have caps : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ l r, ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := fun w hw l r => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi' => ?_
    have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
    unfold doorInnerMode
    split_ifs
    exacts [(P i hi').capR w (port_row_sub hi' hw), (P i hi').capF w (port_row_sub hi' hw)]
  have cut4 : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ i < N, doorInnerOnce p q z α β i w ≤ 5 * o ∧ doorInnerTwice o p q z α β i w ≤ 5 * o := fun w hw i hi' => by
    have b := (doorWalks_band o0).2
    obtain ⟨n1, n2⟩ := num w hw i hi'
    unfold doorInnerOnce doorInnerTwice
    cases hz : z i
    · obtain ⟨a1, a2⟩ := n2 hz false
      obtain ⟨a3, a4⟩ := n2 hz true
      have m := max_le a2 a4
      have : doorInnerPay o (w (doorInnerRung p q i false)) (w (doorInnerRung p q i true)) ≤ _ := min_le_left _ _
      simp only [Bool.false_eq_true, ite_false]
      constructor <;> linarith
    · obtain ⟨a1, a2⟩ := n1 hz
      simp only [ite_true]
      constructor <;> linarith
  have cap4 : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∑ i ∈ Finset.range N, doorInnerOnce p q z α β i w ≤ 100000000000 * (o / 4) ∧ ∑ i ∈ Finset.range N, doorInnerTwice o p q z α β i w ≤ 100000000000 * (o / 4) := fun w hw => by
    have a := Finset.sum_le_card_nsmul (Finset.range N) (fun i => doorInnerOnce p q z α β i w) (5 * o) fun i hi' => (cut4 w hw i (Finset.mem_range.1 hi')).1
    have b := Finset.sum_le_card_nsmul (Finset.range N) (fun i => doorInnerTwice o p q z α β i w) (5 * o) fun i hi' => (cut4 w hw i (Finset.mem_range.1 hi')).2
    rw [Finset.card_range, nsmul_eq_mul] at a b
    constructor <;> nlinarith
  -- the two sums over all cuts
  have odd : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedRun G lo N S p q H (fun _ => o) k H' μ → Odd (closedDeg (growthNodes N S) μ (p 0)) →
      ∑ i ∈ Finset.range N, doorInnerOnce p q z α β i w + 2 * ∑ i ∈ Finset.range N, doorInnerSave o p q z μ i + 2 * o ≤ 2 * ∑ i ∈ Finset.range N, closedOver S μ w i + 4 / 10 * o ∧
        ∑ i ∈ Finset.range N, doorInnerTwice o p q z α β i w + 2 * ∑ i ∈ Finset.range N, doorInnerSave o p q z μ i ≤ 2 * ∑ i ∈ Finset.range N, closedOver S μ w i + ∑ i ∈ Finset.range N, if z i = true then 0 else (1 + 4 / 10000000000) * o := fun w hw μ C h => by
    have a := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => ((doorInner_cut C T o0 (num w hw) (Finset.mem_range.1 hi')).1 h).1
    have b := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => ((doorInner_cut C T o0 (num w hw) (Finset.mem_range.1 hi')).1 h).2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a b
    constructor <;> linarith
  have even : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedRun G lo N S p q H (fun _ => o) k H' μ → Even (closedDeg (growthNodes N S) μ (p 0)) →
      ∑ i ∈ Finset.range N, doorInnerOnce p q z α β i w + 2 * ∑ i ∈ Finset.range N, doorInnerSave o p q z μ i + (6 * o + ∑ i ∈ Finset.range N, if z i = true then 0 else (1 + 4 / 10000000000) * o) ≤
          2 * ∑ i ∈ Finset.range N, closedOver S μ w i + 4 / 10 * o + ∑ i ∈ Finset.range N, (if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) ∧
        ∑ i ∈ Finset.range N, doorInnerTwice o p q z α β i w + 2 * ∑ i ∈ Finset.range N, doorInnerSave o p q z μ i + 4 * o ≤ 2 * ∑ i ∈ Finset.range N, closedOver S μ w i + ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := fun w hw μ C h => by
    have a := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => ((doorInner_cut C T o0 (num w hw) (Finset.mem_range.1 hi')).2 h).1
    have b := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => ((doorInner_cut C T o0 (num w hw) (Finset.mem_range.1 hi')).2 h).2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a b
    constructor <;> linarith
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + o / 4, doorInnerAim N Q l r - doorInnerAim N Q l' r' + (∑ i ∈ Finset.range N, if z i = true then 0 else (1 + 4 / 10000000000) * o) + o / 2,
    doorInnerWalk N p q z α β l r F R, doorInnerRound o N p q z α β l' r' F R, growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (plans B hB).1.1, fun B hB => (plans B hB).1.2,
    fun B hB => (plans B hB).2.1, fun B hB => (plans B hB).2.2, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have C : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, mem, U⟩
    obtain ⟨u, v, s, key⟩ := doorInner_parts C T P hne hQ hw
    rw [decide_eq_true h] at s
    have loss := doorInner_loss_sum C T o0 hne
    have ap := (doorInner_apart C o0).1 (U.join_of_odd h)
    have z' : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    obtain ⟨a, b⟩ := odd w hw μ C h
    have k1 := key l r
    have k2 := key l' r'
    have := b1 u v s
    rw [C.weight w]
    unfold doorInnerWalk doorInnerRound
    constructor <;> linarith
  · have C : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, mem, U⟩
    obtain ⟨u, v, s, key⟩ := doorInner_parts C T P hne hQ hw
    rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at s
    have loss := doorInner_loss_sum C T o0 hne
    have ap := (doorInner_apart C o0).1 J
    obtain ⟨a, b⟩ := even w hw μ C h
    have k1 := key l r
    have k2 := key l' r'
    have := b2 u v s
    rw [C.weight w]
    unfold doorInnerWalk doorInnerRound
    constructor <;> linarith
  · have C : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, mem, U⟩
    obtain ⟨u, v, s, key⟩ := doorInner_parts C T P hne hQ hw
    rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at s
    have loss := doorInner_loss_sum C T o0 hne
    have ap := (doorInner_apart C o0).2
    obtain ⟨a, b⟩ := even w hw μ C h
    have k1 := key l r
    have k2 := key l' r'
    have := b2 u v s
    rw [C.weight w]
    unfold doorInnerWalk doorInnerRound
    constructor <;> linarith
  · have := caps w hw l r
    have := (cap4 w hw).1
    unfold doorInnerWalk; linarith
  · have := caps w hw l' r'
    have := (cap4 w hw).2
    unfold doorInnerRound; linarith

/-! ### Names for the ports -/

/-- A part with some numbers; a part with one port has `Q = 0`. -/
def DoorInnerGood (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H : ℝ) : Prop := ∃ g Q F R, DoorInnerCosts G lo hi S p q H g Q F R ∧ (p = q → Q = 0)

theorem DoorInnerGood.flip [DecidableEq V] {S : Finset V} {p q : V} {H : ℝ} (h : DoorInnerGood G lo hi S p q H) : DoorInnerGood G lo hi S q p H := by
  obtain ⟨g, Q, F, R, h, e⟩ := h
  exact ⟨g, Q, F, R, h.flip, fun h => e h.symm⟩

theorem doorInner_port_xor (p q : V) (f a : Bool) : doorInnerPort (doorInnerPort p q f) (doorInnerPort p q !f) a = doorInnerPort p q (a ^^ f) := by cases f <;> cases a <;> rfl

theorem doorInner_pair_port {i : ℕ} {a a' : V} (h : GrowthPair p q i a a') : ∃ c, a = doorInnerPort (p i) (q i) c ∧ a' = doorInnerPort (p i) (q i) !c := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩]

/-- **The names of the ports can be chosen so that every pair cut joins like to like.** -/
theorem doorInner_align (cut : ∀ i < N, MissCut G p q i (k i)) :
    ∃ f : ℕ → Bool, ∀ i < N, k i = .pair → ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ a = b := by
  have step : ∀ i e, ∃ e', i < N → k i = .pair → ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ e)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ e')) ↔ a = b := fun i e => by
    by_cases h : i < N ∧ k i = .pair
    · have c := cut i h.1
      rw [h.2] at c
      obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := c
      obtain ⟨c, rfl, rfl⟩ := doorInner_pair_port h1
      obtain ⟨d, rfl, rfl⟩ := doorInner_pair_port h2
      refine ⟨e ^^ c ^^ d, fun _ _ a b => ?_⟩
      cases e <;> cases c <;> cases d <;> cases a <;> cases b <;> simp_all
    · exact ⟨false, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose s hs using step
  exact ⟨fun i => Nat.rec false (fun i e => s i e) i, fun i hi' hk => hs i _ hi' hk⟩

/-- The frame of a row with other names for the ports. -/
theorem doorInner_frame {ω : ℕ → ℝ} (E : MissFrame G lo N S p q H ω k H') (f : ℕ → Bool) : MissFrame G lo N S (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) H ω k H' := by
  have e : ∀ i, (doorInnerPort (p i) (q i) (f i) = p i ∧ doorInnerPort (p i) (q i) (!f i) = q i) ∨ (doorInnerPort (p i) (q i) (f i) = q i ∧ doorInnerPort (p i) (q i) (!f i) = p i) := fun i => by
    cases f i
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  have old : ∀ {i x}, (x = doorInnerPort (p i) (q i) (f i) ∨ x = doorInnerPort (p i) (q i) !f i) ↔ (x = p i ∨ x = q i) := fun {i x} => by
    rcases e i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exact or_comm
  refine ⟨E.some, ?_, ?_, E.pos, fun i hi' => doorBoth_cut_ports (E.cut i hi') (e i) (e (i + 1)), fun i hi' x y hx hy => E.low i hi' x y (old.1 hx) (old.1 hy), E.apart, fun i j hij hj x hx y hy hxy => ?_, E.heavy, E.cap⟩
  · rw [← E.first, doorInner_port_self, doorInner_port_self]
  · rw [← E.last, doorInner_port_self, doorInner_port_self]
  · obtain ⟨a, b, c⟩ := E.only i j hij hj x hx y hy hxy
    exact ⟨a, old.2 b, old.2 c⟩

/-! ### Rows of the layout -/

/-- **The order of the cuts** `0, …, M` of a row: one single cut (a link between two nodes), or one link at both ends and between them pairs and single links in any order, at most `10^9` cuts in all.
So the row is a chain of two-door runs of any lengths, with one single link between neighbours. -/
def DoorInnerOrder (M : ℕ) (k : ℕ → MissKind) : Prop :=
  (M = 0 ∧ k 0 = .full) ∨ (1 ≤ M ∧ M + 1 ≤ 10 ^ 9 ∧ k 0 = .into ∧ k M = .out ∧ ∀ i, 0 < i → i < M → k i = .pair ∨ k i = .one)

/-- **A row with this order is a part if its parts are**, for growth at least `2 (1 + 10^-10)`. -/
theorem doorInner_layout [DecidableEq V] (X : DoorPairsLayout DoorInnerOrder G lo hi N S p q H o k H') (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) :
    DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  classical
  obtain ⟨N9, k0, k1, kk⟩ : N ≤ 10 ^ 9 ∧ k 0 = .into ∧ k (N - 1) = .out ∧ ∀ i, 0 < i → i < N - 1 → k i = .pair ∨ k i = .one := by
    rcases X.order with ⟨a, -⟩ | ⟨-, a, b⟩
    · omega
    · exact ⟨by omega, b⟩
  have E := X.frame
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have E' := doorInner_frame E f
  have h' : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (H i) := fun i hi' => by
    cases f i
    exacts [h i hi', (h i hi').flip]
  choose! g Q F R P PQ using h'
  -- every other cut is one link
  have one : ∀ i, ∃ a b : Bool, i < N → k i ≠ .pair → DoorShortSingle G p q i (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) := fun i => by
    by_cases hi' : i < N ∧ k i ≠ .pair
    · obtain ⟨c, d, hs⟩ := doorShort_single (E.cut i hi'.1) (by
        rcases Nat.eq_zero_or_pos i with rfl | i0
        · exact Or.inl ⟨k0, E.first⟩
        · rcases Nat.lt_or_ge i (N - 1) with t | t
          · exact Or.inr (Or.inr ((kk i i0 t).resolve_left hi'.2))
          · obtain rfl : i = N - 1 := by omega
            exact Or.inr (Or.inl ⟨k1, by rw [Nat.sub_add_cancel E.some]; exact E.last⟩))
      obtain ⟨a, ha⟩ := doorInner_port_of hs.1
      obtain ⟨b, hb⟩ := doorInner_port_of hs.2.1
      exact ⟨a ^^ f i, b ^^ f (i + 1), fun _ _ => by simpa [← ha, ← hb] using hs⟩
    · exact ⟨false, false, fun a b => absurd ⟨a, b⟩ hi'⟩
  choose α β hs using one
  let z : ℕ → Bool := fun i => decide (k i ≠ .pair)
  have zt : ∀ {i}, z i = true → k i ≠ .pair := fun h => of_decide_eq_true h
  have zf : ∀ {i}, z i = false → k i = .pair := fun h => not_not.1 (of_decide_eq_false h)
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have K : DoorInnerCuts G lo hi N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) o z α β := by
    refine ⟨fun i hi' hz => ?_, fun i hi' hz b => ?_, fun i hi' a b => ?_⟩ <;> simp only [doorInner_port_xor]
    · exact (hs i hi' (zt hz)).2.2.1
    · exact (hf i hi' (zf hz) b b).2 rfl
    · exact fun hab => ⟨E.low i hi' _ _ (po _ _) (po _ _) hab, X.high i hi' _ _ (po _ _) (po _ _) hab⟩
  have T : DoorInnerThin G N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) z α β := by
    refine ⟨fun i hi' hz a b => ?_, fun i hi' hz a b => ?_, fun i hi' hz => ?_⟩
    · simp only [doorInner_port_xor]
      exact (hs i hi' (zt hz)).2.2.2 _ _ (po _ _) (po _ _)
    · simp only [doorInner_port_xor]
      exact (hf i hi' (zf hz) a b).1
    · have hk := zf hz
      have a : i ≠ 0 := fun e => by rw [e, k0] at hk; cases hk
      have b : i ≠ N - 1 := fun e => by rw [e, k1] at hk; cases hk
      exact ⟨fun e => X.two i (by omega) hi' (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm]), fun e => X.two (i + 1) (by omega) (by omega) (by cases hh : f (i + 1) <;> rw [hh] at e; exacts [e, e.symm])⟩
  obtain ⟨g', Q', F', R', Z⟩ := doorInner_row E' K T P long N9 (by simp [z, k0]) (by simp [z, k1]) (fun i i0 i1 e => X.two i i0 i1 (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm]))
    ⟨PQ 0 (Nat.zero_le _) E'.first, PQ N le_rfl E'.last⟩ grow
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  simp only [e0, eN] at Z
  exact ⟨g', Q', F', R', Z, fun e => absurd e fun e => by
    have m0 := Z.memp
    exact Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).memp) (e ▸ (eN ▸ (P N le_rfl).memp))⟩

end Rows

/-! ## Nested rows -/

section Nests

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ}

/-- A nested row with one port is one node. -/
theorem doorInner_nest_node {Ord : ℕ → (ℕ → MissKind) → Prop} (h : DoorShortNest Ord G lo hi S p q H) : p = q → S = {p} := by
  induction h with
  | node v _ => exact fun _ => rfl
  | flip _ ih => exact fun e => by rw [ih e.symm, e]
  | @row N S p q H o k H' X _ h _ =>
    exact fun e => (Finset.disjoint_left.1 (X.frame.apart 0 (Nat.zero_le _) N le_rfl X.frame.some.ne) (h 0 (Nat.zero_le _)).pairs.mem.1 (e ▸ (h N le_rfl).pairs.mem.1)).elim

/-- **Every nested row of any depth is a part**: the rows have the order `DoorInnerOrder`, and the growth is at least `2 (1 + 10^-10)`. -/
theorem doorInner_nest (h : DoorShortNest DoorInnerOrder G lo hi S p q H) : DoorInnerGood G lo hi S p q H := by
  induction h with
  | node v hH => exact ⟨_, _, _, _, doorInner_node v hH, fun _ => rfl⟩
  | flip _ ih => exact ih.flip
  | @row N S p q H o k H' X grow h ih =>
    have E := X.frame
    by_cases long : 2 ≤ N
    · exact doorInner_layout X long grow ih
    · obtain rfl : N = 1 := by have := E.some; omega
      have k0 : k 0 = .full := by
        rcases X.order with ⟨-, a⟩ | ⟨a, -⟩
        · exact a
        · omega
      have c := E.cut 0 one_pos
      rw [k0] at c
      have ad : G.Adj (p 0) (p 1) := c _ _ (Or.inl rfl) (Or.inl rfl)
      have e : growthNodes 1 S = {p 0, p 1} := by
        ext v
        rw [closed_nodes]
        have s0 := doorInner_nest_node (h 0 (by omega)) E.first
        have s1 := doorInner_nest_node (h 1 le_rfl) E.last
        constructor
        · rintro ⟨i, hi', hv⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl
          · rw [s0] at hv; simp [Finset.mem_singleton.1 hv]
          · rw [s1] at hv; simp [Finset.mem_singleton.1 hv]
        · intro hv
          rcases Finset.mem_insert.1 hv with rfl | hv
          · exact ⟨0, by omega, by rw [s0]; simp⟩
          · exact ⟨1, le_rfl, by rw [s1]; exact hv⟩
      rw [e]
      exact ⟨_, _, _, _, doorInner_link ad (E.pos 0 one_pos) (E.low 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad) (X.high 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad) grow, fun e => absurd e ad.ne⟩

/-- **A plan for a nested row**, from one end to the other, with the ratio `fullCutsRatio`. -/
theorem doorInner_plan (h : DoorShortNest DoorInnerOrder G lo hi S p q H) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q fullCutsRatio T := by
  obtain ⟨g, Q, F, R, P, Q0⟩ := doorInner_nest h
  obtain ⟨T, t1, t2⟩ := P.thru S subset_rfl
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw L hL => ((t2 w).2.2 hw).trans ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := closed_tour (w := w) hL
  have g0 := P.posg
  have cap := P.capF w hw
  rw [← c3]
  unfold fullCutsRatio
  by_cases e : p = q
  · subst e
    have := (P.even w hw _ c1 (c1.port P.memp) c2).1
    rw [Q0 rfl] at this
    linarith
  · have := (P.odd w hw _ c1 (c4 e)).1
    linarith

end Nests

/-! ## Trees and levels -/

section Boxes

variable {o : ℝ} {X : GrowthBox}

/-- **Every copy of a tree has a plan with the ratio `fullCutsRatio`.** -/
theorem doorInner_tree_plan (h : DoorShortTree DoorInnerOrder o X) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b)
    (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) : ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e (X.port false)) (e (X.port true)) fullCutsRatio T := by
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Z : DoorShortNest DoorInnerOrder G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) o :=
    DoorShortNest.copy e.toEmbedding (show DoorShortNest DoorInnerOrder X.G X.lo X.hi Finset.univ (X.port false) (X.port true) o from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Z
  exact doorInner_plan Z

/-- **Trees of rows of any depth, with two-door runs of every length in every row**: the inner cuts of each row are pairs and single links in any order, and the growth is at least `2 (1 + 10^-10)`.
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorInner_tree (h : DoorShortTree DoorInnerOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  refine ⟨doorPairs_known_of h.pairs.good.2.1 h.pairs.good.2.2 (fun e _ _ _ h1 h2 => ?_) link, fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorInner_tree_plan h e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorInner_tree_plan h e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

theorem doorInner_levels_tree {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorInnerOrder o n X) : DoorShortTree DoorInnerOrder (o n) X := by
  have b : (2 : ℝ) ≤ 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => exact (mul_pos (by linarith) ih).trans_le (h1 n)
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩ (by rw [mul_one]; exact h0)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (pos n) ih hc hκ (h1 n)

/-- **Levels of every depth.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`; the constant does not depend on `n`. -/
theorem doorInner_levels {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorInnerOrder o n X) : FullCutsSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := doorInner_tree (doorInner_levels_tree h0 h1 h)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  have := doorPairs_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- One run of pairs between two single links: the cuts `0, …, M` are `into`, `pair`, …, `pair`, `out`. -/
def doorInnerRun (M i : ℕ) : MissKind := if i = 0 then .into else if i = M then .out else .pair

theorem doorInner_run_pattern {M : ℕ} (M1 : 1 ≤ M) (hM : M + 1 ≤ 10 ^ 9) : DoorPairsPattern DoorInnerOrder M (doorInnerRun M) := by
  have k0 : doorInnerRun M 0 = .into := by simp [doorInnerRun]
  have k1 : doorInnerRun M M = .out := by simp [doorInnerRun, show M ≠ 0 by omega]
  refine ⟨fun i hi' => ?_, Or.inr ⟨M1, hM, k0, k1, fun i i0 i1 => Or.inl (by simp [doorInnerRun, show i ≠ 0 by omega, show i ≠ M by omega])⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact Or.inr (Or.inl ⟨k0, by omega⟩)
  · rcases hi'.eq_or_lt with rfl | t
    exacts [Or.inr (Or.inr (Or.inl ⟨k1, i0⟩)), Or.inr (Or.inr (Or.inr ⟨i0, t⟩))]

/-- With two parts or more these runs are no patterns of `EstimatesDoorNoFull`. -/
theorem doorInner_run_new {M : ℕ} (M2 : 2 ≤ M) (hM : M + 1 ≤ 10 ^ 9) : ¬ DoorPairsPattern DoorNoFullOrder M (doorInnerRun M) := fun bad => by
  have k2 : ∀ i, 0 < i → i < M → doorInnerRun M i = .pair := fun i i0 i1 => by simp [doorInnerRun, show i ≠ 0 by omega, show i ≠ M by omega]
  rcases bad.order.rich 0 M le_rfl ⟨Or.inr (by simp [doorInnerRun]), Or.inr (by simp [doorInnerRun, show M ≠ 0 by omega]), by omega, fun l l0 l1 => Or.inr (Or.inl (k2 l l0 l1))⟩ with h | h
  · refine h.ne' (Finset.sum_eq_zero fun n hn => ?_)
    have := Finset.mem_range.1 hn
    rw [k2 _ (by omega) (by omega)]; rfl
  · omega

/-- **Short runs in every row of every level**: for any numbers `ℓ n ≥ 1` of parts there are boxes `Y n` of all levels, where `Y (n + 1)` is a row of `ℓ n` copies of `Y n` with a single link at both ends and pairs between.
All of them are solved with the same constant.  For `ℓ n = 2` each row above level `0` has one pair cut only. -/
theorem doorInner_exists {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n ∧ ℓ n + 1 ≤ 10 ^ 9) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (doorInnerRun (ℓ n))) ∧ ∀ n, DoorPairsLevels DoorInnerOrder o n (Y n) ∧ FullCutsSolved n (Y n) := by
  let Y : ℕ → GrowthBox := fun n => Nat.rec oneSidedBase (fun n B => missBox (fun _ : Fin (ℓ n) => B) (o n) (fun _ => 1) (doorInnerRun (ℓ n))) n
  have lev : ∀ n, DoorPairsLevels DoorInnerOrder o n (Y n) := fun n => by
    induction n with
    | zero => exact .zero
    | succ n ih => exact .succ (hℓ n).1 (X := fun _ => Y n) (fun _ => ih) (c := fun _ => 1) (fun _ => rowLengths_one) (doorInner_run_pattern (hℓ n).1 (hℓ n).2)
  exact ⟨Y, rfl, fun _ => rfl, fun n => ⟨lev n, doorInner_levels h0 h1 (lev n)⟩⟩

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorInner_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorShortTree DoorInnerOrder o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, o, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorInner_tree h1).2 I h2)

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorInner
