module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorCutsMixed

@[expose] public section

/-!
# Online exploration, variant `estimates`: long rows with many single links, and a cut with three links anywhere, at `ϑ = 2`

Hub task #8057 (continues #8036, `EstimatesDoorCutsMixed`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**Item (1) of the task** is answered on the positive side: a row of any length with one cut with three links, an `into` first cut or an `out` last cut, and pairs elsewhere is a part (`doorCutsMany_single`).
**Item (2)**, long rows with many cuts that are no pairs, is answered for one kind: any number of single links, at every cut or mixed with pairs (`doorCutsMany_ones`).  For the other kinds it stays open.
**Item (3)**, a family of parts whose row is no part, and **item (4)**, growth below `19/9`, are not answered.

*Growth* is the factor from the lower end `o` of the cuts of a row to the lower end of the cuts beside that row.  The words for cuts are those of `EstimatesDoorForced` and `EstimatesDoorEndPort`; the invariant `DoorCutsAnyCosts` is the one of `EstimatesDoorCutsAny`.

## Results

1. **Long rows without a condition on neighbouring cuts** (`DoorCutsManyRow.good`).  A row with more than `5 · 10^8` cuts keeps `DoorCutsAnyCosts` if, of the cuts that are neither pairs nor single links, there is at most one in `2.5 · 10^7`, and there are no more cuts with three links than single links.  Here a cut with three links counts twice among the rare ones.
2. **With the names of the cuts** (`DoorCutsManyOrder`, `doorCutsMany_layout`): these rows and all rows of `DoorCutsMixedOrder` together, for parts with the bound `9/10 o` and a next cut of at least `19/10 o`, so growth `19/9`.  The old order is contained in the new one (`doorCutsMany_of_mixed`), and the containment is strict (`doorCutsMany_kinds`, `doorCutsMany_all_ones`).
   At the first node an `into` cut is one link, and so is an `out` cut at the last node.  They count as single links.
3. **Nests of any depth, and instances** (`doorCutsMany_nest`, `doorCutsMany_tree`, `doorCutsMany_all_levels`): `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on trees of such rows.  So no family of them proves row E2 at `ϑ = 2` (`doorCutsMany_no_family`).

## Why it works

Take `o = 1`, links in `[1, 2]`, and count offline twice.

*Runs with a decision are free at both ends.*  A run is a stretch of pairs between two cuts that are no pairs.  If the robot decides somewhere in it, then it may begin the run on any side, and by giving up the last decision it may end on any side.  This costs nothing, whatever offline does (`doorCutsMany_some`).

*In all other runs the robot follows one best walk.*  Set `Q = 0` in the runs with a decision.  Take the walk that gets the most from the numbers `Q` that are left, where a cut with three links that is passed over all three costs `2`.  The robot takes its sides in the runs without a decision and beside every cut that is no pair (`doorCutsMany_modes`).  So nothing has to fit between neighbouring runs, and the condition of `DoorCutsMixedRow` on cuts with three links is not needed.

*Cuts with three links.*  Let `s` be the sum of the three links.  The best walk may leave at the port and enter at the port that no link joins; then the robot takes the three links one after the other (`doorCutsMany_cross`).  Offline pays at least `2 s - 4` there if it does the same, and at least twice one link if not.  With the charge `2` the robot loses at most `1` in all four cases (`doorCutsMany_odd`).

*Single links.*  Both take the same link, so the robot gains at least `1`.  This pays for one cut with three links.  In the caps a run costs at most `3 · 10^9`, and the gain of a single link pays `5 · 10^9`.  The number of the row is now `A - B + 11/10 N + J` for `J` single links, since a round trip passes each of them twice; against a closed tour a walk gains `3` at each, and `11/10 + 1` are needed.

No computation, search or simulation was used, neither in the proofs nor to find them.
The proofs of `doorCutsMany_some`, `doorCutsMany_run`, `doorCutsMany_tail`, of the prices of a row, and those about names, copies, trees and instances follow the ones of the same names in `EstimatesDoorCutsMixed`.  They are stated again because `DoorCutsMixedRow` contains the condition that is dropped here.

## Status

`DoorCutsManyRow` contains: more than `5 · 10^8` cuts, the frame and the links of a row with links in `[o, 2 (1 + 10^-10) o]`, inner parts with two ports, parts with `DoorCutsAnyCosts` and the bound `9/10 o`, `Q = 0` at both ends, few cuts that are neither pairs nor single links (`rare`), and no more cuts with three links than single links (`paid`).

| Source | Lean | Status |
|---|---|---|
| (none) what a cut costs the robot, where it can go, counts of one cut | `doorCutsManyPay`, `DoorCutsManyWay`, `doorCutsManyMiss`, `doorCutsManyTri`, `doorCutsManyHeavy` | definitions |
| (none) first facts on them | `doorCutsMany_pay_mask`, `doorCutsMany_miss_nonneg`, `doorCutsMany_miss_le`, `doorCutsMany_counts`, `doorCutsMany_rev`, `doorCutsMany_num_three`, `doorCutsMany_pay_le` | PROVED (hypotheses: a link for the first; a cut with three links and links in `[o, 2 (1 + 10^-10) o]` for the sixth; `o > 0`, such links and `DoorCutsManyWay` for the last; none for the others) |
| (none) a plan for a run with a decision | `DoorCutsManyRun` | definition |
| (none) **a run with a decision is free at both ends** | `doorCutsMany_some` | PROVED (hypotheses: `A ≥ 0`, a `DoorCutsAnyChoice` with its last decision) |
| (none) two sorts of runs | `doorCutsMany_run` | PROVED (hypothesis: `A ≥ 0`) |
| (none) sides of a walk offline | `doorCutsMany_way` | PROVED (hypotheses: `DoorTurnsSides` for walks, `i < N`) |
| (none) cuts passed over three links; the plan of a row | `doorCutsManyMisses`, `DoorCutsManyModes` | definitions |
| (none) **every row has a plan for the sides** | `doorCutsMany_modes` | PROVED (hypotheses: `o > 0`, `N > 1`, the first and the last cut are no pairs) |
| (none) over a cut | `doorCutsMany_cross` | PROVED (hypotheses: `DoorTurnsLinks`, parts with `DoorInnerCosts`, a block that contains the row, `i < N`, `DoorCutsManyWay`) |
| (none) the price from a part on | `doorCutsManyTail` | definition |
| (none) the walk step by step | `doorCutsMany_tail_step`, `doorCutsMany_tail` | PROVED (hypotheses: `i < N` for the first; for the second `DoorTurnsLinks`, parts with `DoorInnerCosts`, one port at the end, decisions at pairs only, and `DoorCutsManyWay` where the robot goes) |
| (none) **a cut that is no pair, against a walk and a closed tour** | `doorCutsMany_odd`, `doorCutsMany_even` | PROVED (hypotheses: `ClosedRun`, `DoorEndPortCut`, `o > 0`, `i < N`, links in `[o, 2 (1 + 10^-10) o]`, an odd or an even degree, `DoorCutsManyWay`, no pair; for the first the sides of offline, for the second a cut that offline passes) |
| (none) counts of a row; long rows; a walk and what it keeps; room in the caps | `doorCutsManyOnes`, `doorCutsManyTris`, `doorCutsManyHeavies`, `DoorCutsManyRow`, `DoorCutsManyWalk`, `DoorCutsManyRoom` | definitions |
| (none) facts on the counts | `doorCutsMany_sums`, `doorCutsMany_sums_back`, `doorCutsMany_misses_le` | PROVED (no hypotheses) |
| (none) the walk of a long row | `doorCutsMany_walk`, `DoorCutsManyWalk.back` | PROVED (hypotheses for the first: `N > 5 · 10^8`, `o > 0`, `DoorTurnsLinks`, parts with `DoorInnerCosts` and the bound `9/10 o`, one port at the end, `Q = 0` at both ends, the kinds of the first and the last cut, `rare`, `paid`, `DoorCutsMixedTop` twice; for the second a walk of the row read from the other end) |
| (none) first facts on long rows | `DoorCutsManyRow.pos`, `DoorCutsManyRow.run`, `DoorCutsManyRow.known`, `DoorCutsManyRow.apart`, `DoorCutsManyRow.caps` | PROVED (hypotheses: `DoorCutsManyRow`; `ClosedUse` for the second and the fourth; weights in the intervals for the third and the fifth) |
| (none) **the four pairs of tours** | `DoorCutsManyRow.walk_odd`, `DoorCutsManyRow.walk_even`, `DoorCutsManyRow.round_odd`, `DoorCutsManyRow.round_even` | PROVED (hypotheses: `DoorCutsManyRow`, weights in the intervals, `ClosedUse`, an odd or an even degree; for the first two `DoorCutsManyWay` at each cut, for the others a `DoorEndPortRound`, for the third with few single links; `DoorCutsMixedTop` for the last three) |
| (none) the walks of a long row from both ends | `DoorCutsManyRow.walk`, `DoorCutsManyRow.other` | PROVED (hypotheses: `DoorCutsManyRow`, `DoorCutsMixedTop` twice; for the first also `DoorCutsManyRoom`, the size of the gain, weights in the intervals, `DoorCutsManyWalk`) |
| (none) **a long row is a part** | `DoorCutsManyRow.good` | PROVED (hypotheses: `DoorCutsManyRow`, `H'' ≥ 0`) |
| (none) counts by names; the order | `doorCutsManySolo`, `doorCutsManyThree`, `doorCutsManyRare`, `DoorCutsManyOrder` | definitions |
| (none) a cut with one link is a single link | `doorCutsMany_solo` | PROVED (hypotheses: `MissCut`, two ports on one side at least, a name for one link, links where the kind has them, the kinds beside a part with one port, `DoorCutsMixedNamed`) |
| (none) **the same for the layout of `EstimatesDoorPairs`** | `doorCutsMany_layout` | PROVED (hypotheses: `DoorPairsLayout`, `DoorCutsManyOrder (N - 1) k`, next cut at least `19/10 o`, all parts `DoorCutsAnyGood` with the bound `9/10 o`) |
| (none) the old order is contained | `doorCutsMany_of_mixed` | PROVED (hypothesis: `DoorCutsMixedOrder`) |
| (none) a cut counts at most `2` | `doorCutsMany_rare_le` | PROVED (no hypotheses) |
| (none) **any number of single links and pairs** | `doorCutsMany_ones` | PROVED (hypotheses: `M ≥ 1`, inner cuts `pair` or `one`, the first and the last cut not `three`) |
| (none) **one inner cut of any kind, no condition** | `doorCutsMany_single` | PROVED (hypotheses: `M ≥ 1`, the first cut full or `into`, the last one full or `out`, all inner cuts but `a` pairs) |
| (none) nested rows; trees of boxes | `DoorCutsManyNest`, `DoorCutsManyTree` | definitions |
| (none) **nested rows are parts** | `doorCutsMany_nest` | PROVED (hypothesis: `DoorCutsManyNest`) |
| (none) ports; copies | `DoorCutsManyNest.mem`, `DoorCutsManyNest.copy` | PROVED (hypothesis: `DoorCutsManyNest`; for the second the copy has the same links and intervals) |
| (none) older trees; their nested rows | `DoorCutsManyTree.pairs`, `DoorCutsManyTree.box` | PROVED (hypothesis: `DoorCutsManyTree`; for the first also `H ≤ H₁`) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorCutsMany_tree` | PROVED (hypothesis: `DoorCutsManyTree`, which contains the order, the bounds `9/10 o` and the growth `19/10 o`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsMany_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) **every depth** | `doorCutsMany_all_levels` | PROVED (hypothesis: `DoorPairsPattern DoorCutsManyOrder (ℓ n) (z n)` for all `n`) |
| (none) the kinds of a row with an `into` first cut and three links at `a` | `doorCutsManyKinds` | definition |
| (none) two patterns that are allowed, and were not for more than `5 · 10^8` cuts | `doorCutsMany_kinds`, `doorCutsMany_all_ones` | PROVED (hypotheses: `0 < a < M`; `M ≥ 1`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows with more than `5 · 10^8` cuts in which more than one cut in `2.5 · 10^7` is full, `into` or `out` between parts with two ports, or has three links (counted twice; a full cut at an end counts too).  This is what is left of item (2): one of these kinds at every cut is a case.  The order `DoorCutsMixedOrder` counts a cut with three links once, but counts single links too, and has the condition on neighbouring cuts.
- Rows with more than `5 · 10^8` cuts and more cuts with three links than single links, if they are not in `DoorCutsMixedOrder`: there a cut with three links and a cut that gives the port on the side towards it have only pairs between them.
- Item (3): no family of parts for `DoorInnerCosts` or `DoorCutsAnyCosts` whose row is no part, for growth where one cut is one.
- Item (4): growth below `19/9` (parts with bounds above `9/10 o`, or a next cut below `19/10 o`).  It is not shown that this growth is needed.
- Parts that satisfy `DoorInnerCosts` but not the stronger caps, as parts of these rows.
- Rows of one cut, but for a single link between two nodes.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constants `2 - 1/(1.5 · 10^11)`, `9/10`, `19/10`, `5 · 10^8` and `2.5 · 10^7`, and the loss `o` at a cut with three links, are not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsMany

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

/-! ## A cut where the robot may take three links -/

section Pay

variable {κ : DoorTurnsKind} {o : ℝ} {x : Bool → Bool → ℝ} {a b : Bool}

/-- **What the robot pays at a cut** if it leaves at `a` and enters at `b`: the link, or, if a cut with three links has just this link not, its three links one after the other. -/
noncomputable def doorCutsManyPay (κ : DoorTurnsKind) (x : Bool → Bool → ℝ) (a b : Bool) : ℝ := if κ.mask a b = true then x a b else doorThreesSum a b x

/-- The robot can go from `a` to `b`: over the link, or over the three links. -/
def DoorCutsManyWay (κ : DoorTurnsKind) (a b : Bool) : Prop := κ.mask a b = true ∨ κ = .cut (.three a b)

/-- `1` if the link from `a` to `b` is the one that a cut with three links has not. -/
noncomputable def doorCutsManyMiss (κ : DoorTurnsKind) (a b : Bool) : ℝ := open Classical in if κ = .cut (.three a b) then 1 else 0

/-- `1` for a cut with three links. -/
noncomputable def doorCutsManyTri : DoorTurnsKind → ℝ
  | .cut (.three _ _) => 1
  | _ => 0

/-- The weight of a cut in the count of the rare cuts: a pair and a single link count nothing, a cut with three links `2`, a full cut and a turn `1`. -/
noncomputable def doorCutsManyHeavy : DoorTurnsKind → ℝ
  | .cut .pair => 0
  | .cut (.one _ _) => 0
  | .cut (.three _ _) => 2
  | _ => 1

theorem doorCutsMany_pay_mask (m : κ.mask a b = true) : doorCutsManyPay κ x a b = x a b := ite_eq_left m

theorem doorCutsMany_miss_nonneg (κ : DoorTurnsKind) (a b : Bool) : 0 ≤ doorCutsManyMiss κ a b := by unfold doorCutsManyMiss; split_ifs <;> norm_num

theorem doorCutsMany_miss_le (κ : DoorTurnsKind) (a b : Bool) : doorCutsManyMiss κ a b ≤ doorCutsManyTri κ := by
  unfold doorCutsManyMiss
  split_ifs with h
  · rw [h]; simp [doorCutsManyTri]
  · rcases κ with (_ | _ | _ | _) | _ | _ <;> simp [doorCutsManyTri]

/-- The counts of one cut. -/
theorem doorCutsMany_counts (κ : DoorTurnsKind) : doorCutsMixedNo κ + doorCutsManyTri κ = doorCutsManyHeavy κ + κ.ones ∧ 0 ≤ doorCutsManyTri κ ∧ 2 * doorCutsManyTri κ ≤ doorCutsManyHeavy κ ∧ (0 : ℝ) ≤ κ.ones ∧ (κ.ones : ℝ) ≤ 1 := by
  rcases κ with (_ | _ | _ | _) | _ | _ <;> norm_num [doorCutsMixedNo, doorCutsManyTri, doorCutsManyHeavy, DoorTurnsKind.ones]

/-- The same cut read from the other end. -/
theorem doorCutsMany_rev (κ : DoorTurnsKind) (x : Bool → Bool → ℝ) (a b : Bool) : doorCutsManyPay κ.rev (fun c d => x d c) a b = doorCutsManyPay κ x b a ∧ doorCutsManyMiss κ.rev a b = doorCutsManyMiss κ b a ∧ (DoorCutsManyWay κ.rev a b ↔ DoorCutsManyWay κ b a) ∧
    doorCutsManyTri κ.rev = doorCutsManyTri κ ∧ doorCutsManyHeavy κ.rev = doorCutsManyHeavy κ ∧ κ.rev.ones = κ.ones := by
  have e : κ.rev = .cut (.three a b) ↔ κ = .cut (.three b a) := by
    rcases κ with (_ | _ | _ | _) | _ | _ <;> simp [DoorTurnsKind.rev, DoorCutsKind.rev, and_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold doorCutsManyPay doorThreesSum
    rw [doorTurns_mask_rev]
    split_ifs <;> ring
  · unfold doorCutsManyMiss
    by_cases h : κ = .cut (.three b a)
    · rw [ite_eq_left h, ite_eq_left (e.2 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (e.1 h')]
  · unfold DoorCutsManyWay; rw [doorTurns_mask_rev, e]
  all_goals rcases κ with (_ | _ | _ | _) | _ | _ <;> rfl

theorem doorCutsMany_num_three {u v : Bool} (hk : κ = .cut (.three u v)) (hx : DoorTurnsNum κ o x) : DoorCutsNum (.three u v) o x := by
  subst hk; exact hx

/-- It pays at most `3 o`, and `7 o` at a cut with three links. -/
theorem doorCutsMany_pay_le (o0 : 0 < o) (hx : DoorTurnsNum κ o x) (m : DoorCutsManyWay κ a b) : doorCutsManyPay κ x a b ≤ (3 + 4 * doorCutsManyTri κ) * o := by
  have t := mul_nonneg (doorCutsMany_counts κ).2.1 o0.le
  by_cases h : κ.mask a b = true
  · rw [doorCutsMany_pay_mask h]
    have := (hx a b h).2
    unfold fullCutsBand at this
    linarith
  · have e := m.resolve_left h
    have s := (doorThrees_link_le (doorCutsMany_num_three e hx) (a := a) (b := !b) (by simp [DoorCutsKind.mask])).2
    have := (hx a (!b) (by rw [e]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])).2
    have t1 : doorCutsManyTri κ = 1 := by rw [e]; rfl
    rw [t1, show doorCutsManyPay κ x a b = _ from ite_eq_right h]
    unfold fullCutsBand at this s
    linarith

end Pay

/-! ## One run of pairs, with a decision -/

section Runs

variable {A : ℕ → ℝ} {n : ℕ}

/-- **A plan for a run with a decision**: it begins at `e` and ends at `v`, and loses nothing against offline tours that begin and end on any sides. -/
structure DoorCutsManyRun (A : ℕ → ℝ) (n : ℕ) (e v : Bool) (I : ℕ → Bool) (Z : ℕ → Option Bool) : Prop where
  stop : Z n = some v
  dec : ∀ k, I k = true → k < n ∧ Z k = none
  few : doorCutsMixedCount n I * 1000000 ≤ n
  gain : ∀ (z : ℕ → Bool → ℝ) (X Y : ℕ → Bool), (∀ k < n, ∀ b, 1 ≤ z k b ∧ z k b ≤ 2 + 2 / 10000000000) → DoorCutsMixedPath n I Z e z X →
    doorCutsMixedCount n I / 2 + doorCutsMixedFlips A n X ≤ doorCutsMixedFlips A n Y + ∑ k ∈ Finset.range n, (2 * z k (Y (k + 1)) - z k (X (k + 1))) + n * (2 / 10000000000) ∧
      doorCutsMixedFlips A n X ≤ doorCutsMixedFlips A n Y + n / 50

/-- **A run with a decision is free at both ends**: the robot begins where it has to, and gives up its last decision to end where it has to.  This costs nothing, whatever offline does. -/
theorem doorCutsMany_some (A0 : ∀ k, 0 ≤ A k) {J : ℕ → Bool} {u : ℕ → ℝ} {W : ℝ} (ch : DoorCutsAnyChoice (fun j => A (j - 1)) n J u W) {j : ℕ} (hj : j < n) (hJ : J (j + 1) = true) (last : ∀ k < n, J (k + 1) = true → k ≤ j) (e v : Bool) :
    ∃ I Z, DoorCutsManyRun A n e v I Z ∧ W - 1 ≤ doorCutsMixedCount n I := by
  obtain ⟨I, hI⟩ : ∃ I : ℕ → Bool, ∀ {k}, I k = true ↔ k < n ∧ J (k + 1) = true ∧ k ≠ j := ⟨fun k => decide (k < n) && J (k + 1) && decide (k ≠ j), fun {k} => by simp [and_assoc]⟩
  let Z : ℕ → Option Bool := fun k => if k = n ∨ k = j then some v else none
  have cnt : W = doorCutsMixedCount n I + 1 := by
    have e : doorCutsMixedCount n I = ∑ k ∈ Finset.range n, if I k = true then (1 : ℝ) else 0 := by
      unfold doorCutsMixedCount
      rw [Finset.sum_range_succ, ite_eq_right (by rw [hI]; exact fun h => absurd h.1 (lt_irrefl _)), add_zero]
    have one : ∑ k ∈ Finset.range n, (if k = j then (1 : ℝ) else 0) = 1 := by rw [Finset.sum_ite_eq' _ j, ite_eq_left (Finset.mem_range.2 hj)]
    rw [e, ch.count]
    refine Eq.trans ?_ (congrArg (_ + ·) one)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    by_cases a : J (k + 1) = true
    · by_cases b : k = j
      · rw [ite_eq_left a, ite_eq_left b, ite_eq_right fun h => (hI.1 h).2.2 b, zero_add]
      · rw [ite_eq_left a, ite_eq_left (hI.2 ⟨hk, a, b⟩), ite_eq_right b, add_zero]
    · rw [ite_eq_right a, ite_eq_right fun h => a (hI.1 h).2.1, ite_eq_right fun b => a (by rw [b]; exact hJ), add_zero]
  have few := ch.few
  refine ⟨I, Z, ⟨by simp [Z], fun k h => ?_, by linarith, fun z X Y hz hX => ?_⟩, by linarith⟩
  · obtain ⟨h1, -, h3⟩ := hI.1 h
    exact ⟨h1, ite_eq_right fun c => c.elim h1.ne h3⟩
  · have stay : ∀ k < n, J (k + 1) = false → X (k + 1) = X k := fun k hk h => hX.keep k hk.le (by rw [← Bool.not_eq_true, hI, h]; simp) (ite_eq_right fun c => by
      rcases c with c | c
      · omega
      · rw [c, hJ] at h; cases h)
    have post : ∀ k, j < k → k ≤ n → X k = v := fun k => by
      induction k with
      | zero => exact fun h => absurd h (by omega)
      | succ k ih =>
        intro h1 h2
        by_cases c : k = j
        · exact hX.set k (by omega) v (by simp [Z, c])
        · refine (stay k (by omega) ?_).trans (ih (by omega) (by omega))
          rw [← Bool.not_eq_true]
          exact fun h => by have := last k (by omega) h; omega
    have fine : X (n + 1) = X n := by rw [post n hj le_rfl]; exact hX.set n le_rfl v (by simp [Z])
    have key : ∀ m ≤ n, (∑ k ∈ Finset.range m, if I k = true then (1 : ℝ) else 0) / 2 + (∑ k ∈ Finset.range m, if X k = X (k + 1) then 0 else A k) + (if X m = Y m then u m else 0) ≤
        (∑ k ∈ Finset.range m, if Y k = Y (k + 1) then 0 else A k) + ∑ k ∈ Finset.range m, (2 * z k (Y (k + 1)) - z k (X (k + 1))) + m * (2 / 10000000000) := fun m => by
      induction m with
      | zero => intro _; simp [ch.first]
      | succ m ih =>
        intro hm
        have a := ih (by omega)
        have s := ch.step m (by omega)
        simp only [Nat.add_sub_cancel] at s
        have b := doorCutsMixed_step (a := A m) (u := u m) (v := u (m + 1)) (e := if I m = true then 1 / 2 else 0) (x := X m) (x' := X (m + 1)) (y := Y m) (y' := Y (m + 1)) (z := z m) (A0 m) (hz m (by omega)) (by
          cases hJm : J (m + 1)
          · obtain ⟨s1, s2, s3⟩ := s.no hJm
            exact Or.inl ⟨s1, s2, s3, stay m (by omega) hJm, ite_eq_right fun h => by rw [(hI.1 h).2.1] at hJm; cases hJm⟩
          · obtain ⟨s1, s2, s3⟩ := s.yes hJm
            refine Or.inr ⟨s1, s2, s3, ?_⟩
            by_cases c : I m = true
            · exact Or.inr ⟨ite_eq_left c, hX.look m (by omega) c⟩
            · exact Or.inl (ite_eq_right c))
        simp only [Finset.sum_range_succ]
        push_cast
        have : (if I m = true then (1 : ℝ) else 0) / 2 = if I m = true then 1 / 2 else 0 := by split_ifs <;> norm_num
        linarith
    have a := key n le_rfl
    rw [ch.last, ite_self, add_zero] at a
    have c0 : (if I n = true then (1 : ℝ) else 0) = 0 := ite_eq_right fun h => absurd (hI.1 h).1 (lt_irrefl _)
    have y0 : (0 : ℝ) ≤ if Y n = Y (n + 1) then 0 else A n := by split_ifs; exacts [le_rfl, A0 n]
    have x0 : (if X n = X (n + 1) then 0 else A n) = 0 := ite_eq_left fine.symm
    refine ⟨?_, ?_⟩
    · unfold doorCutsMixedCount doorCutsMixedFlips
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n), Finset.sum_range_succ (n := n), c0, x0]
      linarith
    · have : doorCutsMixedFlips A n X ≤ 20000 * W := by
        unfold doorCutsMixedFlips
        rw [Finset.sum_range_succ, x0, add_zero]
        refine le_trans (Finset.sum_le_sum fun k hk => ?_) ch.small
        have hk := Finset.mem_range.1 hk
        rw [Nat.add_sub_cancel]
        cases h : J (k + 1)
        · rw [ite_eq_left (stay k hk h).symm]; simp
        · rw [ite_eq_left rfl]; split_ifs; exacts [A0 k, le_rfl]
      linarith [doorCutsMixed_flips_nonneg (n := n) A0 Y]

/-- **Two sorts of runs**: the numbers `A` of the run are large in sum, or it has a plan for all sides at its ends.  `i` is one part of the run. -/
theorem doorCutsMany_run (A0 : ∀ k, 0 ≤ A k) (n : ℕ) : ∃ i ≤ n, 200 * ((n : ℝ) + 1) + A i ≤ ∑ k ∈ Finset.range (n + 1), A k + 3000000000 ∨
    ∀ e v, ∃ I Z, DoorCutsManyRun A n e v I Z ∧ 200 * ((n : ℝ) + 1) + A i ≤ ∑ k ∈ Finset.range (n + 1), A k + 5000000000 * doorCutsMixedCount n I + 3000000000 := by
  obtain ⟨J, u, W, ch, hs⟩ := doorCutsAny_choice (a := fun j => A (j - 1)) (fun j => A0 _) n
  simp only [Nat.add_sub_cancel] at hs
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image (Finset.range (n + 1)) A ⟨0, by simp⟩
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have W0 : 0 ≤ W := by rw [ch.count]; exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  have big : 200 * ((n : ℝ) + 1) + A i ≤ ∑ k ∈ Finset.range (n + 1), A k + 2500000000 * W + 300000000 := by
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · obtain rfl : i = 0 := by omega
      simp; linarith
    · have c := Finset.card_nsmul_le_sum (Finset.range (n + 1)) A (A i) fun k hk => least k hk
      rw [Finset.card_range, nsmul_eq_mul] at c
      push_cast at c
      have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
      have := mul_le_mul_of_nonneg_right n1 (A0 i)
      have s := Finset.sum_range_succ A n
      have := A0 n
      linarith
  refine ⟨i, hi, ?_⟩
  by_cases c : ∃ k < n, J (k + 1) = true
  · obtain ⟨j, hj, top⟩ := Finset.exists_max_image ((Finset.range n).filter fun k => J (k + 1) = true) id (by obtain ⟨k, h1, h2⟩ := c; exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩⟩)
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    refine Or.inr fun e v => ?_
    obtain ⟨I, Z, h, h'⟩ := doorCutsMany_some A0 ch (Finset.mem_range.1 j1) j2 (fun k h1 h2 => top k (Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩)) e v
    have c0 : 0 ≤ doorCutsMixedCount n I := Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
    exact ⟨I, Z, h, by linarith⟩
  · push Not at c
    have : W = 0 := by rw [ch.count]; exact Finset.sum_eq_zero fun k hk => ite_eq_right (c k (Finset.mem_range.1 hk))
    rw [this] at big
    exact Or.inl (by linarith)

end Runs

/-! ## The sides of the robot in a whole row -/

section Modes

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {Q : ℕ → ℝ} {o : ℝ} {l r : ℕ → Bool}

/-- A walk offline goes over links, but at a cut with three links it may use all three. -/
theorem doorCutsMany_way (T : DoorTurnsSides N κ true l r) {i : ℕ} (hi : i < N) : DoorCutsManyWay (κ i) (r i) (l (i + 1)) := by
  obtain ⟨t1, t2, t3, t4⟩ := T i hi
  unfold DoorCutsManyWay
  rcases hk : κ i with (⟨a, b⟩ | _ | ⟨u, v⟩ | _) | v | u
  · obtain ⟨e1, e2⟩ := t1 a b hk
    left; rw [e1, e2]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]
  · left; rw [t2 hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]
  · by_cases h : r i = u ∧ l (i + 1) = v
    · right; rw [h.1, h.2]
    · left; rw [not_and_or] at h; simpa [DoorTurnsKind.mask, DoorCutsKind.mask] using h
  · left; rfl
  · left; rw [t3 v hk]; simp [DoorTurnsKind.mask]
  · left; rw [t4 u hk]; simp [DoorTurnsKind.mask]

/-- The number of cuts with three links where the sides `l`, `r` need all three. -/
noncomputable def doorCutsManyMisses (N : ℕ) (κ : ℕ → DoorTurnsKind) (l r : ℕ → Bool) : ℝ := ∑ j ∈ Finset.range N, doorCutsManyMiss (κ j) (r j) (l (j + 1))

/-- **A plan for the sides**, as `DoorCutsMixedModes`, for all rows.  New: the robot may take three links at a cut (`link`), and in `gain` each such cut counts `2 o`, for the robot and for offline. -/
structure DoorCutsManyModes (N : ℕ) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (o : ℝ) (I : ℕ → Bool) (Z : ℕ → Option Bool) (E : ℕ → Bool) (m : ℕ → ℕ) (W : ℝ) : Prop where
  dec : ∀ j < N, I j = true → κ j = .cut .pair ∧ Z j = none
  link : ∀ j < N, κ j ≠ .cut .pair → ∀ v, (Z j = none ∨ Z j = some v) → DoorCutsManyWay (κ j) v (E j)
  mem : ∀ s n, DoorCutsMixedSpan N κ s n → ∃ k ≤ n, m s = s + 1 + k
  pos : 0 ≤ W
  few : W * 1000000 ≤ N
  big : (200 * ((N : ℝ) - 1) - 3000000000 * ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * o + doorCutsMixedLoss N κ Q m ≤ ∑ j ∈ Finset.Ico 1 N, |Q j| + 5000000000 * W * o
  gain : ∀ (y : ℕ → Bool → ℝ) (l r l' r' : ℕ → Bool), (∀ j < N, κ j = .cut .pair → ∀ b, o ≤ y j b ∧ y j b ≤ (2 + 2 / 10000000000) * o) → DoorCutsMixedSides N κ Q o I Z E y 0 l r → DoorTurnsSides N κ true l' r' →
    W / 2 * o + ∑ j ∈ Finset.Ico 1 N, ((if l' j = r' j then 0 else Q j) - (if l j = r j then 0 else Q j) + doorCutsMixedLink κ y r r' j) + 2 * o * (doorCutsManyMisses N κ l r - doorCutsManyMisses N κ l' r') ≤ N * (2 / 10000000000) * o ∧
      ∑ j ∈ Finset.Ico 1 N, ((if l' j = r' j then 0 else Q j) - if l j = r j then 0 else Q j) + 2 * o * (doorCutsManyMisses N κ l r - doorCutsManyMisses N κ l' r') ≤ N / 50 * o

/-- **Every row has such a plan.**  In the runs without a decision the robot follows sides `L`, `K` that are best for all these runs together, where a cut with three links that needs all three costs `2 o`.  The runs with a decision fit to any sides at their ends. -/
theorem doorCutsMany_modes (o0 : 0 < o) (np0 : κ 0 ≠ .cut .pair) (npN : κ (N - 1) ≠ .cut .pair) (N0 : 1 < N) : ∃ I Z E m W, DoorCutsManyModes N κ Q o I Z E m W := by
  classical
  let G := doorCutsAnyBest Q
  have data : ∀ s, ∃ (d : Bool) (i : ℕ), ∀ n, DoorCutsMixedSpan N κ s n → i ≤ n ∧ (d = false → 200 * ((n : ℝ) + 1) + |Q (s + 1 + i)| / o ≤ ∑ k ∈ Finset.range (n + 1), |Q (s + 1 + k)| / o + 3000000000) ∧
      (d = true → ∀ e v, ∃ I Z, DoorCutsManyRun (fun k => |Q (s + 1 + k)| / o) n e v I Z ∧ 200 * ((n : ℝ) + 1) + |Q (s + 1 + i)| / o ≤ ∑ k ∈ Finset.range (n + 1), |Q (s + 1 + k)| / o + 5000000000 * doorCutsMixedCount n I + 3000000000) := fun s => by
    by_cases h : ∃ n, DoorCutsMixedSpan N κ s n
    · obtain ⟨n, h⟩ := h
      obtain ⟨i, hi, c | c⟩ := doorCutsMany_run (A := fun k => |Q (s + 1 + k)| / o) (fun k => div_nonneg (abs_nonneg _) o0.le) n
      · exact ⟨false, i, fun n' h' => by obtain rfl := h.unique h'; exact ⟨hi, fun _ => c, fun e => by cases e⟩⟩
      · exact ⟨true, i, fun n' h' => by obtain rfl := h.unique h'; exact ⟨hi, fun e => (by cases e), fun _ => c⟩⟩
    · exact ⟨false, 0, fun n h' => absurd ⟨n, h'⟩ h⟩
  choose d i R using data
  -- the best sides for the runs without a decision
  let Q' : ℕ → ℝ := fun j => if d (doorCutsMixedPrev κ j) = true then 0 else Q j
  obtain ⟨L, K, T₀, best⟩ := doorTurns_best N κ true (fun l r => ∑ j ∈ Finset.Ico 1 N, (if l j = r j then 0 else Q' j) - 2 * o * doorCutsManyMisses N κ l r) fun l r l' r' h => by
    unfold doorCutsManyMisses
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by have := Finset.mem_Ico.1 hj; rw [(h j (by omega)).1, (h j (by omega)).2]
    · congr 1
      exact Finset.sum_congr rfl fun j hj => by have := Finset.mem_range.1 hj; rw [(h j (by omega)).2, (h (j + 1) (by omega)).1]
  have plan : ∀ s, ∃ (I : ℕ → Bool) (Z : ℕ → Option Bool), ∀ n, DoorCutsMixedSpan N κ s n → d s = true → DoorCutsManyRun (fun k => |Q (s + 1 + k)| / o) n (L (s + 1) ^^ G (s + 1)) (K (s + 1 + n) ^^ G (s + 1 + n + 1)) I Z ∧
      200 * ((n : ℝ) + 1) + |Q (s + 1 + i s)| / o ≤ ∑ k ∈ Finset.range (n + 1), |Q (s + 1 + k)| / o + 5000000000 * doorCutsMixedCount n I + 3000000000 := fun s => by
    by_cases h : ∃ n, DoorCutsMixedSpan N κ s n ∧ d s = true
    · obtain ⟨n, h, hd⟩ := h
      obtain ⟨I, Z, a⟩ := (R s n h).2.2 hd (L (s + 1) ^^ G (s + 1)) (K (s + 1 + n) ^^ G (s + 1 + n + 1))
      exact ⟨I, Z, fun n' h' _ => by obtain rfl := h.unique h'; exact a⟩
    · exact ⟨fun _ => false, fun _ => none, fun n h' hd => absurd ⟨n, h', hd⟩ h⟩
  choose I Z P using plan
  let I' : ℕ → Bool := fun j => decide (0 < j) && (d (doorCutsMixedPrev κ j) && I (doorCutsMixedPrev κ j) (j - (doorCutsMixedPrev κ j + 1)))
  let Z' : ℕ → Option Bool := fun j => if j = 0 ∨ d (doorCutsMixedPrev κ j) = false then some (K j) else (Z (doorCutsMixedPrev κ j) (j - (doorCutsMixedPrev κ j + 1))).map (· ^^ G (j + 1))
  have hI : ∀ {s n}, DoorCutsMixedSpan N κ s n → ∀ k ≤ n, I' (s + 1 + k) = (d s && I s k) := fun {s n} h k hk => by
    simp only [I', h.prev hk, Nat.add_sub_cancel_left, show 0 < s + 1 + k by omega, decide_true, Bool.true_and]
  have hZ : ∀ {s n}, DoorCutsMixedSpan N κ s n → d s = true → ∀ k ≤ n, Z' (s + 1 + k) = (Z s k).map (· ^^ G (s + 1 + k + 1)) := fun {s n} h hd k hk => by
    simp only [Z', h.prev hk, Nat.add_sub_cancel_left, show s + 1 + k ≠ 0 by omega, hd, Bool.true_eq_false, or_self, ite_false]
  have hZ0 : ∀ {s n}, DoorCutsMixedSpan N κ s n → d s = false → ∀ k ≤ n, Z' (s + 1 + k) = some (K (s + 1 + k)) := fun {s n} h hd k hk => by
    simp only [Z', h.prev hk, hd, or_true, ite_true]
  have hQ : ∀ {s n}, DoorCutsMixedSpan N κ s n → ∀ k ≤ n, Q' (s + 1 + k) = if d s = true then 0 else Q (s + 1 + k) := fun {s n} h k hk => by
    simp only [Q', h.prev hk]
  have ex : ∀ s < N - 1, κ s ≠ .cut .pair → ∃ n, DoorCutsMixedSpan N κ s n := fun s hs h2 => by
    have ex : ∃ n, κ (s + 1 + n) ≠ .cut .pair := ⟨N - 1 - (s + 1), by rwa [show s + 1 + (N - 1 - (s + 1)) = N - 1 by omega]⟩
    have low : Nat.find ex ≤ N - 1 - (s + 1) := Nat.find_min' ex (by rwa [show s + 1 + (N - 1 - (s + 1)) = N - 1 by omega])
    exact ⟨Nat.find ex, by omega, h2, Nat.find_spec ex, fun k hk => by have := Nat.find_min ex hk; simpa using this⟩
  have within : ∀ j, 0 < j → j < N → ∃ s n k, DoorCutsMixedSpan N κ s n ∧ k ≤ n ∧ j = s + 1 + k := fun j j0 jN => by
    have h1 : κ (doorCutsMixedPrev κ j) ≠ .cut .pair := Nat.findGreatest_spec (P := fun s => κ s ≠ .cut .pair) (Nat.zero_le _) np0
    have h2 : doorCutsMixedPrev κ j ≤ j - 1 := Nat.findGreatest_le _
    obtain ⟨n, hn⟩ := ex _ (by omega) h1
    refine ⟨_, n, j - (doorCutsMixedPrev κ j + 1), hn, ?_, by omega⟩
    by_contra c
    exact Nat.findGreatest_is_greatest (P := fun s => κ s ≠ .cut .pair) (n := j - 1) (k := doorCutsMixedPrev κ j + 1 + n) (by unfold doorCutsMixedPrev; omega) (by omega) hn.aft
  -- before a cut that is no pair the robot goes to the side of the best walk
  have out : ∀ j < N, κ j ≠ .cut .pair → Z' j = some (K j) := fun j hj np => by
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · simp [Z']
    · obtain ⟨s, n, k, hn, hk, rfl⟩ := within j j0 hj
      obtain rfl : k = n := by
        by_contra c
        exact np (hn.pair k (by omega))
      cases hd : d s
      · exact hZ0 hn hd k le_rfl
      · rw [hZ hn hd k le_rfl, (P s k hn hd).1.stop]
        simp only [Option.map_some, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  -- the number of decisions in a run and in the row
  let ι : ℕ → ℝ := fun j => if I' j = true then 1 else 0
  have cnt : ∀ {s n}, DoorCutsMixedSpan N κ s n → d s = true → doorCutsMixedCount n (I s) = ∑ k ∈ Finset.range (n + 1), ι (s + 1 + k) := fun {s n} h hd => Finset.sum_congr rfl fun k hk => by
    simp only [ι, hI h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), hd, Bool.true_and]
  have cnt0 : ∀ {s n}, DoorCutsMixedSpan N κ s n → d s = false → ∀ k ≤ n, ι (s + 1 + k) = 0 := fun {s n} h hd k hk => by
    simp [ι, hI h k hk, hd]
  have ι0 : ∀ j, 0 ≤ ι j := fun j => by simp only [ι]; split_ifs <;> norm_num
  have card : ∑ _j ∈ Finset.Ico 1 N, (1 : ℝ) = N - 1 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
  have no_le : ∑ j ∈ Finset.Ico 1 N, doorCutsMixedNo (κ j) ≤ ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j) := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j _ _ => doorCutsMixed_no_nonneg _
  refine ⟨I', Z', fun j => L (j + 1), fun s => s + 1 + i s, ∑ j ∈ Finset.Ico 1 N, ι j, ⟨fun j hj h => ?_, fun j hj np v hv => ?_, fun s n h => ⟨i s, (R s n h).1, rfl⟩, Finset.sum_nonneg fun j _ => ι0 j, ?_, ?_, fun y l r l' r' hy S T => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos j with rfl | j0
    · simp [I'] at h
    · obtain ⟨s, n, k, hn, hk, rfl⟩ := within j j0 hj
      rw [hI hn k hk, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := (P s n hn h.1).1.dec k h.2
      exact ⟨hn.pair k h1, by rw [hZ hn h.1 k hk, h2]; rfl⟩
  · rw [out j hj np] at hv
    obtain rfl : K j = v := by simpa using hv
    exact doorCutsMany_way T₀ hj
  · have := doorCutsMixed_sum (κ := κ) np0 npN (by omega) (f := fun j => ι j * 1000000 - 1) fun s n h => by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      cases hd : d s
      · rw [Finset.sum_eq_zero fun k hk => cnt0 h hd k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        linarith
      · have a := (P s n h hd).1.few
        rw [cnt h hd] at a
        linarith
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, card] at this
    linarith
  · have := doorCutsMixed_sum (κ := κ) np0 npN (by omega) (f := fun j => 200 * o * 1 + (if j = doorCutsMixedPrev κ j + 1 + i (doorCutsMixedPrev κ j) then |Q j| else 0) - |Q j| - 5000000000 * o * ι j - 3000000000 * o * doorCutsMixedNo (κ j)) fun s n h => by
      have a : 200 * ((n : ℝ) + 1) + |Q (s + 1 + i s)| / o ≤ ∑ k ∈ Finset.range (n + 1), |Q (s + 1 + k)| / o + 5000000000 * ∑ k ∈ Finset.range (n + 1), ι (s + 1 + k) + 3000000000 := by
        cases hd : d s
        · have := (R s n h).2.1 hd
          rw [Finset.sum_eq_zero fun k hk => cnt0 h hd k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
          linarith
        · have := (P s n h hd).2
          rwa [cnt h hd] at this
      have a := mul_le_mul_of_nonneg_right a o0.le
      rw [add_mul, add_mul, add_mul, Finset.sum_mul, div_mul_cancel₀ _ o0.ne', Finset.sum_congr rfl fun k _ => div_mul_cancel₀ |Q (s + 1 + k)| o0.ne'] at a
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h.no]
      have b : ∑ k ∈ Finset.range (n + 1), (if s + 1 + k = doorCutsMixedPrev κ (s + 1 + k) + 1 + i (doorCutsMixedPrev κ (s + 1 + k)) then |Q (s + 1 + k)| else 0) = |Q (s + 1 + i s)| := by
        have im := (R s n h).1
        rw [Finset.sum_eq_single_of_mem (i s) (Finset.mem_range.2 (by omega)) fun k hk hn => ite_eq_right ?_]
        · rw [h.prev im, ite_eq_left rfl]
        · rw [h.prev (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]; omega
      rw [b, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      linarith
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, card] at this
    have b := mul_le_mul_of_nonneg_right no_le o0.le
    unfold doorCutsMixedLoss
    linarith
  · -- in a run without a decision the robot has the best sides
    have same : ∀ {s n}, DoorCutsMixedSpan N κ s n → d s = false → ∀ k ≤ n, l (s + 1 + k) = L (s + 1 + k) ∧ r (s + 1 + k) = K (s + 1 + k) := fun {s n} h hd k hk => by
      have lt := h.lt
      have hr : ∀ k ≤ n, r (s + 1 + k) = K (s + 1 + k) := fun k hk => S.set _ (Nat.zero_le _) (by omega) _ (hZ0 h hd k hk)
      refine ⟨?_, hr k hk⟩
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · exact S.enter s (Nat.zero_le _) (by omega) h.fore
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hp := h.pair k (by omega)
        rw [show s + 1 + (k + 1) = s + 1 + k + 1 by omega, S.pair _ (Nat.zero_le _) (by omega) hp, hr k (by omega)]
        exact ((doorCutsMixed_sides T₀ (by omega)).1 hp).symm
    -- the runs one by one
    have one : ∀ s n, DoorCutsMixedSpan N κ s n → ∑ k ∈ Finset.range (n + 1), (ι (s + 1 + k) / 2 * o + ((if l' (s + 1 + k) = r' (s + 1 + k) then 0 else Q (s + 1 + k)) - (if l (s + 1 + k) = r (s + 1 + k) then 0 else Q (s + 1 + k)) + doorCutsMixedLink κ y r r' (s + 1 + k)) -
          ((if l' (s + 1 + k) = r' (s + 1 + k) then 0 else Q' (s + 1 + k)) - if L (s + 1 + k) = K (s + 1 + k) then 0 else Q' (s + 1 + k)) - 2 / 10000000000 * o * 1) ≤ 0 ∧
        ∑ k ∈ Finset.range (n + 1), (((if l' (s + 1 + k) = r' (s + 1 + k) then 0 else Q (s + 1 + k)) - if l (s + 1 + k) = r (s + 1 + k) then 0 else Q (s + 1 + k)) -
          ((if l' (s + 1 + k) = r' (s + 1 + k) then 0 else Q' (s + 1 + k)) - if L (s + 1 + k) = K (s + 1 + k) then 0 else Q' (s + 1 + k)) - 1 / 50 * o * 1) ≤ 0 := fun s n h => by
      have lt := h.lt
      cases hd : d s
      · constructor <;> refine Finset.sum_nonpos fun k hk => ?_ <;> have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk) <;> obtain ⟨e1, e2⟩ := same h hd k hk <;> have q : Q' (s + 1 + k) = Q (s + 1 + k) := (hQ h k hk).trans (by simp [hd]) <;> rw [q, e1, e2]
        · rw [cnt0 h hd k hk]
          have : doorCutsMixedLink κ y r r' (s + 1 + k) ≤ 2 / 10000000000 * o := by
            unfold doorCutsMixedLink
            split_ifs with e
            · have a := (hy _ (by omega) e (r (s + 1 + k))).2
              have b := (hy _ (by omega) e (r' (s + 1 + k))).1
              linarith
            · positivity
          linarith
        · linarith
      · have q : ∀ k ∈ Finset.range (n + 1), Q' (s + 1 + k) = 0 := fun k hk => by rw [hQ h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), ite_eq_left hd]
        have ch : ∀ k < n, l (s + 1 + k + 1) = r (s + 1 + k) := fun k hk => S.pair _ (Nat.zero_le _) (by omega) (h.pair k hk)
        have ch' : ∀ k < n, l' (s + 1 + k + 1) = r' (s + 1 + k) := fun k hk => (doorCutsMixed_sides T (by omega)).1 (h.pair k hk)
        have back : ∀ {k b}, k ≤ n → (doorCutsMixedRel Q l r s n (k + 1) = b ↔ r (s + 1 + k) = (b ^^ G (s + 1 + k + 1))) := fun {k b} hk => by
          rw [doorCutsMixed_rel_succ ch hk]
          cases r (s + 1 + k) <;> cases b <;> simp [G]
        have rel : ∀ {k}, k ≤ n → (doorCutsMixedRel Q l r s n (k + 1) ^^ G (s + 1 + k + 1)) = r (s + 1 + k) := fun {k} hk => ((back hk).1 rfl).symm
        have rel' : ∀ {k}, k ≤ n → (doorCutsMixedRel Q l' r' s n (k + 1) ^^ G (s + 1 + k + 1)) = r' (s + 1 + k) := fun {k} hk => by
          rw [doorCutsMixed_rel_succ ch' hk, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        obtain ⟨a, b⟩ := (P s n h hd).1.gain (fun k b => y (s + 1 + k) (b ^^ G (s + 1 + k + 1)) / o) (doorCutsMixedRel Q l r s n) (doorCutsMixedRel Q l' r' s n) (fun k hk b => by
            have := hy (s + 1 + k) (by omega) (h.pair k hk) (b ^^ G (s + 1 + k + 1))
            exact ⟨by rw [le_div_iff₀ o0]; linarith, by rw [div_le_iff₀ o0]; linarith⟩)
          ⟨by
            have : l (s + 1) = L (s + 1) := S.enter s (Nat.zero_le _) (by omega) h.fore
            unfold doorCutsMixedRel
            rw [ite_eq_left (Nat.zero_le _), add_zero, this],
          fun k hk h1 h2 => ((doorCutsMixed_rel_iff ch hk).2 (S.keep _ (Nat.zero_le _) (by omega) (by rw [hI h k hk, h1, Bool.and_false]) (by rw [hZ h hd k hk, h2]; rfl))).symm,
          fun k hk v h1 => (back hk).2 (S.set _ (Nat.zero_le _) (by omega) _ (by rw [hZ h hd k hk, h1]; rfl)),
          fun k hk h1 => by
            have := S.look (s + 1 + k) (Nat.zero_le _) (by omega) (by rw [hI h k hk, h1, hd]; rfl)
            simp only [Bool.not_xor, rel hk]
            rcases this with t | t
            · exact Or.inl (by rw [div_le_iff₀ o0]; exact t)
            · exact Or.inr (by rw [le_div_iff₀ o0]; exact t)⟩
        have flips : ∀ {l r : ℕ → Bool}, (∀ k < n, l (s + 1 + k + 1) = r (s + 1 + k)) → doorCutsMixedFlips (fun k => |Q (s + 1 + k)| / o) n (doorCutsMixedRel Q l r s n) * o = ∑ k ∈ Finset.range (n + 1), max (Q (s + 1 + k)) 0 - ∑ k ∈ Finset.range (n + 1), if l (s + 1 + k) = r (s + 1 + k) then 0 else Q (s + 1 + k) := fun {l r} ch => by
          unfold doorCutsMixedFlips
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [doorCutsMixed_rel_aim ch (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
          split_ifs
          · ring
          · rw [div_mul_cancel₀ _ o0.ne']; ring
        have links : (∑ k ∈ Finset.range n, (2 * (y (s + 1 + k) (doorCutsMixedRel Q l' r' s n (k + 1) ^^ G (s + 1 + k + 1)) / o) - y (s + 1 + k) (doorCutsMixedRel Q l r s n (k + 1) ^^ G (s + 1 + k + 1)) / o)) * o = -∑ k ∈ Finset.range (n + 1), doorCutsMixedLink κ y r r' (s + 1 + k) := by
          rw [Finset.sum_range_succ, show doorCutsMixedLink κ y r r' (s + 1 + n) = 0 from ite_eq_right h.aft, add_zero, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk := Finset.mem_range.1 hk
          rw [rel hk.le, rel' hk.le, show doorCutsMixedLink κ y r r' (s + 1 + k) = _ from ite_eq_left (h.pair k hk)]
          field_simp
          ring
        have a := mul_le_mul_of_nonneg_right a o0.le
        have b := mul_le_mul_of_nonneg_right b o0.le
        rw [add_mul, add_mul, add_mul, flips ch, flips ch', links, cnt h hd] at a
        rw [add_mul, flips ch, flips ch'] at b
        have e : ∑ k ∈ Finset.range (n + 1), ι (s + 1 + k) / 2 * o = (∑ k ∈ Finset.range (n + 1), ι (s + 1 + k)) / 2 * o := by rw [Finset.sum_div, Finset.sum_mul]
        have z : ∑ k ∈ Finset.range (n + 1), (if l' (s + 1 + k) = r' (s + 1 + k) then 0 else Q' (s + 1 + k)) = 0 ∧ ∑ k ∈ Finset.range (n + 1), (if L (s + 1 + k) = K (s + 1 + k) then 0 else Q' (s + 1 + k)) = 0 := by
          constructor <;> refine Finset.sum_eq_zero fun k hk => ?_ <;> rw [q k hk, ite_self]
        constructor
        · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, e, z.1, z.2]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          linarith
        · simp only [Finset.sum_sub_distrib, z.1, z.2]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          linarith
    have a := doorCutsMixed_sum (κ := κ) np0 npN (by omega) (f := fun j => ι j / 2 * o + ((if l' j = r' j then 0 else Q j) - (if l j = r j then 0 else Q j) + doorCutsMixedLink κ y r r' j) - ((if l' j = r' j then 0 else Q' j) - if L j = K j then 0 else Q' j) - 2 / 10000000000 * o * 1) fun s n h => (one s n h).1
    have b := doorCutsMixed_sum (κ := κ) np0 npN (by omega) (f := fun j => ((if l' j = r' j then 0 else Q j) - if l j = r j then 0 else Q j) - ((if l' j = r' j then 0 else Q' j) - if L j = K j then 0 else Q' j) - 1 / 50 * o * 1) fun s n h => (one s n h).2
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, card, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib (f := fun j => if l' j = r' j then 0 else Q' j)] at a
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, card, Finset.sum_sub_distrib (f := fun j => if l' j = r' j then 0 else Q' j)] at b
    have c := best l' r' T
    have m : doorCutsManyMisses N κ l r = doorCutsManyMisses N κ L K := Finset.sum_congr rfl fun j hj => by
      have hj := Finset.mem_range.1 hj
      by_cases h : κ j = .cut .pair
      · simp [doorCutsManyMiss, h]
      · rw [S.set j (Nat.zero_le _) hj _ (out j hj h), S.enter j (Nat.zero_le _) hj h]
    rw [m]
    constructor <;> linarith

end Modes
/-! ## The robot's walk -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ}

/-- **Over a cut**, by the link or by the three links. -/
theorem doorCutsMany_cross (K : DoorTurnsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) {B : Finset V} (hB : growthNodes N S ⊆ B) {i : ℕ} (hi' : i < N) {a b : Bool} (m : DoorCutsManyWay (κ i) a b) :
    GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) ∅ fun w => doorCutsManyPay (κ i) (doorCutsX p q i w) a b := by
  have link : ∀ a b, (κ i).mask a b = true → BranchLink G B (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) := fun a b h => doorInner_branch P hB hi' (K.adj i hi' _ _ h)
  by_cases h : (κ i).mask a b = true
  · exact (oneSidedNest_cross (link a b h)).mono (fun _ h => h) (Finset.empty_subset _) fun w _ => by rw [doorCutsMany_pay_mask h]; exact le_rfl
  · have e := m.resolve_left h
    have l1 := link a (!b) (by rw [e]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])
    have l2 := link (!a) (!b) (by rw [e]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])
    have l3 := link (!a) b (by rw [e]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])
    refine oneSidedNest_then (oneSidedNest_then (oneSidedNest_cross l1) (oneSidedNest_cross l2.symm) (U := ∅) (fun _ h => absurd h (Finset.notMem_empty _)) fun _ _ => le_rfl) (oneSidedNest_cross l3) (fun _ h => absurd h (Finset.notMem_empty _)) fun w _ => ?_
    rw [show doorCutsManyPay (κ i) (doorCutsX p q i w) a b = _ from ite_eq_right h, Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) !b)]
    unfold doorThreesSum doorCutsX
    linarith

/-- The price of the walk with the sides `l`, `r` from part `i` on. -/
noncomputable def doorCutsManyTail (N : ℕ) (p q : ℕ → V) (κ : ℕ → DoorTurnsKind) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (i : ℕ) (l r : ℕ → Bool) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.Ico i N, doorCutsManyPay (κ j) (doorCutsX p q j w) (r j) (l (j + 1))

omit [DecidableEq V] in
/-- The price from part `i` on, step by step. -/
theorem doorCutsMany_tail_step {i : ℕ} (hi' : i < N) (b b' : Bool) (l r : ℕ → Bool) (w : Sym2 V → ℝ) :
    doorCutsManyTail N p q κ F R i (fun j => if j = i then b else l j) (fun j => if j = i then b' else r j) w = (if b = b' then R i w else F i w) + doorCutsManyPay (κ i) (doorCutsX p q i w) b' (l (i + 1)) + doorCutsManyTail N p q κ F R (i + 1) l r w := by
  unfold doorCutsManyTail
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < N + 1), Finset.sum_eq_sum_Ico_succ_bot hi']
  have a : ∀ (f : ℕ → Bool) (c : Bool) j, i + 1 ≤ j → (if j = i then c else f j) = f j := fun f c j hj => ite_eq_right (by omega)
  have s1 : ∑ j ∈ Finset.Ico (i + 1) (N + 1), doorInnerMode F R (fun j => if j = i then b else l j) (fun j => if j = i then b' else r j) j w = ∑ j ∈ Finset.Ico (i + 1) (N + 1), doorInnerMode F R l r j w :=
    Finset.sum_congr rfl fun j hj => by have := (Finset.mem_Ico.1 hj).1; simp only [doorInnerMode, a l b j this, a r b' j this]
  have s2 : ∑ j ∈ Finset.Ico (i + 1) N, doorCutsManyPay (κ j) (doorCutsX p q j w) (if j = i then b' else r j) (if j + 1 = i then b else l (j + 1)) = ∑ j ∈ Finset.Ico (i + 1) N, doorCutsManyPay (κ j) (doorCutsX p q j w) (r j) (l (j + 1)) :=
    Finset.sum_congr rfl fun j hj => by have := (Finset.mem_Ico.1 hj).1; rw [a r b' j this, a l b (j + 1) (by omega)]
  rw [s1, s2]
  simp only [doorInnerMode, ite_true, a l b (i + 1) le_rfl]
  ring

/-- **The walk from part `i` on**, for a plan of the sides, as `doorCutsMixed_tail`; the robot may take three links at a cut. -/
theorem doorCutsMany_tail (K : DoorTurnsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hN : p N = q N) {I : ℕ → Bool} {Z : ℕ → Option Bool} {E : ℕ → Bool} (dec : ∀ j < N, I j = true → κ j = .cut .pair ∧ Z j = none)
    (link : ∀ j < N, κ j ≠ .cut .pair → ∀ v, (Z j = none ∨ Z j = some v) → DoorCutsManyWay (κ j) v (E j)) : ∀ n i, i + n = N → ∀ b, ∃ C : (Sym2 V → ℝ) → ℝ,
    (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) b) (p N) (doorInnerTail N S i) C) ∧
      ∀ w, ∃ l r : ℕ → Bool, l i = b ∧ DoorCutsMixedSides N κ Q o I Z E (fun j c => doorCutsX p q j w c c) i l r ∧ C w = doorCutsManyTail N p q κ F R i l r w ∧ ∀ j, i ≤ j → j < N → DoorCutsManyWay (κ j) (r j) (l (j + 1))
  | 0, i, hi', b => by
    obtain rfl : i = N := hi'
    refine ⟨R i, fun B hB => ?_, fun w => ⟨fun _ => b, fun _ => b, rfl, ⟨fun j h1 h2 => by omega, fun j h1 h2 => by omega, fun j h1 h2 => by omega, fun j h1 h2 => by omega, fun j h1 h2 => by omega⟩, by simp [doorCutsManyTail, doorInnerMode], fun j h1 h2 => by omega⟩⟩
    have h := (P i le_rfl).go ((growth_sub le_rfl S).trans hB) b b
    rw [doorInner_tail_last]
    rw [← hN, doorInner_port_self] at *
    exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp
  | n + 1, i, hi', b => by
    have hi'' : i < N := by omega
    choose C c1 c2 using doorCutsMany_tail K P hN dec link n (i + 1) (by omega)
    have go : ∀ B, growthNodes N S ⊆ B → ∀ b' b'', DoorCutsManyWay (κ i) b' b'' → GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) b) (p N) (doorInnerTail N S i) fun w => (if b = b' then R i w else F i w) + doorCutsManyPay (κ i) (doorCutsX p q i w) b' b'' + C b'' w := fun B hB b' b'' m => by
      have h := (P i hi''.le).go ((growth_sub hi''.le S).trans hB) b b'
      exact oneSidedNest_then (oneSidedNest_then h (doorCutsMany_cross K P hB hi'' m) (U := S i) (C := fun w => (if b = b' then R i w else F i w) + doorCutsManyPay (κ i) (doorCutsX p q i w) b' b'') (fun _ h => Or.inl h) fun _ _ => le_rfl) (c1 b'' B hB) (fun _ h => doorInner_tail_step h) fun w _ => le_rfl
    -- one step before the sides from part `i + 1` on
    have old : ∀ w b' b'', DoorCutsManyWay (κ i) b' b'' → (I i = false → Z i = none → (b = b' ↔ ¬ 0 < Q i)) → (∀ v, Z i = some v → b' = v) → (I i = true → doorCutsX p q i w b' b' ≤ 3 / 2 * o ∨ 3 / 2 * o ≤ doorCutsX p q i w (!b') !b') →
        (κ i = .cut .pair → b'' = b') → (κ i ≠ .cut .pair → b'' = E i) →
        ∃ l r : ℕ → Bool, l i = b ∧ DoorCutsMixedSides N κ Q o I Z E (fun j c => doorCutsX p q j w c c) i l r ∧ (if b = b' then R i w else F i w) + doorCutsManyPay (κ i) (doorCutsX p q i w) b' b'' + C b'' w = doorCutsManyTail N p q κ F R i l r w ∧ ∀ j, i ≤ j → j < N → DoorCutsManyWay (κ j) (r j) (l (j + 1)) := fun w b' b'' m h1 h2 h3 h4 h5 => by
      obtain ⟨l, r, r1, r2, r3, r4⟩ := c2 b'' w
      have up : ∀ (f : ℕ → Bool) (c : Bool) j, i + 1 ≤ j → (if j = i then c else f j) = f j := fun f c j hj => ite_eq_right (by omega)
      refine ⟨fun j => if j = i then b else l j, fun j => if j = i then b' else r j, ite_eq_left rfl, ⟨fun j a1 a2 => ?_, fun j a1 a2 => ?_, fun j a1 a2 => ?_, fun j a1 a2 => ?_, fun j a1 a2 => ?_⟩, by rw [doorCutsMany_tail_step hi'' b b' l r w, r1, r3], fun j a1 a2 => ?_⟩ <;> beta_reduce <;> rcases a1.eq_or_lt with rfl | a1
      · simp only [ite_true]; exact h1
      · rw [up l b j a1, up r b' j a1]; exact r2.keep j a1 a2
      · simp only [ite_true]; exact h2
      · rw [up r b' j a1]; exact r2.set j a1 a2
      · simp only [ite_true]; exact h3
      · rw [up r b' j a1]; exact r2.look j a1 a2
      · rw [up l b (i + 1) le_rfl, r1]; simp only [ite_true]; exact h4
      · rw [up l b (j + 1) (by omega), up r b' j a1]; exact r2.pair j a1 a2
      · rw [up l b (i + 1) le_rfl, r1]; exact h5
      · rw [up l b (j + 1) (by omega)]; exact r2.enter j a1 a2
      · rw [up l b (i + 1) le_rfl, r1]; simp only [ite_true]; exact m
      · rw [up l b (j + 1) (by omega), up r b' j a1]; exact r4 j a1 a2
    cases hI : I i
    · -- no decision
      obtain ⟨b', h1, h2⟩ : ∃ b', (Z i = none → (b = b' ↔ ¬ 0 < Q i)) ∧ ∀ v, Z i = some v → b' = v := by
        rcases hZ : Z i with _ | v
        · exact ⟨b ^^ decide (0 < Q i), fun _ => by by_cases h : 0 < Q i <;> cases b <;> simp [h], fun v h => by cases h⟩
        · exact ⟨v, fun h => by simp at h, fun v' h => by simpa using h⟩
      obtain ⟨b'', m, h4, h5⟩ : ∃ b'', DoorCutsManyWay (κ i) b' b'' ∧ (κ i = .cut .pair → b'' = b') ∧ (κ i ≠ .cut .pair → b'' = E i) := by
        by_cases hk : κ i = .cut .pair
        · exact ⟨b', Or.inl (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]), fun _ => rfl, fun h => absurd hk h⟩
        · refine ⟨E i, link i hi'' hk b' ?_, fun h => absurd h hk, fun _ => rfl⟩
          rcases hZ : Z i with _ | v
          exacts [Or.inl rfl, Or.inr (by rw [h2 v hZ])]
      exact ⟨_, fun B hB => go B hB b' b'' m, fun w => old w b' b'' m (fun _ => h1) h2 (fun h => by rw [hI] at h; cases h) h4 h5⟩
    · obtain ⟨hk, hZ⟩ := dec i hi'' hI
      have m : ∀ c, DoorCutsManyWay (κ i) c c := fun c => Or.inl (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])
      have old' : ∀ w c, (doorCutsX p q i w c c ≤ 3 / 2 * o ∨ 3 / 2 * o ≤ doorCutsX p q i w (!c) !c) → _ := fun w c h => old w c c (m c) (fun h => by rw [hI] at h; cases h) (fun v h => by rw [hZ] at h; cases h) (fun _ => h) (fun _ => rfl) fun h => absurd hk h
      refine ⟨fun w => if doorCutsX p q i w b b ≤ 3 / 2 * o then (if b = b then R i w else F i w) + doorCutsManyPay (κ i) (doorCutsX p q i w) b b + C b w else (if b = !b then R i w else F i w) + doorCutsManyPay (κ i) (doorCutsX p q i w) (!b) (!b) + C (!b) w, fun B hB => ?_, fun w => ?_⟩
      · refine growth_look (hB (growth_sub hi''.le S ((P i hi''.le).port b))) fun ν => ?_
        have at_ : ∀ w : Sym2 V → ℝ, (∀ e, doorInnerPort (p i) (q i) b ∈ e → w e = ν e) → doorCutsX p q i w b b = doorCutsX p q i ν b b := fun w h => h _ (Sym2.mem_mk_left _ _)
        by_cases h : doorCutsX p q i ν b b ≤ 3 / 2 * o
        · exact (go B hB b b (m b)).mono (fun _ h => h.1) subset_rfl fun w hw => by simp only [at_ w hw.2, ite_eq_left h]; exact le_rfl
        · exact (go B hB (!b) (!b) (m !b)).mono (fun _ h => h.1) subset_rfl fun w hw => by simp only [at_ w hw.2, ite_eq_right h]; exact le_rfl
      · by_cases h : doorCutsX p q i w b b ≤ 3 / 2 * o
        · beta_reduce; rw [ite_eq_left h]; exact old' w b (Or.inl h)
        · beta_reduce; rw [ite_eq_right h]; exact old' w (!b) (Or.inr (by rw [Bool.not_not]; exact (not_le.1 h).le))

end Plan

/-! ## Offline at the cuts -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}
variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) {i : ℕ} (T : DoorEndPortCut G p q (κ i) i) (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum (κ i) o (doorCutsX p q i w))

include C T o0 hi' hx

/-- **A cut that is no pair, against a tour that walks.**  At a single link the robot gains `o`; at a full cut and a turn it loses nothing.
At a cut with three links it loses at most `o`, if a tour that needs all three links is charged `2 o`: with `s` for their sum, offline pays at least `2 s - 4 o` if it needs all three, and twice a link else. -/
theorem doorCutsMany_odd {l' r' : ℕ → Bool} (h : Odd (closedDeg (growthNodes N S) μ (p 0))) (hs : ¬ (κ i).wide.Solo → (κ i).turns = 0 → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) {a b : Bool} (m : DoorCutsManyWay (κ i) a b) (np : κ i ≠ .cut .pair) :
    doorCutsManyPay (κ i) (doorCutsX p q i w) a b + (κ i).ones * o ≤ 2 * closedOver S μ w i - doorCutsSave o S p q μ i + 2 * o * (doorCutsManyMiss (κ i) a b - doorCutsManyMiss (κ i) (r' i) (l' (i + 1))) + doorCutsManyTri (κ i) * o + doorCutsManyHeavy (κ i) * (6 / 10000000000 * o) := by
  have D := doorEndPort_off_odd (l' := l') (r' := r') C T o0 hi' hx h hs
  by_cases t : ∃ u v, κ i = .cut (.three u v)
  · obtain ⟨u, v, hk⟩ := t
    have D := D.cut _ hk
    have num := doorCutsMany_num_three hk hx
    obtain ⟨a', b', m', h'⟩ := D.link (doorCuts_not_solo (Or.inr (Or.inr ⟨u, v, rfl⟩)))
    have n' := num a' b' m'
    have s' := doorThrees_link_le num m'
    have one : (κ i).ones = 0 := by rw [hk]; rfl
    have tri : doorCutsManyTri (κ i) = 1 := by rw [hk]; rfl
    have heavy : doorCutsManyHeavy (κ i) = 2 := by rw [hk]; rfl
    rw [one, tri, heavy]
    unfold fullCutsBand at n' s'
    have X : (doorCutsManyMiss (κ i) a b = 0 ∧ doorCutsManyPay (κ i) (doorCutsX p q i w) a b ≤ (2 + 2 / 10000000000) * o ∧ doorCutsManyPay (κ i) (doorCutsX p q i w) a b + 2 * o ≤ doorThreesSum u v (doorCutsX p q i w)) ∨
        (doorCutsManyMiss (κ i) a b = 1 ∧ doorCutsManyPay (κ i) (doorCutsX p q i w) a b = doorThreesSum u v (doorCutsX p q i w)) := by
      by_cases c : (κ i).mask a b = true
      · left
        rw [doorCutsMany_pay_mask c]
        have n := (hx a b c).2
        unfold fullCutsBand at n
        refine ⟨ite_eq_right fun e => ?_, by linarith, (doorThrees_link_le num (by rw [hk] at c; exact c)).1⟩
        rw [e] at c; simp [DoorTurnsKind.mask, DoorCutsKind.mask] at c
      · right
        have e := m.resolve_left c
        obtain ⟨rfl, rfl⟩ : u = a ∧ v = b := by rw [hk] at e; simpa using e
        exact ⟨ite_eq_left hk, ite_eq_right c⟩
    have Y : doorCutsManyMiss (κ i) (r' i) (l' (i + 1)) = 0 ∨ (doorCutsManyMiss (κ i) (r' i) (l' (i + 1)) = 1 ∧ 2 * doorThreesSum u v (doorCutsX p q i w) - 4 * o ≤ 2 * closedOver S μ w i - doorCutsSave o S p q μ i) := by
      by_cases e : κ i = .cut (.three (r' i) (l' (i + 1)))
      · have e' := e
        rw [hk] at e'
        obtain ⟨e1, e2⟩ : u = r' i ∧ v = l' (i + 1) := by simpa using e'
        exact Or.inr ⟨ite_eq_left e, D.bad u v rfl e1.symm e2.symm⟩
      · exact Or.inl (ite_eq_right e)
    push_cast
    rcases X with ⟨x1, x2, x3⟩ | ⟨x1, x2⟩ <;> rcases Y with y1 | ⟨y1, y2⟩ <;> rw [x1, y1] <;> linarith
  · have z : ∀ a b, doorCutsManyMiss (κ i) a b = 0 := fun a b => ite_eq_right fun e => t ⟨a, b, e⟩
    have c : (κ i).mask a b = true := m.resolve_right fun e => t ⟨a, b, e⟩
    have tri := mul_nonneg (doorCutsMany_counts (κ i)).2.1 o0.le
    rw [z, z, doorCutsMany_pay_mask c]
    by_cases s : ∃ u v, κ i = .cut (.one u v)
    · obtain ⟨u, v, hk⟩ := s
      have one : (κ i).ones = 1 := by rw [hk]; rfl
      have heavy : doorCutsManyHeavy (κ i) = 0 := by rw [hk]; rfl
      rw [one, heavy]
      rw [hk] at c
      simp only [DoorTurnsKind.mask, DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at c
      rw [c.1, c.2]
      have := ((D.cut _ hk).one _ _ rfl).1
      push_cast
      linarith
    · have one : (κ i).ones = 0 := by
        rcases hk : κ i with (⟨u, v⟩ | _ | _ | _) | _ | _ <;> first | rfl | exact absurd ⟨u, v, hk⟩ s
      have heavy : doorCutsManyHeavy (κ i) = 1 := by
        rcases hk : κ i with (⟨u, v⟩ | _ | ⟨u, v⟩ | _) | _ | _ 
        exacts [absurd ⟨_, _, hk⟩ s, absurd hk np, absurd ⟨_, _, hk⟩ t, rfl, rfl, rfl]
      rw [one, heavy]
      have := doorCutsMixed_no_odd C T o0 hi' hx h hs c
      push_cast
      linarith

/-- **A cut that is no pair, against a closed tour**: a single link gains `3 o`. -/
theorem doorCutsMany_even (h : Even (closedDeg (growthNodes N S) μ (p 0))) (hz : closedBetween μ (S i) (S (i + 1)) ≠ 0) {a b : Bool} (m : DoorCutsManyWay (κ i) a b) (hk : κ i ≠ .cut .pair) :
    doorCutsManyPay (κ i) (doorCutsX p q i w) a b + (κ i).ones * o + 6 / 5 * o ≤ 2 * closedOver S μ w i - doorCutsSave o S p q μ i + doorCutsManyHeavy (κ i) * (8 * o) := by
  have D := doorEndPort_off_even_walk C T o0 hi' hx h
  have E := doorCutsMixed_no_even C T o0 hi' hx h
  rw [ite_eq_right hz] at D E
  have le := doorCutsMany_pay_le o0 hx m
  rcases e : κ i with (⟨u, v⟩ | _ | ⟨u, v⟩ | _) | v | u
  · have c : (κ i).mask a b = true := m.resolve_right fun e' => by rw [e] at e'; simp at e'
    have := D.one _ _ e
    rw [← e, doorCutsMany_pay_mask c]
    rw [e] at c ⊢
    simp only [DoorTurnsKind.mask, DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at c
    rw [c.1, c.2]
    norm_num [doorCutsManyHeavy, DoorTurnsKind.ones]
    linarith
  · exact absurd e hk
  all_goals
    rw [e] at le
    norm_num [doorCutsManyHeavy, DoorTurnsKind.ones, doorCutsManyTri] at le ⊢
    linarith

end Offline

/-! ## Long rows with many single links -/

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- The number of single links. -/
noncomputable def doorCutsManyOnes (N : ℕ) (κ : ℕ → DoorTurnsKind) : ℝ := ∑ j ∈ Finset.range N, ((κ j).ones : ℝ)

/-- The number of cuts with three links. -/
noncomputable def doorCutsManyTris (N : ℕ) (κ : ℕ → DoorTurnsKind) : ℝ := ∑ j ∈ Finset.range N, doorCutsManyTri (κ j)

/-- The number of cuts that are neither pairs nor single links; those with three links count twice. -/
noncomputable def doorCutsManyHeavies (N : ℕ) (κ : ℕ → DoorTurnsKind) : ℝ := ∑ j ∈ Finset.range N, doorCutsManyHeavy (κ j)

/-- **A long row with any number of single links**: more than `5 · 10^8` cuts; of the others that are no pairs at most one in `2.5 · 10^7`, where a cut with three links counts twice; and no more cuts with three links than single links.  The parts have the bound `9/10 o`.
There is no condition on what stands between the cuts. -/
structure DoorCutsManyRow (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) (κ : ℕ → DoorTurnsKind) (k : ℕ → MissKind) (H' : ℝ) (g Q : ℕ → ℝ) (F R : ℕ → (Sym2 V → ℝ) → ℝ) : Prop where
  long : 5 * 10 ^ 8 < N
  frame : MissFrame G lo N S p q (fun _ => 9 / 10 * o) (fun _ => o) k H'
  links : DoorTurnsLinks G lo hi N p q o κ
  thin : ∀ i < N, DoorEndPortCut G p q (κ i) i
  first : DoorForcedAft (κ 0).sort
  last : DoorForcedFore (κ (N - 1)).sort
  two : ∀ i, 0 < i → i < N → p i ≠ q i
  part : ∀ i ≤ N, DoorCutsAnyCosts G lo hi (S i) (p i) (q i) (9 / 10 * o) (g i) (Q i) (F i) (R i)
  ends : Q 0 = 0 ∧ Q N = 0
  rare : 25000000 * doorCutsManyHeavies N κ ≤ N
  paid : doorCutsManyTris N κ ≤ doorCutsManyOnes N κ

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o H' : ℝ} {κ : ℕ → DoorTurnsKind} {k : ℕ → MissKind} {g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {A B : ℝ}

/-- The counts of a row. -/
theorem doorCutsMany_sums (N : ℕ) (κ : ℕ → DoorTurnsKind) : ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j) + doorCutsManyTris N κ = doorCutsManyHeavies N κ + doorCutsManyOnes N κ ∧ 0 ≤ doorCutsManyTris N κ ∧ 2 * doorCutsManyTris N κ ≤ doorCutsManyHeavies N κ ∧
    0 ≤ doorCutsManyOnes N κ ∧ doorCutsManyOnes N κ ≤ N := by
  have c := fun j => doorCutsMany_counts (κ j)
  unfold doorCutsManyTris doorCutsManyHeavies doorCutsManyOnes
  refine ⟨?_, Finset.sum_nonneg fun j _ => (c j).2.1, ?_, Finset.sum_nonneg fun j _ => (c j).2.2.2.1, ?_⟩
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => (c j).1
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (c j).2.2.1
  · exact (Finset.sum_le_sum fun j _ => (c j).2.2.2.2).trans (by simp)

/-- The counts of the row read from the other end. -/
theorem doorCutsMany_sums_back (N : ℕ) (κ : ℕ → DoorTurnsKind) : doorCutsManyTris N (doorTurnsBack N κ) = doorCutsManyTris N κ ∧ doorCutsManyHeavies N (doorTurnsBack N κ) = doorCutsManyHeavies N κ ∧ doorCutsManyOnes N (doorTurnsBack N κ) = doorCutsManyOnes N κ := by
  have r := fun κ => (doorCutsMany_rev κ (fun _ _ => 0) false false).2.2.2
  unfold doorCutsManyTris doorCutsManyHeavies doorCutsManyOnes
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_range_reflect (fun j => doorCutsManyTri (κ j)) N]; exact Finset.sum_congr rfl fun j _ => (r _).1
  · rw [← Finset.sum_range_reflect (fun j => doorCutsManyHeavy (κ j)) N]; exact Finset.sum_congr rfl fun j _ => (r _).2.1
  · rw [← Finset.sum_range_reflect (fun j => ((κ j).ones : ℝ)) N]; exact Finset.sum_congr rfl fun j _ => by unfold doorTurnsBack; rw [(r _).2.2]

theorem doorCutsMany_misses_le (N : ℕ) (κ : ℕ → DoorTurnsKind) (l r : ℕ → Bool) : 0 ≤ doorCutsManyMisses N κ l r ∧ doorCutsManyMisses N κ l r ≤ doorCutsManyTris N κ :=
  ⟨Finset.sum_nonneg fun _ _ => doorCutsMany_miss_nonneg _ _ _, Finset.sum_le_sum fun _ _ => doorCutsMany_miss_le _ _ _⟩

/-- **A walk of the robot through the row**, with the price `z`: its sides `l`, `r`, named from the first part on, and what it keeps against all walks offline.  `W` is the number of decisions. -/
def DoorCutsManyWalk (N : ℕ) (p q : ℕ → V) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (o : ℝ) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (W : ℝ) (w : Sym2 V → ℝ) (z : ℝ) : Prop :=
  ∃ l r : ℕ → Bool, z = ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.range N, doorCutsManyPay (κ j) (doorCutsX p q j w) (r j) (l (j + 1)) ∧ (∀ j < N, DoorCutsManyWay (κ j) (r j) (l (j + 1))) ∧
    ∀ l' r', DoorTurnsSides N κ true l' r' →
      W / 2 * o + doorCutsMixedAim N Q l' r' - doorCutsMixedAim N Q l r + ∑ j ∈ Finset.range N, doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) r r' j + 2 * o * (doorCutsManyMisses N κ l r - doorCutsManyMisses N κ l' r') ≤ N * (2 / 10000000000) * o ∧
        doorCutsMixedAim N Q l' r' - doorCutsMixedAim N Q l r + 2 * o * (doorCutsManyMisses N κ l r - doorCutsManyMisses N κ l' r') ≤ N / 50 * o

/-- **The caps leave room**: `W` decisions are few, but they, the single links or the numbers `Q` pay for the row. -/
structure DoorCutsManyRoom (N : ℕ) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (o A B W : ℝ) : Prop where
  pos : 0 ≤ W
  few : W * 1000000 ≤ N
  big : 79 * (N * o) + |A - B| ≤ ∑ j ∈ Finset.range (N + 1), |Q j| + 5000000000 * ((W + doorCutsManyOnes N κ - doorCutsManyTris N κ) * o)

/-- **The walk from the first part.** -/
theorem doorCutsMany_walk (N1 : 5 * 10 ^ 8 < N) (o0 : 0 < o) (K : DoorTurnsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (9 / 10 * o) (g i) (Q i) (F i) (R i)) (hN : p N = q N) (ends : Q 0 = 0 ∧ Q N = 0)
    (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (rare : 25000000 * doorCutsManyHeavies N κ ≤ N) (paid : doorCutsManyTris N κ ≤ doorCutsManyOnes N κ) (hA : DoorCutsMixedTop N κ Q true A) (hB : DoorCutsMixedTop N κ Q false B) :
    ∃ W C, DoorCutsManyRoom N κ Q o A B W ∧ (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) C) ∧ ∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorCutsManyWalk N p q κ Q o F R W w (C w) := by
  classical
  have N0 : 0 < N := by omega
  have e1 := doorCutsMixed_ends.1 first
  have e2 := doorCutsMixed_ends.2 last
  obtain ⟨I, Z, E, m, W, M⟩ := doorCutsMany_modes (Q := Q) o0 e1.2 e2.2 (by omega)
  obtain ⟨C, c1, c2⟩ := doorCutsMany_tail K P hN M.dec M.link N 0 (by omega) false
  have tops := doorCutsMixed_tops hA hB e1.2 e2.2 N0 M.mem
  have N1' : (500000000 : ℝ) ≤ N := by exact_mod_cast N1.le
  refine ⟨W, C, ⟨M.pos, M.few, ?_⟩, fun B hB => ?_, fun w hw => ?_⟩
  · have a := M.big
    have b := mul_le_mul_of_nonneg_right rare o0.le
    have b' := mul_le_mul_of_nonneg_right paid o0.le
    obtain ⟨n1, n2, n3, -, -⟩ := doorCutsMany_sums N κ
    have n1 := congrArg (· * o) n1
    have n3 := mul_le_mul_of_nonneg_right n3 o0.le
    beta_reduce at n1
    have c := mul_le_mul_of_nonneg_right N1' o0.le
    have s : ∑ j ∈ Finset.range (N + 1), |Q j| = ∑ j ∈ Finset.Ico 1 N, |Q j| := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot N0, ends.1, ends.2]; simp
    rw [s]
    linarith
  · have := c1 B hB
    rwa [show doorInnerPort (p 0) (q 0) false = p 0 from rfl, doorInner_tail_zero] at this
  · obtain ⟨l, r, -, h2, h3, h4⟩ := c2 w
    refine ⟨l, r, by rw [h3, doorCutsManyTail, Finset.range_eq_Ico, Finset.range_eq_Ico], fun j hj => h4 j (Nat.zero_le _) hj, fun l' r' T => ?_⟩
    obtain ⟨a, b⟩ := M.gain (fun j c => doorCutsX p q j w c c) l r l' r' (fun j hj hk b => by
      have := doorTurns_known K P subset_rfl hj hw b b (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])
      unfold fullCutsBand at this
      exact ⟨this.1, this.2.trans (le_of_eq (by ring))⟩) h2 T
    have s : ∑ j ∈ Finset.range N, doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) r r' j = ∑ j ∈ Finset.Ico 1 N, doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) r r' j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot N0, show doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) r r' 0 = 0 from ite_eq_right e1.2, zero_add]
    rw [s]
    unfold doorCutsMixedAim
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at a
    rw [Finset.sum_sub_distrib] at b
    exact ⟨by linarith, by linarith⟩

omit [DecidableEq V] in
/-- **A walk through the row read from the other end** is one through the row. -/
theorem DoorCutsManyWalk.back {W z : ℝ} {w : Sym2 V → ℝ} (h : DoorCutsManyWalk N (fun j => p (N - j)) (fun j => q (N - j)) (doorTurnsBack N κ) (fun j => Q (N - j)) o (fun j => F (N - j)) (fun j => R (N - j)) W w z) : DoorCutsManyWalk N p q κ Q o F R W w z := by
  classical
  obtain ⟨l, r, h1, h2, h3⟩ := h
  have hX : ∀ j < N, ∀ a b, doorCutsX (fun j => p (N - j)) (fun j => q (N - j)) j w a b = doorCutsX p q (N - 1 - j) w b a := fun j hj a b => by
    unfold doorCutsX
    rw [Sym2.eq_swap]
    simp only [show N - j = N - 1 - j + 1 by omega, show N - (j + 1) = N - 1 - j by omega]
  have hX' : ∀ j < N, doorCutsX (fun j => p (N - j)) (fun j => q (N - j)) j w = fun a b => doorCutsX p q (N - 1 - j) w b a := fun j hj => funext fun a => funext fun b => hX j hj a b
  have miss : ∀ l r : ℕ → Bool, doorCutsManyMisses N κ (fun j => r (N - j)) (fun j => l (N - j)) = doorCutsManyMisses N (doorTurnsBack N κ) l r := fun l r => by
    unfold doorCutsManyMisses
    rw [← Finset.sum_range_reflect _ N]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    simp only [show N - (N - 1 - j) = j + 1 by omega, show N - (N - 1 - j + 1) = j by omega]
    exact (doorCutsMany_rev (κ (N - 1 - j)) (fun _ _ => 0) _ _).2.1.symm
  have aim : doorCutsMixedAim N Q (fun j => r (N - j)) (fun j => l (N - j)) = doorCutsMixedAim N (fun j => Q (N - j)) l r := by
    unfold doorCutsMixedAim
    rw [← doorCutsMixed_reflect _ N]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    simp only [show N - (N - j) = j by omega, eq_comm]
  refine ⟨fun j => r (N - j), fun j => l (N - j), ?_, fun j hj => ?_, fun l' r' T => ?_⟩
  · rw [h1]
    congr 1
    · rw [← growth_sum_rev N fun j => doorInnerMode F R (fun j => r (N - j)) (fun j => l (N - j)) j w]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      simp only [doorInnerMode, show N - (N - j) = j by omega, eq_comm]
    · rw [← Finset.sum_range_reflect (fun j => doorCutsManyPay (κ j) (doorCutsX p q j w) (l (N - j)) (r (N - (j + 1)))) N]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [hX' j hj, show doorTurnsBack N κ j = (κ (N - 1 - j)).rev from rfl, (doorCutsMany_rev _ _ _ _).1, show N - (N - 1 - j) = j + 1 by omega, show N - (N - 1 - j + 1) = j by omega]
  · have := h2 (N - 1 - j) (by omega)
    unfold doorTurnsBack at this
    rw [(doorCutsMany_rev _ (fun _ _ => 0) _ _).2.2.1, show N - 1 - (N - 1 - j) = j by omega] at this
    simpa only [show N - 1 - j + 1 = N - j by omega, show N - (j + 1) = N - 1 - j by omega] using this
  · have T' := T.rev
    obtain ⟨a, b⟩ := h3 _ _ T'
    rw [doorCutsMixed_aim_rev] at a b
    have m1 := miss l r
    have m2 := miss (fun j => r' (N - j)) (fun j => l' (N - j))
    have m3 : doorCutsManyMisses N κ (fun j => l' (N - (N - j))) (fun j => r' (N - (N - j))) = doorCutsManyMisses N κ l' r' := Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.1 hj
      simp only [show N - (N - j) = j by omega, show N - (N - (j + 1)) = j + 1 by omega]
    rw [m3] at m2
    rw [aim, m1, m2]
    refine ⟨le_trans (add_le_add (add_le_add le_rfl (le_of_eq ?_)) le_rfl) a, b⟩
    rw [← Finset.sum_range_reflect (fun j => doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) (fun j => l (N - j)) r' j) N]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have hk : doorTurnsBack N κ j = .cut .pair ↔ κ (N - 1 - j) = .cut .pair := by
      unfold doorTurnsBack
      rcases κ (N - 1 - j) with (_ | _ | _ | _) | _ | _ <;> simp [DoorTurnsKind.rev, DoorCutsKind.rev]
    unfold doorCutsMixedLink
    by_cases e : κ (N - 1 - j) = .cut .pair
    · rw [ite_eq_left e, ite_eq_left (hk.2 e)]
      have m := h2 j hj
      rw [hk.2 e] at m
      have m : r j = l (j + 1) := by simpa [DoorCutsManyWay, DoorTurnsKind.mask, DoorCutsKind.mask] using m
      have m' : l' (N - 1 - j + 1) = r' (N - 1 - j) := (doorCutsMixed_sides T (by omega)).1 e
      rw [show N - 1 - j + 1 = N - j by omega] at m'
      simp only [hX j hj, m, m', show N - (N - 1 - j) = j + 1 by omega]
    · rw [ite_eq_right e, ite_eq_right fun h => e (hk.1 h)]

end Row


/-! ## The prices of a long row -/

section Prices

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o H' : ℝ} {κ : ℕ → DoorTurnsKind} {k : ℕ → MissKind} {g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {A B : ℝ} {w : Sym2 V → ℝ} {μ : Sym2 V → ℕ} {l r : ℕ → Bool}

omit [DecidableEq V] in
theorem DoorCutsManyRow.pos (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) : 0 < o := X.frame.pos 0 X.frame.some

/-- Closed tours of the row, for the bounds `o` and `9/10 o` of the links. -/
theorem DoorCutsManyRow.run (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) :
    ClosedRun G lo N S p q (fun _ => 9 / 10 * o) (fun _ => o) k H' μ ∧ ClosedRun G lo N S p q (fun _ => 9 / 10 * o) (fun _ => 9 / 10 * o) k H' μ := by
  have E := X.frame
  have o0 := X.pos
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(X.part i hi').costs.memp, (X.part i hi').costs.memq⟩
  exact ⟨⟨E, mem, U⟩, ⟨⟨E.some, E.first, E.last, fun _ _ => by linarith, E.cut, fun i hi' x y hx hy a => (by linarith : 9 / 10 * o ≤ o).trans (E.low i hi' x y hx hy a), E.apart, E.only, fun _ _ => ⟨le_rfl, le_rfl⟩, fun i hi' => by have := E.cap i hi'; linarith⟩, mem, U⟩⟩

theorem DoorCutsManyRow.known (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (hw : GrowthOk G (growthNodes N S) lo hi w) : ∀ i < N, DoorTurnsNum (κ i) o (doorCutsX p q i w) :=
  fun _ hi' => doorTurns_known X.links (fun i hi' => (X.part i hi').costs) subset_rfl hi' hw

/-- What a row that falls apart leaves out is less than `51/10 o`. -/
theorem DoorCutsManyRow.apart (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) :
    ∃ z b : ℝ, 0 ≤ z ∧ 0 ≤ b ∧ z + b ≤ 51 / 10 * o ∧ (∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) = z ∧
      ∑ i ∈ Finset.range (N + 1), doorInnerLoss (9 / 10 * o) S p q μ i ≤ ∑ i ∈ Finset.range N, doorCutsSave (9 / 10 * o) S p q μ i + N * (1 / 10000000000 * o) + b := by
  classical
  have o0 := X.pos
  obtain ⟨D, D9⟩ := X.run U
  have loss := doorCuts_loss_sum D9 (by linarith) X.two
  have mono : (∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * (9 / 10 * o) else 0) ≤ ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
  have No : 0 ≤ (N : ℝ) * o := by positivity
  exact ⟨_, _, Finset.sum_nonneg fun i _ => by split_ifs <;> positivity, Finset.sum_nonneg fun i _ => by split_ifs <;> positivity, doorForced_apart D o0, rfl, by linarith⟩

/-- **The walk of the robot against a tour that walks**: each single link gains `o`, each cut with three links loses at most `o`. -/
theorem DoorCutsManyRow.walk_odd (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (h : Odd (closedDeg (growthNodes N S) μ (p 0))) (m : ∀ j < N, DoorCutsManyWay (κ j) (r j) (l (j + 1))) :
    ∃ l' r', DoorTurnsSides N κ true l' r' ∧ ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.range N, doorCutsManyPay (κ j) (doorCutsX p q j w) (r j) (l (j + 1)) + ∑ i ∈ Finset.range (N + 1), g i + doorCutsMixedAim N Q l r + doorCutsManyOnes N κ * o ≤
      2 * closedCost (growthNodes N S) μ w + doorCutsMixedAim N Q l' r' + ∑ j ∈ Finset.range N, doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) r r' j + 2 * o * (doorCutsManyMisses N κ l r - doorCutsManyMisses N κ l' r') + doorCutsManyTris N κ * o + N * (1 / 10000000000 * o) + doorCutsManyHeavies N κ * (6 / 10000000000 * o) := by
  classical
  have o0 := X.pos
  obtain ⟨D, D9⟩ := X.run U
  have hx := X.known hw
  obtain ⟨l', r', t, odd, key⟩ := doorEndPort_parts D9 X.thin (fun i hi' => (X.part i hi').costs) X.two X.ends hw
  rw [decide_eq_true h] at t
  have key := key l r
  have loss := doorCuts_loss_sum D9 (by linarith) X.two
  rw [Finset.sum_eq_zero (s := Finset.range (N - 1)) fun i hi' => ite_eq_right ((D.whole (U.join_of_odd h)).2 i (by have := Finset.mem_range.1 hi'; omega)), add_zero] at loss
  have cut : ∀ j ∈ Finset.range N, doorCutsManyPay (κ j) (doorCutsX p q j w) (r j) (l (j + 1)) + (κ j).ones * o ≤ doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) r r' j + (2 * closedOver S μ w j - doorCutsSave (9 / 10 * o) S p q μ j) +
      2 * o * (doorCutsManyMiss (κ j) (r j) (l (j + 1)) - doorCutsManyMiss (κ j) (r' j) (l' (j + 1))) + doorCutsManyTri (κ j) * o + doorCutsManyHeavy (κ j) * (6 / 10000000000 * o) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    unfold doorCutsMixedLink
    by_cases hk : κ j = .cut .pair
    · have mk : (κ j).mask (r j) (l (j + 1)) = true := (m j hj).resolve_right fun e => by rw [hk] at e; simp at e
      rw [ite_eq_left hk, doorCutsMany_pay_mask mk, doorCutsMixed_at_pair hk mk]
      obtain ⟨a, b, e1, e2, e3, e4⟩ := doorCutsMixed_pair_at D (X.thin j hj) hj hk w
      have od : Odd (a + b) := by rw [← e1, ← Nat.not_even_iff_odd]; exact fun h' => Nat.not_even_iff_odd.2 h ((D.parity hj).1 h')
      have n := doorCutsMixed_num_pair hk (hx j hj)
      have c := (doorCutsAny_cut o0 (n false) (n true)).1 od
      have v : r' j = decide (Odd b) := by rw [← e4]; exact (odd j hj (by rw [hk]; simp [DoorTurnsKind.wide, DoorCutsKind.Solo]) (by rw [hk]; rfl)).1
      rw [e2, e3, v]
      have : (if decide (Odd b) = true then doorCutsX p q j w true true else doorCutsX p q j w false false) = doorCutsX p q j w (decide (Odd b)) (decide (Odd b)) := by cases decide (Odd b) <;> rfl
      rw [this] at c
      have z : ∀ a b, doorCutsManyMiss (κ j) a b = 0 := fun a b => ite_eq_right fun e => by rw [hk] at e; simp at e
      have z1 : (κ j).ones = 0 := by rw [hk]; rfl
      have z2 : doorCutsManyTri (κ j) = 0 := by rw [hk]; rfl
      have z3 : doorCutsManyHeavy (κ j) = 0 := by rw [hk]; rfl
      rw [z, z, z1, z2, z3]
      push_cast
      linarith
    · rw [ite_eq_right hk]
      have a := doorCutsMany_odd D (X.thin j hj) o0 hj (hx j hj) h (odd j hj) (m j hj) hk
      have b := doorCutsMixed_save_mono (S := S) (p := p) (q := q) (μ := μ) (by linarith : 9 / 10 * o ≤ o) j
      linarith
  have cut := Finset.sum_le_sum cut
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul] at cut
  rw [doorCutsMixed_aim X.frame.some X.ends, doorCutsMixed_aim X.frame.some X.ends] at key
  have No : 0 ≤ (N : ℝ) * o := by positivity
  refine ⟨l', r', t, ?_⟩
  rw [D.weight w]
  unfold doorCutsManyOnes doorCutsManyTris doorCutsManyMisses doorCutsManyHeavies
  linarith

/-- **The walk of the robot against a closed tour.** -/
theorem DoorCutsManyRow.walk_even (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (hB : DoorCutsMixedTop N κ Q false B) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (h : Even (closedDeg (growthNodes N S) μ (p 0))) (m : ∀ j < N, DoorCutsManyWay (κ j) (r j) (l (j + 1))) :
    ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.range N, doorCutsManyPay (κ j) (doorCutsX p q j w) (r j) (l (j + 1)) + ∑ i ∈ Finset.range (N + 1), g i + doorCutsMixedAim N Q l r + doorCutsManyOnes N κ * o + 6 / 5 * (N * o) ≤
      2 * closedCost (growthNodes N S) μ w + B + N * (1 / 10000000000 * o) + doorCutsManyHeavies N κ * (8 * o) + 51 / 10 * o := by
  classical
  have o0 := X.pos
  obtain ⟨D, D9⟩ := X.run U
  have hx := X.known hw
  obtain ⟨l', r', t, -, key⟩ := doorEndPort_parts D9 X.thin (fun i hi' => (X.part i hi').costs) X.two X.ends hw
  rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at t
  have key := key l r
  obtain ⟨z, b, z0, b0, zb, hz, loss⟩ := X.apart U
  have cut : ∀ j ∈ Finset.range N, doorCutsManyPay (κ j) (doorCutsX p q j w) (r j) (l (j + 1)) + (κ j).ones * o + 6 / 5 * o ≤ (2 * closedOver S μ w j - doorCutsSave (9 / 10 * o) S p q μ j) + doorCutsManyHeavy (κ j) * (8 * o) + if closedBetween μ (S j) (S (j + 1)) = 0 then 51 / 10 * o else 0 := fun j hj => by
    have hj := Finset.mem_range.1 hj
    by_cases hz : closedBetween μ (S j) (S (j + 1)) = 0
    · rw [doorEndPort_zero D9 hj hz, ite_eq_left hz]
      have c := doorCutsMany_counts (κ j)
      have c1 := mul_le_mul_of_nonneg_right c.2.2.1 o0.le
      have c2 := mul_le_mul_of_nonneg_right c.2.2.2.2 o0.le
      have c3 := mul_nonneg c.2.1 o0.le
      by_cases t : (κ j).mask (r j) (l (j + 1)) = true
      · have x3 := (hx j hj _ _ t).2
        unfold fullCutsBand at x3
        rw [doorCutsMany_pay_mask t]
        linarith
      · have x3 := doorCutsMany_pay_le o0 (hx j hj) (m j hj)
        have t1 : doorCutsManyTri (κ j) = 1 := by rw [(m j hj).resolve_left t]; rfl
        rw [t1] at x3 c1
        linarith
    rw [ite_eq_right hz]
    have b := doorCutsMixed_save_mono (S := S) (p := p) (q := q) (μ := μ) (by linarith : 9 / 10 * o ≤ o) j
    by_cases hk : κ j = .cut .pair
    · have mk : (κ j).mask (r j) (l (j + 1)) = true := (m j hj).resolve_right fun e => by rw [hk] at e; simp at e
      rw [doorCutsMany_pay_mask mk, doorCutsMixed_at_pair hk mk]
      obtain ⟨a, b, e1, e2, e3, -⟩ := doorCutsMixed_pair_at D (X.thin j hj) hj hk w
      have n := doorCutsMixed_num_pair hk (hx j hj)
      have c := ((doorCutsAny_cut o0 (n false) (n true)).2 (by rw [← e1]; exact (D.parity hj).2 h) (by rwa [← e1])).1
      rw [e2, e3]
      have : doorCutsX p q j w (r j) (r j) ≤ max (doorCutsX p q j w false false) (doorCutsX p q j w true true) := by cases r j; exacts [le_max_left _ _, le_max_right _ _]
      have z1 : (κ j).ones = 0 := by rw [hk]; rfl
      have z2 : doorCutsManyHeavy (κ j) = 0 := by rw [hk]; rfl
      rw [z1, z2]
      push_cast
      linarith
    · have a := doorCutsMany_even D (X.thin j hj) o0 hj (hx j hj) h hz (m j hj) hk
      linarith
  have cut := Finset.sum_le_sum cut
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hz] at cut
  rw [doorCutsMixed_aim X.frame.some X.ends, doorCutsMixed_aim X.frame.some X.ends] at key
  have := hB.all _ _ t
  rw [D.weight w]
  unfold doorCutsManyOnes doorCutsManyHeavies
  linarith

/-- **The round trip against a tour that walks.** -/
theorem DoorCutsManyRow.round_odd (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (hA : DoorCutsMixedTop N κ Q true A) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (h : Odd (closedDeg (growthNodes N S) μ (p 0))) {c : ℕ} {z : ℝ}
    (hz : DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c z) (hc : ((doorTurnsSum DoorTurnsKind.ones N κ 0 : ℝ) + c) ≤ ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) :
    ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + z + ∑ i ∈ Finset.range (N + 1), g i + doorCutsMixedAim N Q l r ≤
      2 * closedCost (growthNodes N S) μ w + A + N * o + (∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * o + N * (5 / 10000000000 * o) := by
  classical
  have o0 := X.pos
  obtain ⟨D, -⟩ := X.run U
  have hx := X.known hw
  obtain ⟨l', r', t, odd, key⟩ := doorEndPort_parts D X.thin (fun i hi' => (X.part i hi').costs) X.two X.ends hw
  rw [decide_eq_true h] at t
  have key := key l r
  have loss := doorCuts_loss_sum D o0 X.two
  rw [Finset.sum_eq_zero (s := Finset.range (N - 1)) fun i hi' => ite_eq_right ((D.whole (U.join_of_odd h)).2 i (by have := Finset.mem_range.1 hi'; omega)), add_zero] at loss
  have a := hz.base.odd _ l' r' t fun i hi' => doorEndPort_off_odd (l' := l') (r' := r') D (X.thin i hi') o0 hi' (hx i hi') h (odd i hi')
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_one] at a
  rw [doorCutsMixed_aim X.frame.some X.ends, doorCutsMixed_aim X.frame.some X.ends] at key
  have := hA.all _ _ t
  have hc := mul_le_mul_of_nonneg_right hc o0.le
  have v : 0 ≤ (doorForcedV N κ l' r' 0 (l' 0) : ℝ) * o := by positivity
  rw [D.weight w]
  linarith

/-- **The round trip against a closed tour.** -/
theorem DoorCutsManyRow.round_even (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (hB : DoorCutsMixedTop N κ Q false B) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (h : Even (closedDeg (growthNodes N S) μ (p 0))) {c : ℕ} {z : ℝ}
    (hz : DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c z) :
    ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + z + ∑ i ∈ Finset.range (N + 1), g i + doorCutsMixedAim N Q l r + doorCutsManyOnes N κ * o + 1 / 10 * (N * o) ≤
      2 * closedCost (growthNodes N S) μ w + B + N * (5 / 10000000000 * o) + (∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * (1 / 10 * o) + 7 * o := by
  classical
  have o0 := X.pos
  obtain ⟨D, D9⟩ := X.run U
  have hx := X.known hw
  obtain ⟨l', r', t, -, key⟩ := doorEndPort_parts D9 X.thin (fun i hi' => (X.part i hi').costs) X.two X.ends hw
  rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at t
  have key := key l r
  obtain ⟨y, b, y0, b0, yb, hy, loss⟩ := X.apart U
  have zero : (∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) = 61 / 51 * y := by
    rw [← hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have a := hz.base.even (fun j => (2 * closedOver S μ w j - doorCutsSave (9 / 10 * o) S p q μ j) + doorCutsMixedNo (κ j) * (1 / 10 * o) + (if closedBetween μ (S j) (S (j + 1)) = 0 then 61 / 10 * o else 0) - 1 / 10 * o) fun j hj => by
    have mono := doorCutsMixed_save_mono (S := S) (p := p) (q := q) (μ := μ) (by linarith : 9 / 10 * o ≤ o) j
    unfold doorCutsMixedNo
    by_cases hk : κ j = .cut .pair
    · rw [ite_eq_left hk]
      have n := doorCutsMixed_num_pair hk (hx j hj)
      have n0 := n false
      have n1 := n true
      rw [hk]
      by_cases hz : closedBetween μ (S j) (S (j + 1)) = 0
      · rw [doorEndPort_zero D9 hj hz, ite_eq_left hz]
        exact doorCutsMixed_pair_even (Or.inl ⟨false, by linarith⟩)
      · rw [ite_eq_right hz]
        obtain ⟨a, b, e1, e2, e3, -⟩ := doorCutsMixed_pair_at D (X.thin j hj) hj hk w
        have ev : Even (a + b) := by rw [← e1]; exact (D.parity hj).2 h
        rw [e2, e3]
        rcases doorInner_ways (o := 9 / 10 * o) (by linarith) (by linarith : 9 / 10 * o ≤ doorCutsX p q j w false false) (by linarith : 9 / 10 * o ≤ doorCutsX p q j w true true) (by rwa [← e1]) with ⟨c0, ⟨od, -⟩ | ⟨-, c1 | c1⟩⟩ | ⟨c0, -, c1⟩ | ⟨c0, od, -⟩ | W
        · exact absurd ev (Nat.not_even_iff_odd.2 od)
        · exact doorCutsMixed_pair_even (Or.inl ⟨false, by linarith⟩)
        · exact doorCutsMixed_pair_even (Or.inl ⟨true, by linarith⟩)
        · exact doorCutsMixed_pair_even (Or.inr (by linarith))
        · exact absurd ev (Nat.not_even_iff_odd.2 od)
        · obtain ⟨c0, -, c1⟩ := W
          exact doorCutsMixed_pair_even (Or.inr (by linarith))
    · rw [ite_eq_right hk]
      exact doorEndPort_even_mono (doorEndPort_off_even D (X.thin j hj) o0 hj (hx j hj) h) (by linarith)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  rw [doorCutsMixed_aim X.frame.some X.ends, doorCutsMixed_aim X.frame.some X.ends] at key
  have := hB.all _ _ t
  have s : (doorTurnsSum DoorTurnsKind.ones N κ 0 : ℝ) = doorCutsManyOnes N κ := by unfold doorTurnsSum doorCutsManyOnes; rw [Finset.range_eq_Ico]; push_cast; rfl
  rw [s] at a
  rw [D.weight w]
  linarith

/-- What the parts pay is in their caps, and the numbers `Q` are left. -/
theorem DoorCutsManyRow.caps (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (hw : GrowthOk G (growthNodes N S) lo hi w) (l r : ℕ → Bool) :
    ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi' => ?_
  have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
  have P := X.part i hi'
  unfold doorInnerMode
  split_ifs
  exacts [by linarith [P.tour w (port_row_sub hi' hw)], by linarith [P.walk w (port_row_sub hi' hw)]]

/-- **All that a walk of the robot keeps.** -/
theorem DoorCutsManyRow.walk (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (hA : DoorCutsMixedTop N κ Q true A) (hB : DoorCutsMixedTop N κ Q false B) {W m z : ℝ} (hW : DoorCutsManyRoom N κ Q o A B W) (hm : m ≤ (W + doorCutsManyOnes N κ - doorCutsManyTris N κ) / 20 * o - N * (5 / 10000000000 * o))
    (hw : GrowthOk G (growthNodes N S) lo hi w) (h : DoorCutsManyWalk N p q κ Q o F R W w z) :
    z ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| + 4 * (N * o) ∧ ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
      (Odd (closedDeg (growthNodes N S) μ (p 0)) → z + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w) ∧
      (Even (closedDeg (growthNodes N S) μ (p 0)) → z + (∑ i ∈ Finset.range (N + 1), g i + m) + (A - B + 11 / 10 * (N * o) + doorCutsManyOnes N κ * o) ≤ 2 * closedCost (growthNodes N S) μ w) := by
  have o0 := X.pos
  obtain ⟨l, r, rfl, way, gain⟩ := h
  have few := mul_le_mul_of_nonneg_right hW.few o0.le
  have W0 := mul_nonneg hW.pos o0.le
  have rare := mul_le_mul_of_nonneg_right X.rare o0.le
  have paid := mul_le_mul_of_nonneg_right X.paid o0.le
  obtain ⟨-, n2, n3, n4, n5⟩ := doorCutsMany_sums N κ
  have n2 := mul_nonneg n2 o0.le
  have n3 := mul_le_mul_of_nonneg_right n3 o0.le
  have n4 := mul_nonneg n4 o0.le
  have n5 := mul_le_mul_of_nonneg_right n5 o0.le
  have long : 500000000 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast X.long.le) o0.le
  refine ⟨?_, fun μ U => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have a := X.caps hw l r
    have b : ∑ j ∈ Finset.range N, doorCutsManyPay (κ j) (doorCutsX p q j w) (r j) (l (j + 1)) ≤ ∑ j ∈ Finset.range N, (3 + 4 * doorCutsManyTri (κ j)) * o := Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      exact doorCutsMany_pay_le o0 (X.known hw j hj) (way j hj)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at b
    unfold doorCutsManyTris at n2 n3 paid
    linarith
  · obtain ⟨l', r', t, a⟩ := X.walk_odd hw U h way
    have := (gain l' r' t).1
    linarith
  · have a := X.walk_even hB hw U h way
    obtain ⟨l', r', t, e⟩ := hA.some
    have := (gain l' r' t).2
    rw [e] at this
    have m1 := mul_le_mul_of_nonneg_right (doorCutsMany_misses_le N κ l' r').2 o0.le
    have m2 := mul_nonneg (doorCutsMany_misses_le N κ l r).1 o0.le
    linarith

/-- **The walk from the last part** is one of the row read from the other end. -/
theorem DoorCutsManyRow.other (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) (hA : DoorCutsMixedTop N κ Q true A) (hB : DoorCutsMixedTop N κ Q false B) :
    ∃ W C, DoorCutsManyRoom N κ Q o A B W ∧ (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) C) ∧ ∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorCutsManyWalk N p q κ Q o F R W w (C w) := by
  have N0 := X.frame.some
  obtain ⟨f1, f2⟩ := doorForced_ends_of X.first X.last
  obtain ⟨b1, b2, b3⟩ := doorCutsMany_sums_back N κ
  obtain ⟨W, C, h, c, d⟩ := doorCutsMany_walk (S := fun j => S (N - j)) (p := fun j => p (N - j)) (q := fun j => q (N - j)) (g := fun j => g (N - j)) (Q := fun j => Q (N - j)) (F := fun j => F (N - j)) (R := fun j => R (N - j)) X.long X.pos X.links.rev
    (fun i _ => (X.part (N - i) (by omega)).costs) (by simpa using X.frame.first) (by simpa using X.ends.symm) f1 f2 (by rw [b2]; exact X.rare) (by rw [b1, b3]; exact X.paid) hA.rev hB.rev
  simp only [Nat.sub_zero, Nat.sub_self] at c
  rw [firstLinks_nodes_rev] at c d
  exact ⟨W, C, ⟨h.pos, h.few, by have := h.big; rwa [growth_sum_rev N fun j => |Q j|, b1, b3] at this⟩, c, fun w hw => (d w hw).back⟩

/-- **A long row of parts is a part**, with the same invariant. -/
theorem DoorCutsManyRow.good (X : DoorCutsManyRow G lo hi N S p q o κ k H' g Q F R) {H'' : ℝ} (H0 : 0 ≤ H'') : ∃ g' Q' F' R', DoorCutsAnyCosts G lo hi (growthNodes N S) (p 0) (p N) H'' g' Q' F' R' := by
  classical
  have o0 := X.pos
  have N0 := X.frame.some
  have E := X.frame
  have P := fun i (hi' : i ≤ N) => (X.part i hi').costs
  obtain ⟨-, -, A, -, -, hA⟩ := doorCutsMixed_top N κ Q true
  obtain ⟨l', r', B, s2, b2, hB⟩ := doorCutsMixed_top N κ Q false
  obtain ⟨l, r, s1, -⟩ := hA.some
  obtain ⟨W₁, C₁, h1, c1, d1⟩ := doorCutsMany_walk X.long o0 X.links P E.last X.ends X.first X.last X.rare X.paid hA hB
  obtain ⟨W₂, C₂, h2, c2, d2⟩ : ∃ W C, DoorCutsManyRoom N κ Q o A B W ∧ (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) C) ∧ ∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorCutsManyWalk N p q κ Q o F R W w (C w) := X.other hA hB
  obtain ⟨c, hc⟩ : ∃ c, doorTurnsSum DoorTurnsKind.ones N κ 0 + c = min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0) :=
    ⟨_, Nat.add_sub_cancel' (le_min (doorForced_gift_ones N κ) (by have := doorForced_gift_ones N (doorTurnsBack N κ); have := doorTurns_sum_rev (N := N) (κ := κ) DoorTurnsKind.ones fun k => (doorTurns_rev_counts k).1; omega))⟩
  obtain ⟨-, Z₁, d3, c3⟩ := doorEndPort_half X.links X.first X.last P o0 hc N0 E.first E.last s1 s2
  obtain ⟨-, Z₂, d4, c4⟩ : DoorEndPortPlans G lo hi N S p q κ o l r l' r' F R c (p N) (p 0) := by
    obtain ⟨f1, f2⟩ := doorForced_ends_of X.first X.last
    have ends : p (N - 0) = q (N - 0) ∧ p (N - N) = q (N - N) := by simpa using ⟨E.last, E.first⟩
    have ones := doorTurns_sum_rev (N := N) (κ := κ) DoorTurnsKind.ones fun k => (doorTurns_rev_counts k).1
    have := doorEndPort_half X.links.rev f1 f2 (fun i _ => P (N - i) (by omega)) o0 (c := c) (by rw [ones, hc, doorPackedTurns_gift_back, min_comm]) N0 ends.1 ends.2 s1.rev s2.rev
    simp only [Nat.sub_zero, Nat.sub_self] at this
    exact this.back X.first X.last N0 s1
  have gift : ((doorTurnsSum DoorTurnsKind.ones N κ 0 : ℝ) + c) ≤ ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j) := by
    have a : ((doorTurnsSum DoorTurnsKind.ones N κ 0 + c : ℕ) : ℝ) ≤ (doorTurnsSum doorForcedGift N κ 0 : ℕ) := by exact_mod_cast hc.le.trans (min_le_left _ _)
    push_cast at a
    refine a.trans ?_
    unfold doorTurnsSum
    rw [Finset.range_eq_Ico]
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    unfold doorCutsMixedNo
    rcases κ j with (_ | _ | _ | _) | _ | _ <;> simp [doorForcedGift]
  obtain ⟨W, hW⟩ : ∃ W, W = min W₁ W₂ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (W + doorCutsManyOnes N κ - doorCutsManyTris N κ) / 20 * o - N * (5 / 10000000000 * o) := ⟨_, rfl⟩
  have m1 : m ≤ (W₁ + doorCutsManyOnes N κ - doorCutsManyTris N κ) / 20 * o - N * (5 / 10000000000 * o) := by have := mul_le_mul_of_nonneg_right (min_le_left W₁ W₂) o0.le; rw [hm, hW]; linarith
  have m2 : m ≤ (W₂ + doorCutsManyOnes N κ - doorCutsManyTris N κ) / 20 * o - N * (5 / 10000000000 * o) := by have := mul_le_mul_of_nonneg_right (min_le_right W₁ W₂) o0.le; rw [hm, hW]; linarith
  have h : DoorCutsManyRoom N κ Q o A B W := by rcases min_choice W₁ W₂ with e | e <;> rw [hW, e] <;> assumption
  have big := h.big
  have few := mul_le_mul_of_nonneg_right h.few o0.le
  have rare := mul_le_mul_of_nonneg_right X.rare o0.le
  have paid := mul_le_mul_of_nonneg_right X.paid o0.le
  have W0 := mul_nonneg h.pos o0.le
  obtain ⟨n1, n2, n3, n4, n5⟩ := doorCutsMany_sums N κ
  have n1 := congrArg (· * o) n1
  beta_reduce at n1
  have n2 := mul_nonneg n2 o0.le
  have n3 := mul_le_mul_of_nonneg_right n3 o0.le
  have n4 := mul_nonneg n4 o0.le
  have n5 := mul_le_mul_of_nonneg_right n5 o0.le
  have long : 500000000 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast X.long.le) o0.le
  have num : ∑ i ∈ Finset.range (N + 1), |Q i| ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi' => (X.part i (by have := Finset.mem_range.1 hi'; omega)).num
  have w1 := fun w hw => X.walk hA hB h1 m1 hw (d1 w hw)
  have w2 := fun w hw => X.walk hA hB h2 m2 hw (d2 w hw)
  have aQ : |A - B + 11 / 10 * (N * o) + doorCutsManyOnes N κ * o| ≤ |A - B| + 11 / 10 * (N * o) + doorCutsManyOnes N κ * o := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [abs_of_nonneg (by linarith : 0 ≤ 11 / 10 * (N * o))])) (abs_of_nonneg n4).le)
  have parts : ∀ w, doorThreesParts N l' r' F R 0 w = ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l' r' i w := fun w => by unfold doorThreesParts; rw [Finset.range_eq_Ico]
  have main : ∀ Z : (Sym2 V → ℝ) → ℝ, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c (Z w)) → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      doorThreesParts N l' r' F R 0 w + Z w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| + 9 * (N * o) ∧ ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorThreesParts N l' r' F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w + (A - B + 11 / 10 * (N * o) + doorCutsManyOnes N κ * o)) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → doorThreesParts N l' r' F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w) := fun Z hZ w hw => by
    rw [parts]
    refine ⟨by have := X.caps hw l' r'; have := (hZ w hw).base.low; linarith, fun μ U => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have := X.round_odd (l := l') (r := r') hA hw U h (hZ w hw) gift
      rw [b2] at this
      linarith
    · have := X.round_even (l := l') (r := r') hB hw U h (hZ w hw)
      rw [b2] at this
      linarith
  have w3 := main Z₁ d3
  have w4 := main Z₂ d4
  have q0 := abs_nonneg (A - B)
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + m, A - B + 11 / 10 * (N * o) + doorCutsManyOnes N κ * o, fun w => max (C₁ w) (C₂ w), fun w => max (doorThreesParts N l' r' F R 0 w + Z₁ w) (doorThreesParts N l' r' F R 0 w + Z₂ w),
    ⟨growth_sub (Nat.zero_le _) S (P 0 (Nat.zero_le _)).memp, growth_sub le_rfl S (P N le_rfl).memp, by linarith, fun B hB => (c1 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c2 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
      fun B hB => (c3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c4 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _, fun w hw μ U h => ⟨?_, ?_⟩, fun w hw μ U h _ => ⟨?_, ?_⟩, fun w hw μ U h => ⟨?_, ?_⟩, fun w hw => ?_, fun w hw => ?_⟩, by linarith, fun w hw => ?_, fun w hw => ?_⟩
  · have := max_le (le_sub_iff_add_le.2 (((w1 w hw).2 μ U).1 h)) (le_sub_iff_add_le.2 (((w2 w hw).2 μ U).1 h)); linarith
  · have := max_le (le_sub_iff_add_le.2 (((w3 w hw).2 μ U).1 h)) (le_sub_iff_add_le.2 (((w4 w hw).2 μ U).1 h)); linarith
  · have := max_le (le_sub_iff_add_le.2 (le_sub_iff_add_le.2 (((w1 w hw).2 μ U).2 h))) (le_sub_iff_add_le.2 (le_sub_iff_add_le.2 (((w2 w hw).2 μ U).2 h))); linarith
  · have := max_le (le_sub_iff_add_le.2 (((w3 w hw).2 μ U).2 h)) (le_sub_iff_add_le.2 (((w4 w hw).2 μ U).2 h)); linarith
  · have := max_le (le_sub_iff_add_le.2 (le_sub_iff_add_le.2 (((w1 w hw).2 μ U).2 h))) (le_sub_iff_add_le.2 (le_sub_iff_add_le.2 (((w2 w hw).2 μ U).2 h))); linarith
  · have := max_le (le_sub_iff_add_le.2 (((w3 w hw).2 μ U).2 h)) (le_sub_iff_add_le.2 (((w4 w hw).2 μ U).2 h)); linarith
  · have := max_le (w1 w hw).1 (w2 w hw).1; linarith
  · have := max_le (w3 w hw).1 (w4 w hw).1; linarith
  · have := max_le (w1 w hw).1 (w2 w hw).1; linarith
  · have := max_le (w3 w hw).1 (w4 w hw).1; linarith

end Prices


/-! ## Rows with names for the cuts -/

section Names

open Classical in
/-- `1` if cut `i` of the row with the cuts `0, …, M` is one link: `one`, or `into` behind the first node, or `out` before the last one. -/
noncomputable def doorCutsManySolo (M : ℕ) (k : ℕ → MissKind) (i : ℕ) : ℕ := if k i = .one ∨ (i = 0 ∧ k i = .into) ∨ (i = M ∧ k i = .out) then 1 else 0

/-- `1` for a cut with three links. -/
def doorCutsManyThree : MissKind → ℕ
  | .three => 1
  | _ => 0

/-- What a cut counts among the rare ones: nothing for a pair and for one link, `2` for three links, `1` for the others. -/
noncomputable def doorCutsManyRare (M : ℕ) (k : ℕ → MissKind) (i : ℕ) : ℕ := if doorCutsManySolo M k i = 1 then 0 else doorCutsMixedOther (k i) + doorCutsManyThree (k i)

/-- **The order of the cuts** `0, …, M` of a row: at least two cuts, and
* the order `DoorCutsMixedOrder`; or
* any number of cuts: of those that are neither pairs nor one link at most one in `2.5 · 10^7`, where a cut with three links counts twice, and no more cuts with three links than cuts with one link.  Nothing is asked about neighbouring cuts. -/
structure DoorCutsManyOrder (M : ℕ) (k : ℕ → MissKind) : Prop where
  more : 1 ≤ M
  few : DoorCutsMixedOrder M k ∨ (25000000 * ∑ i ∈ Finset.range (M + 1), doorCutsManyRare M k i ≤ M + 1 ∧ ∑ i ∈ Finset.range (M + 1), doorCutsManyThree (k i) ≤ ∑ i ∈ Finset.range (M + 1), doorCutsManySolo M k i)

variable {V : Type} {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **A cut with one link is named so.** -/
theorem doorCutsMany_solo {i : ℕ} {f : ℕ → Bool} {κ : DoorTurnsKind} (c : MissCut G p q i (k i)) (ne : p i ≠ q i ∨ p (i + 1) ≠ q (i + 1)) (one : (k i = .into ∧ p i = q i) ∨ (k i = .out ∧ p (i + 1) = q (i + 1)) ∨ k i = .one)
    (adj : ∀ a b, κ.mask a b = true → G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))) (aft : p i = q i → DoorForcedAft κ.sort) (fore : p (i + 1) = q (i + 1) → DoorForcedFore κ.sort)
    (nm : DoorCutsMixedNamed (k i) κ (p i = q i) (p (i + 1) = q (i + 1))) : κ.ones = 1 := by
  obtain ⟨c', d, -, -, -, uniq⟩ := doorShort_single c one
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have np : k i ≠ .pair ∧ k i ≠ .three := by rcases one with ⟨h, -⟩ | ⟨h, -⟩ | h <;> rw [h] <;> simp
  -- two links into the same part have the same port there
  have left : ∀ a a' b b', κ.mask a b = true → κ.mask a' b' = true → p i ≠ q i → a = a' := fun a a' b b' h h' n => by
    have e := (uniq _ _ (po _ _) (po _ _) (adj a b h)).1.trans (uniq _ _ (po _ _) (po _ _) (adj a' b' h')).1.symm
    simpa using doorInner_port_ne n e
  have right : ∀ a a' b b', κ.mask a b = true → κ.mask a' b' = true → p (i + 1) ≠ q (i + 1) → b = b' := fun a a' b b' h h' n => by
    have e := (uniq _ _ (po _ _) (po _ _) (adj a b h)).2.trans (uniq _ _ (po _ _) (po _ _) (adj a' b' h')).2.symm
    simpa using doorInner_port_ne n e
  rcases κ with (_ | _ | ⟨u, v⟩ | _) | v | u
  · rfl
  · exact absurd (nm.pair.1 rfl) np.1
  · exact absurd (nm.three rfl) np.2
  · rcases ne with n | n
    · exact absurd (left false true false false rfl rfl n) (by simp)
    · exact absurd (right false false false true rfl rfl n) (by simp)
  · by_cases n : p i = q i
    · have := aft n; simp [DoorForcedAft, DoorTurnsKind.sort] at this
    · exact absurd (left false true v v (by simp [DoorTurnsKind.mask]) (by simp [DoorTurnsKind.mask]) n) (by simp)
  · by_cases n : p (i + 1) = q (i + 1)
    · have := fore n; simp [DoorForcedFore, DoorTurnsKind.sort] at this
    · exact absurd (right u u false true (by simp [DoorTurnsKind.mask]) (by simp [DoorTurnsKind.mask]) n) (by simp)

variable [DecidableEq V]

/-- **A layout of a row with the order `DoorCutsManyOrder` is a part if its parts are.**  The parts have the bound `9/10 o`, and the next cut is at least `19/10 o`. -/
theorem doorCutsMany_layout {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (ord : DoorCutsManyOrder (N - 1) k) (grow : 19 / 10 * o ≤ H')
    (h : ∀ i ≤ N, DoorCutsAnyGood G lo hi (S i) (p i) (q i) (9 / 10 * o)) : DoorCutsAnyGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  classical
  by_cases old : DoorCutsMixedOrder (N - 1) k
  · exact doorCutsMixed_layout X old grow h
  have long : 5 * 10 ^ 8 < N := by
    by_contra c
    exact old ⟨ord.more, Or.inl (by omega)⟩
  have E₀ := X.frame
  have o0 := E₀.pos 0 E₀.some
  have E : MissFrame G lo N S p q (fun _ => 9 / 10 * o) (fun _ => o) k H' := ⟨E₀.some, E₀.first, E₀.last, E₀.pos, E₀.cut, E₀.low, E₀.apart, E₀.only, fun _ _ => ⟨by linarith, by linarith⟩, E₀.cap⟩
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have E' := doorInner_frame E f
  have h' : ∀ i ≤ N, DoorCutsAnyGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (9 / 10 * o) := fun i hi' => by
    cases f i
    exacts [h i hi', (h i hi').flip]
  choose! g Q F R P PQ using h'
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have two : ∀ i, 0 < i → i < N → doorInnerPort (p i) (q i) (f i) ≠ doorInnerPort (p i) (q i) !f i := fun i i0 i1 e => X.two i i0 i1 (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm])
  have named : ∀ i, ∃ κ : DoorTurnsKind, i < N → (∀ a b, κ.mask a b = true → G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))) ∧
      DoorEndPortCut G (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ i ∧ (p i = q i → DoorForcedAft κ.sort) ∧ (p (i + 1) = q (i + 1) → DoorForcedFore κ.sort) ∧ DoorCutsMixedNamed (k i) κ (p i = q i) (p (i + 1) = q (i + 1)) := fun i => by
    by_cases hi' : i < N
    · obtain ⟨κ, hκ⟩ := doorCutsMixed_named (E.cut i hi') (hf i hi') (by
        rcases Nat.eq_zero_or_pos i with rfl | i0
        exacts [Or.inr (X.two 1 (by omega) (by omega)), Or.inl (X.two i i0 hi')])
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨.cut .pair, fun a => absurd a hi'⟩
  choose κ hκ using named
  have K : DoorTurnsLinks G lo hi N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) o κ := by
    refine ⟨fun i hi' a b m => ?_, fun i hi' a b => ?_⟩ <;> simp only [doorInner_port_xor]
    · exact (hκ i hi').1 a b m
    · exact fun hab => ⟨E.low i hi' _ _ (po _ _) (po _ _) hab, X.high i hi' _ _ (po _ _) (po _ _) hab⟩
  have first := (hκ 0 (by omega)).2.2.1 E.first
  have last := (hκ (N - 1) (by omega)).2.2.2.1 (by rw [show N - 1 + 1 = N by omega]; exact E.last)
  have ends : Q 0 = 0 ∧ Q N = 0 := ⟨PQ 0 (Nat.zero_le _) E'.first, PQ N le_rfl E'.last⟩
  obtain ⟨g', Q', F', R', Y⟩ : ∃ g' Q' F' R', DoorCutsAnyCosts G lo hi (growthNodes N S) (doorInnerPort (p 0) (q 0) (f 0)) (doorInnerPort (p N) (q N) (f N)) H' g' Q' F' R' := by
    obtain ⟨rare, paid⟩ := ord.few.resolve_left old
    rw [show N - 1 + 1 = N by omega] at rare paid
    have solo : ∀ i < N, doorCutsManySolo (N - 1) k i ≤ (κ i).ones := fun i hi' => by
      unfold doorCutsManySolo
      split_ifs with one
      · have ne : p i ≠ q i ∨ p (i + 1) ≠ q (i + 1) := by
          rcases Nat.eq_zero_or_pos i with rfl | i0
          exacts [Or.inr (X.two 1 (by omega) (by omega)), Or.inl (X.two i i0 hi')]
        obtain ⟨h1, -, h2, h3, h4⟩ := hκ i hi'
        refine (doorCutsMany_solo (E.cut i hi') ne ?_ h1 h2 h3 h4).ge
        rcases one with e | ⟨rfl, e⟩ | ⟨rfl, e⟩
        exacts [Or.inr (Or.inr e), Or.inl ⟨e, E.first⟩, Or.inr (Or.inl ⟨e, by rw [show N - 1 + 1 = N by omega]; exact E.last⟩)]
      · exact Nat.zero_le _
    have three : ∀ i < N, doorCutsManyTri (κ i) ≤ (doorCutsManyThree (k i) : ℕ) := fun i hi' => by
      have t := (hκ i hi').2.2.2.2.three
      rcases e : κ i with (_ | _ | _ | _) | _ | _ <;> simp only [doorCutsManyTri] <;> try exact Nat.cast_nonneg _
      rw [t (by rw [e]; rfl)]; simp [doorCutsManyThree]
    have heavy : ∀ i < N, doorCutsManyHeavy (κ i) ≤ (doorCutsManyRare (N - 1) k i : ℕ) := fun i hi' => by
      have c := (doorCutsMany_counts (κ i)).1
      unfold doorCutsManyRare
      split_ifs with one
      · have := solo i hi'
        rw [one] at this
        have : ∃ a b, κ i = .cut (.one a b) := by
          rcases e : κ i with (⟨a, b⟩ | _ | _ | _) | _ | _ <;> first | exact ⟨a, b, rfl⟩ | (rw [e] at this; simp [DoorTurnsKind.ones] at this)
        obtain ⟨a, b, e⟩ := this
        rw [e]; simp [doorCutsManyHeavy]
      · have t := three i hi'
        have o1 := (doorCutsMany_counts (κ i)).2.2.2.1
        have n : doorCutsMixedNo (κ i) ≤ (doorCutsMixedOther (k i) : ℕ) := by
          have := (hκ i hi').2.2.2.2.pair
          unfold doorCutsMixedNo
          split_ifs with a
          · exact Nat.cast_nonneg _
          · have b : k i ≠ .pair := fun b => a (this.2 b)
            revert b
            cases k i <;> simp [doorCutsMixedOther]
        push_cast
        linarith
    refine DoorCutsManyRow.good (k := k) (κ := κ) (g := g) (Q := Q) (F := F) (R := R) (H' := H') ⟨long, E', K, fun i hi' => (hκ i hi').2.1, first, last, two, P, ends, ?_, ?_⟩ (by linarith)
    · have a : doorCutsManyHeavies N κ ≤ (∑ i ∈ Finset.range N, doorCutsManyRare (N - 1) k i : ℕ) := by
        push_cast; exact Finset.sum_le_sum fun i hi' => heavy i (Finset.mem_range.1 hi')
      have b : (25000000 : ℝ) * (∑ i ∈ Finset.range N, doorCutsManyRare (N - 1) k i : ℕ) ≤ N := by exact_mod_cast rare
      linarith
    · have a : doorCutsManyTris N κ ≤ (∑ i ∈ Finset.range N, doorCutsManyThree (k i) : ℕ) := by
        push_cast; exact Finset.sum_le_sum fun i hi' => three i (Finset.mem_range.1 hi')
      have b : ((∑ i ∈ Finset.range N, doorCutsManySolo (N - 1) k i : ℕ) : ℝ) ≤ doorCutsManyOnes N κ := by
        push_cast; exact Finset.sum_le_sum fun i hi' => by exact_mod_cast solo i (Finset.mem_range.1 hi')
      have c : ((∑ i ∈ Finset.range N, doorCutsManyThree (k i) : ℕ) : ℝ) ≤ (∑ i ∈ Finset.range N, doorCutsManySolo (N - 1) k i : ℕ) := by exact_mod_cast paid
      linarith
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  have ne : p 0 ≠ p N := fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).costs.memp) (e ▸ (eN ▸ (P N le_rfl).costs.memp))
  simp only [e0, eN] at Y
  exact ⟨g', Q', F', R', Y, fun e => absurd e ne⟩

end Names

section Orders

variable {M : ℕ} {k : ℕ → MissKind}

/-- **The new order contains the old one.** -/
theorem doorCutsMany_of_mixed (h : DoorCutsMixedOrder M k) : DoorCutsManyOrder M k := ⟨h.more, Or.inl h⟩

theorem doorCutsMany_rare_le (M : ℕ) (k : ℕ → MissKind) (i : ℕ) : doorCutsManyRare M k i ≤ 2 := by
  unfold doorCutsManyRare
  split_ifs
  · omega
  · cases k i <;> simp [doorCutsMixedOther, doorCutsManyThree]

/-- **Single links and pairs in any order and number**, between two end cuts of any kinds but `three`.  With `one` at every inner cut this is a row with one kind of cuts, no pairs. -/
theorem doorCutsMany_ones (M1 : 1 ≤ M) (ends : k 0 ≠ .three ∧ k M ≠ .three) (inner : ∀ i, 0 < i → i < M → k i = .pair ∨ k i = .one) : DoorCutsManyOrder M k := by
  classical
  by_cases big : M + 1 ≤ 5 * 10 ^ 8
  · exact doorCutsMany_of_mixed ⟨M1, Or.inl big⟩
  refine ⟨M1, Or.inr ⟨?_, ?_⟩⟩
  · have : ∑ i ∈ Finset.range (M + 1), doorCutsManyRare M k i ≤ ∑ i ∈ Finset.range (M + 1), ((if i = 0 then 2 else 0) + if i = M then 2 else 0) := Finset.sum_le_sum fun i hi' => by
      have := Finset.mem_range.1 hi'
      by_cases h : 0 < i ∧ i < M
      · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
        rcases inner i h.1 h.2 with e | e <;> simp [doorCutsManyRare, doorCutsManySolo, e, doorCutsMixedOther, doorCutsManyThree]
      · refine (doorCutsMany_rare_le M k i).trans ?_
        split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at this
    have a : ∀ c : Prop, [Decidable c] → (if c then 2 else 0) ≤ 2 := fun c _ => by split_ifs <;> omega
    have := a (0 ∈ Finset.range (M + 1))
    have := a (M ∈ Finset.range (M + 1))
    omega
  · refine Finset.sum_le_sum fun i hi' => ?_
    have := Finset.mem_range.1 hi'
    have : k i ≠ .three := by
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact ends.1
      · rcases Nat.lt_or_ge i M with h | h
        · rcases inner i i0 h with e | e <;> rw [e] <;> simp
        · obtain rfl : i = M := by omega
          exact ends.2
    refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    revert this
    cases k i <;> simp [doorCutsManyThree]

/-- **One inner cut of any kind, without any condition**: any number of cuts from two on, the first one full or `into`, the last one full or `out`, all others pairs but for the cut `a`.  `doorCutsMixed_single` left out a cut with three links in a row with more than `5 · 10^8` cuts whose first cut is `into` or whose last cut is `out`. -/
theorem doorCutsMany_single (M1 : 1 ≤ M) (first : k 0 = .full ∨ k 0 = .into) (last : k M = .full ∨ k M = .out) {a : ℕ} (inner : ∀ i, 0 < i → i < M → i ≠ a → k i = .pair) : DoorCutsManyOrder M k := by
  classical
  by_cases old : k a = .three → M + 1 ≤ 5 * 10 ^ 8 ∨ (k 0 = .full ∧ k M = .full)
  · exact doorCutsMany_of_mixed (doorCutsMixed_single M1 first last inner old)
  rw [Classical.not_imp, not_or, not_and_or] at old
  obtain ⟨ka, big, ends⟩ := old
  refine ⟨M1, Or.inr ⟨?_, ?_⟩⟩
  · have : ∑ i ∈ Finset.range (M + 1), doorCutsManyRare M k i ≤ ∑ i ∈ Finset.range (M + 1), ((if i = 0 then 2 else 0) + (if i = M then 2 else 0) + if i = a then 2 else 0) := Finset.sum_le_sum fun i hi' => by
      have := Finset.mem_range.1 hi'
      by_cases h : 0 < i ∧ i < M ∧ i ≠ a
      · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
        simp [doorCutsManyRare, doorCutsManySolo, inner i h.1 h.2.1 h.2.2, doorCutsMixedOther, doorCutsManyThree]
      · refine (doorCutsMany_rare_le M k i).trans ?_
        split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq'] at this
    have c : ∀ c : Prop, [Decidable c] → (if c then 2 else 0) ≤ 2 := fun c _ => by split_ifs <;> omega
    have := c (0 ∈ Finset.range (M + 1))
    have := c (M ∈ Finset.range (M + 1))
    have := c (a ∈ Finset.range (M + 1))
    omega
  · have three : ∑ i ∈ Finset.range (M + 1), doorCutsManyThree (k i) ≤ ∑ i ∈ Finset.range (M + 1), if i = a then 1 else 0 := Finset.sum_le_sum fun i hi' => by
      have := Finset.mem_range.1 hi'
      by_cases h : i = a
      · rw [ite_eq_left h]; cases k i <;> simp [doorCutsManyThree]
      · rw [ite_eq_right h]
        rcases Nat.eq_zero_or_pos i with rfl | i0
        · rcases first with e | e <;> rw [e] <;> exact le_rfl
        · rcases Nat.lt_or_ge i M with l | l
          · rw [inner i i0 l h]; exact le_rfl
          · obtain rfl : i = M := by omega
            rcases last with e | e <;> rw [e] <;> exact le_rfl
    have c : (∑ i ∈ Finset.range (M + 1), if i = a then 1 else 0) ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> omega
    obtain ⟨j, hj, e⟩ : ∃ j ∈ Finset.range (M + 1), doorCutsManySolo M k j = 1 := by
      rcases ends with e | e
      · exact ⟨0, by simp, ite_eq_left (Or.inr (Or.inl ⟨rfl, first.resolve_left e⟩))⟩
      · exact ⟨M, by simp, ite_eq_left (Or.inr (Or.inr ⟨rfl, last.resolve_left e⟩))⟩
    have := Finset.single_le_sum (f := doorCutsManySolo M k) (fun _ _ => Nat.zero_le _) hj
    omega

end Orders

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows with the order `DoorCutsManyOrder`**: single nodes, single links with an interval of factor at most `2 (1 + 10^-10)`, and such rows.  The parts of a row have the bound `9/10 o`, and the next cut is at least `19/10 o`. -/
inductive DoorCutsManyNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorCutsManyNest G lo hi {v} v v H
  | link {a b : V} {H : ℝ} (hab : G.Adj a b) (l0 : 0 < lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * lo s(a, b)) (hH : hi s(a, b) ≤ H) : DoorCutsManyNest G lo hi {a, b} a b H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorCutsManyNest G lo hi S p q H) : DoorCutsManyNest G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout DoorCutsManyOrder G lo hi N S p q H o k H') (grow : 19 / 10 * o ≤ H') (h : ∀ i, i ≤ N → DoorCutsManyNest G lo hi (S i) (p i) (q i) (9 / 10 * o)) :
      DoorCutsManyNest G lo hi (growthNodes N S) (p 0) (p N) H'

variable {S : Finset V} {p q : V} {H : ℝ}

/-- **Nested rows of any depth are parts.** -/
theorem doorCutsMany_nest (h : DoorCutsManyNest G lo hi S p q H) : DoorCutsAnyGood G lo hi S p q H := by
  induction h with
  | node v hH => exact doorCutsAny_node v hH
  | link hab l0 h h2 hH => exact doorCutsAny_link hab l0 h h2 hH
  | flip _ ih => exact ih.flip
  | row X grow _ ih => exact doorCutsMany_layout X X.order grow ih

/-- The ports are in the part. -/
theorem DoorCutsManyNest.mem (h : DoorCutsManyNest G lo hi S p q H) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, P, -⟩ := doorCutsMany_nest h
  exact ⟨P.costs.memp, P.costs.memq⟩

/-- A copy of such rows inside another graph. -/
theorem DoorCutsManyNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorCutsManyNest G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsManyNest G' lo' hi' (S.map f) (f p) (f q) H := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | @link a b H hab l0 h h2 hH =>
    intro hf
    obtain ⟨e, e'⟩ := hf a (by simp) b (by simp)
    obtain ⟨e1, e2⟩ := e' hab
    rw [Finset.map_insert, Finset.map_singleton]
    exact .link (e.2 hab) (by rwa [e1]) (by rwa [e1, e2]) (by rwa [e1, e2]) (by rwa [e2])
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H o k H' X grow h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsManyNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ grow
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

/-! ## Instances of any length and depth -/

section Boxes

variable {M : ℕ} {o H : ℝ} {X : GrowthBox}

/-- **Trees of boxes**: one link, or a row of `M` boxes between two nodes with the order `DoorCutsManyOrder`.  The number is the bound of the box: the cuts of the row around it weigh at least `10/9` of it. -/
inductive DoorCutsManyTree : ℝ → GrowthBox → Prop
  | flip {H : ℝ} {X : GrowthBox} (h : DoorCutsManyTree H X) : DoorCutsManyTree H (oneSidedFlip X)
  | link {X : Fin 0 → GrowthBox} {o H : ℝ} (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny 0 κ) (hH : 2 * (c s(firstDoor X false 0, firstDoor X false 1) * o) ≤ H) : DoorCutsManyTree H (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o H : ℝ} (h0 : 0 < o) (h : ∀ j, DoorCutsManyTree (9 / 10 * o) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorCutsManyOrder M κ) (grow : 19 / 10 * o ≤ H) :
      DoorCutsManyTree H (missBox X o c κ)

/-- These trees are trees of `EstimatesDoorPairs`, also for a greater bound. -/
theorem DoorCutsManyTree.pairs (h : DoorCutsManyTree H X) : ∀ {H₁}, H ≤ H₁ → DoorPairsTree DoorManyCutsAny H₁ X := by
  induction h with
  | flip _ ih => exact fun l => .flip (ih l)
  | link h0 hc hκ hH => exact fun l => .row h0 (fun j => j.elim0) hc hκ (by have := le_mul_of_one_le_left h0.le (hc s(firstDoor _ false 0, firstDoor _ false 1)).1; linarith)
  | row h0 _ hc hκ grow ih => exact fun l => .row h0 (fun j => ih j (by linarith)) hc ⟨hκ.kind, trivial⟩ (by linarith)

/-- **The nested rows of such a tree.** -/
theorem DoorCutsManyTree.box (h : DoorCutsManyTree H X) : @DoorCutsManyNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) H := by
  induction h with
  | @flip H X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsManyNest.flip ih
  | @link X o H h0 c hc κ hκ hH =>
    have co := (hc s(firstDoor X false 0, firstDoor X false 1))
    have o1 := le_mul_of_one_le_left h0.le co.1
    obtain ⟨S, K, e0, e1, nodes, -⟩ := doorPairs_box_layout (fun j => j.elim0) h0 hc hκ (show 9 / 5 * o ≤ H by linarith)
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have first : (missBox X o c κ).lo s(firstDoor X false 0, firstDoor X false 1) = c s(firstDoor X false 0, firstDoor X false 1) * o ∧ (missBox X o c κ).hi s(firstDoor X false 0, firstDoor X false 1) = 2 * (c s(firstDoor X false 0, firstDoor X false 1) * o) :=
      (mixedRow_first_cut X o c false).2
    have two : @growthNodes _ dR (0 + 1) S = {firstDoor X false 0, firstDoor X false 1} := by
      ext v
      rw [closed_nodes, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi', hv⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl
        · rw [e0] at hv; exact Or.inl (Finset.mem_singleton.1 hv)
        · rw [show (1 : ℕ) = 0 + 1 from rfl, e1] at hv; exact Or.inr (Finset.mem_singleton.1 hv)
      · rintro (rfl | rfl)
        · exact ⟨0, by omega, by rw [e0]; simp⟩
        · exact ⟨0 + 1, le_rfl, by rw [e1]; simp⟩
    have : @DoorCutsManyNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (@Finset.univ (GrowthSum X) fR) (firstDoor X false 0) (firstDoor X false (0 + 1)) H := by
      rw [show @Finset.univ (GrowthSum X) fR = _ from nodes.symm.trans two]
      refine @DoorCutsManyNest.link (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi _ _ H (doorCutsBound_adj K.frame rfl) ?_ ?_ ?_ ?_
      · exact lt_of_lt_of_eq (h0.trans_le o1) first.1.symm
      · exact first.1.le.trans (le_trans (by linarith) first.2.ge)
      · exact first.2.le.trans (le_trans (by unfold fullCutsBand; linarith) (mul_le_mul_of_nonneg_left first.1.ge (by unfold fullCutsBand; norm_num : (0 : ℝ) ≤ 2 * fullCutsBand)))
      · exact first.2.le.trans hH
    rwa [firstLinks_door_zero, firstLinks_door_last] at this
  | @row M X o H h0 h c hc κ hκ grow ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => ((h j).pairs le_rfl).good.2.2) h0 hc hκ (show 9 / 5 * o ≤ H by linarith)
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsManyNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (9 / 10 * o) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; exact .node _ (by linarith)
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ (by linarith)
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsManyNest.row K grow part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Trees of any depth** are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorCutsMany_tree (h : DoorCutsManyTree H X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | link => exact rowLengths_link _ _ _
    | row => exact rowLengths_link _ _ _
  have good := (h.pairs le_rfl).good
  refine doorForced_solved_of good.2.1 good.2.2 link fun {m} e {G lo hi} h1 h2 => ?_
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Y : DoorCutsManyNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) H :=
    DoorCutsManyNest.copy e.toEmbedding (show DoorCutsManyNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) H from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_good (doorCutsMany_nest Y).inner

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCutsMany_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (H : ℝ), DoorCutsManyTree H X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, H, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorCutsMany_tree h1).2 I h2)

/-- **Every depth.**  The cuts of level `n + 1` weigh `(19/9)^(n+1)`; its row has `ℓ n + 1` cuts of the kinds `z n`, with the order `DoorCutsManyOrder`.  The constant depends neither on the depth nor on the lengths. -/
theorem doorCutsMany_all_levels (ℓ : ℕ → ℕ) (z : ℕ → ℕ → MissKind) (hz : ∀ n, DoorPairsPattern DoorCutsManyOrder (ℓ n) (z n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = doorCutsBoundLink (9 / 10) ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) ((19 / 9) ^ (n + 1)) (fun _ => 1) (z n)) ∧
      ∀ n, DoorCutsManyTree (19 / 10 * (19 / 9) ^ n) (Y n) ∧ (∃ K : Known, FirstCopy (Y n) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (Y n) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  let Y : ℕ → GrowthBox := fun n => Nat.rec (doorCutsBoundLink (9 / 10)) (fun n B => missBox (fun _ : Fin (ℓ n) => B) ((19 / 9) ^ (n + 1)) (fun _ => 1) (z n)) n
  have tree : ∀ n, DoorCutsManyTree (19 / 10 * (19 / 9) ^ n) (Y n) := fun n => by
    induction n with
    | zero => exact .link (by norm_num) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩ (by norm_num)
    | succ n ih =>
      refine .row (by positivity) (fun _ => ?_) (fun _ => rowLengths_one) (hz n) le_rfl
      rw [show 9 / 10 * (19 / 9 : ℝ) ^ (n + 1) = 19 / 10 * (19 / 9) ^ n by rw [pow_succ]; ring]
      exact ih
  exact ⟨Y, rfl, fun _ => rfl, fun n => ⟨tree n, doorCutsMany_tree (tree n)⟩⟩

/-- The kinds of a row whose first cut is one link (`into`), the last one full, with three links at the cut `a` and pairs else. -/
def doorCutsManyKinds (M a : ℕ) (i : ℕ) : MissKind := if i = 0 then .into else if i = M then .full else if i = a then .three else .pair

/-- **A row that was left out**: it has the order `DoorCutsManyOrder` for all lengths, and not the order `DoorCutsMixedOrder` if it has more than `5 · 10^8` cuts. -/
theorem doorCutsMany_kinds {a : ℕ} (a0 : 0 < a) (aM : a < M) : DoorPairsPattern DoorCutsManyOrder M (doorCutsManyKinds M a) ∧ (5 * 10 ^ 8 < M + 1 → ¬ DoorCutsMixedOrder M (doorCutsManyKinds M a)) := by
  have e0 : doorCutsManyKinds M a 0 = .into := ite_eq_left rfl
  have eM : doorCutsManyKinds M a M = .full := by unfold doorCutsManyKinds; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have ea : doorCutsManyKinds M a a = .three := by unfold doorCutsManyKinds; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have inner : ∀ i, 0 < i → i < M → i ≠ a → doorCutsManyKinds M a i = .pair := fun i h0 h1 ne => by
    unfold doorCutsManyKinds; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right ne]
  refine ⟨⟨fun i hi => ?_, doorCutsMany_single (by omega) (Or.inr e0) (Or.inl eM) inner⟩, fun big h => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inr (Or.inl ⟨e0, by omega⟩)
    · rcases Nat.lt_or_ge i M with l | l
      · exact Or.inr (Or.inr (Or.inr ⟨i0, l⟩))
      · obtain rfl : i = M := by omega
        exact Or.inl eM
  · have := ((h.few.resolve_left (by omega)).2 0 a a0 aM.le (by rw [e0]; simp) (by rw [ea]; simp) fun j h1 h2 => inner j h1 (by omega) (by omega)).1 ea
    exact this (Or.inr e0)

/-- **One kind at every inner cut, no pair**: single links between two full cuts.  This too is allowed for all lengths, and `DoorCutsMixedOrder` does not allow it for more than `5 · 10^8` cuts. -/
theorem doorCutsMany_all_ones (M1 : 1 ≤ M) : DoorPairsPattern DoorCutsManyOrder M (fun i => if i = 0 ∨ i = M then .full else .one) ∧ (5 * 10 ^ 8 < M + 1 → ¬ DoorCutsMixedOrder M (fun i => if i = 0 ∨ i = M then .full else .one)) := by
  refine ⟨⟨fun i hi => ?_, doorCutsMany_ones M1 ⟨by simp, by simp⟩ fun i h0 h1 => Or.inr (ite_eq_right (by omega))⟩, fun big h => ?_⟩
  · by_cases h : i = 0 ∨ i = M
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · have r := (h.few.resolve_left (by omega)).1
    rw [Finset.sum_congr rfl fun i _ => show doorCutsMixedOther (if i = 0 ∨ i = M then .full else .one) = 1 by split_ifs <;> rfl, Finset.sum_const, Finset.card_range, smul_eq_mul] at r
    omega

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsMany
