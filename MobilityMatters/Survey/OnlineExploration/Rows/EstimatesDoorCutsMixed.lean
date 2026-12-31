module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorCutsAny

@[expose] public section

/-!
# Online exploration, variant `estimates`: long rows with inner cuts of all kinds, at `ϑ = 2`

Hub task #8036 (continues #8027, `EstimatesDoorCutsAny`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**Item (1) of the task**, long rows with inner cuts that are no pairs, is answered on the positive side for one such cut of any kind, and for more of them if they are rare; it stays open for rows of more than `5 · 10^8` cuts with many of them.
**Item (2)**, a family of parts whose row is no part, is not answered.
**Item (3)**, rails at growth below `23/9`, is answered in part: growth `19/9` is enough for rails of any length.  Below `19/9` it stays open.

*Growth* is the factor from the lower end `o` of the cuts of a row to the lower end of the cuts beside that row.  The words for cuts are those of `EstimatesDoorForced` and `EstimatesDoorEndPort`; the invariant `DoorCutsAnyCosts` is the one of `EstimatesDoorCutsAny`.

## Results

1. **Rows with `2` to `5 · 10^8` cuts of any kinds** keep the invariant `DoorCutsAnyCosts` (`doorCutsMixed_short`), if `(31/10 + 14 N / 10^10) o ≤ 2 H'` for the next cut `H'`.  Before, this was known for `DoorInnerCosts` only, so such rows could not stand below long rows.
2. **Rows with more than `5 · 10^8` cuts, at most one in `2.5 · 10^7` no pair**, keep it too (`DoorCutsMixedRow.good`), if a condition on cuts with three links holds: between such a cut and the next cut that is no pair (with only pairs between them), the port at the other end is not given.
3. **Both together** (`DoorCutsMixedOrder`, `doorCutsMixed_layout`): parts with the bound `9/10 o`, next cut at least `19/10 o`, so growth `19/9`.
   **One inner cut of any kind, at any place, in a row of any length from two cuts on**, with full cuts at the ends and pairs elsewhere, is a case (`doorCutsMixed_single`, `doorCutsMixed_kinds`), and so are rails (`doorCutsMixed_of_rails`).
4. **Nests of any depth, and instances** (`doorCutsMixed_nest`, `doorCutsMixed_tree`, `doorCutsMixed_all_levels`): `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on trees of such rows.  So no family of them proves row E2 at `ϑ = 2` (`doorCutsMixed_no_family`).

## Why it works

Take `o = 1`, links in `[1, 2]`, and count offline twice.

*Runs.*  Cut a long row at its cuts that are no pairs.  Between two of them there is a run of pairs.  Count the side of a tour in a run from the best sides: these cross exactly the parts with `Q_i > 0`.  Who changes the side against them at part `i` loses `|Q_i|`.

*The robot walks, offline walks.*  In a run the robot decides as in `EstimatesDoorCutsAny`, and gains `1/2` for each decision.  New is that the cut behind the run may ask for a port.
Then the robot gives up its last decision, and goes to the side that this port needs.  This costs nothing, whatever offline does (`doorCutsMixed_run_some`).
If the run has no decision, its numbers `|Q_i|` are large in sum, and they pay in the caps.  If both ends of the run are given and do not fit, the robot changes the side once, where `|Q_i|` is least; offline has to change it too (`doorCutsMixed_run_none`).
At a cut that is no pair the robot loses nothing, whatever link it takes (`doorCutsMixed_no_odd`).

*Cuts with three links.*  The robot leaves the part before such a cut by the port with two links.  Offline need not do this.  So if the port at the beginning of the run is given, the robot may have to pay for a change of side that offline does not pay.  This is why the condition is there.

*The other three pairs of tours* gain at each pair cut as in `EstimatesDoorCutsAny`: `6/5`, `1/10` and `-1`.  The number of the row is `A - B + 11/10 N`, where `A` and `B` are the most that a walk and a closed tour can get from the `Q_i`.
In a long row this gain is larger than all that a row that falls apart can save, so the next cut only has to be `9/5 o`, as the frame asks.  The round trips are those of `EstimatesDoorEndPort`, which have no bound on `N`.

*Caps.*  Each run costs at most `3 · 10^9`, and each part has `200` to spare.  This is where `2.5 · 10^7` comes from.

No computation, search or simulation was used, neither in the proofs nor to find them.  The proof of `doorCutsMixed_short` follows `doorEndPort_row`, that of `doorCutsMixed_named` follows `doorEndPort_named`, and those about copies, trees and instances follow `EstimatesDoorCutsAny`.

## Status

`DoorCutsMixedRow` contains: more than `5 · 10^8` cuts, the frame and the links of a row with links in `[o, 2 (1 + 10^-10) o]`, inner parts with two ports, parts with `DoorCutsAnyCosts` and the bound `9/10 o`, `Q = 0` at both ends, at most one cut in `2.5 · 10^7` no pair, and the condition on three links.

| Source | Lean | Status |
|---|---|---|
| (none) one run: sides, costs, decisions, plan | `DoorCutsMixedPath`, `doorCutsMixedFlips`, `doorCutsMixedCount`, `DoorCutsMixedRun` | definitions |
| (none) one part and one pair | `doorCutsMixed_step` | PROVED (hypotheses: `a ≥ 0`, links in `[1, 2 + 2/10^10]`, one of two rules for the robot) |
| (none) changes of side | `doorCutsMixed_flips_nonneg`, `doorCutsMixed_flips_ge` | PROVED (hypotheses: `A ≥ 0`; for the second also `m ≤ A k` in the run, and different ends) |
| (none) a run without and with a decision | `doorCutsMixed_run_none`, `doorCutsMixed_run_some` | PROVED (hypotheses: `A ≥ 0`; if offline is free at the end and the robot is not, then the beginning is not given; for the first the least part and a large sum; for the second a `DoorCutsAnyChoice` with its last decision) |
| (none) **every run has a plan** | `doorCutsMixed_run` | PROVED (hypotheses: `A ≥ 0`; if offline is free at the end and the robot is not, then the beginning is not given) |
| (none) given ports, runs, sides in a run, counts | `doorCutsMixedIn`, `doorCutsMixedOut`, `doorCutsMixedTri`, `DoorCutsMixedSpan`, `doorCutsMixedRel`, `doorCutsMixedNo`, `doorCutsMixedPrev`, `doorCutsMixedLoss` | definitions |
| (none) runs | `DoorCutsMixedSpan.unique`, `DoorCutsMixedSpan.no`, `DoorCutsMixedSpan.prev`, `doorCutsMixed_no_nonneg`, `doorCutsMixed_no_back` | PROVED (hypotheses: `DoorCutsMixedSpan` for the first three; none for the others) |
| (none) from the runs to the row | `doorCutsMixed_sum` | PROVED (hypotheses: the first and the last cut are no pairs, `N > 0`, the claim for each run) |
| (none) sides at a cut and in a run | `doorCutsMixed_sides`, `doorCutsMixed_rel_succ`, `doorCutsMixed_rel_iff`, `doorCutsMixed_rel_aim` | PROVED (hypotheses: `DoorTurnsSides` for the first; pairs join the sides of neighbouring parts for the others) |
| (none) **sides near the best ones** | `doorCutsMixed_base` | PROVED (hypotheses: the first and the last cut are no pairs, `N > 0`, `m` names a part of each run) |
| (none) the sides and the plan of a row | `DoorCutsMixedSides`, `doorCutsMixedLink`, `DoorCutsMixedModes` | definitions |
| (none) **every row has a plan for the sides** | `doorCutsMixed_modes` | PROVED (hypotheses: `o > 0`, `N > 1`, the first cut gives the port before it and has not three links, the last one gives the port behind it, and no run begins at a given port and ends before three links) |
| (none) the price of the walk from a part on | `doorCutsMixedTail` | definition |
| (none) the walk step by step | `doorCutsMixed_tail_step`, `doorCutsMixed_tail` | PROVED (hypotheses: `i < N` for the first; for the second `DoorTurnsLinks`, parts with `DoorInnerCosts`, one port at the end, decisions at pairs only, and links where the robot goes) |
| (none) savings; a pair; **a cut that is no pair** | `doorCutsMixed_save_mono`, `doorCutsMixed_pair_at`, `doorCutsMixed_no_odd`, `doorCutsMixed_no_even` | PROVED (hypotheses: `ω ≤ o` for the first; `ClosedRun` and `DoorEndPortCut` for the others; for the last two also `o > 0`, links in `[o, 2 (1 + 10^-10) o]`, an odd or an even degree, and for the odd one the sides of offline and a link) |
| (none) what a tour gets; the most of it | `doorCutsMixedAim`, `DoorCutsMixedTop` | definitions |
| (none) its value, and the other end | `doorCutsMixed_aim`, `doorCutsMixed_reflect`, `doorCutsMixed_aim_rev`, `doorCutsMixed_back_back`, `doorCutsMixed_sides_back`, `DoorCutsMixedTop.rev` | PROVED (hypotheses: `N > 0` and `Q = 0` at the ends; none; none; `j < N`; `DoorTurnsSides`; `DoorCutsMixedTop`) |
| (none) the most exists; walks and closed tours | `doorCutsMixed_top`, `doorCutsMixed_tops` | PROVED (hypotheses: none for the first; for the second `DoorCutsMixedTop` twice, the first and the last cut are no pairs, `N > 0`, `m` names a part of each run) |
| (none) long rows; a walk and what it keeps; room in the caps | `DoorCutsMixedRow`, `DoorCutsMixedWalk`, `DoorCutsMixedRoom` | definitions |
| (none) the cuts at the ends | `doorCutsMixed_ends` | PROVED (hypothesis: the kind that a cut beside a part with one port has) |
| (none) the walk of a long row | `doorCutsMixed_walk`, `DoorCutsMixedWalk.back` | PROVED (hypotheses for the first: `N > 5 · 10^8`, `o > 0`, `DoorTurnsLinks`, parts with `DoorInnerCosts` and the bound `9/10 o`, one port at the end, `Q = 0` at both ends, the kinds of the first and the last cut, few cuts that are no pairs, the condition on three links in one direction, `DoorCutsMixedTop` twice; for the second a walk of the row read from the other end) |
| (none) first facts on long rows | `DoorCutsMixedRow.pos`, `DoorCutsMixedRow.run`, `DoorCutsMixedRow.known`, `DoorCutsMixedRow.apart`, `DoorCutsMixedRow.caps` | PROVED (hypotheses: `DoorCutsMixedRow`; `ClosedUse` for the second and the fourth; weights in the intervals for the third and the fifth) |
| (none) a pair | `doorCutsMixed_at_pair`, `doorCutsMixed_num_pair`, `doorCutsMixed_pair_even` | PROVED (hypotheses: a pair and a link of it; a pair with links in `[o, 2 (1 + 10^-10) o]`; one of two lower bounds) |
| (none) **the four pairs of tours** | `DoorCutsMixedRow.walk_odd`, `DoorCutsMixedRow.walk_even`, `DoorCutsMixedRow.round_odd`, `DoorCutsMixedRow.round_even` | PROVED (hypotheses: `DoorCutsMixedRow`, weights in the intervals, `ClosedUse`, an odd or an even degree; a walk over links, or a `DoorEndPortRound`, for the third with few single links; `DoorCutsMixedTop` for the last three) |
| (none) the walks of a long row from both ends | `DoorCutsMixedRow.walk`, `DoorCutsMixedRow.other` | PROVED (hypotheses: `DoorCutsMixedRow`, `DoorCutsMixedTop` twice; for the first also `DoorCutsMixedRoom`, the size of the gain, weights in the intervals, `DoorCutsMixedWalk`) |
| (none) **a long row is a part** | `DoorCutsMixedRow.good` | PROVED (hypotheses: `DoorCutsMixedRow`, which contains a next cut of at least `9/5 o`; `H'' ≥ 0`) |
| (none) missed cuts | `doorCutsMixed_V_le` | PROVED (hypothesis: `i + n = N`) |
| (none) **a row with up to `5 · 10^8` cuts of any kinds is a part** | `doorCutsMixed_short` | PROVED (hypotheses: `MissFrame`, `DoorTurnsLinks`, `DoorEndPortCut` at each cut, the kinds of the first and the last cut, parts with `DoorCutsAnyCosts`, `2 ≤ N ≤ 5 · 10^8`, inner parts with two ports, `Q = 0` at both ends, `(31/10 + 14 N / 10^10) o ≤ 2 H'`) |
| (none) names and kinds; the order | `DoorCutsMixedNamed`, `doorCutsMixedOther`, `DoorCutsMixedOrder` | definitions |
| (none) a name for each cut | `doorCutsMixed_named` | PROVED (hypotheses: `MissCut`, names that join like to like at a pair, two ports on one side at least) |
| (none) **the same for the layout of `EstimatesDoorPairs`** | `doorCutsMixed_layout` | PROVED (hypotheses: `DoorPairsLayout`, `DoorCutsMixedOrder (N - 1) k`, next cut at least `19/10 o`, all parts `DoorCutsAnyGood` with the bound `9/10 o`) |
| (none) **one inner cut of any kind**; rails | `doorCutsMixed_single`, `doorCutsMixed_of_rails` | PROVED (hypotheses for the first: `M ≥ 1`, the first cut full or `into`, the last one full or `out`, all inner cuts but `a` pairs, and if `a` has three links, at most `5 · 10^8` cuts or full cuts at both ends; for the second `DoorCutsAnyRails`) |
| (none) nested rows; trees of boxes | `DoorCutsMixedNest`, `DoorCutsMixedTree` | definitions |
| (none) **nested rows are parts** | `doorCutsMixed_nest` | PROVED (hypothesis: `DoorCutsMixedNest`) |
| (none) ports; copies | `DoorCutsMixedNest.mem`, `DoorCutsMixedNest.copy` | PROVED (hypothesis: `DoorCutsMixedNest`; for the second the copy has the same links and intervals) |
| (none) older trees; their nested rows | `DoorCutsMixedTree.pairs`, `DoorCutsMixedTree.box` | PROVED (hypothesis: `DoorCutsMixedTree`; for the first also `H ≤ H₁`) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorCutsMixed_tree` | PROVED (hypothesis: `DoorCutsMixedTree`, which contains the order, the bounds `9/10 o` and the growth `19/10 o`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsMixed_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) **every depth** | `doorCutsMixed_all_levels` | PROVED (hypothesis: `DoorPairsPattern DoorCutsMixedOrder (ℓ n) (z n)` for all `n`) |
| (none) the kinds of a row with one inner cut `m` | `doorCutsMixedKinds` | definition |
| (none) they are allowed | `doorCutsMixed_kinds` | PROVED (hypothesis: `M ≥ 1`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows with more than `5 · 10^8` cuts in which more than one cut in `2.5 · 10^7` is no pair (the two at the ends count).  For `DoorInnerCosts` alone, `EstimatesDoorEndPort` covers up to `1.5 · 10^9` cuts of any kinds, but such rows are not shown to keep the stronger invariant.
- Rows with more than `5 · 10^8` cuts in which a cut with three links and a cut that gives the port on the side towards it (`one` or `into` before it, `one` or `out` behind it) have only pairs between them.  With one inner cut this happens only if that cut has three links and the first cut is `into` or the last one `out`.
- Item (2): no family of parts for `DoorInnerCosts` whose row is no part, for growth where one cut is one.
- Item (3): rows of this file, rails among them, at growth below `19/9` (parts with bounds above `9/10 o`, or a next cut below `19/10 o`).  The theorems on single rows ask for less (`doorCutsMixed_short`: parts up to `o`; `DoorCutsMixedRow.good`: a next cut of `9/5 o`), but nests and trees are not built from them.  It is not shown that this growth is needed.
- Parts that satisfy `DoorInnerCosts` but not the stronger caps, as parts of these rows.
- Rows of one cut, but for a single link between two nodes.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constants `2 - 1/(1.5 · 10^11)`, `9/10`, `19/10`, `5 · 10^8` and `2.5 · 10^7` are not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsMixed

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

/-! ## One run of pairs, in numbers -/

section Runs

/-- **One part and the pair cut behind it**, with the sides counted from the best ones: `x`, `x'` are the sides of the robot before and behind the part, `y`, `y'` those of offline, and who changes the side at the part loses `a`.
`u`, `v` are what it is worth that both are on the same side.  Either the robot stays, or it may do both and gains `e`. -/
theorem doorCutsMixed_step {a u v e : ℝ} {x x' y y' : Bool} {z : Bool → ℝ} (a0 : 0 ≤ a) (hz : ∀ b, 1 ≤ z b ∧ z b ≤ 2 + 2 / 10000000000)
    (h : (v ≤ u + 1 ∧ v ≤ a + 1 ∧ -u ≤ a ∧ x' = x ∧ e = 0) ∨ (v ≤ u + 1 / 2 ∧ a + v ≤ 1 / 2 ∧ a ≤ u ∧ (e = 0 ∨ e = 1 / 2 ∧ (z x' ≤ 3 / 2 ∨ 3 / 2 ≤ z !x')))) :
    e + (if x = x' then 0 else a) + (if x' = y' then v else 0) ≤ (if x = y then u else 0) + (if y = y' then 0 else a) + (2 * z y' - z x') + 2 / 10000000000 := by
  obtain ⟨f1, f2⟩ := hz false
  obtain ⟨t1, t2⟩ := hz true
  rcases h with ⟨h1, h2, h3, rfl, rfl⟩ | ⟨h1, h2, h3, rfl | ⟨rfl, h4⟩⟩
  · cases x' <;> cases y <;> cases y' <;> simp <;> linarith
  · cases x <;> cases x' <;> cases y <;> cases y' <;> simp <;> linarith
  · cases x <;> cases x' <;> cases y <;> cases y' <;> simp only [Bool.not_true, Bool.not_false] at h4 <;> simp <;> rcases h4 with h4 | h4 <;> linarith

/-- **The sides of the robot in a run** of the parts `0, …, n` with pair cuts between them, counted from the best sides: it enters part `k` at `X k` and leaves it at `X (k + 1)`.
At the parts with `I` it decides by the link that it sees, at the parts with `Z k = some v` it goes to the side `v`, at the others it stays on its side. -/
structure DoorCutsMixedPath (n : ℕ) (I : ℕ → Bool) (Z : ℕ → Option Bool) (e : Bool) (z : ℕ → Bool → ℝ) (X : ℕ → Bool) : Prop where
  start : X 0 = e
  keep : ∀ k ≤ n, I k = false → Z k = none → X (k + 1) = X k
  set : ∀ k ≤ n, ∀ v, Z k = some v → X (k + 1) = v
  look : ∀ k ≤ n, I k = true → z k (X (k + 1)) ≤ 3 / 2 ∨ 3 / 2 ≤ z k !X (k + 1)

/-- What the changes of side cost. -/
noncomputable def doorCutsMixedFlips (A : ℕ → ℝ) (n : ℕ) (X : ℕ → Bool) : ℝ := ∑ k ∈ Finset.range (n + 1), if X k = X (k + 1) then 0 else A k

/-- The number of decisions. -/
noncomputable def doorCutsMixedCount (n : ℕ) (I : ℕ → Bool) : ℝ := ∑ k ∈ Finset.range (n + 1), if I k = true then (1 : ℝ) else 0

/-- **What a plan for a run has to do.**  `fe` and `fx` are the sides at which the run has to begin and to end, if they are given; if `ox`, then offline has to end at `fx` too.  `i` is one part of the run. -/
structure DoorCutsMixedRun (A : ℕ → ℝ) (n : ℕ) (fe fx : Option Bool) (ox : Bool) (I : ℕ → Bool) (Z : ℕ → Option Bool) (e : Bool) (i : ℕ) : Prop where
  mem : i ≤ n
  start : ∀ x, fe = some x → e = x
  stop : Z n = fx
  dec : ∀ k, I k = true → k < n ∧ Z k = none
  big : 200 * ((n : ℝ) + 1) + A i ≤ ∑ k ∈ Finset.range (n + 1), A k + 5000000000 * doorCutsMixedCount n I + 3000000000
  few : doorCutsMixedCount n I * 1000000 ≤ n
  gain : ∀ (z : ℕ → Bool → ℝ) (X Y : ℕ → Bool), (∀ k < n, ∀ b, 1 ≤ z k b ∧ z k b ≤ 2 + 2 / 10000000000) → DoorCutsMixedPath n I Z e z X → (∀ x, fe = some x → Y 0 = x) → (ox = true → ∀ v, fx = some v → Y (n + 1) = v) →
    doorCutsMixedCount n I / 2 + doorCutsMixedFlips A n X ≤ doorCutsMixedFlips A n Y + ∑ k ∈ Finset.range n, (2 * z k (Y (k + 1)) - z k (X (k + 1))) + n * (2 / 10000000000) ∧
      doorCutsMixedFlips A n X ≤ doorCutsMixedFlips A n Y + 20000 * (doorCutsMixedCount n I + 1)

variable {A : ℕ → ℝ} {n : ℕ} {fe fx : Option Bool} {ox : Bool}

theorem doorCutsMixed_flips_nonneg (A0 : ∀ k, 0 ≤ A k) (X : ℕ → Bool) : 0 ≤ doorCutsMixedFlips A n X := Finset.sum_nonneg fun k _ => by split_ifs; exacts [le_rfl, A0 k]

/-- Who begins and ends on different sides changes the side at least once. -/
theorem doorCutsMixed_flips_ge (A0 : ∀ k, 0 ≤ A k) {m : ℝ} (hm : ∀ k ≤ n, m ≤ A k) {Y : ℕ → Bool} (h : Y 0 ≠ Y (n + 1)) : m ≤ doorCutsMixedFlips A n Y := by
  obtain ⟨k, hk, ne⟩ : ∃ k ≤ n, Y k ≠ Y (k + 1) := by
    by_contra c
    push Not at c
    have : ∀ k ≤ n + 1, Y 0 = Y k := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun hk => (ih (by omega)).trans (c k (by omega))
    exact h (this _ le_rfl)
  have := Finset.single_le_sum (f := fun k => if Y k = Y (k + 1) then 0 else A k) (fun k _ => by split_ifs; exacts [le_rfl, A0 k]) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  simp only [ne, ite_false] at this
  exact (hm k hk).trans this

/-- **A run without a decision**: the robot changes the side at most once, where this is cheapest, and only if offline has to do so too. -/
theorem doorCutsMixed_run_none (A0 : ∀ k, 0 ≤ A k) (hox : ox = false → fx ≠ none → fe = none) {i : ℕ} (hi : i ≤ n) (least : ∀ k ≤ n, A i ≤ A k) (big : 200 * ((n : ℝ) + 1) + A i ≤ ∑ k ∈ Finset.range (n + 1), A k + 3000000000) :
    ∃ Z e, DoorCutsMixedRun A n fe fx ox (fun _ => false) Z e i := by
  have cnt : doorCutsMixedCount n (fun _ => false) = 0 := by simp [doorCutsMixedCount]
  have links : ∀ (z : ℕ → Bool → ℝ) (X Y : ℕ → Bool), (∀ k < n, ∀ b, 1 ≤ z k b ∧ z k b ≤ 2 + 2 / 10000000000) → 0 ≤ ∑ k ∈ Finset.range n, (2 * z k (Y (k + 1)) - z k (X (k + 1))) + n * (2 / 10000000000) := fun z X Y hz => by
    have : ∑ _k ∈ Finset.range n, (-(2 / 10000000000 : ℝ)) ≤ ∑ k ∈ Finset.range n, (2 * z k (Y (k + 1)) - z k (X (k + 1))) := Finset.sum_le_sum fun k hk => by
      have hk := Finset.mem_range.1 hk
      linarith [(hz k hk (Y (k + 1))).1, (hz k hk (X (k + 1))).2]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have fin : ∀ Z e, (∀ x, fe = some x → e = x) → Z n = fx → (∀ z X Y, DoorCutsMixedPath n (fun _ => false) Z e z X → (∀ x, fe = some x → Y 0 = x) → (ox = true → ∀ v, fx = some v → Y (n + 1) = v) → doorCutsMixedFlips A n X ≤ doorCutsMixedFlips A n Y) →
      DoorCutsMixedRun A n fe fx ox (fun _ => false) Z e i := fun Z e h1 h2 h3 => by
    refine ⟨hi, h1, h2, fun k h => by simp at h, by rw [cnt]; linarith, by rw [cnt]; simp, fun z X Y hz hX y1 y2 => ?_⟩
    have a := h3 z X Y hX y1 y2
    have b := links z X Y hz
    rw [cnt]
    constructor <;> linarith
  by_cases c : ∃ x v, fe = some x ∧ fx = some v ∧ x ≠ v
  · obtain ⟨x, v, rfl, rfl, ne⟩ := c
    have hox : ox = true := by cases ox; exacts [absurd (hox rfl (by simp)) (by simp), rfl]
    refine ⟨fun k => if k = n ∨ k = i then some v else none, x, fin _ _ (fun y h => by simpa using h) (by simp) fun z X Y hX y1 y2 => ?_⟩
    have low := doorCutsMixed_flips_ge (Y := Y) A0 least (by rw [y1 x rfl, y2 hox v rfl]; exact ne)
    refine le_trans ?_ low
    have pre : ∀ k ≤ i, X k = x := fun k => by
      induction k with
      | zero => exact fun _ => hX.start
      | succ k ih => exact fun hk => (hX.keep k (by omega) rfl (by simp; omega)).trans (ih (by omega))
    have post : ∀ k, i < k → k ≤ n + 1 → X k = v := fun k => by
      induction k with
      | zero => exact fun h => absurd h (by omega)
      | succ k ih =>
        intro h1 h2
        by_cases hk : k = n ∨ k = i
        · exact hX.set k (by omega) v (by simp [hk])
        · exact (hX.keep k (by omega) rfl (by simp [hk])).trans (ih (by omega) (by omega))
    unfold doorCutsMixedFlips
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega)) fun k hk hn => ite_eq_left ?_]
    · split_ifs; exacts [A0 i, le_rfl]
    · have hk := Finset.mem_range.1 hk
      rcases Nat.lt_or_gt_of_ne hn with l | l
      · rw [pre k (by omega), pre (k + 1) (by omega)]
      · rw [post k (by omega) (by omega), post (k + 1) (by omega) (by omega)]
  · refine ⟨fun k => if k = n then fx else none, fe.getD (fx.getD false), fin _ _ (fun x h => by simp [h]) (by simp) fun z X Y hX _ _ => ?_⟩
    have all : ∀ k ≤ n, X k = fe.getD (fx.getD false) := fun k => by
      induction k with
      | zero => exact fun _ => hX.start
      | succ k ih => exact fun hk => (hX.keep k (by omega) rfl (by simp; omega)).trans (ih (by omega))
    have last : X (n + 1) = fe.getD (fx.getD false) := by
      rcases hfx : fx with _ | v
      · rw [← hfx]; exact (hX.keep n le_rfl rfl (by simp [hfx])).trans (all n le_rfl)
      · rw [hX.set n le_rfl v (by simp [hfx])]
        rcases hfe : fe with _ | x
        · rfl
        · by_contra ne
          exact c ⟨x, v, hfe, hfx, fun e => ne (by simp [e])⟩
    have z0 : doorCutsMixedFlips A n X = 0 := Finset.sum_eq_zero fun k hk => ite_eq_left (by
      have hk := Finset.mem_range.1 hk
      rw [all k (by omega)]
      rcases Nat.lt_or_ge k n with l | l
      · rw [all (k + 1) (by omega)]
      · obtain rfl : k = n := by omega
        exact last.symm)
    rw [z0]
    exact doorCutsMixed_flips_nonneg A0 Y

/-- **A run with a decision.**  If the run has to end on a given side, the last decision is given up: there the robot goes to that side.  This costs nothing, whatever offline does. -/
theorem doorCutsMixed_run_some (A0 : ∀ k, 0 ≤ A k) {J : ℕ → Bool} {u : ℕ → ℝ} {W : ℝ} (ch : DoorCutsAnyChoice (fun j => A (j - 1)) n J u W) {j : ℕ} (hj : j < n) (hJ : J (j + 1) = true) (last : ∀ k < n, J (k + 1) = true → k ≤ j)
    {i : ℕ} (hi : i ≤ n) (big : 200 * ((n : ℝ) + 1) + A i ≤ ∑ k ∈ Finset.range (n + 1), A k + 2500000000 * W + 300000000) : ∃ I Z e, DoorCutsMixedRun A n fe fx ox I Z e i := by
  obtain ⟨I, hI⟩ : ∃ I : ℕ → Bool, ∀ {k}, I k = true ↔ k < n ∧ J (k + 1) = true ∧ (fx = none ∨ k ≠ j) := ⟨fun k => decide (k < n) && J (k + 1) && (fx.isNone || decide (k ≠ j)), fun {k} => by simp [and_assoc]⟩
  let Z : ℕ → Option Bool := fun k => if k = n ∨ k = j then fx else none
  have cnt : W - 1 ≤ doorCutsMixedCount n I ∧ doorCutsMixedCount n I ≤ W := by
    have e : doorCutsMixedCount n I = ∑ k ∈ Finset.range n, if I k = true then (1 : ℝ) else 0 := by
      unfold doorCutsMixedCount
      rw [Finset.sum_range_succ, ite_eq_right (by rw [hI]; exact fun h => absurd h.1 (lt_irrefl _)), add_zero]
    have one : ∑ k ∈ Finset.range n, (if k = j then (1 : ℝ) else 0) = 1 := by rw [Finset.sum_ite_eq' _ j, ite_eq_left (Finset.mem_range.2 hj)]
    rw [e, ch.count]
    constructor
    · rw [sub_le_iff_le_add]
      refine le_trans ?_ (add_le_add le_rfl one.le)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      by_cases a : J (k + 1) = true
      · by_cases b : k = j
        · rw [ite_eq_left a, ite_eq_left b]
          have : (0 : ℝ) ≤ if I k = true then 1 else 0 := by split_ifs <;> norm_num
          linarith
        · rw [ite_eq_left a, ite_eq_left (hI.2 ⟨hk, a, Or.inr b⟩), ite_eq_right b, add_zero]
      · rw [ite_eq_right a]; exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · refine Finset.sum_le_sum fun k hk => ?_
      by_cases a : J (k + 1) = true
      · rw [ite_eq_left a]; split_ifs <;> norm_num
      · rw [ite_eq_right a, ite_eq_right fun h => a (hI.1 h).2.1]
  have few := ch.few
  have W1 : 1 ≤ W := by
    rw [ch.count]
    have := Finset.single_le_sum (f := fun k => if J (k + 1) = true then (1 : ℝ) else 0) (fun k _ => by split_ifs <;> norm_num) (Finset.mem_range.2 hj)
    simpa only [hJ, ite_true] using this
  refine ⟨I, Z, fe.getD false, hi, fun x h => by simp [h], by simp [Z], fun k h => ?_, by linarith [cnt.1], by linarith [cnt.2], fun z X Y hz hX _ _ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hI.1 h
    refine ⟨h1, ?_⟩
    simp only [Z]
    split_ifs with c
    · exact h3.resolve_right fun h => h (c.resolve_left h1.ne)
    · rfl
  · -- behind the last decision the robot stays
    have stay : ∀ k < n, J (k + 1) = false → X (k + 1) = X k := fun k hk h => hX.keep k hk.le (by rw [← Bool.not_eq_true, hI, h]; simp) (ite_eq_right fun c => by
      rcases c with c | c
      · omega
      · rw [c, hJ] at h; cases h)
    have fine : X (n + 1) = X n := by
      rcases hfx : fx with _ | v
      · exact hX.keep n le_rfl (by rw [← Bool.not_eq_true, hI]; simp) (by simp [Z, hfx])
      · have post : ∀ k, j < k → k ≤ n → X k = v := fun k => by
          induction k with
          | zero => exact fun h => absurd h (by omega)
          | succ k ih =>
            intro h1 h2
            by_cases c : k = j
            · exact hX.set k (by omega) v (by simp [Z, c, hfx])
            · refine (stay k (by omega) ?_).trans (ih (by omega) (by omega))
              rw [← Bool.not_eq_true]
              exact fun h => by have := last k (by omega) h; omega
        rw [post n hj le_rfl]
        exact hX.set n le_rfl v (by simp [Z, hfx])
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
      linarith [cnt.1, doorCutsMixed_flips_nonneg (n := n) A0 Y]

/-- **Every run has a plan.** -/
theorem doorCutsMixed_run (A0 : ∀ k, 0 ≤ A k) (n : ℕ) (fe fx : Option Bool) {ox : Bool} (hox : ox = false → fx ≠ none → fe = none) : ∃ I Z e i, DoorCutsMixedRun A n fe fx ox I Z e i := by
  obtain ⟨J, u, W, ch, hs⟩ := doorCutsAny_choice (a := fun j => A (j - 1)) (fun j => A0 _) n
  simp only [Nat.add_sub_cancel] at hs
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image (Finset.range (n + 1)) A ⟨0, by simp⟩
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have least : ∀ k ≤ n, A i ≤ A k := fun k hk => least k (Finset.mem_range.2 (by omega))
  have W0 : 0 ≤ W := by rw [ch.count]; exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  have big : 200 * ((n : ℝ) + 1) + A i ≤ ∑ k ∈ Finset.range (n + 1), A k + 2500000000 * W + 300000000 := by
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · obtain rfl : i = 0 := by omega
      simp; linarith
    · have c := Finset.card_nsmul_le_sum (Finset.range (n + 1)) A (A i) fun k hk => least k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [Finset.card_range, nsmul_eq_mul] at c
      push_cast at c
      have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
      have := mul_le_mul_of_nonneg_right n1 (A0 i)
      have s := Finset.sum_range_succ A n
      have := A0 n
      linarith
  by_cases c : ∃ k < n, J (k + 1) = true
  · obtain ⟨j, hj, top⟩ := Finset.exists_max_image ((Finset.range n).filter fun k => J (k + 1) = true) id (by obtain ⟨k, h1, h2⟩ := c; exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩⟩)
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    obtain ⟨I, Z, e, h⟩ := doorCutsMixed_run_some (fe := fe) (fx := fx) (ox := ox) A0 ch (Finset.mem_range.1 j1) j2 (fun k h1 h2 => top k (Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩)) hi big
    exact ⟨I, Z, e, i, h⟩
  · push Not at c
    have : W = 0 := by rw [ch.count]; exact Finset.sum_eq_zero fun k hk => ite_eq_right (c k (Finset.mem_range.1 hk))
    rw [this] at big
    obtain ⟨Z, e, h⟩ := doorCutsMixed_run_none (fe := fe) (fx := fx) (ox := ox) A0 hox hi least (by linarith)
    exact ⟨_, Z, e, i, h⟩

end Runs
/-! ## The runs of a row -/

section Kinds

/-- The port at which a cut lets everybody enter the part behind it, if there is only one. -/
def doorCutsMixedIn : DoorTurnsKind → Option Bool
  | .cut (.one _ b) => some b
  | .into v => some v
  | _ => none

/-- The port at which the robot leaves the part before a cut, if it has no choice.  At a cut with three links it takes the port with two links; offline need not do this. -/
def doorCutsMixedOut : DoorTurnsKind → Option Bool
  | .cut (.one a _) => some a
  | .cut (.three u _) => some !u
  | .out u => some u
  | _ => none

/-- A cut with three links. -/
def doorCutsMixedTri : DoorTurnsKind → Bool
  | .cut (.three _ _) => true
  | _ => false

/-- **A run**: the parts `s + 1, …, s + 1 + n` between two neighbouring cuts `s` and `s + 1 + n` that are no pairs. -/
structure DoorCutsMixedSpan (N : ℕ) (κ : ℕ → DoorTurnsKind) (s n : ℕ) : Prop where
  lt : s + 1 + n < N
  fore : κ s ≠ .cut .pair
  aft : κ (s + 1 + n) ≠ .cut .pair
  pair : ∀ k < n, κ (s + 1 + k) = .cut .pair

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {Q : ℕ → ℝ} {o : ℝ} {l r l' r' : ℕ → Bool} {c : Bool}

theorem DoorCutsMixedSpan.unique {s n m : ℕ} (h : DoorCutsMixedSpan N κ s n) (h' : DoorCutsMixedSpan N κ s m) : n = m := by
  rcases Nat.lt_trichotomy n m with l | l | l
  · exact absurd (h'.pair n l) h.aft
  · exact l
  · exact absurd (h.pair m l) h'.aft

/-- **What holds in every run holds for the whole row.** -/
theorem doorCutsMixed_sum (first : κ 0 ≠ .cut .pair) (last : κ (N - 1) ≠ .cut .pair) (N0 : 0 < N) {f : ℕ → ℝ} (h : ∀ s n, DoorCutsMixedSpan N κ s n → ∑ k ∈ Finset.range (n + 1), f (s + 1 + k) ≤ 0) : ∑ j ∈ Finset.Ico 1 N, f j ≤ 0 := by
  classical
  have key : ∀ d s, s < N → κ s ≠ .cut .pair → N - 1 - s ≤ d → ∑ j ∈ Finset.Ico (s + 1) N, f j ≤ 0 := fun d => by
    induction d with
    | zero => intro s h1 _ h3; rw [Finset.Ico_eq_empty (by omega)]; simp
    | succ d ih =>
      intro s h1 h2 h3
      by_cases e : s = N - 1
      · rw [Finset.Ico_eq_empty (by omega)]; simp
      · have ex : ∃ n, κ (s + 1 + n) ≠ .cut .pair := ⟨N - 1 - (s + 1), by rwa [show s + 1 + (N - 1 - (s + 1)) = N - 1 by omega]⟩
        have low : Nat.find ex ≤ N - 1 - (s + 1) := Nat.find_min' ex (by rwa [show s + 1 + (N - 1 - (s + 1)) = N - 1 by omega])
        obtain ⟨n, hn⟩ : ∃ n, n = Nat.find ex := ⟨_, rfl⟩
        rw [← hn] at low
        have X : DoorCutsMixedSpan N κ s n := ⟨by omega, h2, by rw [hn]; exact Nat.find_spec ex, fun k hk => by have := Nat.find_min ex (hn ▸ hk); simpa using this⟩
        have a := h s n X
        have b := ih (s + 1 + n) X.lt X.aft (by omega)
        rw [← Finset.sum_Ico_consecutive f (show s + 1 ≤ s + 1 + n + 1 by omega) (show s + 1 + n + 1 ≤ N by have := X.lt; omega), Finset.sum_Ico_eq_sum_range, show s + 1 + n + 1 - (s + 1) = n + 1 by omega]
        linarith
  exact key N 0 N0 first (by omega)

/-- The sides of a tour at one cut. -/
theorem doorCutsMixed_sides (T : DoorTurnsSides N κ c l r) {i : ℕ} (hi : i < N) :
    (κ i = .cut .pair → l (i + 1) = r i) ∧ (∀ b, doorCutsMixedIn (κ i) = some b → l (i + 1) = (c && b)) ∧ ∀ a, doorCutsMixedTri (κ i) = false → doorCutsMixedOut (κ i) = some a → r i = (c && a) := by
  obtain ⟨t1, t2, t3, t4⟩ := T i hi
  refine ⟨fun h => (t2 h).symm, fun b h => ?_, fun a h0 h => ?_⟩
  · rcases hk : κ i with (⟨a, b'⟩ | _ | ⟨u, v⟩ | _) | v | u <;> rw [hk] at h <;> simp only [doorCutsMixedIn, Option.some.injEq, reduceCtorEq] at h
    · rw [← h]; exact (t1 a b' hk).2
    · rw [← h]; exact t3 v hk
  · rcases hk : κ i with (⟨a', b'⟩ | _ | ⟨u, v⟩ | _) | v | u <;> rw [hk] at h h0 <;> simp only [doorCutsMixedOut, doorCutsMixedTri, Option.some.injEq, reduceCtorEq] at h h0
    · rw [← h]; exact (t1 a' b' hk).1
    · rw [← h]; exact t4 u hk

/-- The sides of a tour in a run, counted from the best sides: `k ≤ n` is where it enters part `s + 1 + k`, and `n + 1` where it leaves the last part. -/
noncomputable def doorCutsMixedRel (Q : ℕ → ℝ) (l r : ℕ → Bool) (s n k : ℕ) : Bool := if k ≤ n then l (s + 1 + k) ^^ doorCutsAnyBest Q (s + 1 + k) else r (s + 1 + n) ^^ doorCutsAnyBest Q (s + 1 + n + 1)

/-- Where it leaves a part. -/
theorem doorCutsMixed_rel_succ {s n : ℕ} (h : ∀ k < n, l (s + 1 + k + 1) = r (s + 1 + k)) {k : ℕ} (hk : k ≤ n) : doorCutsMixedRel Q l r s n (k + 1) = (r (s + 1 + k) ^^ doorCutsAnyBest Q (s + 1 + k + 1)) := by
  unfold doorCutsMixedRel
  rcases hk.eq_or_lt with rfl | hk
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega), ← h k hk]; rfl

/-- It stays on its side exactly if it crosses the part as the best sides do. -/
theorem doorCutsMixed_rel_iff {s n : ℕ} (h : ∀ k < n, l (s + 1 + k + 1) = r (s + 1 + k)) {k : ℕ} (hk : k ≤ n) : doorCutsMixedRel Q l r s n k = doorCutsMixedRel Q l r s n (k + 1) ↔ (l (s + 1 + k) = r (s + 1 + k) ↔ ¬ 0 < Q (s + 1 + k)) := by
  rw [doorCutsMixed_rel_succ h hk]
  unfold doorCutsMixedRel
  rw [ite_eq_left hk, doorCutsAnyBest]
  by_cases q : 0 < Q (s + 1 + k) <;> cases l (s + 1 + k) <;> cases r (s + 1 + k) <;> cases doorCutsAnyBest Q (s + 1 + k) <;> simp [q]

/-- The number `Q` that it gets there. -/
theorem doorCutsMixed_rel_aim {s n : ℕ} (h : ∀ k < n, l (s + 1 + k + 1) = r (s + 1 + k)) {k : ℕ} (hk : k ≤ n) :
    (if l (s + 1 + k) = r (s + 1 + k) then 0 else Q (s + 1 + k)) = max (Q (s + 1 + k)) 0 - if doorCutsMixedRel Q l r s n k = doorCutsMixedRel Q l r s n (k + 1) then 0 else |Q (s + 1 + k)| := by
  have e := doorCutsMixed_rel_iff (Q := Q) h hk
  by_cases q : 0 < Q (s + 1 + k)
  · rw [max_eq_left q.le, abs_of_pos q]
    by_cases d : l (s + 1 + k) = r (s + 1 + k)
    · rw [ite_eq_left d, ite_eq_right (by rw [e]; simp [d, q])]; ring
    · rw [ite_eq_right d, ite_eq_left (by rw [e]; simp [d, q])]; ring
  · rw [max_eq_right (not_lt.1 q), abs_of_nonpos (not_lt.1 q)]
    by_cases d : l (s + 1 + k) = r (s + 1 + k)
    · rw [ite_eq_left d, ite_eq_left (by rw [e]; simp [d, q])]; ring
    · rw [ite_eq_right d, ite_eq_right (by rw [e]; simp [d, q])]; ring

/-- `1` for a cut that is no pair. -/
noncomputable def doorCutsMixedNo (κ : DoorTurnsKind) : ℝ := open Classical in if κ = .cut .pair then 0 else 1

/-- A run has one such cut behind its parts. -/
theorem DoorCutsMixedSpan.no {s n : ℕ} (h : DoorCutsMixedSpan N κ s n) : ∑ k ∈ Finset.range (n + 1), doorCutsMixedNo (κ (s + 1 + k)) = 1 := by
  unfold doorCutsMixedNo
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => ite_eq_left (h.pair k (Finset.mem_range.1 hk)), zero_add]
  exact ite_eq_right h.aft

theorem doorCutsMixed_no_nonneg (κ : DoorTurnsKind) : 0 ≤ doorCutsMixedNo κ := by unfold doorCutsMixedNo; split_ifs <;> norm_num

/-- The cut before part `j` that begins its run. -/
noncomputable def doorCutsMixedPrev (κ : ℕ → DoorTurnsKind) (j : ℕ) : ℕ := open Classical in Nat.findGreatest (fun s => κ s ≠ .cut .pair) (j - 1)

theorem DoorCutsMixedSpan.prev {s n : ℕ} (h : DoorCutsMixedSpan N κ s n) {k : ℕ} (hk : k ≤ n) : doorCutsMixedPrev κ (s + 1 + k) = s := by
  classical
  unfold doorCutsMixedPrev
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by omega, fun _ => h.fore, fun m h1 h2 => ?_⟩
  have := h.pair (m - (s + 1)) (by omega)
  rw [show s + 1 + (m - (s + 1)) = m by omega] at this
  exact fun c => c this

/-- What a tour loses at most against the best sides, if it changes the side in each run at most once, at the part `m s` of the run behind the cut `s`. -/
noncomputable def doorCutsMixedLoss (N : ℕ) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (m : ℕ → ℕ) : ℝ := ∑ j ∈ Finset.Ico 1 N, if j = m (doorCutsMixedPrev κ j) then |Q j| else 0

/-- **There are sides that lose no more**, for a walk and for a closed tour. -/
theorem doorCutsMixed_base (c : Bool) (first : κ 0 ≠ .cut .pair) (last : κ (N - 1) ≠ .cut .pair) (N0 : 0 < N) {m : ℕ → ℕ} (hm : ∀ s n, DoorCutsMixedSpan N κ s n → ∃ k ≤ n, m s = s + 1 + k) :
    ∃ l r, DoorTurnsSides N κ c l r ∧ ∑ j ∈ Finset.Ico 1 N, max (Q j) 0 - doorCutsMixedLoss N κ Q m ≤ ∑ j ∈ Finset.Ico 1 N, if l j = r j then 0 else Q j := by
  classical
  let G := doorCutsAnyBest Q
  -- the sides given at the two ends of a run
  let α : ℕ → Option Bool := fun s => (doorCutsMixedIn (κ s)).map fun b => (c && b) ^^ G (s + 1)
  let β : ℕ → Option Bool := fun t => if doorCutsMixedTri (κ t) = true then none else (doorCutsMixedOut (κ t)).map fun a => (c && a) ^^ G (t + 1)
  have next : ∀ s, ∃ t, ∀ n, DoorCutsMixedSpan N κ s n → t = s + 1 + n := fun s => by
    by_cases h : ∃ n, DoorCutsMixedSpan N κ s n
    · obtain ⟨n, h⟩ := h
      exact ⟨s + 1 + n, fun n' h' => by rw [h.unique h']⟩
    · exact ⟨0, fun n h' => absurd ⟨n, h'⟩ h⟩
  choose nx hnx using next
  let x : ℕ → Bool := fun s => (α s).getD ((β (nx s)).getD false)
  let v : ℕ → Bool := fun s => (β (nx s)).getD (x s)
  let l : ℕ → Bool := fun j => if j = N then (c && (doorCutsMixedIn (κ (N - 1))).getD false) else (if j ≤ m (doorCutsMixedPrev κ j) then x (doorCutsMixedPrev κ j) else v (doorCutsMixedPrev κ j)) ^^ G j
  let r : ℕ → Bool := fun j => if j = 0 then (c && (doorCutsMixedOut (κ 0)).getD false) else (if j < m (doorCutsMixedPrev κ j) then x (doorCutsMixedPrev κ j) else v (doorCutsMixedPrev κ j)) ^^ G (j + 1)
  have hl : ∀ {s n}, DoorCutsMixedSpan N κ s n → ∀ k ≤ n, l (s + 1 + k) = ((if s + 1 + k ≤ m s then x s else v s) ^^ G (s + 1 + k)) := fun {s n} h k hk => by
    simp only [l, h.prev hk, show s + 1 + k ≠ N by have := h.lt; omega, ite_false]
  have hr : ∀ {s n}, DoorCutsMixedSpan N κ s n → ∀ k ≤ n, r (s + 1 + k) = ((if s + 1 + k < m s then x s else v s) ^^ G (s + 1 + k + 1)) := fun {s n} h k hk => by
    simp only [r, h.prev hk, show s + 1 + k ≠ 0 by omega, ite_false]
  -- every part lies in a run
  have ex : ∀ s < N - 1, κ s ≠ .cut .pair → ∃ n, DoorCutsMixedSpan N κ s n := fun s hs h2 => by
    have ex : ∃ n, κ (s + 1 + n) ≠ .cut .pair := ⟨N - 1 - (s + 1), by rwa [show s + 1 + (N - 1 - (s + 1)) = N - 1 by omega]⟩
    have low : Nat.find ex ≤ N - 1 - (s + 1) := Nat.find_min' ex (by rwa [show s + 1 + (N - 1 - (s + 1)) = N - 1 by omega])
    exact ⟨Nat.find ex, by omega, h2, Nat.find_spec ex, fun k hk => by have := Nat.find_min ex hk; simpa using this⟩
  have within : ∀ j, 0 < j → j < N → ∃ s n k, DoorCutsMixedSpan N κ s n ∧ k ≤ n ∧ j = s + 1 + k := fun j j0 jN => by
    have h1 : κ (doorCutsMixedPrev κ j) ≠ .cut .pair := Nat.findGreatest_spec (P := fun s => κ s ≠ .cut .pair) (Nat.zero_le _) first
    have h2 : doorCutsMixedPrev κ j ≤ j - 1 := Nat.findGreatest_le _
    obtain ⟨n, hn⟩ := ex _ (by omega) h1
    refine ⟨_, n, j - (doorCutsMixedPrev κ j + 1), hn, ?_, by omega⟩
    by_contra c
    exact Nat.findGreatest_is_greatest (P := fun s => κ s ≠ .cut .pair) (n := j - 1) (k := doorCutsMixedPrev κ j + 1 + n) (by unfold doorCutsMixedPrev; omega) (by omega) hn.aft
  -- behind a cut that is no pair
  have enter : ∀ i < N, ∀ b, doorCutsMixedIn (κ i) = some b → l (i + 1) = (c && b) := fun i hi b h => by
    by_cases e : i = N - 1
    · subst e
      simp only [l, show N - 1 + 1 = N by omega, ite_true, h, Option.getD_some]
    · have np : κ i ≠ .cut .pair := fun e => by rw [e] at h; simp [doorCutsMixedIn] at h
      obtain ⟨n, hn⟩ := ex i (by omega) np
      obtain ⟨k, -, e⟩ := hm i n hn
      have := hl hn 0 (Nat.zero_le _)
      rw [add_zero, ite_eq_left (by omega)] at this
      rw [this]
      simp only [x, α, h, Option.map_some, Option.getD_some, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have leave : ∀ i < N, ∀ a, doorCutsMixedTri (κ i) = false → doorCutsMixedOut (κ i) = some a → r i = (c && a) := fun i hi a h0 h => by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · simp only [r, ite_true, h, Option.getD_some]
    · obtain ⟨s, n, k, hn, hk, rfl⟩ := within i i0 hi
      have np : κ (s + 1 + k) ≠ .cut .pair := fun e => by rw [e] at h; simp [doorCutsMixedOut] at h
      obtain rfl : k = n := by
        by_contra e
        exact np (hn.pair k (by omega))
      obtain ⟨k', hk', e⟩ := hm s k hn
      rw [hr hn k le_rfl, ite_eq_right (by omega)]
      simp only [v, hnx s k hn, β, h0, h, Bool.false_eq_true, ite_false, Option.map_some, Option.getD_some, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have chain : ∀ i < N, κ i = .cut .pair → r i = l (i + 1) := fun i hi h => by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact absurd h first
    · obtain ⟨s, n, k, hn, hk, rfl⟩ := within i i0 hi
      have kn : k < n := hk.lt_of_ne fun e => hn.aft (e ▸ h)
      rw [hr hn k hk, show s + 1 + k + 1 = s + 1 + (k + 1) by omega, hl hn (k + 1) kn]
      rfl
  refine ⟨l, r, fun i hi => ⟨fun a b h => ⟨leave i hi a (by rw [h]; rfl) (by rw [h]; rfl), enter i hi b (by rw [h]; rfl)⟩, chain i hi, fun b h => enter i hi b (by rw [h]; rfl), fun a h => leave i hi a (by rw [h]; rfl) (by rw [h]; rfl)⟩, ?_⟩
  unfold doorCutsMixedLoss
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
  obtain ⟨s, n, k, hn, hk, rfl⟩ := within j j1 j2
  have ch : ∀ k < n, l (s + 1 + k + 1) = r (s + 1 + k) := fun k hk => (chain _ (by have := hn.lt; omega) (hn.pair k hk)).symm
  rw [doorCutsMixed_rel_aim ch hk, hn.prev hk]
  refine sub_le_sub_left ?_ _
  by_cases e : s + 1 + k = m s
  · rw [ite_eq_left e]; split_ifs; exacts [abs_nonneg _, le_rfl]
  · rw [ite_eq_right e, ite_eq_left]
    rw [doorCutsMixed_rel_succ ch hk]
    unfold doorCutsMixedRel
    rw [ite_eq_left hk, hl hn k hk, hr hn k hk]
    have : s + 1 + k ≤ m s ↔ s + 1 + k < m s := by omega
    simp only [this, G, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

end Kinds
/-! ## The robot's sides in a whole row -/

section Modes

/-- **The sides of the robot** from part `i` on: it enters part `j` at `l j` and leaves it at `r j`.  `y j b` is the weight of the link of cut `j` at `b`, if this cut is a pair.
With `I j` it decides by the link that it sees; with `Z j = some v` it leaves at `v`; else it crosses the part exactly if `Q j > 0`.  Behind a cut `j` that is no pair it is at `E j`. -/
structure DoorCutsMixedSides (N : ℕ) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (o : ℝ) (I : ℕ → Bool) (Z : ℕ → Option Bool) (E : ℕ → Bool) (y : ℕ → Bool → ℝ) (i : ℕ) (l r : ℕ → Bool) : Prop where
  keep : ∀ j, i ≤ j → j < N → I j = false → Z j = none → (l j = r j ↔ ¬ 0 < Q j)
  set : ∀ j, i ≤ j → j < N → ∀ v, Z j = some v → r j = v
  look : ∀ j, i ≤ j → j < N → I j = true → y j (r j) ≤ 3 / 2 * o ∨ 3 / 2 * o ≤ y j !r j
  pair : ∀ j, i ≤ j → j < N → κ j = .cut .pair → l (j + 1) = r j
  enter : ∀ j, i ≤ j → j < N → κ j ≠ .cut .pair → l (j + 1) = E j

/-- What a pair costs the robot, less twice what it costs a walk offline. -/
noncomputable def doorCutsMixedLink (κ : ℕ → DoorTurnsKind) (y : ℕ → Bool → ℝ) (r r' : ℕ → Bool) (j : ℕ) : ℝ := open Classical in if κ j = .cut .pair then y j (r j) - 2 * y j (r' j) else 0

/-- **A plan for the sides**: at which parts the robot decides, where it goes to a given side, and where it enters the part behind a cut that is no pair.  `W` is the number of decisions, and `m` names one part of each run. -/
structure DoorCutsMixedModes (N : ℕ) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (o : ℝ) (I : ℕ → Bool) (Z : ℕ → Option Bool) (E : ℕ → Bool) (m : ℕ → ℕ) (W : ℝ) : Prop where
  dec : ∀ j < N, I j = true → κ j = .cut .pair ∧ Z j = none
  link : ∀ j < N, κ j ≠ .cut .pair → ∀ v, (Z j = none ∨ Z j = some v) → (κ j).mask v (E j) = true
  mem : ∀ s n, DoorCutsMixedSpan N κ s n → ∃ k ≤ n, m s = s + 1 + k
  pos : 0 ≤ W
  few : W * 1000000 ≤ N
  big : (200 * ((N : ℝ) - 1) - 3000000000 * ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * o + doorCutsMixedLoss N κ Q m ≤ ∑ j ∈ Finset.Ico 1 N, |Q j| + 5000000000 * W * o
  gain : ∀ (y : ℕ → Bool → ℝ) (l r l' r' : ℕ → Bool), (∀ j < N, κ j = .cut .pair → ∀ b, o ≤ y j b ∧ y j b ≤ (2 + 2 / 10000000000) * o) → DoorCutsMixedSides N κ Q o I Z E y 0 l r → DoorTurnsSides N κ true l' r' →
    W / 2 * o + ∑ j ∈ Finset.Ico 1 N, ((if l' j = r' j then 0 else Q j) - (if l j = r j then 0 else Q j) + doorCutsMixedLink κ y r r' j) ≤ N * (2 / 10000000000) * o ∧
      ∑ j ∈ Finset.Ico 1 N, ((if l' j = r' j then 0 else Q j) - if l j = r j then 0 else Q j) ≤ 20000 * (W + ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * o

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {Q : ℕ → ℝ} {o : ℝ}

/-- **Every row has such a plan**, if no run begins at a given port and ends before a cut with three links. -/
theorem doorCutsMixed_modes (o0 : 0 < o) (first : doorCutsMixedOut (κ 0) ≠ none ∧ doorCutsMixedTri (κ 0) = false) (last : doorCutsMixedIn (κ (N - 1)) ≠ none) (N0 : 1 < N)
    (clear : ∀ s n, DoorCutsMixedSpan N κ s n → doorCutsMixedTri (κ (s + 1 + n)) = true → doorCutsMixedIn (κ s) = none) : ∃ I Z E m W, DoorCutsMixedModes N κ Q o I Z E m W := by
  classical
  have np0 : κ 0 ≠ .cut .pair := fun e => by rw [e] at first; simp [doorCutsMixedOut] at first
  have npN : κ (N - 1) ≠ .cut .pair := fun e => by rw [e] at last; simp [doorCutsMixedIn] at last
  let G := doorCutsAnyBest Q
  have data : ∀ s, ∃ (I : ℕ → Bool) (Z : ℕ → Option Bool) (e : Bool) (i : ℕ), ∀ n, DoorCutsMixedSpan N κ s n →
      DoorCutsMixedRun (fun k => |Q (s + 1 + k)| / o) n ((doorCutsMixedIn (κ s)).map (· ^^ G (s + 1))) ((doorCutsMixedOut (κ (s + 1 + n))).map (· ^^ G (s + 1 + n + 1))) (!doorCutsMixedTri (κ (s + 1 + n))) I Z e i := fun s => by
    by_cases h : ∃ n, DoorCutsMixedSpan N κ s n
    · obtain ⟨n, h⟩ := h
      obtain ⟨I, Z, e, i, R⟩ := doorCutsMixed_run (A := fun k => |Q (s + 1 + k)| / o) (fun k => div_nonneg (abs_nonneg _) o0.le) n ((doorCutsMixedIn (κ s)).map (· ^^ G (s + 1))) ((doorCutsMixedOut (κ (s + 1 + n))).map (· ^^ G (s + 1 + n + 1))) (ox := !doorCutsMixedTri (κ (s + 1 + n)))
        (fun a _ => by rw [clear s n h (by simpa using a)]; rfl)
      exact ⟨I, Z, e, i, fun n' h' => by obtain rfl := h.unique h'; exact R⟩
    · exact ⟨fun _ => false, fun _ => none, false, 0, fun n h' => absurd ⟨n, h'⟩ h⟩
  choose I Z e i R using data
  let I' : ℕ → Bool := fun j => decide (0 < j) && I (doorCutsMixedPrev κ j) (j - (doorCutsMixedPrev κ j + 1))
  let Z' : ℕ → Option Bool := fun j => if j = 0 then doorCutsMixedOut (κ 0) else (Z (doorCutsMixedPrev κ j) (j - (doorCutsMixedPrev κ j + 1))).map (· ^^ G (j + 1))
  let E' : ℕ → Bool := fun j => if j = N - 1 then (doorCutsMixedIn (κ j)).getD false else e j ^^ G (j + 1)
  have hI : ∀ {s n}, DoorCutsMixedSpan N κ s n → ∀ k ≤ n, I' (s + 1 + k) = I s k := fun {s n} h k hk => by
    simp only [I', h.prev hk, Nat.add_sub_cancel_left, show 0 < s + 1 + k by omega, decide_true, Bool.true_and]
  have hZ : ∀ {s n}, DoorCutsMixedSpan N κ s n → ∀ k ≤ n, Z' (s + 1 + k) = (Z s k).map (· ^^ G (s + 1 + k + 1)) := fun {s n} h k hk => by
    simp only [Z', h.prev hk, Nat.add_sub_cancel_left, show s + 1 + k ≠ 0 by omega, ite_false]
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
  -- the number of decisions in a run and in the row
  let ι : ℕ → ℝ := fun j => if I' j = true then 1 else 0
  have cnt : ∀ {s n}, DoorCutsMixedSpan N κ s n → doorCutsMixedCount n (I s) = ∑ k ∈ Finset.range (n + 1), ι (s + 1 + k) := fun {s n} h => Finset.sum_congr rfl fun k hk => by
    simp only [ι, hI h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  have ι0 : ∀ j, 0 ≤ ι j := fun j => by simp only [ι]; split_ifs <;> norm_num
  have card : ∑ _j ∈ Finset.Ico 1 N, (1 : ℝ) = N - 1 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
  have no_le : ∑ j ∈ Finset.Ico 1 N, doorCutsMixedNo (κ j) ≤ ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j) := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j _ _ => doorCutsMixed_no_nonneg _
  refine ⟨I', Z', E', fun s => s + 1 + i s, ∑ j ∈ Finset.Ico 1 N, ι j, ⟨fun j hj h => ?_, fun j hj np v hv => ?_, fun s n h => ⟨i s, (R s n h).mem, rfl⟩, Finset.sum_nonneg fun j _ => ι0 j, ?_, ?_, fun y l r l' r' hy S T => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos j with rfl | j0
    · simp [I'] at h
    · obtain ⟨s, n, k, hn, hk, rfl⟩ := within j j0 hj
      rw [hI hn k hk] at h
      obtain ⟨h1, h2⟩ := (R s n hn).dec k h
      exact ⟨hn.pair k h1, by rw [hZ hn k hk, h2]; rfl⟩
  · -- the link that the robot takes is there
    have out : ∀ a, doorCutsMixedOut (κ j) = some a → v = a := fun a ha => by
      have : Z' j = some a := by
        rcases Nat.eq_zero_or_pos j with rfl | j0
        · simp only [Z', ite_true, ha]
        · obtain ⟨s, n, k, hn, hk, rfl⟩ := within j j0 hj
          obtain rfl : k = n := by
            by_contra c
            exact np (hn.pair k (by omega))
          rw [hZ hn k hk, (R s k hn).stop, ha]
          simp only [Option.map_some, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [this] at hv
      exact (by simpa using hv : a = v).symm
    have inn : ∀ b, doorCutsMixedIn (κ j) = some b → E' j = b := fun b hb => by
      by_cases c : j = N - 1
      · simp only [E', c, ite_true]; rw [← c, hb]; rfl
      · obtain ⟨n, hn⟩ := ex j (by omega) np
        simp only [E', c, ite_false]
        rw [(R j n hn).start (b ^^ G (j + 1)) (by rw [hb]; rfl), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rcases hk : κ j with (⟨a, b⟩ | _ | ⟨u, w⟩ | _) | w | u
    · rw [out a (by rw [hk]; rfl), inn b (by rw [hk]; rfl)]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]
    · exact absurd hk np
    · rw [out (!u) (by rw [hk]; rfl)]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]
    · rfl
    · rw [inn w (by rw [hk]; rfl)]; simp [DoorTurnsKind.mask]
    · rw [out u (by rw [hk]; rfl)]; simp [DoorTurnsKind.mask]
  · have := doorCutsMixed_sum (κ := κ) np0 npN (by omega) (f := fun j => ι j * 1000000 - 1) fun s n h => by
      have a := (R s n h).few
      rw [cnt h] at a
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      linarith
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, card] at this
    linarith
  · have := doorCutsMixed_sum (κ := κ) np0 npN (by omega) (f := fun j => 200 * o * 1 + (if j = doorCutsMixedPrev κ j + 1 + i (doorCutsMixedPrev κ j) then |Q j| else 0) - |Q j| - 5000000000 * o * ι j - 3000000000 * o * doorCutsMixedNo (κ j)) fun s n h => by
      have a := mul_le_mul_of_nonneg_right (R s n h).big o0.le
      rw [cnt h, add_mul, add_mul, add_mul, Finset.sum_mul, div_mul_cancel₀ _ o0.ne', Finset.sum_congr rfl fun k _ => div_mul_cancel₀ |Q (s + 1 + k)| o0.ne'] at a
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h.no]
      have b : ∑ k ∈ Finset.range (n + 1), (if s + 1 + k = doorCutsMixedPrev κ (s + 1 + k) + 1 + i (doorCutsMixedPrev κ (s + 1 + k)) then |Q (s + 1 + k)| else 0) = |Q (s + 1 + i s)| := by
        have im := (R s n h).mem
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
  · -- the runs one by one
    have one : ∀ s n, DoorCutsMixedSpan N κ s n → ∑ k ∈ Finset.range (n + 1), (ι (s + 1 + k) / 2 * o + ((if l' (s + 1 + k) = r' (s + 1 + k) then 0 else Q (s + 1 + k)) - (if l (s + 1 + k) = r (s + 1 + k) then 0 else Q (s + 1 + k)) + doorCutsMixedLink κ y r r' (s + 1 + k)) - 2 / 10000000000 * o * 1) ≤ 0 ∧
        ∑ k ∈ Finset.range (n + 1), (((if l' (s + 1 + k) = r' (s + 1 + k) then 0 else Q (s + 1 + k)) - if l (s + 1 + k) = r (s + 1 + k) then 0 else Q (s + 1 + k)) - 20000 * o * ι (s + 1 + k) - 20000 * o * doorCutsMixedNo (κ (s + 1 + k))) ≤ 0 := fun s n h => by
      have lt := h.lt
      have ch : ∀ k < n, l (s + 1 + k + 1) = r (s + 1 + k) := fun k hk => S.pair _ (Nat.zero_le _) (by omega) (h.pair k hk)
      have ch' : ∀ k < n, l' (s + 1 + k + 1) = r' (s + 1 + k) := fun k hk => (doorCutsMixed_sides T (by omega)).1 (h.pair k hk)
      have back : ∀ {k b}, k ≤ n → (doorCutsMixedRel Q l r s n (k + 1) = b ↔ r (s + 1 + k) = (b ^^ G (s + 1 + k + 1))) := fun {k b} hk => by
        rw [doorCutsMixed_rel_succ ch hk]
        cases r (s + 1 + k) <;> cases b <;> simp [G]
      have rel : ∀ {k}, k ≤ n → (doorCutsMixedRel Q l r s n (k + 1) ^^ G (s + 1 + k + 1)) = r (s + 1 + k) := fun {k} hk => ((back hk).1 rfl).symm
      have rel' : ∀ {k}, k ≤ n → (doorCutsMixedRel Q l' r' s n (k + 1) ^^ G (s + 1 + k + 1)) = r' (s + 1 + k) := fun {k} hk => by
        rw [doorCutsMixed_rel_succ ch' hk, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      obtain ⟨a, b⟩ := (R s n h).gain (fun k b => y (s + 1 + k) (b ^^ G (s + 1 + k + 1)) / o) (doorCutsMixedRel Q l r s n) (doorCutsMixedRel Q l' r' s n) (fun k hk b => by
          have := hy (s + 1 + k) (by omega) (h.pair k hk) (b ^^ G (s + 1 + k + 1))
          exact ⟨by rw [le_div_iff₀ o0]; linarith, by rw [div_le_iff₀ o0]; linarith⟩)
        ⟨by
          have : l (s + 1) = E' s := S.enter s (Nat.zero_le _) (by omega) h.fore
          unfold doorCutsMixedRel
          rw [ite_eq_left (Nat.zero_le _), add_zero, this]
          simp only [E', show s ≠ N - 1 by omega, ite_false, G, Bool.xor_assoc, Bool.xor_self, Bool.xor_false],
        fun k hk h1 h2 => ((doorCutsMixed_rel_iff ch hk).2 (S.keep _ (Nat.zero_le _) (by omega) (by rw [hI h k hk, h1]) (by rw [hZ h k hk, h2]; rfl))).symm,
        fun k hk v h1 => (back hk).2 (S.set _ (Nat.zero_le _) (by omega) _ (by rw [hZ h k hk, h1]; rfl)),
        fun k hk h1 => by
          have := S.look (s + 1 + k) (Nat.zero_le _) (by omega) (by rw [hI h k hk, h1])
          simp only [Bool.not_xor, rel hk]
          rcases this with t | t
          · exact Or.inl (by rw [div_le_iff₀ o0]; exact t)
          · exact Or.inr (by rw [le_div_iff₀ o0]; exact t)⟩
        (fun x hx => by
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hx
          unfold doorCutsMixedRel
          rw [ite_eq_left (Nat.zero_le _), add_zero, (doorCutsMixed_sides T (by omega)).2.1 b hb, Bool.true_and])
        (fun h0 v hv => by
          obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hv
          rw [doorCutsMixed_rel_succ ch' le_rfl, (doorCutsMixed_sides T lt).2.2 a (by simpa using h0) ha, Bool.true_and])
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
      rw [add_mul, add_mul, add_mul, flips ch, flips ch', links, cnt h] at a
      rw [add_mul, flips ch, flips ch', cnt h] at b
      have e : ∑ k ∈ Finset.range (n + 1), ι (s + 1 + k) / 2 * o = (∑ k ∈ Finset.range (n + 1), ι (s + 1 + k)) / 2 * o := by rw [Finset.sum_div, Finset.sum_mul]
      constructor
      · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, e, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        linarith
      · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, h.no]
        linarith
    have a := doorCutsMixed_sum (κ := κ) np0 npN (by omega) (f := fun j => ι j / 2 * o + ((if l' j = r' j then 0 else Q j) - (if l j = r j then 0 else Q j) + doorCutsMixedLink κ y r r' j) - 2 / 10000000000 * o * 1) fun s n h => (one s n h).1
    have b := doorCutsMixed_sum (κ := κ) np0 npN (by omega) (f := fun j => ((if l' j = r' j then 0 else Q j) - if l j = r j then 0 else Q j) - 20000 * o * ι j - 20000 * o * doorCutsMixedNo (κ j)) fun s n h => (one s n h).2
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, card, ← Finset.sum_mul, ← Finset.sum_div] at a
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
    have c := mul_le_mul_of_nonneg_right no_le o0.le
    constructor <;> linarith

end Modes
/-! ## The robot's walk -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o : ℝ}

/-- The price of the walk with the sides `l`, `r` from part `i` on. -/
noncomputable def doorCutsMixedTail (N : ℕ) (p q : ℕ → V) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (i : ℕ) (l r : ℕ → Bool) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.Ico i N, doorCutsX p q j w (r j) (l (j + 1))

omit [DecidableEq V] in
/-- The price from part `i` on, step by step. -/
theorem doorCutsMixed_tail_step {i : ℕ} (hi' : i < N) (b b' : Bool) (l r : ℕ → Bool) (w : Sym2 V → ℝ) :
    doorCutsMixedTail N p q F R i (fun j => if j = i then b else l j) (fun j => if j = i then b' else r j) w = (if b = b' then R i w else F i w) + doorCutsX p q i w b' (l (i + 1)) + doorCutsMixedTail N p q F R (i + 1) l r w := by
  unfold doorCutsMixedTail
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < N + 1), Finset.sum_eq_sum_Ico_succ_bot hi']
  have a : ∀ (f : ℕ → Bool) (c : Bool) j, i + 1 ≤ j → (if j = i then c else f j) = f j := fun f c j hj => ite_eq_right (by omega)
  have s1 : ∑ j ∈ Finset.Ico (i + 1) (N + 1), doorInnerMode F R (fun j => if j = i then b else l j) (fun j => if j = i then b' else r j) j w = ∑ j ∈ Finset.Ico (i + 1) (N + 1), doorInnerMode F R l r j w :=
    Finset.sum_congr rfl fun j hj => by have := (Finset.mem_Ico.1 hj).1; simp only [doorInnerMode, a l b j this, a r b' j this]
  have s2 : ∑ j ∈ Finset.Ico (i + 1) N, doorCutsX p q j w (if j = i then b' else r j) (if j + 1 = i then b else l (j + 1)) = ∑ j ∈ Finset.Ico (i + 1) N, doorCutsX p q j w (r j) (l (j + 1)) :=
    Finset.sum_congr rfl fun j hj => by have := (Finset.mem_Ico.1 hj).1; rw [a r b' j this, a l b (j + 1) (by omega)]
  rw [s1, s2]
  simp only [doorInnerMode, ite_true, a l b (i + 1) le_rfl]
  ring

/-- **The walk from part `i` on**, for a plan of the sides. -/
theorem doorCutsMixed_tail (K : DoorTurnsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hN : p N = q N) {I : ℕ → Bool} {Z : ℕ → Option Bool} {E : ℕ → Bool} (dec : ∀ j < N, I j = true → κ j = .cut .pair ∧ Z j = none)
    (link : ∀ j < N, κ j ≠ .cut .pair → ∀ v, (Z j = none ∨ Z j = some v) → (κ j).mask v (E j) = true) : ∀ n i, i + n = N → ∀ b, ∃ C : (Sym2 V → ℝ) → ℝ,
    (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) b) (p N) (doorInnerTail N S i) C) ∧
      ∀ w, ∃ l r : ℕ → Bool, l i = b ∧ DoorCutsMixedSides N κ Q o I Z E (fun j c => doorCutsX p q j w c c) i l r ∧ C w = doorCutsMixedTail N p q F R i l r w ∧ ∀ j, i ≤ j → j < N → (κ j).mask (r j) (l (j + 1)) = true
  | 0, i, hi', b => by
    obtain rfl : i = N := hi'
    refine ⟨R i, fun B hB => ?_, fun w => ⟨fun _ => b, fun _ => b, rfl, ⟨fun j h1 h2 => by omega, fun j h1 h2 => by omega, fun j h1 h2 => by omega, fun j h1 h2 => by omega, fun j h1 h2 => by omega⟩, by simp [doorCutsMixedTail, doorInnerMode], fun j h1 h2 => by omega⟩⟩
    have h := (P i le_rfl).go ((growth_sub le_rfl S).trans hB) b b
    rw [doorInner_tail_last]
    rw [← hN, doorInner_port_self] at *
    exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp
  | n + 1, i, hi', b => by
    have hi'' : i < N := by omega
    choose C c1 c2 using doorCutsMixed_tail K P hN dec link n (i + 1) (by omega)
    have go : ∀ B, growthNodes N S ⊆ B → ∀ b' b'', (κ i).mask b' b'' = true → GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) b) (p N) (doorInnerTail N S i) fun w => (if b = b' then R i w else F i w) + doorCutsX p q i w b' b'' + C b'' w := fun B hB b' b'' m => by
      have h := (P i hi''.le).go ((growth_sub hi''.le S).trans hB) b b'
      have L : BranchLink G B (doorInnerPort (p i) (q i) b') (doorInnerPort (p (i + 1)) (q (i + 1)) b'') := doorInner_branch P hB hi'' (K.adj i hi'' _ _ m)
      exact oneSidedNest_then (oneSidedNest_then h (oneSidedNest_cross L) (U := S i) (C := fun w => (if b = b' then R i w else F i w) + doorCutsX p q i w b' b'') (fun _ h => Or.inl h) fun _ _ => le_rfl) (c1 b'' B hB) (fun _ h => doorInner_tail_step h) fun w _ => le_rfl
    -- one step before the sides from part `i + 1` on
    have old : ∀ w b' b'', (κ i).mask b' b'' = true → (I i = false → Z i = none → (b = b' ↔ ¬ 0 < Q i)) → (∀ v, Z i = some v → b' = v) → (I i = true → doorCutsX p q i w b' b' ≤ 3 / 2 * o ∨ 3 / 2 * o ≤ doorCutsX p q i w (!b') !b') →
        (κ i = .cut .pair → b'' = b') → (κ i ≠ .cut .pair → b'' = E i) →
        ∃ l r : ℕ → Bool, l i = b ∧ DoorCutsMixedSides N κ Q o I Z E (fun j c => doorCutsX p q j w c c) i l r ∧ (if b = b' then R i w else F i w) + doorCutsX p q i w b' b'' + C b'' w = doorCutsMixedTail N p q F R i l r w ∧ ∀ j, i ≤ j → j < N → (κ j).mask (r j) (l (j + 1)) = true := fun w b' b'' m h1 h2 h3 h4 h5 => by
      obtain ⟨l, r, r1, r2, r3, r4⟩ := c2 b'' w
      have up : ∀ (f : ℕ → Bool) (c : Bool) j, i + 1 ≤ j → (if j = i then c else f j) = f j := fun f c j hj => ite_eq_right (by omega)
      refine ⟨fun j => if j = i then b else l j, fun j => if j = i then b' else r j, ite_eq_left rfl, ⟨fun j a1 a2 => ?_, fun j a1 a2 => ?_, fun j a1 a2 => ?_, fun j a1 a2 => ?_, fun j a1 a2 => ?_⟩, by rw [doorCutsMixed_tail_step hi'' b b' l r w, r1, r3], fun j a1 a2 => ?_⟩ <;> beta_reduce <;> rcases a1.eq_or_lt with rfl | a1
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
      obtain ⟨b'', m, h4, h5⟩ : ∃ b'', (κ i).mask b' b'' = true ∧ (κ i = .cut .pair → b'' = b') ∧ (κ i ≠ .cut .pair → b'' = E i) := by
        by_cases hk : κ i = .cut .pair
        · exact ⟨b', by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask], fun _ => rfl, fun h => absurd hk h⟩
        · refine ⟨E i, link i hi'' hk b' ?_, fun h => absurd h hk, fun _ => rfl⟩
          rcases hZ : Z i with _ | v
          exacts [Or.inl rfl, Or.inr (by rw [h2 v hZ])]
      exact ⟨_, fun B hB => go B hB b' b'' m, fun w => old w b' b'' m (fun _ => h1) h2 (fun h => by rw [hI] at h; cases h) h4 h5⟩
    · obtain ⟨hk, hZ⟩ := dec i hi'' hI
      have m : ∀ c, (κ i).mask c c = true := fun c => by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]
      have old' : ∀ w c, (doorCutsX p q i w c c ≤ 3 / 2 * o ∨ 3 / 2 * o ≤ doorCutsX p q i w (!c) !c) → _ := fun w c h => old w c c (m c) (fun h => by rw [hI] at h; cases h) (fun v h => by rw [hZ] at h; cases h) (fun _ => h) (fun _ => rfl) fun h => absurd hk h
      refine ⟨fun w => if doorCutsX p q i w b b ≤ 3 / 2 * o then (if b = b then R i w else F i w) + doorCutsX p q i w b b + C b w else (if b = !b then R i w else F i w) + doorCutsX p q i w (!b) (!b) + C (!b) w, fun B hB => ?_, fun w => ?_⟩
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

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {H : ℕ → ℝ} {o ω H' : ℝ} {k : ℕ → MissKind} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

/-- A smaller bound of the parts saves less. -/
theorem doorCutsMixed_save_mono (h : ω ≤ o) (i : ℕ) : doorCutsSave ω S p q μ i ≤ doorCutsSave o S p q μ i := by
  have cap : ∀ a b, doorInnerCap ω a b ≤ doorInnerCap o a b := fun a b => by unfold doorInnerCap; split_ifs <;> linarith
  unfold doorCutsSave
  refine add_le_add ?_ ?_ <;> split_ifs <;> first | exact le_rfl | exact cap _ _

/-- **The passages of a pair**: `m` at `false` and `m'` at `true`. -/
theorem doorCutsMixed_pair_at (C : ClosedRun G lo N S p q H (fun _ => ω) k H' μ) {i : ℕ} (T : DoorEndPortCut G p q (κ i) i) (hi' : i < N) (hk : κ i = .cut .pair) (w : Sym2 V → ℝ) :
    ∃ m m' : ℕ, closedBetween μ (S i) (S (i + 1)) = m + m' ∧ closedOver S μ w i = m * doorCutsX p q i w false false + m' * doorCutsX p q i w true true ∧ (∀ o, doorCutsSave o S p q μ i = 2 * doorInnerCap o m m') ∧ closedOut S μ i (q i) = m' := by
  rcases T with T | ⟨-, -, u, h⟩ | ⟨-, -, v, h⟩
  · have T' := T.thin
    rw [hk] at T'
    have hs : ¬ DoorCutsKind.pair.Solo := doorCuts_not_solo (Or.inl rfl)
    obtain ⟨⟨h1, h2⟩, e1, e2, m⟩ := doorCuts_open_at C T' hi' hs w
    have z : ∀ a : Bool, doorCutsN p q μ i a (!a) = 0 := fun a => by_contra fun h => by have := m _ _ h; cases a <;> simp [DoorTurnsKind.wide, DoorCutsKind.mask] at this
    have z1 := z true
    have z2 := z false
    simp only [Bool.not_true, Bool.not_false] at z1 z2
    refine ⟨doorCutsN p q μ i false false, doorCutsN p q μ i true true, ?_, ?_, fun o => ?_, ?_⟩
    · rw [e1]; unfold doorCutsAll; rw [z1, z2]; omega
    · rw [e2]; unfold doorCutsOver; rw [z1, z2]; push_cast; ring
    · obtain ⟨n1, n2⟩ := T'.two hs
      unfold doorCutsSave
      rw [ite_eq_right n1, ite_eq_right n2, show closedOut S μ i (p i) = _ from h1 false, show closedOut S μ i (q i) = _ from h1 true, show closedInn S μ i (p (i + 1)) = _ from h2 false, show closedInn S μ i (q (i + 1)) = _ from h2 true, z1, z2]
      simp only [add_zero, zero_add]; ring
    · exact (h1 true).trans (by rw [z1, zero_add])
  all_goals rw [hk] at h; cases h

variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) {i : ℕ} (T : DoorEndPortCut G p q (κ i) i) (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum (κ i) o (doorCutsX p q i w))

include C T o0 hi' hx

/-- **A cut that is no pair, against a tour that walks**: whatever link the robot takes, it loses nothing. -/
theorem doorCutsMixed_no_odd {l' r' : ℕ → Bool} (h : Odd (closedDeg (growthNodes N S) μ (p 0))) (hs : ¬ (κ i).wide.Solo → (κ i).turns = 0 → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) {a b : Bool} (m : (κ i).mask a b = true) :
    doorCutsX p q i w a b ≤ 2 * closedOver S μ w i - doorCutsSave o S p q μ i + 6 / 10000000000 * o := by
  have D := doorEndPort_off_odd (l' := l') (r' := r') C T o0 hi' hx h hs
  have n := (hx a b m).2
  unfold fullCutsBand at n
  rcases hk : κ i with c | v | u
  · by_cases s : c.Solo
    · obtain ⟨a', b', rfl⟩ := s
      rw [hk] at m
      simp only [DoorTurnsKind.mask, DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at m
      rw [m.1, m.2]
      have := ((D.cut _ hk).one _ _ rfl).1
      linarith
    · obtain ⟨a', b', m', h'⟩ := (D.cut _ hk).link s
      have := (hx a' b' (by rw [hk]; exact m')).1
      linarith
  all_goals
    have ht : (κ i).turns = 1 := by rw [hk]; rfl
    have := D.low ht
    have := le_min (doorTurns_leg_num ht hx false).1 (doorTurns_leg_num ht hx true).1
    linarith

/-- **A cut that is no pair, against a closed tour.** -/
theorem doorCutsMixed_no_even (h : Even (closedDeg (growthNodes N S) μ (p 0))) : 0 ≤ 2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0 := by
  have D := doorEndPort_off_even_walk C T o0 hi' hx h
  rcases hk : κ i with c | v | u
  · by_cases s : c.Solo
    · obtain ⟨a', b', rfl⟩ := s
      have := D.one _ _ hk
      have := (hx a' b' (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])).1
      linarith
    · have num : ∀ a b, c.mask a b = true → o ≤ doorCutsX p q i w a b := fun a b m => (hx a b (by rw [hk]; exact m)).1
      have := D.walk c hk s 0 0 0 ⟨fun a b m => by linarith [num a b m], fun s m1 m2 => by linarith [num _ _ m1, num _ _ m2], False.elim⟩
      linarith
  all_goals
    have ht : (κ i).turns = 1 := by rw [hk]; rfl
    have := D.turn ht
    have := (doorTurns_leg_num ht hx false).1
    have := le_max_left ((κ i).leg (doorCutsX p q i w) false) ((κ i).leg (doorCutsX p q i w) true)
    linarith

end Offline
/-! ## The numbers of a long row -/

section Tops

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {Q : ℕ → ℝ} {o T : ℝ} {l r l' r' : ℕ → Bool} {c : Bool}

/-- What a tour gets in the inner parts. -/
noncomputable def doorCutsMixedAim (N : ℕ) (Q : ℕ → ℝ) (l r : ℕ → Bool) : ℝ := ∑ j ∈ Finset.Ico 1 N, if l j = r j then 0 else Q j

/-- **The most that a walk (`c`) or a closed tour can get.** -/
structure DoorCutsMixedTop (N : ℕ) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (c : Bool) (T : ℝ) : Prop where
  some : ∃ l r, DoorTurnsSides N κ c l r ∧ doorCutsMixedAim N Q l r = T
  all : ∀ l r, DoorTurnsSides N κ c l r → doorCutsMixedAim N Q l r ≤ T

theorem doorCutsMixed_aim (N0 : 0 < N) (h : Q 0 = 0 ∧ Q N = 0) (l r : ℕ → Bool) : doorInnerAim N Q l r = doorCutsMixedAim N Q l r := by
  unfold doorInnerAim doorCutsMixedAim
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot N0, h.1, h.2]
  simp

/-- Sums over the inner parts, read from the other end. -/
theorem doorCutsMixed_reflect (f : ℕ → ℝ) (N : ℕ) : ∑ j ∈ Finset.Ico 1 N, f (N - j) = ∑ j ∈ Finset.Ico 1 N, f j := by
  have := Finset.sum_Ico_reflect f 1 (m := N) (n := N) (by omega)
  rwa [show N + 1 - N = 1 by omega, Nat.add_sub_cancel] at this

theorem doorCutsMixed_aim_rev (l r : ℕ → Bool) : doorCutsMixedAim N (fun j => Q (N - j)) (fun j => r (N - j)) (fun j => l (N - j)) = doorCutsMixedAim N Q l r := by
  unfold doorCutsMixedAim
  rw [← doorCutsMixed_reflect _ N]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_Ico.1 hj
  simp only [show N - (N - j) = j by omega, eq_comm]

theorem doorCutsMixed_back_back {j : ℕ} (hj : j < N) : doorTurnsBack N (doorTurnsBack N κ) j = κ j := by
  unfold doorTurnsBack
  rw [doorTurns_rev_rev, show N - 1 - (N - 1 - j) = j by omega]

/-- Sides of the row read from the other end are sides of the row. -/
theorem doorCutsMixed_sides_back (h : DoorTurnsSides N (doorTurnsBack N κ) c l r) : DoorTurnsSides N κ c (fun j => r (N - j)) fun j => l (N - j) := by
  have := h.rev
  intro i hi
  have t := this i hi
  rwa [doorCutsMixed_back_back hi] at t

theorem DoorCutsMixedTop.rev (h : DoorCutsMixedTop N κ Q c T) : DoorCutsMixedTop N (doorTurnsBack N κ) (fun j => Q (N - j)) c T := by
  obtain ⟨⟨l, r, h1, h2⟩, h3⟩ := h
  refine ⟨⟨_, _, h1.rev, (doorCutsMixed_aim_rev l r).trans h2⟩, fun l r T' => ?_⟩
  refine le_trans (le_of_eq ?_) (h3 _ _ (doorCutsMixed_sides_back T'))
  unfold doorCutsMixedAim
  rw [← doorCutsMixed_reflect _ N]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_Ico.1 hj
  simp only [show N - (N - j) = j by omega, eq_comm]

theorem doorCutsMixed_top (N : ℕ) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (c : Bool) : ∃ l r T, DoorTurnsSides N κ c l r ∧ doorCutsMixedAim N Q l r = T ∧ DoorCutsMixedTop N κ Q c T := by
  obtain ⟨l, r, h1, h2⟩ := doorTurns_best N κ c (fun l r => doorCutsMixedAim N Q l r) fun l r l' r' h => Finset.sum_congr rfl fun j hj => by
    obtain ⟨a, b⟩ := h j (Finset.mem_Ico.1 hj).2.le
    rw [a, b]
  exact ⟨l, r, _, h1, rfl, ⟨l, r, h1, rfl⟩, h2⟩

/-- The two numbers differ by no more than what one part of each run may cost. -/
theorem doorCutsMixed_tops {A B : ℝ} (hA : DoorCutsMixedTop N κ Q true A) (hB : DoorCutsMixedTop N κ Q false B) (first : κ 0 ≠ .cut .pair) (last : κ (N - 1) ≠ .cut .pair) (N0 : 0 < N) {m : ℕ → ℕ} (hm : ∀ s n, DoorCutsMixedSpan N κ s n → ∃ k ≤ n, m s = s + 1 + k) :
    |A - B| ≤ doorCutsMixedLoss N κ Q m := by
  have up : ∀ l r, doorCutsMixedAim N Q l r ≤ ∑ j ∈ Finset.Ico 1 N, max (Q j) 0 := fun l r => Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_max_right _ _, le_max_left _ _]
  obtain ⟨l, r, h1, h2⟩ := hA.some
  obtain ⟨l', r', h3, h4⟩ := hB.some
  obtain ⟨a, b, s1, s2⟩ := doorCutsMixed_base (Q := Q) true first last N0 hm
  obtain ⟨a', b', s3, s4⟩ := doorCutsMixed_base (Q := Q) false first last N0 hm
  have := up l r
  have := up l' r'
  have := hA.all _ _ s1
  have := hB.all _ _ s3
  unfold doorCutsMixedAim at *
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem doorCutsMixed_no_back (N : ℕ) (κ : ℕ → DoorTurnsKind) : ∑ j ∈ Finset.range N, doorCutsMixedNo (doorTurnsBack N κ j) = ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j) := by
  have rev : ∀ κ : DoorTurnsKind, doorCutsMixedNo κ.rev = doorCutsMixedNo κ := fun κ => by rcases κ with (_ | _ | _ | _) | _ | _ <;> simp [doorCutsMixedNo, DoorTurnsKind.rev, DoorCutsKind.rev]
  rw [← Finset.sum_range_reflect (fun j => doorCutsMixedNo (κ j)) N]
  exact Finset.sum_congr rfl fun j _ => rev _

end Tops

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **A long row with few cuts that are no pairs**: more than `5 · 10^8` cuts, at most one of `2.5 · 10^7` no pair (the two at the ends counted), and beside a cut with three links no run whose other end has a given port.  The parts have the bound `9/10 o`. -/
structure DoorCutsMixedRow (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) (κ : ℕ → DoorTurnsKind) (k : ℕ → MissKind) (H' : ℝ) (g Q : ℕ → ℝ) (F R : ℕ → (Sym2 V → ℝ) → ℝ) : Prop where
  long : 5 * 10 ^ 8 < N
  frame : MissFrame G lo N S p q (fun _ => 9 / 10 * o) (fun _ => o) k H'
  links : DoorTurnsLinks G lo hi N p q o κ
  thin : ∀ i < N, DoorEndPortCut G p q (κ i) i
  first : DoorForcedAft (κ 0).sort
  last : DoorForcedFore (κ (N - 1)).sort
  two : ∀ i, 0 < i → i < N → p i ≠ q i
  part : ∀ i ≤ N, DoorCutsAnyCosts G lo hi (S i) (p i) (q i) (9 / 10 * o) (g i) (Q i) (F i) (R i)
  ends : Q 0 = 0 ∧ Q N = 0
  rare : 25000000 * ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j) ≤ N
  clear : ∀ s n, DoorCutsMixedSpan N κ s n → (doorCutsMixedTri (κ (s + 1 + n)) = true → doorCutsMixedIn (κ s) = none) ∧ (doorCutsMixedTri (κ s) = true → doorCutsMixedIn (κ (s + 1 + n)).rev = none)

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o H' : ℝ} {κ : ℕ → DoorTurnsKind} {k : ℕ → MissKind} {g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {A B : ℝ}

/-- The cuts at the ends, and in their neighbourhood. -/
theorem doorCutsMixed_ends {κ : DoorTurnsKind} : (DoorForcedAft κ.sort → (doorCutsMixedOut κ ≠ none ∧ doorCutsMixedTri κ = false) ∧ κ ≠ .cut .pair) ∧ (DoorForcedFore κ.sort → doorCutsMixedIn κ ≠ none ∧ κ ≠ .cut .pair) := by
  unfold DoorForcedAft DoorForcedFore
  rcases κ with (⟨a, b⟩ | _ | ⟨u, v⟩ | _) | v | u <;> simp [DoorTurnsKind.sort, doorCutsMixedOut, doorCutsMixedIn, doorCutsMixedTri]

/-- **A walk of the robot through the row**, with the price `C w`: its sides `l`, `r`, named from the first part on, and what it keeps against all walks offline.  `W` is the number of decisions. -/
def DoorCutsMixedWalk (N : ℕ) (p q : ℕ → V) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (o : ℝ) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (W : ℝ) (w : Sym2 V → ℝ) (z : ℝ) : Prop :=
  ∃ l r : ℕ → Bool, z = ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.range N, doorCutsX p q j w (r j) (l (j + 1)) ∧ (∀ j < N, (κ j).mask (r j) (l (j + 1)) = true) ∧
    ∀ l' r', DoorTurnsSides N κ true l' r' →
      W / 2 * o + doorCutsMixedAim N Q l' r' - doorCutsMixedAim N Q l r + ∑ j ∈ Finset.range N, doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) r r' j ≤ N * (2 / 10000000000) * o ∧
        doorCutsMixedAim N Q l' r' - doorCutsMixedAim N Q l r ≤ 20000 * (W + ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * o

/-- **The caps leave room**: `W` decisions are few, but they or the numbers `Q` pay for the row. -/
structure DoorCutsMixedRoom (N : ℕ) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (o A B W : ℝ) : Prop where
  pos : 0 ≤ W
  few : W * 1000000 ≤ N
  big : 70 * (N * o) + 100 * (N * o) / 100 * 9 + |A - B| ≤ ∑ j ∈ Finset.range (N + 1), |Q j| + 5000000000 * (W * o)

/-- **The walk from the first part.** -/
theorem doorCutsMixed_walk (N1 : 5 * 10 ^ 8 < N) (o0 : 0 < o) (K : DoorTurnsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (9 / 10 * o) (g i) (Q i) (F i) (R i)) (hN : p N = q N) (ends : Q 0 = 0 ∧ Q N = 0)
    (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (rare : 25000000 * ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j) ≤ N)
    (clear : ∀ s n, DoorCutsMixedSpan N κ s n → doorCutsMixedTri (κ (s + 1 + n)) = true → doorCutsMixedIn (κ s) = none) (hA : DoorCutsMixedTop N κ Q true A) (hB : DoorCutsMixedTop N κ Q false B) :
    ∃ W C, DoorCutsMixedRoom N κ Q o A B W ∧ (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) C) ∧ ∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorCutsMixedWalk N p q κ Q o F R W w (C w) := by
  classical
  have N0 : 0 < N := by omega
  have e1 := doorCutsMixed_ends.1 first
  have e2 := doorCutsMixed_ends.2 last
  obtain ⟨I, Z, E, m, W, M⟩ := doorCutsMixed_modes (Q := Q) o0 e1.1 e2.1 (by omega) clear
  obtain ⟨C, c1, c2⟩ := doorCutsMixed_tail K P hN M.dec M.link N 0 (by omega) false
  have tops := doorCutsMixed_tops hA hB e1.2 e2.2 N0 M.mem
  have N1' : (500000000 : ℝ) ≤ N := by exact_mod_cast N1.le
  refine ⟨W, C, ⟨M.pos, M.few, ?_⟩, fun B hB => ?_, fun w hw => ?_⟩
  · have a := M.big
    have b := mul_le_mul_of_nonneg_right rare o0.le
    have c := mul_le_mul_of_nonneg_right N1' o0.le
    have s : ∑ j ∈ Finset.range (N + 1), |Q j| = ∑ j ∈ Finset.Ico 1 N, |Q j| := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot N0, ends.1, ends.2]; simp
    rw [s]
    linarith
  · have := c1 B hB
    rwa [show doorInnerPort (p 0) (q 0) false = p 0 from rfl, doorInner_tail_zero] at this
  · obtain ⟨l, r, -, h2, h3, h4⟩ := c2 w
    refine ⟨l, r, by rw [h3, doorCutsMixedTail, Finset.range_eq_Ico, Finset.range_eq_Ico], fun j hj => h4 j (Nat.zero_le _) hj, fun l' r' T => ?_⟩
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
    exact ⟨by linarith, b⟩

omit [DecidableEq V] in
/-- **A walk through the row read from the other end** is one through the row. -/
theorem DoorCutsMixedWalk.back {W z : ℝ} {w : Sym2 V → ℝ} (h : DoorCutsMixedWalk N (fun j => p (N - j)) (fun j => q (N - j)) (doorTurnsBack N κ) (fun j => Q (N - j)) o (fun j => F (N - j)) (fun j => R (N - j)) W w z) : DoorCutsMixedWalk N p q κ Q o F R W w z := by
  classical
  obtain ⟨l, r, h1, h2, h3⟩ := h
  have hX : ∀ j < N, ∀ a b, doorCutsX (fun j => p (N - j)) (fun j => q (N - j)) j w a b = doorCutsX p q (N - 1 - j) w b a := fun j hj a b => by
    unfold doorCutsX
    rw [Sym2.eq_swap]
    simp only [show N - j = N - 1 - j + 1 by omega, show N - (j + 1) = N - 1 - j by omega]
  have no := doorCutsMixed_no_back N κ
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
    · rw [← Finset.sum_range_reflect (fun j => doorCutsX p q j w (l (N - j)) (r (N - (j + 1)))) N]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [hX j hj, show N - (N - 1 - j) = j + 1 by omega, show N - (N - 1 - j + 1) = j by omega]
  · have := h2 (N - 1 - j) (by omega)
    unfold doorTurnsBack at this
    rw [doorTurns_mask_rev, show N - 1 - (N - 1 - j) = j by omega] at this
    simpa only [show N - 1 - j + 1 = N - j by omega, show N - (j + 1) = N - 1 - j by omega] using this
  · have T' := T.rev
    obtain ⟨a, b⟩ := h3 _ _ T'
    rw [doorCutsMixed_aim_rev] at a b
    rw [no] at b
    rw [aim]
    refine ⟨le_trans (add_le_add le_rfl (le_of_eq ?_)) a, b⟩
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
      have m : r j = l (j + 1) := by simpa [DoorTurnsKind.mask, DoorCutsKind.mask] using m
      have m' : l' (N - 1 - j + 1) = r' (N - 1 - j) := (doorCutsMixed_sides T (by omega)).1 e
      rw [show N - 1 - j + 1 = N - j by omega] at m'
      simp only [hX j hj, m, m', show N - (N - 1 - j) = j + 1 by omega]
    · rw [ite_eq_right e, ite_eq_right fun h => e (hk.1 h)]

end Row

/-! ## The prices of a long row -/

section Prices

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o H' : ℝ} {κ : ℕ → DoorTurnsKind} {k : ℕ → MissKind} {g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {A B : ℝ} {w : Sym2 V → ℝ} {μ : Sym2 V → ℕ} {l r : ℕ → Bool}

omit [DecidableEq V] in
theorem DoorCutsMixedRow.pos (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) : 0 < o := X.frame.pos 0 X.frame.some

/-- Closed tours of the row, for the bounds `o` and `9/10 o` of the links. -/
theorem DoorCutsMixedRow.run (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) :
    ClosedRun G lo N S p q (fun _ => 9 / 10 * o) (fun _ => o) k H' μ ∧ ClosedRun G lo N S p q (fun _ => 9 / 10 * o) (fun _ => 9 / 10 * o) k H' μ := by
  have E := X.frame
  have o0 := X.pos
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(X.part i hi').costs.memp, (X.part i hi').costs.memq⟩
  exact ⟨⟨E, mem, U⟩, ⟨⟨E.some, E.first, E.last, fun _ _ => by linarith, E.cut, fun i hi' x y hx hy a => (by linarith : 9 / 10 * o ≤ o).trans (E.low i hi' x y hx hy a), E.apart, E.only, fun _ _ => ⟨le_rfl, le_rfl⟩, fun i hi' => by have := E.cap i hi'; linarith⟩, mem, U⟩⟩

theorem DoorCutsMixedRow.known (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (hw : GrowthOk G (growthNodes N S) lo hi w) : ∀ i < N, DoorTurnsNum (κ i) o (doorCutsX p q i w) :=
  fun _ hi' => doorTurns_known X.links (fun i hi' => (X.part i hi').costs) subset_rfl hi' hw

/-- The two sides of a tour beside a pair, and its price there. -/
theorem doorCutsMixed_at_pair {i : ℕ} (hk : κ i = .cut .pair) (m : (κ i).mask (r i) (l (i + 1)) = true) : l (i + 1) = r i := by
  rw [hk] at m
  exact (by simpa [DoorTurnsKind.mask, DoorCutsKind.mask] using m : r i = l (i + 1)).symm

theorem doorCutsMixed_num_pair {x : Bool → Bool → ℝ} {κ : DoorTurnsKind} (hk : κ = .cut .pair) (hx : DoorTurnsNum κ o x) (b : Bool) : o ≤ x b b ∧ x b b ≤ (2 + 2 / 10000000000) * o := by
  have := hx b b (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])
  unfold fullCutsBand at this
  exact ⟨this.1, by linarith⟩

/-- **The walk of the robot against a tour that walks.** -/
theorem DoorCutsMixedRow.walk_odd (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (h : Odd (closedDeg (growthNodes N S) μ (p 0))) (m : ∀ j < N, (κ j).mask (r j) (l (j + 1)) = true) :
    ∃ l' r', DoorTurnsSides N κ true l' r' ∧ ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.range N, doorCutsX p q j w (r j) (l (j + 1)) + ∑ i ∈ Finset.range (N + 1), g i + doorCutsMixedAim N Q l r ≤
      2 * closedCost (growthNodes N S) μ w + doorCutsMixedAim N Q l' r' + ∑ j ∈ Finset.range N, doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) r r' j + N * (1 / 10000000000 * o) + (∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * (6 / 10000000000 * o) := by
  classical
  have o0 := X.pos
  obtain ⟨D, D9⟩ := X.run U
  have hx := X.known hw
  obtain ⟨l', r', t, odd, key⟩ := doorEndPort_parts D9 X.thin (fun i hi' => (X.part i hi').costs) X.two X.ends hw
  rw [decide_eq_true h] at t
  have key := key l r
  have loss := doorCuts_loss_sum D9 (by linarith) X.two
  rw [Finset.sum_eq_zero (s := Finset.range (N - 1)) fun i hi' => ite_eq_right ((D.whole (U.join_of_odd h)).2 i (by have := Finset.mem_range.1 hi'; omega)), add_zero] at loss
  have cut : ∀ j ∈ Finset.range N, doorCutsX p q j w (r j) (l (j + 1)) ≤ doorCutsMixedLink κ (fun j b => doorCutsX p q j w b b) r r' j + (2 * closedOver S μ w j - doorCutsSave (9 / 10 * o) S p q μ j) + doorCutsMixedNo (κ j) * (6 / 10000000000 * o) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    unfold doorCutsMixedLink doorCutsMixedNo
    by_cases hk : κ j = .cut .pair
    · rw [ite_eq_left hk, ite_eq_left hk, doorCutsMixed_at_pair hk (m j hj)]
      obtain ⟨a, b, e1, e2, e3, e4⟩ := doorCutsMixed_pair_at D (X.thin j hj) hj hk w
      have od : Odd (a + b) := by rw [← e1, ← Nat.not_even_iff_odd]; exact fun h' => Nat.not_even_iff_odd.2 h ((D.parity hj).1 h')
      have n := doorCutsMixed_num_pair hk (hx j hj)
      have c := (doorCutsAny_cut o0 (n false) (n true)).1 od
      have v : r' j = decide (Odd b) := by rw [← e4]; exact (odd j hj (by rw [hk]; simp [DoorTurnsKind.wide, DoorCutsKind.Solo]) (by rw [hk]; rfl)).1
      rw [e2, e3, v]
      have : (if decide (Odd b) = true then doorCutsX p q j w true true else doorCutsX p q j w false false) = doorCutsX p q j w (decide (Odd b)) (decide (Odd b)) := by cases decide (Odd b) <;> rfl
      rw [this] at c
      linarith
    · rw [ite_eq_right hk, ite_eq_right hk]
      have a := doorCutsMixed_no_odd D (X.thin j hj) o0 hj (hx j hj) h (odd j hj) (m j hj)
      have b := doorCutsMixed_save_mono (S := S) (p := p) (q := q) (μ := μ) (by linarith : 9 / 10 * o ≤ o) j
      linarith
  have cut := Finset.sum_le_sum cut
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at cut
  rw [doorCutsMixed_aim X.frame.some X.ends, doorCutsMixed_aim X.frame.some X.ends] at key
  have No : 0 ≤ (N : ℝ) * o := by positivity
  refine ⟨l', r', t, ?_⟩
  rw [D.weight w]
  linarith

/-- What a row that falls apart leaves out is less than `51/10 o`. -/
theorem DoorCutsMixedRow.apart (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) :
    ∃ z b : ℝ, 0 ≤ z ∧ 0 ≤ b ∧ z + b ≤ 51 / 10 * o ∧ (∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) = z ∧
      ∑ i ∈ Finset.range (N + 1), doorInnerLoss (9 / 10 * o) S p q μ i ≤ ∑ i ∈ Finset.range N, doorCutsSave (9 / 10 * o) S p q μ i + N * (1 / 10000000000 * o) + b := by
  classical
  have o0 := X.pos
  obtain ⟨D, D9⟩ := X.run U
  have loss := doorCuts_loss_sum D9 (by linarith) X.two
  have mono : (∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * (9 / 10 * o) else 0) ≤ ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
  have No : 0 ≤ (N : ℝ) * o := by positivity
  exact ⟨_, _, Finset.sum_nonneg fun i _ => by split_ifs <;> positivity, Finset.sum_nonneg fun i _ => by split_ifs <;> positivity, doorForced_apart D o0, rfl, by linarith⟩

/-- **The walk of the robot against a closed tour.** -/
theorem DoorCutsMixedRow.walk_even (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (hB : DoorCutsMixedTop N κ Q false B) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (h : Even (closedDeg (growthNodes N S) μ (p 0))) (m : ∀ j < N, (κ j).mask (r j) (l (j + 1)) = true) :
    ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + ∑ j ∈ Finset.range N, doorCutsX p q j w (r j) (l (j + 1)) + ∑ i ∈ Finset.range (N + 1), g i + doorCutsMixedAim N Q l r + 6 / 5 * (N * o) ≤
      2 * closedCost (growthNodes N S) μ w + B + N * (1 / 10000000000 * o) + (∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * (33 / 10 * o) + 51 / 10 * o := by
  classical
  have o0 := X.pos
  obtain ⟨D, D9⟩ := X.run U
  have hx := X.known hw
  obtain ⟨l', r', t, -, key⟩ := doorEndPort_parts D9 X.thin (fun i hi' => (X.part i hi').costs) X.two X.ends hw
  rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at t
  have key := key l r
  obtain ⟨z, b, z0, b0, zb, hz, loss⟩ := X.apart U
  have cut : ∀ j ∈ Finset.range N, doorCutsX p q j w (r j) (l (j + 1)) + 6 / 5 * o ≤ (2 * closedOver S μ w j - doorCutsSave (9 / 10 * o) S p q μ j) + doorCutsMixedNo (κ j) * (33 / 10 * o) + if closedBetween μ (S j) (S (j + 1)) = 0 then 51 / 10 * o else 0 := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have x3 := (hx j hj _ _ (m j hj)).2
    unfold fullCutsBand at x3
    unfold doorCutsMixedNo
    by_cases hz : closedBetween μ (S j) (S (j + 1)) = 0
    · rw [doorEndPort_zero D9 hj hz, ite_eq_left hz]
      split_ifs <;> linarith
    rw [ite_eq_right hz]
    by_cases hk : κ j = .cut .pair
    · rw [ite_eq_left hk, doorCutsMixed_at_pair hk (m j hj)]
      obtain ⟨a, b, e1, e2, e3, -⟩ := doorCutsMixed_pair_at D (X.thin j hj) hj hk w
      have n := doorCutsMixed_num_pair hk (hx j hj)
      have c := ((doorCutsAny_cut o0 (n false) (n true)).2 (by rw [← e1]; exact (D.parity hj).2 h) (by rwa [← e1])).1
      rw [e2, e3]
      have : doorCutsX p q j w (r j) (r j) ≤ max (doorCutsX p q j w false false) (doorCutsX p q j w true true) := by cases r j; exacts [le_max_left _ _, le_max_right _ _]
      linarith
    · rw [ite_eq_right hk]
      have a := doorCutsMixed_no_even D (X.thin j hj) o0 hj (hx j hj) h
      rw [ite_eq_right hz] at a
      have b := doorCutsMixed_save_mono (S := S) (p := p) (q := q) (μ := μ) (by linarith : 9 / 10 * o ≤ o) j
      linarith
  have cut := Finset.sum_le_sum cut
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hz] at cut
  rw [doorCutsMixed_aim X.frame.some X.ends, doorCutsMixed_aim X.frame.some X.ends] at key
  have := hB.all _ _ t
  rw [D.weight w]
  linarith

/-- **The round trip against a tour that walks.** -/
theorem DoorCutsMixedRow.round_odd (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (hA : DoorCutsMixedTop N κ Q true A) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (h : Odd (closedDeg (growthNodes N S) μ (p 0))) {c : ℕ} {z : ℝ}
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

/-- **A pair, against a closed tour**: `1/10 o` is left. -/
theorem doorCutsMixed_pair_even {x : Bool → Bool → ℝ} {T : ℝ} (h : (∃ b, 2 * x b b + o ≤ T) ∨ 2 * (x false false + x true true) - 2 * o ≤ T) : DoorForcedEven (.cut .pair) o x T := by
  refine ⟨fun d hd => ?_, fun ht => by simp [DoorTurnsKind.turns] at ht⟩
  obtain rfl : DoorCutsKind.pair = d := by simpa using hd
  refine ⟨fun a b e => (by cases e), fun _ e π c W => ?_, fun _ e c W => ?_⟩
  · rcases h with ⟨b, h⟩ | h
    · have := W.link b b (by simp [DoorCutsKind.mask]); linarith
    · have := W.both false rfl rfl; simp only [Bool.not_false] at this; linarith
  · rcases h with ⟨b, h⟩ | h
    · have := W.link b b (by simp [DoorCutsKind.mask]); linarith
    · have := W.both false rfl rfl; simp only [Bool.not_false] at this; linarith

/-- **The round trip against a closed tour.** -/
theorem DoorCutsMixedRow.round_even (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (hB : DoorCutsMixedTop N κ Q false B) (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) (h : Even (closedDeg (growthNodes N S) μ (p 0))) {c : ℕ} {z : ℝ}
    (hz : DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c z) :
    ∑ j ∈ Finset.range (N + 1), doorInnerMode F R l r j w + z + ∑ i ∈ Finset.range (N + 1), g i + doorCutsMixedAim N Q l r + 1 / 10 * (N * o) ≤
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
  have s : 0 ≤ (doorTurnsSum DoorTurnsKind.ones N κ 0 : ℝ) * o := by positivity
  rw [D.weight w]
  linarith

/-- What the parts pay is in their caps, and the numbers `Q` are left. -/
theorem DoorCutsMixedRow.caps (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (hw : GrowthOk G (growthNodes N S) lo hi w) (l r : ℕ → Bool) :
    ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi' => ?_
  have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
  have P := X.part i hi'
  unfold doorInnerMode
  split_ifs
  exacts [by linarith [P.tour w (port_row_sub hi' hw)], by linarith [P.walk w (port_row_sub hi' hw)]]

/-- **All that a walk of the robot keeps.** -/
theorem DoorCutsMixedRow.walk (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (hA : DoorCutsMixedTop N κ Q true A) (hB : DoorCutsMixedTop N κ Q false B) {W m z : ℝ} (hW : DoorCutsMixedRoom N κ Q o A B W) (hm : m ≤ W / 20 * o - N * (5 / 10000000000 * o))
    (hw : GrowthOk G (growthNodes N S) lo hi w) (h : DoorCutsMixedWalk N p q κ Q o F R W w z) :
    z ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| + 3 * (N * o) ∧ ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
      (Odd (closedDeg (growthNodes N S) μ (p 0)) → z + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w) ∧
      (Even (closedDeg (growthNodes N S) μ (p 0)) → z + (∑ i ∈ Finset.range (N + 1), g i + m) + (A - B + 11 / 10 * (N * o)) ≤ 2 * closedCost (growthNodes N S) μ w) := by
  have o0 := X.pos
  obtain ⟨l, r, rfl, mask, gain⟩ := h
  have few := mul_le_mul_of_nonneg_right hW.few o0.le
  have W0 := mul_nonneg hW.pos o0.le
  have rare := mul_le_mul_of_nonneg_right X.rare o0.le
  have J0 : 0 ≤ (∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * o := mul_nonneg (Finset.sum_nonneg fun j _ => doorCutsMixed_no_nonneg _) o0.le
  have long : 500000000 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast X.long.le) o0.le
  refine ⟨?_, fun μ U => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have a := X.caps hw l r
    have b : ∑ j ∈ Finset.range N, doorCutsX p q j w (r j) (l (j + 1)) ≤ ∑ _j ∈ Finset.range N, 3 * o := Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      have := (X.known hw j hj _ _ (mask j hj)).2
      unfold fullCutsBand at this
      linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b
    linarith
  · obtain ⟨l', r', t, a⟩ := X.walk_odd hw U h mask
    have := (gain l' r' t).1
    linarith
  · have a := X.walk_even hB hw U h mask
    obtain ⟨l', r', t, e⟩ := hA.some
    have := (gain l' r' t).2
    rw [e] at this
    linarith

/-- **The walk from the last part** is one of the row read from the other end. -/
theorem DoorCutsMixedRow.other (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) (hA : DoorCutsMixedTop N κ Q true A) (hB : DoorCutsMixedTop N κ Q false B) :
    ∃ W C, DoorCutsMixedRoom N κ Q o A B W ∧ (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) C) ∧ ∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorCutsMixedWalk N p q κ Q o F R W w (C w) := by
  have N0 := X.frame.some
  obtain ⟨f1, f2⟩ := doorForced_ends_of X.first X.last
  have pairs : ∀ κ : DoorTurnsKind, κ.rev = .cut .pair ↔ κ = .cut .pair := fun κ => by rcases κ with (_ | _ | _ | _) | _ | _ <;> simp [DoorTurnsKind.rev, DoorCutsKind.rev]
  have tri : ∀ κ : DoorTurnsKind, doorCutsMixedTri κ.rev = doorCutsMixedTri κ := fun κ => by rcases κ with (_ | _ | _ | _) | _ | _ <;> rfl
  obtain ⟨W, C, h, c, d⟩ := doorCutsMixed_walk (S := fun j => S (N - j)) (p := fun j => p (N - j)) (q := fun j => q (N - j)) (g := fun j => g (N - j)) (Q := fun j => Q (N - j)) (F := fun j => F (N - j)) (R := fun j => R (N - j)) X.long X.pos X.links.rev
    (fun i _ => (X.part (N - i) (by omega)).costs) (by simpa using X.frame.first) (by simpa using X.ends.symm) f1 f2 (by rw [doorCutsMixed_no_back]; exact X.rare) (fun s n h e => by
      have lt := h.lt
      have back : ∀ j < N, doorTurnsBack N κ (N - 1 - j) = (κ j).rev := fun j hj => by unfold doorTurnsBack; rw [show N - 1 - (N - 1 - j) = j by omega]
      have h' : DoorCutsMixedSpan N κ (N - 1 - (s + 1 + n)) n := by
        refine ⟨by omega, fun e => h.aft ?_, fun e => h.fore ?_, fun k hk => ?_⟩
        · unfold doorTurnsBack; rw [e]; rfl
        · unfold doorTurnsBack; rw [show N - 1 - s = N - 1 - (s + 1 + n) + 1 + n by omega, e]; rfl
        · have := h.pair (n - 1 - k) (by omega)
          unfold doorTurnsBack at this
          rw [pairs] at this
          rwa [show N - 1 - (s + 1 + n) + 1 + k = N - 1 - (s + 1 + (n - 1 - k)) by omega]
      have e' : doorCutsMixedTri (κ (N - 1 - (s + 1 + n))) = true := by rw [← tri]; exact e
      have := (X.clear _ _ h').2 e'
      rwa [show N - 1 - (s + 1 + n) + 1 + n = N - 1 - s by omega] at this) hA.rev hB.rev
  simp only [Nat.sub_zero, Nat.sub_self] at c
  rw [firstLinks_nodes_rev] at c d
  exact ⟨W, C, ⟨h.pos, h.few, by have := h.big; rwa [growth_sum_rev N fun j => |Q j|] at this⟩, c, fun w hw => (d w hw).back⟩

/-- **A long row of parts is a part**, with the same invariant. -/
theorem DoorCutsMixedRow.good (X : DoorCutsMixedRow G lo hi N S p q o κ k H' g Q F R) {H'' : ℝ} (H0 : 0 ≤ H'') : ∃ g' Q' F' R', DoorCutsAnyCosts G lo hi (growthNodes N S) (p 0) (p N) H'' g' Q' F' R' := by
  classical
  have o0 := X.pos
  have N0 := X.frame.some
  have E := X.frame
  have P := fun i (hi' : i ≤ N) => (X.part i hi').costs
  obtain ⟨-, -, A, -, -, hA⟩ := doorCutsMixed_top N κ Q true
  obtain ⟨l', r', B, s2, b2, hB⟩ := doorCutsMixed_top N κ Q false
  obtain ⟨l, r, s1, -⟩ := hA.some
  obtain ⟨W₁, C₁, h1, c1, d1⟩ := doorCutsMixed_walk X.long o0 X.links P E.last X.ends X.first X.last X.rare (fun s n h => (X.clear s n h).1) hA hB
  obtain ⟨W₂, C₂, h2, c2, d2⟩ : ∃ W C, DoorCutsMixedRoom N κ Q o A B W ∧ (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p N) (p 0) (growthNodes N S) C) ∧ ∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorCutsMixedWalk N p q κ Q o F R W w (C w) := X.other hA hB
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
  obtain ⟨m, hm⟩ : ∃ m, m = W / 20 * o - N * (5 / 10000000000 * o) := ⟨_, rfl⟩
  have m1 : m ≤ W₁ / 20 * o - N * (5 / 10000000000 * o) := by have := mul_le_mul_of_nonneg_right (min_le_left W₁ W₂) o0.le; rw [hm, hW]; linarith
  have m2 : m ≤ W₂ / 20 * o - N * (5 / 10000000000 * o) := by have := mul_le_mul_of_nonneg_right (min_le_right W₁ W₂) o0.le; rw [hm, hW]; linarith
  have h : DoorCutsMixedRoom N κ Q o A B W := by rcases min_choice W₁ W₂ with e | e <;> rw [hW, e] <;> assumption
  have big := h.big
  have few := mul_le_mul_of_nonneg_right h.few o0.le
  have rare := mul_le_mul_of_nonneg_right X.rare o0.le
  have J0 : 0 ≤ (∑ j ∈ Finset.range N, doorCutsMixedNo (κ j)) * o := mul_nonneg (Finset.sum_nonneg fun j _ => doorCutsMixed_no_nonneg _) o0.le
  have long : 500000000 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast X.long.le) o0.le
  have num : ∑ i ∈ Finset.range (N + 1), |Q i| ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi' => (X.part i (by have := Finset.mem_range.1 hi'; omega)).num
  have w1 := fun w hw => X.walk hA hB h1 m1 hw (d1 w hw)
  have w2 := fun w hw => X.walk hA hB h2 m2 hw (d2 w hw)
  have aQ : |A - B + 11 / 10 * (N * o)| ≤ |A - B| + 11 / 10 * (N * o) := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by linarith : 0 ≤ 11 / 10 * (N * o))])
  have parts : ∀ w, doorThreesParts N l' r' F R 0 w = ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l' r' i w := fun w => by unfold doorThreesParts; rw [Finset.range_eq_Ico]
  have main : ∀ Z : (Sym2 V → ℝ) → ℝ, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c (Z w)) → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      doorThreesParts N l' r' F R 0 w + Z w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| + 9 * (N * o) ∧ ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorThreesParts N l' r' F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w + (A - B + 11 / 10 * (N * o))) ∧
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
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + m, A - B + 11 / 10 * (N * o), fun w => max (C₁ w) (C₂ w), fun w => max (doorThreesParts N l' r' F R 0 w + Z₁ w) (doorThreesParts N l' r' F R 0 w + Z₂ w),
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

/-! ## Rows with up to `5 · 10^8` cuts of any kinds -/

section Short

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- A tour misses a cut at most by `2`. -/
theorem doorCutsMixed_V_le {κ : ℕ → DoorTurnsKind} {l r : ℕ → Bool} : ∀ n i, i + n = N → ∀ x, doorForcedV N κ l r i x ≤ 2 * n := by
  intro n
  induction n with
  | zero => rintro i rfl x; simp only [Nat.add_zero, doorForced_V_last]; omega
  | succ n ih =>
    intro i hi x
    have a := doorForced_V_le (κ := κ) (l := l) (r := r) (show i < N by omega) x false
    have b := ih (i + 1) (by omega) false
    have c : ∀ (κ : DoorTurnsKind) a b, doorForcedMiss κ a b ≤ 2 := fun κ a b => by
      rcases κ with (_ | _ | _ | _) | _ | _ <;> simp only [doorForcedMiss, doorThreesMiss] <;> split_ifs <;> omega
    have := c (κ i) (x ^^ (l i ^^ r i)) false
    omega

/-- **A row is a part if its parts are, for the stronger invariant**: from `2` to `5 · 10^8` cuts of any kinds, and `(31/10 + 14 N / 10^10) o ≤ 2 H'`.  The proof is the one of `doorEndPort_row`; new are the gain `2 N o / 10^10` in place of `N o / 10^10`, and the sums that show that it pays for `|Q|` in the caps. -/
theorem doorCutsMixed_short {κ : ℕ → DoorTurnsKind} {g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorTurnsLinks G lo hi N p q o κ) (T : ∀ i < N, DoorEndPortCut G p q (κ i) i) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort)
    (P₀ : ∀ i ≤ N, DoorCutsAnyCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (N2 : 2 ≤ N) (hN : N ≤ 5 * 10 ^ 8) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (grow : (31 / 10 + N * (14 / 10000000000)) * o ≤ 2 * H') :
    ∃ g' Q' F' R', DoorCutsAnyCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' := by
  classical
  have o0 : 0 < o := E.pos 0 E.some
  have P := fun i (hi' : i ≤ N) => (P₀ i hi').costs
  have N0 : 0 < N := by omega
  have hN' : (N : ℝ) ≤ 500000000 := by exact_mod_cast hN
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(P i hi').memp, (P i hi').memq⟩
  have ones := doorTurns_sum_rev (N := N) (κ := κ) DoorTurnsKind.ones fun k => (doorTurns_rev_counts k).1
  obtain ⟨c, hc⟩ : ∃ c, doorTurnsSum DoorTurnsKind.ones N κ 0 + c = min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0) :=
    ⟨_, Nat.add_sub_cancel' (le_min (doorForced_gift_ones N κ) (by have := doorForced_gift_ones N (doorTurnsBack N κ); omega))⟩
  obtain ⟨l, r, s1, b1⟩ := doorTurns_best N κ true (fun l r => doorInnerAim N Q l r - 2 * (doorForcedV N κ l r 0 (l 0) : ℝ) * o) fun l r l' r' h => by
    rw [doorCuts_aim_congr h, doorForced_V_congr (κ' := κ) (fun _ _ => rfl) h N 0 (by omega), (h 0 (Nat.zero_le _)).1]
  obtain ⟨l', r', s2, b2⟩ := doorTurns_best N κ false (fun l r => doorInnerAim N Q l r) fun l r l' r' h => doorCuts_aim_congr h
  obtain ⟨⟨Z₁, c1, c3⟩, Z₂, d1, d3⟩ := doorEndPort_half K first last P o0 hc N0 E.first E.last s1 s2
  obtain ⟨⟨Z₃, c4, c6⟩, Z₄, d4, d6⟩ : DoorEndPortPlans G lo hi N S p q κ o l r l' r' F R c (p N) (p 0) := by
    obtain ⟨f1, f2⟩ := doorForced_ends_of first last
    have ends : p (N - 0) = q (N - 0) ∧ p (N - N) = q (N - N) := by simpa using ⟨E.last, E.first⟩
    have := doorEndPort_half K.rev f1 f2 (fun i _ => P (N - i) (by omega)) o0 (c := c) (by rw [ones, hc, doorPackedTurns_gift_back, min_comm]) N0 ends.1 ends.2 s1.rev s2.rev
    simp only [Nat.sub_zero, Nat.sub_self] at this
    exact this.back first last N0 s1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = doorTurnsSum DoorTurnsKind.ones N κ 0 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * (doorForcedV N κ l r 0 (l 0) : ℝ) * o := ⟨_, rfl⟩
  have num : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ i < N, DoorTurnsNum (κ i) o (doorCutsX p q i w) := fun w hw i hi' => doorTurns_known K P subset_rfl hi' hw
  have No : (N : ℝ) * o ≤ 500000000 * o := mul_le_mul_of_nonneg_right hN' o0.le
  have No' : 0 ≤ (N : ℝ) * o := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = N * (2 / 10000000000 * o) := ⟨_, rfl⟩
  have g0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).posg
  -- each pair of a walk and a round trip
  have main : ∀ {Z Z' : (Sym2 V → ℝ) → ℝ}, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedWalkRow N κ o l r (fun j => doorCutsX p q j w) c (Z w)) →
      (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c (Z' w)) → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      (doorThreesParts N l r F R 0 w + Z w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| + 9 * (N * o) ∧ doorThreesParts N l' r' F R 0 w + Z' w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| + 9 * (N * o)) ∧
      ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - (o - 7 / 2 * m))) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z z', z ≤ 31 / 10 * o + 7 * m ∧ z' ≤ 31 / 10 * o + 7 * m ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z ≤ 0 ∧ z' ≤ 0) ∧
          doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - (o - 7 / 2 * m)) ≤ 2 * closedCost (growthNodes N S) μ w + z ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w + z') := by
    intro Z Z' W1 W2 w hw
    have y1 := W1 w hw
    have y2 := W2 w hw
    have rest : ∀ l r, doorThreesParts N l r F R 0 w = ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w := fun l r => by unfold doorThreesParts; rw [Finset.range_eq_Ico]
    rw [rest, rest]
    refine ⟨?_, fun μ U => ?_⟩
    · have caps : ∀ l r, ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| := fun l r => by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i hi' => ?_
        have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
        unfold doorInnerMode
        split_ifs
        exacts [by linarith [(P₀ i hi').tour w (port_row_sub hi' hw)], by linarith [(P₀ i hi').walk w (port_row_sub hi' hw)]]
      have u1 := caps l r
      have u2 := caps l' r'
      have := y1.low
      have := y2.base.low
      constructor <;> linarith
    · have D : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, mem, U⟩
      obtain ⟨u, v, t, odd, key⟩ := doorEndPort_parts D T P hne hQ hw
      have loss := doorCuts_loss_sum D o0 hne
      have k1 := key l r
      have k2 := key l' r'
      rw [D.weight w]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [decide_eq_true h] at t
        have ap := (doorInner_apart D o0).1 (U.join_of_odd h)
        have z' : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have cut := fun i (hi' : i < N) => doorEndPort_off_odd (l' := u) (r' := v) D (T i hi') o0 hi' (num w hw i hi') h (odd i hi')
        have a := y1.odd _ u v t cut
        have b := y2.base.odd _ u v t cut
        rw [Nat.cast_one] at b
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at a b
        rw [← hX] at a
        rw [← hs] at b
        have := b1 u v t
        rw [← hX] at this
        constructor <;> linarith
      · rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at t
        have a := y1.even _ fun i (hi' : i < N) => doorEndPort_off_even_walk D (T i hi') o0 hi' (num w hw i hi') h
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at a
        rw [← hX, ← hs] at a
        obtain ⟨x, x1, x2, b⟩ := doorEndPort_round_even D T first last hc N2 (by omega) hne (num w hw) h y2
        have := b2 u v t
        have ap := doorForced_apart D o0
        refine ⟨(∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) + (∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0) - (2 * o - 7 * m), x + m, by linarith, by linarith, fun J => ⟨?_, ?_⟩, by linarith, by linarith⟩
        · obtain ⟨a, b⟩ := D.whole J
          rw [Finset.sum_eq_zero fun i hi' => ite_eq_right (a i (Finset.mem_range.1 hi')), Finset.sum_eq_zero fun i hi' => ite_eq_right (b i (by have := Finset.mem_range.1 hi'; omega))]
          linarith
        · have := x2 J
          linarith
  have m1 := main c1 d1
  have m2 := main c4 d4
  have num' : ∑ i ∈ Finset.range (N + 1), |Q i| ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi' => (P₀ i (by have := Finset.mem_range.1 hi'; omega)).num
  have aims : |doorInnerAim N Q l r - doorInnerAim N Q l' r'| ≤ ∑ i ∈ Finset.range (N + 1), |Q i| := by
    unfold doorInnerAim
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs <;> simp
  have X4 : X ≤ 4 * (N * o) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (doorCutsMixed_V_le (N := N) (κ := κ) (l := l) (r := r) N 0 (by omega) (l 0))) o0.le
    push_cast at this
    rw [hX]
    linarith
  have Q0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), |Q i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have sc : (s + c) * o ≤ N * o := by
    refine mul_le_mul_of_nonneg_right ?_ o0.le
    rw [hs]
    have a : doorTurnsSum doorForcedGift N κ 0 ≤ N := by
      refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
      rcases κ j with (_ | _ | _ | _) | _ | _ <;> simp [doorForcedGift]
    exact_mod_cast (hc.le.trans (min_le_left _ _)).trans a
  have sc0 : 0 ≤ (s + c) * o := by rw [hs]; positivity
  have two : 2 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N2) o0.le
  have aQ : |doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - (o - 7 / 2 * m)| ≤ ∑ i ∈ Finset.range (N + 1), |Q i| + 6 * (N * o) := by
    obtain ⟨a, b⟩ := abs_le.1 aims
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + m, doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - (o - 7 / 2 * m),
    fun w => max (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w), fun w => max (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w),
    ⟨growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (c3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
    fun B hB => (d3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (d6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => (max_le (m1 w hw).1.1 (m2 w hw).1.1).trans (by linarith), fun w hw => (max_le (m1 w hw).1.2 (m2 w hw).1.2).trans (by linarith)⟩,
    by linarith, fun w hw => by have := max_le (m1 w hw).1.1 (m2 w hw).1.1; linarith, fun w hw => by have := max_le (m1 w hw).1.2 (m2 w hw).1.2; linarith⟩
  · obtain ⟨a1, a2⟩ := ((m1 w hw).2 μ U).1 h
    obtain ⟨a3, a4⟩ := ((m2 w hw).2 μ U).1 h
    constructor
    · rcases max_choice (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w) with e | e <;> rw [e] <;> assumption
    · rcases max_choice (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w) with e | e <;> rw [e] <;> assumption
  · obtain ⟨z, z', -, -, z1, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨y, y', -, -, z2, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    obtain ⟨z1, z3⟩ := z1 J
    obtain ⟨z2, z4⟩ := z2 J
    constructor
    · rcases max_choice (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w) with e | e <;> rw [e] <;> linarith
  · obtain ⟨z, z', z1, z3, -, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨y, y', z2, z4, -, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    constructor
    · rcases max_choice (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w) with e | e <;> rw [e] <;> linarith

end Short

/-! ## Rows with cuts of all kinds, and nested rows -/

section Names

/-- **What the name of a cut tells of its kind**; `a`, `b` say that the part before it or behind it has one port. -/
structure DoorCutsMixedNamed (m : MissKind) (κ : DoorTurnsKind) (a b : Prop) : Prop where
  pair : κ = .cut .pair ↔ m = .pair
  three : doorCutsMixedTri κ = true → m = .three
  back : doorCutsMixedIn κ ≠ none → ¬ b → m = .one ∨ m = .into
  front : doorCutsMixedIn κ.rev ≠ none → ¬ a → m = .one ∨ m = .out

/-- It counts the cuts that are no pairs. -/
def doorCutsMixedOther : MissKind → ℕ
  | .pair => 0
  | _ => 1

/-- **The order of the cuts** `0, …, M` of a row: at least two cuts, and
* at most `5 · 10^8` cuts, of any kinds; or
* any number of cuts, at most one in `2.5 · 10^7` no pair (those at the ends count), and a condition on cuts with three links: let `s < t` be neighbours among the cuts that are no pairs.  If `t` has three links then `s` is not `one` or `into`; if `s` has three links then `t` is not `one` or `out`. -/
structure DoorCutsMixedOrder (M : ℕ) (k : ℕ → MissKind) : Prop where
  more : 1 ≤ M
  few : M + 1 ≤ 5 * 10 ^ 8 ∨ (25000000 * ∑ i ∈ Finset.range (M + 1), doorCutsMixedOther (k i) ≤ M + 1 ∧ ∀ s t, s < t → t ≤ M → k s ≠ .pair → k t ≠ .pair → (∀ j, s < j → j < t → k j = .pair) →
    (k t = .three → ¬ (k s = .one ∨ k s = .into)) ∧ (k s = .three → ¬ (k t = .one ∨ k t = .out)))

variable {V : Type} {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **A name for every cut**, as `doorEndPort_named`, whose proof this follows; new is that the name tells the kind. -/
theorem doorCutsMixed_named {i : ℕ} {m : MissKind} {f : ℕ → Bool} (c : MissCut G p q i m) (hf : m = .pair → ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ a = b) (ne : p i ≠ q i ∨ p (i + 1) ≠ q (i + 1)) :
    ∃ κ : DoorTurnsKind, (∀ a b, κ.mask a b = true → G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))) ∧
      DoorEndPortCut G (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ i ∧ (p i = q i → DoorForcedAft κ.sort) ∧ (p (i + 1) = q (i + 1) → DoorForcedFore κ.sort) ∧ DoorCutsMixedNamed m κ (p i = q i) (p (i + 1) = q (i + 1)) := by
  obtain ⟨k1, k2⟩ := doorEndPort_kinds c
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have ports : ∀ j, doorInnerPort (p j) (q j) (f j) = doorInnerPort (p j) (q j) (!f j) ↔ p j = q j := fun j => by cases f j; exacts [Iff.rfl, eq_comm]
  have single : (m = .into ∧ p i = q i) ∨ (m = .out ∧ p (i + 1) = q (i + 1)) ∨ m = .one → _ := fun h => doorShort_single (k := fun _ => m) c h
  have shut : ∀ {κ : DoorTurnsKind}, κ.ones = 0 → ¬ κ.wide.Solo := fun {κ} h hs => by
    rcases κ with c | v | u
    · obtain ⟨a, b, rfl⟩ : c.Solo := hs
      exact absurd h (by simp [DoorTurnsKind.ones])
    all_goals exact absurd hs (doorCuts_not_solo (Or.inr (Or.inl rfl)))
  by_cases one : (m = .into ∧ p i = q i) ∨ (m = .out ∧ p (i + 1) = q (i + 1)) ∨ m = .one
  · obtain ⟨c', d, h1, h2, h3, h4⟩ := single one
    obtain ⟨a, rfl⟩ := doorInner_port_of h1
    obtain ⟨b, rfl⟩ := doorInner_port_of h2
    refine ⟨.cut (.one (a ^^ f i) (b ^^ f (i + 1))), fun a' b' e => ?_, Or.inl ⟨⟨fun a' b' e a'' b'' ad => ?_, fun hs => absurd ⟨_, _, rfl⟩ hs, fun hs => absurd ⟨_, _, rfl⟩ hs⟩, fun ht => absurd ht (by simp [DoorTurnsKind.turns])⟩, fun _ => Or.inl rfl, fun _ => Or.inl rfl, ?_⟩
    · simp only [DoorTurnsKind.mask, DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at e
      rw [e.1, e.2]
      simpa using h3
    · simp only [DoorTurnsKind.wide] at e
      cases e
      simp only [doorInner_port_xor] at ad ⊢
      simpa using h4 _ _ (po _ _) (po _ _) ad
    · rcases one with ⟨rfl, e⟩ | ⟨rfl, e⟩ | rfl
      · exact ⟨by simp, by simp [doorCutsMixedTri], fun _ _ => Or.inr rfl, fun _ e' => absurd e e'⟩
      · exact ⟨by simp, by simp [doorCutsMixedTri], fun _ e' => absurd e e', fun _ _ => Or.inr rfl⟩
      · exact ⟨by simp, by simp [doorCutsMixedTri], fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩
  · rw [not_or, not_or] at one
    -- a cut between two parts with two ports
    have inner : ∀ {κ : DoorTurnsKind}, κ.ones = 0 → (p i ≠ q i → p (i + 1) ≠ q (i + 1) → DoorCutsMixedNamed m κ (p i = q i) (p (i + 1) = q (i + 1))) → p i ≠ q i → p (i + 1) ≠ q (i + 1) → (∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ κ.mask a b = true) →
        ∃ κ : DoorTurnsKind, (∀ a b, κ.mask a b = true → G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))) ∧
          DoorEndPortCut G (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ i ∧ (p i = q i → DoorForcedAft κ.sort) ∧ (p (i + 1) = q (i + 1) → DoorForcedFore κ.sort) ∧ DoorCutsMixedNamed m κ (p i = q i) (p (i + 1) = q (i + 1)) := fun {κ} h1 nm n1 n2 h => by
      refine ⟨κ, fun a b => (h a b).2, Or.inl ⟨⟨fun a b e => absurd ⟨a, b, e⟩ (shut h1), fun _ a b ad => ?_, fun _ => ⟨fun e => n1 ((ports i).1 e), fun e => n2 ((ports (i + 1)).1 e)⟩⟩, fun _ a b ad => ?_⟩, fun e => absurd e n1, fun e => absurd e n2, nm n1 n2⟩
      · simp only [doorInner_port_xor] at ad
        have := (h a b).1 ad
        cases κ with
        | cut c => exact this
        | into v => rfl
        | out u => rfl
      · simp only [doorInner_port_xor] at ad
        exact (h a b).1 ad
    cases m with
    | one => exact absurd rfl one.2.2
    | full =>
      have adj : ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) := fun a b => c _ _ (po _ _) (po _ _)
      by_cases n1 : p i = q i
      · have n2 := ne.resolve_left fun h => h n1
        exact ⟨.out true, fun a b _ => adj a b, Or.inr (Or.inl ⟨(ports i).2 n1, fun e => n2 ((ports (i + 1)).1 e), true, rfl⟩), fun _ => Or.inr rfl, fun e => absurd e n2, by simp, by simp [doorCutsMixedTri], by simp [doorCutsMixedIn], fun _ e' => absurd n1 e'⟩
      · by_cases n2 : p (i + 1) = q (i + 1)
        · exact ⟨.into true, fun a b _ => adj a b, Or.inr (Or.inr ⟨fun e => n1 ((ports i).1 e), (ports (i + 1)).2 n2, true, rfl⟩), fun e => absurd e n1, fun _ => Or.inr rfl, by simp, by simp [doorCutsMixedTri], fun _ e' => absurd n2 e', by simp [doorCutsMixedIn, DoorTurnsKind.rev]⟩
        · exact inner (κ := .cut .full) rfl (fun _ _ => ⟨by simp, by simp [doorCutsMixedTri], by simp [doorCutsMixedIn], by simp [doorCutsMixedIn, DoorTurnsKind.rev, DoorCutsKind.rev]⟩) n1 n2 fun a b => ⟨fun _ => rfl, fun _ => adj a b⟩
    | pair => exact inner (κ := .cut .pair) rfl (fun _ _ => ⟨by simp, by simp [doorCutsMixedTri], by simp [doorCutsMixedIn], by simp [doorCutsMixedIn, DoorTurnsKind.rev, DoorCutsKind.rev]⟩) (fun e => by simpa using k1 e) (fun e => by simpa using k2 e) fun a b => (hf rfl a b).trans (by simp [DoorTurnsKind.mask, DoorCutsKind.mask])
    | three =>
      obtain ⟨κ, h⟩ := doorCuts_named_three (f := f) c
      rcases h with ⟨h, -⟩ | ⟨h, h'⟩
      · simp at h
      · obtain ⟨u, v, rfl⟩ : κ.Tri := by simpa using h
        exact inner (κ := .cut (.three u v)) rfl (fun _ _ => ⟨by simp, by simp [doorCutsMixedTri], by simp [doorCutsMixedIn], by simp [doorCutsMixedIn, DoorTurnsKind.rev, DoorCutsKind.rev]⟩) (fun e => by simpa using k1 e) (fun e => by simpa using k2 e) h'
    | into =>
      obtain ⟨v, h⟩ := doorTurns_named.1 c
      exact inner (κ := .into v) rfl (fun _ _ => ⟨by simp, by simp [doorCutsMixedTri], by simp [doorCutsMixedIn], by simp [doorCutsMixedIn, DoorTurnsKind.rev]⟩) (fun e => one.1 ⟨rfl, e⟩) (fun e => by simpa using k2 e) h
    | out =>
      obtain ⟨u, h⟩ := doorTurns_named.2 c
      exact inner (κ := .out u) rfl (fun _ _ => ⟨by simp, by simp [doorCutsMixedTri], by simp [doorCutsMixedIn], by simp [doorCutsMixedIn, DoorTurnsKind.rev]⟩) (fun e => by simpa using k1 e) (fun e => one.2.1 ⟨rfl, e⟩) h

variable [DecidableEq V]

/-- **A layout of a row with the order `DoorCutsMixedOrder` is a part if its parts are**, for the stronger invariant.  The parts have the bound `9/10 o`, and the next cut is at least `19/10 o`. -/
theorem doorCutsMixed_layout {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (ord : DoorCutsMixedOrder (N - 1) k) (grow : 19 / 10 * o ≤ H')
    (h : ∀ i ≤ N, DoorCutsAnyGood G lo hi (S i) (p i) (q i) (9 / 10 * o)) : DoorCutsAnyGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  classical
  have E₀ := X.frame
  have long : 2 ≤ N := by have := ord.more; omega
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
    by_cases N9 : N ≤ 5 * 10 ^ 8
    · have hN : (N : ℝ) ≤ 500000000 := by exact_mod_cast N9
      exact doorCutsMixed_short E' K (fun i hi' => (hκ i hi').2.1) first last P long N9 two ends (by nlinarith)
    · obtain ⟨rare, clear⟩ := ord.few.resolve_left (by omega)
      have tag := fun i hi' => (hκ i hi').2.2.2.2
      refine DoorCutsMixedRow.good (k := k) (κ := κ) (g := g) (Q := Q) (F := F) (R := R) (H' := H') ⟨by omega, E', K, fun i hi' => (hκ i hi').2.1, first, last, two, P, ends, ?_, fun s n h => ?_⟩ (by linarith)
      · have e : ∑ j ∈ Finset.range N, doorCutsMixedNo (κ j) = (∑ i ∈ Finset.range N, doorCutsMixedOther (k i) : ℕ) := by
          push_cast
          refine Finset.sum_congr rfl fun j hj => ?_
          have := (tag j (Finset.mem_range.1 hj)).pair
          unfold doorCutsMixedNo
          by_cases a : κ j = .cut .pair
          · rw [ite_eq_left a, this.1 a]; simp [doorCutsMixedOther]
          · rw [ite_eq_right a]
            have b : k j ≠ .pair := fun b => a (this.2 b)
            revert b
            cases k j <;> simp [doorCutsMixedOther]
        rw [e]
        rw [show N - 1 + 1 = N by omega] at rare
        exact_mod_cast rare
      · have lt := h.lt
        have a := tag s (by omega)
        have b := tag (s + 1 + n) lt
        have c := clear s (s + 1 + n) (by omega) (by omega) (fun e => h.fore (a.pair.2 e)) (fun e => h.aft (b.pair.2 e)) fun j h1 h2 => by
          have := h.pair (j - (s + 1)) (by omega)
          rw [show s + 1 + (j - (s + 1)) = j by omega] at this
          exact (tag j (by omega)).pair.1 this
        refine ⟨fun t => by_contra fun e => ?_, fun t => by_contra fun e => ?_⟩
        · exact c.1 (b.three t) (a.back e (X.two (s + 1) (by omega) (by omega)))
        · exact c.2 (a.three t) (b.front e (X.two (s + 1 + n) (by omega) lt))
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  have ne : p 0 ≠ p N := fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).costs.memp) (e ▸ (eN ▸ (P N le_rfl).costs.memp))
  simp only [e0, eN] at Y
  exact ⟨g', Q', F', R', Y, fun e => absurd e ne⟩

end Names

section Orders

variable {M : ℕ} {k : ℕ → MissKind}

/-- **At most one inner cut that is no pair.**  Any number of cuts, from two on; the first cut is full or `into`, the last one full or `out`, and all others are pairs but for the cut `a`, which may have any kind.  Only if `a` has three links and the row more than `5 · 10^8` cuts, the first and the last cut have to be full. -/
theorem doorCutsMixed_single (M1 : 1 ≤ M) (first : k 0 = .full ∨ k 0 = .into) (last : k M = .full ∨ k M = .out) {a : ℕ} (inner : ∀ i, 0 < i → i < M → i ≠ a → k i = .pair) (three : k a = .three → M + 1 ≤ 5 * 10 ^ 8 ∨ (k 0 = .full ∧ k M = .full)) : DoorCutsMixedOrder M k := by
  refine ⟨M1, or_iff_not_imp_left.2 fun big => ⟨?_, fun s t st tM ks kt no => ?_⟩⟩
  · have : ∑ i ∈ Finset.range (M + 1), doorCutsMixedOther (k i) ≤ ∑ i ∈ Finset.range (M + 1), ((if i = 0 then 1 else 0) + (if i = M then 1 else 0) + if i = a then 1 else 0) := Finset.sum_le_sum fun i hi => by
      have h1 := Finset.mem_range.1 hi
      by_cases h : 0 < i ∧ i < M ∧ i ≠ a
      · rw [inner i h.1 h.2.1 h.2.2]; exact Nat.zero_le _
      · have : doorCutsMixedOther (k i) ≤ 1 := by cases k i <;> simp [doorCutsMixedOther]
        refine this.trans ?_
        split_ifs <;> omega
    have c : ∀ b, (∑ i ∈ Finset.range (M + 1), if i = b then 1 else 0) ≤ 1 := fun b => by rw [Finset.sum_ite_eq']; split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    have := c 0
    have := c M
    have := c a
    omega
  · have at3 : ∀ i ≤ M, k i = .three → i = a := fun i hi e => by
      by_contra ne
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · rcases first with h | h <;> rw [h] at e <;> cases e
      · rcases Nat.lt_or_ge i M with h | h
        · rw [inner i i0 h ne] at e; cases e
        · obtain rfl : i = M := by omega
          rcases last with h | h <;> rw [h] at e <;> cases e
    constructor
    · intro e
      obtain rfl := at3 t tM e
      obtain rfl : s = 0 := by by_contra h; exact ks (inner s (by omega) (by omega) (by omega))
      rw [((three e).resolve_left big).1]
      simp
    · intro e
      obtain rfl := at3 s (by omega) e
      obtain rfl : t = M := by by_contra h; exact kt (inner t (by omega) (by omega) (by omega))
      rw [((three e).resolve_left big).2]
      simp

/-- Rows with rails are allowed, with any number of cuts. -/
theorem doorCutsMixed_of_rails (h : DoorCutsAnyRails M k) : DoorCutsMixedOrder M k :=
  doorCutsMixed_single (a := 0) h.more (Or.inl h.first) (Or.inl h.last) (fun i h0 h1 _ => h.inner i h0 h1) fun e => by rw [h.first] at e; cases e

end Orders

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows with the order `DoorCutsMixedOrder`**: single nodes, single links with an interval of factor at most `2 (1 + 10^-10)`, and such rows.  The parts of a row have the bound `9/10 o`, and the next cut is at least `19/10 o`. -/
inductive DoorCutsMixedNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorCutsMixedNest G lo hi {v} v v H
  | link {a b : V} {H : ℝ} (hab : G.Adj a b) (l0 : 0 < lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * lo s(a, b)) (hH : hi s(a, b) ≤ H) : DoorCutsMixedNest G lo hi {a, b} a b H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorCutsMixedNest G lo hi S p q H) : DoorCutsMixedNest G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout DoorCutsMixedOrder G lo hi N S p q H o k H') (grow : 19 / 10 * o ≤ H') (h : ∀ i, i ≤ N → DoorCutsMixedNest G lo hi (S i) (p i) (q i) (9 / 10 * o)) :
      DoorCutsMixedNest G lo hi (growthNodes N S) (p 0) (p N) H'

variable {S : Finset V} {p q : V} {H : ℝ}

/-- **Nested rows of any depth are parts.** -/
theorem doorCutsMixed_nest (h : DoorCutsMixedNest G lo hi S p q H) : DoorCutsAnyGood G lo hi S p q H := by
  induction h with
  | node v hH => exact doorCutsAny_node v hH
  | link hab l0 h h2 hH => exact doorCutsAny_link hab l0 h h2 hH
  | flip _ ih => exact ih.flip
  | row X grow _ ih => exact doorCutsMixed_layout X X.order grow ih

/-- The ports are in the part. -/
theorem DoorCutsMixedNest.mem (h : DoorCutsMixedNest G lo hi S p q H) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, P, -⟩ := doorCutsMixed_nest h
  exact ⟨P.costs.memp, P.costs.memq⟩

/-- A copy of such rows inside another graph. -/
theorem DoorCutsMixedNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorCutsMixedNest G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsMixedNest G' lo' hi' (S.map f) (f p) (f q) H := by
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
    exact DoorCutsMixedNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ grow
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

/-! ## Instances of any length and depth -/

section Boxes

variable {M : ℕ} {o H : ℝ} {X : GrowthBox}

/-- **Trees of boxes**: one link, or a row of `M` boxes between two nodes with the order `DoorCutsMixedOrder`.  The number is the bound of the box: the cuts of the row around it weigh at least `10/9` of it. -/
inductive DoorCutsMixedTree : ℝ → GrowthBox → Prop
  | flip {H : ℝ} {X : GrowthBox} (h : DoorCutsMixedTree H X) : DoorCutsMixedTree H (oneSidedFlip X)
  | link {X : Fin 0 → GrowthBox} {o H : ℝ} (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny 0 κ) (hH : 2 * (c s(firstDoor X false 0, firstDoor X false 1) * o) ≤ H) : DoorCutsMixedTree H (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o H : ℝ} (h0 : 0 < o) (h : ∀ j, DoorCutsMixedTree (9 / 10 * o) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorCutsMixedOrder M κ) (grow : 19 / 10 * o ≤ H) :
      DoorCutsMixedTree H (missBox X o c κ)

/-- These trees are trees of `EstimatesDoorPairs`, also for a greater bound. -/
theorem DoorCutsMixedTree.pairs (h : DoorCutsMixedTree H X) : ∀ {H₁}, H ≤ H₁ → DoorPairsTree DoorManyCutsAny H₁ X := by
  induction h with
  | flip _ ih => exact fun l => .flip (ih l)
  | link h0 hc hκ hH => exact fun l => .row h0 (fun j => j.elim0) hc hκ (by have := le_mul_of_one_le_left h0.le (hc s(firstDoor _ false 0, firstDoor _ false 1)).1; linarith)
  | row h0 _ hc hκ grow ih => exact fun l => .row h0 (fun j => ih j (by linarith)) hc ⟨hκ.kind, trivial⟩ (by linarith)

/-- **The nested rows of such a tree.** -/
theorem DoorCutsMixedTree.box (h : DoorCutsMixedTree H X) : @DoorCutsMixedNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) H := by
  induction h with
  | @flip H X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsMixedNest.flip ih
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
    have : @DoorCutsMixedNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (@Finset.univ (GrowthSum X) fR) (firstDoor X false 0) (firstDoor X false (0 + 1)) H := by
      rw [show @Finset.univ (GrowthSum X) fR = _ from nodes.symm.trans two]
      refine @DoorCutsMixedNest.link (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi _ _ H (doorCutsBound_adj K.frame rfl) ?_ ?_ ?_ ?_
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
    have part : ∀ i ≤ M + 1, @DoorCutsMixedNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (9 / 10 * o) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; exact .node _ (by linarith)
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ (by linarith)
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsMixedNest.row K grow part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Trees of any depth** are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorCutsMixed_tree (h : DoorCutsMixedTree H X) :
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
  have Y : DoorCutsMixedNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) H :=
    DoorCutsMixedNest.copy e.toEmbedding (show DoorCutsMixedNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) H from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_good (doorCutsMixed_nest Y).inner

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCutsMixed_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (H : ℝ), DoorCutsMixedTree H X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, H, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorCutsMixed_tree h1).2 I h2)

/-- **Every depth.**  The cuts of level `n + 1` weigh `(19/9)^(n+1)`; its row has `ℓ n + 1` cuts of the kinds `z n`, with the order `DoorCutsMixedOrder`.  The constant depends neither on the depth nor on the lengths. -/
theorem doorCutsMixed_all_levels (ℓ : ℕ → ℕ) (z : ℕ → ℕ → MissKind) (hz : ∀ n, DoorPairsPattern DoorCutsMixedOrder (ℓ n) (z n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = doorCutsBoundLink (9 / 10) ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) ((19 / 9) ^ (n + 1)) (fun _ => 1) (z n)) ∧
      ∀ n, DoorCutsMixedTree (19 / 10 * (19 / 9) ^ n) (Y n) ∧ (∃ K : Known, FirstCopy (Y n) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (Y n) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  let Y : ℕ → GrowthBox := fun n => Nat.rec (doorCutsBoundLink (9 / 10)) (fun n B => missBox (fun _ : Fin (ℓ n) => B) ((19 / 9) ^ (n + 1)) (fun _ => 1) (z n)) n
  have tree : ∀ n, DoorCutsMixedTree (19 / 10 * (19 / 9) ^ n) (Y n) := fun n => by
    induction n with
    | zero => exact .link (by norm_num) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩ (by norm_num)
    | succ n ih =>
      refine .row (by positivity) (fun _ => ?_) (fun _ => rowLengths_one) (hz n) le_rfl
      rw [show 9 / 10 * (19 / 9 : ℝ) ^ (n + 1) = 19 / 10 * (19 / 9) ^ n by rw [pow_succ]; ring]
      exact ih
  exact ⟨Y, rfl, fun _ => rfl, fun n => ⟨tree n, doorCutsMixed_tree (tree n)⟩⟩

/-- The kinds of the cuts of a row of `M` boxes: full at the ends, `m` at the place `a`, and pairs. -/
def doorCutsMixedKinds (M a : ℕ) (m : MissKind) (i : ℕ) : MissKind := if i = 0 ∨ i = M then .full else if i = a then m else .pair

/-- **One inner cut of any kind, at any place, in a row of any length** is allowed. -/
theorem doorCutsMixed_kinds (M1 : 1 ≤ M) (a : ℕ) (m : MissKind) : DoorPairsPattern DoorCutsMixedOrder M (doorCutsMixedKinds M a m) := by
  have e0 : doorCutsMixedKinds M a m 0 = .full := ite_eq_left (Or.inl rfl)
  have eM : doorCutsMixedKinds M a m M = .full := ite_eq_left (Or.inr rfl)
  refine ⟨fun i hi => ?_, doorCutsMixed_single M1 (Or.inl e0) (Or.inl eM) (a := a) (fun i h0 h1 ne => ?_) fun _ => Or.inr ⟨e0, eM⟩⟩
  · by_cases h : i = 0 ∨ i = M
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · unfold doorCutsMixedKinds
    rw [ite_eq_right (by omega), ite_eq_right ne]

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsMixed
