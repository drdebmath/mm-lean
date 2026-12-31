module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorCutsMany

@[expose] public section

/-!
# Online exploration, variant `estimates`: long rows with full, `into`, `out` or three-link cuts everywhere, over parts with large numbers, at `ϑ = 2`

Hub task #8076 (continues #8057, `EstimatesDoorCutsMany`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**Items (1) and (2) of the task are answered in part**, on the positive side: rows with one kind (full, three links, `into` or `out`) at every inner cut are parts at growth `19/9`, for any number of cuts, *if the numbers `Q` of their parts are large on average*.
For small numbers both items stay open.  **Item (3)**, growth below `19/9`, is not answered.  No row of parts that is not a part is given.

*Growth* is the factor from the lower end `o` of the cuts of a row to the lower end of the cuts beside that row.  The words for cuts are those of `EstimatesDoorForced` and `EstimatesDoorEndPort`; the invariant `DoorCutsAnyCosts` is the one of `EstimatesDoorCutsAny`.

## Results

1. **Rows whose parts pay** (`doorCutsHeavy_row`, `doorCutsHeavy_layout`).  A row of `N ≥ 2` cuts is a part again if `120 N o ≤ ∑ |Q_i|` over its parts (or `N ≤ 5 · 10^8`), and
   * behind the first cut no cut is `one` or `out`; or
   * before the last cut no cut is `one` or `into` (`DoorCutsHeavyOrder`).

   So pairs, full cuts, cuts with three links and `into` cuts may stand in any order and number, and also `out` in place of `into`.  The parts have the bound `9/10 o`, the next cut is at least `19/10 o`.
2. **Long rows have large numbers**: if such a row has no cut with three links, then its number is at least `(99/100 N - 1) o`.  So the condition on the parts holds if they are rows of this kind that are long enough.
3. **The patterns are new** (`doorCutsHeavy_kinds`): full cuts at both ends and one kind, full, three, `into` or `out`, at every inner cut.  For more than `5 · 10^8` cuts the order `DoorCutsManyOrder` allows none of them.
4. **Every depth and every length** (`doorCutsHeavy_all_levels`): nests with growth exactly `19/9`, with at least `300` boxes in each row, no cut with three links, and any order as in 1.  Only the first row has at most `5 · 10^8` cuts.  Full cuts everywhere are a case (`doorCutsHeavy_all_full`).
   One more row on top may have cuts with three links too (`doorCutsHeavy_top`), at every inner cut if one likes.
   `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on trees of such rows and those of `EstimatesDoorCutsMany` (`doorCutsHeavy_tree`), so no family of them proves row E2 at `ϑ = 2` (`doorCutsHeavy_no_family`).

## Why it works

Take `o = 1`.  The proof for at most `5 · 10^8` cuts of any kinds (`doorCutsMixed_short`) loses about `N / 10^9` in the four comparisons of a walk or a round trip with a walk or a closed tour, and pays this from the `1` that the robot gains at the first cut.
In the caps a row needs `15 N / 10^11` more gain than its parts have.

*The parts pay.*  By the caps of `DoorCutsAnyCosts` the gain of a part is at least `|Q_i| / 10^11`.  So `∑ |Q_i| ≥ 120 N` pays for both, whatever `N` is.

*The number of the row must not eat this.*  It contains the difference between the most that a walk and a closed tour can get from the numbers `Q_i`.
If each part may be crossed or not as one likes, then both get `∑ max(Q_i, 0)`, the `Q_i` cancel, and the number of the row is at most `6 N`.  At a cut `into` or `one` the port behind the cut is fixed, at `out` or `one` the port before it.
So the sides can be chosen from one end to the other if only one of the two sorts occurs (`doorCutsHeavy_free`).

No computation, search or simulation was used, neither in the proofs nor to find them.
The proof of `doorCutsHeavy_round_even` is the one of `doorEndPort_round_even`, which has a bound on `N`, and the proof of `doorCutsHeavy_row` follows `doorCutsMixed_short`.  The proofs about names, copies and trees follow those in `EstimatesDoorCutsMany`.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) **a round trip against closed tours, any number of cuts** | `doorCutsHeavy_round_even` | PROVED (hypotheses: `ClosedRun`, `DoorEndPortCut` at each cut, the kinds of the first and the last cut, `c` as in `doorEndPort_half`, `N ≥ 2`, inner parts with two ports, links in `[o, 2 (1 + 10^-10) o]`, an even degree, `DoorEndPortRound`) |
| (none) sides from the first part on | `doorCutsHeavyFore`, `doorCutsHeavyLeave`, `doorCutsHeavyLeft`, `doorCutsHeavyRight` | definitions |
| (none) kinds that leave the sides free | `DoorCutsHeavyOpen` | definition |
| (none) **every part may be crossed or not** | `doorCutsHeavy_sides`, `doorCutsHeavy_free` | PROVED (hypotheses: the first half of `DoorCutsHeavyOpen` for the first; `DoorCutsHeavyOpen` and `Q = 0` at both ends for the second) |
| (none) **a row whose parts pay is a part** | `doorCutsHeavy_row` | PROVED (hypotheses: `MissFrame`, `DoorTurnsLinks`, `DoorEndPortCut` at each cut, the kinds of the first and the last cut, parts with `DoorCutsAnyCosts`, `N ≥ 2`, inner parts with two ports, `Q = 0` at both ends, `DoorCutsHeavyOpen`, `N ≤ 5 · 10^8` or `120 N o ≤ ∑ abs Q_i`, next cut at least `19/10 o`; for the bound on `Q'` no cut with three links) |
| (none) parts with a number of size at least `t` | `DoorCutsHeavyGood` | definition |
| (none) first facts on them | `DoorCutsHeavyGood.any`, `DoorCutsHeavyGood.flip`, `DoorCutsHeavyGood.less`, `doorCutsHeavy_of_any` | PROVED (hypotheses: `DoorCutsHeavyGood`; `t' ≤ t` for the third; `DoorCutsAnyGood`, `t ≤ 0` for the last) |
| (none) the order of the cuts | `DoorCutsHeavyOrder` | definition |
| (none) **the same for the layout of `EstimatesDoorPairs`** | `doorCutsHeavy_layout` | PROVED (hypotheses: `DoorPairsLayout`, `N ≥ 2`, `DoorCutsHeavyOrder (N - 1) k`, next cut at least `19/10 o`, parts `DoorCutsHeavyGood` with the bound `9/10 o` and numbers `t i`, `N ≤ 5 · 10^8` or `120 N o ≤ ∑ t i`; the new number is at most `0`, or there is no cut with three links and it is at most `(99/100 N - 1) o`) |
| (none) what a row of a nest needs | `DoorCutsHeavyFits` | definition |
| (none) equal numbers in a row | `doorCutsHeavy_sum` | PROVED (no hypotheses) |
| (none) nested rows; trees of boxes | `DoorCutsHeavyNest`, `DoorCutsHeavyTree` | definitions |
| (none) **nested rows are parts** | `doorCutsHeavy_nest` | PROVED (hypothesis: `DoorCutsHeavyNest`) |
| (none) ports; copies | `DoorCutsHeavyNest.mem`, `DoorCutsHeavyNest.copy` | PROVED (hypothesis: `DoorCutsHeavyNest`; for the second the copy has the same links and intervals) |
| (none) older trees; their nested rows | `DoorCutsHeavyTree.pairs`, `DoorCutsHeavyTree.box` | PROVED (hypothesis: `DoorCutsHeavyTree`; for the first also `H ≤ H₁`) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorCutsHeavy_tree` | PROVED (hypothesis: `DoorCutsHeavyTree`, which contains `DoorCutsHeavyFits`, the bounds `9/10 o` and the growth `19/10 o`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsHeavy_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) the numbers of the levels | `doorCutsHeavy_pays` | PROVED (hypotheses: both rows have at least `300` boxes, `x ≥ 0`) |
| (none) the boxes of the levels, and the numbers they have | `doorCutsHeavyLevel`, `doorCutsHeavySize` | definitions |
| (none) **every depth and every length** | `doorCutsHeavy_all_levels` | PROVED (hypotheses: `DoorPairsPattern DoorCutsHeavyOrder (ℓ n) (z n)`, no cut with three links, `300 ≤ ℓ n` for all `n`, `ℓ 0 + 1 ≤ 5 · 10^8`) |
| (none) **one more row, with cuts with three links too** | `doorCutsHeavy_top` | PROVED (hypotheses: those of `doorCutsHeavy_all_levels`, and `DoorPairsPattern DoorCutsHeavyOrder M k` with `300 ≤ M`) |
| (none) **full cuts everywhere** | `doorCutsHeavy_all_full` | PROVED (hypotheses: `300 ≤ ℓ n` for all `n`, `ℓ 0 + 1 ≤ 5 · 10^8`) |
| (none) one kind at every inner cut | `doorCutsHeavyKinds` | definition |
| (none) **these patterns are allowed, and were not for more than `5 · 10^8` cuts** | `doorCutsHeavy_kinds` | PROVED (hypotheses: `M ≥ 1`, the kind is full, three, `into` or `out`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- **Items (1) and (2) for parts with small numbers**: rows with more than `5 · 10^8` cuts that are not in `DoorCutsManyOrder`, in `DoorCutsHeavyOrder`, with `∑ |Q_i| < 120 N o` for the numbers of all proofs that the parts are parts.  Full, `into`, `out` or three links at every inner cut, between parts that are single links or short rows, is a case.
  Neither a proof nor a row of this sort that is not a part is given.
- Rows with more than `5 · 10^8` cuts that are neither in `DoorCutsManyOrder` nor in `DoorCutsHeavyOrder`: a cut `one` or `out` behind the first cut and a cut `one` or `into` before the last one, and more full, `into`, `out` or three-link cuts than `DoorCutsManyOrder` allows; or more cuts with three links than single links.  Large numbers of the parts are not shown to help there.
- Rows with cuts with three links as parts that pay: no lower bound for their number is proved.  In `doorCutsHeavy_all_levels` they stand in the last row only.
- Rows with less than `300` boxes above the first one in `doorCutsHeavy_all_levels`, if they have more than `5 · 10^8` cuts above them.
- Item (3): growth below `19/9` (parts with bounds above `9/10 o`, or a next cut below `19/10 o`).  It is not shown that this growth is needed.
- Parts that satisfy `DoorInnerCosts` but not the stronger caps, as parts of these rows.
- Rows of one cut, but for a single link between two nodes.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constants `2 - 1/(1.5 · 10^11)`, `120`, `300`, `99/100`, `9/10`, `19/10` and `5 · 10^8` are not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsHeavy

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

/-! ## A round trip against closed tours, for any number of cuts -/

section Tours

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ} {c : ℕ}
variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : ∀ i < N, DoorEndPortCut G p q (κ i) i)

include C T

/-- **A round trip against closed tours**, as `doorEndPort_round_even`, whose proof this is, without its bound on `N`: against a joined tour the round trip keeps `2 o` but for `5 / 10^10 · o` for each cut. -/
theorem doorCutsHeavy_round_even (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (hc : doorTurnsSum DoorTurnsKind.ones N κ 0 + c = min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0))
    (N2 : 2 ≤ N) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hx : ∀ i < N, DoorTurnsNum (κ i) o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) {z : ℝ} (b : DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c z) :
    ∃ v ≤ 31 / 10 * o + N * (5 / 10000000000 * o), (ClosedJoin (growthNodes N S) (p 0) (p N) μ → v ≤ -(2 * o) + N * (5 / 10000000000 * o)) ∧ z + ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i ≤ 2 * ∑ i ∈ Finset.range N, closedOver S μ w i + v := by
  classical
  have o0 : 0 < o := C.frame.pos 0 C.frame.some
  have No : 0 ≤ (N : ℝ) * o := by positivity
  obtain ⟨s1, tight⟩ := doorEndPort_tight first last hc (by omega)
  have s1' := doorThrees_cast o0 s1
  push_cast at s1'
  have loss := doorCuts_loss_sum C o0 hne
  have ap := doorForced_apart C o0
  let A₀ : ℕ → ℝ := fun i => 2 * closedOver S μ w i - doorCutsSave o S p q μ i
  have sum₀ : ∑ i ∈ Finset.range N, A₀ i = 2 * ∑ i ∈ Finset.range N, closedOver S μ w i - ∑ i ∈ Finset.range N, doorCutsSave o S p q μ i := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have off : ∀ i < N, closedBetween μ (S i) (S (i + 1)) ≠ 0 → DoorForcedEven (κ i) o (doorCutsX p q i w) (A₀ i) := fun i hi' h0 => by
    have := doorEndPort_off_even C (T i hi') o0 hi' (hx i hi') h
    rwa [ite_eq_right h0, add_zero] at this
  by_cases some : ∃ i < N, closedBetween μ (S i) (S (i + 1)) = 0
  · obtain ⟨i, hi', hZ⟩ := some
    have only : ∀ j < N, j ≠ i → closedBetween μ (S j) (S (j + 1)) ≠ 0 := fun j hj ne h' => ne (doorEndPort_only C o0 hj hi' h' hZ)
    have notJ : ¬ ClosedJoin (growthNodes N S) (p 0) (p N) μ := fun J => (C.whole J).1 i hi' hZ
    have mine := Finset.single_le_sum (f := fun i => if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.2 hi')
    simp only [ite_eq_left hZ] at mine
    have zero : A₀ i = 0 := doorEndPort_zero C hi' hZ
    -- the left-out cut counts `t`
    have gen : ∀ t, DoorForcedEven (κ i) o (doorCutsX p q i w) t → z + ((doorTurnsSum DoorTurnsKind.ones N κ 0 : ℝ) + c + 1) * o ≤ ∑ j ∈ Finset.range N, A₀ j + t + N * (4 / 10000000000 * o) := fun t ht => by
      have := b.full (fun j => A₀ j + if j = i then t else 0) fun j hj => by
        by_cases e : j = i
        · rw [e, ite_eq_left rfl, zero, zero_add]; exact ht
        · rw [ite_eq_right e, add_zero]; exact off j hj (only j hj e)
      rwa [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hi')] at this
    by_cases on : (κ i).ones = 0
    · have := gen _ (doorEndPort_even_zero o0 (hx i hi') on)
      exact ⟨31 / 10 * o + N * (5 / 10000000000 * o), le_rfl, fun J => absurd J notJ, by linarith⟩
    · obtain ⟨si, ti⟩ := tight i hi' on
      by_cases s2 : doorTurnsSum DoorTurnsKind.ones N κ 0 + c = 1
      · obtain ⟨ones, ends⟩ := ti s2
        -- the tight case
        have lone : ∀ j < N - 1, ∀ m < N, m ≠ i → (∀ A : ℕ → ℝ, A i = 0 → (∀ j < N, j ≠ i → DoorForcedEven (κ j) o (doorCutsX p q j w) (A j)) → A m = A₀ m + doorEndPortSlack o S p q μ j →
            z ≤ ∑ j ∈ Finset.range N, A j + 31 / 10 * o + N * (4 / 10000000000 * o)) → z + ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i ≤ 2 * ∑ i ∈ Finset.range N, closedOver S μ w i + (31 / 10 * o + N * (5 / 10000000000 * o)) := fun j hj m hm ne use => by
          have := use (fun t => A₀ t + if t = m then doorEndPortSlack o S p q μ j else 0) (by rw [ite_eq_right ne.symm, add_zero]; exact zero) (fun t ht e => doorEndPort_even_mono (off t ht (only t ht e)) (by
            have := doorEndPort_slack_nonneg (S := S) (p := p) (q := q) (μ := μ) o0 j
            split_ifs <;> linarith)) (by rw [ite_eq_left rfl])
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hm)] at this
          have := doorEndPort_loss_sum C o0 hne hj
          linarith
        refine ⟨31 / 10 * o + N * (5 / 10000000000 * o), le_rfl, fun J => absurd J notJ, ?_⟩
        rcases ends with rfl | rfl
        · refine lone 0 (by omega) 1 (by omega) (by omega) fun A a0 hA am => b.fore ones N2 si A a0 hA ?_
          rw [am]
          exact doorEndPort_near_fore C (T 1 (by omega)) o0 (by omega) (hx 1 (by omega)) h hZ (only 1 (by omega) (by omega))
        · refine lone (N - 2) (by omega) (N - 2) (by omega) (by omega) fun A a0 hA am => b.aft ones N2 si A a0 hA ?_
          rw [am]
          have e : N - 2 + 1 = N - 1 := by omega
          exact doorEndPort_near_aft C (T (N - 2) (by omega)) o0 (by omega) (hx _ (by omega)) h (by rw [e]; exact hZ) (only _ (by omega) (by omega))
      · have := gen (61 / 10 * o) (by
          have := doorEndPort_off_even C (T i hi') o0 hi' (hx i hi') h
          rwa [ite_eq_left hZ, show 2 * closedOver S μ w i - doorCutsSave o S p q μ i = 0 from zero, zero_add] at this)
        have s3 := doorThrees_cast o0 (show 2 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + c by omega)
        push_cast at s3
        exact ⟨31 / 10 * o + N * (5 / 10000000000 * o), le_rfl, fun J => absurd J notJ, by linarith⟩
  · have none : ∀ i < N, closedBetween μ (S i) (S (i + 1)) ≠ 0 := fun i hi' h0 => some ⟨i, hi', h0⟩
    have a := b.full A₀ fun i hi' => off i hi' (none i hi')
    rw [Finset.sum_eq_zero (s := Finset.range N) fun i hi' => ite_eq_right (none i (Finset.mem_range.1 hi')), zero_add] at ap
    refine ⟨-(2 * o) + N * (5 / 10000000000 * o) + ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0, by linarith, fun J => ?_, by linarith⟩
    rw [Finset.sum_eq_zero fun i hi' => ite_eq_right ((C.whole J).2 i (by have := Finset.mem_range.1 hi'; omega))]
    linarith

end Tours

/-! ## Rows in which every part may be crossed or not -/

section Free

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {Q : ℕ → ℝ}

/-- The side behind a cut, if the tour leaves the part before it at `x`; `c` tells whether it walks. -/
def doorCutsHeavyFore (c : Bool) : DoorTurnsKind → Bool → Bool
  | .cut (.one _ b), _ => c && b
  | .into v, _ => c && v
  | _, x => x

/-- The side before the first cut. -/
def doorCutsHeavyLeave (c : Bool) : DoorTurnsKind → Bool
  | .cut (.one a _) => c && a
  | .out u => c && u
  | _ => false

/-- The sides at which the tour enters: from the first part on, each part is crossed exactly if its number is positive. -/
noncomputable def doorCutsHeavyLeft (c : Bool) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) : ℕ → Bool
  | 0 => false
  | i + 1 => doorCutsHeavyFore c (κ i) (if i = 0 then doorCutsHeavyLeave c (κ 0) else doorCutsHeavyLeft c κ Q i ^^ decide (0 < Q i))

/-- The sides at which it leaves. -/
noncomputable def doorCutsHeavyRight (c : Bool) (κ : ℕ → DoorTurnsKind) (Q : ℕ → ℝ) (i : ℕ) : Bool :=
  if i = 0 then doorCutsHeavyLeave c (κ 0) else doorCutsHeavyLeft c κ Q i ^^ decide (0 < Q i)

/-- **Kinds that leave the sides free**: behind the first cut no cut fixes the port before it, or before the last cut no cut fixes the port behind it. -/
def DoorCutsHeavyOpen (N : ℕ) (κ : ℕ → DoorTurnsKind) : Prop :=
  (∀ i, 0 < i → i < N → doorCutsMixedIn (κ i).rev = none) ∨ ∀ i, i + 1 < N → doorCutsMixedIn (κ i) = none

/-- **Each part is crossed exactly if its number is positive**, by a walk and by a closed tour, if behind the first cut no cut fixes the port before it. -/
theorem doorCutsHeavy_sides (h : ∀ i, 0 < i → i < N → doorCutsMixedIn (κ i).rev = none) (Q : ℕ → ℝ) (c : Bool) : ∃ l r, DoorTurnsSides N κ c l r ∧ ∀ i, 0 < i → (l i = r i ↔ ¬ 0 < Q i) := by
  have next : ∀ i, doorCutsHeavyLeft c κ Q (i + 1) = doorCutsHeavyFore c (κ i) (doorCutsHeavyRight c κ Q i) := fun i => rfl
  have leave : ∀ i < N, (∀ a b, κ i = .cut (.one a b) → doorCutsHeavyRight c κ Q i = (c && a)) ∧ ∀ u, κ i = .out u → doorCutsHeavyRight c κ Q i = (c && u) := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact ⟨fun a b e => by simp [doorCutsHeavyRight, doorCutsHeavyLeave, e], fun u e => by simp [doorCutsHeavyRight, doorCutsHeavyLeave, e]⟩
    · have h := h i i0 hi
      exact ⟨fun a b e => by rw [e] at h; simp [DoorTurnsKind.rev, DoorCutsKind.rev, doorCutsMixedIn] at h, fun u e => by rw [e] at h; simp [DoorTurnsKind.rev, doorCutsMixedIn] at h⟩
  refine ⟨doorCutsHeavyLeft c κ Q, doorCutsHeavyRight c κ Q, fun i hi => ⟨fun a b e => ⟨(leave i hi).1 a b e, ?_⟩, fun e => ?_, fun v e => ?_, (leave i hi).2⟩, fun i i0 => ?_⟩
  · rw [next, e]; rfl
  · rw [next, e]; rfl
  · rw [next, e]; rfl
  · rw [doorCutsHeavyRight, ite_eq_right (by omega : ¬ i = 0)]
    by_cases q : 0 < Q i <;> cases doorCutsHeavyLeft c κ Q i <;> simp [q]

/-- **All positive numbers at once**: there are sides for a walk, and sides for a closed tour, that get the sum of the positive numbers. -/
theorem doorCutsHeavy_free (h : DoorCutsHeavyOpen N κ) (hQ : Q 0 = 0 ∧ Q N = 0) (c : Bool) : ∃ l r, DoorTurnsSides N κ c l r ∧ doorInnerAim N Q l r = ∑ i ∈ Finset.range (N + 1), max (Q i) 0 := by
  obtain ⟨l, r, T, e⟩ : ∃ l r, DoorTurnsSides N κ c l r ∧ ∀ i, 0 < i → i < N → (l i = r i ↔ ¬ 0 < Q i) := by
    rcases h with h | h
    · obtain ⟨l, r, T, e⟩ := doorCutsHeavy_sides h Q c
      exact ⟨l, r, T, fun i i0 _ => e i i0⟩
    · obtain ⟨l, r, T, e⟩ := doorCutsHeavy_sides (N := N) (κ := doorTurnsBack N κ) (fun i i0 i1 => by unfold doorTurnsBack; rw [doorTurns_rev_rev]; exact h _ (by omega)) (fun j => Q (N - j)) c
      refine ⟨fun j => r (N - j), fun j => l (N - j), fun i hi => ?_, fun i i0 i1 => ?_⟩
      · have b : doorTurnsBack N (doorTurnsBack N κ) i = κ i := by unfold doorTurnsBack; rw [doorTurns_rev_rev, show N - 1 - (N - 1 - i) = i by omega]
        have := T.rev i hi
        rwa [b] at this
      · have := e (N - i) (by omega)
        rw [show N - (N - i) = i by omega] at this
        exact eq_comm.trans this
  refine ⟨l, r, T, Finset.sum_congr rfl fun i hi => ?_⟩
  have hi := Finset.mem_range.1 hi
  by_cases z : Q i = 0
  · rw [z]; simp
  · have i0 : 0 < i := Nat.pos_of_ne_zero fun e => z (by rw [e]; exact hQ.1)
    have i1 : i < N := lt_of_le_of_ne (by omega) fun e => z (by rw [e]; exact hQ.2)
    by_cases q : 0 < Q i
    · rw [ite_eq_right fun a => (e i i0 i1).1 a q, max_eq_left q.le]
    · rw [ite_eq_left ((e i i0 i1).2 q), max_eq_right (not_lt.1 q)]

end Free

/-! ## A row whose parts pay -/

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **A row whose parts pay is a part**, for any number of cuts from `2` on.  Each part may be crossed or not (`opn`), and the numbers `|Q i|` are at least `120 o` for each cut, or there are at most `5 · 10^8` cuts.
Without cuts with three links the number of the row is at least `(99/100 N - 1) o`, so it can pay in the next row.  The proof follows `doorCutsMixed_short`; `m` is what the row adds to the gain of its parts, and may be negative. -/
theorem doorCutsHeavy_row {κ : ℕ → DoorTurnsKind} {g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorTurnsLinks G lo hi N p q o κ) (T : ∀ i < N, DoorEndPortCut G p q (κ i) i) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort)
    (P₀ : ∀ i ≤ N, DoorCutsAnyCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (N2 : 2 ≤ N) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (opn : DoorCutsHeavyOpen N κ)
    (pays : N ≤ 5 * 10 ^ 8 ∨ 120 * (N * o) ≤ ∑ i ∈ Finset.range (N + 1), |Q i|) (grow : 19 / 10 * o ≤ H') :
    ∃ g' Q' F' R', DoorCutsAnyCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' ∧ ((∀ i < N, ∀ u v, κ i ≠ .cut (.three u v)) → (99 / 100 * N - 1) * o ≤ Q') := by
  classical
  have o0 : 0 < o := E.pos 0 E.some
  have P := fun i (hi' : i ≤ N) => (P₀ i hi').costs
  have N0 : 0 < N := by omega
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
  have No' : 0 ≤ (N : ℝ) * o := by positivity
  have two : 2 * o ≤ N * o := mul_le_mul_of_nonneg_right (by exact_mod_cast N2) o0.le
  have g0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).posg
  have Q0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), |Q i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  -- what the row adds to the gain of its parts
  obtain ⟨m, m0, m1', m2'⟩ : ∃ m : ℝ, -(10 / 10000000000 * (N * o)) ≤ m ∧ m + 5 / 10000000000 * (N * o) ≤ 35 / 100 * o ∧ 15 * (N * o) ≤ 100000000000 * m + ∑ i ∈ Finset.range (N + 1), |Q i| := by
    rcases pays with h | h
    · have : (N : ℝ) * o ≤ 500000000 * o := mul_le_mul_of_nonneg_right (by exact_mod_cast h) o0.le
      exact ⟨2 / 10000000000 * (N * o), by linarith, by linarith, by linarith⟩
    · exact ⟨-(10 / 10000000000 * (N * o)), le_rfl, by linarith, by linarith⟩
  -- each pair of a walk and a round trip
  have main : ∀ {Z Z' : (Sym2 V → ℝ) → ℝ}, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedWalkRow N κ o l r (fun j => doorCutsX p q j w) c (Z w)) →
      (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c (Z' w)) → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      (doorThreesParts N l r F R 0 w + Z w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| + 9 * (N * o) ∧ doorThreesParts N l' r' F R 0 w + Z' w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| + 9 * (N * o)) ∧
      ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - o + (m + 5 / 10000000000 * (N * o)))) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z z', z ≤ 38 / 10 * o ∧ z' ≤ 38 / 10 * o ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z ≤ 0 ∧ z' ≤ 0) ∧
          doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - o + (m + 5 / 10000000000 * (N * o))) ≤ 2 * closedCost (growthNodes N S) μ w + z ∧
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
        obtain ⟨x, x1, x2, b⟩ := doorCutsHeavy_round_even D T first last hc N2 hne (num w hw) h y2
        have := b2 u v t
        have ap := doorForced_apart D o0
        refine ⟨(∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) + (∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0) - 2 * o + 2 * (m + 5 / 10000000000 * (N * o)), x + m, by linarith, by linarith, fun J => ⟨?_, ?_⟩, by linarith, by linarith⟩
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
  -- walks and closed tours get the same from the numbers of the parts
  have top : ∀ l r, doorInnerAim N Q l r ≤ ∑ i ∈ Finset.range (N + 1), max (Q i) 0 := fun l r => Finset.sum_le_sum fun i _ => by
    split_ifs
    exacts [le_max_right _ _, le_max_left _ _]
  have a1 := top l r
  have a2 := top l' r'
  obtain ⟨l₁, r₁, t1, e1⟩ := doorCutsHeavy_free opn hQ true
  obtain ⟨l₂, r₂, t2, e2⟩ := doorCutsHeavy_free opn hQ false
  have a3 := b2 l₂ r₂ t2
  have a4 := b1 l₁ r₁ t1
  rw [← hX, e1] at a4
  rw [e2] at a3
  have V4 : 2 * (doorForcedV N κ l₁ r₁ 0 (l₁ 0) : ℝ) * o ≤ 4 * (N * o) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (doorCutsMixed_V_le (N := N) (κ := κ) (l := l₁) (r := r₁) N 0 (by omega) (l₁ 0))) o0.le
    push_cast at this
    linarith
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have sc : (s + c) * o ≤ N * o := by
    refine mul_le_mul_of_nonneg_right ?_ o0.le
    rw [hs]
    have a : doorTurnsSum doorForcedGift N κ 0 ≤ N := by
      refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
      rcases κ j with (_ | _ | _ | _) | _ | _ <;> simp [doorForcedGift]
    exact_mod_cast (hc.le.trans (min_le_left _ _)).trans a
  have sc0 : 0 ≤ (s + c) * o := by rw [hs]; positivity
  have aQ : |doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - o + (m + 5 / 10000000000 * (N * o))| ≤ 6 * (N * o) := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + m, doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - o + (m + 5 / 10000000000 * (N * o)),
    fun w => max (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w), fun w => max (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w),
    ⟨⟨growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (c3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
    fun B hB => (d3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (d6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => (max_le (m1 w hw).1.1 (m2 w hw).1.1).trans (by linarith), fun w hw => (max_le (m1 w hw).1.2 (m2 w hw).1.2).trans (by linarith)⟩,
    by linarith, fun w hw => by have := max_le (m1 w hw).1.1 (m2 w hw).1.1; linarith, fun w hw => by have := max_le (m1 w hw).1.2 (m2 w hw).1.2; linarith⟩, fun tri => ?_⟩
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
  · -- without cuts with three links the free sides miss no link
    have V0 : doorForcedV N κ l₁ r₁ 0 (l₁ 0) = 0 := by
      have a := doorForced_V_sides (N := N) (κ := κ) (l := l₁) (r := r₁) N 0 (by omega)
      rw [Finset.sum_eq_zero fun j hj => doorForced_miss_zero ((doorCutsMany_way t1 (by have := Finset.mem_Ico.1 hj; omega)).resolve_right (tri j (by have := Finset.mem_Ico.1 hj; omega) _ _))] at a
      simpa only [Nat.zero_add, doorForced_V_last, Nat.le_zero] using a
    rw [V0] at a4
    push_cast at a4
    linarith

end Row

/-! ## Rows with names for the cuts -/

section Names

/-- **A part with a number of size at least `t`**: `DoorCutsAnyGood`, where `|Q|` is at least `t`. -/
def DoorCutsHeavyGood {V : Type} [DecidableEq V] (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H t : ℝ) : Prop :=
  ∃ g Q F R, DoorCutsAnyCosts G lo hi S p q H g Q F R ∧ (p = q → Q = 0) ∧ t ≤ |Q|

/-- **The order of the cuts** `0, …, M`: behind the first one no cut `one` or `out`, or before the last one no cut `one` or `into`. -/
def DoorCutsHeavyOrder (M : ℕ) (k : ℕ → MissKind) : Prop :=
  (∀ i, 0 < i → i ≤ M → k i ≠ .one ∧ k i ≠ .out) ∨ ∀ i < M, k i ≠ .one ∧ k i ≠ .into

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

theorem DoorCutsHeavyGood.any {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsHeavyGood G lo hi S p q H t) : DoorCutsAnyGood G lo hi S p q H := by
  obtain ⟨g, Q, F, R, P, e, -⟩ := h
  exact ⟨g, Q, F, R, P, e⟩

theorem DoorCutsHeavyGood.flip {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsHeavyGood G lo hi S p q H t) : DoorCutsHeavyGood G lo hi S q p H t := by
  obtain ⟨g, Q, F, R, P, e, l⟩ := h
  exact ⟨g, Q, F, R, P.flip, fun a => e a.symm, l⟩

theorem DoorCutsHeavyGood.less {S : Finset V} {p q : V} {H t t' : ℝ} (h : DoorCutsHeavyGood G lo hi S p q H t) (l' : t' ≤ t) : DoorCutsHeavyGood G lo hi S p q H t' := by
  obtain ⟨g, Q, F, R, P, e, l⟩ := h
  exact ⟨g, Q, F, R, P, e, l'.trans l⟩

theorem doorCutsHeavy_of_any {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsAnyGood G lo hi S p q H) (l : t ≤ 0) : DoorCutsHeavyGood G lo hi S p q H t := by
  obtain ⟨g, Q, F, R, P, e⟩ := h
  exact ⟨g, Q, F, R, P, e, l.trans (abs_nonneg _)⟩

/-- **A layout of a row with the order `DoorCutsHeavyOrder` is a part if its parts are and their numbers pay**: at least `120 o` for each cut in sum, or there are at most `5 · 10^8` cuts.  The parts have the bound `9/10 o`, and the next cut is at least `19/10 o`.
If no cut has three links, then the row has a number of size at least `(99/100 N - 1) o`. -/
theorem doorCutsHeavy_layout {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (long : 2 ≤ N) (ord : DoorCutsHeavyOrder (N - 1) k) (grow : 19 / 10 * o ≤ H') {t : ℕ → ℝ}
    (h : ∀ i ≤ N, DoorCutsHeavyGood G lo hi (S i) (p i) (q i) (9 / 10 * o) (t i)) (pays : N ≤ 5 * 10 ^ 8 ∨ 120 * (N * o) ≤ ∑ i ∈ Finset.range (N + 1), t i) {t' : ℝ} (new : t' ≤ 0 ∨ ((∀ i < N, k i ≠ .three) ∧ t' ≤ (99 / 100 * N - 1) * o)) :
    DoorCutsHeavyGood G lo hi (growthNodes N S) (p 0) (p N) H' t' := by
  classical
  have E₀ := X.frame
  have o0 := E₀.pos 0 E₀.some
  have E : MissFrame G lo N S p q (fun _ => 9 / 10 * o) (fun _ => o) k H' := ⟨E₀.some, E₀.first, E₀.last, E₀.pos, E₀.cut, E₀.low, E₀.apart, E₀.only, fun _ _ => ⟨by linarith, by linarith⟩, E₀.cap⟩
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have E' := doorInner_frame E f
  have h' : ∀ i ≤ N, DoorCutsHeavyGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (9 / 10 * o) (t i) := fun i hi' => by
    cases f i
    exacts [h i hi', (h i hi').flip]
  choose! g Q F R P PQ PT using h'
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
  have tag := fun i hi' => (hκ i hi').2.2.2.2
  have opn : DoorCutsHeavyOpen N κ := by
    rcases ord with a | a
    · refine Or.inl fun i i0 i1 => by_contra fun c => ?_
      have b := a i i0 (by omega)
      exact ((tag i i1).front c (X.two i i0 i1)).elim b.1 b.2
    · refine Or.inr fun i i1 => by_contra fun c => ?_
      have b := a i (by omega)
      exact ((tag i (by omega)).back c (X.two (i + 1) (by omega) i1)).elim b.1 b.2
  have pays' : N ≤ 5 * 10 ^ 8 ∨ 120 * (N * o) ≤ ∑ i ∈ Finset.range (N + 1), |Q i| := pays.imp_right fun a => a.trans (Finset.sum_le_sum fun i hi' => PT i (by have := Finset.mem_range.1 hi'; omega))
  obtain ⟨g', Q', F', R', Y, big⟩ := doorCutsHeavy_row E' K (fun i hi' => (hκ i hi').2.1) first last P long two ends opn pays' grow
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  have ne : p 0 ≠ p N := fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).costs.memp) (e ▸ (eN ▸ (P N le_rfl).costs.memp))
  simp only [e0, eN] at Y
  refine ⟨g', Q', F', R', Y, fun e => absurd e ne, ?_⟩
  rcases new with a | ⟨a, b⟩
  · exact a.trans (abs_nonneg _)
  · refine b.trans ((big fun i hi' u v e => a i hi' ((tag i hi').three ?_)).trans (le_abs_self _))
    rw [e]; rfl

end Names

/-! ## Nested rows -/

section Nest

/-- **What a row of a nest needs**, with the cuts `0, …, M` of weight `o`, inner parts with numbers of size at least `t`, and `t'` for the number of the row: the order `DoorCutsManyOrder`, and then nothing is said on its number;
or the order `DoorCutsHeavyOrder` and parts that pay, or at most `5 · 10^8` cuts. -/
def DoorCutsHeavyFits (M : ℕ) (k : ℕ → MissKind) (o t t' : ℝ) : Prop :=
  (DoorCutsManyOrder M k ∧ t' ≤ 0) ∨
    (1 ≤ M ∧ DoorCutsHeavyOrder M k ∧ (M + 1 ≤ 5 * 10 ^ 8 ∨ 120 * ((M + 1 : ℕ) * o) ≤ M * t) ∧ (t' ≤ 0 ∨ ((∀ i < M + 1, k i ≠ .three) ∧ t' ≤ (99 / 100 * (M + 1 : ℕ) - 1) * o)))

theorem doorCutsHeavy_sum (n : ℕ) (t : ℝ) : ∑ i ∈ Finset.range (n + 1 + 1), (if 0 < i ∧ i < n + 1 then t else 0) = n * t := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl fun i hi => ite_eq_left (⟨Nat.succ_pos i, Nat.succ_lt_succ (Finset.mem_range.1 hi)⟩ : 0 < i + 1 ∧ i + 1 < n + 1), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows**, with a lower bound for the size of their numbers: single nodes, single links with an interval of factor at most `2 (1 + 10^-10)`, and rows of `M + 1` cuts with `DoorCutsHeavyFits`.  The parts of a row have the bound `9/10 o`, and the next cut is at least `19/10 o`. -/
inductive DoorCutsHeavyNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorCutsHeavyNest G lo hi {v} v v H 0
  | link {a b : V} {H : ℝ} (hab : G.Adj a b) (l0 : 0 < lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * lo s(a, b)) (hH : hi s(a, b) ≤ H) : DoorCutsHeavyNest G lo hi {a, b} a b H 0
  | flip {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsHeavyNest G lo hi S p q H t) : DoorCutsHeavyNest G lo hi S q p H t
  | row {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' t t' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (fits : DoorCutsHeavyFits M k o t t') (grow : 19 / 10 * o ≤ H')
      (h : ∀ i, i ≤ M + 1 → DoorCutsHeavyNest G lo hi (S i) (p i) (q i) (9 / 10 * o) (if 0 < i ∧ i < M + 1 then t else 0)) : DoorCutsHeavyNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' t'

variable {S : Finset V} {p q : V} {H t : ℝ}

/-- **Nested rows of any depth are parts**, with numbers of the size that is stated. -/
theorem doorCutsHeavy_nest (h : DoorCutsHeavyNest G lo hi S p q H t) : DoorCutsHeavyGood G lo hi S p q H t := by
  induction h with
  | node v hH => exact doorCutsHeavy_of_any (doorCutsAny_node v hH) le_rfl
  | link hab l0 h h2 hH => exact doorCutsHeavy_of_any (doorCutsAny_link hab l0 h h2 hH) le_rfl
  | flip _ ih => exact ih.flip
  | @row M S p q H o k H' t t' X fits grow _ ih =>
    rcases fits with ⟨ord, l⟩ | ⟨M1, ord, pays, new⟩
    · exact doorCutsHeavy_of_any (doorCutsMany_layout X ord grow fun i hi' => (ih i hi').any) l
    · exact doorCutsHeavy_layout X (by omega) ord grow ih (pays.imp_right fun a => by rw [doorCutsHeavy_sum]; exact a) new

/-- The ports are in the part. -/
theorem DoorCutsHeavyNest.mem (h : DoorCutsHeavyNest G lo hi S p q H t) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, P, -⟩ := doorCutsHeavy_nest h
  exact ⟨P.costs.memp, P.costs.memq⟩

/-- A copy of such rows inside another graph. -/
theorem DoorCutsHeavyNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorCutsHeavyNest G lo hi S p q H t) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsHeavyNest G' lo' hi' (S.map f) (f p) (f q) H t := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | @link a b H hab l0 h h2 hH =>
    intro hf
    obtain ⟨e, e'⟩ := hf a (by simp) b (by simp)
    obtain ⟨e1, e2⟩ := e' hab
    rw [Finset.map_insert, Finset.map_singleton]
    exact .link (e.2 hab) (by rwa [e1]) (by rwa [e1, e2]) (by rwa [e1, e2]) (by rwa [e2])
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row M S p q H o k H' t t' X fits grow h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsHeavyNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ fits grow
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

/-! ## Instances of any length and depth -/

section Boxes

variable {M : ℕ} {o H t : ℝ} {X : GrowthBox}

/-- **Trees of boxes**: one link, or a row of `M` boxes between two nodes with `DoorCutsHeavyFits`.  The first number is the bound of the box: the cuts of the row around it weigh at least `10/9` of it.  The second one is a lower bound for the size of its number. -/
inductive DoorCutsHeavyTree : ℝ → ℝ → GrowthBox → Prop
  | flip {H t : ℝ} {X : GrowthBox} (h : DoorCutsHeavyTree H t X) : DoorCutsHeavyTree H t (oneSidedFlip X)
  | link {X : Fin 0 → GrowthBox} {o H : ℝ} (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny 0 κ) (hH : 2 * (c s(firstDoor X false 0, firstDoor X false 1) * o) ≤ H) : DoorCutsHeavyTree H 0 (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o H t t' : ℝ} (h0 : 0 < o) (h : ∀ j, DoorCutsHeavyTree (9 / 10 * o) t (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ) (fits : DoorCutsHeavyFits M κ o t t')
      (grow : 19 / 10 * o ≤ H) : DoorCutsHeavyTree H t' (missBox X o c κ)

/-- These trees are trees of `EstimatesDoorPairs`, also for a greater bound. -/
theorem DoorCutsHeavyTree.pairs (h : DoorCutsHeavyTree H t X) : ∀ {H₁}, H ≤ H₁ → DoorPairsTree DoorManyCutsAny H₁ X := by
  induction h with
  | flip _ ih => exact fun l => .flip (ih l)
  | link h0 hc hκ hH => exact fun l => .row h0 (fun j => j.elim0) hc hκ (by have := le_mul_of_one_le_left h0.le (hc s(firstDoor _ false 0, firstDoor _ false 1)).1; linarith)
  | row h0 _ hc hκ _ grow ih => exact fun l => .row h0 (fun j => ih j (by linarith)) hc hκ (by linarith)

/-- **The nested rows of such a tree.** -/
theorem DoorCutsHeavyTree.box (h : DoorCutsHeavyTree H t X) : @DoorCutsHeavyNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) H t := by
  induction h with
  | @flip H t X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsHeavyNest.flip ih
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
    have : @DoorCutsHeavyNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (@Finset.univ (GrowthSum X) fR) (firstDoor X false 0) (firstDoor X false (0 + 1)) H 0 := by
      rw [show @Finset.univ (GrowthSum X) fR = _ from nodes.symm.trans two]
      refine @DoorCutsHeavyNest.link (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi _ _ H (doorCutsBound_adj K.frame rfl) ?_ ?_ ?_ ?_
      · exact lt_of_lt_of_eq (h0.trans_le o1) first.1.symm
      · exact first.1.le.trans (le_trans (by linarith) first.2.ge)
      · exact first.2.le.trans (le_trans (by unfold fullCutsBand; linarith) (mul_le_mul_of_nonneg_left first.1.ge (by unfold fullCutsBand; norm_num : (0 : ℝ) ≤ 2 * fullCutsBand)))
      · exact first.2.le.trans hH
    rwa [firstLinks_door_zero, firstLinks_door_last] at this
  | @row M X o H t t' h0 h c hc κ hκ fits grow ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => ((h j).pairs le_rfl).good.2.2) h0 hc hκ (show 9 / 5 * o ≤ H by linarith)
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsHeavyNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (9 / 10 * o) (if 0 < i ∧ i < M + 1 then t else 0) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, ite_eq_right (by omega)]; exact .node _ (by linarith)
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last], ite_eq_right (by omega)]; exact .node _ (by linarith)
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, ite_eq_left (by have := j.2; omega)]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsHeavyNest.row K fits grow part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Trees of any depth** are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorCutsHeavy_tree (h : DoorCutsHeavyTree H t X) :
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
  have Y : DoorCutsHeavyNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) H t :=
    DoorCutsHeavyNest.copy e.toEmbedding (show DoorCutsHeavyNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) H t from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_good (doorCutsHeavy_nest Y).any.inner

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCutsHeavy_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (H t : ℝ), DoorCutsHeavyTree H t X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, H, t, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorCutsHeavy_tree h1).2 I h2)

/-- **The parts pay at growth `19/9`**, if both rows have at least `300` boxes. -/
theorem doorCutsHeavy_pays {a b : ℕ} (ha : 300 ≤ a) (hb : 300 ≤ b) {x : ℝ} (x0 : 0 ≤ x) : 120 * ((a + 1 : ℕ) * (19 / 9 * x)) ≤ a * ((99 / 100 * (b + 1 : ℕ) - 1) * x) := by
  have a' : (300 : ℝ) ≤ a := by exact_mod_cast ha
  have b' : (300 : ℝ) ≤ b := by exact_mod_cast hb
  have : 120 * (((a : ℝ) + 1) * (19 / 9)) ≤ a * (99 / 100 * ((b : ℝ) + 1) - 1) := by
    have := mul_le_mul_of_nonneg_left (show (296 : ℝ) ≤ 99 / 100 * ((b : ℝ) + 1) - 1 by linarith) (by linarith : (0 : ℝ) ≤ a)
    linarith
  have := mul_le_mul_of_nonneg_right this x0
  push_cast
  linarith

/-- The box of level `n`: the first one is a link, and level `n + 1` is a row of `ℓ n` copies of level `n` with cuts `(19/9)^(n+1)` of the kinds `z n`. -/
noncomputable def doorCutsHeavyLevel (ℓ : ℕ → ℕ) (z : ℕ → ℕ → MissKind) : ℕ → GrowthBox
  | 0 => doorCutsBoundLink (9 / 10)
  | n + 1 => missBox (fun _ : Fin (ℓ n) => doorCutsHeavyLevel ℓ z n) ((19 / 9) ^ (n + 1)) (fun _ => 1) (z n)

/-- A lower bound for the size of the number of level `n`. -/
noncomputable def doorCutsHeavySize (ℓ : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (99 / 100 * (ℓ n + 1 : ℕ) - 1) * (19 / 9) ^ (n + 1)

/-- **Every depth and every length.**  Level `n + 1` has `ℓ n + 1` cuts of the kinds `z n`, with the order `DoorCutsHeavyOrder` and no cut with three links.  All rows have at least `300` boxes, and only the first one has at most `5 · 10^8` cuts.
The growth is `19/9`, and the constant depends neither on the depth nor on the lengths. -/
theorem doorCutsHeavy_all_levels (ℓ : ℕ → ℕ) (z : ℕ → ℕ → MissKind) (hz : ∀ n, DoorPairsPattern DoorCutsHeavyOrder (ℓ n) (z n)) (three : ∀ n, ∀ i < ℓ n + 1, z n i ≠ .three) (hℓ : ∀ n, 300 ≤ ℓ n) (short : ℓ 0 + 1 ≤ 5 * 10 ^ 8) (n : ℕ) :
    DoorCutsHeavyTree (19 / 10 * (19 / 9) ^ n) (doorCutsHeavySize ℓ n) (doorCutsHeavyLevel ℓ z n) ∧ (∃ K : Known, FirstCopy (doorCutsHeavyLevel ℓ z n) K ∧ K.vartheta = 2) ∧
      ∀ I : Instance, FirstCopy (doorCutsHeavyLevel ℓ z n) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have tree : DoorCutsHeavyTree (19 / 10 * (19 / 9) ^ n) (doorCutsHeavySize ℓ n) (doorCutsHeavyLevel ℓ z n) := by
    induction n with
    | zero => exact .link (by norm_num) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩ (by norm_num)
    | succ n ih =>
      refine .row (t := doorCutsHeavySize ℓ n) (by positivity) (fun _ => ?_) (fun _ => rowLengths_one) ⟨(hz n).kind, trivial⟩ (Or.inr ⟨by have := hℓ n; omega, (hz n).order, ?_, Or.inr ⟨three n, le_rfl⟩⟩) le_rfl
      · rw [show 9 / 10 * (19 / 9 : ℝ) ^ (n + 1) = 19 / 10 * (19 / 9) ^ n by rw [pow_succ]; ring]
        exact ih
      · rcases n with _ | n
        · exact Or.inl short
        · refine Or.inr ?_
          rw [pow_succ (19 / 9 : ℝ) (n + 1), mul_comm ((19 / 9 : ℝ) ^ (n + 1))]
          exact doorCutsHeavy_pays (hℓ (n + 1)) (hℓ n) (by positivity)
  exact ⟨tree, doorCutsHeavy_tree tree⟩

/-- **One more row, with cuts with three links too**: at every inner cut, if one likes.  Its number of cuts is at least `301`, without an upper bound. -/
theorem doorCutsHeavy_top (ℓ : ℕ → ℕ) (z : ℕ → ℕ → MissKind) (hz : ∀ n, DoorPairsPattern DoorCutsHeavyOrder (ℓ n) (z n)) (three : ∀ n, ∀ i < ℓ n + 1, z n i ≠ .three) (hℓ : ∀ n, 300 ≤ ℓ n) (short : ℓ 0 + 1 ≤ 5 * 10 ^ 8) (n : ℕ)
    {k : ℕ → MissKind} (hk : DoorPairsPattern DoorCutsHeavyOrder M k) (hM : 300 ≤ M) :
    DoorCutsHeavyTree (19 / 10 * (19 / 9) ^ (n + 2)) 0 (missBox (fun _ : Fin M => doorCutsHeavyLevel ℓ z (n + 1)) ((19 / 9) ^ (n + 2)) (fun _ => 1) k) := by
  refine .row (t := doorCutsHeavySize ℓ (n + 1)) (by positivity) (fun _ => ?_) (fun _ => rowLengths_one) ⟨hk.kind, trivial⟩ (Or.inr ⟨by omega, hk.order, Or.inr ?_, Or.inl le_rfl⟩) le_rfl
  · rw [show 9 / 10 * (19 / 9 : ℝ) ^ (n + 2) = 19 / 10 * (19 / 9) ^ (n + 1) by rw [pow_succ (19 / 9 : ℝ) (n + 1)]; ring]
    exact (doorCutsHeavy_all_levels ℓ z hz three hℓ short (n + 1)).1
  · rw [show (19 / 9 : ℝ) ^ (n + 2) = 19 / 9 * (19 / 9) ^ (n + 1) by rw [pow_succ (19 / 9 : ℝ) (n + 1)]; ring]
    exact doorCutsHeavy_pays hM (hℓ n) (by positivity)

/-- **Full cuts everywhere**, at every depth. -/
theorem doorCutsHeavy_all_full (ℓ : ℕ → ℕ) (hℓ : ∀ n, 300 ≤ ℓ n) (short : ℓ 0 + 1 ≤ 5 * 10 ^ 8) (n : ℕ) :
    (∃ K : Known, FirstCopy (doorCutsHeavyLevel ℓ (fun _ _ => .full) n) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (doorCutsHeavyLevel ℓ (fun _ _ => .full) n) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  (doorCutsHeavy_all_levels ℓ (fun _ _ => .full) (fun _ => ⟨fun _ _ => Or.inl rfl, Or.inl fun _ _ _ => by simp⟩) (fun _ _ _ => by simp) hℓ short n).2

/-- Full cuts at both ends, and the kind `m` at every inner cut. -/
def doorCutsHeavyKinds (M : ℕ) (m : MissKind) (i : ℕ) : MissKind := if i = 0 ∨ i = M then .full else m

/-- **One kind at every inner cut, no pair**: these rows have the order `DoorCutsHeavyOrder` for all lengths, and not the order `DoorCutsManyOrder` if they have more than `5 · 10^8` cuts. -/
theorem doorCutsHeavy_kinds {m : MissKind} (M1 : 1 ≤ M) (hm : m = .full ∨ m = .three ∨ m = .into ∨ m = .out) :
    DoorPairsPattern DoorCutsHeavyOrder M (doorCutsHeavyKinds M m) ∧ (5 * 10 ^ 8 < M + 1 → ¬ DoorCutsManyOrder M (doorCutsHeavyKinds M m)) := by
  have val : ∀ i, doorCutsHeavyKinds M m i = .full ∨ doorCutsHeavyKinds M m i = m := fun i => by unfold doorCutsHeavyKinds; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  have e0 : doorCutsHeavyKinds M m 0 = .full := ite_eq_left (Or.inl rfl)
  have eM : doorCutsHeavyKinds M m M = .full := ite_eq_left (Or.inr rfl)
  refine ⟨⟨fun i hi => ?_, ?_⟩, fun big h => ?_⟩
  · by_cases c : i = 0 ∨ i = M
    · exact Or.inl (ite_eq_left c)
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases c : m = .out
    · refine Or.inr fun i _ => ?_
      rcases val i with e | e <;> rw [e]
      · simp
      · rw [c]; simp
    · refine Or.inl fun i _ _ => ?_
      rcases val i with e | e <;> rw [e]
      · simp
      · rcases hm with rfl | rfl | rfl | rfl <;> simp at c ⊢
  · have other : ∀ i, doorCutsMixedOther (doorCutsHeavyKinds M m i) = 1 := fun i => by
      rcases val i with e | e <;> rw [e]
      · rfl
      · rcases hm with rfl | rfl | rfl | rfl <;> rfl
    rcases h.few with h | ⟨h, -⟩
    · have := (h.few.resolve_left (by omega)).1
      rw [Finset.sum_congr rfl fun i _ => other i, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      omega
    · have rare : ∀ i, 1 ≤ doorCutsManyRare M (doorCutsHeavyKinds M m) i := fun i => by
        have no : ¬ (doorCutsHeavyKinds M m i = .one ∨ (i = 0 ∧ doorCutsHeavyKinds M m i = .into) ∨ (i = M ∧ doorCutsHeavyKinds M m i = .out)) := by
          rintro (e | ⟨rfl, e⟩ | ⟨rfl, e⟩)
          · rcases val i with a | a <;> rw [a] at e
            · cases e
            · rcases hm with a | a | a | a <;> rw [a] at e <;> cases e
          · rw [e0] at e; cases e
          · rw [eM] at e; cases e
        have solo : doorCutsManySolo M (doorCutsHeavyKinds M m) i = 0 := by unfold doorCutsManySolo; exact ite_eq_right no
        unfold doorCutsManyRare
        rw [solo, ite_eq_right (by omega), other]
        omega
      have := Finset.card_nsmul_le_sum (Finset.range (M + 1)) (fun i => doorCutsManyRare M (doorCutsHeavyKinds M m) i) 1 fun i _ => rare i
      rw [Finset.card_range, smul_eq_mul] at this
      omega

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsHeavy
