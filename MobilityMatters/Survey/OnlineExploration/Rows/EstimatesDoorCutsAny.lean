module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorCutsBound

@[expose] public section

/-!
# Online exploration, variant `estimates`: rows with any number of cuts, for two rails, at `ϑ = 2`

Hub task #8027 (continues #8019, `EstimatesDoorCutsBound`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**Item (1) of the task, rows with any number of cuts, is answered on the positive side for one kind of rows**: rows with *rails*, that is pair cuts, and a full cut at each end.  For the other cuts it stays open.
**Item (2)**, a family of parts whose row is no part, is not answered.  Rows with rails whose parts satisfy the stronger invariant below cannot be such a family.

*Growth* is the factor from the lower end `o` of the cuts of a row to the lower end of the cuts beside that row.  The words for cuts are those of `EstimatesDoorForced` and `EstimatesDoorEndPort`.

## Results

1. **A stronger invariant** (`DoorCutsAnyCosts`): `DoorInnerCosts`, and also `F + |Q| ≤ 10^11 g` and `R + |Q| ≤ 10^11 g`.
2. **A row with rails of parts is a part again, for every number of cuts from `2` on** (`DoorCutsAnyRow.good`, `doorCutsAny_layout`), if the bounds of its parts are at most `9/10 o` and the next cut is at least `23/10 o`.  So growth `23/9` is enough.  The earlier files need at most `1.5 · 10^9` cuts.
3. **Nests of any depth** (`doorCutsAny_nest`), and rows with cuts of all kinds above them (`doorCutsAny_over`; those rows have the old bound on their number of cuts).
4. **Instances** (`doorCutsAny_tree`, `doorCutsAny_all_levels`): `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on trees of such rows, for all lengths and depths.  So no family of them proves row E2 at `ϑ = 2` (`doorCutsAny_no_family`).

## Why it works

Take `o = 1`, links in `[1, 2]`, and count offline twice.  The robot walks or goes round, offline walks or goes round.

*`Q` does not need the numbers of the parts.*  With rails the walk and the round trip can both cross exactly the parts with `Q_i > 0`.  So the `Q_i` cancel, and the number of the row is `Q = 11/10 N`.  The sketch in the notes of #8019 did not say this; without it the caps cannot pay for a row whose parts all have large `|Q_i|`.

*Three of the four pairs gain at every cut.*  Offline saves at most `2 H_i ≤ 9/5` in a part that falls apart, and not `2`.  So at links `a`, `b` a walk against a closed tour has `6/5` to spare and a round trip against a closed tour `1/10`.  A round trip against a walk loses `1`.  With `Q = 11/10 N` each of them gains at least `9/100` per cut.
These include the two pairs that #8019 left open.

*Walk against walk* gains nothing at a cut where the robot's link weighs `2` and the other one `1`.  Take blocks of `10^6` parts.
If a part near the middle of a block has `|Q_i| ≤ 10^4`, the robot decides once in this block: at the part that minimises `|Q_i| + |i - c| / 2` (`c` is the middle) it stays on its side if the link there weighs at most `3/2`, and changes if not.
That cut gains `1/2`.  If the two walks are on the same side before or behind it, they gain `1` per cut there, and this pays for `|Q_i|`.  So each such block gains `1/2` (`doorCutsAny_walks`).
If no part near the middle has a small number, the sum of `|Q_i|` in the block is at least `4 · 10^8`, and the stronger caps of the parts pay for the block (`doorCutsAny_block`).
The first cut gains `1`, because the robot sees both links there; this pays for the parts behind the last whole block.

No computation, search or simulation was used, neither in the proofs nor to find them.  The proofs about copies, trees and instances follow those of `EstimatesDoorCutsBound`.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) worth of the same side; the places of the decisions | `DoorCutsAnyStep`, `DoorCutsAnyChoice` | definitions |
| (none) scaling; two rows in turn; no decision | `DoorCutsAnyStep.scale`, `DoorCutsAnyChoice.append`, `doorCutsAny_none` | PROVED (hypotheses: `o > 0` for the first; two choices for the second; `a ≥ 0` for the third) |
| (none) one decision in a block | `doorCutsAny_one` | PROVED (hypotheses: `a ≥ 0`, `250000 ≤ i ≤ 750000`, `a i ≤ 20000`, `a i ≤ a k + abs (k - i) / 2` in the block) |
| (none) **a block decides or has large numbers; a whole row** | `doorCutsAny_block`, `doorCutsAny_choice` | PROVED (hypothesis: `a ≥ 0`) |
| (none) one part and one cut; **walk against walk** | `doorCutsAny_walk_step`, `doorCutsAny_walks` | PROVED (hypotheses: `o > 0`, links in `[o, 2 (1 + 10^-10) o]`, the steps, the robot's rule; for the second also the cheaper link at the first cut and `u 0 = 0`) |
| (none) offline at one cut | `doorCutsAny_cut` | PROVED (hypotheses: `o > 0`, links in `[o, 2 (1 + 10^-10) o]`) |
| (none) **the invariant**; rows with rails; sides and prices | `DoorCutsAnyCosts`, `DoorCutsAnyRow`, `doorCutsAnySide`, `doorCutsAnyParts`, `DoorCutsAnySides`, `doorCutsAnyTail`, `DoorCutsAnyHalf`, `doorCutsAnyBest` | definitions |
| (none) other names and the other end | `DoorCutsAnyCosts.flip`, `doorCutsAny_port`, `doorCutsAny_port_not`, `DoorCutsAnyRow.rev` | PROVED (hypotheses: the invariant for the first, `DoorCutsAnyRow` for the last) |
| (none) the links; the passages of a cut | `DoorCutsAnyRow.known`, `doorCutsAny_sum`, `DoorCutsAnyRow.passages` | PROVED (hypotheses: `DoorCutsAnyRow`, weights in the intervals for the first; for the second only two places count; a `ClosedRun` for the third) |
| (none) **the row against any tour offline** | `DoorCutsAnyRow.offline` | PROVED (hypotheses: `DoorCutsAnyRow`, weights in the intervals, `ClosedUse`) |
| (none) the plan of the walk | `doorCutsAny_tail_step`, `DoorCutsAnyRow.tail`, `DoorCutsAnyRow.walk` | PROVED (hypothesis: `DoorCutsAnyRow`; for the first only `i < N`) |
| (none) sums over the parts | `DoorCutsAnyHalf.less`, `doorCutsAny_aim`, `DoorCutsAnyRow.parts_cap`, `doorCutsAny_best` | PROVED (hypotheses: a smaller gain; `Q = 0` at both ends; `DoorCutsAnyRow` and weights in the intervals; none) |
| (none) **the walks and the round trips of a row** | `DoorCutsAnyRow.half`, `DoorCutsAnyRow.round` | PROVED (hypothesis: `DoorCutsAnyRow`) |
| (none) **a row with rails is a part, any number of cuts** | `DoorCutsAnyRow.good` | PROVED (hypotheses: `DoorCutsAnyRow`, which contains `N ≥ 2`, and next cut at least `23/10 o`) |
| (none) order of the cuts; parts with some numbers | `DoorCutsAnyRails`, `DoorCutsAnyGood` | definitions |
| (none) flips; the old invariant; one node | `DoorCutsAnyGood.flip`, `DoorCutsAnyGood.inner`, `doorCutsAny_node` | PROVED (hypotheses: `DoorCutsAnyGood`; for the node `H ≥ 0`) |
| (none) one link | `doorCutsAny_link` | PROVED (hypotheses: a link, `0 < lo ≤ hi ≤ 2 (1 + 10^-10) lo`, `hi ≤ H`) |
| (none) **the same for the layout of `EstimatesDoorPairs`** | `doorCutsAny_layout` | PROVED (hypotheses: `DoorPairsLayout`, `DoorCutsAnyRails (N - 1) k`, next cut at least `23/10 o`, all parts `DoorCutsAnyGood` with the bound `9/10 o`) |
| (none) nested rows; rows of all kinds above them | `DoorCutsAnyNest`, `DoorCutsAnyOver` | definitions |
| (none) **nested rows are parts** | `doorCutsAny_nest`, `doorCutsAny_over` | PROVED (hypotheses: `DoorCutsAnyNest`; `DoorCutsAnyOver`, which contains `DoorCutsBoundLong` for each row above the rails) |
| (none) ports; copies | `DoorCutsAnyNest.mem`, `DoorCutsAnyNest.copy` | PROVED (hypothesis: `DoorCutsAnyNest`; for the second the copy has the same links and intervals) |
| (none) trees of boxes | `DoorCutsAnyTree` | definition |
| (none) older trees; their nested rows | `DoorCutsAnyTree.pairs`, `DoorCutsAnyTree.box` | PROVED (hypothesis: `DoorCutsAnyTree`) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorCutsAny_tree` | PROVED (hypothesis: `DoorCutsAnyTree`, which contains the rails, the bounds `9/10 o` and the growth `23/10 o`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsAny_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) the kinds of a row of boxes | `doorCutsAnyKinds` | definition |
| (none) they are allowed | `doorCutsAny_kinds` | PROVED (hypothesis: `M ≥ 1`) |
| (none) **every depth and every length** | `doorCutsAny_all_levels` | PROVED (hypothesis: `ℓ n ≥ 1` for all `n`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows with more than `1.5 · 10^9` cuts (and those that fail `DoorCutsBoundLong`) in which an inner cut is a single link (`one`), `into`, `out`, `three` or `full`, or in which the first cut is `into` or the last one `out`.  With such cuts the port of the robot can be forced, and then the `Q_i` need not cancel.
- Item (2): no family of parts for `DoorInnerCosts` whose row is no part, for growth where one cut is one.
- Rows with rails and more than `1.5 · 10^9` cuts at growth below `23/9` (parts with bounds above `9/10 o`, or a next cut below `23/10 o`).  It is not shown that this growth is needed.
- Parts that satisfy `DoorInnerCosts` but not the stronger caps, as parts of long rows with rails; so rows of all kinds may stand above rails (`DoorCutsAnyOver`) but not below them.  Instances are given for rails only, not for `DoorCutsAnyOver`.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constants `2 - 1/(1.5 · 10^11)`, `9/10`, `23/10` and the block length `10^6` are not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsAny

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

/-! ## One decision in each block -/

section Blocks

/-- **One part and the cut behind it in the potential argument.**  `u` and `v` are what it is worth to the robot, before and behind the part, that both walks are on the same side; on opposite sides the worth is `0`.  `a` is `|Q|` of the part and `o` the least weight of a link.
If the robot decides there (`d`), it gains `o / 2` in all cases; if not, it loses nothing. -/
structure DoorCutsAnyStep (o : ℝ) (d : Bool) (a u v : ℝ) : Prop where
  yes : d = true → v ≤ u + o / 2 ∧ a + v ≤ o / 2 ∧ a ≤ u
  no : d = false → v ≤ u + o ∧ v ≤ a + o ∧ -u ≤ a

/-- The same for links of weight at least `o`. -/
theorem DoorCutsAnyStep.scale {o a u v : ℝ} {d : Bool} (h : DoorCutsAnyStep 1 d a u v) (o0 : 0 < o) : DoorCutsAnyStep o d (a * o) (u * o) (v * o) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.yes e
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · obtain ⟨h1, h2, h3⟩ := h.no e
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **Where the robot decides** in a row with the inner parts `1, …, n`: at the parts with `I`, `W` in number, at most one for `10^6` parts, and each with a number `a ≤ 20000`.  `u` is the worth of `DoorCutsAnyStep`. -/
structure DoorCutsAnyChoice (a : ℕ → ℝ) (n : ℕ) (I : ℕ → Bool) (u : ℕ → ℝ) (W : ℝ) : Prop where
  first : u 0 = 0
  last : u n = 0
  step : ∀ k < n, DoorCutsAnyStep 1 (I (k + 1)) (a (k + 1)) (u k) (u (k + 1))
  count : W = ∑ k ∈ Finset.range n, if I (k + 1) = true then (1 : ℝ) else 0
  few : W * 1000000 ≤ n
  small : ∑ k ∈ Finset.range n, (if I (k + 1) = true then a (k + 1) else 0) ≤ 20000 * W

/-- Two rows of parts one behind the other. -/
theorem DoorCutsAnyChoice.append {a : ℕ → ℝ} {n m : ℕ} {I I' : ℕ → Bool} {u u' : ℕ → ℝ} {W W' : ℝ} (h : DoorCutsAnyChoice a n I u W) (h' : DoorCutsAnyChoice (fun j => a (n + j)) m I' u' W') :
    DoorCutsAnyChoice a (n + m) (fun j => if j ≤ n then I j else I' (j - n)) (fun j => if j ≤ n then u j else u' (j - n)) (W + W') := by
  have low : ∀ {α : Type} (f f' : ℕ → α) k, k < n → (if k + 1 ≤ n then f (k + 1) else f' (k + 1 - n)) = f (k + 1) := fun f f' k hk => ite_eq_left (by omega)
  have high : ∀ {α : Type} (f f' : ℕ → α) t, (if n + t + 1 ≤ n then f (n + t + 1) else f' (n + t + 1 - n)) = f' (t + 1) := fun f f' t => by
    rw [ite_eq_right (by omega), show n + t + 1 - n = t + 1 by omega]
  have mid : ∀ t, (if n + t ≤ n then u (n + t) else u' (n + t - n)) = u' t := fun t => by
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [ite_eq_left (by omega), add_zero, h.last, h'.first]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, fun k hk => ?_, ?_, ?_, ?_⟩
  · simp only [Nat.zero_le, ite_true]; exact h.first
  · rw [mid]; exact h'.last
  · by_cases c : k < n
    · have e : (if k ≤ n then u k else u' (k - n)) = u k := ite_eq_left c.le
      simp only [low _ _ k c, e]
      exact h.step k c
    · obtain ⟨t, rfl⟩ : ∃ t, k = n + t := ⟨k - n, by omega⟩
      simp only [high, mid]
      exact h'.step t (by omega)
  · rw [Finset.sum_range_add, h.count, h'.count]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => by rw [low _ _ k (Finset.mem_range.1 hk)]
    · exact Finset.sum_congr rfl fun k _ => by rw [high]
  · have := h.few; have := h'.few; push_cast; linarith
  · rw [Finset.sum_range_add]
    have e1 : ∑ k ∈ Finset.range n, (if (if k + 1 ≤ n then I (k + 1) else I' (k + 1 - n)) = true then a (k + 1) else 0) = ∑ k ∈ Finset.range n, (if I (k + 1) = true then a (k + 1) else 0) :=
      Finset.sum_congr rfl fun k hk => by rw [low _ _ k (Finset.mem_range.1 hk)]
    have e2 : ∑ k ∈ Finset.range m, (if (if n + k + 1 ≤ n then I (n + k + 1) else I' (n + k + 1 - n)) = true then a (n + k + 1) else 0) = ∑ k ∈ Finset.range m, (if I' (k + 1) = true then a (n + (k + 1)) else 0) :=
      Finset.sum_congr rfl fun k _ => by rw [high, add_assoc]
    rw [e1, e2]
    have := h.small; have := h'.small
    linarith

/-- No decision. -/
theorem doorCutsAny_none (a : ℕ → ℝ) (a0 : ∀ k, 0 ≤ a k) (n : ℕ) : DoorCutsAnyChoice a n (fun _ => false) (fun _ => 0) 0 :=
  ⟨rfl, rfl, fun k _ => ⟨fun h => by simp at h, fun _ => ⟨by norm_num, by linarith [a0 (k + 1)], by linarith [a0 (k + 1)]⟩⟩, by simp, by simp, by simp⟩

/-- One decision at the part `i` of a block. -/
theorem doorCutsAny_one {a : ℕ → ℝ} (a0 : ∀ k, 0 ≤ a k) {i : ℕ} (i1 : 250000 ≤ i) (i2 : i ≤ 750000) (small : a i ≤ 20000) (best : ∀ k, 1 ≤ k → k ≤ 1000000 → a i ≤ a k + |(k : ℝ) - i| / 2) :
    DoorCutsAnyChoice a 1000000 (fun j => decide (j = i)) (fun j => if j < i then max 0 (a i - ((i : ℝ) - 1 - j) / 2) else -max 0 (a i - 1 / 2 - ((j : ℝ) - i) / 2)) 1 := by
  have r1 : (250000 : ℝ) ≤ i := by exact_mod_cast i1
  have r2 : (i : ℝ) ≤ 750000 := by exact_mod_cast i2
  have one : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range 1000000, (if decide (k + 1 = i) = true then f (k + 1) else 0) = f i := fun f => by
    rw [Finset.sum_eq_single_of_mem (i - 1) (Finset.mem_range.2 (by omega)) fun k _ hn => ite_eq_right (by simp; omega)]
    rw [show i - 1 + 1 = i by omega]; simp
  refine ⟨?_, ?_, fun k hk => ⟨fun e => ?_, fun e => ?_⟩, ?_, by norm_num, ?_⟩
  · simp only [show 0 < i by omega, ite_true]
    refine max_eq_left ?_
    push_cast; linarith
  · simp only [show ¬ 1000000 < i by omega, ite_false]
    rw [max_eq_left (by push_cast; linarith), neg_zero]
  · obtain rfl : k + 1 = i := by simpa using e
    have c := a0 (k + 1)
    simp only [Nat.lt_succ_self, lt_irrefl, ite_true, ite_false]
    push_cast
    have m1 := le_max_right (0 : ℝ) (a (k + 1) - ((k : ℝ) + 1 - 1 - k) / 2)
    have m2 := le_max_right (0 : ℝ) (a (k + 1) - 1 / 2 - ((k : ℝ) + 1 - (k + 1)) / 2)
    have m3 := le_max_left (0 : ℝ) (a (k + 1) - 1 / 2 - ((k : ℝ) + 1 - (k + 1)) / 2)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have ne : k + 1 ≠ i := by simpa using e
    have b := best (k + 1) (by omega) (by omega)
    have c := a0 (k + 1)
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · have l' : (k : ℝ) + 1 + 1 ≤ i := by exact_mod_cast l
      push_cast at b
      rw [abs_of_nonpos (by linarith)] at b
      simp only [l, show k < i by omega, ite_true]
      push_cast
      have m1 := le_max_left (0 : ℝ) (a i - ((i : ℝ) - 1 - k) / 2)
      have m2 := le_max_right (0 : ℝ) (a i - ((i : ℝ) - 1 - k) / 2)
      refine ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith), by linarith⟩
    · have l' : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 l
      push_cast at b
      rw [abs_of_nonneg (by linarith)] at b
      simp only [show ¬ k + 1 < i by omega, show ¬ k < i by omega, ite_false]
      push_cast
      have m1 := le_max_left (0 : ℝ) (a i - 1 / 2 - ((k : ℝ) + 1 - i) / 2)
      have m2 : max (0 : ℝ) (a i - 1 / 2 - ((k : ℝ) - i) / 2) ≤ max 0 (a i - 1 / 2 - ((k : ℝ) + 1 - i) / 2) + 1 := max_le (by linarith) (by linarith [le_max_right (0 : ℝ) (a i - 1 / 2 - ((k : ℝ) + 1 - i) / 2)])
      refine ⟨by linarith, by linarith, ?_⟩
      rw [neg_neg]
      exact max_le c (by linarith)
  · exact (one fun _ => 1).symm
  · rw [one a]; linarith

/-- **One block**: one decision, or large numbers. -/
theorem doorCutsAny_block {a : ℕ → ℝ} (a0 : ∀ k, 0 ≤ a k) : ∃ I u W, DoorCutsAnyChoice a 1000000 I u W ∧ 400000000 ≤ ∑ k ∈ Finset.range 1000000, a (k + 1) + 5000000000 * W := by
  have s0 : 0 ≤ ∑ k ∈ Finset.range 1000000, a (k + 1) := Finset.sum_nonneg fun k _ => a0 _
  by_cases h : ∃ j : ℕ, 480001 ≤ j ∧ j ≤ 520000 ∧ a j ≤ 10000
  · obtain ⟨j, j1, j2, j3⟩ := h
    obtain ⟨i, hi, least⟩ := Finset.exists_min_image (Finset.Icc 1 1000000) (fun k : ℕ => a k + |(k : ℝ) - 500000| / 2) ⟨j, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    have r1 : (480001 : ℝ) ≤ j := by exact_mod_cast j1
    have r2 : (j : ℝ) ≤ 520000 := by exact_mod_cast j2
    have l := least j (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have b : |(j : ℝ) - 500000| ≤ 20000 := abs_le.2 ⟨by linarith, by linarith⟩
    have c := a0 i
    have d := abs_nonneg ((i : ℝ) - 500000)
    obtain ⟨e1, e2⟩ := abs_le.1 (show |(i : ℝ) - 500000| ≤ 40000 by linarith)
    have i1 : 250000 ≤ i := by exact_mod_cast (show (250000 : ℝ) ≤ i by linarith)
    have i2 : i ≤ 750000 := by exact_mod_cast (show (i : ℝ) ≤ 750000 by linarith)
    refine ⟨_, _, _, doorCutsAny_one a0 i1 i2 (by linarith) fun k k1 k2 => ?_, by linarith⟩
    have l := least k (Finset.mem_Icc.2 ⟨k1, k2⟩)
    have := abs_sub_le (k : ℝ) i 500000
    linarith
  · push Not at h
    refine ⟨_, _, _, doorCutsAny_none a a0 _, ?_⟩
    have sub : Finset.Ico 480000 520000 ⊆ Finset.range 1000000 := fun k hk => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hk; omega)
    have s1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => a (k + 1)) sub fun k _ _ => a0 _
    have s2 := Finset.card_nsmul_le_sum (Finset.Ico 480000 520000) (fun k => a (k + 1)) 10000 fun k hk => (h (k + 1) (by have := Finset.mem_Ico.1 hk; omega) (by have := Finset.mem_Ico.1 hk; omega)).le
    rw [Nat.card_Ico, nsmul_eq_mul] at s2
    norm_num at s2 ⊢
    linarith

/-- **The decisions of a whole row.** -/
theorem doorCutsAny_choice {a : ℕ → ℝ} (a0 : ∀ k, 0 ≤ a k) (n : ℕ) : ∃ I u W, DoorCutsAnyChoice a n I u W ∧ 400 * (n : ℝ) ≤ ∑ k ∈ Finset.range n, a (k + 1) + 5000000000 * W + 400000000 := by
  have full : ∀ t : ℕ, ∃ I u W, DoorCutsAnyChoice a (t * 1000000) I u W ∧ 400000000 * (t : ℝ) ≤ ∑ k ∈ Finset.range (t * 1000000), a (k + 1) + 5000000000 * W := fun t => by
    induction t with
    | zero => rw [Nat.zero_mul]; exact ⟨_, _, _, doorCutsAny_none a a0 0, by simp⟩
    | succ t ih =>
      obtain ⟨I, u, W, h, hs⟩ := ih
      obtain ⟨I', u', W', h', hs'⟩ := doorCutsAny_block (a := fun j => a (t * 1000000 + j)) fun k => a0 _
      rw [Nat.succ_mul]
      refine ⟨_, _, _, h.append h', ?_⟩
      rw [Finset.sum_range_add]
      simp only [← add_assoc] at hs'
      push_cast
      linarith
  obtain ⟨I, u, W, h, hs⟩ := full (n / 1000000)
  have e := Nat.div_add_mod' n 1000000
  have l : n % 1000000 < 1000000 := Nat.mod_lt _ (by norm_num)
  have H := h.append (doorCutsAny_none (fun j => a (n / 1000000 * 1000000 + j)) (fun k => a0 _) (n % 1000000))
  have s := Finset.sum_range_add (fun k => a (k + 1)) (n / 1000000 * 1000000) (n % 1000000)
  have s0 : 0 ≤ ∑ k ∈ Finset.range (n % 1000000), a (n / 1000000 * 1000000 + k + 1) := Finset.sum_nonneg fun k _ => a0 _
  have r : (n : ℝ) = (n / 1000000 : ℕ) * 1000000 + (n % 1000000 : ℕ) := by exact_mod_cast e.symm
  have l' : ((n % 1000000 : ℕ) : ℝ) ≤ 1000000 := by exact_mod_cast l.le
  rw [e] at H s
  refine ⟨_, _, _, H, ?_⟩
  rw [s]
  linarith

end Blocks

/-! ## A walk of the robot against a walk offline -/

section Walks

/-- **One part and the cut behind it**: the robot goes from side `r` to `r'`, offline from `s` to `s'`. -/
theorem doorCutsAny_walk_step {o Q u v : ℝ} {d r s r' s' : Bool} {y : Bool → ℝ} (o0 : 0 < o) (hy : ∀ b, o ≤ y b ∧ y b ≤ (2 + 2 / 10000000000) * o) (st : DoorCutsAnyStep o d |Q| u v)
    (no : d = false → (r = r' ↔ ¬ 0 < Q)) (yes : d = true → y r' ≤ 3 / 2 * o ∨ 3 / 2 * o ≤ y !r') :
    (if d = true then (1 : ℝ) else 0) * (o / 2) - 2 / 10000000000 * o + (if r' = s' then v else 0) ≤ (if r = s then u else 0) + (2 * y s' - y r') + ((if r = r' then 0 else Q) - if s = s' then 0 else Q) := by
  have a1 := le_abs_self Q
  have a2 := neg_abs_le Q
  obtain ⟨f1, f2⟩ := hy false
  obtain ⟨t1, t2⟩ := hy true
  cases d
  · obtain ⟨h1, h2, h3⟩ := st.no rfl
    have no := no rfl
    rcases lt_or_ge 0 Q with q | q
    · rw [abs_of_pos q] at h2 h3
      have no : r ≠ r' := fun h => no.1 h q
      cases r <;> cases r' <;> first | exact absurd rfl no | (cases s <;> cases s' <;> simp <;> linarith)
    · rw [abs_of_nonpos q] at h2 h3
      obtain rfl := no.2 (not_lt.2 q)
      cases r <;> cases s <;> cases s' <;> simp <;> linarith
  · obtain ⟨h1, h2, h3⟩ := st.yes rfl
    have yes := yes rfl
    cases r <;> cases r' <;> cases s <;> cases s' <;> simp only [Bool.not_true, Bool.not_false] at yes <;> simp <;> rcases yes with yes | yes <;> linarith

/-- **The robot's walk against a walk offline**: it gains `o` at the first cut, where it sees both links and takes the cheaper one, and `o / 2` for each decision. -/
theorem doorCutsAny_walks {o : ℝ} {n : ℕ} {ρ σ I : ℕ → Bool} {y : ℕ → Bool → ℝ} {Q u : ℕ → ℝ} (o0 : 0 < o) (hy : ∀ j ≤ n, ∀ b, o ≤ y j b ∧ y j b ≤ (2 + 2 / 10000000000) * o) (u0 : u 0 = 0) (first : y 0 (ρ 1) ≤ y 0 (!ρ 1))
    (st : ∀ k < n, DoorCutsAnyStep o (I (k + 1)) |Q (k + 1)| (u k) (u (k + 1)))
    (no : ∀ k < n, I (k + 1) = false → (ρ (k + 1) = ρ (k + 2) ↔ ¬ 0 < Q (k + 1))) (yes : ∀ k < n, I (k + 1) = true → y (k + 1) (ρ (k + 2)) ≤ 3 / 2 * o ∨ 3 / 2 * o ≤ y (k + 1) (!ρ (k + 2))) :
    o + (∑ k ∈ Finset.range n, if I (k + 1) = true then (1 : ℝ) else 0) * (o / 2) - n * (2 / 10000000000 * o) + (if ρ (n + 1) = σ (n + 1) then u n else 0) ≤
      ∑ j ∈ Finset.range (n + 1), (2 * y j (σ (j + 1)) - y j (ρ (j + 1))) + ∑ k ∈ Finset.range n, ((if ρ (k + 1) = ρ (k + 2) then 0 else Q (k + 1)) - if σ (k + 1) = σ (k + 2) then 0 else Q (k + 1)) := by
  induction n with
  | zero =>
    have f := hy 0 le_rfl
    have : o ≤ 2 * y 0 (σ 1) - y 0 (ρ 1) := by
      by_cases h : ρ 1 = σ 1
      · rw [h]; linarith [(f (σ 1)).1]
      · have : (!ρ 1) = σ 1 := by revert h; cases ρ 1 <;> cases σ 1 <;> simp
        rw [this] at first; linarith [(f (σ 1)).1]
    simp only [zero_add, Finset.range_zero, Finset.sum_empty, u0, ite_self, Finset.sum_range_one, zero_mul, Nat.cast_zero]
    linarith
  | succ n ih =>
    have h := ih (fun j hj => hy j (by omega)) (fun k hk => st k (by omega)) (fun k hk => no k (by omega)) fun k hk => yes k (by omega)
    have s := doorCutsAny_walk_step (s := σ (n + 1)) (s' := σ (n + 2)) o0 (hy (n + 1) le_rfl) (st n (by omega)) (no n (by omega)) (yes n (by omega))
    have e1 := Finset.sum_range_succ (fun j => 2 * y j (σ (j + 1)) - y j (ρ (j + 1))) (n + 1)
    have e2 := Finset.sum_range_succ (fun k => (if ρ (k + 1) = ρ (k + 2) then 0 else Q (k + 1)) - if σ (k + 1) = σ (k + 2) then 0 else Q (k + 1)) n
    have e3 := Finset.sum_range_succ (fun k => if I (k + 1) = true then (1 : ℝ) else 0) n
    rw [e1, e2, e3]
    push_cast
    rw [add_mul]
    linarith

end Walks

/-! ## One cut offline -/

section Cut

/-- **What offline pays at one cut**, with the links `x`, `x'` passed `m` and `m'` times, less all that parts with the bound `9/10 o` can save beside it.  For an odd number it is twice the link of the odd side.
For an even number it is `6/5 o` more than a walk of the robot pays, and `1/10 o` more than a round trip pays.  With the bound `o` in place of `9/10 o` the last number would be `0`. -/
theorem doorCutsAny_cut {o x x' : ℝ} {m m' : ℕ} (o0 : 0 < o) (hx : o ≤ x ∧ x ≤ (2 + 2 / 10000000000) * o) (hx' : o ≤ x' ∧ x' ≤ (2 + 2 / 10000000000) * o) :
    (Odd (m + m') → 2 * (if decide (Odd m') = true then x' else x) ≤ 2 * (m * x + m' * x') - 2 * doorInnerCap (9 / 10 * o) m m') ∧
      (Even (m + m') → m + m' ≠ 0 → max x x' + 6 / 5 * o ≤ 2 * (m * x + m' * x') - 2 * doorInnerCap (9 / 10 * o) m m' ∧ doorInnerPay o x x' + 1 / 10 * o ≤ 2 * (m * x + m' * x') - 2 * doorInnerCap (9 / 10 * o) m m') := by
  obtain ⟨a1, a2⟩ := hx
  obtain ⟨b1, b2⟩ := hx'
  have big : ∀ {n k : ℕ} {z : ℝ}, k ≤ n → o ≤ z → k * z ≤ n * z := fun h hz => mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (o0.le.trans hz)
  have two : ∀ {n : ℕ}, Even n → n ≠ 0 → 2 ≤ n := fun {n} h h0 => by obtain ⟨t, rfl⟩ := h; omega
  have p1 : doorInnerPay o x x' ≤ 2 * max x x' := min_le_left _ _
  have p2 : doorInnerPay o x x' ≤ 2 * min x x' + (1 + 4 / 10000000000) * o := min_le_right _ _
  have m1 := min_add_max x x'
  have m2 := le_min a1 b1
  have m3 := min_le_left x x'
  have m4 := min_le_right x x'
  have m5 := max_le a2 b2
  refine ⟨fun h => ?_, fun h h0 => ?_⟩
  · by_cases o' : Odd m'
    · have e : Even m := by
        by_contra c
        exact Nat.not_even_iff_odd.2 h ((Nat.not_even_iff_odd.1 c).add_odd o')
      have t := big (k := 1) o'.pos b1
      push_cast at t
      simp only [o', decide_true, ite_true]
      unfold doorInnerCap
      by_cases z : m = 0
      · simp only [z, true_or, ite_true, Nat.cast_zero]; linarith
      · have s := big (two e z) a1
        push_cast at s
        rw [ite_eq_right (not_or.2 ⟨z, o'.pos.ne'⟩), ite_eq_right fun c => Nat.not_even_iff_odd.2 c.1 e]
        linarith
    · have e : Even m' := Nat.not_odd_iff_even.1 o'
      have o'' : Odd m := by
        by_contra c
        exact Nat.not_even_iff_odd.2 h ((Nat.not_odd_iff_even.1 c).add e)
      have t := big (k := 1) o''.pos a1
      push_cast at t
      simp only [o', decide_false, Bool.false_eq_true, ite_false]
      unfold doorInnerCap
      by_cases z : m' = 0
      · simp only [z, or_true, ite_true, Nat.cast_zero]; linarith
      · have s := big (two e z) b1
        push_cast at s
        rw [ite_eq_right (not_or.2 ⟨o''.pos.ne', z⟩), ite_eq_right fun c => o' c.2]
        linarith
  · unfold doorInnerCap
    by_cases z : m = 0
    · subst z
      have s := big (two (by simpa using h) (by simpa using h0)) b1
      push_cast at s
      simp only [true_or, ite_true, Nat.cast_zero]
      constructor <;> linarith
    · by_cases z' : m' = 0
      · subst z'
        have s := big (two (by simpa using h) z) a1
        push_cast at s
        simp only [or_true, ite_true, Nat.cast_zero]
        constructor <;> linarith
      · rw [ite_eq_right (not_or.2 ⟨z, z'⟩)]
        by_cases c : Odd m ∧ Odd m'
        · have s := big (k := 1) c.1.pos a1
          have t := big (k := 1) c.2.pos b1
          push_cast at s t
          rw [ite_eq_left c]
          constructor <;> linarith
        · rw [ite_eq_right c]
          have e : Even m ∧ Even m' := by
            rcases Nat.even_or_odd m with a | a <;> rcases Nat.even_or_odd m' with b | b
            · exact ⟨a, b⟩
            · exact absurd h (Nat.not_even_iff_odd.2 (a.add_odd b))
            · exact absurd h (Nat.not_even_iff_odd.2 (a.add_even b))
            · exact absurd ⟨a, b⟩ c
          have s := big (two e.1 z) a1
          have t := big (two e.2 z') b1
          push_cast at s t
          constructor <;> linarith

end Cut

/-! ## The invariant, and rows in aligned names -/

section Rows

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **The invariant**: `DoorInnerCosts`, and the gain `g` also pays for `|Q|` in the caps.  It is stronger than `DoorInnerCosts`. -/
structure DoorCutsAnyCosts (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H g Q : ℝ) (F R : (Sym2 V → ℝ) → ℝ) : Prop where
  costs : DoorInnerCosts G lo hi S p q H g Q F R
  num : |Q| ≤ 100000000000 * g
  walk : ∀ w, GrowthOk G S lo hi w → F w + |Q| ≤ 100000000000 * g
  tour : ∀ w, GrowthOk G S lo hi w → R w + |Q| ≤ 100000000000 * g

/-- The same part with its ports in the other order. -/
theorem DoorCutsAnyCosts.flip {S : Finset V} {p q : V} {H g Q : ℝ} {F R : (Sym2 V → ℝ) → ℝ} (P : DoorCutsAnyCosts G lo hi S p q H g Q F R) : DoorCutsAnyCosts G lo hi S q p H g Q F R :=
  ⟨P.costs.flip, P.num, P.walk, P.tour⟩

/-- **A row of two rails in aligned names**: `N` cuts, each with the two links from like to like; the first and the last part have one port.  The links weigh at least `o` and at most `2 (1 + 10^-10) o`, the parts have the bound `9/10 o`. -/
structure DoorCutsAnyRow (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o : ℝ) (k : ℕ → MissKind) (H' : ℝ) (g Q : ℕ → ℝ) (F R : ℕ → (Sym2 V → ℝ) → ℝ) : Prop where
  long : 2 ≤ N
  pos : 0 < o
  frame : MissFrame G lo N S p q (fun _ => 9 / 10 * o) (fun _ => 9 / 10 * o) k H'
  two : ∀ i, 0 < i → i < N → p i ≠ q i
  pair : ∀ i < N, ∀ b, G.Adj (doorInnerPort (p i) (q i) b) (doorInnerPort (p (i + 1)) (q (i + 1)) b)
  same : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → ∃ b, x = doorInnerPort (p i) (q i) b ∧ y = doorInnerPort (p (i + 1)) (q (i + 1)) b
  num : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o
  part : ∀ i ≤ N, DoorCutsAnyCosts G lo hi (S i) (p i) (q i) (9 / 10 * o) (g i) (Q i) (F i) (R i)
  ends : Q 0 = 0 ∧ Q N = 0

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o H' : ℝ} {k : ℕ → MissKind} {g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ}

omit [DecidableEq V] in
/-- A port is one of the two. -/
theorem doorCutsAny_port (p q : V) (b : Bool) : doorInnerPort p q b = p ∨ doorInnerPort p q b = q := by cases b; exacts [Or.inl rfl, Or.inr rfl]

omit [DecidableEq V] in
/-- The names of the ports in the other order. -/
theorem doorCutsAny_port_not (p q : V) (b : Bool) : doorInnerPort q p b = doorInnerPort p q !b := by cases b <;> rfl

/-- The same row read from the other end. -/
theorem DoorCutsAnyRow.rev (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) :
    DoorCutsAnyRow G lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j)) o (fun j => (k (N - 1 - j)).rev) H' (fun j => g (N - j)) (fun j => Q (N - j)) (fun j => F (N - j)) fun j => R (N - j) := by
  have e : ∀ {i}, i < N → N - i = N - 1 - i + 1 ∧ N - (i + 1) = N - 1 - i ∧ N - 1 - i < N := fun hi => ⟨by omega, by omega, by omega⟩
  refine ⟨X.long, X.pos, doorRuns_frame_rev X.frame, fun i h0 h1 => (X.two _ (by omega) (by omega)).symm, fun i hi' b => ?_, fun i hi' x y hx hy h => ?_, fun i hi' x y hx hy h => ?_, fun i _ => (X.part _ (Nat.sub_le _ _)).flip, by simpa using X.ends.symm⟩ <;>
    obtain ⟨e1, e2, e3⟩ := e hi'
  · simp only [e1, e2, doorCutsAny_port_not (p _) (q _)]; exact (X.pair _ e3 _).symm
  · simp only [e1, e2] at hx hy
    obtain ⟨b, h1, h2⟩ := X.same _ e3 y x hy.symm hx.symm h.symm
    refine ⟨!b, ?_, ?_⟩ <;> simp only [e1, e2, doorCutsAny_port_not (p _) (q _), Bool.not_not] <;> assumption
  · simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap]; exact X.num _ e3 y x hy.symm hx.symm h.symm

/-- The link of cut `i` at `b` as a number of its own. -/
theorem DoorCutsAnyRow.known (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) {w : Sym2 V → ℝ} (hw : GrowthOk G (growthNodes N S) lo hi w) {i : ℕ} (hi' : i < N) (b : Bool) :
    o ≤ w (doorInnerRung p q i b) ∧ w (doorInnerRung p q i b) ≤ (2 + 2 / 10000000000) * o := by
  have a := X.pair i hi' b
  have n := X.num i hi' _ _ (doorCutsAny_port _ _ b) (doorCutsAny_port _ _ b) a
  have h := hw _ _ ⟨a, growth_sub hi'.le S ((X.part i hi'.le).costs.port b), growth_sub hi' S ((X.part (i + 1) hi').costs.port b)⟩
  unfold fullCutsBand at n
  exact ⟨n.1.trans h.1, (h.2.trans n.2).trans (le_of_eq (by ring))⟩

/-! ### The tour in the cuts -/

section Tour

variable {μ : Sym2 V → ℕ}

/-- A double sum with two places that count. -/
theorem doorCutsAny_sum {M : Type} [AddCommMonoid M] (f : V → V → M) {A B : Finset V} {a b c d : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ B) (hd : d ∈ B) (ne : (a, c) ≠ (b, d)) (h : ∀ x ∈ A, ∀ y ∈ B, f x y ≠ 0 → (x = a ∧ y = c) ∨ (x = b ∧ y = d)) :
    ∑ x ∈ A, ∑ y ∈ B, f x y = f a c + f b d := by
  rw [← Finset.sum_product', ← Finset.sum_pair (f := fun u : V × V => f u.1 u.2) ne]
  refine (Finset.sum_subset (fun u hu => ?_) fun u hu hn => ?_).symm
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · exact Finset.mk_mem_product ha hc
    · rw [Finset.mem_singleton.1 hu]; exact Finset.mk_mem_product hb hd
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hu
    by_contra c
    refine hn (Finset.mem_insert.2 ((h _ h1 _ h2 c).imp (fun e => Prod.ext e.1 e.2) fun e => Finset.mem_singleton.2 (Prod.ext e.1 e.2)))

/-- **The passages of a cut.** -/
theorem DoorCutsAnyRow.passages (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) (C : ClosedRun G lo N S p q (fun _ => 9 / 10 * o) (fun _ => 9 / 10 * o) k H' μ) {i : ℕ} (hi' : i < N) (w : Sym2 V → ℝ) :
    (closedBetween μ (S i) (S (i + 1)) = μ (doorInnerRung p q i false) + μ (doorInnerRung p q i true) ∧ closedOver S μ w i = μ (doorInnerRung p q i false) * w (doorInnerRung p q i false) + μ (doorInnerRung p q i true) * w (doorInnerRung p q i true)) ∧
      (p i ≠ q i → closedOut S μ i (p i) = μ (doorInnerRung p q i false) ∧ closedOut S μ i (q i) = μ (doorInnerRung p q i true)) ∧
      (p (i + 1) ≠ q (i + 1) → closedInn S μ i (p (i + 1)) = μ (doorInnerRung p q i false) ∧ closedInn S μ i (q (i + 1)) = μ (doorInnerRung p q i true)) := by
  have m1 := C.mem i hi'.le
  have m2 := C.mem (i + 1) hi'
  have used : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) ≠ 0 → (x = p i ∧ y = p (i + 1)) ∨ (x = q i ∧ y = q (i + 1)) := fun x hx y hy h => by
    obtain ⟨-, h1, h2, h3⟩ := C.link (Nat.lt_succ_self i) hi' hx hy h
    obtain ⟨b, e⟩ := X.same i hi' x y h2 h3 h1
    cases b
    exacts [Or.inl e, Or.inr e]
  have ne : (p i, p (i + 1)) ≠ (q i, q (i + 1)) := fun e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact X.two 1 one_pos (by have := X.long; omega) e2
    · exact X.two i i0 hi' e1
  refine ⟨⟨doorCutsAny_sum (fun x y => μ s(x, y)) m1.1 m1.2 m2.1 m2.2 ne used, doorCutsAny_sum (fun x y => (μ s(x, y) : ℝ) * w s(x, y)) m1.1 m1.2 m2.1 m2.2 ne fun x hx y hy h => used x hx y hy fun z => h (by simp [z])⟩, fun n => ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · exact Finset.sum_eq_single_of_mem _ m2.1 fun y hy hn => by_contra fun h => (used _ m1.1 y hy h).elim (fun e => hn e.2) fun e => n e.1
  · exact Finset.sum_eq_single_of_mem _ m2.2 fun y hy hn => by_contra fun h => (used _ m1.2 y hy h).elim (fun e => n e.1.symm) fun e => hn e.2
  · exact Finset.sum_eq_single_of_mem _ m1.1 fun x hx hn => by_contra fun h => (used x hx _ m2.1 h).elim (fun e => hn e.1) fun e => n e.2
  · exact Finset.sum_eq_single_of_mem _ m1.2 fun x hx hn => by_contra fun h => (used x hx _ m2.2 h).elim (fun e => n e.2.symm) fun e => hn e.1

/-- The side of a tour before part `j`: `true` if it passes the link at `q` of the cut before it an odd number of times. -/
def doorCutsAnySide (p q : ℕ → V) (μ : Sym2 V → ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => decide (Odd (μ (doorInnerRung p q j true)))

/-- What the parts of the row pay with the sides `ρ`. -/
noncomputable def doorCutsAnyParts (N : ℕ) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (ρ : ℕ → Bool) (w : Sym2 V → ℝ) : ℝ := ∑ i ∈ Finset.range (N + 1), doorInnerMode F R ρ (fun j => ρ (j + 1)) i w

/-- **The row against a tour offline**, for all sides `ρ` of the robot. -/
theorem DoorCutsAnyRow.offline (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) {w : Sym2 V → ℝ} (hw : GrowthOk G (growthNodes N S) lo hi w) (U : ClosedUse G (growthNodes N S) (p 0) (p N) μ) :
    (Odd (closedDeg (growthNodes N S) μ (p 0)) → ∀ ρ : ℕ → Bool, doorCutsAnyParts N F R ρ w + ∑ i ∈ Finset.range (N + 1), g i + doorInnerAim N Q ρ (fun j => ρ (j + 1)) + ∑ j ∈ Finset.range N, 2 * w (doorInnerRung p q j (doorCutsAnySide p q μ (j + 1))) ≤
        2 * closedCost (growthNodes N S) μ w + N * (1 / 10000000000 * o) + doorInnerAim N Q (doorCutsAnySide p q μ) fun j => doorCutsAnySide p q μ (j + 1)) ∧
      (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z ≤ 23 / 5 * o, (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z ≤ 0) ∧ ∀ ρ : ℕ → Bool, ∀ c : ℕ → ℝ,
        ((∀ j < N, c j ≤ max (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true)) + 6 / 5 * o) ∨ ∀ j < N, c j ≤ doorInnerPay o (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true)) + 1 / 10 * o) →
        doorCutsAnyParts N F R ρ w + ∑ i ∈ Finset.range (N + 1), g i + doorInnerAim N Q ρ (fun j => ρ (j + 1)) + ∑ j ∈ Finset.range N, c j ≤
          2 * closedCost (growthNodes N S) μ w + N * (1 / 10000000000 * o) + doorInnerAim N Q (doorCutsAnySide p q μ) (fun j => doorCutsAnySide p q μ (j + 1)) + z) := by
  classical
  have o0 := X.pos
  have h0 : 0 < 9 / 10 * o := by linarith
  have C : ClosedRun G lo N S p q (fun _ => 9 / 10 * o) (fun _ => 9 / 10 * o) k H' μ := ⟨X.frame, fun i hi' => ⟨(X.part i hi').costs.memp, (X.part i hi').costs.memq⟩, U⟩
  have key := doorCuts_parts_of (l' := doorCutsAnySide p q μ) (r' := fun j => doorCutsAnySide p q μ (j + 1)) C (fun i hi' => (X.part i hi').costs) X.two X.ends hw
    (fun i hi' ne => by rw [((X.passages C hi' w).2.1 ne).2]; simp [doorCutsAnySide]) fun i hi' ne => by rw [((X.passages C hi' w).2.2 ne).2]; simp [doorCutsAnySide]
  have loss := doorCuts_loss_sum C h0 X.two
  have wt := C.weight w
  let A : ℕ → ℝ := fun j => 2 * closedOver S μ w j - 2 * doorInnerCap (9 / 10 * o) (μ (doorInnerRung p q j false)) (μ (doorInnerRung p q j true))
  have save : ∑ i ∈ Finset.range N, doorCutsSave (9 / 10 * o) S p q μ i ≤ ∑ j ∈ Finset.range N, (2 * closedOver S μ w j - A j) := Finset.sum_le_sum fun i hi' => by
    have hi' := Finset.mem_range.1 hi'
    obtain ⟨-, a, b⟩ := X.passages C hi' w
    have c := doorInner_cap_nonneg (A := μ (doorInnerRung p q i false)) (B := μ (doorInnerRung p q i true)) h0
    simp only [A, sub_sub_cancel]
    unfold doorCutsSave
    split_ifs with u v v
    · linarith
    · rw [(b v).1, (b v).2]; linarith
    · rw [(a u).1, (a u).2]; linarith
    · rw [(a u).1, (a u).2, (b v).1, (b v).2]; linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at save
  have err : (N : ℝ) * (1 / 10000000000 * (9 / 10 * o)) ≤ N * (1 / 10000000000 * o) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have cut := fun j (hj : j < N) => doorCutsAny_cut (m := μ (doorInnerRung p q j false)) (m' := μ (doorInnerRung p q j true)) o0 (X.known hw hj false) (X.known hw hj true)
  have par : ∀ j < N, Even (μ (doorInnerRung p q j false) + μ (doorInnerRung p q j true)) ↔ Even (closedDeg (growthNodes N S) μ (p 0)) := fun j hj => by rw [← C.parity hj, (X.passages C hj w).1.1]
  refine ⟨fun h ρ => ?_, fun h => ?_⟩
  · have join := U.join_of_odd h
    obtain ⟨-, b⟩ := C.whole join
    rw [Finset.sum_eq_zero (s := Finset.range (N - 1)) fun i hi' => ite_eq_right (b i (by have := Finset.mem_range.1 hi'; omega))] at loss
    have s : ∑ j ∈ Finset.range N, 2 * w (doorInnerRung p q j (doorCutsAnySide p q μ (j + 1))) ≤ ∑ j ∈ Finset.range N, A j := Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      have := (cut j hj).1 (Nat.not_even_iff_odd.1 fun e => Nat.not_even_iff_odd.2 h ((par j hj).1 e))
      simp only [A, (X.passages C hj w).1.2]
      refine le_trans (le_of_eq ?_) this
      simp only [doorCutsAnySide]
      cases decide (Odd (μ (doorInnerRung p q j true))) <;> simp
    have := key ρ fun j => ρ (j + 1)
    unfold doorCutsAnyParts
    linarith
  · refine ⟨(∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * (9 / 10 * o) else 0) + ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * (9 / 10 * o) else 0, ?_, fun J => ?_, fun ρ c hc => ?_⟩
    · exact (doorForced_apart C h0).trans (by linarith)
    · obtain ⟨a, b⟩ := C.whole J
      rw [Finset.sum_eq_zero fun i hi' => ite_eq_right (a i (Finset.mem_range.1 hi')), Finset.sum_eq_zero fun i hi' => ite_eq_right (b i (by have := Finset.mem_range.1 hi'; omega)), add_zero]
    · have s : ∑ j ∈ Finset.range N, c j ≤ ∑ j ∈ Finset.range N, (A j + if closedBetween μ (S j) (S (j + 1)) = 0 then 51 / 10 * (9 / 10 * o) else 0) := Finset.sum_le_sum fun j hj => by
        have hj := Finset.mem_range.1 hj
        obtain ⟨⟨e1, e2⟩, -⟩ := X.passages C hj w
        have x1 := X.known hw hj false
        have x2 := X.known hw hj true
        by_cases z : closedBetween μ (S j) (S (j + 1)) = 0
        · rw [ite_eq_left z]
          rw [e1] at z
          obtain ⟨z1, z2⟩ := Nat.add_eq_zero_iff.1 z
          have a0 : A j = 0 := by simp only [A, e2, z1, z2]; simp [doorInnerCap]
          have m := max_le x1.2 x2.2
          have pay : doorInnerPay o (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true)) ≤ _ := min_le_left _ _
          rw [a0]
          rcases hc with hc | hc <;> linarith [hc j hj]
        · rw [ite_eq_right z, add_zero]
          rw [e1] at z
          obtain ⟨u1, u2⟩ := (cut j hj).2 ((par j hj).2 h) z
          simp only [A, e2]
          rcases hc with hc | hc
          exacts [(hc j hj).trans u1, (hc j hj).trans u2]
      rw [Finset.sum_add_distrib] at s
      have := key ρ fun j => ρ (j + 1)
      unfold doorCutsAnyParts
      linarith

end Tour

/-! ### The plan of the walk -/

section Plan

/-- **What the robot does from part `i` on**, with the sides `ρ` (it enters part `j` at `ρ j` and leaves it at `ρ (j + 1)`).  Where it does not decide, it crosses part `j` exactly if `Q j > 0`.  Where it decides, its link weighs at most `3/2 o`, or the other link at least `3/2 o`. -/
structure DoorCutsAnySides (N : ℕ) (p q : ℕ → V) (Q : ℕ → ℝ) (o : ℝ) (I : ℕ → Bool) (w : Sym2 V → ℝ) (i : ℕ) (ρ : ℕ → Bool) : Prop where
  no : ∀ j, i ≤ j → j < N → I j = false → (ρ j = ρ (j + 1) ↔ ¬ 0 < Q j)
  yes : ∀ j, i ≤ j → j < N → I j = true → w (doorInnerRung p q j (ρ (j + 1))) ≤ 3 / 2 * o ∨ 3 / 2 * o ≤ w (doorInnerRung p q j !ρ (j + 1))

/-- The price of the walk with the sides `ρ` from part `i` on. -/
noncomputable def doorCutsAnyTail (N : ℕ) (p q : ℕ → V) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (i : ℕ) (ρ : ℕ → Bool) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i (N + 1), doorInnerMode F R ρ (fun j => ρ (j + 1)) j w + ∑ j ∈ Finset.Ico i N, w (doorInnerRung p q j (ρ (j + 1)))

omit [DecidableEq V] in
/-- The price from part `i` on, step by step. -/
theorem doorCutsAny_tail_step {i : ℕ} (hi' : i < N) (b : Bool) (ρ : ℕ → Bool) (w : Sym2 V → ℝ) :
    doorCutsAnyTail N p q F R i (fun j => if j = i then b else ρ j) w = (if b = ρ (i + 1) then R i w else F i w) + w (doorInnerRung p q i (ρ (i + 1))) + doorCutsAnyTail N p q F R (i + 1) ρ w := by
  unfold doorCutsAnyTail
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < N + 1), Finset.sum_eq_sum_Ico_succ_bot hi']
  have a : ∀ j, i + 1 ≤ j → (if j = i then b else ρ j) = ρ j := fun j hj => ite_eq_right (by omega)
  have s1 : ∑ j ∈ Finset.Ico (i + 1) (N + 1), doorInnerMode F R (fun j => if j = i then b else ρ j) (fun j => if j + 1 = i then b else ρ (j + 1)) j w = ∑ j ∈ Finset.Ico (i + 1) (N + 1), doorInnerMode F R ρ (fun j => ρ (j + 1)) j w :=
    Finset.sum_congr rfl fun j hj => by have := (Finset.mem_Ico.1 hj).1; simp only [doorInnerMode, a j this, a (j + 1) (by omega)]
  have s2 : ∑ j ∈ Finset.Ico (i + 1) N, w (doorInnerRung p q j (if j + 1 = i then b else ρ (j + 1))) = ∑ j ∈ Finset.Ico (i + 1) N, w (doorInnerRung p q j (ρ (j + 1))) :=
    Finset.sum_congr rfl fun j hj => by rw [a (j + 1) (by have := (Finset.mem_Ico.1 hj).1; omega)]
  rw [s1, s2]
  simp only [doorInnerMode, ite_true, a (i + 1) le_rfl]
  ring

/-- **The walk from part `i` on.** -/
theorem DoorCutsAnyRow.tail (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) (I : ℕ → Bool) : ∀ n i, i + n = N → ∀ b, ∃ C : (Sym2 V → ℝ) → ℝ,
    (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) b) (p N) (doorInnerTail N S i) C) ∧
      ∀ w, ∃ ρ : ℕ → Bool, ρ i = b ∧ DoorCutsAnySides N p q Q o I w i ρ ∧ C w = doorCutsAnyTail N p q F R i ρ w
  | 0, i, hi', b => by
    obtain rfl : i = N := hi'
    refine ⟨R i, fun B hB => ?_, fun w => ⟨fun _ => b, rfl, ⟨fun j h1 h2 => by omega, fun j h1 h2 => by omega⟩, by simp [doorCutsAnyTail, doorInnerMode]⟩⟩
    have h := (X.part i le_rfl).costs.go ((growth_sub le_rfl S).trans hB) b b
    rw [doorInner_tail_last]
    rw [← X.frame.last, doorInner_port_self] at *
    exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp
  | n + 1, i, hi', b => by
    have hi'' : i < N := by omega
    choose C c1 c2 using X.tail I n (i + 1) (by omega)
    have go : ∀ B, growthNodes N S ⊆ B → ∀ b', GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) b) (p N) (doorInnerTail N S i) fun w => (if b = b' then R i w else F i w) + w (doorInnerRung p q i b') + C b' w := fun B hB b' => by
      have h := (X.part i hi''.le).costs.go ((growth_sub hi''.le S).trans hB) b b'
      have L : BranchLink G B (doorInnerPort (p i) (q i) b') (doorInnerPort (p (i + 1)) (q (i + 1)) b') := ⟨X.pair i hi'' b', hB (growth_sub hi''.le S ((X.part i hi''.le).costs.port b')), hB (growth_sub hi'' S ((X.part (i + 1) hi'').costs.port b'))⟩
      exact oneSidedNest_then (oneSidedNest_then h (oneSidedNest_cross L) (U := S i) (C := fun w => (if b = b' then R i w else F i w) + w (doorInnerRung p q i b')) (fun _ h => Or.inl h) fun _ _ => le_rfl) (c1 b' B hB) (fun _ h => doorInner_tail_step h) fun w _ => le_rfl
    have old : ∀ {w ρ}, DoorCutsAnySides N p q Q o I w (i + 1) ρ → ((I i = false → (b = ρ (i + 1) ↔ ¬ 0 < Q i)) ∧ (I i = true → w (doorInnerRung p q i (ρ (i + 1))) ≤ 3 / 2 * o ∨ 3 / 2 * o ≤ w (doorInnerRung p q i !ρ (i + 1)))) →
        DoorCutsAnySides N p q Q o I w i fun j => if j = i then b else ρ j := fun {w ρ} h h' => by
      refine ⟨fun j h1 h2 hI => ?_, fun j h1 h2 hI => ?_⟩ <;> rcases h1.eq_or_lt with rfl | h1
      · simp only [ite_true, Nat.succ_ne_self, ite_false]; exact h'.1 hI
      · simp only [show j ≠ i by omega, show j + 1 ≠ i by omega, ite_false]; exact h.no j h1 h2 hI
      · simp only [Nat.succ_ne_self, ite_false]; exact h'.2 hI
      · simp only [show j + 1 ≠ i by omega, ite_false]; exact h.yes j h1 h2 hI
    cases hI : I i
    · refine ⟨_, fun B hB => go B hB (b ^^ decide (0 < Q i)), fun w => ?_⟩
      obtain ⟨ρ, r1, r2, r3⟩ := c2 (b ^^ decide (0 < Q i)) w
      refine ⟨fun j => if j = i then b else ρ j, ite_eq_left rfl, old r2 ⟨fun _ => ?_, fun h => by rw [hI] at h; cases h⟩, ?_⟩
      · rw [r1]; by_cases h : 0 < Q i <;> cases b <;> simp [h]
      · rw [doorCutsAny_tail_step hi'', r3, r1]
    · refine ⟨fun w => if w (doorInnerRung p q i b) ≤ 3 / 2 * o then (if b = b then R i w else F i w) + w (doorInnerRung p q i b) + C b w else (if b = !b then R i w else F i w) + w (doorInnerRung p q i !b) + C (!b) w, fun B hB => ?_, fun w => ?_⟩
      · refine growth_look (hB (growth_sub hi''.le S ((X.part i hi''.le).costs.port b))) fun ν => ?_
        have at_ : ∀ w : Sym2 V → ℝ, (∀ e, doorInnerPort (p i) (q i) b ∈ e → w e = ν e) → w (doorInnerRung p q i b) = ν (doorInnerRung p q i b) := fun w h => h _ (Sym2.mem_mk_left _ _)
        by_cases h : ν (doorInnerRung p q i b) ≤ 3 / 2 * o
        · exact (go B hB b).mono (fun _ h => h.1) subset_rfl fun w hw => by simp only [at_ w hw.2, ite_eq_left h]; exact le_rfl
        · exact (go B hB !b).mono (fun _ h => h.1) subset_rfl fun w hw => by simp only [at_ w hw.2, ite_eq_right h]; exact le_rfl
      · by_cases h : w (doorInnerRung p q i b) ≤ 3 / 2 * o
        · obtain ⟨ρ, r1, r2, r3⟩ := c2 b w
          refine ⟨fun j => if j = i then b else ρ j, ite_eq_left rfl, old r2 ⟨fun h => (by rw [hI] at h; cases h), fun _ => Or.inl (by rw [r1]; exact h)⟩, ?_⟩
          rw [doorCutsAny_tail_step hi'']; beta_reduce; rw [r3, r1, ite_eq_left h]
        · obtain ⟨ρ, r1, r2, r3⟩ := c2 (!b) w
          refine ⟨fun j => if j = i then b else ρ j, ite_eq_left rfl, old r2 ⟨fun h => (by rw [hI] at h; cases h), fun _ => Or.inr (by rw [r1, Bool.not_not]; exact (not_le.1 h).le)⟩, ?_⟩
          rw [doorCutsAny_tail_step hi'']; beta_reduce; rw [r3, r1, ite_eq_right h]

/-- **The walk from the first node**: it leaves by the cheaper link, which it sees. -/
theorem DoorCutsAnyRow.walk (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) (I : ℕ → Bool) : ∃ C : (Sym2 V → ℝ) → ℝ,
    (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) C) ∧
      ∀ w, ∃ ρ : ℕ → Bool, w (doorInnerRung p q 0 (ρ 1)) ≤ w (doorInnerRung p q 0 !ρ 1) ∧ DoorCutsAnySides N p q Q o I w 1 ρ ∧ C w = doorCutsAnyTail N p q F R 0 ρ w := by
  have N0 : 0 < N := X.frame.some
  choose C c1 c2 using X.tail I (N - 1) 1 (by omega)
  have e0 : ∀ b, doorInnerPort (p 0) (q 0) b = p 0 := fun b => by rw [← X.frame.first, doorInner_port_self]
  have go : ∀ B, growthNodes N S ⊆ B → ∀ b', GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) fun w => R 0 w + w (doorInnerRung p q 0 b') + C b' w := fun B hB b' => by
    have h := (X.part 0 N0.le).costs.go ((growth_sub N0.le S).trans hB) b' b'
    have L : BranchLink G B (doorInnerPort (p 0) (q 0) b') (doorInnerPort (p 1) (q 1) b') := ⟨X.pair 0 N0 b', hB (growth_sub N0.le S ((X.part 0 N0.le).costs.port b')), hB (growth_sub N0 S ((X.part 1 N0).costs.port b'))⟩
    have := oneSidedNest_then (oneSidedNest_then h (oneSidedNest_cross L) (U := S 0) (C := fun w => R 0 w + w (doorInnerRung p q 0 b')) (fun _ h => Or.inl h) fun _ _ => by simp [doorInnerRung]) (c1 b' B hB) (U := growthNodes N S) (C := fun w => R 0 w + w (doorInnerRung p q 0 b') + C b' w)
      (fun _ h => doorInner_tail_step (by rwa [doorInner_tail_zero])) fun w _ => le_rfl
    rwa [e0] at this
  refine ⟨fun w => if w (doorInnerRung p q 0 false) ≤ w (doorInnerRung p q 0 true) then R 0 w + w (doorInnerRung p q 0 false) + C false w else R 0 w + w (doorInnerRung p q 0 true) + C true w, fun B hB => ?_, fun w => ?_⟩
  · refine growth_look (hB (growth_sub N0.le S (X.part 0 N0.le).costs.memp)) fun ν => ?_
    have at_ : ∀ w : Sym2 V → ℝ, (∀ e, p 0 ∈ e → w e = ν e) → ∀ b, w (doorInnerRung p q 0 b) = ν (doorInnerRung p q 0 b) := fun w h b => h _ (Sym2.mem_iff.2 (Or.inl (e0 b).symm))
    by_cases h : ν (doorInnerRung p q 0 false) ≤ ν (doorInnerRung p q 0 true)
    · exact (go B hB false).mono (fun _ h => h.1) subset_rfl fun w hw => by simp only [at_ w hw.2, ite_eq_left h]; exact le_rfl
    · exact (go B hB true).mono (fun _ h => h.1) subset_rfl fun w hw => by simp only [at_ w hw.2, ite_eq_right h]; exact le_rfl
  · have fin : ∀ b, w (doorInnerRung p q 0 b) ≤ w (doorInnerRung p q 0 !b) → ∃ ρ : ℕ → Bool, w (doorInnerRung p q 0 (ρ 1)) ≤ w (doorInnerRung p q 0 !ρ 1) ∧ DoorCutsAnySides N p q Q o I w 1 ρ ∧ R 0 w + w (doorInnerRung p q 0 b) + C b w = doorCutsAnyTail N p q F R 0 ρ w := fun b h => by
      obtain ⟨ρ, r1, r2, r3⟩ := c2 b w
      refine ⟨fun j => if j = 0 then b else ρ j, by simpa [r1] using h, ⟨fun j h1 h2 hI => ?_, fun j h1 h2 hI => ?_⟩, ?_⟩
      · simp only [show j ≠ 0 by omega, Nat.succ_ne_zero, ite_false]; exact r2.no j h1 h2 hI
      · simp only [Nat.succ_ne_zero, ite_false]; exact r2.yes j h1 h2 hI
      · rw [doorCutsAny_tail_step N0, r3, zero_add, r1, ite_eq_left rfl]
    by_cases h : w (doorInnerRung p q 0 false) ≤ w (doorInnerRung p q 0 true)
    · simp only [ite_eq_left h]; exact fin false h
    · simp only [ite_eq_right h]; exact fin true (not_le.1 h).le

end Plan
/-! ### Walks and round trips of a row, with their prices -/

section Prices

/-- **A walk of the row from `a` to `b` with its price `C`**: `g₀` is the gain of the parts, `m` the new gain, `K` what the caps of the parts leave, `n` the number of cuts.  Against a closed tour it gains `11/10 n o` more, which is the number `Q` of the row. -/
structure DoorCutsAnyHalf (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (A : Finset V) (a b : V) (g₀ K n m o : ℝ) (C : (Sym2 V → ℝ) → ℝ) : Prop where
  plan : ∀ B, A ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) a b A C
  cap : ∀ w, GrowthOk G A lo hi w → C w ≤ K + 3 * (n * o)
  odd : ∀ w, GrowthOk G A lo hi w → ∀ μ, ClosedUse G A a b μ → Odd (closedDeg A μ a) → C w + (g₀ + m) ≤ 2 * closedCost A μ w
  even : ∀ w, GrowthOk G A lo hi w → ∀ μ, ClosedUse G A a b μ → Even (closedDeg A μ a) → ∃ z ≤ 23 / 5 * o, (ClosedJoin A a b μ → z ≤ 0) ∧ C w + (g₀ + m) + 11 / 10 * (n * o) ≤ 2 * closedCost A μ w + z

omit [DecidableEq V] in
/-- A smaller gain. -/
theorem DoorCutsAnyHalf.less {A : Finset V} {a b : V} {g₀ K n m m' o : ℝ} {C : (Sym2 V → ℝ) → ℝ} (h : DoorCutsAnyHalf G lo hi A a b g₀ K n m o C) (le : m' ≤ m) : DoorCutsAnyHalf G lo hi A a b g₀ K n m' o C :=
  ⟨h.plan, h.cap, fun w hw μ U e => by linarith [h.odd w hw μ U e], fun w hw μ U e => by
    obtain ⟨z, z1, z2, z3⟩ := h.even w hw μ U e
    exact ⟨z, z1, z2, by linarith⟩⟩

omit [DecidableEq V] in
/-- Only the inner parts count. -/
theorem doorCutsAny_aim {n : ℕ} (h : Q 0 = 0 ∧ Q (n + 1) = 0) (ρ : ℕ → Bool) : doorInnerAim (n + 1) Q ρ (fun j => ρ (j + 1)) = ∑ k ∈ Finset.range n, if ρ (k + 1) = ρ (k + 2) then 0 else Q (k + 1) := by
  unfold doorInnerAim
  rw [Finset.sum_range_succ, Finset.sum_range_succ', h.1, h.2]
  simp

/-- What the parts pay is in their caps, and the numbers `Q` are left. -/
theorem DoorCutsAnyRow.parts_cap (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) {w : Sym2 V → ℝ} (hw : GrowthOk G (growthNodes N S) lo hi w) (l r : ℕ → Bool) :
    ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ ∑ i ∈ Finset.range (N + 1), (100000000000 * g i - |Q i|) := Finset.sum_le_sum fun i hi' => by
  have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
  have P := X.part i hi'
  unfold doorInnerMode
  split_ifs
  exacts [by linarith [P.tour w (port_row_sub hi' hw)], by linarith [P.walk w (port_row_sub hi' hw)]]

/-- **The walk of a row.** -/
theorem DoorCutsAnyRow.half (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) : ∃ m C,
    DoorCutsAnyHalf G lo hi (growthNodes N S) (p 0) (p N) (∑ i ∈ Finset.range (N + 1), g i) (∑ i ∈ Finset.range (N + 1), (100000000000 * g i - |Q i|)) N m o C ∧
      m ≤ 3 / 100 * (N * o) ∧ 200 * (N * o) ≤ ∑ i ∈ Finset.range (N + 1), |Q i| + 100000000000 * m := by
  have o0 := X.pos
  obtain ⟨I, u, W, ch, big⟩ := doorCutsAny_choice (a := fun j => |Q j| / o) (fun j => div_nonneg (abs_nonneg _) o0.le) (N - 1)
  obtain ⟨C, c1, c2⟩ := X.walk I
  have l2 := X.long
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel] at ch big
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have cast : ((n + 1 : ℕ) : ℝ) * o = n * o + o := by push_cast; ring
  have no : o ≤ n * o := le_mul_of_one_le_left o0.le n1
  have W0 : 0 ≤ W := by rw [ch.count]; exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  have Wo : W * o * 1000000 ≤ n * o := by have := mul_le_mul_of_nonneg_right ch.few o0.le; linarith
  have Wo0 : 0 ≤ W * o := mul_nonneg W0 o0.le
  have back : ∀ k, |Q k| / o * o = |Q k| := fun k => div_mul_cancel₀ _ o0.ne'
  have small : ∑ k ∈ Finset.range n, (if I (k + 1) = true then |Q (k + 1)| else 0) ≤ 20000 * (W * o) := by
    have := mul_le_mul_of_nonneg_right ch.small o0.le
    rw [Finset.sum_mul] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (this.trans (le_of_eq (by ring)))
    split_ifs
    exacts [(back _).symm, (zero_mul _).symm]
  have big : 400 * (n * o) ≤ ∑ i ∈ Finset.range (n + 1 + 1), |Q i| + 5000000000 * (W * o) + 400000000 * o := by
    have := mul_le_mul_of_nonneg_right big o0.le
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_congr rfl fun k _ => back (k + 1)] at this
    rw [Finset.sum_range_succ, Finset.sum_range_succ', X.ends.1, X.ends.2, abs_zero, add_zero, add_zero]
    linarith
  have price : ∀ ρ w, doorCutsAnyTail (n + 1) p q F R 0 ρ w = doorCutsAnyParts (n + 1) F R ρ w + ∑ j ∈ Finset.range (n + 1), w (doorInnerRung p q j (ρ (j + 1))) := fun ρ w => by
    unfold doorCutsAnyTail doorCutsAnyParts; rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  refine ⟨(1 + W) / 20 * o - ((n + 1 : ℕ) : ℝ) * o / 1000000000, C, ⟨c1, fun w hw => ?_, fun w hw μ U h => ?_, fun w hw μ U h => ?_⟩, by rw [cast]; linarith, by rw [cast]; linarith⟩
  · obtain ⟨ρ, -, -, r3⟩ := c2 w
    rw [r3, price]
    have a := X.parts_cap hw ρ fun j => ρ (j + 1)
    have b : ∑ j ∈ Finset.range (n + 1), w (doorInnerRung p q j (ρ (j + 1))) ≤ ∑ _j ∈ Finset.range (n + 1), 3 * o := Finset.sum_le_sum fun j hj => by linarith [(X.known hw (Finset.mem_range.1 hj) (ρ (j + 1))).2]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b
    unfold doorCutsAnyParts
    linarith
  · obtain ⟨ρ, r1, r2, r3⟩ := c2 w
    rw [r3, price]
    have a := (X.offline hw U).1 h ρ
    have b := doorCutsAny_walks (n := n) (ρ := ρ) (σ := doorCutsAnySide p q μ) (I := I) (y := fun j b => w (doorInnerRung p q j b)) (Q := Q) (u := fun j => u j * o) o0 (fun j hj b => X.known hw (Nat.lt_succ_of_le hj) b) (by simp only [ch.first, zero_mul]) r1
      (fun k hk => by have := (ch.step k hk).scale o0; rwa [back] at this) (fun k hk => r2.no (k + 1) (by omega) (by omega)) fun k hk => r2.yes (k + 1) (by omega) (by omega)
    simp only [ch.last, zero_mul, ite_self, ← ch.count, Finset.sum_sub_distrib] at b
    rw [doorCutsAny_aim X.ends, doorCutsAny_aim X.ends] at a
    rw [cast]
    push_cast at a
    linarith
  · obtain ⟨ρ, r1, r2, r3⟩ := c2 w
    rw [r3, price]
    obtain ⟨z, z1, z2, z3⟩ := (X.offline hw U).2 h
    refine ⟨z, z1, z2, ?_⟩
    have a := z3 ρ (fun j => w (doorInnerRung p q j (ρ (j + 1))) + 6 / 5 * o) (Or.inl fun j _ => by
      cases ρ (j + 1)
      exacts [by linarith [le_max_left (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true))], by linarith [le_max_right (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true))]])
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, doorCutsAny_aim X.ends, doorCutsAny_aim X.ends] at a
    have b : ∑ k ∈ Finset.range n, (if doorCutsAnySide p q μ (k + 1) = doorCutsAnySide p q μ (k + 2) then 0 else Q (k + 1)) ≤ ∑ k ∈ Finset.range n, ((if ρ (k + 1) = ρ (k + 2) then 0 else Q (k + 1)) + if I (k + 1) = true then |Q (k + 1)| else 0) :=
      Finset.sum_le_sum fun k hk => by
        have hk := Finset.mem_range.1 hk
        have q1 := le_abs_self (Q (k + 1))
        have q2 := neg_abs_le (Q (k + 1))
        have q3 := abs_nonneg (Q (k + 1))
        cases hI : I (k + 1) <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero]
        · have t := r2.no (k + 1) (by omega) (by omega) hI
          rcases lt_or_ge 0 (Q (k + 1)) with q0 | q0
          · rw [ite_eq_right fun e => (t.1 e) q0]; split_ifs <;> linarith
          · rw [ite_eq_left (t.2 (not_lt.2 q0))]; split_ifs <;> linarith
        · split_ifs <;> linarith
    rw [Finset.sum_add_distrib] at b
    rw [cast]
    push_cast at a
    linarith

/-- The best sides: across part `j` exactly if `Q j > 0`. -/
noncomputable def doorCutsAnyBest (Q : ℕ → ℝ) : ℕ → Bool
  | 0 => false
  | j + 1 => open Classical in doorCutsAnyBest Q j ^^ decide (0 < Q j)

/-- The best sides cross exactly the parts with `Q j > 0`. -/
theorem doorCutsAny_best (Q : ℕ → ℝ) (j : ℕ) : doorCutsAnyBest Q j = doorCutsAnyBest Q (j + 1) ↔ ¬ 0 < Q j := by
  rw [doorCutsAnyBest]
  by_cases h : 0 < Q j <;> cases doorCutsAnyBest Q j <;> simp [h]

/-- **The round trips of a row**, from both ends at one price: it crosses exactly the parts with `Q > 0`.  Against a walk offline it loses about `o` for each cut, against a closed tour it gains `9/100 o` for each cut. -/
theorem DoorCutsAnyRow.round (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) : ∃ C : (Sym2 V → ℝ) → ℝ,
    (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) C ∧ GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S) C) ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → C w ≤ ∑ i ∈ Finset.range (N + 1), (100000000000 * g i - |Q i|) + 5 * (N * o) ∧ ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → C w + ∑ i ∈ Finset.range (N + 1), g i ≤ 2 * closedCost (growthNodes N S) μ w + (1 + 1 / 1000000000) * (N * o)) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z ≤ 23 / 5 * o, (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z ≤ 0) ∧ C w + ∑ i ∈ Finset.range (N + 1), g i + 9 / 100 * (N * o) ≤ 2 * closedCost (growthNodes N S) μ w + z) := by
  have o0 := X.pos
  let ρ := doorCutsAnyBest Q
  have K : DoorInnerCuts G lo hi N p q o (fun _ => false) (fun _ => false) fun _ => false :=
    ⟨fun i _ h => (by cases h), fun i hi' _ b => X.pair i hi' b, fun i hi' a b h => X.num i hi' _ _ (doorCutsAny_port _ _ a) (doorCutsAny_port _ _ b) h⟩
  have T : ∀ c, DoorInnerSides N (fun _ => false) (fun _ => false) (fun _ => false) c ρ fun j => ρ (j + 1) := fun c i _ => ⟨fun h => (by cases h), fun _ => rfl⟩
  have price : ∀ w, doorInnerRound o N p q (fun _ => false) (fun _ => false) (fun _ => false) ρ (fun j => ρ (j + 1)) F R w = doorCutsAnyParts N F R ρ w + ∑ j ∈ Finset.range N, doorInnerPay o (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true)) := fun w => by
    unfold doorInnerRound doorCutsAnyParts doorInnerTwice; simp
  have No : (0 : ℝ) ≤ N * o := mul_nonneg (Nat.cast_nonneg _) o0.le
  refine ⟨_, fun B hB => (doorInner_plans_all K (fun i hi' => (X.part i hi').costs) hB o0 X.frame.first X.frame.last (T true) (T false)).2, fun w hw => ⟨?_, fun μ U => ?_⟩⟩
  · rw [price]
    have a := X.parts_cap hw ρ fun j => ρ (j + 1)
    have b : ∑ j ∈ Finset.range N, doorInnerPay o (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true)) ≤ ∑ _j ∈ Finset.range N, 5 * o := Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      have m := max_le (X.known hw hj false).2 (X.known hw hj true).2
      have : doorInnerPay o (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true)) ≤ _ := min_le_left _ _
      linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b
    unfold doorCutsAnyParts
    linarith
  · rw [price]
    have best : doorInnerAim N Q (doorCutsAnySide p q μ) (fun j => doorCutsAnySide p q μ (j + 1)) ≤ doorInnerAim N Q ρ fun j => ρ (j + 1) := by
      unfold doorInnerAim
      refine Finset.sum_le_sum fun i _ => ?_
      have t := doorCutsAny_best Q i
      by_cases q0 : 0 < Q i
      · rw [ite_eq_right fun e => (t.1 e) q0]; split_ifs <;> linarith
      · rw [ite_eq_left (t.2 q0)]; split_ifs <;> linarith
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have a := (X.offline hw U).1 h ρ
      have b : ∑ j ∈ Finset.range N, doorInnerPay o (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true)) ≤ ∑ j ∈ Finset.range N, (2 * w (doorInnerRung p q j (doorCutsAnySide p q μ (j + 1))) + (1 + 4 / 10000000000) * o) := Finset.sum_le_sum fun j _ => by
        have p2 : doorInnerPay o (w (doorInnerRung p q j false)) (w (doorInnerRung p q j true)) ≤ _ := min_le_right _ _
        refine p2.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl)
        cases doorCutsAnySide p q μ (j + 1)
        exacts [min_le_left _ _, min_le_right _ _]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b
      linarith
    · obtain ⟨z, z1, z2, z3⟩ := (X.offline hw U).2 h
      have a := z3 ρ _ (Or.inr fun j _ => le_rfl)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
      exact ⟨z, z1, z2, by linarith⟩

/-- **A row of parts is a part, for any number of cuts.** -/
theorem DoorCutsAnyRow.good (X : DoorCutsAnyRow G lo hi N S p q o k H' g Q F R) {H'' : ℝ} (grow : 23 / 10 * o ≤ H'') :
    ∃ g' Q' F' R', DoorCutsAnyCosts G lo hi (growthNodes N S) (p 0) (p N) H'' g' Q' F' R' := by
  have o0 := X.pos
  have N0 : 0 < N := X.frame.some
  obtain ⟨m₁, C₁, h1, u1, v1⟩ := X.half
  obtain ⟨m₂, C₂, h2, u2, v2⟩ := X.rev.half
  obtain ⟨T, t1, t2⟩ := X.round
  simp only [firstLinks_nodes_rev, Nat.sub_zero, Nat.sub_self, ← X.frame.first, ← X.frame.last] at h2
  rw [growth_sum_rev N g, growth_sum_rev N fun i => 100000000000 * g i - |Q i|] at h2
  rw [growth_sum_rev N fun i => |Q i|] at v2
  have h1 := h1.less (min_le_left m₁ m₂)
  have h2 := h2.less (min_le_right m₁ m₂)
  obtain ⟨m, hm⟩ : ∃ m, m = min m₁ m₂ := ⟨_, rfl⟩
  rw [← hm] at h1 h2
  have u : m ≤ 3 / 100 * (N * o) := by rw [hm]; exact (min_le_left _ _).trans u1
  have v : 200 * (N * o) ≤ ∑ i ∈ Finset.range (N + 1), |Q i| + 100000000000 * m := by rcases min_choice m₁ m₂ with e | e <;> rw [hm, e] <;> assumption
  have No : 0 < (N : ℝ) * o := mul_pos (by exact_mod_cast N0) o0
  have sums : ∑ i ∈ Finset.range (N + 1), (100000000000 * g i - |Q i|) = 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have nums : 0 ≤ ∑ i ∈ Finset.range (N + 1), (100000000000 * g i - |Q i|) := Finset.sum_nonneg fun i hi' => by linarith [(X.part i (by have := Finset.mem_range.1 hi'; omega)).num]
  have memp := growth_sub (Nat.zero_le N) S (X.part 0 (Nat.zero_le _)).costs.memp
  have memq := growth_sub le_rfl S (X.part N le_rfl).costs.memp
  have aQ : |11 / 10 * (N * o)| = 11 / 10 * (N * o) := abs_of_pos (by linarith)
  have back : ∀ {w μ}, GrowthOk G (growthNodes N S) lo hi w → ClosedUse G (growthNodes N S) (p 0) (p N) μ → (Odd (closedDeg (growthNodes N S) μ (p 0)) → C₂ w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w) ∧
      (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z ≤ 23 / 5 * o, (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z ≤ 0) ∧ C₂ w + (∑ i ∈ Finset.range (N + 1), g i + m) + 11 / 10 * (N * o) ≤ 2 * closedCost (growthNodes N S) μ w + z) := fun {w μ} hw U => by
    have pp := oneSidedNest_ports U memp memq
    refine ⟨fun h => h2.odd w hw μ (oneSidedNest_use_swap U) (Nat.not_even_iff_odd.1 fun e => Nat.not_even_iff_odd.2 h (pp.2 e)), fun h => ?_⟩
    obtain ⟨z, z1, z2, z3⟩ := h2.even w hw μ (oneSidedNest_use_swap U) (pp.1 h)
    exact ⟨z, z1, fun J => z2 (oneSidedNest_join_swap J memp), z3⟩
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + m, 11 / 10 * (N * o), fun w => max (C₁ w) (C₂ w), T, ⟨memp, memq, by linarith, fun B hB => (h1.plan B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (h2.plan B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
    fun B hB => (t1 B hB).1, fun B hB => (t1 B hB).2, fun w hw μ U h => ⟨?_, ?_⟩, fun w hw μ U h J => ⟨?_, ?_⟩, fun w hw μ U h => ⟨?_, ?_⟩, fun w hw => ?_, fun w hw => ?_⟩, by rw [aQ]; linarith, fun w hw => ?_, fun w hw => ?_⟩
  · rcases max_choice (C₁ w) (C₂ w) with e | e <;> rw [e]
    exacts [h1.odd w hw μ U h, (back hw U).1 h]
  · linarith [((t2 w hw).2 μ U).1 h]
  · obtain ⟨z, -, z2, z3⟩ := h1.even w hw μ U h
    obtain ⟨y, -, y2, y3⟩ := (back hw U).2 h
    rcases max_choice (C₁ w) (C₂ w) with e | e <;> rw [e] <;> linarith [z2 J, y2 J]
  · obtain ⟨z, -, z2, z3⟩ := ((t2 w hw).2 μ U).2 h
    linarith [z2 J]
  · obtain ⟨z, z1, -, z3⟩ := h1.even w hw μ U h
    obtain ⟨y, y1, -, y3⟩ := (back hw U).2 h
    rcases max_choice (C₁ w) (C₂ w) with e | e <;> rw [e] <;> linarith
  · obtain ⟨z, z1, -, z3⟩ := ((t2 w hw).2 μ U).2 h
    linarith
  · exact max_le (by linarith [h1.cap w hw]) (by linarith [h2.cap w hw])
  · linarith [(t2 w hw).1]
  · rw [aQ]; have := max_le (h1.cap w hw) (h2.cap w hw); linarith
  · rw [aQ]; linarith [(t2 w hw).1]

end Prices

end Rows

/-! ## Rails, and nested rows -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Rails**: the cuts `0, …, M` with `M ≥ 1`, the first and the last one full (both links at the end node), and pairs between them. -/
structure DoorCutsAnyRails (M : ℕ) (k : ℕ → MissKind) : Prop where
  more : 1 ≤ M
  first : k 0 = .full
  last : k M = .full
  inner : ∀ i, 0 < i → i < M → k i = .pair

/-- A part for the stronger invariant with some numbers; a part with one port has `Q = 0`. -/
def DoorCutsAnyGood (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H : ℝ) : Prop := ∃ g Q F R, DoorCutsAnyCosts G lo hi S p q H g Q F R ∧ (p = q → Q = 0)

/-- The same part with its ports in the other order. -/
theorem DoorCutsAnyGood.flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorCutsAnyGood G lo hi S p q H) : DoorCutsAnyGood G lo hi S q p H := by
  obtain ⟨g, Q, F, R, h, e⟩ := h
  exact ⟨g, Q, F, R, h.flip, fun h => e h.symm⟩

omit [DecidableEq V] in
/-- A part for the stronger invariant is a part for `DoorInnerCosts`. -/
theorem DoorCutsAnyGood.inner {S : Finset V} {p q : V} {H : ℝ} (h : DoorCutsAnyGood G lo hi S p q H) : DoorInnerGood G lo hi S p q H := by
  obtain ⟨g, Q, F, R, h, e⟩ := h
  exact ⟨g, Q, F, R, h.costs, e⟩

omit [DecidableEq V] in
/-- A single node. -/
theorem doorCutsAny_node (v : V) {H : ℝ} (h0 : 0 ≤ H) : DoorCutsAnyGood G lo hi {v} v v H :=
  ⟨_, _, _, _, ⟨doorInner_node v h0, by simp, fun _ _ => by simp, fun _ _ => by simp⟩, fun _ => rfl⟩

/-- **One link is a part** for the stronger invariant if its upper end is at most the next cut. -/
theorem doorCutsAny_link {a b : V} {H : ℝ} (hab : G.Adj a b) (l0 : 0 < lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * lo s(a, b)) (hH : hi s(a, b) ≤ H) : DoorCutsAnyGood G lo hi {a, b} a b H := by
  have P := doorInner_link hab l0 le_rfl h2 (le_refl (2 * fullCutsBand * lo s(a, b)))
  have small : 21 / 1000000000000 * hi s(a, b) ≤ 1 / 10000000000 * lo s(a, b) := by unfold fullCutsBand at h2; linarith
  have h0 := l0.trans_le h
  have num : ∀ {w}, GrowthOk G {a, b} lo hi w → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ hi s(a, b) := fun hw => hw a b ⟨hab, P.memp, P.memq⟩
  have aQ : |21 / 1000000000000 * hi s(a, b)| = 21 / 1000000000000 * hi s(a, b) := abs_of_pos (by linarith)
  refine ⟨21 / 1000000000000 * hi s(a, b), 21 / 1000000000000 * hi s(a, b), fun w => w s(a, b), fun w => 2 * w s(a, b), ⟨⟨P.memp, P.memq, by linarith, P.thru, P.back, P.loop, P.pool, fun w hw μ U e => ?_, fun w hw μ U e J => ?_, fun w hw μ U e => ?_, fun w hw => ?_, fun w hw => ?_⟩,
    by rw [aQ]; linarith, fun w hw => ?_, fun w hw => ?_⟩, fun e => absurd e hab.ne⟩
  · have := P.odd w hw μ U e; constructor <;> linarith
  · have := P.even w hw μ U e J; constructor <;> linarith
  · have c := doorCutsBound_cost_nonneg (w := w) U fun x hx y hy hxy => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have := num hw
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy.ne
      · linarith
      · rw [Sym2.eq_swap]; linarith
      · exact absurd rfl hxy.ne
    have := num hw
    constructor <;> linarith
  · have := num hw; linarith
  · have := num hw; linarith
  · rw [aQ]; have := num hw; linarith
  · rw [aQ]; have := num hw; linarith

/-- **A layout with rails.** -/
theorem doorCutsAny_layout {Ord : ℕ → (ℕ → MissKind) → Prop} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (rails : DoorCutsAnyRails (N - 1) k) (grow : 23 / 10 * o ≤ H')
    (h : ∀ i ≤ N, DoorCutsAnyGood G lo hi (S i) (p i) (q i) (9 / 10 * o)) : DoorCutsAnyGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  have E := X.frame
  have long : 2 ≤ N := by have := rails.more; omega
  have o0 := E.pos 0 E.some
  have E9 : MissFrame G lo N S p q (fun _ => 9 / 10 * o) (fun _ => 9 / 10 * o) k H' :=
    ⟨E.some, E.first, E.last, fun _ _ => by linarith, E.cut, fun i hi' x y hx hy a => (by linarith : 9 / 10 * o ≤ o).trans (E.low i hi' x y hx hy a), E.apart, E.only, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => by linarith⟩
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have h' : ∀ i ≤ N, DoorCutsAnyGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (9 / 10 * o) := fun i hi' => by
    cases f i
    exacts [h i hi', (h i hi').flip]
  choose! g Q F R P PQ using h'
  have E' := doorInner_frame E9 f
  have po := fun i a => doorCutsAny_port (p i) (q i) a
  have two : ∀ i, 0 < i → i < N → doorInnerPort (p i) (q i) (f i) ≠ doorInnerPort (p i) (q i) !f i := fun i i0 i1 e => X.two i i0 i1 (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm])
  have old : ∀ {i x}, (x = doorInnerPort (p i) (q i) (f i) ∨ x = doorInnerPort (p i) (q i) !f i) → (x = p i ∨ x = q i) := fun {i x} hx => hx.elim (fun e => e ▸ po i _) fun e => e ▸ po i _
  have kinds : ∀ i < N, k i = .pair ∨ (k i = .full ∧ (p i = q i ∨ p (i + 1) = q (i + 1))) := fun i hi' => by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact Or.inr ⟨rails.first, Or.inl E.first⟩
    · by_cases l : i < N - 1
      · exact Or.inl (rails.inner i i0 l)
      · obtain rfl : i = N - 1 := by omega
        exact Or.inr ⟨rails.last, Or.inr (by rw [show N - 1 + 1 = N by omega]; exact E.last)⟩
  have Y : DoorCutsAnyRow G lo hi N S (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) o k H' g Q F R := by
    refine ⟨long, o0, E', two, fun i hi' b => ?_, fun i hi' x y hx hy a => ?_, fun i hi' x y hx hy a => ⟨E.low i hi' x y (old hx) (old hy) a, X.high i hi' x y (old hx) (old hy) a⟩, P, ⟨PQ 0 (Nat.zero_le _) E'.first, PQ N le_rfl E'.last⟩⟩
    · simp only [doorInner_port_xor]
      rcases kinds i hi' with e | ⟨e, -⟩
      · exact (hf i hi' e b b).2 rfl
      · have c := E.cut i hi'
        rw [e] at c
        exact c _ _ (po _ _) (po _ _)
    · obtain ⟨b, hb⟩ := doorInner_port_of hx
      obtain ⟨c, hc⟩ := doorInner_port_of hy
      rcases kinds i hi' with e | ⟨-, e | e⟩
      · rw [hb, hc, doorInner_port_xor, doorInner_port_xor] at a
        obtain rfl := (hf i hi' e b c).1 a
        exact ⟨b, hb, hc⟩
      · refine ⟨c, ?_, hc⟩
        rw [hb, doorInner_port_xor, doorInner_port_xor, e, doorInner_port_self, doorInner_port_self]
      · refine ⟨b, hb, ?_⟩
        rw [hc, doorInner_port_xor, doorInner_port_xor, e, doorInner_port_self, doorInner_port_self]
  obtain ⟨g', Q', F', R', Z⟩ := Y.good grow
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  have ne : p 0 ≠ p N := fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).costs.memp) (e ▸ (eN ▸ (P N le_rfl).costs.memp))
  simp only [e0, eN] at Z
  exact ⟨g', Q', F', R', Z, fun e => absurd e ne⟩

/-- **Nested rows of rails of any lengths**: single nodes, single links with an interval of factor at most `2 (1 + 10^-10)`, and rows with rails, with **no bound on the number of cuts**.  The parts of a row have the bound `9/10 o`, and the next cut is at least `23/10 o`. -/
inductive DoorCutsAnyNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorCutsAnyNest G lo hi {v} v v H
  | link {a b : V} {H : ℝ} (hab : G.Adj a b) (l0 : 0 < lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * lo s(a, b)) (hH : hi s(a, b) ≤ H) : DoorCutsAnyNest G lo hi {a, b} a b H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorCutsAnyNest G lo hi S p q H) : DoorCutsAnyNest G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout DoorCutsAnyRails G lo hi N S p q H o k H') (grow : 23 / 10 * o ≤ H') (h : ∀ i, i ≤ N → DoorCutsAnyNest G lo hi (S i) (p i) (q i) (9 / 10 * o)) :
      DoorCutsAnyNest G lo hi (growthNodes N S) (p 0) (p N) H'

variable {S : Finset V} {p q : V} {H : ℝ}

/-- **Nested rails of any lengths and any depth are parts.** -/
theorem doorCutsAny_nest (h : DoorCutsAnyNest G lo hi S p q H) : DoorCutsAnyGood G lo hi S p q H := by
  induction h with
  | node v hH => exact doorCutsAny_node v hH
  | link hab l0 h h2 hH => exact doorCutsAny_link hab l0 h h2 hH
  | flip _ ih => exact ih.flip
  | row X grow _ ih => exact doorCutsAny_layout X X.order grow ih

/-- **Rows with any cuts over nested rails**: from some level on the rows may have cuts of all kinds, from two cuts on, with the condition `DoorCutsBoundLong` of the earlier files.  The rails below them have any number of cuts. -/
inductive DoorCutsAnyOver (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | rails {S : Finset V} {p q : V} {H : ℝ} (h : DoorCutsAnyNest G lo hi S p q H) : DoorCutsAnyOver G lo hi S p q H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorCutsAnyOver G lo hi S p q H) : DoorCutsAnyOver G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (two : 2 ≤ N) (long : DoorCutsBoundLong N o H') (h : ∀ i, i ≤ N → DoorCutsAnyOver G lo hi (S i) (p i) (q i) (H i)) :
      DoorCutsAnyOver G lo hi (growthNodes N S) (p 0) (p N) H'

/-- **Rows with any cuts over nested rails are parts** for `DoorInnerCosts`. -/
theorem doorCutsAny_over (h : DoorCutsAnyOver G lo hi S p q H) : DoorInnerGood G lo hi S p q H := by
  induction h with
  | rails h => exact (doorCutsAny_nest h).inner
  | flip _ ih => exact ih.flip
  | row X two long _ ih => exact doorEndPort_layout_any X long.1 two long.2 ih

/-- The ports are in the part. -/
theorem DoorCutsAnyNest.mem (h : DoorCutsAnyNest G lo hi S p q H) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, P, -⟩ := doorCutsAny_nest h
  exact ⟨P.costs.memp, P.costs.memq⟩

/-- A copy of such rows inside another graph. -/
theorem DoorCutsAnyNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorCutsAnyNest G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsAnyNest G' lo' hi' (S.map f) (f p) (f q) H := by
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
    exact DoorCutsAnyNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ grow
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

/-! ## Instances of any length and depth -/

section Boxes

variable {M : ℕ} {o H : ℝ} {X : GrowthBox}

/-- **Trees of boxes**: one link, or a row of `M` boxes between two nodes with rails, `M ≥ 1` without an upper bound.  The number is the bound of the box: the cuts of the row around it weigh at least `10/9` of it. -/
inductive DoorCutsAnyTree : ℝ → GrowthBox → Prop
  | flip {H : ℝ} {X : GrowthBox} (h : DoorCutsAnyTree H X) : DoorCutsAnyTree H (oneSidedFlip X)
  | link {X : Fin 0 → GrowthBox} {o H : ℝ} (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny 0 κ) (hH : 2 * (c s(firstDoor X false 0, firstDoor X false 1) * o) ≤ H) : DoorCutsAnyTree H (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o H : ℝ} (h0 : 0 < o) (h : ∀ j, DoorCutsAnyTree (9 / 10 * o) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorCutsAnyRails M κ) (grow : 23 / 10 * o ≤ H) :
      DoorCutsAnyTree H (missBox X o c κ)

/-- These trees are trees of `EstimatesDoorPairs`, also for a greater bound. -/
theorem DoorCutsAnyTree.pairs (h : DoorCutsAnyTree H X) : ∀ {H₁}, H ≤ H₁ → DoorPairsTree DoorManyCutsAny H₁ X := by
  induction h with
  | flip _ ih => exact fun l => .flip (ih l)
  | link h0 hc hκ hH => exact fun l => .row h0 (fun j => j.elim0) hc hκ (by have := le_mul_of_one_le_left h0.le (hc s(firstDoor _ false 0, firstDoor _ false 1)).1; linarith)
  | row h0 _ hc hκ grow ih => exact fun l => .row h0 (fun j => ih j (by linarith)) hc ⟨hκ.kind, trivial⟩ (by linarith)

/-- **The nested rows of such a tree.** -/
theorem DoorCutsAnyTree.box (h : DoorCutsAnyTree H X) : @DoorCutsAnyNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) H := by
  induction h with
  | @flip H X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsAnyNest.flip ih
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
    have : @DoorCutsAnyNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (@Finset.univ (GrowthSum X) fR) (firstDoor X false 0) (firstDoor X false (0 + 1)) H := by
      rw [show @Finset.univ (GrowthSum X) fR = _ from nodes.symm.trans two]
      refine @DoorCutsAnyNest.link (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi _ _ H (doorCutsBound_adj K.frame rfl) ?_ ?_ ?_ ?_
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
    have part : ∀ i ≤ M + 1, @DoorCutsAnyNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (9 / 10 * o) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; exact .node _ (by linarith)
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ (by linarith)
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsAnyNest.row K grow part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Trees of any depth, with rows of any length**, are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorCutsAny_tree (h : DoorCutsAnyTree H X) :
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
  have Y : DoorCutsAnyNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) H :=
    DoorCutsAnyNest.copy e.toEmbedding (show DoorCutsAnyNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) H from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_good (doorCutsAny_nest Y).inner

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCutsAny_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (H : ℝ), DoorCutsAnyTree H X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, H, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorCutsAny_tree h1).2 I h2)

/-- The kinds of the cuts of a row of `M` boxes with rails. -/
def doorCutsAnyKinds (M i : ℕ) : MissKind := if i = 0 ∨ i = M then .full else .pair

/-- They are allowed. -/
theorem doorCutsAny_kinds (M1 : 1 ≤ M) : DoorPairsPattern DoorCutsAnyRails M (doorCutsAnyKinds M) := by
  refine ⟨fun i hi => ?_, M1, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), fun i h0 h1 => ite_eq_right (by omega)⟩
  by_cases h : i = 0 ∨ i = M
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- **Every depth and every length.**  The cuts of level `n + 1` weigh `(23/9)^(n+1)`, its row has `ℓ n + 1` cuts, and `ℓ` is any function with values from `1` on.  The constant depends neither on the depth nor on the lengths. -/
theorem doorCutsAny_all_levels (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n) :
    ∃ Y : ℕ → GrowthBox, Y 0 = doorCutsBoundLink 1 ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) ((23 / 9) ^ (n + 1)) (fun _ => 1) (doorCutsAnyKinds (ℓ n))) ∧
      ∀ n, DoorCutsAnyTree (23 / 10 * (23 / 9) ^ n) (Y n) ∧ (∃ K : Known, FirstCopy (Y n) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (Y n) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  let Y : ℕ → GrowthBox := fun n => Nat.rec (doorCutsBoundLink 1) (fun n B => missBox (fun _ : Fin (ℓ n) => B) ((23 / 9) ^ (n + 1)) (fun _ => 1) (doorCutsAnyKinds (ℓ n))) n
  have tree : ∀ n, DoorCutsAnyTree (23 / 10 * (23 / 9) ^ n) (Y n) := fun n => by
    induction n with
    | zero => exact .link one_pos (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩ (by norm_num)
    | succ n ih =>
      refine .row (by positivity) (fun _ => ?_) (fun _ => rowLengths_one) (doorCutsAny_kinds (hℓ n)) le_rfl
      rw [show 9 / 10 * (23 / 9 : ℝ) ^ (n + 1) = 23 / 10 * (23 / 9) ^ n by rw [pow_succ]; ring]
      exact ih
  exact ⟨Y, rfl, fun _ => rfl, fun n => ⟨tree n, doorCutsAny_tree (tree n)⟩⟩

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsAny
