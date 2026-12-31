module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorPackedTurns

@[expose] public section

/-!
# Online exploration, variant `estimates`: all nested rows from two to `5 · 10^8` cuts are parts again, with any cuts at the ends, any depth, growth at least `2 (1 + 10^-10)`, at `ϑ = 2`

Hub task #7994 (continues #7948, `EstimatesDoorPackedTurns`, on the first item of its list of rows that are not covered), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**Item (1) of the task is answered on the positive side**: rows of two or more cuts that do not begin with `into` or do not end with `out` are parts again, with the same absolute constant.  So these rows do not force a ratio near `2`.
**Item (2) stays open**: the bound of `5 · 10^8` cuts is neither removed nor shown to be needed.

The words are those of `EstimatesDoorForced` and `EstimatesDoorPackedTurns`.  The first and the last part of a row have one port.  There only two kinds of cuts are possible (`doorEndPort_kinds`): a single link, which is called `into` at the first cut and `out` at the last, and a full cut, which has two links there.  So the rows that were open are exactly those with a full cut at an end.

## Results

1. **A row is a part again** (`doorEndPort_row`, `doorEndPort_layout_any`), with the invariant `DoorInnerCosts` of `EstimatesDoorInner`, if it has from two to `5 · 10^8` cuts.  There is no condition on the cuts, neither at the ends nor between them.
2. **All rows are allowed** (`doorEndPort_pattern`): every word of kinds that a row of boxes can have.  Every row with a full cut at an end is allowed here and not in `DoorPackedTurnsOrder` (`doorEndPort_new`).  `EstimatesDoorPairs`, `EstimatesDoorAlone` and `EstimatesDoorBoth` have such rows with another invariant and with conditions on the runs.
3. **So for nested rows of any depth** (`doorEndPort_nest`), for growth at least `2 (1 + 10^-10)` from level to level.  Each such tree is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights (`doorEndPort_tree`, `doorEndPort_levels`).  The constant does not depend on the depth.
4. **Any rows at every depth** (`doorEndPort_all_levels`): all cuts and the number of cuts are chosen freely at every level.
5. **No family of these instances proves row E2 at `ϑ = 2`** (`doorEndPort_no_family`).

## Why it works

Take `o = 1`, links in `[1, 2]`, and count offline twice.  `s` is the number of all single links, `a` the number of cuts `into` and `b` the number of cuts `out`.

*A full cut at an end is a turn.*  At the first cut both links leave the only port of the first part, as at a cut `out`; at the last cut both go into the only port of the last part, as at a cut `into`.  So the word of a row begins with a single link or `out` and ends with a single link or `into`.  The walk and the round trip of `EstimatesDoorPackedTurns` need no more than this; there the ends had to be single links.  Offline's passages at such a cut are counted in `doorEndPort_two`, and the sides of its tour in `doorEndPort_parts`.

*Against an offline walk and one closed tour* the accounts of `EstimatesDoorPackedTurns` close as before.

*Against two closed tours* offline may leave out one cut.  The level above pays `4` for this.  The round trip keeps `s + c + 1`, with `c = min(a, b)`, and `s + c ≥ 1`.  A single link that is left out counts `6.1`, any other cut `5.1` (`doorEndPort_even_zero`).  So `4` is enough, unless `s = 1`, `c = 0` and the single link is left out.  Then the single link is at an end and a full cut at the other (`doorEndPort_tight`).

*The tight case.*  Read the row so that the single link is the last cut.  If the cut before it is `out`, the round trip has one given port less (`doorPackedTurns_round`).  If it is no turn, offline has to come back over it, and this costs `1` more than was counted (`doorEndPort_near_num`): either the tours in the part between the two cuts are joined, and the saving that was granted to them is not needed (`doorEndPort_loss_sum`), or offline passes the open cut at least four times.  In both cases the round trip pays at most `3` more than offline, up to rounding, and `31/10` is enough (`doorEndPort_round`).

*Smaller growth* (added for `EstimatesDoorManyCuts`, hub task #8001).  `doorEndPort_round_even`, `doorEndPort_row` and `doorEndPort_layout_any` are stated for up to `1.5 · 10^9` cuts and for every growth with `(31/10 + 12 N / 10^10) o ≤ 2 H'`.  The orders, nests, trees and levels of this file are unchanged.

No computation, search or simulation was used, neither in the proofs nor to find them.  Steps that did not need the old ends, or that look at one cut only, were generalised in `EstimatesDoorCuts`, `EstimatesDoorThrees`, `EstimatesDoorForced` and `EstimatesDoorPackedTurns` for this task instead of copied.

## Status

In this table *Ends* means: the first cut is a single link or `out`, and the last a single link or `into`.  *Weights* means: all links of the cut weigh in `[o, 2 (1 + 10^-10) o]` (`DoorTurnsNum`, `DoorCutsNum`).  *Count* means: `s + c` is the `min` of the two counts of `doorForcedGift`.

| Source | Lean | Status |
|---|---|---|
| (none) what a cut of a row may be | `DoorEndPortCut` | definition |
| (none) passages of a cut at an end; of a cut that is left out | `doorEndPort_two`, `doorEndPort_zero`, `doorEndPort_zero_ports` | PROVED (hypotheses: `ClosedRun`, `i < N`; for the first the cut is one of the two new kinds of `DoorEndPortCut`; for the others offline leaves the cut out) |
| (none) offline at one cut, also at an end | `doorEndPort_off_odd`, `doorEndPort_off_even`, `doorEndPort_off_even_walk` | PROVED (hypotheses: `ClosedRun`, `DoorEndPortCut`, `o > 0`, `i < N`, weights, the parity of the tour; for the first the sides at open cuts are the parities) |
| (none) a cut without single link that is left out counts `51/10 · o` | `doorEndPort_even_zero` | PROVED (hypotheses: `o > 0`, weights, no single link) |
| (none) the side of a tour at a turn | `doorEndPort_side` | PROVED (hypotheses: `ClosedRun`, `DoorTurnsThinAt`, `i < N`) |
| (none) **the parts of a row and the sides of a tour** | `doorEndPort_parts` | PROVED (hypotheses: `ClosedRun`, `DoorEndPortCut` at every cut, all parts satisfy `DoorInnerCosts`, inner parts have two ports, `Q = 0` at both ends, weights in the intervals) |
| (none) one more `o` at an open cut; what a part does not need | `DoorEndPortNear`, `doorEndPortSlack` | definitions |
| (none) **one more `o`, in numbers** | `doorEndPort_near_num` | PROVED (hypotheses: `o > 0`, weights, passages only at links, an even number of them and not `0`, the saving `d` is `0` or all of it with even numbers at both ports, a price that satisfies `DoorCutsRoundOk` and `DoorPackedTurnsCol`) |
| (none) **the same beside a cut that is left out** | `doorEndPort_near_aft`, `doorEndPort_near_fore` | PROVED (hypotheses: `ClosedRun`, `DoorEndPortCut`, `o > 0`, both cuts in the row, weights, a closed tour that leaves out the cut behind, resp. before it, and not this one) |
| (none) all savings of a row, less what one part does not need | `doorEndPort_slack_nonneg`, `doorEndPort_loss_sum` | PROVED (hypotheses: `o > 0`; for the second also `ClosedRun`, inner parts have two ports, the part is an inner part) |
| (none) at most one cut is left out | `doorEndPort_only` | PROVED (hypotheses: `ClosedRun`, `o > 0`, both cuts in the row) |
| (none) what a round trip owes | `DoorEndPortRound` | definition |
| (none) the same from the other end | `DoorEndPortRound.back` | PROVED (hypotheses: Ends, `0 < N`, the statement for the reversed row) |
| (none) a cut that fixes the port behind it | `doorEndPort_gift` | PROVED (hypothesis: it is a single link or `into`) |
| (none) **a round trip in numbers** | `doorEndPort_round` | PROVED (hypotheses: `o > 0`, Ends, `0 < N`, weights, Count, `DoorPackedTurnsCut` and `E j ≤ 1` at every cut, charges at most `s - 1`, paid at most the count `doorPackedTurnsAft` less `1`, and less `2` if the row ends with `out` and a single link) |
| (none) more is enough too | `doorEndPort_even_mono` | PROVED (hypothesis: `DoorForcedEven` for a smaller number) |
| (none) which rows are tight | `doorEndPort_tight` | PROVED (hypotheses: Ends, Count, `0 < N`) |
| (none) **a round trip against closed tours** | `doorEndPort_round_even` | PROVED (hypotheses: `ClosedRun`, `DoorEndPortCut` at every cut, Ends, Count, `2 ≤ N ≤ 1.5 · 10^9`, inner parts have two ports, weights, a closed tour, `DoorEndPortRound`) |
| (none) a walk and a round trip through a row | `DoorEndPortPlans` | definition |
| (none) these plans, from both ends | `doorEndPort_half`, `DoorEndPortPlans.back` | PROVED (hypotheses: Ends, `0 < N`, `DoorTurnsSides` for walks; for the first also `DoorTurnsLinks`, all parts satisfy `DoorInnerCosts`, `o > 0`, Count, the first and the last part have one port, `DoorTurnsSides` for closed tours; for the second the plans of the reversed row) |
| (none) **a row of parts is a part** | `doorEndPort_row` | PROVED (hypotheses: `MissFrame`, `DoorTurnsLinks`, `DoorEndPortCut` at every cut, Ends, all parts satisfy `DoorInnerCosts`, `2 ≤ N ≤ 1.5 · 10^9`, inner parts have two ports, `Q = 0` at both ends, next cut `H'` with `(31/10 + 12 N / 10^10) o ≤ 2 H'`) |
| (none) the kinds of cuts at a part with one port | `doorEndPort_kinds` | PROVED (hypothesis: `MissCut`) |
| (none) a name for every cut | `doorEndPort_named` | PROVED (hypotheses: `MissCut`, the names of the ports join like to like at a pair, one of the two parts has two ports) |
| (none) **the same for the layout of the boxes, for any order** | `doorEndPort_layout_any` | PROVED (hypotheses: `DoorPairsLayout Ord`, `2 ≤ N ≤ 1.5 · 10^9`, `(31/10 + 12 N / 10^10) o ≤ 2 H'`, all parts `DoorInnerGood`) |
| (none) orders of the cuts | `DoorEndPortOrder` | definition |
| (none) the same for the order of this file | `doorEndPort_layout` | PROVED (hypotheses: `DoorPairsLayout DoorEndPortOrder`, `2 ≤ N`, growth at least `2 (1 + 10^-10)`, all parts `DoorInnerGood`) |
| (none) the order fits the steps to every depth | `doorEndPort_sound` | PROVED (hypotheses: none) |
| (none) **nested rows of any depth** | `doorEndPort_nest` | PROVED (hypothesis: `DoorShortNest DoorEndPortOrder`, which contains the growth) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorEndPort_tree` | PROVED (hypothesis: `DoorShortTree DoorEndPortOrder`, which contains the growth) |
| (none) **levels of every depth** | `doorEndPort_levels` | PROVED (hypotheses: `DoorPairsLevels DoorEndPortOrder`, `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`) |
| (none) boxes of all levels | `doorEndPort_exists` | PROVED (hypotheses: the same two on `o`; at every level at least one cut behind the first and the order `DoorEndPortOrder`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorEndPort_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) **all rows are allowed** | `doorEndPort_pattern` | PROVED (hypotheses: `1 ≤ M`, `M + 1 ≤ 5 · 10^8`, the first cut is `full` or `into`, the last `full` or `out`) |
| (none) the rows of `EstimatesDoorPackedTurns` are among them, and which they are | `doorEndPort_of_packed`, `doorEndPort_old` | PROVED (hypotheses: a pattern, resp. an order, `DoorPackedTurnsOrder`; for the second also `1 ≤ M`) |
| (none) **rows with a full cut at an end are new** | `doorEndPort_new` | PROVED (hypotheses: those of `doorEndPort_pattern`, and a full cut at one end) |
| (none) **any rows at every level** | `doorEndPort_all_levels` | PROVED (hypotheses: the same two on `o`; for all `n`: `1 ≤ ℓ n`, `ℓ n + 1 ≤ 5 · 10^8`, the first cut is `full` or `into`, the last `full` or `out`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows with more than `5 · 10^8` cuts, except the orders of `DoorCutsOrder` up to `10^9`, and those of `EstimatesDoorManyCuts`.  It is not shown that the invariant needs a bound.
- Growth below `2 (1 + 10^-10)` between levels (see `EstimatesDoorManyCuts`), and cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constant `2 - 1/(1.5 · 10^11)` is not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorEndPort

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

/-! ## The cuts at an end node -/

section Ends

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

/-- **What a cut of a row may be**: a cut as in `DoorTurnsThin`, or both links out of the only port of the part before it, or both links into the only port of the part behind it. -/
def DoorEndPortCut (G : SimpleGraph V) (p q : ℕ → V) (κ : DoorTurnsKind) (i : ℕ) : Prop :=
  DoorTurnsThinAt G p q κ i ∨ (p i = q i ∧ p (i + 1) ≠ q (i + 1) ∧ ∃ u, κ = .out u) ∨ (p i ≠ q i ∧ p (i + 1) = q (i + 1) ∧ ∃ v, κ = .into v)

section At

variable {κ : DoorTurnsKind} {i : ℕ} (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ)

include C

/-- **The passages of a cut at an end node.** -/
theorem doorEndPort_two (hi' : i < N) (w : Sym2 V → ℝ) (T : (p i = q i ∧ p (i + 1) ≠ q (i + 1) ∧ ∃ u, κ = .out u) ∨ (p i ≠ q i ∧ p (i + 1) = q (i + 1) ∧ ∃ v, κ = .into v)) :
    ∃ m m' : ℕ, closedBetween μ (S i) (S (i + 1)) = m + m' ∧ closedOver S μ w i = m * κ.leg (doorCutsX p q i w) false + m' * κ.leg (doorCutsX p q i w) true ∧ doorCutsSave o S p q μ i = doorInnerCap o m m' := by
  have m1 := C.mem i hi'.le
  have m2 := C.mem (i + 1) hi'
  have used : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) ≠ 0 → (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) := fun x hx y hy h => (C.link (Nat.lt_succ_self i) hi' hx hy h).2.2
  rcases T with ⟨e, ne, u, rfl⟩ | ⟨ne, e, v, rfl⟩
  · have sum : ∀ {M : Type} [AddCommMonoid M] (f : V → V → M), (∀ x y, f x y ≠ 0 → μ s(x, y) ≠ 0) → ∑ x ∈ S i, ∑ y ∈ S (i + 1), f x y = f (p i) (p (i + 1)) + f (p i) (q (i + 1)) := fun f hf => by
      rw [Finset.sum_eq_single_of_mem _ m1.1 fun x hx hn => Finset.sum_eq_zero fun y hy => by_contra fun h => hn ((used x hx y hy (hf x y h)).1.elim id fun h => h.trans e.symm)]
      exact doorCuts_sum_ports _ m2.1 m2.2 ne fun y hy h => (used _ m1.1 y hy (hf _ y h)).2
    have inn : ∀ y ∈ S (i + 1), closedInn S μ i y = μ s(p i, y) := fun y hy =>
      Finset.sum_eq_single_of_mem _ m1.1 fun x hx hn => by_contra fun h => hn ((used x hx y hy h).1.elim id fun h => h.trans e.symm)
    refine ⟨μ s(p i, p (i + 1)), μ s(p i, q (i + 1)), sum (fun x y => μ s(x, y)) fun _ _ h => h, ?_, ?_⟩
    · refine (sum (fun x y => (μ s(x, y) : ℝ) * w s(x, y)) fun x y h z => h (by simp [z])).trans ?_
      simp only [DoorTurnsKind.leg, doorCutsX, ← e, doorInner_port_self]
      rfl
    · unfold doorCutsSave
      rw [ite_eq_left e, ite_eq_right ne, zero_add, inn _ m2.1, inn _ m2.2]
  · have sum : ∀ {M : Type} [AddCommMonoid M] (f : V → V → M), (∀ x y, f x y ≠ 0 → μ s(x, y) ≠ 0) → ∑ x ∈ S i, ∑ y ∈ S (i + 1), f x y = f (p i) (p (i + 1)) + f (q i) (p (i + 1)) := fun f hf => by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_eq_single_of_mem _ m2.1 fun y hy hn => by_contra fun h => hn ((used x hx y hy (hf x y h)).2.elim id fun h => h.trans e.symm)]
      exact doorCuts_sum_ports (fun x => f x (p (i + 1))) m1.1 m1.2 ne fun x hx h => (used x hx _ m2.1 (hf x _ h)).1
    have out : ∀ x ∈ S i, closedOut S μ i x = μ s(x, p (i + 1)) := fun x hx =>
      Finset.sum_eq_single_of_mem _ m2.1 fun y hy hn => by_contra fun h => hn ((used x hx y hy h).2.elim id fun h => h.trans e.symm)
    refine ⟨μ s(p i, p (i + 1)), μ s(q i, p (i + 1)), sum (fun x y => μ s(x, y)) fun _ _ h => h, ?_, ?_⟩
    · refine (sum (fun x y => (μ s(x, y) : ℝ) * w s(x, y)) fun x y h z => h (by simp [z])).trans ?_
      simp only [DoorTurnsKind.leg, doorCutsX, ← e, doorInner_port_self]
      rfl
    · unfold doorCutsSave
      rw [ite_eq_right ne, ite_eq_left e, add_zero, out _ m1.1, out _ m1.2]

/-- A cut that offline leaves out counts nothing. -/
theorem doorEndPort_zero (hi' : i < N) (h : closedBetween μ (S i) (S (i + 1)) = 0) : 2 * closedOver S μ w i - doorCutsSave o S p q μ i = 0 := by
  have z : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) = 0 := fun x hx y hy => (Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 h) x hx)) y hy
  have a : closedOver S μ w i = 0 := Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by rw [z x hx y hy]; simp
  have b : ∀ x ∈ S i, closedOut S μ i x = 0 := fun x hx => Finset.sum_eq_zero (z x hx)
  have c : ∀ y ∈ S (i + 1), closedInn S μ i y = 0 := fun y hy => Finset.sum_eq_zero fun x hx => z x hx y hy
  unfold doorCutsSave
  rw [a, b _ (C.mem i hi'.le).1, c _ (C.mem (i + 1) hi').1]
  simp [doorInnerCap]

/-- **A tour that walks, at one cut**, as `doorForced_off_odd`, also at an end node. -/
theorem doorEndPort_off_odd {l' r' : ℕ → Bool} (T : DoorEndPortCut G p q κ i) (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum κ o (doorCutsX p q i w)) (h : Odd (closedDeg (growthNodes N S) μ (p 0)))
    (hs : ¬ κ.wide.Solo → κ.turns = 0 → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) :
    DoorForcedOdd κ o (doorCutsX p q i w) (r' i) (l' (i + 1)) (2 * closedOver S μ w i - doorCutsSave o S p q μ i) := by
  by_cases ht : κ.turns = 1
  · have key : ∀ m m' : ℕ, Odd (m + m') → closedOver S μ w i = m * κ.leg (doorCutsX p q i w) false + m' * κ.leg (doorCutsX p q i w) true → doorCutsSave o S p q μ i = doorInnerCap o m m' →
        DoorForcedOdd κ o (doorCutsX p q i w) (r' i) (l' (i + 1)) (2 * closedOver S μ w i - doorCutsSave o S p q μ i) := fun m m' h a b => by
      obtain ⟨u1, u2⟩ := doorTurns_turn_odd o0 (doorTurns_leg_num ht hx false) (doorTurns_leg_num ht hx true) h
      have u3 := doorForced_turn_low o0 (doorTurns_leg_num ht hx false) (doorTurns_leg_num ht hx true) h
      rw [a, b]
      exact ⟨fun c hk => by rw [hk] at ht; simp [DoorTurnsKind.turns] at ht, fun _ => ⟨by linarith, by linarith⟩, fun _ => by linarith⟩
    have h : Odd (closedBetween μ (S i) (S (i + 1))) := by rw [← Nat.not_even_iff_odd] at h ⊢; exact fun h' => h ((C.parity hi').1 h')
    rcases T with T | T
    · have hs := doorTurns_wide_open ht
      obtain ⟨-, e1, e2, -⟩ := doorCuts_open_at C T.thin hi' hs w
      obtain ⟨m, m', a1, a2, a3⟩ := doorTurns_turn_two (o := o) (x := doorCutsX p q i w) ht (doorForced_used C T hi' ht)
      exact key m m' (by rwa [e1, a2] at h) (e2.trans a3) ((doorCuts_save_open_at C T.thin hi' hs).trans a1)
    · obtain ⟨m, m', a1, a2, a3⟩ := doorEndPort_two (o := o) C hi' w T
      exact key m m' (by rwa [a1] at h) a2 a3
  · have ht0 : κ.turns = 0 := by revert ht; cases κ <;> simp [DoorTurnsKind.turns]
    rcases T with T | ⟨-, -, u, rfl⟩ | ⟨-, -, v, rfl⟩
    · exact doorForced_off_odd_at C T o0 hi' hx h fun h => hs h ht0
    all_goals exact absurd rfl ht

/-- **A closed tour, at one cut**, as `doorForced_off_even`, also at an end node. -/
theorem doorEndPort_off_even (T : DoorEndPortCut G p q κ i) (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum κ o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    DoorForcedEven κ o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) := by
  rcases T with T | T
  · exact doorForced_off_even_at C T o0 hi' hx h
  · have ht : κ.turns = 1 := by rcases T with ⟨-, -, u, rfl⟩ | ⟨-, -, v, rfl⟩ <;> rfl
    have h := (C.parity hi').2 h
    obtain ⟨m, m', a1, a2, a3⟩ := doorEndPort_two (o := o) C hi' w T
    rw [a1] at h
    obtain ⟨u1, u2⟩ := doorTurns_turn_even o0 (doorTurns_leg_num ht hx false) (doorTurns_leg_num ht hx true) h
    rw [a1, a2, a3]
    exact ⟨fun c hk => by rw [hk] at ht; simp [DoorTurnsKind.turns] at ht, fun _ => ⟨by linarith, by linarith⟩⟩

/-- **A closed tour, at one cut, against a walk**, as `doorForced_off_even_walk`, also at an end node. -/
theorem doorEndPort_off_even_walk (T : DoorEndPortCut G p q κ i) (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum κ o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    DoorForcedEvenWalk κ o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) := by
  rcases T with T' | T'
  · exact doorForced_off_even_walk_at C T' o0 hi' hx h
  · have ht : κ.turns = 1 := by rcases T' with ⟨-, -, u, rfl⟩ | ⟨-, -, v, rfl⟩ <;> rfl
    by_cases h0 : closedBetween μ (S i) (S (i + 1)) = 0
    · rw [doorEndPort_zero C hi' h0, ite_eq_left h0, zero_add]
      have m := max_le (doorTurns_leg_num ht hx false).2 (doorTurns_leg_num ht hx true).2
      unfold fullCutsBand at m
      exact ⟨fun a b hk => by rw [hk] at ht; simp [DoorTurnsKind.turns] at ht, fun c hk => by rw [hk] at ht; simp [DoorTurnsKind.turns] at ht, fun _ => by linarith⟩
    · have := (doorEndPort_off_even C (Or.inr T') o0 hi' hx h).walk
      rw [ite_eq_right h0] at this ⊢
      exact this

omit C [DecidableEq V] in
/-- **A cut that is left out and is no single link** counts `51/10 · o` only. -/
theorem doorEndPort_even_zero {x : Bool → Bool → ℝ} (o0 : 0 < o) (hx : DoorTurnsNum κ o x) (h : κ.ones = 0) : DoorForcedEven κ o x (51 / 10 * o) := by
  refine ⟨fun c hk => ?_, fun ht => ?_⟩
  · have hs : ¬ c.Solo := fun ⟨a, b, e⟩ => by rw [hk, e] at h; simp [DoorTurnsKind.ones] at h
    obtain ⟨b, m, -⟩ := doorCuts_low_get hs (fun _ _ => 0) false
    have n := (hx _ b (by rw [hk]; exact m)).2
    unfold fullCutsBand at n
    refine ⟨fun a b e => absurd ⟨a, b, e⟩ hs, fun _ e π k W => ?_, fun _ e k W => ?_⟩
    · have := W.link _ _ m
      linarith
    · have := W.link _ _ m
      linarith
  · have a1 := doorTurns_leg_num ht hx false
    have a2 := doorTurns_leg_num ht hx true
    have m := max_le a1.2 a2.2
    rw [doorTurns_pay_le o0 a1 a2]
    have : doorInnerPay o (κ.leg x false) (κ.leg x true) ≤ _ := min_le_left _ _
    unfold fullCutsBand at m
    constructor <;> linarith

/-- The side of a tour at a turn between two parts with two ports: only the port with both links can have an odd number of passages. -/
theorem doorEndPort_side (T : DoorTurnsThinAt G p q κ i) (hi' : i < N) :
    (∀ v, κ = .into v → decide (Odd (closedInn S μ i (q (i + 1)))) = (decide (Odd (closedDeg (growthNodes N S) μ (p 0))) && v)) ∧
      ∀ u, κ = .out u → decide (Odd (closedOut S μ i (q i))) = (decide (Odd (closedDeg (growthNodes N S) μ (p 0))) && u) := by
  have par : Odd (closedBetween μ (S i) (S (i + 1))) ↔ Odd (closedDeg (growthNodes N S) μ (p 0)) := by
    rw [← Nat.not_even_iff_odd, C.parity hi', Nat.not_even_iff_odd]
  constructor
  · rintro v rfl
    obtain ⟨⟨-, h2⟩, e1, -, -⟩ := doorCuts_open_at C T.thin hi' (doorTurns_wide_open rfl) fun _ => 0
    have z : ∀ a, doorCutsN p q μ i a (!v) = 0 := fun a => by_contra fun h' => by have := doorForced_used C T hi' rfl _ _ h'; cases v <;> simp [DoorTurnsKind.mask] at this
    have z1 := z false
    have z2 := z true
    rw [show closedInn S μ i (q (i + 1)) = _ from h2 true]
    rw [e1] at par
    unfold doorCutsAll at par
    cases v <;> simp only [Bool.not_false, Bool.not_true] at z1 z2
    · simp [z1, z2]
    · rw [z1, z2, zero_add, add_zero] at par
      simp [par]
  · rintro u rfl
    obtain ⟨⟨h1, -⟩, e1, -, -⟩ := doorCuts_open_at C T.thin hi' (doorTurns_wide_open rfl) fun _ => 0
    have z : ∀ b, doorCutsN p q μ i (!u) b = 0 := fun b => by_contra fun h' => by have := doorForced_used C T hi' rfl _ _ h'; cases u <;> simp [DoorTurnsKind.mask] at this
    have z1 := z false
    have z2 := z true
    rw [show closedOut S μ i (q i) = _ from h1 true]
    rw [e1] at par
    unfold doorCutsAll at par
    cases u <;> simp only [Bool.not_false, Bool.not_true] at z1 z2
    · simp [z1, z2]
    · rw [z1, z2, zero_add, zero_add] at par
      simp [par]

end At

variable {κ : ℕ → DoorTurnsKind} (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : ∀ i < N, DoorEndPortCut G p q (κ i) i)

open Classical in
include C T in
/-- **The parts of a row and the sides of a tour**, as `doorCuts_parts` and `doorTurns_sides`, also with turns at the end nodes. -/
theorem doorEndPort_parts (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (hw : GrowthOk G (growthNodes N S) lo hi w) :
    ∃ l' r', DoorTurnsSides N κ (decide (Odd (closedDeg (growthNodes N S) μ (p 0)))) l' r' ∧
      (∀ i < N, ¬ (κ i).wide.Solo → (κ i).turns = 0 → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) ∧ ∀ l r,
      ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w + ∑ i ∈ Finset.range (N + 1), g i + doorInnerAim N Q l r ≤
        2 * ∑ i ∈ Finset.range (N + 1), closedCost (S i) μ w + ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i + doorInnerAim N Q l' r' := by
  let c := decide (Odd (closedDeg (growthNodes N S) μ (p 0)))
  let r' : ℕ → Bool := fun i => match κ i with
    | .cut (.one a _) => c && a
    | .out u => if p i = q i then c && u else decide (Odd (closedOut S μ i (q i)))
    | _ => decide (Odd (closedOut S μ i (q i)))
  let l' : ℕ → Bool := fun i => match i with
    | 0 => false
    | i + 1 => match κ i with
      | .cut (.one _ b) => c && b
      | .into v => if p (i + 1) = q (i + 1) then c && v else decide (Odd (closedInn S μ i (q (i + 1))))
      | _ => decide (Odd (closedInn S μ i (q (i + 1))))
  have par : ∀ i < N, Odd (closedBetween μ (S i) (S (i + 1))) ↔ c = true := fun i hi' => by
    rw [← Nat.not_even_iff_odd, C.parity hi', Nat.not_even_iff_odd]; simp [c]
  have ro : ∀ i a b, κ i = .cut (.one a b) → r' i = (c && a) ∧ l' (i + 1) = (c && b) := fun i a b h => by simp only [r', l', h, and_self]
  have rs : ∀ i, ¬ (κ i).wide.Solo → (κ i).turns = 0 → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1)))) := fun i h ht => by
    cases hk : κ i with
    | cut d =>
      cases d with
      | one a b => exact absurd ⟨a, b, by rw [hk]; rfl⟩ h
      | _ => simp only [r', l', hk, and_self]
    | into v => rw [hk] at ht; simp [DoorTurnsKind.turns] at ht
    | out u => rw [hk] at ht; simp [DoorTurnsKind.turns] at ht
  have solo : ∀ i < N, ∀ a b, κ i = .cut (.one a b) → DoorCutsThinAt G p q (.one a b) i := fun i hi' a b hk => by
    rcases T i hi' with T | ⟨-, -, u, h⟩ | ⟨-, -, v, h⟩
    · have := T.thin; rwa [hk] at this
    all_goals rw [hk] at h; cases h
  have out : ∀ i < N, p i ≠ q i → (r' i = true ↔ Odd (closedOut S μ i (q i))) := fun i hi' ne => by
    cases hk : κ i with
    | cut d =>
      cases d with
      | one a b =>
        obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := doorCuts_solo_at C (solo i hi' a b hk) hi' rfl fun _ => 0
        rw [(ro i a b hk).1]
        cases a
        · have : closedOut S μ i (q i) = 0 := h1 true fun e => ne e.symm
          simp [this]
        · rw [show closedOut S μ i (q i) = _ from h2, par i hi']; simp
      | _ => simp [r', hk]
    | into v => simp [r', hk]
    | out u => simp [r', hk, ne]
  have inn : ∀ i < N, p (i + 1) ≠ q (i + 1) → (l' (i + 1) = true ↔ Odd (closedInn S μ i (q (i + 1)))) := fun i hi' ne => by
    cases hk : κ i with
    | cut d =>
      cases d with
      | one a b =>
        obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩ := doorCuts_solo_at C (solo i hi' a b hk) hi' rfl fun _ => 0
        rw [(ro i a b hk).2]
        cases b
        · have : closedInn S μ i (q (i + 1)) = 0 := h1 true fun e => ne e.symm
          simp [this]
        · rw [show closedInn S μ i (q (i + 1)) = _ from h2, par i hi']; simp
      | _ => simp [l', hk]
    | into v => simp [l', hk, ne]
    | out u => simp [l', hk]
  refine ⟨l', r', fun i hi' => ⟨fun a b hk => ro i a b hk, fun hk => ?_, fun v hk => ?_, fun u hk => ?_⟩, fun i _ => rs i, doorCuts_parts_of C P hne hQ hw out inn⟩
  · rcases T i hi' with T | ⟨-, -, u, h⟩ | ⟨-, -, v, h⟩
    · have T' := T.thin
      rw [hk] at T'
      have hs : ¬ DoorCutsKind.pair.Solo := doorCuts_not_solo (Or.inl rfl)
      obtain ⟨⟨h1, h2⟩, -, -, m⟩ := doorCuts_open_at C T' hi' hs fun _ => 0
      have z : ∀ a : Bool, doorCutsN p q μ i a (!a) = 0 := fun a => by_contra fun h => by have := m _ _ h; cases a <;> simp [DoorTurnsKind.wide, DoorCutsKind.mask] at this
      have z1 := z true
      have z2 := z false
      simp only [Bool.not_true, Bool.not_false] at z1 z2
      have e : closedOut S μ i (q i) = closedInn S μ i (q (i + 1)) := (h1 true).trans (Eq.trans (by rw [z1, z2]) (h2 true).symm)
      obtain ⟨e1, e2⟩ := rs i (by rw [hk]; exact hs) (by rw [hk]; rfl)
      rw [e1, e2, e]
    all_goals rw [hk] at h; cases h
  · rcases T i hi' with T | ⟨-, -, u, h⟩ | ⟨-, e, -⟩
    · have := (T.thin.two (doorTurns_wide_open (by rw [hk]; rfl))).2
      simp only [l', hk, ite_eq_right this]
      exact (doorEndPort_side C T hi').1 v hk
    · rw [hk] at h; cases h
    · simp only [l', hk, ite_eq_left e]; rfl
  · rcases T i hi' with T | ⟨e, -, -⟩ | ⟨-, -, v, h⟩
    · have := (T.thin.two (doorTurns_wide_open (by rw [hk]; rfl))).1
      simp only [r', hk, ite_eq_right this]
      exact (doorEndPort_side C T hi').2 u hk
    · simp only [r', hk, ite_eq_left e]; rfl
    · rw [hk] at h; cases h

end Ends

/-! ## What one more `o` comes from -/

section Near

/-- **An open cut beside a cut that offline leaves out** pays one `o` more than any open cut, against every price that `DoorPackedTurnsCut` allows. -/
def DoorEndPortNear (κ : DoorTurnsKind) (o : ℝ) (x : Bool → Bool → ℝ) (A : ℝ) : Prop :=
  ∀ c, κ = .cut c → ¬ c.Solo → ∀ (e : ℕ) (k : ℝ), DoorCutsRoundOk c False o e k x → DoorPackedTurnsCol c o e k x → k + o ≤ A + e * o + 4 / 10000000000 * o

/-- **The numbers of `DoorEndPortNear`.**  Of what closed tours save behind the cut (`d`) they lose all or nothing, and if they lose anything both ports there have an even number of passages. -/
theorem doorEndPort_near_num {c : DoorCutsKind} {n : Bool → Bool → ℕ} {x : Bool → Bool → ℝ} {o k d : ℝ} {e : ℕ} (o0 : 0 < o) (hx : DoorCutsNum c o x) (hn : ∀ a b, n a b ≠ 0 → c.mask a b = true) (h : Even (doorCutsAll n)) (h0 : doorCutsAll n ≠ 0)
    (hd : d = 0 ∨ (d = doorInnerCap o (n false false + n true false) (n false true + n true true) ∧ Even (n false true + n true true))) (W : DoorCutsRoundOk c False o e k x) (Y : DoorPackedTurnsCol c o e k x) :
    k + o ≤ 2 * doorCutsOver n x - doorInnerCap o (n false false + n false true) (n true false + n true true) - d + e * o + 4 / 10000000000 * o := by
  obtain ⟨a, b, hab⟩ := doorCuts_some h0
  have some : ∃ a b, c.mask a b = true := ⟨a, b, hn a b hab⟩
  have ge := doorCuts_over_ge hx hn hab
  have lk := W.link a b (hn a b hab)
  have cap := doorCuts_cap_le (A := n false false + n false true) (B := n true false + n true true) o0
  have cap' := doorCuts_cap_le (A := n false false + n true false) (B := n false true + n true true) o0
  have x1 := (hx a b (hn a b hab)).1
  have big : ∀ m : ℕ, m ≤ doorCutsAll n → (m : ℝ) * o ≤ doorCutsAll n * o := fun m hm => mul_le_mul_of_nonneg_right (by exact_mod_cast hm) o0.le
  by_cases z : doorInnerCap o (n false false + n true false) (n false true + n true true) = 0
  · -- all passages use one port behind the cut
    have d0 : d = 0 := hd.elim id fun h => h.1.trans z
    have one : ∃ b, n false (!b) = 0 ∧ n true (!b) = 0 := by
      unfold doorInnerCap at z
      split_ifs at z with h1 h2
      · rcases h1 with h1 | h1
        exacts [⟨true, by simp only [Bool.not_true]; omega, by simp only [Bool.not_true]; omega⟩, ⟨false, by simp only [Bool.not_false]; omega, by simp only [Bool.not_false]; omega⟩]
      all_goals linarith
    obtain ⟨b', z1, z2⟩ := one
    have all : doorCutsAll n = n false b' + n true b' ∧ n false false + n false true = n false b' ∧ n true false + n true true = n true b' ∧ doorCutsOver n x = n false b' * x false b' + n true b' * x true b' := by
      unfold doorCutsAll doorCutsOver
      cases b' <;> simp only [Bool.not_false, Bool.not_true] at z1 z2 <;> simp [z1, z2]
    obtain ⟨a1, a2, a3, a4⟩ := all
    rw [d0, a2, a3]
    rw [a2, a3] at cap
    by_cases c0 : n false b' = 0 ∨ n true b' = 0
    · have : doorInnerCap o (n false b') (n true b') = 0 := ite_eq_left c0
      have two : 2 ≤ doorCutsAll n := by obtain ⟨m, hm⟩ := h; omega
      have := big 2 two
      push_cast at this
      linarith
    · rw [not_or] at c0
      have m1 := hn _ _ c0.1
      have m2 := hn _ _ c0.2
      by_cases od : Odd (n false b') ∧ Odd (n true b')
      · have : doorInnerCap o (n false b') (n true b') = o := by unfold doorInnerCap; rw [ite_eq_right (not_or.2 c0), ite_eq_left od]
        have y := Y b' m1 m2
        have t : ∀ a, c.mask a b' = true → n a b' ≠ 0 → x a b' ≤ n a b' * x a b' := fun a m h => by
          have : (1 : ℝ) ≤ n a b' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
          have := mul_le_mul_of_nonneg_right this (o0.le.trans (hx a b' m).1)
          linarith
        have := t false m1 c0.1
        have := t true m2 c0.2
        rw [a4]
        linarith
      · have four : 4 ≤ doorCutsAll n := by
          rw [a1] at h ⊢
          have e1 : Even (n false b') := by by_contra e; rw [Nat.not_even_iff_odd] at e; exact od ⟨e, (Nat.even_add'.1 h).1 e⟩
          have e2 := (Nat.even_add.1 h).1 e1
          obtain ⟨u, hu⟩ := e1
          obtain ⟨v, hv⟩ := e2
          omega
        have := big 4 four
        push_cast at this
        linarith
  · rcases hd with rfl | ⟨rfl, ev⟩
    · have c1 : o ≤ doorInnerCap o (n false false + n true false) (n false true + n true true) := by unfold doorInnerCap at z ⊢; split_ifs at z ⊢ <;> first | exact absurd rfl z | linarith
      have := (doorCuts_cut_even hx o0 hn h (doorCuts_walk_forced hx o0 not_false) W some).2
      rw [ite_eq_right h0] at this
      unfold doorCutsCap at this
      linarith
    · have four : 4 ≤ doorCutsAll n := by
        have e1 : doorCutsAll n = (n false false + n true false) + (n false true + n true true) := by unfold doorCutsAll; omega
        have nz : ¬ (n false false + n true false = 0 ∨ n false true + n true true = 0) := fun h => z (ite_eq_left h)
        rw [e1] at h ⊢
        have e2 := (Nat.even_add.1 h).2 ev
        obtain ⟨u, hu⟩ := e2
        obtain ⟨v, hv⟩ := ev
        omega
      have := big 4 four
      push_cast at this
      linarith

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

open Classical in
/-- What the cuts beside part `i + 1` save there and the tours in the part do not need. -/
noncomputable def doorEndPortSlack (o : ℝ) (S : ℕ → Finset V) (p q : ℕ → V) (μ : Sym2 V → ℕ) (i : ℕ) : ℝ :=
  if Even (closedDeg (S (i + 1)) μ (p (i + 1))) ∧ ¬ ClosedJoin (S (i + 1)) (p (i + 1)) (q (i + 1)) μ then 0 else
    (if p (i + 1) = q (i + 1) then 0 else doorInnerCap o (closedInn S μ i (p (i + 1))) (closedInn S μ i (q (i + 1)))) + if p (i + 1) = q (i + 1) then 0 else doorInnerCap o (closedOut S μ (i + 1) (p (i + 1))) (closedOut S μ (i + 1) (q (i + 1)))

/-- This is not negative. -/
theorem doorEndPort_slack_nonneg (o0 : 0 < o) (i : ℕ) : 0 ≤ doorEndPortSlack o S p q μ i := by
  have c := fun A B => doorInner_cap_nonneg o0 (A := A) (B := B)
  unfold doorEndPortSlack
  split_ifs
  exacts [le_rfl, by simp, add_nonneg (c _ _) (c _ _)]

variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ)

include C

open Classical in
/-- **All savings of a row**, as `doorCuts_loss_sum`, with what one part does not need. -/
theorem doorEndPort_loss_sum (o0 : 0 < o) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) {j : ℕ} (hj : j < N - 1) :
    ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i + doorEndPortSlack o S p q μ j ≤ ∑ i ∈ Finset.range N, doorCutsSave o S p q μ i + N * (1 / 10000000000 * o) + ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := C.frame.some; omega⟩
  let A : ℕ → ℝ := fun i => if p i = q i then 0 else doorInnerCap o (closedOut S μ i (p i)) (closedOut S μ i (q i))
  let D : ℕ → ℝ := fun i => if p (i + 1) = q (i + 1) then 0 else doorInnerCap o (closedInn S μ i (p (i + 1))) (closedInn S μ i (q (i + 1)))
  have A0 : ∀ i, 0 ≤ A i := fun i => by simp only [A]; split_ifs; exacts [le_rfl, doorInner_cap_nonneg o0]
  have D0 : ∀ i, 0 ≤ D i := fun i => by simp only [D]; split_ifs; exacts [le_rfl, doorInner_cap_nonneg o0]
  have one : ∀ i ∈ Finset.range n, doorInnerLoss o S p q μ (i + 1) + doorEndPortSlack o S p q μ i ≤ D i + A (i + 1) + 1 / 10000000000 * o + if ClosedBad S p q μ i then 2 * o else 0 := fun i hi => by
    have hi' : i + 1 < n + 1 := by have := Finset.mem_range.1 hi; omega
    have ne := hne (i + 1) (by omega) hi'
    have s1 := D0 i
    have s2 := A0 (i + 1)
    have b0 : (0 : ℝ) ≤ if ClosedBad S p q μ i then 2 * o else 0 := by split_ifs <;> positivity
    unfold doorInnerLoss doorEndPortSlack
    by_cases h : Even (closedDeg (S (i + 1)) μ (p (i + 1))) ∧ ¬ ClosedJoin (S (i + 1)) (p (i + 1)) (q (i + 1)) μ
    · rw [ite_eq_left h, ite_eq_left h, add_zero]
      by_cases hb : ClosedBad S p q μ i
      · rw [ite_eq_left hb]; linarith
      · have e1 := doorInner_even_p C hi'
        have e2 := C.even_q hi'
        rw [add_assoc, Nat.even_add] at e1 e2
        have h2 := ((C.part hi'.le).ports (C.mem _ hi'.le).1 (C.mem _ hi'.le).2 ne).1 h.1
        have := doorInner_charge o0 (e1.1 h.1) (e2.1 h2) (by
          by_contra c
          rw [not_or, not_and_or, not_and_or, not_not, not_not, not_not, not_not] at c
          exact hb ⟨ne, c.1, c.2, h.2⟩)
        simp only [A, D, ite_eq_right ne, ite_eq_right hb]
        linarith
    · rw [ite_eq_right h, ite_eq_right h, zero_add]
      have : 0 ≤ 1 / 10000000000 * o := by positivity
      show D i + A (i + 1) ≤ _
      linarith
  have sum := Finset.sum_le_sum one
  have mine := Finset.single_le_sum (f := fun i => doorEndPortSlack o S p q μ i) (fun i _ => doorEndPort_slack_nonneg o0 i) (Finset.mem_range.2 hj)
  have split : ∑ i ∈ Finset.range (n + 1), doorCutsSave o S p q μ i = ∑ i ∈ Finset.range (n + 1), A i + ∑ i ∈ Finset.range (n + 1), D i := by rw [← Finset.sum_add_distrib]; rfl
  rw [Nat.add_sub_cancel] at mine
  rw [Finset.sum_range_succ, Finset.sum_range_succ', doorInner_loss_end C.frame.first, doorInner_loss_end C.frame.last, Nat.add_sub_cancel, split, Finset.sum_range_succ', Finset.sum_range_succ D]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum mine
  have s1 := A0 0
  have s2 := D0 n
  push_cast
  linarith

/-- What a cut that is left out has at its ports. -/
theorem doorEndPort_zero_ports {i : ℕ} (hi' : i < N) (h : closedBetween μ (S i) (S (i + 1)) = 0) : (closedOut S μ i (p i) = 0 ∧ closedOut S μ i (q i) = 0) ∧ closedInn S μ i (p (i + 1)) = 0 ∧ closedInn S μ i (q (i + 1)) = 0 := by
  have z : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) = 0 := fun x hx y hy => (Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 h) x hx)) y hy
  have b : ∀ x ∈ S i, closedOut S μ i x = 0 := fun x hx => Finset.sum_eq_zero (z x hx)
  have c : ∀ y ∈ S (i + 1), closedInn S μ i y = 0 := fun y hy => Finset.sum_eq_zero fun x hx => z x hx y hy
  exact ⟨⟨b _ (C.mem i hi'.le).1, b _ (C.mem i hi'.le).2⟩, c _ (C.mem (i + 1) hi').1, c _ (C.mem (i + 1) hi').2⟩

/-- **The open cut before a cut that is left out.** -/
theorem doorEndPort_near_aft {κ : DoorTurnsKind} {i : ℕ} (T : DoorEndPortCut G p q κ i) (o0 : 0 < o) (hi' : i + 1 < N) (hx : DoorTurnsNum κ o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0)))
    (z : closedBetween μ (S (i + 1)) (S (i + 1 + 1)) = 0) (h0 : closedBetween μ (S i) (S (i + 1)) ≠ 0) :
    DoorEndPortNear κ o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + doorEndPortSlack o S p q μ i) := fun c hk hs e k W Y => by
  have T : DoorCutsThinAt G p q c i := by
    rcases T with T | ⟨-, -, u, e⟩ | ⟨-, -, v, e⟩
    · have := T.thin; rwa [hk] at this
    all_goals rw [hk] at e; cases e
  have hx : DoorCutsNum c o (doorCutsX p q i w) := fun a b m => hx a b (by rw [hk]; exact m)
  have h := (C.parity (by omega : i < N)).2 h
  obtain ⟨⟨u1, u2⟩, e1, e2, m⟩ := doorCuts_open_at C T (by omega) hs w
  obtain ⟨n1, n2⟩ := T.two hs
  obtain ⟨⟨z1, z2⟩, -⟩ := doorEndPort_zero_ports C hi' z
  have a1 : closedOut S μ i (p i) = _ := u1 false
  have a2 : closedOut S μ i (q i) = _ := u1 true
  have b1 : closedInn S μ i (p (i + 1)) = _ := u2 false
  have b2 : closedInn S μ i (q (i + 1)) = _ := u2 true
  rw [e1] at h h0
  have ev : Even (closedDeg (S (i + 1)) μ (p (i + 1))) → Even (closedInn S μ i (q (i + 1))) := fun h1 => by
    have e2 := C.even_q hi'
    rw [z2, add_zero, Nat.even_add] at e2
    exact e2.1 (((C.part hi'.le).ports (C.mem _ hi'.le).1 (C.mem _ hi'.le).2 n2).1 h1)
  have key := fun d hd => doorEndPort_near_num (d := d) o0 hx m h h0 hd W Y
  unfold doorCutsSave doorEndPortSlack
  rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n2, z1, z2, e2]
  split_ifs with t
  · have := key _ (Or.inr ⟨rfl, b2 ▸ ev t.1⟩)
    rw [a1, a2, b1, b2]
    linarith
  · have := key 0 (Or.inl rfl)
    rw [show doorInnerCap o 0 0 = 0 by simp [doorInnerCap], a1, a2]
    linarith

/-- **The open cut behind a cut that is left out**, read from the other end. -/
theorem doorEndPort_near_fore {κ : DoorTurnsKind} {i : ℕ} (T : DoorEndPortCut G p q κ (i + 1)) (o0 : 0 < o) (hi' : i + 1 < N) (hx : DoorTurnsNum κ o (doorCutsX p q (i + 1) w)) (h : Even (closedDeg (growthNodes N S) μ (p 0)))
    (z : closedBetween μ (S i) (S (i + 1)) = 0) (h0 : closedBetween μ (S (i + 1)) (S (i + 1 + 1)) ≠ 0) :
    DoorEndPortNear κ.rev o (fun a b => doorCutsX p q (i + 1) w b a) (2 * closedOver S μ w (i + 1) - doorCutsSave o S p q μ (i + 1) + doorEndPortSlack o S p q μ i) := fun c' hk' hs' e k W Y => by
  obtain ⟨c, hk, rfl⟩ : ∃ c, κ = .cut c ∧ c.rev = c' := by
    cases κ with
    | cut c => exact ⟨c, rfl, by simpa [DoorTurnsKind.rev] using hk'⟩
    | into v => simp [DoorTurnsKind.rev] at hk'
    | out u => simp [DoorTurnsKind.rev] at hk'
  have hs : ¬ c.Solo := by rwa [doorCuts_solo_rev] at hs'
  have T : DoorCutsThinAt G p q c (i + 1) := by
    rcases T with T | ⟨-, -, u, e⟩ | ⟨-, -, v, e⟩
    · have := T.thin; rwa [hk] at this
    all_goals rw [hk] at e; cases e
  have hx : DoorCutsNum c.rev o (fun a b => doorCutsX p q (i + 1) w b a) := fun a b m => hx b a (by rw [hk]; rwa [doorCuts_mask_rev] at m)
  have h := (C.parity hi').2 h
  obtain ⟨⟨u1, u2⟩, e1, e2, m⟩ := doorCuts_open_at C T hi' hs w
  obtain ⟨n1, n2⟩ := T.two hs
  obtain ⟨-, z1, z2⟩ := doorEndPort_zero_ports C (by omega : i < N) z
  have a1 : closedOut S μ (i + 1) (p (i + 1)) = _ := u1 false
  have a2 : closedOut S μ (i + 1) (q (i + 1)) = _ := u1 true
  have b1 : closedInn S μ (i + 1) (p ((i + 1) + 1)) = _ := u2 false
  have b2 : closedInn S μ (i + 1) (q ((i + 1) + 1)) = _ := u2 true
  rw [e1] at h h0
  have ev : Even (closedDeg (S (i + 1)) μ (p (i + 1))) → Even (closedOut S μ (i + 1) (q (i + 1))) := fun h1 => by
    have e2 := C.even_q hi'
    rw [z2, add_zero, Nat.even_add] at e2
    exact e2.1 (((C.part hi'.le).ports (C.mem _ hi'.le).1 (C.mem _ hi'.le).2 n1).1 h1)
  have all : doorCutsAll (fun a b => doorCutsN p q μ (i + 1) b a) = doorCutsAll (doorCutsN p q μ (i + 1)) := by unfold doorCutsAll; dsimp only; omega
  have ov : doorCutsOver (fun a b => doorCutsN p q μ (i + 1) b a) (fun a b => doorCutsX p q (i + 1) w b a) = doorCutsOver (doorCutsN p q μ (i + 1)) (doorCutsX p q (i + 1) w) := by unfold doorCutsOver; ring
  rw [← all] at h h0
  have m' : ∀ a b, doorCutsN p q μ (i + 1) b a ≠ 0 → c.rev.mask a b = true := fun a b t => by rw [doorCuts_mask_rev]; exact m b a t
  have key := fun d hd => doorEndPort_near_num (n := fun a b => doorCutsN p q μ (i + 1) b a) (d := d) o0 hx m' h h0 hd W Y
  simp only [ov] at key
  unfold doorCutsSave doorEndPortSlack
  rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n1, z1, z2, e2]
  split_ifs with t
  · have := key _ (Or.inr ⟨rfl, a2 ▸ ev t.1⟩)
    rw [a1, a2, b1, b2]
    linarith
  · have := key 0 (Or.inl rfl)
    rw [show doorInnerCap o 0 0 = 0 by simp [doorInnerCap], b1, b2]
    linarith

/-- At most one cut is left out. -/
theorem doorEndPort_only (o0 : 0 < o) {i j : ℕ} (hi' : i < N) (hj : j < N) (h1 : closedBetween μ (S i) (S (i + 1)) = 0) (h2 : closedBetween μ (S j) (S (j + 1)) = 0) : i = j := by
  classical
  by_contra ne
  have ap := doorForced_apart C o0
  have pos : 0 ≤ ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (t := Finset.range N) (f := fun i => if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) (fun t ht => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht; exact Finset.mem_range.2 (by omega)) fun i _ _ => by split_ifs <;> positivity
  rw [Finset.sum_pair ne, ite_eq_left h1, ite_eq_left h2] at this
  linarith

end Near

/-! ## What the round trip owes -/

section Account

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {o : ℝ} {X : ℕ → Bool → Bool → ℝ} {c : ℕ} {z : ℝ}

/-- **What a round trip through the whole row owes**, if it pays `z` for the cuts: `DoorForcedRoundRow` with `ρ = 1`; against closed tours `c` more; and if the row has one single link only, at an end, and offline leaves it out, the round trip pays at most `31/10 · o` more than offline pays at the other cuts. -/
structure DoorEndPortRound (N : ℕ) (κ : ℕ → DoorTurnsKind) (o : ℝ) (X : ℕ → Bool → Bool → ℝ) (c : ℕ) (z : ℝ) : Prop where
  base : DoorForcedRoundRow N κ o X 1 c z
  full : ∀ A : ℕ → ℝ, (∀ j < N, DoorForcedEven (κ j) o (X j) (A j)) → z + ((doorTurnsSum DoorTurnsKind.ones N κ 0 : ℝ) + c + 1) * o ≤ ∑ j ∈ Finset.range N, A j + N * (4 / 10000000000 * o)
  aft : doorTurnsSum DoorTurnsKind.ones N κ 0 = 1 → 2 ≤ N → (κ (N - 1)).sort = .one → ∀ A : ℕ → ℝ, A (N - 1) = 0 → (∀ j < N, j ≠ N - 1 → DoorForcedEven (κ j) o (X j) (A j)) → DoorEndPortNear (κ (N - 2)) o (X (N - 2)) (A (N - 2)) →
    z ≤ ∑ j ∈ Finset.range N, A j + 31 / 10 * o + N * (4 / 10000000000 * o)
  fore : doorTurnsSum DoorTurnsKind.ones N κ 0 = 1 → 2 ≤ N → (κ 0).sort = .one → ∀ A : ℕ → ℝ, A 0 = 0 → (∀ j < N, j ≠ 0 → DoorForcedEven (κ j) o (X j) (A j)) → DoorEndPortNear (κ 1).rev o (fun a b => X 1 b a) (A 1) →
    z ≤ ∑ j ∈ Finset.range N, A j + 31 / 10 * o + N * (4 / 10000000000 * o)

/-- A round trip from the other end owes the same. -/
theorem DoorEndPortRound.back {X' : ℕ → Bool → Bool → ℝ} (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a)
    (h : DoorEndPortRound N (doorTurnsBack N κ) o X' c z) : DoorEndPortRound N κ o X c z := by
  have ones := doorTurns_sum_rev (N := N) (κ := κ) DoorTurnsKind.ones fun k => (doorTurns_rev_counts k).1
  have sort : ∀ {κ : DoorTurnsKind}, κ.sort = .one → κ.rev.sort = .one := fun {κ} h => by
    rcases κ with c | v | u
    · cases c <;> simp [DoorTurnsKind.sort, DoorTurnsKind.rev, DoorCutsKind.rev] at h ⊢
    all_goals simp [DoorTurnsKind.sort] at h
  have flip : ∀ {A : ℕ → ℝ} {i : ℕ}, i < N → (∀ j < N, j ≠ i → DoorForcedEven (κ j) o (X j) (A j)) → ∀ j < N, j ≠ N - 1 - i → DoorForcedEven (doorTurnsBack N κ j) o (X' j) (A (N - 1 - j)) := fun {A i} hi hA j hj ne => by
    rw [hX j hj]
    exact (hA (N - 1 - j) (by omega) (by omega)).back
  refine ⟨h.base.back first last N0 hX, fun A hA => ?_, fun s N2 hs A A0 hA near => ?_, fun s N2 hs A A0 hA near => ?_⟩
  · have := h.full (fun j => A (N - 1 - j)) (doorForced_flip_even hX hA)
    rwa [Finset.sum_range_reflect, ones] at this
  · have := h.fore (ones.trans s) N2 (sort hs) (fun j => A (N - 1 - j)) A0 (by simpa using flip (by omega) hA) (by
      rw [hX 1 (by omega)]
      simpa only [doorTurnsBack, doorTurns_rev_rev, show N - 1 - 1 = N - 2 by omega] using near)
    rwa [Finset.sum_range_reflect] at this
  · have := h.aft (ones.trans s) N2 (by unfold doorTurnsBack; rw [show N - 1 - (N - 1) = 0 by omega]; exact sort hs) (fun j => A (N - 1 - j)) (by simp only [show N - 1 - (N - 1) = 0 by omega]; exact A0) (by simpa using flip (i := 0) (by omega) hA) (by
      rw [hX (N - 2) (by omega)]
      simpa only [doorTurnsBack, show N - 1 - (N - 2) = 1 by omega] using near)
    rwa [Finset.sum_range_reflect] at this

/-- A single link and a cut `into` fix the port behind them. -/
theorem doorEndPort_gift {κ : DoorTurnsKind} (h : DoorForcedFore κ.sort) : doorForcedGift κ = 1 := by
  rcases κ with c | v | u
  · cases c <;> simp [DoorForcedFore, DoorTurnsKind.sort] at h
    rfl
  · rfl
  · simp [DoorForcedFore, DoorTurnsKind.sort] at h

/-- **The prices of `doorPackedTurns_round` add up to `DoorEndPortRound`.** -/
theorem doorEndPort_round {C : ℕ → (Bool → Bool → ℝ) → ℝ} {E : ℕ → ℕ} (o0 : 0 < o) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) (hx : ∀ j < N, DoorTurnsNum (κ j) o (X j)) (hC : ∀ j < N, DoorPackedTurnsCut (κ j) o (E j) (C j) ∧ E j ≤ 1)
    (charge : ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsCharge (κ j) (E j) + 1 ≤ (doorTurnsSum DoorTurnsKind.ones N κ 0 : ℤ)) (paid : ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) + 1 ≤ doorTurnsSum doorPackedTurnsAft N κ 0)
    (paid' : 2 ≤ N → (κ (N - 2)).sort = .out → (κ (N - 1)).sort = .one → ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) + 2 ≤ doorTurnsSum doorPackedTurnsAft N κ 0)
    (hc : doorTurnsSum DoorTurnsKind.ones N κ 0 + c = min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0)) : DoorEndPortRound N κ o X c (∑ j ∈ Finset.range N, C j (X j)) := by
  have aft := doorPackedTurns_aft_sum N κ
  have gift := doorForced_gift_ones N κ
  have cs : ∑ j ∈ Finset.range N, ((κ j).ones : ℝ) = doorTurnsSum DoorTurnsKind.ones N κ 0 := by unfold doorTurnsSum; rw [Finset.range_eq_Ico]; push_cast; rfl
  have ct : ∑ j ∈ Finset.range N, ((κ j).turns : ℝ) = doorTurnsSum DoorTurnsKind.turns N κ 0 := by unfold doorTurnsSum; rw [Finset.range_eq_Ico]; push_cast; rfl
  have cp : ∑ j ∈ Finset.range N, (doorPackedTurnsPaid (κ j) (E j) : ℝ) = (∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) : ℕ) := by rw [Finset.range_eq_Ico]; push_cast; rfl
  -- offline leaves out the single link `i`, and there may be one more `o` at another cut
  have lone : ∀ i < N, doorTurnsSum DoorTurnsKind.ones N κ 0 = 1 → (κ i).sort = .one → ∀ (A f : ℕ → ℝ), A i = 0 → (∀ j < N, 0 ≤ f j) → (∀ j < N, j ≠ i → C j (X j) + 2 * ((κ j).ones * o) + (κ j).turns * o + f j ≤ A j + (doorPackedTurnsPaid (κ j) (E j) : ℝ) * o + 4 / 10000000000 * o) → f i = 0 →
      ∑ j ∈ Finset.range N, C j (X j) + (doorTurnsSum DoorTurnsKind.turns N κ 0 : ℝ) * o + ∑ j ∈ Finset.range N, f j ≤ ∑ j ∈ Finset.range N, A j + 4 * o + (∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) : ℕ) * o + 5 / 10000000000 * o + N * (4 / 10000000000 * o) := fun i hi s1 si A f Ai f0 cut fi => by
    have own : C i (X i) + 2 * ((κ i).ones * o) + (κ i).turns * o + f i ≤ A i + (doorPackedTurnsPaid (κ i) (E i) : ℝ) * o + 4 / 10000000000 * o + (6 + 5 / 10000000000) * o := by
      obtain ⟨a, b, hk⟩ : ∃ a b, κ i = .cut (.one a b) := by
        revert si
        cases κ i with
        | cut d => cases d with
          | one a b => exact fun _ => ⟨a, b, rfl⟩
          | _ => intro h; simp [DoorTurnsKind.sort] at h
        | _ => intro h; simp [DoorTurnsKind.sort] at h
      have n := (hx i hi a b (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])).2
      have pr : C i (X i) = 2 * X i a b := by
        rcases (hC i hi).1.1 with h | ⟨h, -⟩
        · exact ((h.1 _ hk).1 a b rfl).2 _
        · rw [hk] at h; simp [DoorTurnsKind.turns] at h
      have e0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (doorPackedTurnsPaid (κ i) (E i))) o0.le
      have on : ((κ i).ones : ℝ) = 1 ∧ ((κ i).turns : ℝ) = 0 := by rw [hk]; simp [DoorTurnsKind.ones, DoorTurnsKind.turns]
      rw [pr, Ai, fi, on.1, on.2]
      unfold fullCutsBand at n
      linarith
    have all := Finset.sum_le_sum fun j (hj : j ∈ Finset.range N) => (show C j (X j) + 2 * ((κ j).ones * o) + (κ j).turns * o + f j ≤ A j + (doorPackedTurnsPaid (κ j) (E j) : ℝ) * o + 4 / 10000000000 * o + (if j = i then (6 + 5 / 10000000000) * o else 0) by
      by_cases e : j = i
      · rw [e, ite_eq_left rfl]; exact own
      · rw [ite_eq_right e, add_zero]; exact cut j (Finset.mem_range.1 hj) e)
    rw [Finset.sum_add_distrib (g := fun j => if j = i then _ else _), Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hi)] at all
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cs, ct, cp, s1] at all
    push_cast at all ⊢
    linarith
  have even : ∀ {A : ℕ → ℝ} {j : ℕ}, j < N → DoorForcedEven (κ j) o (X j) (A j) → _ := fun {A j} hj h => doorPackedTurns_cut_even o0 (hx j hj) (hC j hj).1 h
  -- a cut `into` anywhere gives what is needed
  have done : ∀ i < N, doorTurnsSum DoorTurnsKind.ones N κ 0 = 1 → (κ i).sort = .one → 2 ≤ doorTurnsSum doorForcedGift N κ 0 → ∀ A : ℕ → ℝ, A i = 0 → (∀ j < N, j ≠ i → DoorForcedEven (κ j) o (X j) (A j)) →
      ∑ j ∈ Finset.range N, C j (X j) ≤ ∑ j ∈ Finset.range N, A j + 31 / 10 * o + N * (4 / 10000000000 * o) := fun i hi s1 si g2 A Ai hA => by
    have := lone i hi s1 si A (fun _ => 0) Ai (fun _ _ => le_rfl) (fun j hj ne => by rw [add_zero]; exact even hj (hA j hj ne)) rfl
    have t := doorThrees_cast o0 (show ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) + 1 ≤ doorTurnsSum DoorTurnsKind.turns N κ 0 by omega)
    push_cast at t this
    rw [Finset.sum_const_zero] at this
    linarith
  have two : ∀ i j, i < N → j < N → i ≠ j → doorForcedGift (κ i) + doorForcedGift (κ j) ≤ doorTurnsSum doorForcedGift N κ 0 := fun i j hi hj ne => by
    have := Finset.sum_le_sum_of_subset (s := {i, j}) (t := Finset.Ico 0 N) (f := fun i => doorForcedGift (κ i)) fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht; exact Finset.mem_Ico.2 (by omega)
    rwa [Finset.sum_pair ne] at this
  refine ⟨doorPackedTurns_round_row o0 first last N0 hx hC charge (by omega) hc.ge, fun A hA => ?_, fun s1 N2 hs A A0 hA near => ?_, fun s1 N2 hs A A0 hA near => ?_⟩
  · have a := Finset.sum_le_sum fun j (hj : j ∈ Finset.range N) => even (Finset.mem_range.1 hj) (hA j (Finset.mem_range.1 hj))
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cs, ct, cp] at a
    have g := hc.trans_le (min_le_left _ _)
    have := doorThrees_cast o0 (show ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) + doorTurnsSum DoorTurnsKind.ones N κ 0 + c + 1 ≤ 2 * doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0 by omega)
    push_cast at this a
    linarith
  · by_cases g2 : 2 ≤ doorTurnsSum doorForcedGift N κ 0
    · exact done _ (by omega) s1 hs g2 A A0 hA
    have g3 := two (N - 2) (N - 1) (by omega) (by omega) (by omega)
    rw [doorEndPort_gift (Or.inl hs)] at g3
    have not_fore : ¬ DoorForcedFore (κ (N - 2)).sort := fun h => by rw [doorEndPort_gift h] at g3; omega
    by_cases out : (κ (N - 2)).sort = .out
    · have := lone (N - 1) (by omega) s1 hs A (fun _ => 0) A0 (fun _ _ => le_rfl) (fun j hj ne => by rw [add_zero]; exact even hj (hA j hj ne)) rfl
      have t := doorThrees_cast o0 (show ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) + 1 ≤ doorTurnsSum DoorTurnsKind.turns N κ 0 by have := paid' N2 out hs; omega)
      push_cast at t this
      rw [Finset.sum_const_zero] at this
      linarith
    · obtain ⟨d, hd, hs'⟩ : ∃ d, κ (N - 2) = .cut d ∧ ¬ d.Solo := by
        revert not_fore out
        cases κ (N - 2) with
        | cut d => exact fun h1 _ => ⟨d, rfl, fun ⟨a, b, e⟩ => h1 (Or.inl (by rw [e]; rfl))⟩
        | into v => exact fun h1 _ => absurd (Or.inr rfl) h1
        | out u => exact fun _ h2 => absurd rfl h2
      have pd : doorPackedTurnsPaid (κ (N - 2)) (E (N - 2)) = E (N - 2) := by rw [hd]; simp [doorPackedTurnsPaid, DoorTurnsKind.turns]
      have more : C (N - 2) (X (N - 2)) + o ≤ A (N - 2) + (E (N - 2) : ℝ) * o + 4 / 10000000000 * o := by
        obtain ⟨h1, h2⟩ := (hC (N - 2) (by omega)).1
        have n : DoorCutsNum d o (X (N - 2)) := fun a b m => hx (N - 2) (by omega) a b (by rw [hd]; exact m)
        rcases h1 with h1 | ⟨h1, -⟩
        · have R := (h1.1 _ hd).2 hs' _ n
          exact near d hd hs' _ _ ⟨R.link, R.both, fun h => h.elim⟩ (h2 d hd hs' _ n)
        · rw [hd] at h1; simp [DoorTurnsKind.turns] at h1
      have := lone (N - 1) (by omega) s1 hs A (fun j => if j = N - 2 then o else 0) A0 (fun j _ => by split_ifs <;> linarith) (fun j hj ne => by
        by_cases e : j = N - 2
        · rw [e, ite_eq_left rfl, pd, doorForced_ones hd hs', show (κ (N - 2)).turns = 0 by rw [hd]; rfl]
          push_cast; linarith
        · rw [ite_eq_right e, add_zero]; exact even hj (hA j hj ne)) (ite_eq_right (by omega))
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))] at this
      have t := doorThrees_cast o0 (show ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) ≤ doorTurnsSum DoorTurnsKind.turns N κ 0 by omega)
      push_cast at t this
      linarith
  · have g3 := two 0 (N - 1) (by omega) (by omega) (by omega)
    rw [doorEndPort_gift (Or.inl hs), doorEndPort_gift last] at g3
    exact done 0 N0 s1 hs g3 A A0 hA

end Account

/-! ## The round trip against two closed tours -/

section Tours

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ} {c : ℕ}

omit [DecidableEq V] in
/-- A larger number is enough too. -/
theorem doorEndPort_even_mono {κ : DoorTurnsKind} {x : Bool → Bool → ℝ} {A A' : ℝ} (h : DoorForcedEven κ o x A) (le : A ≤ A') : DoorForcedEven κ o x A' := by
  refine ⟨fun d hd => ⟨fun a b e => ?_, fun hs e π k W => ?_, fun hs e k W => ?_⟩, fun ht => ?_⟩
  · have := (h.cut d hd).one a b e
    constructor <;> linarith
  · linarith [(h.cut d hd).walk hs e π k W]
  · linarith [(h.cut d hd).round hs e k W]
  · have := h.turn ht
    constructor <;> linarith

omit [DecidableEq V] in
/-- **Which rows are tight**: if a row has one single link `i` and no more than one cut that fixes a port on one of its sides, then `i` is at an end. -/
theorem doorEndPort_tight (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (hc : doorTurnsSum DoorTurnsKind.ones N κ 0 + c = min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0)) (N0 : 0 < N) :
    1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + c ∧ ∀ i < N, (κ i).ones ≠ 0 → (κ i).sort = .one ∧ (doorTurnsSum DoorTurnsKind.ones N κ 0 + c = 1 → doorTurnsSum DoorTurnsKind.ones N κ 0 = 1 ∧ (i = 0 ∨ i = N - 1)) := by
  have last' := (doorForced_ends_of first last).2
  have least : ∀ {κ : ℕ → DoorTurnsKind}, DoorForcedFore (κ (N - 1)).sort → 1 ≤ doorTurnsSum doorForcedGift N κ 0 ∧ ∀ i < N, i ≠ N - 1 → doorForcedGift (κ i) = 1 → 2 ≤ doorTurnsSum doorForcedGift N κ 0 := fun {κ} h => by
    refine ⟨?_, fun i hi ne g => ?_⟩
    · have := Finset.single_le_sum (f := fun j => doorForcedGift (κ j)) (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.2 ⟨Nat.zero_le (N - 1), by omega⟩ : N - 1 ∈ Finset.Ico 0 N)
      rwa [doorEndPort_gift h] at this
    · have := Finset.sum_le_sum_of_subset (s := {i, N - 1}) (t := Finset.Ico 0 N) (f := fun i => doorForcedGift (κ i)) fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht; exact Finset.mem_Ico.2 (by omega)
      rwa [Finset.sum_pair ne, g, doorEndPort_gift h] at this
  refine ⟨hc ▸ le_min (least last).1 (least last').1, fun i hi on => ?_⟩
  obtain ⟨a, b, hk⟩ : ∃ a b, κ i = .cut (.one a b) := by
    revert on
    cases κ i with
    | cut d => cases d with
      | one a b => exact fun _ => ⟨a, b, rfl⟩
      | _ => intro h; simp [DoorTurnsKind.ones] at h
    | _ => intro h; simp [DoorTurnsKind.ones] at h
  refine ⟨by rw [hk]; rfl, fun s1 => ?_⟩
  have own : 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 := by
    have := Finset.single_le_sum (f := fun j => (κ j).ones) (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.2 ⟨Nat.zero_le i, hi⟩)
    rwa [show (κ i).ones = 1 by rw [hk]; rfl] at this
  refine ⟨by omega, by_contra fun ends => ?_⟩
  rw [not_or] at ends
  have g1 := (least last).2 i hi ends.2 (by rw [hk]; rfl)
  have g2 := (least last').2 (N - 1 - i) (by omega) (by omega) (by unfold doorTurnsBack; rw [show N - 1 - (N - 1 - i) = i by omega, hk]; rfl)
  have := hc ▸ le_min g1 g2
  omega

variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : ∀ i < N, DoorEndPortCut G p q (κ i) i)

include C T

/-- **A round trip against closed tours**: it keeps `o` if the tour is joined, and else it pays at most `31/10 · o` and `5 / 10^10 · o` for each cut more than offline. -/
theorem doorEndPort_round_even (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (hc : doorTurnsSum DoorTurnsKind.ones N κ 0 + c = min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0))
    (N2 : 2 ≤ N) (hN : N ≤ 15 * 10 ^ 8) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hx : ∀ i < N, DoorTurnsNum (κ i) o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) {z : ℝ} (b : DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c z) :
    ∃ v ≤ 31 / 10 * o + N * (5 / 10000000000 * o), (ClosedJoin (growthNodes N S) (p 0) (p N) μ → v ≤ -o) ∧ z + ∑ i ∈ Finset.range (N + 1), doorInnerLoss o S p q μ i ≤ 2 * ∑ i ∈ Finset.range N, closedOver S μ w i + v := by
  classical
  have o0 : 0 < o := C.frame.pos 0 C.frame.some
  have hN' : (N : ℝ) ≤ 1500000000 := by exact_mod_cast hN
  have small : (N : ℝ) * (5 / 10000000000 * o) ≤ 3 / 4 * o := by nlinarith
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

/-! ## The robot's plans -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o : ℝ}
variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {l r l' r' : ℕ → Bool} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {c : ℕ}

/-- **A walk from `a` to `b` and a round trip from `a`** through a whole row, as `DoorForcedPlans`, where the round trip owes `DoorEndPortRound`. -/
def DoorEndPortPlans (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (κ : ℕ → DoorTurnsKind) (o : ℝ) (l r l' r' : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (c : ℕ) (a b : V) : Prop :=
  (∃ Z : (Sym2 V → ℝ) → ℝ, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedWalkRow N κ o l r (fun j => doorCutsX p q j w) c (Z w)) ∧
      ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) a b (growthNodes N S) fun w => doorThreesParts N l r F R 0 w + Z w) ∧
    ∃ Z : (Sym2 V → ℝ) → ℝ, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c (Z w)) ∧
      ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) a a (growthNodes N S) fun w => doorThreesParts N l' r' F R 0 w + Z w

/-- **The plans from the first part.** -/
theorem doorEndPort_half (K : DoorTurnsLinks G lo hi N p q o κ) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (o0 : 0 < o)
    (hc : doorTurnsSum DoorTurnsKind.ones N κ 0 + c = min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0)) (N0 : 0 < N) (h0 : p 0 = q 0) (hN : p N = q N) (T : DoorTurnsSides N κ true l r) (T' : DoorTurnsSides N κ false l' r') :
    DoorEndPortPlans G lo hi N S p q κ o l r l' r' F R c (p 0) (p N) := by
  obtain ⟨C, E, d1, d2, ⟨d3, d3'⟩, t, D⟩ := doorPackedTurns_round K P subset_rfl o0 first N0 hN T'
  have wide : ∀ {B : Finset V} {a b : V} {C : (Sym2 V → ℝ) → ℝ}, growthNodes N S ⊆ B → GrowthPlan G (growthNodes N S) (GrowthOk G (growthNodes N S) lo hi) a b (growthNodes N S) C → GrowthPlan G B (GrowthOk G B lo hi) a b (growthNodes N S) C :=
    fun {B a b C} hB h => fullCuts_plan_sub h (fun x y hxy => ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩) hB fun w hw x y hxy => hw x y ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩
  obtain ⟨W, -⟩ := doorForced_ahead o0 first N0 h0 (hc.trans_le (min_le_left _ _)) le_rfl (doorPackedTurns_walk K P subset_rfl o0 first last N0 hN T) D
    fun w hw => doorPackedTurns_round_row (X := fun j => doorCutsX p q j w) o0 first last N0 (fun j hj => doorTurns_known K P subset_rfl hj hw) d1 d2 (by have := doorPackedTurns_aft_sum N κ; have := doorForced_gift_ones N κ; omega) hc.ge
  have port0 : ∀ x, doorInnerPort (p 0) (q 0) x = p 0 := fun x => by rw [← h0, doorInner_port_self]
  have d := D false
  unfold DoorCutsRoundTail at d
  rw [port0, port0, doorInner_tail_zero] at d
  refine ⟨W, fun w => ∑ j ∈ Finset.range N, C j (doorCutsX p q j w), fun w hw => doorEndPort_round (X := fun j => doorCutsX p q j w) o0 first last N0 (fun j hj => doorTurns_known K P subset_rfl hj hw) d1 d2 d3 d3' hc, fun B hB => wide hB (d.mono (fun _ h => h) subset_rfl fun w _ => ?_)⟩
  unfold doorCutsRest doorThreesParts; rw [Finset.range_eq_Ico]

/-- **The plans from the last part** are those of the row read from the other end. -/
theorem DoorEndPortPlans.back {a b : V} (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) (T : DoorTurnsSides N κ true l r)
    (h : DoorEndPortPlans G lo hi N (fun j => S (N - j)) (fun j => p (N - j)) (fun j => q (N - j)) (doorTurnsBack N κ) o (fun j => r (N - j)) (fun j => l (N - j)) (fun j => r' (N - j)) (fun j => l' (N - j)) (fun j => F (N - j)) (fun j => R (N - j)) c a b) :
    DoorEndPortPlans G lo hi N S p q κ o l r l' r' F R c a b := by
  obtain ⟨⟨Z, c1, c2⟩, Z', d1, d2⟩ := h
  have nodes := firstLinks_nodes_rev N S
  have parts : ∀ (l r : ℕ → Bool) (w : Sym2 V → ℝ), doorThreesParts N (fun j => r (N - j)) (fun j => l (N - j)) (fun j => F (N - j)) (fun j => R (N - j)) 0 w = doorThreesParts N l r F R 0 w := fun l r w => by
    unfold doorThreesParts
    rw [← Finset.range_eq_Ico, ← growth_sum_rev N fun j => doorInnerMode F R l r j w]
    exact Finset.sum_congr rfl fun j _ => by simp only [doorInnerMode, eq_comm]
  have hX : ∀ w : Sym2 V → ℝ, ∀ j < N, doorCutsX (fun j => p (N - j)) (fun j => q (N - j)) j w = fun a b => doorCutsX p q (N - 1 - j) w b a := fun w j hj => by
    funext a b
    unfold doorCutsX
    rw [Sym2.eq_swap]
    simp only [show N - j = N - 1 - j + 1 by omega, show N - (j + 1) = N - 1 - j by omega]
  rw [nodes] at c1 c2 d1 d2
  exact ⟨⟨Z, fun w hw => .back T first last N0 (hX w) (c1 w hw), fun B hB => (c2 B hB).mono (fun _ h => h) subset_rfl fun w _ => by rw [parts]⟩,
    Z', fun w hw => .back first last N0 (hX w) (d1 w hw), fun B hB => (d2 B hB).mono (fun _ h => h) subset_rfl fun w _ => by rw [parts]⟩

end Plans

/-! ## A row is a part -/

section Rows

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **A row of parts is a part**: at the first cut a single link or two links out of the first part, at the last cut a single link or two links into the last part, between them cuts of all six kinds in any order and number, at most `1.5 · 10^9` cuts in all, next cut `H'` with `(31/10 + 12 N / 10^10) o ≤ 2 H'`. -/
theorem doorEndPort_row {κ : ℕ → DoorTurnsKind} {g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorTurnsLinks G lo hi N p q o κ) (T : ∀ i < N, DoorEndPortCut G p q (κ i) i) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort)
    (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (N2 : 2 ≤ N) (hN : N ≤ 15 * 10 ^ 8) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (grow : (31 / 10 + N * (12 / 10000000000)) * o ≤ 2 * H') :
    ∃ g' Q' F' R', DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' := by
  classical
  have o0 : 0 < o := E.pos 0 E.some
  have N0 : 0 < N := by omega
  have hN' : (N : ℝ) ≤ 1500000000 := by exact_mod_cast hN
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
  have No : (N : ℝ) * o ≤ 1500000000 * o := mul_le_mul_of_nonneg_right hN' o0.le
  have No' : 0 ≤ (N : ℝ) * o := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = N * (1 / 10000000000 * o) := ⟨_, rfl⟩
  have g0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).posg
  -- each pair of a walk and a round trip
  have main : ∀ {Z Z' : (Sym2 V → ℝ) → ℝ}, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedWalkRow N κ o l r (fun j => doorCutsX p q j w) c (Z w)) →
      (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c (Z' w)) → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      (doorThreesParts N l r F R 0 w + Z w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + m) ∧ doorThreesParts N l' r' F R 0 w + Z' w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + m)) ∧
      ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - (o - 6 * m))) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z z', z ≤ 31 / 10 * o + 12 * m ∧ z' ≤ 31 / 10 * o + 12 * m ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z ≤ 0 ∧ z' ≤ 0) ∧
          doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - (o - 6 * m)) ≤ 2 * closedCost (growthNodes N S) μ w + z ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w + z') := by
    intro Z Z' W1 W2 w hw
    have y1 := W1 w hw
    have y2 := W2 w hw
    have rest : ∀ l r, doorThreesParts N l r F R 0 w = ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w := fun l r => by unfold doorThreesParts; rw [Finset.range_eq_Ico]
    rw [rest, rest]
    refine ⟨?_, fun μ U => ?_⟩
    · have caps : ∀ l r, ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := fun l r => by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi' => ?_
        have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
        unfold doorInnerMode
        split_ifs
        exacts [(P i hi').capR w (port_row_sub hi' hw), (P i hi').capF w (port_row_sub hi' hw)]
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
        obtain ⟨x, x1, x2, b⟩ := doorEndPort_round_even D T first last hc N2 hN hne (num w hw) h y2
        have := b2 u v t
        have ap := doorForced_apart D o0
        refine ⟨(∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) + (∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0) - (2 * o - 12 * m), x + m, by linarith, by linarith, fun J => ⟨?_, ?_⟩, by linarith, by linarith⟩
        · obtain ⟨a, b⟩ := D.whole J
          rw [Finset.sum_eq_zero fun i hi' => ite_eq_right (a i (Finset.mem_range.1 hi')), Finset.sum_eq_zero fun i hi' => ite_eq_right (b i (by have := Finset.mem_range.1 hi'; omega))]
          linarith
        · have := x2 J
          linarith
  have m1 := main c1 d1
  have m2 := main c4 d4
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + m, doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - (o - 6 * m),
    fun w => max (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w), fun w => max (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w),
    growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (c3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
    fun B hB => (d3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (d6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => max_le (m1 w hw).1.1 (m2 w hw).1.1, fun w hw => max_le (m1 w hw).1.2 (m2 w hw).1.2⟩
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

end Rows

/-! ## Names for the ports, and the order -/

section Names

variable {V : Type} {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **At a part with one port only two kinds of cuts are possible**: `full` (both links) and, for a single link, `into` behind the part and `out` before it. -/
theorem doorEndPort_kinds {i : ℕ} {m : MissKind} (h : MissCut G p q i m) : (p i = q i → m = .full ∨ m = .into) ∧ (p (i + 1) = q (i + 1) → m = .full ∨ m = .out) := by
  have same : ∀ {j : ℕ} {a a' : V}, GrowthPair p q j a a' → p j = q j → a = a' := fun {j a a'} g e => by rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [e, e.symm]
  constructor <;> intro e <;> cases m with
  | full => exact Or.inl rfl
  | pair =>
    obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := h
    first | exact absurd (same h1 e ▸ h3 : G.Adj a' b) h6 | exact absurd (same h2 e ▸ h3 : G.Adj a b') h5
  | into =>
    obtain ⟨b, b', h1, h2⟩ := h
    first | exact Or.inr rfl | exact absurd (same h1 e ▸ (h2 _ (Or.inl rfl)).1) (h2 _ (Or.inl rfl)).2
  | out =>
    obtain ⟨b, b', h1, h2⟩ := h
    first | exact Or.inr rfl | exact absurd (same h1 e ▸ (h2 _ (Or.inl rfl)).1) (h2 _ (Or.inl rfl)).2
  | one =>
    obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := h
    first | exact absurd (same h1 e ▸ h3 : G.Adj a' b) h5 | exact absurd (same h2 e ▸ h3 : G.Adj a b') h4
  | three =>
    obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, h6⟩ := h
    first | exact absurd (same h1 e ▸ h4 : G.Adj a' b') h6 | exact absurd (same h2 e ▸ h5 : G.Adj a' b') h6

/-- **A name for every cut** of a row with two or more cuts, if the names `f` of the ports join like to like at a pair. -/
theorem doorEndPort_named {i : ℕ} {m : MissKind} {f : ℕ → Bool} (c : MissCut G p q i m) (hf : m = .pair → ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ a = b) (ne : p i ≠ q i ∨ p (i + 1) ≠ q (i + 1)) :
    ∃ κ : DoorTurnsKind, (∀ a b, κ.mask a b = true → G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))) ∧
      DoorEndPortCut G (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ i ∧ (p i = q i → DoorForcedAft κ.sort) ∧ (p (i + 1) = q (i + 1) → DoorForcedFore κ.sort) := by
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
    refine ⟨.cut (.one (a ^^ f i) (b ^^ f (i + 1))), fun a' b' e => ?_, Or.inl ⟨⟨fun a' b' e a'' b'' ad => ?_, fun hs => absurd ⟨_, _, rfl⟩ hs, fun hs => absurd ⟨_, _, rfl⟩ hs⟩, fun ht => absurd ht (by simp [DoorTurnsKind.turns])⟩, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    · simp only [DoorTurnsKind.mask, DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at e
      rw [e.1, e.2]
      simpa using h3
    · simp only [DoorTurnsKind.wide] at e
      cases e
      simp only [doorInner_port_xor] at ad ⊢
      simpa using h4 _ _ (po _ _) (po _ _) ad
  · rw [not_or, not_or] at one
    -- a cut between two parts with two ports
    have inner : ∀ {κ : DoorTurnsKind}, κ.ones = 0 → p i ≠ q i → p (i + 1) ≠ q (i + 1) → (∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ κ.mask a b = true) →
        ∃ κ : DoorTurnsKind, (∀ a b, κ.mask a b = true → G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))) ∧
          DoorEndPortCut G (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ i ∧ (p i = q i → DoorForcedAft κ.sort) ∧ (p (i + 1) = q (i + 1) → DoorForcedFore κ.sort) := fun {κ} h1 n1 n2 h => by
      refine ⟨κ, fun a b => (h a b).2, Or.inl ⟨⟨fun a b e => absurd ⟨a, b, e⟩ (shut h1), fun _ a b ad => ?_, fun _ => ⟨fun e => n1 ((ports i).1 e), fun e => n2 ((ports (i + 1)).1 e)⟩⟩, fun _ a b ad => ?_⟩, fun e => absurd e n1, fun e => absurd e n2⟩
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
        exact ⟨.out true, fun a b _ => adj a b, Or.inr (Or.inl ⟨(ports i).2 n1, fun e => n2 ((ports (i + 1)).1 e), true, rfl⟩), fun _ => Or.inr rfl, fun e => absurd e n2⟩
      · by_cases n2 : p (i + 1) = q (i + 1)
        · exact ⟨.into true, fun a b _ => adj a b, Or.inr (Or.inr ⟨fun e => n1 ((ports i).1 e), (ports (i + 1)).2 n2, true, rfl⟩), fun e => absurd e n1, fun _ => Or.inr rfl⟩
        · exact inner (κ := .cut .full) rfl n1 n2 fun a b => ⟨fun _ => rfl, fun _ => adj a b⟩
    | pair => exact inner (κ := .cut .pair) rfl (fun e => by simpa using k1 e) (fun e => by simpa using k2 e) fun a b => (hf rfl a b).trans (by simp [DoorTurnsKind.mask, DoorCutsKind.mask])
    | three =>
      obtain ⟨κ, h⟩ := doorCuts_named_three (f := f) c
      rcases h with ⟨h, -⟩ | ⟨h, h'⟩
      · simp at h
      · obtain ⟨u, v, rfl⟩ : κ.Tri := by simpa using h
        exact inner (κ := .cut (.three u v)) rfl (fun e => by simpa using k1 e) (fun e => by simpa using k2 e) h'
    | into =>
      obtain ⟨v, h⟩ := doorTurns_named.1 c
      exact inner (κ := .into v) rfl (fun e => one.1 ⟨rfl, e⟩) (fun e => by simpa using k2 e) h
    | out =>
      obtain ⟨u, h⟩ := doorTurns_named.2 c
      exact inner (κ := .out u) rfl (fun e => by simpa using k1 e) (fun e => one.2.1 ⟨rfl, e⟩) h

variable [DecidableEq V]

/-- **A row is a part if its parts are**, with no condition on its cuts: from `2` to `1.5 · 10^9` cuts, and `(31/10 + 12 N / 10^10) o ≤ 2 H'`; `Ord` may be any order. -/
theorem doorEndPort_layout_any {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (N9 : N ≤ 15 * 10 ^ 8) (long : 2 ≤ N) (grow : (31 / 10 + N * (12 / 10000000000)) * o ≤ 2 * H')
    (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) : DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  classical
  have E := X.frame
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have E' := doorInner_frame E f
  have h' : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (H i) := fun i hi' => by
    cases f i
    exacts [h i hi', (h i hi').flip]
  choose! g Q F R P PQ using h'
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have two : ∀ i, 0 < i → i < N → doorInnerPort (p i) (q i) (f i) ≠ doorInnerPort (p i) (q i) !f i := fun i i0 i1 e => X.two i i0 i1 (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm])
  have named : ∀ i, ∃ κ : DoorTurnsKind, i < N → (∀ a b, κ.mask a b = true → G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))) ∧
      DoorEndPortCut G (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ i ∧ (p i = q i → DoorForcedAft κ.sort) ∧ (p (i + 1) = q (i + 1) → DoorForcedFore κ.sort) := fun i => by
    by_cases hi' : i < N
    · obtain ⟨κ, hκ⟩ := doorEndPort_named (E.cut i hi') (hf i hi') (by
        rcases Nat.eq_zero_or_pos i with rfl | i0
        exacts [Or.inr (X.two 1 (by omega) (by omega)), Or.inl (X.two i i0 hi')])
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨.cut .pair, fun a => absurd a hi'⟩
  choose κ hκ using named
  have K : DoorTurnsLinks G lo hi N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) o κ := by
    refine ⟨fun i hi' a b m => ?_, fun i hi' a b => ?_⟩ <;> simp only [doorInner_port_xor]
    · exact (hκ i hi').1 a b m
    · exact fun hab => ⟨E.low i hi' _ _ (po _ _) (po _ _) hab, X.high i hi' _ _ (po _ _) (po _ _) hab⟩
  obtain ⟨g', Q', F', R', Y⟩ := doorEndPort_row E' K (fun i hi' => (hκ i hi').2.1) ((hκ 0 (by omega)).2.2.1 E.first) ((hκ (N - 1) (by omega)).2.2.2 (by rw [show N - 1 + 1 = N by omega]; exact E.last)) P long N9 two ⟨PQ 0 (Nat.zero_le _) E'.first, PQ N le_rfl E'.last⟩ grow
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  have ne : p 0 ≠ p N := fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).memp) (e ▸ (eN ▸ (P N le_rfl).memp))
  simp only [e0, eN] at Y
  exact ⟨g', Q', F', R', Y, fun e => absurd e ne⟩

end Names

section Orders

/-- **The order of the cuts** `0, …, M` of a row: an order of `EstimatesDoorPackedTurns`, or **any cuts at all**, from two to `5 · 10^8`.  At the ends the parts have one port, so the first cut is `full` or `into` and the last one `full` or `out` (`doorEndPort_kinds`). -/
def DoorEndPortOrder (M : ℕ) (k : ℕ → MissKind) : Prop := DoorPackedTurnsOrder M k ∨ (1 ≤ M ∧ M + 1 ≤ 5 * 10 ^ 8)

/-- **A row with the order `DoorEndPortOrder` is a part if its parts are**, for growth at least `2 (1 + 10^-10)`. -/
theorem doorEndPort_layout {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}
    (X : DoorPairsLayout DoorEndPortOrder G lo hi N S p q H o k H') (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) : DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  rcases X.order with old | ⟨-, N9⟩
  · exact doorPackedTurns_layout { X with order := old } long grow h
  · have o0 := X.frame.pos 0 X.frame.some
    have hN : (N : ℝ) ≤ 500000000 := by exact_mod_cast (by omega : N ≤ 500000000)
    have b := (doorWalks_band o0).1
    exact doorEndPort_layout_any X (by omega) long (by nlinarith) h

/-- **The steps to every depth hold for `DoorEndPortOrder`.** -/
theorem doorEndPort_sound : DoorForcedSound DoorEndPortOrder :=
  ⟨fun X long grow ih => doorEndPort_layout X long grow ih, fun k => ⟨fun h => h.elim (doorPackedTurns_sound.one k).1 fun h => absurd h.1 (by omega), fun h => Or.inl ((doorPackedTurns_sound.one k).2 h)⟩⟩

/-- **Every nested row of any depth is a part**: the rows have the order `DoorEndPortOrder`, and the growth is at least `2 (1 + 10^-10)`. -/
theorem doorEndPort_nest {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ} (h : DoorShortNest DoorEndPortOrder G lo hi S p q H) : DoorInnerGood G lo hi S p q H := doorForced_nest_of doorEndPort_sound h

/-- **Trees of rows of any depth, with the order `DoorEndPortOrder` in every row**; the growth is at least `2 (1 + 10^-10)`.
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorEndPort_tree {o : ℝ} {X : GrowthBox} (h : DoorShortTree DoorEndPortOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorForced_tree_of doorEndPort_sound h

/-- **Levels of every depth.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`; the constant does not depend on `n`. -/
theorem doorEndPort_levels {X : GrowthBox} {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorEndPortOrder o n X) : FullCutsSolved n X := doorForced_levels_of doorEndPort_sound h0 h1 h

/-- **Boxes of all levels**: `Y (n + 1)` is a row of `ℓ n` copies of `Y n` with any allowed cuts `κ n`.  All of them are solved with the same constant. -/
theorem doorEndPort_exists {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (κ : ℕ → ℕ → MissKind) (hℓ : ∀ n, 1 ≤ ℓ n ∧ DoorPairsPattern DoorEndPortOrder (ℓ n) (κ n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (κ n)) ∧ ∀ n, DoorPairsLevels DoorEndPortOrder o n (Y n) ∧ FullCutsSolved n (Y n) := doorForced_exists_of doorEndPort_sound h0 h1 ℓ κ hℓ

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorEndPort_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorShortTree DoorEndPortOrder o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := doorForced_no_family_of doorEndPort_sound h

end Orders

/-! ## Which rows are allowed -/

section Patterns

variable {z : ℕ → MissKind} {M : ℕ}

/-- **All rows are allowed**: every word of kinds of cuts that a row of boxes can have, with two or more cuts and at most `5 · 10^8`. -/
theorem doorEndPort_pattern (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (first : z 0 = .full ∨ z 0 = .into) (last : z M = .full ∨ z M = .out) : DoorPairsPattern DoorEndPortOrder M z := by
  refine ⟨fun i hi' => ?_, Or.inr ⟨M1, hM⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact first.imp id fun h => Or.inl ⟨h, by omega⟩
  · rcases hi'.eq_or_lt with rfl | t
    exacts [last.imp id fun h => Or.inr (Or.inl ⟨h, i0⟩), Or.inr (Or.inr (Or.inr ⟨i0, t⟩))]

/-- **Nothing is lost**: every order of `EstimatesDoorPackedTurns` is allowed here. -/
theorem doorEndPort_of_packed {k : ℕ → MissKind} (h : DoorPairsPattern DoorPackedTurnsOrder M k) : DoorPairsPattern DoorEndPortOrder M k := ⟨h.1, Or.inl h.2⟩

/-- **What was allowed before**: rows of two or more cuts with a single link at both ends only. -/
theorem doorEndPort_old {k : ℕ → MissKind} (M1 : 1 ≤ M) (h : DoorPackedTurnsOrder M k) : k 0 = .into ∧ k M = .out := by
  rcases h with (((((⟨h, -⟩ | ⟨-, -, a, b, -⟩) | ⟨-, -, a, b, -⟩) | ⟨-, -, a, b, -⟩) | ⟨-, -, a, b, -⟩) | ⟨-, -, a, b, -⟩) | ⟨-, -, a, b⟩
  · omega
  all_goals exact ⟨a, b⟩

/-- **Every row with a full cut at an end is new** in this chain of files: it is allowed here and not in `DoorPackedTurnsOrder`. -/
theorem doorEndPort_new (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (first : z 0 = .full ∨ z 0 = .into) (last : z M = .full ∨ z M = .out) (full : z 0 = .full ∨ z M = .full) :
    DoorPairsPattern DoorEndPortOrder M z ∧ ¬ DoorPairsPattern DoorPackedTurnsOrder M z :=
  ⟨doorEndPort_pattern M1 hM first last, fun h => by
    obtain ⟨a, b⟩ := doorEndPort_old M1 h.2
    rcases full with e | e
    · rw [a] at e; cases e
    · rw [b] at e; cases e⟩

/-- **Any rows at every depth**: at level `n` all cuts `z n` are arbitrary, and so is their number `ℓ n + 1`; the boxes are solved for every `n` with the same constant. -/
theorem doorEndPort_all_levels {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n ∧ ℓ n + 1 ≤ 5 * 10 ^ 8) (z : ℕ → ℕ → MissKind)
    (first : ∀ n, z n 0 = .full ∨ z n 0 = .into) (last : ∀ n, z n (ℓ n) = .full ∨ z n (ℓ n) = .out) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (z n)) ∧ ∀ n, FullCutsSolved n (Y n) := by
  obtain ⟨Y, a, b, c⟩ := doorEndPort_exists h0 h1 ℓ z fun n => ⟨(hℓ n).1, doorEndPort_pattern (hℓ n).1 (hℓ n).2 (first n) (last n)⟩
  exact ⟨Y, a, b, fun n => (c n).2⟩

end Patterns

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorEndPort
