module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorCutsHeavy

@[expose] public section

/-!
# Online exploration, variant `estimates`: rows of any number of cuts of any kinds between single links, and nests with bounded growth, at `ϑ = 2`

Hub task #8095 (continues #8076, `EstimatesDoorCutsHeavy`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

*Growth* is the factor from the lower end `o` of the cuts of a row to the lower end of the cuts beside that row.  The words for cuts are those of `EstimatesDoorForced` and `EstimatesDoorEndPort`.  "A part" means a part for `DoorCutsAnyCosts` of `EstimatesDoorCutsAny`.

## Answers to the items of the task

1. **Item (1): yes, it is a part.**  A row with one kind (full, or three links) at every inner cut between single links is a part at growth `19/9`, for every number of cuts (`doorCutsBare_links`, `doorCutsBare_one_kind`).
2. **Item (2): yes too**, for `into` and for `out`, by the same theorems.  In fact the kinds and their order are free: `one`, pairs, `into` before `out`, everything mixed.
3. **Item (3): growth `19/9` is not needed.**  Growth `9/5` is enough above a row, and `2 + 10^-8` above a single link (`doorCutsBare_every`, `doorCutsBare_all_levels`).  `9/5` is a field of `MissFrame`, and it is not asked here whether less would do.

These answers are for growth up to `10^7` (links in the parts: `o ≤ 3 · 10^8 · lo`).  For longer jumps see "Not covered".

## Results

* **A row whose parts leave room is a part** (`doorCutsBare_row`, `doorCutsBare_layout`), for `N ≥ 2` cuts of any kinds.  The *room* of a part is a number `t` with `price + |Q| + t ≤ 10^11 g` for its gain `g` (`DoorCutsBareCosts`).  A row pays (`DoorCutsBarePays`) if
  * it has at most `3 · 10^8` cuts; then it leaves the room `5 · 10^9 o` at least; or
  * it has at most `5 · 10^8` cuts and the next cut is at least `19/10 o`; or
  * its parts leave the room `120 o` for each cut, in sum.
* **Every tree with growth between `9/5` and `10^7`** (`2 + 10^-8` at least above single links) and at least two cuts in each row consists of parts, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it (`doorCutsBare_every`).  Nothing else is asked: not the number of cuts, not their kinds, not the depth.
* **What is left is smaller than before** (`doorCutsBare_rest`).  `DoorCutsBareNest` contains the nests of `EstimatesDoorCutsHeavy` (`old`) and rows with `DoorCutsManyOrder` over the new parts (`many`).  At growth `19/9` a row outside has more than `5 · 10^8` cuts, *and* its parts leave less than `120 o` of room for each cut.  The rows of items (1) and (2) are taken out, and were not covered before (`doorCutsBare_new`).

So no family of such instances proves row E2 at `ϑ = 2` (`doorCutsBare_no_family`).

## Why it works

Take `o = 1`.  In the comparisons with the tours offline the row loses at most `5 / 10^10` for each cut, and in the caps it needs `15 / 10^11` for each cut.  Both together are paid by `120 / 10^11` for each cut.

*Single links gain far more.*  A link with the interval `[x, 2 x]` beside cuts of weight `1` can have the gain `g = min(x, 2 - 4 x)`, up to `10^-10`.  At growth `19/9` this is `2/19`, for each part.  The older files gave a link the gain `2 / 10^11 · hi` only, which is enough for the link but leaves nothing for the row.

*Short rows gain far more too.*  A row of at most `3 · 10^8` cuts may add `m = 1/10` to the gain of its parts, where the older files took `2 N / 10^10`.  This leaves the room `5 · 10^9`.

*The order of the cuts does not matter.*  The number of the row differs from a difference of two sums of numbers `Q_i` by at most `6 N`.  The caps of the parts contain `|Q_i|` already.  `EstimatesDoorCutsHeavy` paid for the cuts from `|Q_i|` itself, so the `Q_i` had to cancel, which needs an order.  Here the room pays.

*Growth.*  With this payment `m` may be negative, and then two closed tours offline save at most `31/10`, which is below `2 · 9/5`.

No computation, search or simulation was used, neither in the proofs nor to find them.
The proof of `doorCutsBare_row` follows `doorCutsHeavy_row`, that of `doorCutsBare_layout` follows `doorCutsHeavy_layout`, that of `doorCutsBare_link` follows `doorInner_link`, and those about copies, trees and instances follow the ones of the same names in `EstimatesDoorCutsHeavy`.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) the invariant with room; parts with it | `DoorCutsBareCosts`, `DoorCutsBareGood` | definitions |
| (none) first facts on them | `DoorCutsBareGood.flip`, `DoorCutsBareGood.less`, `DoorCutsBareGood.any`, `DoorCutsBareGood.inner`, `doorCutsBare_of_any` | PROVED (hypotheses: `DoorCutsBareGood`; `t' ≤ t` for the second, `t ≥ 0` for the third; `DoorCutsAnyGood` for the last) |
| (none) **one link leaves much room** | `doorCutsBare_link` | PROVED (hypotheses: the link is there, `0 < lo ≤ hi ≤ 2 (1 + 10^-10) lo`, `0 ≤ t ≤ 99999999994 lo`, `t + 6 lo + 2 · 10^11 hi ≤ 2 · 10^11 H`) |
| (none) two choices of crossed parts | `doorCutsBare_aim` | PROVED (no hypotheses) |
| (none) **a row whose parts leave room is a part** | `doorCutsBare_row` | PROVED (hypotheses: `MissFrame`, `DoorTurnsLinks`, `DoorEndPortCut` at each cut, the kinds of the first and the last cut, parts with `DoorCutsBareCosts`, `N ≥ 2`, inner parts with two ports, `Q = 0` at both ends, `t' ≥ 0`, the four conditions of `DoorCutsBarePays` on `m`) |
| (none) what a row needs | `DoorCutsBarePays` | definition |
| (none) short rows; long rows; parts with the room `250 o` | `doorCutsBare_pays_short`, `doorCutsBare_pays_mid`, `doorCutsBare_pays_long`, `doorCutsBare_pays_all` | PROVED (hypotheses: `o > 0`; `N ≤ 3 · 10^8`, growth `9/5`, `t' ≤ 5 · 10^9 o + T`; `N ≤ 5 · 10^8`, growth `19/10`, `t' ≤ 2.5 · 10^9 o + T`; growth `9/5`, `120 N o + t' ≤ T`; growth `9/5`, `250 M o ≤ T`, `t' ≤ 2.5 · 10^9 o`) |
| (none) **what is left** | `doorCutsBare_rest` | PROVED (hypotheses: `o > 0`, `T ≥ 0`, next cut at least `19/10 o`, the row does not pay with `t' = 0`) |
| (none) **the same for the layout of `EstimatesDoorPairs`** | `doorCutsBare_layout` | PROVED (hypotheses: `DoorPairsLayout` with any order, `N ≥ 2`, parts `DoorCutsBareGood` with the bounds of the layout, `t' ≥ 0`, `DoorCutsBarePays`) |
| (none) **a row between single links, any number of cuts, any kinds** | `doorCutsBare_links` | PROVED (hypotheses: `DoorPairsLayout` with any order, `N ≥ 2`, single nodes at both ends, inner parts that are one link with `lo ≤ hi ≤ 2 (1 + 10^-10) lo`, `hi ≤ (1 - 10^-8) o`, `o ≤ 3 · 10^8 lo`) |
| (none) nested rows; trees of boxes | `DoorCutsBareNest`, `DoorCutsBareTree` | definitions |
| (none) **nested rows are parts** | `doorCutsBare_nest` | PROVED (hypothesis: `DoorCutsBareNest`) |
| (none) ports; copies | `DoorCutsBareNest.mem`, `DoorCutsBareNest.copy` | PROVED (hypothesis: `DoorCutsBareNest`; for the second the copy has the same links and intervals) |
| (none) the room of the parts of a row of boxes | `doorCutsBareAt` | definition |
| (none) its values and its sum | `doorCutsBare_at_end`, `doorCutsBare_at_part`, `doorCutsBare_at_nonneg`, `doorCutsBare_at_sum` | PROVED (hypotheses: no inner part for the first, `t ≥ 0` for the third, none for the others) |
| (none) older trees; their nested rows; a link of factor `2` | `DoorCutsBareTree.pairs`, `DoorCutsBareTree.box`, `doorCutsBare_span` | PROVED (hypothesis: `DoorCutsBareTree`; for the first also `H ≤ H₁`; for the last `DoorCutsHeavyTree`) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorCutsBare_tree` | PROVED (hypothesis: `DoorCutsBareTree`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsBare_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) trees with a range for the growth only | `DoorCutsBarePlain` | definition |
| (none) **they are trees of parts, with that ratio** | `DoorCutsBarePlain.tree`, `doorCutsBare_every` | PROVED (hypothesis: `DoorCutsBarePlain`, which contains at least two cuts in each row and the range of the growth; the next cut is in that range) |
| (none) **one kind at every inner cut between links `[9/19, 18/19]`** | `doorCutsBare_one_kind` | PROVED (hypotheses: `M ≥ 1`, the kind is full, three, `into` or `out`; full cuts at both ends) |
| (none) **these rows are new** | `doorCutsBare_new` | PROVED (hypotheses: more than `5 · 10^8` cuts, the kind as before) |
| (none) the boxes of the levels | `doorCutsBareLevel` | definition |
| (none) **every depth, every length, every pattern** | `doorCutsBare_all_levels` | PROVED (hypotheses: `o 0 > 0`, `(2 + 10^-8) o 0 ≤ o 1`, `9/5 o (n+1) ≤ o (n+2)`, `o (n+1) ≤ 10^7 o n`, `ℓ n ≥ 1`, `DoorPairsPattern DoorManyCutsAny (ℓ n) (z n)` for all `n`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- **Long rows whose parts leave little room**: more than `5 · 10^8` cuts (`3 · 10^8` if the next cut is below `19/10 o`), not in `DoorCutsManyOrder`, not in a nest of `EstimatesDoorCutsHeavy`, and parts with less than the room `120 o` for each cut in sum.
  Then almost all parts are far lighter than the cuts (growth above `10^7`), or are links with an upper end above `(1 - 10^-8) o`, or are known as parts only through `old` or `many`, which give the room `0`.  Single links with `o > 3 · 10^8 lo` at almost every part are a case.  Neither a proof nor a row of this sort that is not a part is given.
- Rows that pay by the numbers `|Q_i|` (`DoorCutsHeavyFits`) over parts that are parts only in this file.
- Growth below `9/5` above a row, and between `2 (1 - 4 · 10^-11)` and `2 + 10^-8` above a single link in long rows.  Below that a single link is no part (`doorCutsBound_link_iff`).  It is not shown that `9/5` is needed.
- Parts that satisfy `DoorInnerCosts` but not the stronger caps, as parts of these rows.
- Rows of one cut, but for a single link between two nodes.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constants `2 - 1/(1.5 · 10^11)`, `120`, `250`, `3 · 10^8`, `5 · 10^8`, `10^7`, `10^-8`, `9/5` and `19/10` are not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsBare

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
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsHeavy

/-! ## The invariant, with the room that a part leaves in its caps -/

section Costs

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **What a part costs, and the room it leaves**: `DoorInnerCosts`, and `10^11` times the gain `g` pays for the price, for `|Q|` and for `t` more.  With `t = 0` this is `DoorCutsAnyCosts`. -/
structure DoorCutsBareCosts (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H t g Q : ℝ) (F R : (Sym2 V → ℝ) → ℝ) : Prop where
  costs : DoorInnerCosts G lo hi S p q H g Q F R
  num : |Q| + t ≤ 100000000000 * g
  walk : ∀ w, GrowthOk G S lo hi w → F w + |Q| + t ≤ 100000000000 * g
  tour : ∀ w, GrowthOk G S lo hi w → R w + |Q| + t ≤ 100000000000 * g

/-- A part that leaves the room `t`, with some numbers; a part with one port has `Q = 0`. -/
def DoorCutsBareGood (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H t : ℝ) : Prop := ∃ g Q F R, DoorCutsBareCosts G lo hi S p q H t g Q F R ∧ (p = q → Q = 0)

variable {S : Finset V} {p q : V} {H t : ℝ}

theorem DoorCutsBareGood.flip (h : DoorCutsBareGood G lo hi S p q H t) : DoorCutsBareGood G lo hi S q p H t := by
  obtain ⟨g, Q, F, R, P, e⟩ := h
  exact ⟨g, Q, F, R, ⟨P.costs.flip, P.num, P.walk, P.tour⟩, fun a => e a.symm⟩

omit [DecidableEq V] in
/-- Less room is left too. -/
theorem DoorCutsBareGood.less {t' : ℝ} (h : DoorCutsBareGood G lo hi S p q H t) (l : t' ≤ t) : DoorCutsBareGood G lo hi S p q H t' := by
  obtain ⟨g, Q, F, R, P, e⟩ := h
  exact ⟨g, Q, F, R, ⟨P.costs, by linarith [P.num], fun w hw => by linarith [P.walk w hw], fun w hw => by linarith [P.tour w hw]⟩, e⟩

omit [DecidableEq V] in
/-- **A part that leaves room is a part for the older invariant.** -/
theorem DoorCutsBareGood.any (h : DoorCutsBareGood G lo hi S p q H t) (t0 : 0 ≤ t) : DoorCutsAnyGood G lo hi S p q H := by
  obtain ⟨g, Q, F, R, P, e⟩ := h.less t0
  exact ⟨g, Q, F, R, ⟨P.costs, by linarith [P.num], fun w hw => by linarith [P.walk w hw], fun w hw => by linarith [P.tour w hw]⟩, e⟩

omit [DecidableEq V] in
theorem DoorCutsBareGood.inner (h : DoorCutsBareGood G lo hi S p q H t) : DoorInnerGood G lo hi S p q H := by
  obtain ⟨g, Q, F, R, P, e⟩ := h
  exact ⟨g, Q, F, R, P.costs, e⟩

omit [DecidableEq V] in
/-- The older parts are parts with the room `0`. -/
theorem doorCutsBare_of_any (h : DoorCutsAnyGood G lo hi S p q H) : DoorCutsBareGood G lo hi S p q H 0 := by
  obtain ⟨g, Q, F, R, P, e⟩ := h
  exact ⟨g, Q, F, R, ⟨P.costs, by linarith [P.num], fun w hw => by linarith [P.walk w hw], fun w hw => by linarith [P.tour w hw]⟩, e⟩

/-- **One link leaves much room**, if its upper end is a little below the next cut: it may gain up to its lower end and up to twice what is missing to the next cut (`g = Q = (t + 6 lo) / 10^11`). -/
theorem doorCutsBare_link {a b : V} (hab : G.Adj a b) (l0 : 0 < lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * lo s(a, b)) (t0 : 0 ≤ t) (ht : t ≤ 99999999994 * lo s(a, b))
    (hH : t + 6 * lo s(a, b) + 200000000000 * hi s(a, b) ≤ 200000000000 * H) : DoorCutsBareGood G lo hi {a, b} a b H t := by
  have P := doorInner_link hab l0 le_rfl h2 (le_refl (2 * fullCutsBand * lo s(a, b)))
  have ne := hab.ne
  have num : ∀ {w}, GrowthOk G {a, b} lo hi w → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ hi s(a, b) := fun hw => hw a b ⟨hab, P.memp, P.memq⟩
  have cost : ∀ {μ} (w : Sym2 V → ℝ), ClosedUse G {a, b} a b μ → closedCost {a, b} μ w = μ s(a, b) * w s(a, b) ∧ closedDeg {a, b} μ a = μ s(a, b) := fun {μ} w U => by
    have z1 := oneSidedNest_loop U P.memp
    have z2 := oneSidedNest_loop U P.memq
    constructor
    · unfold closedCost
      rw [Finset.sum_pair ne, Finset.sum_pair ne, Finset.sum_pair ne, z1, z2, Sym2.eq_swap (a := b) (b := a)]; push_cast; ring
    · unfold closedDeg; rw [Finset.sum_pair ne, z1, zero_add]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (t + 6 * lo s(a, b)) / 100000000000 := ⟨_, rfl⟩
  have hg' : 100000000000 * g = t + 6 * lo s(a, b) := by rw [hg]; ring
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have aQ : |g| = g := abs_of_nonneg g0
  have wide : hi s(a, b) ≤ 21 / 10 * lo s(a, b) := by unfold fullCutsBand at h2; linarith
  refine ⟨g, g, fun w => w s(a, b), fun w => 2 * w s(a, b), ⟨⟨P.memp, P.memq, g0, P.thru, P.back, P.loop, P.pool, fun w hw μ U e => ?_, fun w hw μ U e J => ?_, fun w hw μ U e => ?_, fun w hw => ?_, fun w hw => ?_⟩, ?_, fun w hw => ?_, fun w hw => ?_⟩, fun e => absurd e ne⟩
  · have n := num hw
    have := (P.odd w hw μ U e).2
    constructor <;> linarith
  · have n := num hw
    obtain ⟨c, d⟩ := cost w U
    rw [d] at e
    have some : μ s(a, b) ≠ 0 := fun z => by
      have := (P.even w hw μ U (by rw [d]; exact e) J).2
      rw [c, z] at this
      push_cast at this
      linarith
    have := doorInner_times (x := w s(a, b)) (show 2 ≤ μ s(a, b) by obtain ⟨m, hm⟩ := e; omega) (by linarith)
    push_cast at this
    rw [c]
    constructor <;> linarith
  · have n := num hw
    have : 0 ≤ closedCost {a, b} μ w := by rw [(cost w U).1]; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    constructor <;> linarith
  · have n := num hw; linarith
  · have n := num hw; linarith
  · rw [aQ]; linarith
  · have n := num hw; rw [aQ]; linarith
  · have n := num hw; rw [aQ]; linarith

end Costs

/-! ## A row whose parts leave room -/

/-- Two choices of the parts that are crossed differ by at most the sum of all numbers. -/
theorem doorCutsBare_aim (N : ℕ) (Q : ℕ → ℝ) (l r l' r' : ℕ → Bool) : |doorInnerAim N Q l r - doorInnerAim N Q l' r'| ≤ ∑ i ∈ Finset.range (N + 1), |Q i| := by
  unfold doorInnerAim
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **A row whose parts leave room is a part, for any number of cuts from `2` on and cuts of any kinds.**  `m` is what the row adds to the gain of its parts; it may be negative.
The row loses at most `5 / 10^10 · o` for each cut in the comparisons and needs `15 o` for each cut in the caps (`pays`); `room` keeps the split tours below the next cut `H'`.  The proof follows `doorCutsHeavy_row`. -/
theorem doorCutsBare_row {κ : ℕ → DoorTurnsKind} {t g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {m t' : ℝ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorTurnsLinks G lo hi N p q o κ) (T : ∀ i < N, DoorEndPortCut G p q (κ i) i) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort)
    (P₀ : ∀ i ≤ N, DoorCutsBareCosts G lo hi (S i) (p i) (q i) (H i) (t i) (g i) (Q i) (F i) (R i)) (N2 : 2 ≤ N) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0)
    (t0 : 0 ≤ t') (low : -(N * o) ≤ m) (small : m + 5 / 10000000000 * (N * o) ≤ o) (room : 31 / 10 * o + 2 * (m + 5 / 10000000000 * (N * o)) ≤ 2 * H') (pays : 15 * (N * o) + t' ≤ 100000000000 * m + ∑ i ∈ Finset.range (N + 1), t i) :
    ∃ g' Q' F' R', DoorCutsBareCosts G lo hi (growthNodes N S) (p 0) (p N) H' t' g' Q' F' R' := by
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
  have cap : 9 / 5 * o ≤ H' := E.cap 0 E.some
  have room' : 31 / 10 * o + (m + 5 / 10000000000 * (N * o)) ≤ 2 * H' := by
    rcases le_total 0 (m + 5 / 10000000000 * (N * o)) with h | h <;> linarith
  -- each pair of a walk and a round trip
  have main : ∀ {Z Z' : (Sym2 V → ℝ) → ℝ}, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedWalkRow N κ o l r (fun j => doorCutsX p q j w) c (Z w)) →
      (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorEndPortRound N κ o (fun j => doorCutsX p q j w) c (Z' w)) → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      (doorThreesParts N l r F R 0 w + Z w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| - ∑ i ∈ Finset.range (N + 1), t i + 9 * (N * o) ∧ doorThreesParts N l' r' F R 0 w + Z' w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| - ∑ i ∈ Finset.range (N + 1), t i + 9 * (N * o)) ∧
      ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - o + (m + 5 / 10000000000 * (N * o)))) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z z', z ≤ 31 / 10 * o + 2 * (m + 5 / 10000000000 * (N * o)) ∧ z' ≤ 31 / 10 * o + (m + 5 / 10000000000 * (N * o)) ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z ≤ 0 ∧ z' ≤ 0) ∧
          doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + m) + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - o + (m + 5 / 10000000000 * (N * o))) ≤ 2 * closedCost (growthNodes N S) μ w + z ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + m) ≤ 2 * closedCost (growthNodes N S) μ w + z') := by
    intro Z Z' W1 W2 w hw
    have y1 := W1 w hw
    have y2 := W2 w hw
    have rest : ∀ l r, doorThreesParts N l r F R 0 w = ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w := fun l r => by unfold doorThreesParts; rw [Finset.range_eq_Ico]
    rw [rest, rest]
    refine ⟨?_, fun μ U => ?_⟩
    · have caps : ∀ l r, ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i - ∑ i ∈ Finset.range (N + 1), |Q i| - ∑ i ∈ Finset.range (N + 1), t i := fun l r => by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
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
  have num' : ∑ i ∈ Finset.range (N + 1), |Q i| + ∑ i ∈ Finset.range (N + 1), t i ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi' => (P₀ i (by have := Finset.mem_range.1 hi'; omega)).num
  -- the number of the row is at most the numbers of its parts and `6 o` for each cut
  obtain ⟨a1, a2⟩ := abs_le.1 (doorCutsBare_aim N Q l r l' r')
  have X4 : X ≤ 4 * (N * o) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (doorCutsMixed_V_le (N := N) (κ := κ) (l := l) (r := r) N 0 (by omega) (l 0))) o0.le
    push_cast at this
    rw [hX]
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
  have aQ : |doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - o + (m + 5 / 10000000000 * (N * o))| ≤ ∑ i ∈ Finset.range (N + 1), |Q i| + 6 * (N * o) := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + m, doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - o + (m + 5 / 10000000000 * (N * o)),
    fun w => max (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w), fun w => max (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w),
    ⟨⟨growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (c3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
    fun B hB => (d3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (d6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => (max_le (m1 w hw).1.1 (m2 w hw).1.1).trans (by linarith), fun w hw => (max_le (m1 w hw).1.2 (m2 w hw).1.2).trans (by linarith)⟩,
    by linarith, fun w hw => by have := max_le (m1 w hw).1.1 (m2 w hw).1.1; linarith, fun w hw => by have := max_le (m1 w hw).1.2 (m2 w hw).1.2; linarith⟩⟩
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


end Row

/-! ## Which rows pay -/

section Pays

variable {N : ℕ} {o H' T t' : ℝ}

/-- **What a row of `N` cuts needs to be a part with the room `t'`**: its parts leave the room `T` in sum, and there is a number `m` that the row adds to their gain.  Nothing is asked about the kinds of the cuts. -/
def DoorCutsBarePays (N : ℕ) (o H' T t' : ℝ) : Prop :=
  ∃ m : ℝ, -(N * o) ≤ m ∧ m + 5 / 10000000000 * (N * o) ≤ o ∧ 31 / 10 * o + 2 * (m + 5 / 10000000000 * (N * o)) ≤ 2 * H' ∧ 15 * (N * o) + t' ≤ 100000000000 * m + T

/-- **At most `3 · 10^8` cuts, growth `9/5`**: the row leaves the room `5 · 10^9 o` and the room of its parts. -/
theorem doorCutsBare_pays_short (o0 : 0 < o) (hN : N ≤ 3 * 10 ^ 8) (grow : 9 / 5 * o ≤ H') (h : t' ≤ 5000000000 * o + T) : DoorCutsBarePays N o H' T t' := by
  have No : (N : ℝ) * o ≤ 300000000 * o := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) o0.le
  have No' : 0 ≤ (N : ℝ) * o := by positivity
  exact ⟨1 / 10 * o, by linarith, by linarith, by linarith, by linarith⟩

/-- **At most `5 · 10^8` cuts, growth `19/10`.** -/
theorem doorCutsBare_pays_mid (o0 : 0 < o) (hN : N ≤ 5 * 10 ^ 8) (grow : 19 / 10 * o ≤ H') (h : t' ≤ 2500000000 * o + T) : DoorCutsBarePays N o H' T t' := by
  have No : (N : ℝ) * o ≤ 500000000 * o := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) o0.le
  have No' : 0 ≤ (N : ℝ) * o := by positivity
  exact ⟨1 / 10 * o, by linarith, by linarith, by linarith, by linarith⟩

/-- **Any number of cuts, growth `9/5`**, if the parts leave the room `120 o` for each cut and `t'` more. -/
theorem doorCutsBare_pays_long (o0 : 0 < o) (grow : 9 / 5 * o ≤ H') (h : 120 * (N * o) + t' ≤ T) : DoorCutsBarePays N o H' T t' := by
  have No' : 0 ≤ (N : ℝ) * o := by positivity
  exact ⟨-(1 / 1000000000 * (N * o)), by linarith, by linarith, by linarith, by linarith⟩

/-- **What is left**: at growth `19/10` only rows with more than `5 · 10^8` cuts whose parts leave less than the room `120 o` for each cut. -/
theorem doorCutsBare_rest (o0 : 0 < o) (T0 : 0 ≤ T) (grow : 19 / 10 * o ≤ H') (h : ¬ DoorCutsBarePays N o H' T 0) : 5 * 10 ^ 8 < N ∧ T < 120 * (N * o) := by
  constructor
  · by_contra c
    exact h (doorCutsBare_pays_mid o0 (not_lt.1 c) grow (by linarith))
  · by_contra c
    exact h (doorCutsBare_pays_long o0 (by linarith) (by linarith))

/-- **Parts with the room `250 o` pay for every row**, whatever its number `N ≥ 2` of cuts is, and it leaves the room `2.5 · 10^9 o`. -/
theorem doorCutsBare_pays_all {M : ℕ} (o0 : 0 < o) (grow : 9 / 5 * o ≤ H') (hT : M * (250 * o) ≤ T) (h : t' ≤ 2500000000 * o) : DoorCutsBarePays (M + 1) o H' T t' := by
  have T0 : 0 ≤ (M : ℝ) * (250 * o) := by positivity
  by_cases c : M + 1 ≤ 3 * 10 ^ 8
  · exact doorCutsBare_pays_short o0 c grow (by linarith)
  · have big : (299999999 : ℝ) * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 299999999 ≤ M)) o0.le
    exact doorCutsBare_pays_long o0 grow (by push_cast; linarith)

end Pays

/-! ## Rows with names for the cuts -/

section Names

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **A layout of a row is a part if its parts are and leave room**, for cuts of any kinds in any order. -/
theorem doorCutsBare_layout {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (long : 2 ≤ N) {t : ℕ → ℝ} (h : ∀ i ≤ N, DoorCutsBareGood G lo hi (S i) (p i) (q i) (H i) (t i)) {t' : ℝ} (t0 : 0 ≤ t')
    (pays : DoorCutsBarePays N o H' (∑ i ∈ Finset.range (N + 1), t i) t') : DoorCutsBareGood G lo hi (growthNodes N S) (p 0) (p N) H' t' := by
  classical
  have E := X.frame
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have E' := doorInner_frame E f
  have h' : ∀ i ≤ N, DoorCutsBareGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (H i) (t i) := fun i hi' => by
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
  obtain ⟨m, low, small, room, pays⟩ := pays
  obtain ⟨g', Q', F', R', Y⟩ := doorCutsBare_row E' K (fun i hi' => (hκ i hi').2.1) first last P long two ends t0 low small room pays
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  have ne : p 0 ≠ p N := fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).costs.memp) (e ▸ (eN ▸ (P N le_rfl).costs.memp))
  simp only [e0, eN] at Y
  exact ⟨g', Q', F', R', Y, fun e => absurd e ne⟩

/-- **A row between single links is a part, for every number `N ≥ 2` of cuts, and for cuts of any kinds in any order**: full, `into`, `out` or three links at every inner cut are cases.  The upper ends of the links in the parts are at most `(1 - 10^-8) o`, and their lower ends at least `o / (3 · 10^8)`.
At growth `19/9` a link has the lower end `9/19 o` and the upper end `18/19 o`.  The next cut is at least `9/5 o`, by the field `cap` of `MissFrame`. -/
theorem doorCutsBare_links {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q (fun _ => o) o k H') (long : 2 ≤ N) (s0 : S 0 = {p 0}) (sN : S N = {p N})
    (link : ∀ i, 0 < i → i < N → S i = {p i, q i} ∧ G.Adj (p i) (q i) ∧ lo s(p i, q i) ≤ hi s(p i, q i) ∧ hi s(p i, q i) ≤ 2 * fullCutsBand * lo s(p i, q i) ∧ hi s(p i, q i) ≤ (1 - 1 / 100000000) * o ∧ o ≤ 300000000 * lo s(p i, q i)) :
    DoorCutsBareGood G lo hi (growthNodes N S) (p 0) (p N) H' (250 * o) := by
  have E := X.frame
  have o0 : 0 < o := E.pos 0 E.some
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine doorCutsBare_layout X long (t := fun i => if 0 < i ∧ i < M + 1 then 250 * o else 0) (fun i hi' => ?_) (by positivity) ?_
  · by_cases c : 0 < i ∧ i < M + 1
    · obtain ⟨e, a, h1, h2, h3, h4⟩ := link i c.1 c.2
      simp only [ite_eq_left c]
      rw [e]
      exact doorCutsBare_link a (by linarith) h1 h2 (by positivity) (by linarith) (by linarith)
    · simp only [ite_eq_right c]
      have : i = 0 ∨ i = M + 1 := by omega
      rcases this with rfl | rfl
      · rw [s0, ← E.first]; exact doorCutsBare_of_any (doorCutsAny_node _ o0.le)
      · rw [sN, ← E.last]; exact doorCutsBare_of_any (doorCutsAny_node _ o0.le)
  · rw [doorCutsHeavy_sum]
    exact doorCutsBare_pays_all o0 (E.cap 0 E.some) le_rfl (by linarith)

end Names

/-! ## Nested rows -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows** with the room that they leave: single nodes, single links, the rows of `EstimatesDoorCutsHeavy`, rows with the order `DoorCutsManyOrder`, and rows of `M + 1 ≥ 2` cuts of any kinds that `DoorCutsBarePays`.  In the last ones the parts have bounds up to `o`, and the next cut is at least `9/5 o` (in `MissFrame`). -/
inductive DoorCutsBareNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorCutsBareNest G lo hi {v} v v H 0
  | old {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsHeavyNest G lo hi S p q H t) : DoorCutsBareNest G lo hi S p q H 0
  | link {a b : V} {H t : ℝ} (hab : G.Adj a b) (l0 : 0 < lo s(a, b)) (h : lo s(a, b) ≤ hi s(a, b)) (h2 : hi s(a, b) ≤ 2 * fullCutsBand * lo s(a, b)) (t0 : 0 ≤ t) (ht : t ≤ 99999999994 * lo s(a, b))
      (hH : t + 6 * lo s(a, b) + 200000000000 * hi s(a, b) ≤ 200000000000 * H) : DoorCutsBareNest G lo hi {a, b} a b H t
  | flip {S : Finset V} {p q : V} {H t : ℝ} (h : DoorCutsBareNest G lo hi S p q H t) : DoorCutsBareNest G lo hi S q p H t
  | many {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} {t : ℕ → ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (ord : DoorCutsManyOrder M k) (grow : 19 / 10 * o ≤ H') (t0 : ∀ i, 0 ≤ t i)
      (h : ∀ i, i ≤ M + 1 → DoorCutsBareNest G lo hi (S i) (p i) (q i) (9 / 10 * o) (t i)) : DoorCutsBareNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' 0
  | row {M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' t' : ℝ} {t : ℕ → ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi (M + 1) S p q H o k H') (M1 : 1 ≤ M) (t0 : 0 ≤ t') (pays : DoorCutsBarePays (M + 1) o H' (∑ i ∈ Finset.range (M + 1 + 1), t i) t')
      (h : ∀ i, i ≤ M + 1 → DoorCutsBareNest G lo hi (S i) (p i) (q i) (H i) (t i)) : DoorCutsBareNest G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) H' t'

variable {S : Finset V} {p q : V} {H t : ℝ}

/-- **Nested rows of any depth are parts**, and leave the room that is stated. -/
theorem doorCutsBare_nest (h : DoorCutsBareNest G lo hi S p q H t) : DoorCutsBareGood G lo hi S p q H t := by
  induction h with
  | node v hH => exact doorCutsBare_of_any (doorCutsAny_node v hH)
  | old h => exact doorCutsBare_of_any (doorCutsHeavy_nest h).any
  | link hab l0 h h2 t0 ht hH => exact doorCutsBare_link hab l0 h h2 t0 ht hH
  | flip _ ih => exact ih.flip
  | many X ord grow t0 _ ih => exact doorCutsBare_of_any (doorCutsMany_layout X ord grow fun i hi' => (ih i hi').any (t0 i))
  | row X M1 t0 pays _ ih => exact doorCutsBare_layout X (by omega) ih t0 pays

theorem DoorCutsBareNest.mem (h : DoorCutsBareNest G lo hi S p q H t) : p ∈ S ∧ q ∈ S := by
  obtain ⟨_, _, _, _, P, -⟩ := doorCutsBare_nest h
  exact ⟨P.costs.memp, P.costs.memq⟩

theorem DoorCutsBareNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorCutsBareNest G lo hi S p q H t) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorCutsBareNest G' lo' hi' (S.map f) (f p) (f q) H t := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | old h => exact fun hf => .old (h.copy f hf)
  | @link a b H t hab l0 h h2 t0 ht hH =>
    intro hf
    obtain ⟨e, e'⟩ := hf a (by simp) b (by simp)
    obtain ⟨e1, e2⟩ := e' hab
    rw [Finset.map_insert, Finset.map_singleton]
    exact .link (e.2 hab) (by rwa [e1]) (by rwa [e1, e2]) (by rwa [e1, e2]) t0 (by rwa [e1]) (by rwa [e1, e2])
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @many M S p q H o k H' t X ord grow t0 h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsBareNest.many (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ ord grow t0
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
  | @row M S p q H o k H' t' t X M1 t0 pays h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorCutsBareNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), trivial⟩ M1 t0 pays
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

/-! ## Instances of any length and depth -/

section Boxes

variable {M : ℕ} {o H t : ℝ} {X : GrowthBox}

/-- The room of the parts of a row of `M` boxes: `t j` at part `j + 1`, and `0` at both ends. -/
noncomputable def doorCutsBareAt (M : ℕ) (t : Fin M → ℝ) (i : ℕ) : ℝ := if h : 0 < i ∧ i < M + 1 then t ⟨i - 1, by omega⟩ else 0

theorem doorCutsBare_at_end {t : Fin M → ℝ} {i : ℕ} (h : ¬ (0 < i ∧ i < M + 1)) : doorCutsBareAt M t i = 0 := dite_eq_right h

theorem doorCutsBare_at_part {t : Fin M → ℝ} (j : Fin M) : doorCutsBareAt M t (j + 1) = t j := by
  unfold doorCutsBareAt
  rw [dite_eq_left ⟨Nat.succ_pos _, Nat.succ_lt_succ j.2⟩]
  rfl

theorem doorCutsBare_at_nonneg {t : Fin M → ℝ} (h : ∀ j, 0 ≤ t j) (i : ℕ) : 0 ≤ doorCutsBareAt M t i := by
  unfold doorCutsBareAt
  split_ifs
  exacts [h _, le_rfl]

theorem doorCutsBare_at_sum (t : Fin M → ℝ) : ∑ i ∈ Finset.range (M + 1 + 1), doorCutsBareAt M t i = ∑ j, t j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', doorCutsBare_at_end (by omega), doorCutsBare_at_end (by omega), add_zero, add_zero, Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => doorCutsBare_at_part j

/-- **Trees of boxes** for `DoorCutsBareNest`.  The first number is the bound of the box: the cuts of the row around it weigh at least that much.  The second one is the room it leaves. -/
inductive DoorCutsBareTree : ℝ → ℝ → GrowthBox → Prop
  | flip {H t : ℝ} {X : GrowthBox} (h : DoorCutsBareTree H t X) : DoorCutsBareTree H t (oneSidedFlip X)
  | old {H t : ℝ} {X : GrowthBox} (h : DoorCutsHeavyTree H t X) : DoorCutsBareTree H 0 X
  | link {X : Fin 0 → GrowthBox} {o H t : ℝ} (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny 0 κ) (t0 : 0 ≤ t) (ht : t ≤ 99999999994 * (c s(firstDoor X false 0, firstDoor X false 1) * o))
      (hH : t + 6 * (c s(firstDoor X false 0, firstDoor X false 1) * o) + 200000000000 * (2 * (c s(firstDoor X false 0, firstDoor X false 1) * o)) ≤ 200000000000 * H) : DoorCutsBareTree H t (missBox X o c κ)
  | many {M : ℕ} {X : Fin M → GrowthBox} {o H : ℝ} {t : Fin M → ℝ} (h0 : 0 < o) (tj : ∀ j, 0 ≤ t j) (h : ∀ j, DoorCutsBareTree (9 / 10 * o) (t j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ)
      (ord : DoorCutsManyOrder M κ) (grow : 19 / 10 * o ≤ H) : DoorCutsBareTree H 0 (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o H t' : ℝ} {t : Fin M → ℝ} (h0 : 0 < o) (M1 : 1 ≤ M) (h : ∀ j, DoorCutsBareTree o (t j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ)
      (grow : 9 / 5 * o ≤ H) (t0 : 0 ≤ t') (pays : DoorCutsBarePays (M + 1) o H (∑ j, t j) t') : DoorCutsBareTree H t' (missBox X o c κ)

/-- These trees are trees of `EstimatesDoorPairs`, also for a greater bound. -/
theorem DoorCutsBareTree.pairs (h : DoorCutsBareTree H t X) : ∀ {H₁}, H ≤ H₁ → DoorPairsTree DoorManyCutsAny H₁ X := by
  induction h with
  | flip _ ih => exact fun l => .flip (ih l)
  | old h => exact fun l => h.pairs l
  | link h0 hc hκ t0 _ hH => exact fun l => .row h0 (fun j => j.elim0) hc hκ (by have := le_mul_of_one_le_left h0.le (hc s(firstDoor _ false 0, firstDoor _ false 1)).1; linarith)
  | many h0 _ _ hc hκ _ grow ih => exact fun l => .row h0 (fun j => ih j (by linarith)) hc hκ (by linarith)
  | row h0 _ _ hc hκ grow _ _ ih => exact fun l => .row h0 (fun j => ih j le_rfl) hc hκ (by linarith)

/-- **The nested rows of such a tree.** -/
theorem DoorCutsBareTree.box (h : DoorCutsBareTree H t X) : @DoorCutsBareNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) H t := by
  induction h with
  | @flip H t X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorCutsBareNest.flip ih
  | @old H t X h =>
    let _ : DecidableEq X.V := X.dec
    let _ : Fintype X.V := X.fin
    exact DoorCutsBareNest.old h.box
  | @link X o H t h0 c hc κ hκ t0 ht hH =>
    have co := (hc s(firstDoor X false 0, firstDoor X false 1))
    have o1 := le_mul_of_one_le_left h0.le co.1
    have cap : 2 * (c s(firstDoor X false 0, firstDoor X false 1) * o) ≤ H := by linarith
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
    have : @DoorCutsBareNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (@Finset.univ (GrowthSum X) fR) (firstDoor X false 0) (firstDoor X false (0 + 1)) H t := by
      rw [show @Finset.univ (GrowthSum X) fR = _ from nodes.symm.trans two]
      refine @DoorCutsBareNest.link (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi _ _ H t (doorCutsBound_adj K.frame rfl) ?_ ?_ ?_ t0 ?_ ?_
      · exact lt_of_lt_of_eq (h0.trans_le o1) first.1.symm
      · exact first.1.le.trans (le_trans (by linarith) first.2.ge)
      · exact first.2.le.trans (le_trans (by unfold fullCutsBand; linarith) (mul_le_mul_of_nonneg_left first.1.ge (by unfold fullCutsBand; norm_num : (0 : ℝ) ≤ 2 * fullCutsBand)))
      · exact ht.trans (mul_le_mul_of_nonneg_left first.1.ge (by norm_num))
      · exact le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left first.1.le (by norm_num))) (mul_le_mul_of_nonneg_left first.2.le (by norm_num))) hH
    rwa [firstLinks_door_zero, firstLinks_door_last] at this
  | @many M X o H t h0 tj h c hc κ hκ ord grow ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => ((h j).pairs le_rfl).good.2.2) h0 hc hκ (show 9 / 5 * o ≤ H by linarith)
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsBareNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) (9 / 10 * o) (doorCutsBareAt M t i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega)]; exact .node _ (by linarith)
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last], doorCutsBare_at_end (by omega)]; exact .node _ (by linarith)
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsBareNest.many K ord grow (doorCutsBare_at_nonneg tj) part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this
  | @row M X o H t' t h0 M1 h c hc κ hκ grow t0 pays ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => ((h j).pairs le_rfl).good.2.2) h0 hc hκ (show 9 / 5 * o ≤ H by linarith)
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorCutsBareNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o (doorCutsBareAt M t i) := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0, doorCutsBare_at_end (by omega)]; exact .node _ (by linarith)
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last], doorCutsBare_at_end (by omega)]; exact .node _ (by linarith)
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3, doorCutsBare_at_part]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorCutsBareNest.row K M1 t0 (by rw [doorCutsBare_at_sum]; exact pays) part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- The older trees have a link with an interval of factor `2`. -/
theorem doorCutsBare_span (h : DoorCutsHeavyTree H t X) : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
  induction h with
  | flip _ ih => exact ih
  | link => exact rowLengths_link _ _ _
  | row => exact rowLengths_link _ _ _

/-- **Trees of any depth** are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorCutsBare_tree (h : DoorCutsBareTree H t X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | old h => exact doorCutsBare_span h
    | link => exact rowLengths_link _ _ _
    | many => exact rowLengths_link _ _ _
    | row => exact rowLengths_link _ _ _
  have good := (h.pairs le_rfl).good
  refine doorForced_solved_of good.2.1 good.2.2 link fun {m} e {G lo hi} h1 h2 => ?_
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Y : DoorCutsBareNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) H t :=
    DoorCutsBareNest.copy e.toEmbedding (show DoorCutsBareNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) H t from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_good (doorCutsBare_nest Y).inner

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorCutsBare_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (H t : ℝ), DoorCutsBareTree H t X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, H, t, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorCutsBare_tree h1).2 I h2)

/-! ## Every tree with bounded growth -/

/-- **Trees of rows with nothing but a range for the growth.**  The first number is the lower end `o` of the cuts of the box, the second one the least lower end of the cuts beside it.  A box is one link, with cuts of at least `(2 + 10^-8) o` beside it, or a row of `M ≥ 1` boxes, so of at least two cuts, with cuts of at least `9/5 o` beside it.
The cuts beside a box weigh at most `10^7` times its own.  The kinds of the cuts, their order, the number of the boxes, and the depth are free. -/
inductive DoorCutsBarePlain : ℝ → ℝ → GrowthBox → Prop
  | flip {u H : ℝ} {X : GrowthBox} (h : DoorCutsBarePlain u H X) : DoorCutsBarePlain u H (oneSidedFlip X)
  | link {X : Fin 0 → GrowthBox} {o : ℝ} (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny 0 κ) : DoorCutsBarePlain o ((2 + 1 / 100000000) * o) (missBox X o c κ)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o : ℝ} {u H : Fin M → ℝ} (h0 : 0 < o) (M1 : 1 ≤ M) (h : ∀ j, DoorCutsBarePlain (u j) (H j) (X j)) (near : ∀ j, H j ≤ o ∧ o ≤ 10000000 * u j) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind}
      (hκ : DoorPairsPattern DoorManyCutsAny M κ) : DoorCutsBarePlain o (9 / 5 * o) (missBox X o c κ)

/-- **All these trees are trees of parts**, and each box leaves the room `250 o` beside cuts of weight `o`. -/
theorem DoorCutsBarePlain.tree {u : ℝ} (h : DoorCutsBarePlain u H X) : ∀ {o}, H ≤ o → o ≤ 10000000 * u → DoorCutsBareTree o (250 * o) X := by
  induction h with
  | flip _ ih => exact fun a b => .flip (ih a b)
  | @link X u h0 c hc κ hκ =>
    intro o a b
    have o1 := le_mul_of_one_le_left h0.le (hc s(firstDoor X false 0, firstDoor X false 1)).1
    have o2 := mul_le_mul_of_nonneg_right (hc s(firstDoor X false 0, firstDoor X false 1)).2 h0.le
    unfold fullCutsBand at o2
    exact .link h0 hc hκ (by linarith) (by linarith) (by linarith)
  | @row M X u v H h0 M1 h near c hc κ hκ ih =>
    intro o a b
    refine .row (t := fun _ => 250 * u) h0 M1 (fun j => ih j (near j).1 (near j).2) hc hκ a (by linarith) (doorCutsBare_pays_all h0 a (le_of_eq ?_) (by linarith))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Every tree with growth in this range has ratio at most `2 - 1/(1.5 · 10^11)`** under `fullCutsRule`: any number of cuts, of any kinds in any order, at any depth. -/
theorem doorCutsBare_every {u : ℝ} (h : DoorCutsBarePlain u H X) (l : H ≤ 10000000 * u) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  doorCutsBare_tree (h.tree le_rfl l)

/-- **One kind at every inner cut, between single links, at growth `19/9`**: full cuts at both ends, `M` links `[9/19, 18/19]`, and full cuts, cuts with three links, `into` or `out` everywhere between them, with links `[1, 2]`.  The row is a part for every `M ≥ 1`, also beside cuts of `9/5`. -/
theorem doorCutsBare_one_kind (M1 : 1 ≤ M) {m : MissKind} (hm : m = .full ∨ m = .three ∨ m = .into ∨ m = .out) :
    DoorCutsBareTree (9 / 5) 450 (missBox (fun _ : Fin M => doorCutsBoundLink (9 / 19)) 1 (fun _ => 1) (doorCutsHeavyKinds M m)) ∧
      ∀ I : Instance, FirstCopy (missBox (fun _ : Fin M => doorCutsBoundLink (9 / 19)) 1 (fun _ => 1) (doorCutsHeavyKinds M m)) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have P : DoorCutsBarePlain 1 (9 / 5 * 1) (missBox (fun _ : Fin M => doorCutsBoundLink (9 / 19)) 1 (fun _ => 1) (doorCutsHeavyKinds M m)) :=
    .row (u := fun _ => 9 / 19) (H := fun _ => (2 + 1 / 100000000) * (9 / 19)) one_pos M1 (fun _ => .link (by norm_num) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩) (fun _ => by norm_num) (fun _ => rowLengths_one) ⟨(doorCutsHeavy_kinds M1 hm).1.kind, trivial⟩
  have T := P.tree (o := 9 / 5) (by norm_num) (by norm_num)
  rw [show (250 : ℝ) * (9 / 5) = 450 by norm_num] at T
  exact ⟨T, (doorCutsBare_tree T).2⟩

/-- **These rows are new**: with more than `5 · 10^8` cuts between single links, whose numbers have the lower bound `0`, they are not rows of `EstimatesDoorCutsHeavy`. -/
theorem doorCutsBare_new {t' : ℝ} {m : MissKind} (big : 5 * 10 ^ 8 < M + 1) (hm : m = .full ∨ m = .three ∨ m = .into ∨ m = .out) : ¬ DoorCutsHeavyFits M (doorCutsHeavyKinds M m) 1 0 t' := by
  rintro (⟨a, -⟩ | ⟨-, -, a | a, -⟩)
  · exact (doorCutsHeavy_kinds (by omega) hm).2 big a
  · omega
  · have : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    linarith

/-- The box of level `n`: one link of weight `o 0`, and then rows of `ℓ n` copies of the level before with cuts `o (n + 1)` of the kinds `z n`. -/
noncomputable def doorCutsBareLevel (o : ℕ → ℝ) (ℓ : ℕ → ℕ) (z : ℕ → ℕ → MissKind) : ℕ → GrowthBox
  | 0 => doorCutsBoundLink (o 0)
  | n + 1 => missBox (fun _ : Fin (ℓ n) => doorCutsBareLevel o ℓ z n) (o (n + 1)) (fun _ => 1) (z n)

/-- **Every depth, every length, every pattern, growth from `9/5` on** (from `2 + 10^-8` on at the links) up to `10^7`.  Growth `19/9` everywhere is a case. -/
theorem doorCutsBare_all_levels (o : ℕ → ℝ) (ℓ : ℕ → ℕ) (z : ℕ → ℕ → MissKind) (o0 : 0 < o 0) (low : (2 + 1 / 100000000) * o 0 ≤ o 1) (grow : ∀ n, 9 / 5 * o (n + 1) ≤ o (n + 2)) (near : ∀ n, o (n + 1) ≤ 10000000 * o n) (hℓ : ∀ n, 1 ≤ ℓ n)
    (hz : ∀ n, DoorPairsPattern DoorManyCutsAny (ℓ n) (z n)) (n : ℕ) :
    DoorCutsBareTree (o (n + 1)) (250 * o (n + 1)) (doorCutsBareLevel o ℓ z n) ∧ (∃ K : Known, FirstCopy (doorCutsBareLevel o ℓ z n) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (doorCutsBareLevel o ℓ z n) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have pos : ∀ n, 0 < o (n + 1) := fun n => by
    induction n with
    | zero => exact lt_of_lt_of_le (by positivity) low
    | succ n ih => have := grow n; linarith
  have main : ∀ n, ∃ H ≤ o (n + 1), DoorCutsBarePlain (o n) H (doorCutsBareLevel o ℓ z n) := fun n => by
    induction n with
    | zero => exact ⟨_, low, .link o0 (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩⟩
    | succ n ih =>
      obtain ⟨H, b, P⟩ := ih
      exact ⟨_, grow n, .row (pos n) (hℓ n) (fun _ => P) (fun _ => ⟨b, near n⟩) (fun _ => rowLengths_one) (hz n)⟩
  obtain ⟨H, b, P⟩ := main n
  have T := P.tree b (near n)
  exact ⟨T, doorCutsBare_tree T⟩

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsBare
