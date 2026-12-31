module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorShare

@[expose] public section

/-!
# Online exploration, variant `estimates`: two-door runs without a single link beside them, at `ϑ = 2`

Hub task #7694 (continues #7683, `EstimatesDoorShare`; item (c) of #7672), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.

A cut is *open* if it is full, a pair or has three links.  A *two-door run* (`DoorBothRun`) has two parts or more, open cuts between them, and a door at both ends: before it is a single link or an `into` cut, behind it a single link or an `out` cut.
`EstimatesDoorShare` asks that each such run has a single link beside it.  **Here this condition is dropped.**  `o` is the lower end of the cuts, `2 (1 + 10^-10) o` the upper end.

## Results

1. **Rows, trees and levels with two-door runs anywhere** (`doorOwn_good_of`, `doorOwn_sound`, `doorOwn_tree`, `doorOwn_levels`): `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, a constant that does not depend on the number of runs, their length or the depth, at any growth `≥ 9/5`.
   The first and the last cut of a row are full, as before.  The only other condition on the order of the cuts is that each two-door run has a full cut, or at least `10^10` cuts of any kinds (`DoorOwnOrder`).  So one run from an inner `into` cut to an inner `out` cut with no single link beside it is allowed (item (c) of #7672), and so is any number of them in one row.
2. **An open run between two nodes has something to spare** (`doorOwn_run`, `doorOwn_window`): `1/100 o` on a walk and `1/4 o` on a round trip, for any number of parts of any depth.
3. **The new rows exist, for every number of runs and at every depth** (`doorOwn_repeat`, `doorOwn_exists`): `n + 1` two-door runs, each from an inner `into` to an inner `out` cut, and no single link in the row.  They are no patterns of `EstimatesDoorShare`.  All trees of that file are among those of this one (`doorOwn_tree_share`).
4. **No family of these instances proves row E2 at `ϑ = 2`** (`doorOwn_no_family`).

## Why it works

*Who pays.*  A two-door run without its link owes at most `1/100 o` on a walk and `1/5 o` on a round trip (`doorShare_full`, `doorShare_many`).  The run itself need not pay.  Behind its `out` cut the row goes on from a *node* that is linked to both ports of the next part.
From this node the row runs, over parts that owe nothing, to a single link, or it reaches an `into` cut or the end of the row, and then there is an open run between two nodes.  Both have more to spare than the run owes.
Two payers are never the same: in a row the two-door runs are one fewer than the runs between two nodes and the single links together (a count by hand, not used in Lean).

*The proof.*  It goes from the last part to the first, with two statements about the rest of the row: from a door on it owes nothing (`DoorOwnDoor`), and from a node on it has `1/100 o` and `1/4 o` to spare (`DoorOwnNode`).
The other pieces are those of `doorBoth_good_of`: a run between a door and a node (`doorAlone_door_run`), one part, and a part behind a node (`OneSidedMixGood.fan`) owe nothing; a single link has `98/100 o` to spare (`doorShare_link`).

*Between two nodes.*  The robot chooses the nearest of two links at the first node and need not come out at a fixed port, so a walk gains `1/2 o` more than `oneSidedMix_numbers` asks for (`doorOwn_numbers`).  On a round trip the first cut has `1/4 o` to spare (`doorOwn_cost_first`), as no part with two ports is before it.
Offline, a closed tour that joins the two nodes passes the first cut twice and costs `o` more than the least links (`doorOwn_round`).

All bounds are proved; no computation or search was used for this file.  `doorOwn_numbers`, `doorOwn_run`, `doorOwn_window` and `doorOwn_good_of` repeat the proofs of `oneSidedMix_numbers`, `oneSidedMix_run`, `doorAny_run` and `doorBoth_good_of` with other constants.

## Status

"Pieces" are parts with `OneSidedMixPiece`, "good" is: parts `OneSidedMixGood`.  "Weights that fit" are weights with `GrowthOk`.  "Row" is `DoorPairsLayout (DoorOwnOrderOf C)`.

| Source | Lean | Status |
|---|---|---|
| (none) a piece from a node on owes nothing | `DoorOwnNode.door` | PROVED (hypotheses: `DoorOwnNode`, `0 < o`) |
| (none) a block of a row owes nothing | `doorOwn_block` | PROVED (hypotheses: `OneSidedMixBlock` with a reserve `r ≥ 0`) |
| (none) a single link before a piece | `doorOwn_hang` | PROVED (hypotheses: `DoorOwnDoor`; the new node is not in the piece, and its only link into it ends at the first port and has its interval in `[o, 2 (1 + 10^-10) o]`; `0 < o`) |
| (none) the numbers of a run between two nodes | `doorOwn_numbers` | PROVED (hypotheses: `ThreeLayout` with `M + 1` cuts, parts `FullCutsPart` for both offline bounds, inner parts `OneSidedMixInv` with two ports, the numbers of the two end parts are `0`) |
| (none) the first cut there and back | `doorOwn_cost_first` | PROVED (hypotheses: `0 < o`, `β ≥ 1999/1000`, both port weights in `[o, 201/100 o]`, `m` at least the least of them with the cap `9/5 o`) |
| (none) round trips of a run between two nodes | `doorOwn_loop` | PROVED (hypotheses: `ThreeLayout`, pieces) |
| (none) closed tours that join the two nodes | `doorOwn_round` | PROVED (hypotheses: `MissFrame`, parts `ClosedPart` with `κ i ≥ -o`, `κ = 0` at both ends, weights that fit, such a tour) |
| (none) **a run between two nodes has something to spare** | `doorOwn_run` | PROVED (hypotheses: `ThreeLayout`, `1 ≤ M`, inner parts good with two ports, the two end parts are single nodes) |
| (none) **the same inside a row** | `doorOwn_window` | PROVED (hypotheses: `0 < o`; parts `0, …, D` good, disjoint, with two ports, open cuts with intervals in `[o, 2 (1 + 10^-10) o]` between them and no other links; two nodes `c ≠ h` outside, not linked to each other, `c` linked to both ports of part `0` and `h` to both of part `D`, with such intervals, and to nothing else in the parts) |
| (none) **a row with two-door runs anywhere is a part** | `doorOwn_good_of` | PROVED (hypotheses: `DoorShareFits C`, row, intervals `OneSidedMixSpan`, good) |
| (none) order of the cuts | `doorOwn_order` | PROVED (hypothesis: `DoorShareOrder`) |
| (none) enough for all layers above a row | `doorOwn_sound_of`, `doorOwn_sound` | PROVED (hypothesis: `DoorShareFits C`; none for the second) |
| (none) **trees, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorOwn_tree` | PROVED (hypothesis: `DoorPairsTree DoorOwnOrder`) |
| (none) the trees of `EstimatesDoorShare` | `doorOwn_tree_share` | PROVED (hypothesis: `DoorPairsTree DoorShareOrder`) |
| (none) **levels** | `doorOwn_levels` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `DoorPairsLevels DoorOwnOrder`) |
| (none) the rows of this file | `doorOwn_pattern` | PROVED (hypotheses: first and last cut full; each two-door run has a full cut or `10^10` cuts) |
| (none) `n + 1` runs from `into` to `out`, no single link, and that they are new | `doorOwn_repeat` | PROVED (hypotheses: the kind `z` of the first cut of each run is open; a pattern if `z` is full or `m + 1 ≥ 10^10`; the other three claims for all `z`, `m`, `n`) |
| (none) the rows occur at every depth | `doorOwn_exists` | PROVED (hypotheses: growth as for the levels, `1 ≤ M`, a pattern with `DoorOwnOrder`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorOwn_no_family` | PROVED (hypothesis: every algorithm that solves all instances has ratio `≥ v` on an instance with `DoorPairsNested DoorOwnOrder` or `OneSidedNestAll`; then `v ≤ 2 - 1/(1.5 · 10^11)`) |
| (none) runs of fewer than `10^10` cuts, none of them full | none | NOT STATED here; `doorOwn_sound_of` covers them as soon as `DoorShareFits` is proved for them |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Rows with a two-door run of fewer than `10^10` cuts, none of them full; also if one of its parts is cheap (`DoorNoFullCheap`), as `DoorOwnOrder` does not look at the parts.
* Rows whose first or last cut is not full.
* Growth below `9/5` from one level to the next.
* Intervals of a cut outside `[o, 2 (1 + 10^-10) o]`, cuts of different weights in one row, and links other than those between the ports of neighbouring parts.
* `ϑ` other than `2`.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorOwn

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
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorShare

/-! ## Blocks from a door on, and from a node on -/

section Blocks

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S T : Finset V} {p q a b c h : V} {o r : ℝ}

/-- **What is asked of a piece that begins at a door**: it owes nothing. -/
def DoorOwnDoor (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (T : Finset V) (a b : V) : Prop := DoorShareBlock G lo hi o T a b 0 0 0 (81 / 40 * o) 0 (9 / 5 * o)

/-- **What is asked of a piece that begins at a node**: it has `1/100 o` to spare on a walk and `1/4 o` on a round trip, which pays for a two-door run (`DoorShareRun`) before the node. -/
def DoorOwnNode (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (o : ℝ) (T : Finset V) (a b : V) : Prop := DoorShareBlock G lo hi o T a b (1 / 100 * o) (-(1 / 4 * o)) (21 / 10 * o) (81 / 40 * o) (1 / 5 * o) (9 / 5 * o)

omit [DecidableEq V] in
theorem DoorOwnNode.door (P : DoorOwnNode G lo hi o T a b) (o0 : 0 < o) : DoorOwnDoor G lo hi o T a b := DoorShareBlock.mono P (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl

omit [DecidableEq V] in
/-- A block of a row owes nothing. -/
theorem doorOwn_block (P : OneSidedMixBlock G lo hi o S p q r) (r0 : 0 ≤ r) : DoorOwnDoor G lo hi o S p q := by
  obtain ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨a1, a2, a3, a4, a5, a6, a7⟩, P⟩ := P
  have β0 : 0 ≤ oneSidedMixRatio := by linarith [oneSidedMix_ratio.1]
  refine ⟨A, Ah, L, g, κc, κ, Y, Yh, F, R, R', ⟨a1, by linarith, by linarith, a4, a4, a5, a6, a7⟩, fun B hB => (P.run B hB).thru.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru], fun B hB => (P.run B hB).back.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru],
    fun B hB => (P.run B hB).loop, fun B hB => (P.run B hB).pool, P.off, P.low, (P.run S subset_rfl).posA, P.posAh, P.two, P.cap, P.gap, P.one, P.thru, P.back, fun w hw => by linarith [P.walk w hw], fun w hw μ U E J => ?_, P.split, P.loop, P.pool,
    fun w hw μ U E J => by linarith [P.lr w hw μ U E J], fun w hw μ U E J => by linarith [P.pr w hw μ U E J]⟩
  have a := mul_le_mul_of_nonneg_left (P.low.round w hw μ U E J) β0
  have b := mul_nonneg β0 a4
  rw [mul_add] at a
  linarith [P.walk w hw]

/-- **A single link before a piece** pays as much as a node asks for. -/
theorem doorOwn_hang (P : DoorOwnDoor G lo hi o T h b) (hc : c ∉ T) (hch : G.Adj c h) (ho : ∀ y ∈ T, G.Adj c y → y = h) (o0 : 0 < o) (h1 : o ≤ lo s(c, h)) (h2 : hi s(c, h) ≤ 2 * fullCutsBand * o) : DoorOwnNode G lo hi o ({c} ∪ T) c b := by
  have hT := P.mem.1
  have := (doorShare_link hch o0 h1 h2).series P (E := 81 / 40 * o) (m := 9 / 5 * o) (fun v hv hv' => by
      rcases Finset.mem_insert.1 hv with e | e
      · exact absurd (e ▸ hv') hc
      · exact Finset.mem_singleton.1 e) (fun x hx y hy hxy => by
      rcases Finset.mem_insert.1 hx with e | e
      · exact Or.inr (ho y hy (e ▸ hxy))
      · exact Or.inl (Finset.mem_singleton.1 e)) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show ({c, h} : Finset V) ∪ T = {c} ∪ T by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((h | rfl) | h)
      exacts [Or.inl h, Or.inr hT, Or.inr h]
    · rintro (h | h)
      exacts [Or.inl (Or.inl h), Or.inr h]] at this
  exact this.mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl

end Blocks

/-! ## An open run between two nodes has something to spare -/

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N M : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A Ah L g κ : ℕ → ℝ} {Y Yh F R R' : ℕ → (Sym2 V → ℝ) → ℝ} {o t H' : ℝ} {k : ℕ → MissKind} {w : Sym2 V → ℝ}

/-- **The numbers of a run of open cuts between two nodes, with what is left over.**  As `oneSidedMix_numbers`, whose walks gain `1/2 o` that is not asked for there: `1/100 o` is left over in both numbers, and `g'` is at least `49/100 o`. -/
theorem doorOwn_numbers (K : ThreeLayout G lo hi (M + 1) S p q (fun _ => o) (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o))
    (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) (Q : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (Ah i) (L i) (g i) (κ i) o (Yh i))
    (mid : ∀ j < M, OneSidedMixInv o (L (j + 1)) (g (j + 1)) (κ (j + 1))) (ends : ∀ i, (i = 0 ∨ i = M + 1) → L i = 0 ∧ g i = 0 ∧ κ i = 0) (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) :
    ∃ L' g' κ' Y' Yh', FullCutsPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (fullCutsAll (M + 1) A o) L' g' κ' (9 / 5 * o) Y' ∧
      FullCutsPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (fullCutsAll (M + 1) Ah o) L' g' κ' (9 / 5 * o) Yh' ∧
      (0 ≤ L' ∧ 2 / 100000 * L' + 1 / 100 * o + (M * o + o) / 900000000 ≤ g' ∧ 3 / 100000 * (L' - max 0 κ' / 2) + 1 / 100 * o + (M * o + o) / 900000000 ≤ g' ∧ 49 / 100 * o + (M * o + o) / 900000000 ≤ g') ∧
      (∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → Y' w ≤ Yh' w + ∑ i ∈ Finset.range (M + 1 + 1), (Y i w - Yh i w) ∧ Yh' w ≤ ∑ i ∈ Finset.range (M + 1 + 1), Yh i w + 26 / 10 * (M * o + o)) ∧
      (o ≤ κ' ∨ Y' = missLow G (M + 1) p q (9 / 5 * o) (fun _ => o) Y ∧ Yh' = missLow G (M + 1) p q (9 / 5 * o) (fun _ => o) Yh) := by
  have h0 : 0 < o := K.frame.pos 0 K.frame.some
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have Mo : 0 ≤ M * o := by positivity
  have up : 2 * fullCutsBand * o ≤ 201 / 100 * o := by unfold fullCutsBand; linarith
  have eN : ((M + 1 : ℕ) : ℝ) * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o + o) := by unfold fullCutsBand; push_cast; ring
  have eN' : ((M + 1 : ℕ) : ℝ) * o = M * o + o := by push_cast; ring
  obtain ⟨z1, z2, z3⟩ := ends 0 (Or.inl rfl)
  obtain ⟨z4, z5, z6⟩ := ends (M + 1) (Or.inr rfl)
  have e0 := rowLengths_gain_zero h0
  set Γ : ℝ := ∑ j ∈ Finset.range M, rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range M, max 0 (-κ (j + 1)) with hD
  set E : ℝ := ∑ j ∈ Finset.range M, rowLengthsLoss (M + 1) o L g κ (j + 1) with hE
  have s1 : 1 / 2 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) := by
    rw [Finset.sum_range_succ', z1, z2]; linarith
  have s2 : 1 / 2 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) := by
    rw [Finset.sum_range_succ, z4, z5]; linarith
  have s3 : ∑ j ∈ Finset.range (M + 1 + 1), max 0 (-κ j) = D := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', z3, z6]; simp [hD]
  have s4 : ∑ j ∈ Finset.range (M + 1 + 1), rowLengthsLoss (M + 1) o L g κ j = E := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp [hE, rowLengthsLoss, RowLengthsOdd]
  -- what the parts between the ends gain together
  have f1 : (2 / 100000 - 63 / 100000000000) * (M * o) + 1 / 1000000 * E ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => (2 / 100000 - 63 / 100000000000) * o + 1 / 1000000 * rowLengthsLoss (M + 1) o L g κ (j + 1)) fun j hj => by
      have J := mid j (Finset.mem_range.1 hj)
      show _ ≤ rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1))
      unfold rowLengthsLoss
      split_ifs with u
      · exact J.gain_odd h0 u.2
      · rw [mul_zero, add_zero]; exact J.gain h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have f2 : 17 / 1000000 * (M * o) + 15 / 1000000 * D ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => 17 / 1000000 * o + 15 / 1000000 * max 0 (-κ (j + 1))) fun j hj => (mid j (Finset.mem_range.1 hj)).gain_gap h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have E0 : 0 ≤ E := Finset.sum_nonneg fun j hj => by
    have := (mid j (Finset.mem_range.1 hj)).1
    unfold rowLengthsLoss; split_ifs <;> linarith
  have D0 : 0 ≤ D := Finset.sum_nonneg fun j _ => le_max_left _ _
  have cuts : ∀ w, ∑ j ∈ Finset.range (M + 1), missCut G p q (9 / 5 * o) (fun _ => o) j w ≤ 2 * (M * o + o) := fun w => by
    refine (Finset.sum_le_card_nsmul _ _ (2 * o) fun j _ => (min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  by_contra hn
  -- the least-link bound; `b o` is what the full cuts save on a round trip
  have light : ∀ b : ℝ, 0 ≤ b → b ≤ ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) → 0 ≤ (1 + 1 / 4000000000) * (M * o + o) - b * o →
      2 / 100000 * ((1 + 1 / 4000000000) * (M * o + o) - b * o) + 1 / 100 * o + (M * o + o) / 900000000 ≤ 1 / 2 * o + Γ → False := fun b b0 hb l0 key => by
    have hb' := mul_le_mul_of_nonneg_right hb h0.le
    have b1 := mul_nonneg b0 h0.le
    have N := fun {A : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) =>
      rowLengths_light (g' := 1 / 2 * o + Γ) (κ' := max (-(9 / 5 * o)) (M * o + o - D - 4 * o)) (L' := (1 + 1 / 4000000000) * (M * o + o) - b * o) K P up (by linarith) s1 s2 l0
        (by rw [eN, eN']; linarith) (le_max_left _ _) ((max_choice _ _).imp id fun e => by rw [e, s3, eN'])
    refine hn ⟨_, _, _, _, _, N P, N Q, ⟨l0, key, ?_, by linarith⟩, fun w _ => ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
    · linarith [le_max_right (-(9 / 5 * o)) (M * o + o - D - 4 * o), le_max_right 0 (max (-(9 / 5 * o)) (M * o + o - D - 4 * o))]
    · unfold missLow; rw [Finset.sum_sub_distrib]; linarith
    · unfold missLow; linarith [cuts w]
  by_cases hM : M < 1000
  · have : (M : ℝ) * o ≤ 1000 * o := mul_le_mul_of_nonneg_right (by exact_mod_cast hM.le) h0.le
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  have big : 1000 * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hM) h0.le
  by_cases hs : ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) ≤ ((M + 1 : ℕ) : ℝ) / 8000
  swap
  · have e : ((M + 1 : ℕ) : ℝ) / 8000 * o = (M * o + o) / 8000 := by rw [← eN']; ring
    exact light _ (by positivity) (not_le.1 hs).le (by rw [e]; linarith) (by rw [e]; linarith)
  by_cases hl : E ≤ (M * o + o) / 400
  swap
  · have hl := not_le.1 hl
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  -- a long run with few full cuts, in which few parts do not fit
  have N := fun {A : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} (P : ∀ i ≤ M + 1, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) o (Y i)) =>
    rowLengths_long (g' := 149 / 10000 * (M * o + o) - 6 / 25 * o) (κ' := 4875 / 10000 * (M * o + o) - 4 * o) (L' := (1 + 1 / 4000000000) * (M * o + o) + (M * o + o) / 200)
      K P up ne hs (by rw [s4, eN']; exact hl) z3.ge z6.ge (by linarith) (le_of_eq (by rw [← eN']; ring)) (by linarith) (by rw [eN, eN']; linarith) (by linarith) (le_of_eq (by rw [← eN']; ring))
  have κ1 : o ≤ 4875 / 10000 * (M * o + o) - 4 * o := by linarith
  have κ0 : 0 ≤ 4875 / 10000 * (M * o + o) - 4 * o := by linarith
  refine hn ⟨_, _, _, _, _, N P, N Q, ⟨by linarith, by linarith, by rw [max_eq_right κ0]; linarith, by linarith⟩, fun w hw => ⟨?_, ?_⟩, Or.inl κ1⟩
  · refine rowLengths_shift (a := fun i => Y i w - Yh i w) fun i _ => ?_
    simp only [rowLengthsLow]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have u0 : ∀ i, 0 ≤ portKap (M + 1) o i ∧ portKap (M + 1) o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
    have a := rowLengths_shift (G := G) (p := p) (q := q) (H' := 9 / 5 * o) (ω := fun _ => o) (w := w) (X := rowLengthsLow (M + 1) o L g κ Yh) (C := fun i w => rowLengthsLow (M + 1) o L g κ Yh i w + portKap (M + 1) o i)
      (D := fun i w => rowLengthsLow (M + 1) o L g κ Yh i w + portKap (M + 1) o i) (X' := Yh) (C' := fun i w => Yh i w + portKap (M + 1) o i) (D' := fun i w => Yh i w + portKap (M + 1) o i) (a := fun _ => 0) (N := M + 1) fun i _ => by
        classical
        have : (0 : ℝ) ≤ if RowLengthsOdd (M + 1) o L g κ i then 13 / 10 * o else 0 := by split_ifs <;> linarith
        simp only [rowLengthsLow]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    have b := fullCuts_walk_le (κ := portKap (M + 1) o) (fullCuts_row_run K Q subset_rfl) up (fun i _ => (u0 i).1) hw
    have sumκ : ∑ i ∈ Finset.range (M + 1 + 1), portKap (M + 1) o i ≤ 3 / 10 * (M * o + o) := by
      rw [Finset.sum_range_succ', show portKap (M + 1) o 0 = 0 by simp [portKap], add_zero]
      have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (fun i => portKap (M + 1) o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
      rw [Finset.card_range, nsmul_eq_mul] at this
      push_cast at this; linarith
    have c := cuts w
    rw [Finset.sum_const_zero, add_zero] at a
    rw [eN'] at b
    unfold portTour missLow at *
    linarith

/-- The first cut behind a node has `1/4 o` to spare on the way there and back (compare `doorRuns_cost_le`). -/
theorem doorOwn_cost_first {x z m β : ℝ} (o0 : 0 < o) (β1 : 1999 / 1000 ≤ β) (hx : o ≤ x) (hz : o ≤ z) (hx' : x ≤ 201 / 100 * o) (hz' : z ≤ 201 / 100 * o) (hm : min (min x z) (9 / 5 * o) ≤ m) :
    doorRunsCost o x z + 1 / 4 * o ≤ β * (2 * m) := by
  have m0 : o ≤ m := le_trans (le_min (le_min hx hz) (by linarith)) hm
  have b2 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ 2 * m)
  unfold doorRunsCost
  rcases le_total x z with h | h
  · rw [min_eq_left h] at hm ⊢
    rw [max_eq_right h]
    rcases min_choice x (9 / 5 * o) with e | e <;> rw [e] at hm <;> split_ifs with c <;> (try rw [not_and_or, not_le, not_lt] at c) <;> (try rcases c with c | c) <;> linarith
  · rw [min_eq_right h] at hm ⊢
    rw [max_eq_left h]
    rcases min_choice z (9 / 5 * o) with e | e <;> rw [e] at hm <;> split_ifs with c <;> (try rw [not_and_or, not_le, not_lt] at c) <;> (try rcases c with c | c) <;> linarith

/-- **The round trip through a run between two nodes**, against all closed offline tours, with `1/4 o` to spare. -/
theorem doorOwn_loop (K : ThreeLayout G lo hi N S p q (fun _ => o) (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o))
    (P : ∀ i ≤ N, OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) (A i) (Ah i) (L i) (g i) (max 0 (κ i)) (κ i) (Y i) (Yh i) (F i) (R i) (R' i)) :
    ∃ T : (Sym2 V → ℝ) → ℝ, (∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) T) ∧
      ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ → Even (closedDeg (growthNodes N S) μ (p 0)) → ClosedJoin (growthNodes N S) (p 0) (p N) μ → T w ≤ oneSidedMixRatio * closedCost (growthNodes N S) μ w + -(1 / 4 * o) := by
  have F' := K.frame
  have o0 : 0 < o := F'.pos 0 F'.some
  obtain ⟨β1, β2, -⟩ := oneSidedMix_ratio
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).off.memp, (P i hi).off.memq⟩
  have X : DoorRunsCuts G lo hi N S p q o k := ⟨o0, F'.cut, fun i hi => Or.inl (K.kind i hi), F'.low, K.high, F'.apart, F'.only⟩
  refine ⟨fun w => ∑ j ∈ Finset.range (N + 1), F j w + ∑ j ∈ Finset.range N, doorRunsCut G p q o j w, fun B hB => ?_, fun w hw μ U E J => ?_⟩
  · refine (X.row hm hB fun i hi {a a'} h => ?_).circle F'.last
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(P i hi).thru B ((growth_sub hi S).trans hB), (P i hi).back B ((growth_sub hi S).trans hB)]
  · have C := closed_row F' (X := Yh) (C := fun i w => Yh i w + max 0 (κ i)) (D := fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) fun i hi =>
      ⟨(P i hi).low.memp, (P i hi).low.memq, (P i hi).low.walk, (P i hi).low.round, fun w hw μ U E => by
        rw [div_le_iff₀' (by linarith)]
        linarith [(P i hi).split w hw μ U E]⟩
    have port := fun i (hi' : i < N) => And.intro (X.port hm subset_rfl hw hi' (Or.inl rfl)).1 (X.port hm subset_rfl hw hi' (Or.inr rfl)).1
    have main := (doorRuns_against (X := Yh) (C := fun i w => Yh i w + max 0 (κ i)) (D := fun i w => (F i w - 9 / 8 * o) / oneSidedMixRatio) (W := fun i => F i w) (K := fun i => doorRunsCut G p q o i w + if i = 0 then 1 / 4 * o else 0) F' hm hw β1 (fun i hi => ?_) (fun i hi => ?_) fun i hi i0 => ?_).trans
      (mul_le_mul_of_nonneg_left (C.round w hw μ U E J) (by linarith))
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 F'.some)] at main
      linarith
    · have a := (P i hi).walk w (port_row_sub hi hw)
      have b := mul_nonneg (by linarith : 0 ≤ oneSidedMixRatio) (le_max_left 0 (κ i))
      refine ⟨a, by rw [mul_add]; linarith, ?_⟩
      rw [mul_div_cancel₀ _ (by linarith : oneSidedMixRatio ≠ 0)]; linarith
    · obtain ⟨a, b⟩ := port i hi
      have c := doorOwn_cost_first o0 β1 a.1 b.1 a.2 b.2 (doorRuns_miss (G := G) (p := p) (q := q) (i := i) (w := w) o0)
      unfold doorRunsCut
      split_ifs <;> linarith
    · obtain ⟨a, b⟩ := port i hi
      have c := (doorRuns_cost_le o0 β1 a.1 b.1 a.2 b.2 (doorRuns_miss (G := G) (p := p) (q := q) (i := i) (w := w) o0)).2
      rw [ite_eq_right i0, add_zero]
      exact c

/-- **A closed tour that joins the two nodes of a run costs at least `o` more than the least-link bound**, whatever the parts between them save: it passes the first cut twice. -/
theorem doorOwn_round (X : MissFrame G lo (M + 1) S p q (fun _ => o) (fun _ => o) k (9 / 5 * o)) {Z : ℕ → (Sym2 V → ℝ) → ℝ} (hκ : ∀ i ≤ M + 1, -o ≤ κ i) (κ0 : κ 0 = 0) (κN : κ (M + 1) = 0)
    (P : ∀ i ≤ M + 1, ClosedPart G lo hi (S i) (p i) (q i) (Z i) (fun w => Z i w + max 0 (κ i)) fun w => Z i w + κ i) (hw : GrowthOk G (growthNodes (M + 1) S) lo hi w) {μ : Sym2 V → ℕ}
    (U : ClosedUse G (growthNodes (M + 1) S) (p 0) (p (M + 1)) μ) (E : Even (closedDeg (growthNodes (M + 1) S) μ (p 0))) (J : ClosedJoin (growthNodes (M + 1) S) (p 0) (p (M + 1)) μ) :
    missLow G (M + 1) p q (9 / 5 * o) (fun _ => o) Z w + o ≤ closedCost (growthNodes (M + 1) S) μ w := by
  have o0 : 0 < o := X.pos 0 X.some
  have hm : ∀ i ≤ M + 1, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(P i hi).memp, (P i hi).memq⟩
  have link : ∀ i < M + 1, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ w s(x, y) := fun i hi x y hx hy h =>
    (X.low i hi x y hx hy h).trans (hw x y ⟨h, growth_sub hi.le S (by rcases hx with rfl | rfl; exacts [(hm i hi.le).1, (hm i hi.le).2]), growth_sub hi S (by rcases hy with rfl | rfl; exacts [(hm _ hi).1, (hm _ hi).2])⟩).1
  have low : ∀ i < M + 1, o ≤ missCut G p q (9 / 5 * o) (fun _ => o) i w := fun i hi => doorAlone_cut_ge (by linarith) (by linarith) (link i hi)
  have le : ∀ {i : ℕ} {x y : V}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ w s(x, y) := fun {i x y} hx hy h => by
    rw [← missWeight_adj (m := 2 * o) (w := w) h]
    unfold missCut firstCut growthCut
    refine (min_le_left _ _).trans ?_
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)]
  have cap : ∀ i, missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ 9 / 5 * o := fun i => (min_le_right _ _).trans (min_le_left _ _)
  have main := (doorRuns_against (X := Z) (C := fun i w => Z i w + max 0 (κ i)) (D := fun i w => Z i w + κ i) (W := fun i => 2 * Z i w - if i = 0 ∨ i = M + 1 then 0 else 7 / 8 * o)
      (K := fun i => 2 * missCut G p q (9 / 5 * o) (fun _ => o) i w + if i = 0 then 2 * missCut G p q (9 / 5 * o) (fun _ => o) 0 w else 7 / 8 * o) X hm hw (β := 2) (by norm_num) (fun i hi => ?_) (fun i hi => ?_) fun i hi i0 => ?_).trans
    (mul_le_mul_of_nonneg_left ((closed_row X P).round w hw μ U E J) (by norm_num))
  · have s1 : ∑ i ∈ Finset.range (M + 1 + 1), (if i = 0 ∨ i = M + 1 then 0 else 7 / 8 * o) = M * (7 / 8 * o) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_congr rfl fun i hi => ite_eq_right (by have := Finset.mem_range.1 hi; omega)]
      simp
    have s2 : ∑ i ∈ Finset.range (M + 1), (if i = 0 then 2 * missCut G p q (9 / 5 * o) (fun _ => o) 0 w else 7 / 8 * o) = M * (7 / 8 * o) + 2 * missCut G p q (9 / 5 * o) (fun _ => o) 0 w := by
      rw [Finset.sum_range_succ']; simp
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, s1, s2, ← Finset.mul_sum, ← Finset.mul_sum] at main
    have := low 0 (Nat.succ_pos M)
    unfold missLow
    linarith
  · have a := le_max_left 0 (κ i)
    have b := hκ i hi
    split_ifs with c
    · have : κ i = 0 := by rcases c with rfl | rfl <;> assumption
      rw [this]
      refine ⟨by linarith, by rw [max_self]; linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
  · have := low i hi
    split_ifs with c
    · subst c; linarith
    · linarith
  · have a : missCut G p q (9 / 5 * o) (fun _ => o) i w ≤ oneSidedMixPort G p q o i w (p i) := oneSidedMix_port_ge (fun y hy h => le (Or.inl rfl) hy h) ((cap i).trans (by linarith))
    have b : o ≤ oneSidedMixPort G p q o i w (q i) := oneSidedMix_port_ge (fun y hy h => link i hi _ _ (Or.inr rfl) hy h) (by linarith)
    rw [ite_eq_right i0]
    linarith

/-- **A run of open cuts between two nodes is a block with something to spare** (`DoorOwnNode`), for any number of parts between them, each of any depth. -/
theorem doorOwn_run (K : ThreeLayout G lo hi (M + 1) S p q (fun _ => o) (fun _ => o) (fun _ => 2 * fullCutsBand * o) k (9 / 5 * o)) (M1 : 1 ≤ M)
    (P : ∀ i, 0 < i → i < M + 1 → OneSidedMixGood G lo hi (S i) (p i) (q i) o) (e0 : S 0 = {p 0}) (eN : S (M + 1) = {p (M + 1)}) (ne : ∀ i, 0 < i → i < M + 1 → p i ≠ q i) :
    DoorOwnNode G lo hi o (growthNodes (M + 1) S) (p 0) (p (M + 1)) := by
  have X := K.frame
  have o0 : 0 < o := X.pos 0 X.some
  have Mo : 0 ≤ M * o := by positivity
  have eβ : oneSidedMixRatio = 2 - 1 / 20000000000 := rfl
  have all : ∀ i, ∃ A Ah L g κ Y Yh F R R', i ≤ M + 1 → OneSidedMixInv o L g κ ∧ OneSidedMixPiece G lo hi (S i) (p i) (q i) (9 / 8 * o) A Ah L g (max 0 κ) κ Y Yh F R R' ∧ ((i = 0 ∨ i = M + 1) → L = 0 ∧ g = 0 ∧ κ = 0) := fun i => by
    have z : OneSidedMixInv o 0 0 0 := ⟨le_rfl, by norm_num, by norm_num, by linarith⟩
    by_cases h1 : i = 0
    · subst h1
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨z, by rw [← X.first, e0]; exact oneSidedMix_point _ o0.le, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    by_cases h2 : i = M + 1
    · subst h2
      exact ⟨0, 0, 0, 0, 0, _, _, _, _, _, fun _ => ⟨z, by rw [← X.last, eN]; exact oneSidedMix_point _ o0.le, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    by_cases h3 : i ≤ M + 1
    · obtain ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', I, Q⟩ := P i (by omega) (by omega)
      exact ⟨A, Ah, L, g, κ, Y, Yh, F, R, R', fun _ => ⟨I, Q, fun h => by omega⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun h => absurd h h3⟩
  choose A Ah L g κ Y Yh F R R' W using all
  have PY := fun i (hi : i ≤ M + 1) => (W i hi).2.1.full o0.le (W i hi).1.2.2.2
  have PH := fun i (hi : i ≤ M + 1) => (W i hi).2.1.fullh o0.le (W i hi).1.2.2.2
  obtain ⟨L', g', κ', Y', Yh', FY, FH, ⟨n1, n2, n3, n4⟩, cmp, alt⟩ := doorOwn_numbers K PY PH (fun j hj => (W (j + 1) (by omega)).1) (fun i hi => (W i (by omega)).2.2 hi) ne
  have k1 := FY.gap
  have m0 := le_max_left 0 κ'
  have m1 := le_max_right 0 κ'
  have hsum : ∀ w, GrowthOk G (growthNodes (M + 1) S) lo hi w → 2 * Y' w - fullCutsAll (M + 1) A o / 5000 ≤ 2 * Yh' w - fullCutsAll (M + 1) Ah o / 5000 ∧
      2 * Y' w - (fullCutsAll (M + 1) A o + 5000 * ((M * o + o) / 1000000000)) / 5000 ≤ oneSidedMixRatio * Yh' w := fun w hw => by
    obtain ⟨c1, c2⟩ := cmp w hw
    have ok : ∀ i ∈ Finset.range (M + 1 + 1), GrowthOk G (S i) lo hi w := fun i hi => port_row_sub (by have := Finset.mem_range.1 hi; omega) hw
    have s1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1 + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.gap w (ok i hi)
    have s2 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1 + 1)) => (W i (by have := Finset.mem_range.1 hi; omega)).2.1.one w (ok i hi)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at s1 s2 c1
    have e : ((M + 1 : ℕ) : ℝ) * o = M * o + o := by push_cast; ring
    unfold fullCutsAll
    rw [eβ, e] at *
    constructor <;> linarith
  obtain ⟨T, t1, t2⟩ := doorOwn_loop K fun i hi => (W i hi).2.1
  obtain ⟨T', t3, t4⟩ := doorOwn_loop (oneSidedMix_rev K) (κ := fun i => κ (M + 1 - i)) fun i _ => (W (M + 1 - i) (Nat.sub_le _ _)).2.1.flip
  simp only [firstLinks_nodes_rev, Nat.sub_zero, Nat.sub_self, ← X.first, ← X.last] at t3 t4
  -- a closed tour that joins the two nodes costs `o` more, also if the parts have no gap
  have join : ∀ {Z : (Sym2 V → ℝ) → ℝ} {Z' : ℕ → (Sym2 V → ℝ) → ℝ}, ClosedPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) Z (fun w => Z w + max 0 κ') (fun w => Z w + κ') → (∀ i ≤ M + 1, ClosedPart G lo hi (S i) (p i) (q i) (Z' i) (fun w => Z' i w + max 0 (κ i)) fun w => Z' i w + κ i) →
      (o ≤ κ' ∨ Z = missLow G (M + 1) p q (9 / 5 * o) (fun _ => o) Z') → ClosedPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) Z (fun w => Z w + max o κ') fun w => Z w + κ' := fun {Z Z'} P Q a => by
    refine ⟨P.memp, P.memq, P.walk, fun w hw μ U E J => ?_, P.split⟩
    have a1 := P.round w hw μ U E J
    rcases max_choice o κ' with e | e <;> rw [e]
    · rcases a with a | a
      · linarith
      · rw [a]
        exact doorOwn_round X (fun i hi => (W i hi).1.2.2.2) ((W 0 (by omega)).2.2 (Or.inl rfl)).2.2 ((W (M + 1) le_rfl).2.2 (Or.inr rfl)).2.2 Q hw U E J
    · linarith
  have oY := join FY.off (fun i hi => (W i hi).2.1.off) (alt.imp id And.left)
  have oH := join FH.off (fun i hi => (W i hi).2.1.low) (alt.imp id And.right)
  have m2 := le_max_left o κ'
  have m3 := le_max_right o κ'
  have m4 : max 0 κ' ≤ max o κ' := max_le_max o0.le le_rfl
  refine ⟨fullCutsAll (M + 1) A o + 5000 * ((M * o + o) / 1000000000), fullCutsAll (M + 1) Ah o + 5000 * ((M * o + o) / 1000000000), L' + (M * o + o) / 1000000000, g' - (M * o + o) / 1000000000, max o κ', κ', Y', Yh',
    fun w => 2 * Y' w - fullCutsAll (M + 1) A o / 5000 - g', T, T', ⟨by linarith, by linarith, by linarith, by linarith, by linarith, m3, by rcases max_choice o κ' with e | e <;> rw [e] <;> linarith, k1⟩, ?_⟩
  have thru : ∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p (M + 1)) (growthNodes (M + 1) S) fun w => 2 * Y' w - fullCutsAll (M + 1) A o / 5000 - g' := fun B hB => (FY.run B hB).thru.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]
  have back : ∀ B, growthNodes (M + 1) S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (p (M + 1)) (p 0) (growthNodes (M + 1) S) fun w => 2 * Y' w - fullCutsAll (M + 1) A o / 5000 - g' := fun B hB => (FY.run B hB).back.mono (fun _ h => h) subset_rfl fun w _ => by rw [threeRow_thru]
  refine ⟨fun B hB => (thru B hB).mono (fun _ h => h) subset_rfl fun w _ => by linarith, fun B hB => (back B hB).mono (fun _ h => h) subset_rfl fun w _ => by linarith,
    fun B hB => (FY.run B hB).loop.mono (fun _ h => h) subset_rfl fun w _ => by linarith, fun B hB => (FY.run B hB).pool.mono (fun _ h => h) subset_rfl fun w _ => by linarith, oY, oH,
    by linarith [(FY.run _ subset_rfl).posA], by linarith [(FH.run _ subset_rfl).posA], fun w hw => by linarith [FY.two w hw], fun w hw => by linarith [FH.two w hw], fun w hw => by linarith [(hsum w hw).1], fun w hw => (hsum w hw).2,
    thru, back, fun w hw => by linarith [(hsum w hw).2], fun w hw μ U E J => ?_, fun w hw μ U E => ?_, t1, t3, t2, fun w hw μ U E J => t4 w hw μ (oneSidedNest_use_swap U) ((oneSidedNest_ports U FY.off.memp FY.off.memq).1 E) (oneSidedNest_join_swap J FY.off.memp)⟩
  · have a := mul_le_mul_of_nonneg_left (oH.round w hw μ U E J) (by rw [eβ]; norm_num : 0 ≤ oneSidedMixRatio)
    have b := (hsum w hw).2
    rw [eβ] at *
    linarith
  · -- two closed tours, one from each end
    have key : Yh' w - o ≤ closedCost (growthNodes (M + 1) S) μ w := by
      rcases alt with a | a
      · linarith [FH.off.split w hw μ U E]
      · refine le_trans ?_ ((closed_row X fun i hi => (PH i hi).off).split w hw μ U E)
        rw [a.2]
        refine oneSidedMix_split_ge X (fun i hi => ⟨(PH i hi).off.memp, (PH i hi).off.memq⟩) hw (by omega) fun i hi => ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [(PH i hi).gap]⟩
    have := mul_le_mul_of_nonneg_left key (by rw [eβ]; norm_num : 0 ≤ oneSidedMixRatio)
    have := (hsum w hw).2
    rw [eβ] at *
    linarith

/-- **The same inside a row**: the parts `0, …, D` have two ports each, the `D` cuts between them are open, the node `c` is linked to both ports of part `0`, and the node `h` to both ports of part `D` (compare `doorAny_run`). -/
theorem doorOwn_window {D : ℕ} {c h : V} (o0 : 0 < o) (P : ∀ n ≤ D, OneSidedMixGood G lo hi (S n) (p n) (q n) o) (two : ∀ n ≤ D, p n ≠ q n) (cut : ∀ n < D, MissCut G p q n (k n)) (op : ∀ n < D, ThreeOpen (k n))
    (bnd : ∀ n < D, ∀ x y, (x = p n ∨ x = q n) → (y = p (n + 1) ∨ y = q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o)
    (apart : ∀ a b, a < b → b ≤ D → Disjoint (S a) (S b)) (only : ∀ a b, a < b → b ≤ D → ∀ x ∈ S a, ∀ y ∈ S b, G.Adj x y → b = a + 1 ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b))
    (hch : c ≠ h) (nch : ¬ G.Adj c h) (hc : ∀ n ≤ D, c ∉ S n) (hh : ∀ n ≤ D, h ∉ S n)
    (c1 : ∀ y, (y = p 0 ∨ y = q 0) → G.Adj c y) (c2 : ∀ n ≤ D, ∀ y ∈ S n, G.Adj c y → n = 0 ∧ (y = p 0 ∨ y = q 0) ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o)
    (h1 : ∀ x, (x = p D ∨ x = q D) → G.Adj x h) (h2 : ∀ n ≤ D, ∀ x ∈ S n, G.Adj x h → n = D ∧ (x = p D ∨ x = q D) ∧ o ≤ lo s(x, h) ∧ hi s(x, h) ≤ 2 * fullCutsBand * o)
    {E : Finset V} (hE : ∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S n) ∨ v = h) : DoorOwnNode G lo hi o E c h := by
  have mid : ∀ {α : Type} {a b : α} {f : ℕ → α} {n : ℕ}, n ≤ D → oneSidedMixIns a b D 0 f (n + 1) = f n := fun {α a b f n} hn => by rw [oneSidedMix_ins_mid hn, Nat.zero_add]
  have z0 : ∀ {α : Type} {a b : α} {f : ℕ → α}, oneSidedMixIns a b D 0 f 0 = a := rfl
  have port : ∀ {n x}, n ≤ D → (x = p n ∨ x = q n) → x ∈ S n := fun hn hx => by
    rcases hx with rfl | rfl
    exacts [(P _ hn).mem.1, (P _ hn).mem.2]
  have idx : ∀ m, m ≤ D + 1 + 1 → m = 0 ∨ (∃ n, n ≤ D ∧ m = n + 1) ∨ m = D + 1 + 1 := fun m hm => by
    rcases m with _ | n
    · exact Or.inl rfl
    · by_cases hn : n ≤ D
      · exact Or.inr (Or.inl ⟨n, hn, rfl⟩)
      · exact Or.inr (Or.inr (by omega))
  have ct : ∀ m, m < D + 1 + 1 → m = 0 ∨ (∃ n, n < D ∧ m = n + 1) ∨ m = D + 1 := fun m hm => by
    rcases m with _ | n
    · exact Or.inl rfl
    · by_cases hn : n < D
      · exact Or.inr (Or.inl ⟨n, hn, rfl⟩)
      · exact Or.inr (Or.inr (by omega))
  have k0 : MissCut G (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) 0 .full := fun x y hx hy => by
    rw [mid (Nat.zero_le D), mid (Nat.zero_le D)] at hy
    obtain rfl : x = c := hx.elim id id
    exact c1 y hy
  have links : ∀ m < D + 1 + 1, ∀ x y, (x = oneSidedMixIns c h D 0 p m ∨ x = oneSidedMixIns c h D 0 q m) → (y = oneSidedMixIns c h D 0 p (m + 1) ∨ y = oneSidedMixIns c h D 0 q (m + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o := by
    intro m hm x y hx hy hxy
    rcases ct m hm with rfl | ⟨n, hn, rfl⟩ | rfl
    · rw [mid (Nat.zero_le D), mid (Nat.zero_le D)] at hy
      obtain rfl : x = c := hx.elim id id
      exact (c2 0 (Nat.zero_le D) y (port (Nat.zero_le D) hy) hxy).2.2
    · rw [mid hn.le, mid hn.le] at hx
      rw [mid hn, mid hn] at hy
      exact bnd n hn x y hx hy hxy
    · rw [mid le_rfl, mid le_rfl] at hx
      rw [oneSidedMix_ins_last, oneSidedMix_ins_last] at hy
      obtain rfl : y = h := hy.elim id id
      exact (h2 D le_rfl x (port le_rfl hx) hxy).2.2
  have cuts : ∀ m < D + 1 + 1, MissCut G (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) m (doorAnyKinds .full D k m) := fun m hm => by
    rcases ct m hm with rfl | ⟨n, hn, rfl⟩ | rfl
    · exact k0
    · rw [show doorAnyKinds .full D k (n + 1) = k n from ite_eq_left hn]
      exact oneSidedMix_cut_congr (cut n hn) (mid hn.le) (mid hn.le) (mid hn) (mid hn)
    · rw [show doorAnyKinds .full D k (D + 1) = .full from ite_eq_right (lt_irrefl D)]
      intro x y hx hy
      rw [mid le_rfl, mid le_rfl] at hx
      rw [oneSidedMix_ins_last, oneSidedMix_ins_last] at hy
      obtain rfl : y = h := hy.elim id id
      exact h1 x hx
  have opn : ∀ m, 0 < m → m < D + 1 + 1 → ThreeOpen (doorAnyKinds .full D k m) := fun m m0 hm => by
    rcases ct m hm with rfl | ⟨n, hn, rfl⟩ | rfl
    · omega
    · rw [show doorAnyKinds .full D k (n + 1) = k n from ite_eq_left hn]; exact op n hn
    · rw [show doorAnyKinds .full D k (D + 1) = .full from ite_eq_right (lt_irrefl D)]; exact Or.inl rfl
  have dis : ∀ a b, a < b → b ≤ D + 1 + 1 → Disjoint (oneSidedMixIns {c} {h} D 0 S a) (oneSidedMixIns {c} {h} D 0 S b) := fun a b hab hb => by
    rcases idx b hb with rfl | ⟨n, hn, rfl⟩ | rfl
    · omega
    · rw [mid hn]
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · exact Finset.disjoint_singleton_left.2 (hc n hn)
      · rw [mid hn']; exact apart _ _ (by omega) hn
      · omega
    · rw [oneSidedMix_ins_last]
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · exact Finset.disjoint_singleton.2 hch
      · rw [mid hn']; exact Finset.disjoint_singleton_right.2 (hh n' hn')
      · omega
  have dis' : ∀ a ≤ D + 1 + 1, ∀ b ≤ D + 1 + 1, a ≠ b → Disjoint (oneSidedMixIns {c} {h} D 0 S a) (oneSidedMixIns {c} {h} D 0 S b) := fun a ha b hb hab => by
    rcases Nat.lt_or_gt_of_ne hab with u | u
    exacts [dis a b u hb, (dis b a u ha).symm]
  have onl : ∀ a b, a < b → b ≤ D + 1 + 1 → ∀ x ∈ oneSidedMixIns {c} {h} D 0 S a, ∀ y ∈ oneSidedMixIns {c} {h} D 0 S b, G.Adj x y →
      b = a + 1 ∧ (x = oneSidedMixIns c h D 0 p a ∨ x = oneSidedMixIns c h D 0 q a) ∧ (y = oneSidedMixIns c h D 0 p b ∨ y = oneSidedMixIns c h D 0 q b) := fun a b hab hb x hx y hy hxy => by
    rcases idx b hb with rfl | ⟨n, hn, rfl⟩ | rfl
    · omega
    · rw [mid hn] at hy
      rw [mid hn, mid hn]
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · obtain rfl : x = c := Finset.mem_singleton.1 hx
        obtain ⟨rfl, hy', -⟩ := c2 n hn y hy hxy
        exact ⟨rfl, Or.inl rfl, hy'⟩
      · rw [mid hn'] at hx
        rw [mid hn', mid hn']
        obtain ⟨e, e1, e2⟩ := only _ _ (by omega) hn x hx y hy hxy
        exact ⟨by omega, e1, e2⟩
      · omega
    · rw [oneSidedMix_ins_last] at hy
      rw [oneSidedMix_ins_last, oneSidedMix_ins_last]
      obtain rfl : y = h := Finset.mem_singleton.1 hy
      rcases idx a (by omega) with rfl | ⟨n', hn', rfl⟩ | rfl
      · obtain rfl : x = c := Finset.mem_singleton.1 hx
        exact absurd hxy nch
      · rw [mid hn'] at hx
        rw [mid hn', mid hn']
        obtain ⟨rfl, hx', -⟩ := h2 n' hn' x hx hxy
        exact ⟨rfl, hx', Or.inl rfl⟩
      · omega
  have inner : ∀ m, 0 < m → m < D + 1 + 1 → ∃ n, n ≤ D ∧ m = n + 1 := fun m a b => ⟨m - 1, by omega, by omega⟩
  have PP : ∀ m, 0 < m → m < D + 1 + 1 → OneSidedMixGood G lo hi (oneSidedMixIns {c} {h} D 0 S m) (oneSidedMixIns c h D 0 p m) (oneSidedMixIns c h D 0 q m) o := fun m a b => by
    obtain ⟨n, hn, rfl⟩ := inner m a b
    rw [mid hn, mid hn, mid hn]; exact P n hn
  have ne : ∀ m, 0 < m → m < D + 1 + 1 → oneSidedMixIns c h D 0 p m ≠ oneSidedMixIns c h D 0 q m := fun m a b => by
    obtain ⟨n, hn, rfl⟩ := inner m a b
    rw [mid hn, mid hn]; exact two n hn
  have eL : oneSidedMixIns c h D 0 p (D + 1 + 1) = oneSidedMixIns c h D 0 q (D + 1 + 1) := by rw [oneSidedMix_ins_last, oneSidedMix_ins_last]
  have eN : oneSidedMixIns {c} {h} D 0 S (D + 1 + 1) = {oneSidedMixIns c h D 0 p (D + 1 + 1)} := by rw [oneSidedMix_ins_last, oneSidedMix_ins_last]
  have K : ThreeLayout G lo hi (D + 1 + 1) (oneSidedMixIns {c} {h} D 0 S) (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) (fun _ => o) (fun _ => o) (fun _ => 2 * fullCutsBand * o) (doorAnyKinds .full D k) (9 / 5 * o) :=
      ⟨⟨Nat.succ_pos _, rfl, eL, fun _ _ => o0, cuts, fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).1, dis', onl, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => le_rfl⟩, fun _ _ => by unfold fullCutsBand; constructor <;> linarith,
        fun m hm => (Nat.eq_zero_or_pos m).elim (fun e => by subst e; exact Or.inl rfl) fun m0 => opn m m0 hm, fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).2⟩
  have key := doorOwn_run K (Nat.succ_pos D) PP rfl eN ne
  rw [oneSidedMix_ins_last, z0] at key
  rwa [show growthNodes (D + 1 + 1) (oneSidedMixIns {c} {h} D 0 S) = E by
    ext v
    rw [hE]
    simp only [growthNodes, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨m, hm, hv⟩
      rcases idx m (by omega) with rfl | ⟨n, hn, rfl⟩ | rfl
      · exact Or.inl (Finset.mem_singleton.1 hv)
      · rw [mid hn] at hv; exact Or.inr (Or.inl ⟨n, hn, hv⟩)
      · rw [oneSidedMix_ins_last] at hv; exact Or.inr (Or.inr (Finset.mem_singleton.1 hv))
    · rintro (rfl | ⟨n, hn, hv⟩ | rfl)
      · exact ⟨0, by omega, Finset.mem_singleton_self v⟩
      · exact ⟨n + 1, by omega, by rwa [mid hn]⟩
      · exact ⟨D + 1 + 1, by omega, by rw [oneSidedMix_ins_last]; exact Finset.mem_singleton_self v⟩] at key

end Run

/-! ## Rows -/

/-- **The only condition on the order of the cuts** `0, …, M` of a row: every run with a door at both ends satisfies `C`.  Nothing is asked about single links. -/
def DoorOwnOrderOf (C : ℕ → ℕ → Prop) (M : ℕ) (k : ℕ → MissKind) : Prop := ∀ i j, j ≤ M → DoorBothRun k i j → C (j - (i + 1)) (doorBothCount k i j)

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o H' : ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind}

/-- **A row in which every two-door run satisfies a condition that is enough (`DoorShareFits`) is a part**, for any number of parts, with single links beside the runs or not.  The proof goes from the last part to the first, as `doorBoth_good_of`.
From a door on the rest of the row owes nothing (`DoorOwnDoor`), and from a node on it has something to spare (`DoorOwnNode`); behind a two-door run there is always a node. -/
theorem doorOwn_good_of {C : ℕ → ℕ → Prop} (fits : DoorShareFits C) (X : DoorPairsLayout (DoorOwnOrderOf C) G lo hi N S p q H o k H') (hspan : OneSidedMixSpan G lo hi) (P₀ : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) (H i)) : OneSidedMixGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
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
  let A : ℕ → Prop := fun i => (J i → k (i - 1) = .one ∨ k (i - 1) = .into) → ∀ b, (b = p i ∨ b = q i) → DoorOwnDoor G lo hi o (T i) b (p N)
  let B : ℕ → Prop := fun i => ∀ c, c ∉ T i → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → DoorOwnNode G lo hi o ({c} ∪ T i) c (p N)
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
  -- the run behind cut `i`, if it ends at a door
  have both : ∀ {i D}, (k i = .one ∨ k i = .into) → 0 < D → (∀ n < D, ThreeOpen (k (i + 1 + n))) → (k (i + 1 + D) = .out ∨ k (i + 1 + D) = .one) → DoorBothRun k i (i + 1 + D) := fun {i D} hk a0 a2 a3 =>
    ⟨hk, a3.symm, by omega, fun l l1 l2 => by
      have := a2 (l - (i + 1)) (by omega)
      rwa [show i + 1 + (l - (i + 1)) = l by omega] at this⟩
  have rich : ∀ {i D}, i + 1 + D < N → DoorBothRun k i (i + 1 + D) → C D (∑ n ∈ Finset.range D, doorBothOne (k (i + 1 + n))) := fun {i D} a1 hR => by
    have h := X.order i _ (by omega) hR
    unfold doorBothCount at h
    rwa [Nat.add_sub_cancel_left] at h
  have up : ∀ {i j v}, i ≤ j → v ∈ T j → v ∈ T i := fun hij hv => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv
    exact (hT _ _).2 ⟨l, by omega, b2, b3⟩
  have away : ∀ {i j v}, i < j → i ≤ N → v ∈ S i → v ∉ T j := fun hij hi hv hv' => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv'
    exact Finset.disjoint_left.1 (F.apart _ hi l b2 (by omega)) hv b3
  -- a piece `E` with the parts `i, …, i + D`, and then on from its node `z`
  have glue : ∀ {i D : ℕ} {z a : V} {r₁ D₁ s₁ E₁ c₁ m₁ r₂ D₂ s₂ E₂ c₂ m₂ : ℝ} {C E : Finset V}, i + D < N → (∀ c ∈ C, c ∉ T i ∧ ∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → (∀ v, v ∈ E ↔ v ∈ C ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = z) → (z ∈ S (i + D) ∨ z ∈ T (i + D + 1)) →
      (∀ x y, (x = p (i + D) ∨ x = q (i + D)) → (y = p (i + D + 1) ∨ y = q (i + D + 1)) → G.Adj x y → x = z ∨ y = z) → DoorShareBlock G lo hi o E a z r₁ D₁ s₁ E₁ c₁ m₁ → DoorShareBlock G lo hi o (insert z (T (i + D + 1))) z (p N) r₂ D₂ s₂ E₂ c₂ m₂ →
      E₁ - s₂ ≤ 81 / 40 * o → E₂ - s₁ ≤ 81 / 40 * o → m₂ - c₁ ≤ 9 / 5 * o → m₁ - c₂ ≤ 9 / 5 * o →
      DoorShareBlock G lo hi o (C ∪ T i) a (p N) (r₁ + r₂) (D₁ + D₂) (s₁ + s₂) (81 / 40 * o) (c₁ + c₂) (9 / 5 * o) := by
    intro i D z a r₁ D₁ s₁ E₁ c₁ m₁ r₂ D₂ s₂ E₂ c₂ m₂ C E a1 hC hE hz onl hR hA e1 e2 n1 n2
    have zT : z ∈ T i := hz.elim (fun u => (hT _ _).2 ⟨_, by omega, by omega, u⟩) (up (by omega))
    have := hR.series hA (fun v hv hvT => ?_) (fun x hx y hy hxy => ?_) e1 e2 n1 n2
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
  let Ct : ℕ → Prop := fun i => ∀ c, (c = p i ∨ c = q i) → (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) → ((∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y) ∨ k i = .one ∨ (k i = .into ∧ i = 0)) →
      DoorOwnNode G lo hi o (insert c (T (i + 1))) c (p N)
  -- the same from the door of a cut
  have exit : ∀ i < N, Ct i → (k i = .out ∨ k i = .one) → ∃ c c', GrowthPair p q i c c' ∧ (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) ∧ (∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → x = c) ∧ DoorOwnNode G lo hi o (insert c (T (i + 1))) c (p N) := by
    intro i hi hC hk
    obtain ⟨c, c', hcc, hy, no, out⟩ := oneSidedMix_door (F.cut i hi) hk
    exact ⟨c, c', hcc, hy, fun x y hx hy hxy => (miss_port hcc hx).resolve_right fun e => no y hy (e ▸ hxy), hC c hcc.left hy (hk.imp (fun e => out e) fun e => Or.inl e)⟩
  -- a run that ends before a node, from a node `c` with links to both ports or to one
  have ahead : ∀ {i D c h}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → OneSidedMixHub G p q (i + D) h → c ∉ T i → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
      (∀ y, (y = p i ∨ y = q i) → G.Adj c y) → (∀ y, (y = p i ∨ y = q i) → G.Adj c y → o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h) → DoorOwnNode G lo hi o E c h := by
    intro i D c h i0 a1 a2 a3 h0 h2 c1 lim E hE
    have hhS : h ∈ S (i + D + 1) := port a1 a3.1
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    refine doorOwn_window (S := fun n => S (i + n)) (p := fun n => p (i + n)) (q := fun n => q (i + n)) (k := fun n => k (i + n)) o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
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
  -- a run from a door to a door `d`, without a link
  have behind : ∀ {i D b d}, 0 < D → i + D < N → 0 < i → (∀ n < D, ThreeOpen (k (i + n))) → C D (∑ n ∈ Finset.range D, doorBothOne (k (i + n))) → (b = p i ∨ b = q i) → (d = p (i + D) ∨ d = q (i + D)) → (∃ h, (h = p (i + D + 1) ∨ h = q (i + D + 1)) ∧ G.Adj d h) →
      (∀ x y, (x = p (i + D) ∨ x = q (i + D)) → (y = p (i + D + 1) ∨ y = q (i + D + 1)) → G.Adj x y → x = d) → ∀ E : Finset V, (∀ v, v ∈ E ↔ ∃ n ≤ D, v ∈ S (i + n)) → DoorShareRun G lo hi o E b d := by
    intro i D b d a0 a1 i0 a2 si hb hd ⟨h, hh, hdh⟩ onl E hE
    have hhS : h ∈ S (i + D + 1) := port a1 hh
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    obtain ⟨Q', p', q', Y, good, e0, e1, nodes⟩ := doorShare_window (S := fun n => S (i + n)) (p := fun n => p (i + n)) (q := fun n => q (i + n)) (k := fun n => k (i + n)) a0 hb hd o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => oneSidedMix_cut_congr (F.cut (i + n) (by omega)) rfl rfl rfl rfl) a2 (fun n hn x y hx hy hxy => bnd (i := i + n) (by omega) hx hy hxy) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => by
        obtain ⟨e, e1, e2⟩ := F.only _ _ (by omega) (by omega) x hx y hy hxy
        exact ⟨by omega, e1, e2⟩) (fun n hn u => away (by omega) (by omega) u hhT) hdh (fun n hn x hx hxh => by
        obtain ⟨e, e1, e2⟩ := F.only (i + n) (i + D + 1) (by omega) a1 x hx h hhS hxh
        obtain rfl : n = D := by omega
        exact ⟨rfl, onl x h e1 e2 hxh⟩) (bnd a1 hd hh hdh)
    have key := fits Y good si
    rw [e0, e1] at key
    rwa [show growthNodes D Q' = E by ext v; rw [nodes, hE]] at key
  have cont : ∀ i < N, (∀ l, i < l → l ≤ N → A l ∧ B l ∧ (l < N → Ct l)) → Ct i := by
    intro i hi H c hc ⟨h, hh, hch⟩ nx
    obtain ⟨hA, hB, -⟩ := H (i + 1) (by omega) hi
    have cS := port hi.le hc
    have cT := disj hi cS
    by_cases all : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y
    · exact hB c cT (fun y hy => ⟨all y hy, bnd hi hc hy (all y hy)⟩) fun y hy hcy => (edge cS hy hcy).2
    have nx := nx.resolve_left all
    have hk : k i = .one ∨ k i = .into := nx.imp id And.left
    obtain ⟨h', hhh⟩ := oneSided_other hh
    have no : ¬ G.Adj c h' := fun u => all fun z hz => by
      rcases miss_port hhh hz with rfl | rfl <;> assumption
    have single : ∀ y ∈ T (i + 1), G.Adj c y → y = h := fun y hy hcy => (miss_port hhh (edge cS hy hcy).2).resolve_right fun e => no (e ▸ hcy)
    exact doorOwn_hang (hA (fun _ => by rw [Nat.add_sub_cancel]; exact hk) h hh) cT hch single o0 (bnd hi hc hh hch).1 (bnd hi hc hh hch).2
  have main : ∀ d i, N ≤ i + d → i ≤ N → 0 < i → A i ∧ B i ∧ (i < N → Ct i) := by
    intro d
    induction d with
    | zero =>
      intro i hd hle _
      obtain rfl : i = N := by omega
      have e := F.last
      have one : ∀ {b}, (b = p i ∨ b = q i) → b = p i := fun h => h.elim id fun h => h.trans e.symm
      have PN : DoorOwnDoor G lo hi o (T i) (p i) (p i) := by
        have := doorOwn_block ((P i le_rfl).block le_rfl o0.le) le_rfl
        rw [← e] at this
        rwa [last]
      exact ⟨fun _ b hb => one hb ▸ PN, fun c hc h1 h2 => doorOwn_hang PN hc (h1 _ (Or.inl rfl)).1 (fun y hy h => one (h2 y hy h)) o0 (h1 _ (Or.inl rfl)).2.1 (h1 _ (Or.inl rfl)).2.2, fun u => absurd u (Nat.lt_irrefl _)⟩
    | succ d ih =>
      intro i hd hle i0
      rcases Nat.lt_or_ge i N with hiN | hiN
      swap
      · exact ih i (by omega) hle i0
      have H : ∀ l, i < l → l ≤ N → A l ∧ B l ∧ (l < N → Ct l) := fun l h1 h2 => ih l (by omega) h2 (by omega)
      have C := cont i hiN H
      rw [← and_assoc]
      refine ⟨?_, fun _ => C⟩
      have none' : ∀ c ∈ (∅ : Finset V), c ∉ T i ∧ ∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i := fun c hc => absurd hc (Finset.notMem_empty c)
      have single : ∀ {c}, c ∉ T i → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → ∀ c' ∈ ({c} : Finset V), c' ∉ T i ∧ ∀ y ∈ T i, G.Adj c' y → y = p i ∨ y = q i := fun h0 h2 c' hc' => by
        rw [Finset.mem_singleton.1 hc']; exact ⟨h0, h2⟩
      -- on from the node behind a run
      have onward : ∀ {D h}, i + D < N → OneSidedMixHub G p q (i + D) h → (i + D + 1 < N → k (i + D) = .into) → h ∈ T (i + D + 1) ∧ DoorOwnDoor G lo hi o (insert h (T (i + D + 1))) h (p N) := fun {D h} a1 a3 a4 => by
        have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, port a1 a3.1⟩
        rw [Finset.insert_eq_self.2 hhT]
        refine ⟨hhT, (ih (i + D + 1) (by omega) a1 (by omega)).1 (fun u => ?_) h a3.1⟩
        obtain ⟨D', b0, b1, b2, b3⟩ := u
        rw [Nat.add_sub_cancel]
        exact Or.inr (a4 (by omega))
      have kinds : (k i = .out ∨ k i = .one) ∨ (ThreeOpen (k i) ∨ k i = .into) := by
        unfold ThreeOpen; cases k i <;> simp
      rcases kinds with hk | hk
      · -- the part has a door
        obtain ⟨c, c', hcc, -, out, K⟩ := exit i hiN C hk
        have cS := port hiN.le hcc.left
        refine ⟨fun _ b hb => ?_, fun c₀ h0 h1 h2 => ?_⟩
        · have R : OneSidedMixBlock G lo hi o (S i) b c 0 := by
            rcases miss_port hcc hb with rfl | rfl
            exacts [((P' i hiN.le hcc).block le_rfl o0.le).close hspan o0, (P' i hiN.le (miss_swap hcc)).block le_rfl o0.le]
          have := glue (D := 0) (C := ∅) hiN none' (fun v => ?_) (Or.inl cS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) (doorOwn_block R le_rfl) K (by linarith) (by linarith) (by linarith) (by linarith)
          · rw [Finset.empty_union] at this
            exact (this).mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl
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
          refine (glue (D := 0) (C := {c₀}) hiN (single h0 h2) (fun v => ?_) (Or.inl cS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) (doorOwn_block (R.mono (r' := 0) (by linarith)) le_rfl) K (by linarith) (by linarith) (by linarith) (by linarith)).mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact or_congr_right ⟨fun u => Or.inl ⟨0, le_rfl, u⟩, fun u => by
            rcases u with ⟨n, hn, u⟩ | rfl
            · obtain rfl : n = 0 := by omega
              exact u
            · exact cS⟩
      · refine ⟨fun hn b hb => ?_, fun c h0 h1 h2 => ?_⟩
        · -- a run from the port `b` to a node
          rcases stop (N - (i + 1)) i (by omega) hk with ⟨D, h, a1, a2, a3, a4⟩ | hJ
          swap
          · -- a run to a door: the node there pays for it
            have kc := hn hJ
            obtain ⟨D, a0, a1, a2, a3⟩ := hJ
            obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            rw [Nat.add_sub_cancel] at kc
            obtain ⟨d, d', hdd, hdh, out, K⟩ := exit (j + 1 + D) a1 ((H (j + 1 + D) (by omega) a1.le).2.2 a1) a3
            have dS := port a1.le hdd.left
            obtain ⟨E, hE⟩ := piece ∅ (j + 1) D d
            have := glue a1 none' hE (Or.inl dS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) (behind a0 a1 i0 a2 (rich a1 (both kc a0 a2 a3)) hb hdd.left hdh out E fun v => by
              rw [hE]
              exact ⟨fun u => by
                rcases u with u | u | rfl
                exacts [absurd u (Finset.notMem_empty v), u, ⟨D, le_rfl, dS⟩], fun u => Or.inr (Or.inl u)⟩) K (by linarith) (by linarith) (by linarith) (by linarith)
            rw [Finset.empty_union] at this
            exact (this).mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl
          obtain ⟨hhT, K⟩ := onward a1 a3 a4
          obtain ⟨E, hE⟩ := piece ∅ i D h
          have := glue a1 none' hE (Or.inr hhT) (fun x y hx hy hxy => Or.inr (a3.2.2 x y hx hy hxy)) (doorOwn_block (alone i0 a1 a2 a3 hb E fun v => (hE v).trans (or_iff_right (Finset.notMem_empty v))) le_rfl) K (by linarith) (by linarith) (by linarith) (by linarith)
          rw [Finset.empty_union] at this
          exact (this).mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl
        · rcases stop (N - (i + 1)) i (by omega) hk with ⟨D, h, a1, a2, a3, a4⟩ | ⟨D, a0, a1, a2, a3⟩
          · -- a run between two nodes
            obtain ⟨hhT, K⟩ := onward a1 a3 a4
            obtain ⟨E, hE⟩ := piece {c} i D h
            have := glue a1 (single h0 h2) hE (Or.inr hhT) (fun x y hx hy hxy => Or.inr (a3.2.2 x y hx hy hxy))
              (ahead i0 a1 a2 a3 h0 h2 (fun y hy => (h1 y hy).1) (fun y hy _ => (h1 y hy).2) E fun v => by rw [hE, Finset.mem_singleton]) K (by linarith) (by linarith) (by linarith) (by linarith)
            exact (this).mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl
          · -- a run from the node `c` to a door
            obtain ⟨d, d', hdd, -, out, K⟩ := exit (i + D) a1 ((H (i + D) (by omega) a1.le).2.2 a1) a3
            have dS := port a1.le hdd.left
            obtain ⟨E, hE⟩ := piece {c} i D d
            refine (glue a1 (single h0 h2) hE (Or.inl dS) (fun x y hx hy hxy => Or.inl (out x y hx hy hxy)) (doorOwn_block (astern i0 a1 a2 hdd.left h0 h2 h1 E fun v => ?_) le_rfl) K (by linarith) (by linarith) (by linarith) (by linarith)).mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl
            rw [hE, Finset.mem_singleton]
            exact ⟨fun u => by
              rcases u with u | u | rfl
              exacts [Or.inr u, Or.inl u, Or.inl ⟨D, le_rfl, dS⟩], fun u => u.elim (fun u => Or.inr (Or.inl u)) Or.inl⟩
  -- the first part has one port only
  have N0 := F.some
  obtain ⟨x, y, hx, hy, hxy⟩ := oneSidedNest_some (F.cut 0 N0)
  have e0 := F.first
  have one : ∀ {x}, (x = p 0 ∨ x = q 0) → x = p 0 := fun h => h.elim id fun h => h.trans e0.symm
  have kinds : (ThreeOpen (k 0) ∨ k 0 = .out) ∨ (k 0 = .one ∨ k 0 = .into) := by
    unfold ThreeOpen; cases k 0 <;> simp
  have K := cont 0 N0 (fun l h1 h2 => main N l (by omega) h2 h1) (p 0) (Or.inl rfl) ⟨y, hy, one hx ▸ hxy⟩ (kinds.imp (fun h => oneSidedMix_first (F.cut 0 N0) e0 h) fun h => h.imp id fun h => ⟨h, rfl⟩)
  have P0 := doorOwn_block ((P 0 N0.le).block le_rfl o0.le) le_rfl
  rw [← e0] at P0
  have R := P0.series K (E := 81 / 40 * o) (m := 9 / 5 * o) (fun v hv hvT => (Finset.mem_insert.1 hvT).resolve_right (disj N0 hv)) (fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hy with h | h
    exacts [Or.inr h, Or.inl (one (edge hx h hxy).1)]) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show S 0 ∪ insert (p 0) (T (0 + 1)) = growthNodes N S by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, hT, growthNodes, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (h | rfl | ⟨j, -, h2, h3⟩)
      exacts [⟨0, by omega, h⟩, ⟨0, by omega, P0.mem.1⟩, ⟨j, by omega, h3⟩]
    · rintro ⟨j, h1, h2⟩
      rcases Nat.eq_zero_or_pos j with rfl | h
      exacts [Or.inl h2, Or.inr (Or.inr ⟨j, by omega, by omega, h2⟩)]] at R
  exact ((R.block (by linarith) (by linarith) le_rfl le_rfl).mono (by linarith)).good cap

end Row

/-! ## Trees, levels, and the rows that are new -/

section Rows

/-- **The order of the cuts in this file**: every two-door run has a full cut, or at least `10^10` cuts of any kinds. -/
def DoorOwnOrder : ℕ → (ℕ → MissKind) → Prop := DoorOwnOrderOf fun M f => 0 < f ∨ 10 ^ 10 ≤ M

/-- The order of `EstimatesDoorShare` implies it. -/
theorem doorOwn_order {M : ℕ} {k : ℕ → MissKind} (h : DoorShareOrder M k) : DoorOwnOrder M k := h.rich

/-- **Any condition that is enough for a two-door run without a single link is enough for all layers above a row.** -/
theorem doorOwn_sound_of {C : ℕ → ℕ → Prop} (fits : DoorShareFits C) : DoorPairsSound (DoorOwnOrderOf C) :=
  ⟨doorOwn_good_of fits, fun _ => fun _ _ _ h => (by rcases h.1 with h | h <;> cases h)⟩

/-- **It is enough for all layers above a row.** -/
theorem doorOwn_sound : DoorPairsSound DoorOwnOrder := doorOwn_sound_of doorShare_fits

/-- **Trees of rows, at growth at least `9/5`**, with two-door runs anywhere: the box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorOwn_tree {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorOwnOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorPairs_tree_of doorOwn_sound h

/-- **Every tree of `EstimatesDoorShare` is a tree of this file.** -/
theorem doorOwn_tree_share {o : ℝ} {X : GrowthBox} (h : DoorPairsTree DoorShareOrder o X) : DoorPairsTree DoorOwnOrder o X := h.mono fun _ _ => doorOwn_order

/-- **Levels, any depth, rows of any lengths, any growth `≥ 9/5`.** -/
theorem doorOwn_levels {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels DoorOwnOrder o n X) : FullCutsSolved n X := doorPairs_levels_of doorOwn_sound h0 h1 h

/-- **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`.** -/
theorem doorOwn_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (DoorPairsNested DoorOwnOrder I.known ∨ OneSidedNestAll I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 :=
  doorPairs_no_family_of doorOwn_sound h

/-- **The rows of this file**: the first and the last cut are full, and each two-door run has a full cut or at least `10^10` cuts. -/
theorem doorOwn_pattern {M : ℕ} {κ : ℕ → MissKind} (h0 : κ 0 = .full) (hM : κ M = .full) (rich : ∀ i j, j ≤ M → DoorBothRun κ i j → 0 < doorBothCount κ i j ∨ 10 ^ 10 ≤ j - (i + 1)) : DoorPairsPattern DoorOwnOrder M κ := by
  refine ⟨fun i hi => ?_, rich⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact Or.inl h0
  · rcases Nat.lt_or_ge i M with u | u
    · exact Or.inr (Or.inr (Or.inr ⟨i0, u⟩))
    · obtain rfl : i = M := by omega
      exact Or.inl hM

/-- **The cuts of a row with `n + 1` two-door runs and no single link**: each run has an `into` cut before it, `m + 1` cuts, the first of the kind `z` and all others pairs, and an `out` cut behind it; the first and the last cut of the row are full. -/
def doorOwnRepeat (z : MissKind) (m n i : ℕ) : MissKind :=
  if i = 0 ∨ (n + 1) * (m + 3) < i then .full else if (i - 1) % (m + 3) = 0 then .into else if (i - 1) % (m + 3) = m + 2 then .out else if (i - 1) % (m + 3) = 1 then z else .pair

/-- **Rows with any number of such runs are new**: the row of `doorOwnRepeat` is a pattern of this file if `z` is full or the runs have at least `10^10` cuts; it has the `n + 1` runs, from an inner `into` to an inner `out` cut; it has no single link; and it is no pattern of `EstimatesDoorShare`, for any `z`, `m` and `n`. -/
theorem doorOwn_repeat (z : MissKind) (hz : ThreeOpen z) (m n : ℕ) :
    (z = .full ∨ 10 ^ 10 ≤ m + 1 → DoorPairsPattern DoorOwnOrder ((n + 1) * (m + 3) + 1) (doorOwnRepeat z m n)) ∧
      (∀ r < n + 1, doorOwnRepeat z m n (1 + r * (m + 3)) = .into ∧ doorOwnRepeat z m n (1 + r * (m + 3) + (m + 2)) = .out ∧ DoorBothRun (doorOwnRepeat z m n) (1 + r * (m + 3)) (1 + r * (m + 3) + (m + 2))) ∧
      (∀ i, doorOwnRepeat z m n i ≠ .one) ∧ ¬ DoorPairsPattern DoorShareOrder ((n + 1) * (m + 3) + 1) (doorOwnRepeat z m n) := by
  have no : ∀ {κ}, ThreeOpen κ → κ ≠ .one ∧ κ ≠ .into ∧ κ ≠ .out := fun h => by rcases h with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> exact fun e => by cases e
  -- the kind of a cut, by its place in its block of `m + 3` cuts
  have at' : ∀ r s, r < n + 1 → s < m + 3 → doorOwnRepeat z m n (1 + r * (m + 3) + s) = if s = 0 then .into else if s = m + 2 then .out else if s = 1 then z else .pair := fun r s hr hs => by
    have b : (r + 1) * (m + 3) ≤ (n + 1) * (m + 3) := Nat.mul_le_mul_right _ (by omega)
    have a : (r + 1) * (m + 3) = r * (m + 3) + (m + 3) := by ring
    have e : (1 + r * (m + 3) + s - 1) % (m + 3) = s := by
      rw [show 1 + r * (m + 3) + s - 1 = s + r * (m + 3) by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    unfold doorOwnRepeat
    rw [ite_eq_right (by omega), e]
  have place : ∀ i, (i = 0 ∨ (n + 1) * (m + 3) < i) ∨ ∃ r s, r < n + 1 ∧ s < m + 3 ∧ i = 1 + r * (m + 3) + s := fun i => by
    by_cases c : i = 0 ∨ (n + 1) * (m + 3) < i
    · exact Or.inl c
    · refine Or.inr ⟨(i - 1) / (m + 3), (i - 1) % (m + 3), (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega), Nat.mod_lt _ (by omega), ?_⟩
      have := Nat.div_add_mod' (i - 1) (m + 3)
      omega
  have out' : ∀ i, (i = 0 ∨ (n + 1) * (m + 3) < i) → doorOwnRepeat z m n i = .full := fun i h => ite_eq_left h
  have one' : ∀ i, doorOwnRepeat z m n i ≠ .one := fun i => by
    rcases place i with h | ⟨r, s, hr, hs, rfl⟩
    · rw [out' i h]; exact fun e => by cases e
    · rw [at' r s hr hs]
      split_ifs
      exacts [(fun e => by cases e), (fun e => by cases e), (no hz).1, (fun e => by cases e)]
  have inner : ∀ r < n + 1, ∀ s, 0 < s → s < m + 2 → ThreeOpen (doorOwnRepeat z m n (1 + r * (m + 3) + s)) := fun r hr s h1 h2 => by
    rw [at' r s hr (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    split_ifs
    exacts [hz, Or.inr (Or.inl rfl)]
  have first : ∀ r < n + 1, doorOwnRepeat z m n (1 + r * (m + 3)) = .into := fun r hr => by simpa using at' r 0 hr (by omega)
  have final : ∀ r < n + 1, doorOwnRepeat z m n (1 + r * (m + 3) + (m + 2)) = .out := fun r hr => by rw [at' r (m + 2) hr (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have run : ∀ r < n + 1, DoorBothRun (doorOwnRepeat z m n) (1 + r * (m + 3)) (1 + r * (m + 3) + (m + 2)) := fun r hr => ⟨Or.inr (first r hr), Or.inr (final r hr), by omega, fun l h1 h2 => by
    obtain ⟨s, rfl⟩ : ∃ s, l = 1 + r * (m + 3) + s := ⟨l - (1 + r * (m + 3)), by omega⟩
    exact inner r hr s (by omega) (by omega)⟩
  refine ⟨fun h => doorOwn_pattern (out' 0 (Or.inl rfl)) (out' _ (Or.inr (by omega))) fun i j _ R => ?_, fun r hr => ⟨first r hr, final r hr, run r hr⟩, one', fun b => ?_⟩
  · -- a run begins at an `into` cut, and its first cut has the kind `z`; its last cut is the next `out` cut
    obtain ⟨R1, R2, R3, R4⟩ := R
    have ki := R1.resolve_left (one' i)
    have kj := R2.resolve_left (one' j)
    obtain ⟨r, hr, rfl⟩ : ∃ r < n + 1, i = 1 + r * (m + 3) := by
      rcases place i with c | ⟨r, s, hr, hs, rfl⟩
      · rw [out' i c] at ki; cases ki
      · by_cases s0 : s = 0
        · exact ⟨r, hr, by omega⟩
        · by_cases s1 : s = m + 2
          · rw [s1, final r hr] at ki; cases ki
          · exact absurd ki (no (inner r hr s (by omega) (by omega))).2.1
    have hj : 1 + r * (m + 3) + (m + 2) ≤ j := by
      by_contra c
      obtain ⟨s, rfl⟩ : ∃ s, j = 1 + r * (m + 3) + s := ⟨j - (1 + r * (m + 3)), by omega⟩
      exact absurd kj (no (inner r hr s (by omega) (by omega))).2.2
    rcases h with rfl | h
    · left
      have e : doorOwnRepeat .full m n (1 + r * (m + 3) + 1 + 0) = .full := by
        rw [add_zero, at' r 1 hr (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun l => doorBothOne (doorOwnRepeat .full m n (1 + r * (m + 3) + 1 + l))) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : 0 < j - (1 + r * (m + 3) + 1))))
      rw [e]; exact Nat.one_pos
    · right; omega
  · -- the first run has no single link beside it
    have le : 1 * (m + 3) ≤ (n + 1) * (m + 3) := Nat.mul_le_mul_right _ (by omega)
    have := b.order.beside _ _ (by omega) (run 0 (by omega))
    rcases this with e | e | e | e
    · exact one' _ e
    · omega
    · exact one' _ e
    · omega

/-- **The new rows occur at every depth**: for every `n`, and every pattern `κ` of this file (`doorOwn_pattern`, `doorOwn_repeat`) in a row of `M` rows of `M` boxes, there is a box of level `n + 2` in which every one of these rows, and the row of the rows, has the cuts `κ`.  It is an instance with `ϑ = 2`, and it is solved. -/
theorem doorOwn_exists {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) {κ : ℕ → MissKind} (h : DoorPairsPattern DoorOwnOrder M κ) :
    ∃ Y : Fin M → Fin M → GrowthBox, (∀ j i, DoorPairsLevels DoorOwnOrder o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) κ) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) :=
  doorPairs_exists_of doorOwn_sound h0 h1 n hM (fun _ => M) (fun _ => hM) (fun _ => κ) (fun _ => h) h

end Rows

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorOwn
