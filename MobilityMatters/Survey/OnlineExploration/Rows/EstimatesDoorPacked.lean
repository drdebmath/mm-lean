module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorForced

@[expose] public section

/-!
# Online exploration, variant `estimates`: all nested rows with exactly one turn are parts again, any depth, growth at least `2 (1 + 10^-10)`, at `ϑ = 2`

Hub task #7919 (continues #7899, `EstimatesDoorForced`, on the first item of its list of rows that are not covered), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The question of the task is answered on the positive side**: the row `single, full, into, three links, three links, single`, and every row with exactly one turn, is a part again at every depth, with one absolute constant.  So these rows do not force a ratio near `2`.

The words are those of `EstimatesDoorForced`.  A **turn** is a cut `into` or `out`.  A **run** is the cuts between two neighbouring single links or turns.  `s` is the number of single links between the ends of the row, `B` the number of runs with a full cut or a cut with three links (`DoorForcedBig`), `D` the number of runs that can force a missing link (`DoorForcedTight`), `D₂` the number of those with two or more cuts with three links (`DoorForcedTwice`).

## Results

1. **A row is a part again** (`doorPacked_layout`), with the invariant `DoorInnerCosts` of `EstimatesDoorInner`, if it has a single link at both ends, at most `5 · 10^8` cuts, cuts of all six kinds in any order between the ends, and **`B + D₂ ≤ 2 s + 3` and `D ≤ s + 1`** (`DoorPackedOrder`).  `EstimatesDoorForced` had `2 s + 2`.
2. **Exactly one turn, at any place: always allowed** (`doorPacked_pattern_turn`), since then `B ≤ s + 2`, `D₂ ≤ D ≤ s + 1`.  This contains the case `B = s + 2`, `D₂ = s + 1`.
3. **Turns in one direction only**, `r` of them: allowed if `r + D₂ ≤ s + 2` (`doorPacked_pattern_way`).  **No run that can force a missing link**: allowed if `B ≤ 2 s + 3` (`doorPacked_pattern_runs`).
4. **So for nested rows of any depth** (`doorPacked_nest`), for growth at least `2 (1 + 10^-10)` from level to level.  Each such tree is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights (`doorPacked_tree`, `doorPacked_levels`).  The constant does not depend on the depth.
5. **The row that was open** is allowed here and not in `DoorForcedOrder` (`doorPacked_first`).  Rows of this kind nested `n` deep are solved for every `n` (`doorPacked_first_levels`).
6. **No family of these instances proves row E2 at `ϑ = 2`** (`doorPacked_no_family`).

## Why it works

*By hand, on the open row, `o = 1`, links in `[1, 2]`, offline counted twice.*  A round trip of the robot against an offline walk may lose `1` at the full cut, `1` at the cut with three links whose port behind it is given, and `2` for the missing link in the choice of the modes.  Offline pays `1` of these for the missing link.  So `3` are lost and the two single links have `2` to spare: `1` is short.

*Where it comes from.*  The number `Q` of the row (`DoorInnerCosts`) moves costs between two comparisons: a round trip against an offline walk, and a walk against a closed offline tour.  Together they have `3` to spare.  The earlier files used more than `2` of them for closed tours that are not joined.  Such a tour may leave out a cut, which then counts `6.1`, and the next level gives back only `4`.  But `6.1` is needed only by a round trip over this cut (`2 x + 2 ≤ 6`).  A walk needs `x + 3 ≤ 5`, so for walks the cut may count `5.1`.  This frees `1`, which is what is short.

In Lean this is `doorForced_off_even_walk`, `doorForced_apart` and `doorForced_row` in `EstimatesDoorForced`, whose lemmas were generalised for this task instead of copied.  No computation, search or simulation was used, neither in the proofs nor to find them.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) orders of the cuts | `DoorPackedOrder` | definition |
| (none) **a row of parts is a part** | `doorPacked_layout` | PROVED (hypotheses: `DoorPairsLayout DoorPackedOrder`, `2 ≤ N`, growth at least `2 (1 + 10^-10)`, all parts `DoorInnerGood`) |
| (none) the order fits the steps to every depth | `doorPacked_sound` | PROVED (hypotheses: none) |
| (none) **nested rows of any depth** | `doorPacked_nest` | PROVED (hypothesis: `DoorShortNest DoorPackedOrder`, which contains the growth) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorPacked_tree` | PROVED (hypothesis: `DoorShortTree DoorPackedOrder`, which contains the growth) |
| (none) **levels of every depth** | `doorPacked_levels` | PROVED (hypotheses: `DoorPairsLevels DoorPackedOrder`, `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`) |
| (none) boxes of all levels | `doorPacked_exists` | PROVED (hypotheses: `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`, at every level at least one cut behind the first and the order `DoorPackedOrder`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorPacked_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) which inner cuts are allowed | `doorPacked_pattern` | PROVED (hypotheses: `1 ≤ M`, `M + 1 ≤ 5 · 10^8`, `B + D₂ ≤ 2 s + 3`, `D ≤ s + 1`) |
| (none) **turns in one direction** | `doorPacked_pattern_way` | PROVED (hypotheses: `1 ≤ M`, `M + 1 ≤ 5 · 10^8`, no cut `out` or no cut `into` between the ends, `r + D₂ ≤ s + 2` for `r` turns, `D₂` counted by `DoorForcedTwice`) |
| (none) **exactly one turn, no other condition** | `doorPacked_pattern_turn` | PROVED (hypotheses: `M + 1 ≤ 5 · 10^8`, `0 < j < M`, cut `j` is a turn and no other inner cut is) |
| (none) no run that can force a missing link | `doorPacked_pattern_runs` | PROVED (hypotheses: `1 ≤ M`, `M + 1 ≤ 5 · 10^8`, `DoorTurnsFree`, `B ≤ 2 s + 3`) |
| (none) **the row that was open, and at every depth** | `doorPacked_first`, `doorPacked_first_levels` | PROVED (hypotheses: none for the first; for the second `2 (1 + 10^-10) ≤ o 0` and `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`) |
| (none) a row that the order leaves out | `doorPackedOpen`, `doorPacked_open_row` | definition; PROVED (hypotheses: none; it says only that the row is not in `DoorPackedOrder`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows with two or more turns and `B + D₂ ≥ 2 s + 4` or `D ≥ s + 2`, unless they are in `DoorTurnsOrder`.  Those with a single link at both ends, first cut `into`, last cut `out`, and at most `5 · 10^8` cuts are now proved in `EstimatesDoorPackedTurns.doorPackedTurns_row` (#7948); the others stay open.  An example of the first kind is `single, three links, out, into, three links, single` (`doorPacked_open_row`), with `s = 0` and `D = 2`: not in `DoorPackedOrder`, but proved there.  For the others, neither a proof nor a counterexample is known.
- Rows of two or more cuts that do not begin with a cut `into` and end with a cut `out`, that is, with a single link at an end part with one port.
- Rows with more than `5 · 10^8` cuts, except the orders of `DoorCutsOrder` up to `10^9`.
- Growth below `2 (1 + 10^-10)` between levels, and cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constant `2 - 1/(1.5 · 10^11)` is not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorPacked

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

/-! ## The order, and rows of every depth -/

section Orders

/-- **The order of the cuts** `0, …, M` of a row: an order of `EstimatesDoorForced`, or one link at both ends and between them cuts of all six kinds in any order, at most `5 · 10^8` cuts in all, with two conditions on the runs, `s` the number of inner single links.
The runs with a full cut or a cut with three links, and the runs that can force a missing link and have two or more cuts with three links, are at most `2 s + 3` together; the runs that can force a missing link are at most `s + 1`. -/
def DoorPackedOrder (M : ℕ) (k : ℕ → MissKind) : Prop :=
  DoorForcedOrder M k ∨ (1 ≤ M ∧ M + 1 ≤ 5 * 10 ^ 8 ∧ k 0 = .into ∧ k M = .out ∧
    doorForcedCount DoorForcedBig (M + 1) k 0 + doorForcedCount DoorForcedTwice (M + 1) k 0 ≤ 2 * ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (k i) + 3 ∧ doorForcedCount DoorForcedTight (M + 1) k 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (k i) + 1)

/-- **A row with the order `DoorPackedOrder` is a part if its parts are**, for growth at least `2 (1 + 10^-10)`. -/
theorem doorPacked_layout {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}
    (X : DoorPairsLayout DoorPackedOrder G lo hi N S p q H o k H') (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) : DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  rcases X.order with old | ⟨-, N9, k0, k1, count, count'⟩
  · exact doorForced_layout { X with order := old } long grow h
  · rw [show N - 1 + 1 = N by omega] at N9 count count'
    exact doorForced_layout_counts X N9 k0 k1 count count' long grow h

/-- **The steps to every depth hold for `DoorPackedOrder`.** -/
theorem doorPacked_sound : DoorForcedSound DoorPackedOrder :=
  ⟨fun X long grow ih => doorPacked_layout X long grow ih, fun k => ⟨fun h => h.elim (doorForced_sound.one k).1 fun h => absurd h.1 (by omega), fun h => Or.inl ((doorForced_sound.one k).2 h)⟩⟩

/-- **Every nested row of any depth is a part**: the rows have the order `DoorPackedOrder`, and the growth is at least `2 (1 + 10^-10)`. -/
theorem doorPacked_nest {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ} (h : DoorShortNest DoorPackedOrder G lo hi S p q H) : DoorInnerGood G lo hi S p q H := doorForced_nest_of doorPacked_sound h

/-- **Trees of rows of any depth, with the order `DoorPackedOrder` in every row**; the growth is at least `2 (1 + 10^-10)`.
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorPacked_tree {o : ℝ} {X : GrowthBox} (h : DoorShortTree DoorPackedOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorForced_tree_of doorPacked_sound h

/-- **Levels of every depth.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`; the constant does not depend on `n`. -/
theorem doorPacked_levels {X : GrowthBox} {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorPackedOrder o n X) : FullCutsSolved n X := doorForced_levels_of doorPacked_sound h0 h1 h

/-- **Boxes of all levels**: `Y (n + 1)` is a row of `ℓ n` copies of `Y n` with any allowed cuts `κ n`.  All of them are solved with the same constant. -/
theorem doorPacked_exists {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (κ : ℕ → ℕ → MissKind) (hℓ : ∀ n, 1 ≤ ℓ n ∧ DoorPairsPattern DoorPackedOrder (ℓ n) (κ n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (κ n)) ∧ ∀ n, DoorPairsLevels DoorPackedOrder o n (Y n) ∧ FullCutsSolved n (Y n) := doorForced_exists_of doorPacked_sound h0 h1 ℓ κ hℓ

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorPacked_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorShortTree DoorPackedOrder o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := doorForced_no_family_of doorPacked_sound h

end Orders

/-! ## Which rows are allowed -/

section Patterns

variable {z : ℕ → MissKind} {M j : ℕ}

/-- **Which inner cuts are allowed**: `z i` for `0 < i < M`, of all six kinds, with the two conditions of `DoorPackedOrder`. -/
theorem doorPacked_pattern (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8)
    (count : doorForcedCount DoorForcedBig (M + 1) (doorCutsBetween z M) 0 + doorForcedCount DoorForcedTwice (M + 1) (doorCutsBetween z M) 0 ≤ 2 * ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 3)
    (count' : doorForcedCount DoorForcedTight (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 1) : DoorPairsPattern DoorPackedOrder M (doorCutsBetween z M) := by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := z) M1
  have e : ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (doorCutsBetween z M i) = ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) := Finset.sum_congr rfl fun i hi' => by
    have := Finset.mem_Ico.1 hi'
    rw [k2 i (by omega) (by omega)]
  refine ⟨fun i hi' => ?_, Or.inr ⟨M1, hM, k0, k1, by rw [e]; exact count, by rw [e]; exact count'⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact Or.inr (Or.inl ⟨k0, by omega⟩)
  · rcases hi'.eq_or_lt with rfl | t
    exacts [Or.inr (Or.inr (Or.inl ⟨k1, i0⟩)), Or.inr (Or.inr (Or.inr ⟨i0, t⟩))]

/-- **Turns in one direction only**: `r` cuts `into` and none `out`, or `r` cuts `out` and none `into`, at any places.
All other inner cuts are of any kind and in any order.  `r` and the number of runs that can force a missing link and have two or more cuts with three links are together at most `s + 2`, `s` the number of inner single links. -/
theorem doorPacked_pattern_way (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (way : (∀ i, 0 < i → i < M → z i ≠ .out) ∨ ∀ i, 0 < i → i < M → z i ≠ .into)
    (count : ∑ i ∈ Finset.Ico 1 M, doorTurnsTurn (z i) + doorForcedCount DoorForcedTwice (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 2) : DoorPairsPattern DoorPackedOrder M (doorCutsBetween z M) := by
  obtain ⟨b1, b2, b3, -⟩ := doorForced_bounds (z := z) M1
  have t : ∑ i ∈ Finset.Ico 1 M, doorTurnsTurn (z i) = ∑ i ∈ Finset.Ico 1 M, doorForcedInto (z i) + ∑ i ∈ Finset.Ico 1 M, doorForcedOut (z i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases z i <;> rfl
  refine doorPacked_pattern M1 hM (by omega) ?_
  rcases way with w | w
  · have : ∑ i ∈ Finset.Ico 1 M, doorForcedOut (z i) = 0 := Finset.sum_eq_zero fun i hi' => by
      have := Finset.mem_Ico.1 hi'
      exact doorForced_way_zero.2 (w i (by omega) (by omega))
    omega
  · have : ∑ i ∈ Finset.Ico 1 M, doorForcedInto (z i) = 0 := Finset.sum_eq_zero fun i hi' => by
      have := Finset.mem_Ico.1 hi'
      exact doorForced_way_zero.1 (w i (by omega) (by omega))
    omega

/-- **Every row with exactly one turn**, at any place `j`: the other inner cuts are pairs, single links, full cuts and cuts with three links in any number and any order.  Nothing else is asked but the bound on the number of cuts. -/
theorem doorPacked_pattern_turn (hM : M + 1 ≤ 5 * 10 ^ 8) (j0 : 0 < j) (j1 : j < M) (hj : z j = .into ∨ z j = .out) (hz : ∀ i, 0 < i → i < M → i ≠ j → z i ≠ .into ∧ z i ≠ .out) :
    DoorPairsPattern DoorPackedOrder M (doorCutsBetween z M) := by
  have M1 : 1 ≤ M := by omega
  obtain ⟨-, b2, b3, b4⟩ := doorForced_bounds (z := z) M1
  have way : (∀ i, 0 < i → i < M → z i ≠ .out) ∨ ∀ i, 0 < i → i < M → z i ≠ .into := by
    refine hj.imp (fun h i i0 i1 => ?_) fun h i i0 i1 => ?_ <;> by_cases ij : i = j
    · rw [ij, h]; exact nofun
    · exact (hz i i0 i1 ij).2
    · rw [ij, h]; exact nofun
    · exact (hz i i0 i1 ij).1
  have t : ∑ i ∈ Finset.Ico 1 M, doorTurnsTurn (z i) ≤ ∑ i ∈ Finset.Ico 1 M, if i = j then 1 else 0 := Finset.sum_le_sum fun i hi' => by
    have := Finset.mem_Ico.1 hi'
    split_ifs with ij
    · unfold doorTurnsTurn; split <;> omega
    · obtain ⟨h1, h2⟩ := hz i (by omega) (by omega) ij
      cases h : z i <;> simp_all [doorTurnsTurn]
  rw [Finset.sum_ite_eq'] at t
  have d : doorForcedCount DoorForcedTight (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 1 := by
    rcases way with w | w
    · rwa [show ∑ i ∈ Finset.Ico 1 M, doorForcedOut (z i) = 0 from Finset.sum_eq_zero fun i hi' => doorForced_way_zero.2 (w i (by have := Finset.mem_Ico.1 hi'; omega) (Finset.mem_Ico.1 hi').2)] at b3
    · rwa [show ∑ i ∈ Finset.Ico 1 M, doorForcedInto (z i) = 0 from Finset.sum_eq_zero fun i hi' => doorForced_way_zero.1 (w i (by have := Finset.mem_Ico.1 hi'; omega) (Finset.mem_Ico.1 hi').2)] at b2
  refine doorPacked_pattern_way M1 hM way ?_
  split_ifs at t <;> omega

/-- **Any number of turns, if no run can force a missing link** (`DoorTurnsFree`): at most `2 s + 3` runs may have full cuts and cuts with three links, any number of them in each run. -/
theorem doorPacked_pattern_runs (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (free : DoorTurnsFree M (doorCutsBetween z M)) (count : doorForcedCount DoorForcedBig (M + 1) (doorCutsBetween z M) 0 ≤ 2 * ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 3) :
    DoorPairsPattern DoorPackedOrder M (doorCutsBetween z M) := by
  have b4 := (doorForced_bounds (z := z) M1).2.2.2
  have none : doorForcedCount DoorForcedTight (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.range (M + 1 - 1), 0 := doorForced_count_first (fun _ _ h => h.1) (fun _ => 0) fun s t tN ⟨h, fo, af, slim, a, a1, a2, ha⟩ => by
    have := free s t h.lt (by omega) fo af slim a a1 a2
    rw [ha] at this
    exact absurd this nofun
  rw [Finset.sum_const_zero] at none
  exact doorPacked_pattern M1 hM (by omega) (by omega)

/-- **The row that was open**, `single, full, into, three links, three links, single`, is allowed here, and not by the order of `EstimatesDoorForced`. -/
theorem doorPacked_first : DoorPairsPattern DoorPackedOrder 5 (doorCutsBetween doorForcedOpen 5) ∧ ¬ DoorPairsPattern DoorForcedOrder 5 (doorCutsBetween doorForcedOpen 5) := by
  refine ⟨doorPacked_pattern_turn (j := 2) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) fun i i0 i1 h => ?_, doorForced_open_row⟩
  obtain rfl | rfl | rfl : i = 1 ∨ i = 3 ∨ i = 4 := by omega
  all_goals exact ⟨nofun, nofun⟩

/-- **The row that was open, at every depth**: rows of rows `single, full, into, three links, three links, single`, nested `n` deep, are solved for every `n` with the same constant. -/
theorem doorPacked_first_levels {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin 5 => Y n) (o n) (fun _ => 1) (doorCutsBetween doorForcedOpen 5)) ∧ ∀ n, FullCutsSolved n (Y n) := by
  obtain ⟨Y, a, b, c⟩ := doorPacked_exists h0 h1 (fun _ => 5) (fun _ => doorCutsBetween doorForcedOpen 5) fun _ => ⟨by norm_num, doorPacked_first.1⟩
  exact ⟨Y, a, b, fun n => (c n).2⟩

/-- The inner cuts of a row with two turns that `DoorPackedOrder` does not cover (it is proved in `EstimatesDoorPackedTurns`, #7948): a cut with three links, a cut `out`, a cut `into`, and a cut with three links. -/
def doorPackedOpen : ℕ → MissKind
  | 2 => .out
  | 3 => .into
  | _ => .three

/-- **What the order leaves out**: the row `single, three links, out, into, three links, single` is not allowed.  This says nothing about its ratio; the row is a part again by `EstimatesDoorPackedTurns.doorPackedTurns_row` (#7948). -/
theorem doorPacked_open_row : ¬ DoorPairsPattern DoorPackedOrder 5 (doorCutsBetween doorPackedOpen 5) := fun bad => by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := doorPackedOpen) (M := 5) (by norm_num)
  have c1 := k2 1 (by norm_num) (by norm_num)
  have c2 := k2 2 (by norm_num) (by norm_num)
  have c3 := k2 3 (by norm_num) (by norm_num)
  have c4 := k2 4 (by norm_num) (by norm_num)
  simp only [doorPackedOpen] at c1 c2 c3 c4
  have T1 : DoorForcedTight (doorCutsBetween doorPackedOpen 5) 0 2 := by
    have mid : ∀ i, 0 < i → i < 2 → doorCutsBetween doorPackedOpen 5 i = .three := fun i i0 i1 => by
      obtain rfl : i = 1 := by omega
      exact c1
    exact ⟨⟨by norm_num, Or.inr (Or.inl k0), Or.inr (Or.inr c2), fun i i0 i1 => by rw [mid i i0 i1]; simp [DoorForcedFix]⟩, Or.inr k0, Or.inr c2, fun i i0 i1 => Or.inr (mid i i0 i1), 1, by norm_num, by norm_num, c1⟩
  have T2 : DoorForcedTight (doorCutsBetween doorPackedOpen 5) 3 5 := by
    have mid : ∀ i, 3 < i → i < 5 → doorCutsBetween doorPackedOpen 5 i = .three := fun i i0 i1 => by
      obtain rfl : i = 4 := by omega
      exact c4
    exact ⟨⟨by norm_num, Or.inr (Or.inl c3), Or.inr (Or.inr k1), fun i i0 i1 => by rw [mid i i0 i1]; simp [DoorForcedFix]⟩, Or.inr c3, Or.inr k1, fun i i0 i1 => Or.inr (mid i i0 i1), 4, by norm_num, by norm_num, c4⟩
  have b1 := doorForced_count_add (Φ := DoorForcedTight) (N := 6) (i := 4) T2 (by norm_num) (by norm_num) (by norm_num)
  have b2 := doorForced_count_add (Φ := DoorForcedTight) (N := 6) (i := 3) T1 (by norm_num) (by norm_num) (by norm_num)
  have few : ¬ doorForcedCount DoorForcedTight (5 + 1) (doorCutsBetween doorPackedOpen 5) 0 ≤ ∑ i ∈ Finset.Ico 1 5, doorTurnsOne (doorCutsBetween doorPackedOpen 5 i) + 1 := by
    rw [show Finset.Ico 1 5 = {1, 2, 3, 4} by decide]
    simp [c1, c2, c3, c4, doorTurnsOne]
    omega
  rcases bad.order with (h | ⟨-, -, -, -, -, h⟩) | ⟨-, -, -, -, -, h⟩
  · refine (doorForced_new (z := doorPackedOpen) (j := 2) (by norm_num) (by norm_num) (Or.inr rfl) fun free => ?_).1 ⟨bad.1, h⟩
    have := free 0 2 (by norm_num) (by norm_num) (Or.inr k0) (Or.inr c2) T1.2.2.2.1 1 (by norm_num) (by norm_num)
    rw [c1] at this
    exact absurd this nofun
  · exact few h
  · exact few h

end Patterns

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorPacked
