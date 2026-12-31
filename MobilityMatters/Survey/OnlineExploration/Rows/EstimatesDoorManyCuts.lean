module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorEndPort

@[expose] public section

/-!
# Online exploration, variant `estimates`: nested rows with any cuts at growth `9/5`, and rows of up to `1.5 · 10^9` cuts, at `ϑ = 2`

Hub task #8001 (continues #7994, `EstimatesDoorEndPort`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**Item (3) of the task, growth below `2 (1 + 10^-10)`, is answered on the positive side**: growth `9/5` is enough, for all cuts and every depth, with up to `4 · 10^8` cuts in a row.
**Items (1) and (2) stay open**: the bound on the number of cuts is larger here if the growth is larger (`7.5 · 10^8` at growth `2`, `1.5 · 10^9` at growth `49/20`), but it is neither removed nor shown to be needed.

*Growth* is the factor from the lower end `o` of the cuts of a row to the lower end `H'` of the cuts beside that row.  The words for cuts are those of `EstimatesDoorForced` and `EstimatesDoorEndPort`.

## Results

1. **A row is a part again at growth `9/5`** (`doorManyCuts_layout`), with the invariant `DoorInnerCosts` of `EstimatesDoorInner`, if it has from `2` to `4 · 10^8` cuts of any kinds.  `EstimatesDoorEndPort` asked for growth `2 (1 + 10^-10)`.
2. **More cuts for more growth** (`DoorManyCutsFits`): a row of `N ≤ 1.5 · 10^9` cuts needs `H' ≥ 9/5 · o` and `2 H' ≥ (31/10 + 12 N / 10^10) · o`.
3. **Nested rows of any depth are parts** (`doorManyCuts_nest`).  Each tree of them is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights (`doorManyCuts_tree`, `doorManyCuts_levels`, `doorManyCuts_levels_two`, `doorManyCuts_levels_high`).  The constant is the old one and does not depend on the depth.
4. **They exist at every depth at growth exactly `9/5`**, with all cuts and their number chosen freely at every level (`doorManyCuts_all_levels`).
5. **No family of these instances proves row E2 at `ϑ = 2`** (`doorManyCuts_no_family`).

A row of one cut is one link of weight up to `2 (1 + 10^-10) o`.  A round trip over it costs twice that, and two closed tours cost nothing.  So for this row alone the next cut must weigh at least `2 (1 + 10^-10) o`, as before.  In levels this concerns only the first number `o 0`.

## Why it works

Take `o = 1`, links in `[1, 2]`, and count offline twice.  The growth of a row is used at one place only: offline may leave out one cut of the row and make two closed tours, and then the level above pays `2 H'`.
In `EstimatesDoorEndPort` the robot was short by at most `3.9` there.  Of this, `3` was needed, up to `1/10` for the weight of a cut that is left out, and the rest was room.  Three changes there, made for this file, take the room away:

- the round trip pays at most `3.1` more than offline in the tight case, where `7/2` was used (`doorEndPort_round`);
- the new gain of the row is `N / 10^10` and not `1/10`; the caps of `DoorInnerCosts` need `9 N / 10^11`;
- the number `Q` of the row takes all that a round trip against an offline walk has to spare, so that a walk against two closed tours has `2` less the errors to spare, where it was `1.2`.

All errors of `N` cuts together are `12 N / 10^10`.  So `2 H' ≥ 3.1 + 12 N / 10^10` is enough (`doorEndPort_row`), and this is at most `3.6` for `N ≤ 4 · 10^8`.

No computation, search or simulation was used, neither in the proofs nor to find them.  The steps for one row were generalised in `EstimatesDoorEndPort`, and three steps from a row to instances were made theorems of their own in `EstimatesDoorForced`, instead of copied.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) what a row needs: number of cuts and growth | `DoorManyCutsFits` | definition |
| (none) a bound on the cuts and a growth that is enough | `doorManyCuts_fits` | PROVED (hypotheses: `o > 0`, `2 ≤ N ≤ B ≤ 1.5 · 10^9`, `H' ≥ 9/5 · o`, `2 H' ≥ (31/10 + 12 B / 10^10) · o`) |
| (none) the same for growth `9/5`, `2`, `49/20` | `doorManyCuts_fits_low`, `doorManyCuts_fits_two`, `doorManyCuts_fits_high` | PROVED (hypotheses: `o > 0`, `2 ≤ N`, that growth, and `N ≤ 4 · 10^8`, `7.5 · 10^8`, `1.5 · 10^9`) |
| (none) no condition on the kinds of cuts | `DoorManyCutsAny` | definition |
| (none) **a row of parts is a part at growth `9/5`** | `doorManyCuts_layout` | PROVED (hypotheses: `DoorPairsLayout Ord` for any `Ord`, which contains growth `9/5` and the upper ends `2 (1 + 10^-10) o`; `2 ≤ N ≤ 4 · 10^8`; all parts `DoorInnerGood`) |
| (none) nested rows | `DoorManyCutsNest` | definition |
| (none) these are nested rows of `EstimatesDoorPairs`; a part with one port is one node; copies | `DoorManyCutsNest.pairs`, `DoorManyCutsNest.lone`, `DoorManyCutsNest.copy` | PROVED (hypothesis: `DoorManyCutsNest`; for the second `p = q`; for the third the copy has the same links and intervals) |
| (none) **nested rows of any depth are parts** | `doorManyCuts_nest` | PROVED (hypothesis: `DoorManyCutsNest`, which contains `DoorManyCutsFits` for every row) |
| (none) trees of boxes | `DoorManyCutsTree` | definition |
| (none) growth at least `9/5`; trees of `EstimatesDoorPairs`; the nested rows of a tree | `DoorManyCutsFits.grow`, `DoorManyCutsTree.pairs`, `DoorManyCutsTree.box` | PROVED (hypotheses: `DoorManyCutsFits` and `o > 0` for the first, `DoorManyCutsTree` for the others) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorManyCuts_tree` | PROVED (hypothesis: `DoorManyCutsTree`, which contains `DoorManyCutsFits` for every row) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorManyCuts_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) rows with `2` to `B` cuts | `DoorManyCutsUpTo` | definition |
| (none) **levels of every depth** | `doorManyCuts_levels_of` | PROVED (hypotheses: `DoorPairsLevels (DoorManyCutsUpTo B)`, `B ≤ 1.5 · 10^9`, `2 (1 + 10^-10) ≤ o 0`, and for all `n`: `9/5 · o n ≤ o (n + 1)`, `(31/10 + 12 B / 10^10) o n ≤ 2 o (n + 1)`) |
| (none) **the same for growth `9/5`, `2`, `49/20`** | `doorManyCuts_levels`, `doorManyCuts_levels_two`, `doorManyCuts_levels_high` | PROVED (hypotheses: `2 (1 + 10^-10) ≤ o 0`, that growth at every level, `DoorPairsLevels (DoorManyCutsUpTo B)` with `B = 4 · 10^8`, `7.5 · 10^8`, `1.5 · 10^9`) |
| (none) **any rows at every level at growth exactly `9/5`** | `doorManyCuts_all_levels` | PROVED (hypotheses: for all `n`: `1 ≤ ℓ n`, `ℓ n + 1 ≤ 4 · 10^8`, the first cut is `full` or `into`, the last `full` or `out`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows with more than `1.5 · 10^9` cuts; rows with more than `4 · 10^8` cuts if `2 H' < (31/10 + 12 N / 10^10) · o`.  It is not shown that the invariant needs a bound.
- Growth below `9/5`, which is also the least growth that `MissFrame` allows, and growth below `2 (1 + 10^-10)` behind a row of one cut.  It is not shown that `9/5` is needed.
- Cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constant `2 - 1/(1.5 · 10^11)` is not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorManyCuts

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

/-! ## Rows -/

section Rows

/-- **The numbers that a row needs**: `N` cuts of weight `o`, and the next cut weighs at least `H'`.
One cut alone is one link, and `H'` is at least its greatest weight.  From two cuts on the growth is at least `9/5`, and `2 H'` pays for a cut that offline leaves out (`31/10 · o`) and for the errors of all cuts. -/
def DoorManyCutsFits (N : ℕ) (o H' : ℝ) : Prop :=
  (N = 1 → 2 * fullCutsBand * o ≤ H') ∧ (2 ≤ N → N ≤ 15 * 10 ^ 8 ∧ 9 / 5 * o ≤ H' ∧ (31 / 10 + N * (12 / 10000000000)) * o ≤ 2 * H')

/-- A bound `B` on the number of cuts, and a growth that is enough for `B` cuts. -/
theorem doorManyCuts_fits {N B : ℕ} {o H' : ℝ} (o0 : 0 < o) (N2 : 2 ≤ N) (hN : N ≤ B) (hB : B ≤ 15 * 10 ^ 8) (h1 : 9 / 5 * o ≤ H') (h2 : (31 / 10 + B * (12 / 10000000000)) * o ≤ 2 * H') : DoorManyCutsFits N o H' := by
  have : (N : ℝ) ≤ B := by exact_mod_cast hN
  exact ⟨fun e => by omega, fun _ => ⟨hN.trans hB, h1, (mul_le_mul_of_nonneg_right (by linarith) o0.le).trans h2⟩⟩

/-- **Growth `9/5` is enough up to `4 · 10^8` cuts.** -/
theorem doorManyCuts_fits_low {N : ℕ} {o H' : ℝ} (o0 : 0 < o) (N2 : 2 ≤ N) (hN : N ≤ 4 * 10 ^ 8) (h : 9 / 5 * o ≤ H') : DoorManyCutsFits N o H' :=
  doorManyCuts_fits o0 N2 hN (by norm_num) h (by push_cast; linarith)

/-- **Growth `2` is enough up to `7.5 · 10^8` cuts.** -/
theorem doorManyCuts_fits_two {N : ℕ} {o H' : ℝ} (o0 : 0 < o) (N2 : 2 ≤ N) (hN : N ≤ 75 * 10 ^ 7) (h : 2 * o ≤ H') : DoorManyCutsFits N o H' :=
  doorManyCuts_fits o0 N2 hN (by norm_num) (by linarith) (by push_cast; linarith)

/-- **Growth `49/20` is enough up to `1.5 · 10^9` cuts.** -/
theorem doorManyCuts_fits_high {N : ℕ} {o H' : ℝ} (o0 : 0 < o) (N2 : 2 ≤ N) (hN : N ≤ 15 * 10 ^ 8) (h : 49 / 20 * o ≤ H') : DoorManyCutsFits N o H' :=
  doorManyCuts_fits o0 N2 hN le_rfl (by linarith) (by push_cast; linarith)

/-- No condition on the kinds of the cuts. -/
def DoorManyCutsAny (_ : ℕ) (_ : ℕ → MissKind) : Prop := True

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **A row of parts is a part again at growth `9/5`**, with any cuts, from `2` to `4 · 10^8`.  The growth is not a hypothesis of its own: it is the field `cap` of `MissFrame`, which every layout has. -/
theorem doorManyCuts_layout {Ord : ℕ → (ℕ → MissKind) → Prop} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (N2 : 2 ≤ N) (hN : N ≤ 4 * 10 ^ 8)
    (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) : DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  obtain ⟨a, -, b⟩ := (doorManyCuts_fits_low (X.frame.pos 0 X.frame.some) N2 hN (X.frame.cap 0 X.frame.some)).2 N2
  exact doorEndPort_layout_any X a N2 b h

/-! ## Nested rows -/

variable {S : Finset V} {p q : V} {H : ℝ}

/-- **Nested rows with growth from `9/5` on**: any cuts in every row; the numbers of a row satisfy `DoorManyCutsFits`. -/
inductive DoorManyCutsNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorManyCutsNest G lo hi {v} v v H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorManyCutsNest G lo hi S p q H) : DoorManyCutsNest G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorPairsLayout DoorManyCutsAny G lo hi N S p q H o k H') (fits : DoorManyCutsFits N o H') (h : ∀ i, i ≤ N → DoorManyCutsNest G lo hi (S i) (p i) (q i) (H i)) :
      DoorManyCutsNest G lo hi (growthNodes N S) (p 0) (p N) H'

theorem DoorManyCutsNest.pairs (h : DoorManyCutsNest G lo hi S p q H) : DoorPairsNest DoorManyCutsAny G lo hi S p q H := by
  induction h with
  | node v hH => exact .node v hH
  | flip _ ih => exact .flip ih
  | row X _ _ ih => exact .row X ih

/-- A part with one port is one node. -/
theorem DoorManyCutsNest.lone (h : DoorManyCutsNest G lo hi S p q H) : p = q → S = {p} := by
  induction h with
  | node v _ => exact fun _ => rfl
  | flip _ ih => exact fun e => by rw [ih e.symm, e]
  | @row N S p q H o k H' X _ h _ =>
    exact fun e => (Finset.disjoint_left.1 (X.frame.apart 0 (Nat.zero_le _) N le_rfl X.frame.some.ne) (h 0 (Nat.zero_le _)).pairs.mem.1 (e ▸ (h N le_rfl).pairs.mem.1)).elim

/-- **Every such nested row, of any depth, is a part.** -/
theorem doorManyCuts_nest (h : DoorManyCutsNest G lo hi S p q H) : DoorInnerGood G lo hi S p q H := by
  induction h with
  | node v hH => exact ⟨_, _, _, _, doorInner_node v hH, fun _ => rfl⟩
  | flip _ ih => exact ih.flip
  | @row N S p q H o k H' X fits h ih =>
    have E := X.frame
    by_cases long : 2 ≤ N
    · obtain ⟨a, -, b⟩ := fits.2 long
      exact doorEndPort_layout_any X a long b ih
    · obtain rfl : N = 1 := by have := E.some; omega
      have k0 : k 0 = .full := by
        have c := doorEndPort_kinds (E.cut 0 one_pos)
        rcases c.1 E.first with a | a
        · exact a
        · rcases c.2 E.last with b | b
          · exact b
          · rw [a] at b; cases b
      exact doorForced_one E rfl X.high k0 ((h 0 (by omega)).lone E.first) ((h 1 le_rfl).lone E.last) (fits.1 rfl)

/-- A copy of such rows inside another graph. -/
theorem DoorManyCutsNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorManyCutsNest G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorManyCutsNest G' lo' hi' (S.map f) (f p) (f q) H := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H o k H' X fits h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).pairs.mem) hf
    rw [firstLinks_nodes_map]
    exact DoorManyCutsNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ fits
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Rows

/-! ## Boxes, trees and levels -/

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ}

/-- **Trees of boxes with growth from `9/5` on**: a row has `M + 1` cuts of any kinds, and its numbers satisfy `DoorManyCutsFits`. -/
inductive DoorManyCutsTree : ℝ → GrowthBox → Prop
  | flip {o : ℝ} {X : GrowthBox} (h : DoorManyCutsTree o X) : DoorManyCutsTree o (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ} (h0 : 0 < o) (h : ∀ j, DoorManyCutsTree o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorPairsPattern DoorManyCutsAny M κ)
      (fits : DoorManyCutsFits (M + 1) o o') : DoorManyCutsTree o' (missBox X o c κ)

/-- The growth is at least `9/5` in every case. -/
theorem DoorManyCutsFits.grow (h : DoorManyCutsFits (M + 1) o o') (h0 : 0 < o) : 9 / 5 * o ≤ o' := by
  rcases Nat.eq_zero_or_pos M with rfl | M0
  · have := h.1 rfl
    have := (doorWalks_band h0).1
    linarith
  · exact (h.2 (by omega)).2.1

theorem DoorManyCutsTree.pairs {X : GrowthBox} (h : DoorManyCutsTree o X) : DoorPairsTree DoorManyCutsAny o X := by
  induction h with
  | flip _ ih => exact .flip ih
  | row h0 _ hc hκ fits ih => exact .row h0 ih hc hκ (fits.grow h0)

/-- **The nested rows of such a tree.** -/
theorem DoorManyCutsTree.box {X : GrowthBox} (h : DoorManyCutsTree o X) : @DoorManyCutsNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) o := by
  induction h with
  | @flip o X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorManyCutsNest.flip ih
  | @row M X o o' h0 h c hc κ hκ fits ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ (fits.grow h0)
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have part : ∀ i ≤ M + 1, @DoorManyCutsNest (GrowthSum X) dR (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o := fun i hi => by
      rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · rw [e0]; exact .node _ h0.le
      · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ h0.le
      · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
        let fj := (X j).fin
        let dj := (X j).dec
        rw [f1, f2, f3]; exact (ih j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩
    have := DoorManyCutsNest.row K fits part
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Trees of any depth** are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem doorManyCuts_tree {X : GrowthBox} (h : DoorManyCutsTree o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  refine doorForced_solved_of h.pairs.good.2.1 h.pairs.good.2.2 link fun {m} e {G lo hi} h1 h2 => ?_
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Y : DoorManyCutsNest G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) o :=
    DoorManyCutsNest.copy e.toEmbedding (show DoorManyCutsNest X.G X.lo X.hi Finset.univ (X.port false) (X.port true) o from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_good (doorManyCuts_nest Y)

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorManyCuts_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorManyCutsTree o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, o, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorManyCuts_tree h1).2 I h2)

/-- **Rows with `2` to `B` cuts**, as an order. -/
def DoorManyCutsUpTo (B M : ℕ) (_ : ℕ → MissKind) : Prop := 1 ≤ M ∧ M + 1 ≤ B

/-- **Levels of every depth**: each row has `2` to `B` cuts of any kinds, and the growth is enough for `B` cuts.  Level `0` is one link `[1, 2]`, so `o 0` is at least `2 (1 + 10^-10)`. -/
theorem doorManyCuts_levels_of {B : ℕ} (hB : B ≤ 15 * 10 ^ 8) {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (h2 : ∀ n, (31 / 10 + B * (12 / 10000000000)) * o n ≤ 2 * o (n + 1)) {n : ℕ} {X : GrowthBox}
    (h : DoorPairsLevels (DoorManyCutsUpTo B) o n X) : FullCutsSolved n X := by
  have pos : ∀ n, 0 < o n := rowLengths_pos (by linarith [(doorWalks_band one_pos).1]) h1
  have tree : DoorManyCutsTree (o n) X := by
    have h2' := h2
    clear h2
    induction h with
    | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, trivial⟩ ⟨fun _ => by rw [mul_one]; exact h0, fun h => by omega⟩
    | flip _ ih => exact .flip ih
    | @succ n M _ _ _ _ hc κ hκ ih => exact .row (pos n) ih hc ⟨hκ.kind, trivial⟩ (doorManyCuts_fits (pos n) (by have := hκ.order.1; omega) hκ.order.2 hB (h1 n) (h2' n))
  obtain ⟨⟨K, k1, k2⟩, k3⟩ := doorManyCuts_tree tree
  refine ⟨⟨K, k1, k2, ?_⟩, k3⟩
  obtain ⟨e, -⟩ := k1
  have := doorPairs_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **Growth `9/5`**: levels of every depth with any cuts, from `2` to `4 · 10^8` in each row. -/
theorem doorManyCuts_levels {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels (DoorManyCutsUpTo (4 * 10 ^ 8)) o n X) : FullCutsSolved n X :=
  doorManyCuts_levels_of (by norm_num) h0 h1 (fun n => by have := h1 n; have := rowLengths_pos (by linarith [(doorWalks_band one_pos).1]) h1 n; push_cast; linarith) h

/-- **Growth `2`**: the same with up to `7.5 · 10^8` cuts in each row. -/
theorem doorManyCuts_levels_two {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels (DoorManyCutsUpTo (75 * 10 ^ 7)) o n X) : FullCutsSolved n X := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith [(doorWalks_band one_pos).1]
    | succ n ih => linarith [h1 n]
  exact doorManyCuts_levels_of (by norm_num) h0 (fun n => by linarith [h1 n, pos n]) (fun n => by have := h1 n; have := pos n; push_cast; linarith) h

/-- **Growth `49/20`**: the same with up to `1.5 · 10^9` cuts in each row. -/
theorem doorManyCuts_levels_high {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 49 / 20 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : DoorPairsLevels (DoorManyCutsUpTo (15 * 10 ^ 8)) o n X) : FullCutsSolved n X := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith [(doorWalks_band one_pos).1]
    | succ n ih => linarith [h1 n]
  exact doorManyCuts_levels_of le_rfl h0 (fun n => by linarith [h1 n, pos n]) (fun n => by have := h1 n; have := pos n; push_cast; linarith) h

/-- **Any rows at every depth, at growth exactly `9/5`**: the cuts of level `n` weigh `o n = 2 (1 + 10^-10) (9/5)^n`; their kinds `z n` and their number `ℓ n + 1` are arbitrary, from `2` to `4 · 10^8`.  The boxes exist and are solved for every `n` with the same constant.
This growth is below `2 (1 + 10^-10)`, so `EstimatesDoorEndPort` does not contain these boxes. -/
theorem doorManyCuts_all_levels (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n ∧ ℓ n + 1 ≤ 4 * 10 ^ 8) (z : ℕ → ℕ → MissKind) (first : ∀ n, z n 0 = .full ∨ z n 0 = .into) (last : ∀ n, z n (ℓ n) = .full ∨ z n (ℓ n) = .out) :
    ∃ (o : ℕ → ℝ) (Y : ℕ → GrowthBox), (∀ n, o n = 2 * fullCutsBand * (9 / 5) ^ n ∧ 0 < o n ∧ o (n + 1) = 9 / 5 * o n ∧ o (n + 1) < 2 * fullCutsBand * o n) ∧
      Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (z n)) ∧ ∀ n, FullCutsSolved n (Y n) := by
  let o : ℕ → ℝ := fun n => 2 * fullCutsBand * (9 / 5) ^ n
  have b : (0 : ℝ) < 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  have pos : ∀ n, 0 < o n := fun n => mul_pos b (by positivity)
  have step : ∀ n, o (n + 1) = 9 / 5 * o n := fun n => by simp only [o, pow_succ]; ring
  let Y : ℕ → GrowthBox := fun n => Nat.rec oneSidedBase (fun n B => missBox (fun _ : Fin (ℓ n) => B) (o n) (fun _ => 1) (z n)) n
  have lev : ∀ n, DoorPairsLevels (DoorManyCutsUpTo (4 * 10 ^ 8)) o n (Y n) := fun n => by
    induction n with
    | zero => exact .zero
    | succ n ih =>
      have old : DoorPairsPattern DoorEndPortOrder (ℓ n) (z n) := doorEndPort_pattern (hℓ n).1 (by have := (hℓ n).2; omega) (first n) (last n)
      exact .succ (hℓ n).1 (X := fun _ => Y n) (fun _ => ih) (c := fun _ => 1) (fun _ => rowLengths_one) ⟨old.kind, hℓ n⟩
  refine ⟨o, Y, fun n => ⟨rfl, pos n, step n, ?_⟩, rfl, fun _ => rfl, fun n => doorManyCuts_levels (by simp [o]) (fun n => (step n).ge) (lev n)⟩
  rw [step]
  linarith [(doorWalks_band (pos n)).1, pos n]

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorManyCuts
