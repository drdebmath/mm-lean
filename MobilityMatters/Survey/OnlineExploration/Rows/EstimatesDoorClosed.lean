module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorGrowth

@[expose] public section

/-!
# Online exploration, variant `estimates`: rows of any length inside the parts at growth `9/5`, and where the bound for closed tours ends, at `ϑ = 2`

Hub task #7696 (continues #7692, `EstimatesDoorGrowth`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The task is solved only in part**: the bound for closed tours is proved for rows of every length in which at most `7` boxes are single links, and it is false for the price `X` of `EstimatesDoorGrowth` if the row is a ladder of `15` single links or more.  What replaces `X` there is open.

`EstimatesDoorGrowth` gives `2 - 1/(1.5 · 10^11)` for two-door runs of every length at the root, but at growth `9/5` the rows *inside* the parts have at most `9` cuts (`DoorGrowthFits`), because every part is charged with the most that any part can save, `10/9 β o`.
Here `o` is the lower end of the cuts of a row, `N` their number, `M = N - 1` the number of its boxes, and `β = 1 + 10^-10`; a *ladder* is a row whose boxes are single links.

## Results

1. **Savings part by part** (`DoorGrowthSaves` and `doorGrowth_closed_of`, both in `EstimatesDoorGrowth`; `DoorClosedNest.part`): a row has a price as soon as the savings `e i` of its parts fit, whatever its length is.
2. **At most `7` boxes that save more than `o` always fit** (`doorClosed_few`, `doorClosed_tree_few`), with any number of other boxes.  Only a single link can save more than `o`.  So at growth `9/5` rows of any length are allowed at all levels, except rows with `8` single links or more; and some of those fit too (all trees of `EstimatesDoorGrowth`, `doorClosed_tree_growth`).
3. **Runs at the root over such trees** (`doorClosed_tree`): ratio at most `2 - 1/(1.5 · 10^11)`, as in `doorGrowth_tree`, without `DoorGrowthFits`.  The condition that stands in its place, `DoorGrowthSaves` in each row of the tree, is shown for the trees of 2.
4. **They occur over levels of every depth at growth `9/5`, with rows of any lengths `m n`** (`doorClosed_exists`), if the rows of the lowest level, which are ladders, have at most `7` links.  From `10` cuts on such rows never satisfy the condition of `EstimatesDoorGrowth` (`doorClosed_fits_not`).
5. **For long ladders the bound is false** (`doorClosed_ladder`): `M ≥ 15` single links with weight `10/9`, all inner cuts pairs with weight `1`.  A closed tour costs at least `(M - 14)/9` less than the row, for all prices of parts and cuts that `EstimatesDoorGrowth` allows.  The ladder is a tree of `EstimatesDoorPairs` at growth `9/5`, so it occurs inside the parts.
6. **No family of the instances of 3. proves row E2 at `ϑ = 2`** (`doorClosed_no_family`).

## Why it works

*Which closed tour saves in all parts at once?*  The ring: out along the ports `p i`, home along the ports `q i`.  Each cut is passed twice, over two disjoint links, and each inner part falls into two closed tours, one at each port.

*Boxes that are no single links.*  Two closed tours in a row with `2` cuts or more save at most `9/5` of its own cuts, so at most `o`.  The second passage of a cut pays this.  Hence such boxes do not count, and the length plays no role.
*Single links.*  The ring skips the link altogether, and it may weigh `10/9 β o`.  Each one leaves a debt of `o/9`.  A closed tour has one cut more than it has inner parts, which pays for `8` links; two closed tours, which leave out one cut, have `4/5 o` left, which pays for `7`.
*The ladder.*  The ring costs `2 N`.  The price is at least `10/9 (N - 1) + N - 5/9`, where `5/9` is what the two end cuts can be cheaper than a link.  The difference is `(N - 15)/9`.  That the price of a link is at least the link is `doorClosed_rung`: the robot goes out and back for `2 X`.

*What could replace `X` for long ladders* (by hand, not proved).  An offline price for a ladder must be lower than `X` by about `o/9` for each heavy link, and then the robot has to save twice this on its round trip.  The ring saves more than enough if it can be closed.
But at a port the robot does not see the link at the other port, and if it has gone out over the dearer one of the two and cannot close the ring, it has paid too much, with nothing in the price to cover this.  No rule without such a loss was found, and no family that forces one.  5. is a statement about the price, not about the robot: it does not show that ladders force a ratio near `2`.

All bounds are proved; no computation, search or simulation was used for this file.

## Status

"Sound" is `DoorPairsSound Ord`.  "Fit" is `DoorGrowthSaves N o e E`.  "Frame" is `MissFrame` with the lower end `1`.

| Source | Lean | Status |
|---|---|---|
| (none) these are nested rows of `EstimatesDoorPairs`; one port; copies | `DoorClosedNest.pairs`, `DoorClosedNest.point`, `DoorClosedNest.copy` | PROVED (hypotheses: `DoorClosedNest Ord`; for the second equal ports; for the last an embedding that keeps links and intervals) |
| (none) **every nested row whose savings fit has a price** | `DoorClosedNest.part` | PROVED (hypothesis: `DoorClosedNest Ord`, in which every row fits) |
| (none) the savings of the boxes as savings of the parts | `doorClosed_at` | PROVED (no hypotheses) |
| (none) **at most `7` boxes that save more than `o` fit, any length** | `doorClosed_few` | PROVED (hypotheses: `o > 0`, each `E j ≤ 10/9 β o`, and `E j ≤ o` for all but at most `7` boxes) |
| (none) **a row of any length is a tree** | `doorClosed_tree_few` | PROVED (hypotheses: those of `doorClosed_few`, boxes `DoorClosedTree Ord o (E j)`, lower ends in `[o, β o]`, `DoorPairsPattern Ord`, growth `≥ 9/5`) |
| (none) `DoorGrowthFits` fails from `10` cuts on | `doorClosed_fits_not` | PROVED (hypotheses: `o > 0`, `N ≥ 10`, savings `10/9 β o`) |
| (none) trees | `DoorClosedTree.pairs`, `doorClosed_tree_growth`, `DoorClosedTree.box`, `doorClosed_box_part` | PROVED (hypotheses: `DoorClosedTree Ord`; for the second `DoorGrowthTree Ord`; for the last boxes `DoorClosedBox` with index `o₁ > 0` and the layout from `doorPairs_box_layout`) |
| (none) a plan for every copy | `doorClosed_root_plan` | PROVED (hypotheses: those of `doorClosed_tree`, and a copy with the same links and intervals) |
| (none) **instances with `ϑ = 2`, ratio `≤ 2 - 1/(1.5 · 10^11)`** | `doorClosed_tree` | PROVED (hypotheses: sound, `o > 0`, boxes `DoorClosedTree Ord o (E j)`, lower ends in `[o, β o]`, `DoorShortPattern`) |
| (none) they occur over every level at growth `9/5`, rows of any lengths | `doorClosed_exists` | PROVED (hypotheses: `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)`, `1 ≤ m n`, `m 0 ≤ 7`, patterns `DoorPairsPattern DoorNoFullOrder (m n) (κ₀ n)`, `2 ≤ M`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorClosed_no_family` | PROVED (hypotheses: sound; every algorithm that solves all instances has ratio `≥ v` on one of them) |
| (none) the ring as a walk, and its weight | `doorClosed_ring` | PROVED (hypotheses: links `p i`, `p (i + 1)` and `q (i + 1)`, `q i` for `i < N`, `p N = q N`) |
| (none) the price of a link is at least the link | `doorClosed_rung` | PROVED (hypotheses: `DoorGrowthPart` for `{a, b}`, `a ≠ b`, weight `≥ 0`, weights in their intervals) |
| (none) the ring is below every price | `doorClosed_ladder_row` | PROVED (hypotheses: frame, `N ≥ 2`, inner cuts pairs, parts `{p i, q i}` with two ports inside, links along both sides, sides `1`, rungs `10/9`, weights in their intervals; the parts have any prices `DoorGrowthPart` with `9/5 d i ≤ 1`, the cuts any `DoorGrowthPrice`) |
| (none) **the bound for closed tours is false for long ladders** | `doorClosed_ladder` | PROVED (hypotheses: `M ≥ 15`; prices as in the row above) |
| (none) ladders of `8` to `14` single links beyond the trees of `EstimatesDoorGrowth`, and longer ones with another price | none | NOT STATED |
| (none) a family of rows that forces `2` | none | NOT STATED; none is known |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Part rows with many single links** whose savings do not fit, at growth in `[9/5, 2 β)`.  For ladders with `M ≥ 15` links at growth `9/5` the price `X` is refuted for the weights above; for ladders with `9 ≤ M ≤ 14` links (`10` to `15` cuts) it is neither proved nor refuted.  The same holds for long rows that mix `8` single links or more with other boxes and do not fit.
* A price that replaces `X` for long ladders, with a plan for the robot; and whether such ladders force more than `2 - c`.
* The ladder at growth above `9/5`: 5. is stated for growth `9/5` only.
* Runs with a door at both ends inside a further level (#7693); inner `into` and `out` cuts at the root; a root whose first or last cut is not one link; single links shared in a way that `DoorShortPattern` does not have.
* Links with intervals that do not lie in `[o, 2 β o]` with one `o` for all cuts of a row, or with a ratio of the ends other than `2`; growth below `9/5`; `ϑ ≠ 2`.
* A family of instances that forces the ratio `2`, and row E2 itself.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorClosed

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
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorGrowth

/-! ## Nested rows whose savings are counted part by part -/

section Nest

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H E : ℝ} {Ord : ℕ → (ℕ → MissKind) → Prop}

/-- **Nested rows at growth `9/5`, each with what it saves**, `E`, when its tour falls into two closed ones; otherwise as `DoorPairsNest`: any kinds and orders of cuts, any depth, any length.  The savings `e i` of the parts of a row have to fit (`DoorGrowthSaves`). -/
inductive DoorClosedNest (Ord : ℕ → (ℕ → MissKind) → Prop) (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → Prop
  | node (v : V) {H E : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E) : DoorClosedNest Ord G lo hi {v} v v H E
  | flip {S : Finset V} {p q : V} {H E : ℝ} (h : DoorClosedNest Ord G lo hi S p q H E) : DoorClosedNest Ord G lo hi S q p H E
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H e : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' E : ℝ} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (fit : DoorGrowthSaves N o e E)
      (h : ∀ i, i ≤ N → DoorClosedNest Ord G lo hi (S i) (p i) (q i) (H i) (e i)) : DoorClosedNest Ord G lo hi (growthNodes N S) (p 0) (p N) H' E

theorem DoorClosedNest.pairs (h : DoorClosedNest Ord G lo hi S p q H E) : DoorPairsNest Ord G lo hi S p q H := by
  induction h with
  | node v hH _ => exact .node v hH
  | flip _ ih => exact .flip ih
  | row X _ _ ih => exact .row X ih

/-- A nested row with one port is a node. -/
theorem DoorClosedNest.point (h : DoorClosedNest Ord G lo hi S p q H E) : p = q → S = {p} := by
  induction h with
  | node v _ _ => exact fun _ => rfl
  | flip _ ih => exact fun e => by rw [ih e.symm, e]
  | @row N S p q H e o k H' E X _ h _ =>
    intro e
    have h0 := (h 0 (Nat.zero_le _)).pairs.mem.1
    have hN := (h N le_rfl).pairs.mem.1
    rw [← e] at hN
    exact absurd hN (Finset.disjoint_left.1 (X.frame.apart 0 (Nat.zero_le _) N le_rfl X.frame.some.ne) h0)

/-- **Every such box has a price.**  Two closed tours save at most `E`, and at most what a cut beside the box weighs, or the box is one link, and then it has a cheap round trip. -/
theorem DoorClosedNest.part (h : DoorClosedNest Ord G lo hi S p q H E) : ∃ X τ d e, DoorGrowthPart G lo hi S p q d e X τ ∧ 9 / 5 * d ≤ H ∧ e ≤ E ∧ (e ≤ H ∨ ∀ o, H ≤ o → DoorNoFullCheap G lo hi S p q o) := by
  induction h with
  | node v hH hE => exact ⟨_, _, _, _, doorGrowth_node v, by linarith, hE, Or.inl hH⟩
  | flip _ ih =>
    obtain ⟨X, τ, d, e, h1, h2, h3, h4⟩ := ih
    exact ⟨X, τ, d, e, h1.flip, h2, h3, h4.imp_right fun c o ho => doorGrowth_cheap_flip (c o ho)⟩
  | @row N S p q H e o k H' E X fit h ih =>
    have F := X.frame
    have o0 : 0 < o := F.pos 0 F.some
    have ex : ∀ i, ∃ Y t d e', i ≤ N → DoorGrowthPart G lo hi (S i) (p i) (q i) d e' Y t ∧ 9 / 5 * d ≤ H i ∧ e' ≤ e i := fun i => by
      by_cases c : i ≤ N
      · obtain ⟨Y, t, d, e', h1, h2, h3, -⟩ := ih i c; exact ⟨Y, t, d, e', fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨fun _ => 0, 0, 0, 0, fun h => absurd h c⟩
    choose Y t D E' hP using ex
    have heavy : ∀ i ≤ N, H i ≤ o := fun i hi' => by
      rcases hi'.lt_or_eq with c | rfl
      · exact (F.heavy i c).1
      · have := (F.heavy (i - 1) (by have := F.some; omega)).2
        rwa [Nat.sub_add_cancel F.some] at this
    obtain ⟨Z, τ, h'⟩ := doorGrowth_row_of F X.high (fun i hi' => (hP i hi').1) (fun i hi' => (hP i hi').2.1.trans (heavy i hi')) (fun i _ hi' => (hP i hi'.le).2.2) fit
    refine ⟨Z, τ, o, _, h', F.cap 0 F.some, le_rfl, ?_⟩
    by_cases N1 : N = 1
    · refine Or.inr fun o' ho' => ?_
      subst N1
      have e0 := (h 0 (Nat.zero_le _)).point F.first
      have e1 := (h 1 le_rfl).point F.last
      obtain ⟨x, y, hx, hy, hxy⟩ := oneSidedNest_some (F.cut 0 Nat.one_pos)
      obtain rfl : x = p 0 := hx.elim id fun e => e.trans F.first.symm
      obtain rfl : y = p 1 := hy.elim id fun e => e.trans F.last.symm
      have := doorNoFull_link_cheap hxy o0 (F.low 0 Nat.one_pos _ _ hx hy hxy) (X.high 0 Nat.one_pos _ _ hx hy hxy) ((F.cap 0 Nat.one_pos).trans ho')
      rwa [show growthNodes 1 S = {p 0, p 1} by ext v; simp [closed_nodes, Nat.le_one_iff_eq_zero_or_eq_one, e0, e1]]
    · exact Or.inl ((fit.long N1).trans (F.cap 0 F.some))

/-- A copy of such rows inside another graph. -/
theorem DoorClosedNest.copy (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorClosedNest Ord G lo hi S p q H E) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorClosedNest Ord G' lo' hi' (S.map f) (f p) (f q) H E := by
  induction h with
  | node v hH hE => intro _; rw [Finset.map_singleton]; exact .node _ hH hE
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H e o k H' E X fit h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).pairs.mem) hf
    rw [firstLinks_nodes_map]
    exact DoorClosedNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩ fit
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

/-! ## Boxes, trees and the strategy -/

section Boxes

variable {Ord : ℕ → (ℕ → MissKind) → Prop} {M : ℕ} {X : Fin M → GrowthBox} {o o₁ o' E' : ℝ} {E : Fin M → ℝ}

/-- The number of box `j`, as the number of part `j + 1` of the row; `0` at both ends. -/
noncomputable def doorClosedAt (E : Fin M → ℝ) (i : ℕ) : ℝ := if h : 0 < i ∧ i ≤ M then E ⟨i - 1, by omega⟩ else 0

theorem doorClosed_at (E : Fin M → ℝ) (j : Fin M) : doorClosedAt E (j + 1) = E j := by
  unfold doorClosedAt
  rw [dite_eq_left ⟨Nat.succ_pos _, j.2⟩]
  rfl

/-- **Trees with growth at least `9/5`, rows of any length**, compare `DoorGrowthTree`: a tree has a second index `E`, what two closed tours save in it, and the savings of the boxes of a row have to fit (`DoorGrowthSaves`).
It is enough that at most `7` boxes of each row save more than `o` (`doorClosed_few`); only single links can do so. -/
inductive DoorClosedTree (Ord : ℕ → (ℕ → MissKind) → Prop) : ℝ → ℝ → GrowthBox → Prop
  | flip {o E : ℝ} {X : GrowthBox} (h : DoorClosedTree Ord o E X) : DoorClosedTree Ord o E (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {E : Fin M → ℝ} {o₁ o o' E' : ℝ} (h1 : 0 < o₁) (h0 : 0 < o) (le : o₁ ≤ o) (h : ∀ j, DoorClosedTree Ord o₁ (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind}
      (hκ : DoorPairsPattern Ord M κ) (fit : DoorGrowthSaves (M + 1) o (doorClosedAt E) E') (ho : 9 / 5 * o ≤ o') : DoorClosedTree Ord o' E' (missBox X o c κ)

theorem DoorClosedTree.pairs {X : GrowthBox} {E : ℝ} (h : DoorClosedTree Ord o E X) : DoorPairsTree Ord o X := by
  have mono : ∀ {o X}, DoorPairsTree Ord o X → ∀ {o'}, o ≤ o' → DoorPairsTree Ord o' X := fun h => by
    induction h with
    | flip _ ih => exact fun h => .flip (ih h)
    | row h0 h hc hκ ho _ => exact fun h' => .row h0 h hc hκ (ho.trans h')
  induction h with
  | flip _ ih => exact .flip ih
  | row _ h0 le _ hc hκ _ ho ih => exact .row h0 (fun j => mono (ih j) le) hc hκ ho

/-- **All trees of `EstimatesDoorGrowth` are such trees.** -/
theorem doorClosed_tree_growth {X : GrowthBox} (h : DoorGrowthTree Ord o X) : ∃ E ≤ 10 / 9 * fullCutsBand * o, DoorClosedTree Ord o E X := by
  have b0 : (0 : ℝ) < fullCutsBand := by unfold fullCutsBand; norm_num
  induction h with
  | flip _ ih => obtain ⟨E, h1, h2⟩ := ih; exact ⟨E, h1, .flip h2⟩
  | @row M X o₁ o o' h1 h0 le _ c hc κ hκ fit ho ih =>
    choose E hE hT using ih
    have s := (fit.saves h0 (Nat.succ_pos M) (by positivity)).mono (e' := doorClosedAt E) fun i i0 i1 => by
      obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
      rw [doorClosed_at]; exact hE j
    refine ⟨_, s.cap.trans ?_, .row h1 h0 le hT hc hκ s ho⟩
    have := mul_le_mul_of_nonneg_left ho b0.le
    linarith

/-- **Rows of any length fit if at most `7` of their boxes save more than `o`**: every other box pays for itself with the second passage of a cut.  A single link saves at most `10/9 (1 + 10^-10) o`, so rows with at most `7` single links fit, whatever the number of other boxes is. -/
theorem doorClosed_few (h0 : 0 < o) (hE : ∀ j, E j ≤ 10 / 9 * fullCutsBand * o) (J : Finset (Fin M)) (hJ : J.card ≤ 7) (hD : ∀ j ∉ J, E j ≤ o) : DoorGrowthSaves (M + 1) o (doorClosedAt E) (doorGrowthDrop (M + 1) o) := by
  classical
  have t1 := (doorWalks_band h0).2
  have t0 := (doorWalks_band h0).1
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = doorClosedAt fun j => if j ∈ J then 112 / 1000 * o else 0 := ⟨_, rfl⟩
  have b0 : ∀ i, 0 ≤ b i := fun i => by
    rw [hb]; unfold doorClosedAt
    split_ifs <;> positivity
  have eb : ∑ i ∈ Finset.range (M + 1), b i ≤ 784 / 1000 * o := by
    rw [Finset.sum_range_succ', show b 0 = 0 by rw [hb]; simp [doorClosedAt], add_zero, ← Fin.sum_univ_eq_sum_range (fun i => b (i + 1)) M]
    simp only [hb, doorClosed_at]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have : (J.card : ℝ) ≤ 7 := by exact_mod_cast hJ
    have := mul_le_mul_of_nonneg_right this h0.le
    linarith
  have le : ∀ i, 0 < i → i < M + 1 → doorClosedAt E i ≤ o + b i := fun i i0 i1 => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    rw [hb, doorClosed_at, doorClosed_at]
    split_ifs with c
    · have := hE j
      unfold fullCutsBand at this
      linarith
    · linarith [hD j c]
  have one : ∀ c < M + 1, ∑ i ∈ Finset.range (M + 1), (if i = c then o else 0) = o := fun c hc => by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hc)]
  have all : ∑ _i ∈ Finset.range (M + 1), o = ((M + 1 : ℕ) : ℝ) * o := by simp
  refine ⟨by unfold doorGrowthDrop; split_ifs <;> linarith, by unfold doorGrowthDrop; split_ifs <;> linarith, fun h => by unfold doorGrowthDrop; rw [ite_eq_right h], ?_, fun j hj => ?_⟩
  · have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1)) => (show (if 0 < i then doorClosedAt E i else 0) ≤ o - (if i = 0 then o else 0) + b i by
      by_cases i0 : 0 < i
      · rw [ite_eq_left i0, ite_eq_right i0.ne']; linarith [le i i0 (Finset.mem_range.1 hi)]
      · rw [ite_eq_right i0, ite_eq_left (by omega)]; linarith [b0 i])
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, all, one 0 (Nat.succ_pos M)] at this
    linarith
  · by_cases M1 : M = 0
    · subst M1
      obtain rfl : j = 0 := by omega
      simp [doorGrowthDrop]
    · obtain ⟨c, c0, cN, hc⟩ : ∃ c, 0 < c ∧ c < M + 1 ∧ (c = j ∨ c = j + 1) := by
        rcases Nat.eq_zero_or_pos j with e | e
        exacts [⟨1, by omega, by omega, by omega⟩, ⟨j, e, hj, Or.inl rfl⟩]
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (M + 1)) => (show (if 0 < i ∧ i ≠ j ∧ i ≠ j + 1 then doorClosedAt E i else 0) ≤ o - (if i = 0 then o else 0) - (if i = c then o else 0) + b i by
        have bi := b0 i
        by_cases i0 : 0 < i ∧ i ≠ j ∧ i ≠ j + 1
        · rw [ite_eq_left i0, ite_eq_right i0.1.ne', ite_eq_right (by omega)]; linarith [le i i0.1 (Finset.mem_range.1 hi)]
        · rw [ite_eq_right i0]
          split_ifs <;> first | omega | linarith)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, all, one 0 (Nat.succ_pos M), one c cN] at this
      unfold doorGrowthDrop
      rw [ite_eq_right (by omega)]
      push_cast at this ⊢
      linarith

/-- **A row of any length at growth `9/5`, at most `7` of whose boxes save more than `o`, is a tree**; if it has a box it saves at most `9/5 o ≤ o'`, so in the next row it is not one of the `7`. -/
theorem doorClosed_tree_few (h0 : 0 < o) (h : ∀ j, DoorClosedTree Ord o (E j) (X j)) (hE : ∀ j, E j ≤ 10 / 9 * fullCutsBand * o) (J : Finset (Fin M)) (hJ : J.card ≤ 7) (hD : ∀ j ∉ J, E j ≤ o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand)
    {κ : ℕ → MissKind} (hκ : DoorPairsPattern Ord M κ) (ho : 9 / 5 * o ≤ o') :
    DoorClosedTree Ord o' (doorGrowthDrop (M + 1) o) (missBox X o c κ) ∧ doorGrowthDrop (M + 1) o ≤ 10 / 9 * fullCutsBand * o' ∧ (1 ≤ M → doorGrowthDrop (M + 1) o ≤ o') := by
  have fit := doorClosed_few h0 hE J hJ hD
  have b0 : (0 : ℝ) < fullCutsBand := by unfold fullCutsBand; norm_num
  have := mul_le_mul_of_nonneg_left ho b0.le
  exact ⟨.row h0 h0 le_rfl h hc hκ fit ho, fit.cap.trans (by linarith), fun hM => (fit.long (by omega)).trans ho⟩

/-- **From `10` cuts on the condition of `EstimatesDoorGrowth` fails at growth `9/5`**, whatever the parts are. -/
theorem doorClosed_fits_not {N : ℕ} (h0 : 0 < o) (hN : 10 ≤ N) : ¬ DoorGrowthFits N (10 / 9 * fullCutsBand * o) o := fun h => by
  have h1 := h.2.1
  have h2 : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 := mul_le_mul_of_nonneg_right h2 h0.le
  unfold fullCutsBand at h1
  nlinarith

/-- The nested rows of such a tree. -/
def DoorClosedBox (Ord : ℕ → (ℕ → MissKind) → Prop) (X : GrowthBox) (o E : ℝ) : Prop :=
  @DoorClosedNest X.V X.dec Ord X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) o E

/-- Part `i` of a row of boxes. -/
theorem doorClosed_box_part (h : ∀ j, DoorClosedBox Ord (X j) o₁ (E j)) (h0 : 0 < o₁) {c : Sym2 (GrowthSum X) → ℝ} {κ : ℕ → MissKind} {S : ℕ → Finset (GrowthSum X)} (e0 : S 0 = {firstDoor X false 0}) (e1 : S (M + 1) = {firstDoor X false (M + 1)})
    (parts : ∀ j : Fin M, ∃ f : (X j).V ↪ GrowthSum X, S (j + 1) = (@Finset.univ _ (X j).fin).map f ∧ firstDoor X false (j + 1) = f ((X j).port false) ∧ firstDoor X true (j + 1) = f ((X j).port true) ∧
      ∀ x y, ((missBox X o c κ).G.Adj (f x) (f y) ↔ (X j).G.Adj x y) ∧ (missBox X o c κ).lo s(f x, f y) = (X j).lo s(x, y) ∧ (missBox X o c κ).hi s(f x, f y) = (X j).hi s(x, y)) {i : ℕ} (hi : i ≤ M + 1) :
    @DoorClosedNest (GrowthSum X) (missBox X o c κ).dec Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o₁ (doorClosedAt E i) := by
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
  · rw [e0]; exact .node _ h0.le (by simp [doorClosedAt])
  · rw [e1, show firstDoor X true (M + 1) = firstDoor X false (M + 1) by rw [firstLinks_door_last, firstLinks_door_last]]; exact .node _ h0.le (by simp [doorClosedAt])
  · obtain ⟨f, f1, f2, f3, f4⟩ := parts j
    let fj := (X j).fin
    let dj := (X j).dec
    rw [f1, f2, f3, doorClosed_at]; exact (h j).copy f fun x _ y _ => ⟨(f4 x y).1, fun _ => (f4 x y).2⟩

theorem DoorClosedTree.box {X : GrowthBox} {E : ℝ} (h : DoorClosedTree Ord o E X) : DoorClosedBox Ord X o E := by
  induction h with
  | @flip o E X _ ih =>
    let _ : DecidableEq (oneSidedFlip X).V := X.dec
    let _ : Fintype (oneSidedFlip X).V := X.fin
    exact DoorClosedNest.flip ih
  | @row M X E o₁ o o' E' h1 h0 le h c hc κ hκ fit ho ih =>
    obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ ho
    let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
    let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
    let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
    have F := K.frame
    have K' : DoorPairsLayout Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o₁) o κ o' :=
      ⟨⟨F.some, F.first, F.last, F.pos, F.cut, F.low, F.apart, F.only, fun _ _ => ⟨le, le⟩, F.cap⟩, K.high, K.two, K.order⟩
    have := DoorClosedNest.row K' fit fun i hi => doorClosed_box_part ih h1 e0 e1 parts hi
    rwa [nodes, firstLinks_door_zero, firstLinks_door_last] at this

/-- **Every copy of a row at the root has a plan with the ratio `fullCutsRatio`.** -/
theorem doorClosed_root_plan (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorClosedTree Ord o (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) {m : ℕ} (e : (missBox X o c κ).V ≃ Fin m)
    {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ (missBox X o c κ).G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = (missBox X o c κ).lo s(a, b) ∧ hi s(e a, e b) = (missBox X o c κ).hi s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e ((missBox X o c κ).port false)) (e ((missBox X o c κ).port true)) fullCutsRatio T := by
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun j => (h j).pairs.good.2.2) h0 hc hκ.kinds (le_refl (9 / 5 * o))
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let dB : DecidableEq (missBox X o c κ).V := (missBox X o c κ).dec
  have R : ∀ i ≤ M + 1, DoorClosedNest Ord (missBox X o c κ).G (missBox X o c κ).lo (missBox X o c κ).hi (S i) (firstDoor X false i) (firstDoor X true i) o (doorClosedAt E i) := fun i hi => doorClosed_box_part (fun j => (h j).box) h0 e0 e1 parts hi
  have hf : ∀ x y, (G.Adj (e x) (e y) ↔ (missBox X o c κ).G.Adj x y) ∧ ((missBox X o c κ).G.Adj x y → lo s(e x, e y) = (missBox X o c κ).lo s(x, y) ∧ hi s(e x, e y) = (missBox X o c κ).hi s(x, y)) := fun x y => ⟨h1 x y, fun _ => h2 x y⟩
  have Z := K.old.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) (fun i hi => (R i hi).pairs.mem) fun x _ y _ => hf x y
  have R' := fun i (hi' : i ≤ M + 1) => (R i hi').copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => hf x y
  have hs : OneSidedMixSpan G lo hi := fun a b hab => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨a1, a2, a3⟩ := doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc a b ((h1 a b).1 hab)
    rw [(h2 a b).1, (h2 a b).2]
    exact ⟨a1, a2, by linarith⟩
  have M1 := hκ.some
  have leg := doorShort_row_leg (Q := DoorGrowthFit G lo hi o) (fun h => h.flip) (fun h => h.1) (fun Y M0 h => doorGrowth_run Y M0 h) hs ⟨Z.frame, Z.high, fun i i0 i1 e' => K.two i i0 i1 (e.injective e'), trivial⟩ (by omega) hκ.first hκ.final
    (fun i i0 i1 => hκ.inner i i0 (by omega)) (by simp only [e0]; exact Finset.map_singleton _ _) (by simp only [e1]; exact Finset.map_singleton _ _) (fun i hi' => (R' i hi').pairs.mem) fun i _ i2 => by
      obtain ⟨Z, τ, d, e, h1, -, -, h3⟩ := (R' i i2.le).part
      exact ⟨(R' i i2.le).pairs.good snd hs, Z, τ, d, e, h1, h3.imp_right fun h => h o le_rfl⟩
  have P := leg.plan
  have u : (growthNodes (M + 1) fun i => (S i).map e.toEmbedding) = Finset.univ := by
    refine (firstLinks_nodes_map (V := (missBox X o c κ).V) e.toEmbedding (M + 1) S).symm.trans ?_
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, iff_true]
    exact ⟨e.symm v, nodes.ge (@Finset.mem_univ _ fR _), e.apply_symm_apply v⟩
  rw [u, firstLinks_door_zero, firstLinks_door_last] at P
  exact P

/-- **Chains of two-door runs of every length `M ≥ 1`, at the root, over trees with growth `9/5` and rows of any length.**  As `doorGrowth_tree`, but the rows inside the parts need not be short: only their savings have to fit (`DoorClosedTree`, `doorClosed_tree_few`).
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorClosed_tree (snd : DoorPairsSound Ord) (h0 : 0 < o) (h : ∀ j, DoorClosedTree Ord o (E j) (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorShortPattern M κ) :
    (∃ K : Known, FirstCopy (missBox X o c κ) K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy (missBox X o c κ) I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  refine ⟨doorPairs_known_of (doorPairs_box_range (fun j => (h j).pairs.good.2.1) h0 hc) (fun h => by cases h) (fun e _ _ _ h1 h2 => ?_) (rowLengths_link _ _ _), fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorClosed_root_plan snd h0 h hc hκ e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorClosed_root_plan snd h0 h hc hκ e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **These rows occur over levels of every depth at growth `9/5`, with rows of any lengths** `m n`; only a row of single links, on the lowest level, has at most `7` boxes.  The root has `M ≥ 2` parts and pairs only between them.  So for `m 1 ≥ 9` the rows on the second level have `10` cuts or more (`doorClosed_fits_not`). -/
theorem doorClosed_exists {o : ℕ → ℝ} (g0 : 9 / 5 ≤ o 0) (g1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {m : ℕ → ℕ} (m1 : ∀ n, 1 ≤ m n) (m7 : m 0 ≤ 7) {κ₀ : ℕ → ℕ → MissKind} (h₀ : ∀ n, DoorPairsPattern DoorNoFullOrder (m n) (κ₀ n)) (hM : 2 ≤ M) (n : ℕ) :
    ∃ Y : ℕ → GrowthBox, (∀ i, Y (i + 1) = missBox (fun _ : Fin (m i) => Y i) (o i) (fun _ => 1) (κ₀ i)) ∧ (∀ i, DoorPairsLevels DoorNoFullOrder o i (Y i) ∧ ∃ E, DoorClosedTree DoorNoFullOrder (o i) E (Y i)) ∧
    ∃ κ : ℕ → MissKind, DoorShortPattern M κ ∧ (∀ i, 0 < i → i < M → κ i = .pair) ∧
    ∃ K : Known, FirstCopy (missBox (fun _ : Fin M => Y n) (o n) (fun _ => 1) κ) K ∧ K.vartheta = 2 ∧ ∀ I : Instance, I.known = K → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have snd := doorNoFull_sound
  have pos := rowLengths_pos g0 g1
  let Y : ℕ → GrowthBox := fun n => Nat.rec oneSidedBase (fun i Z => missBox (fun _ : Fin (m i) => Z) (o i) (fun _ => 1) (κ₀ i)) n
  have ex : ∀ n, DoorPairsLevels DoorNoFullOrder o n (Y n) ∧ ∃ E, DoorClosedTree DoorNoFullOrder (o n) E (Y n) ∧ E ≤ 10 / 9 * fullCutsBand * o n ∧ (0 < n → E ≤ o n) := fun n => by
    induction n with
    | zero =>
      obtain ⟨h1, h2, -⟩ := doorClosed_tree_few (M := 0) (X := fun j => j.elim0) (E := fun j => j.elim0) (o' := o 0) one_pos (fun j => j.elim0) (fun j => j.elim0) ∅ (by simp) (fun j => j.elim0) (c := fun _ => 1) (fun _ => rowLengths_one) (κ := fun _ => .full) ⟨fun _ _ => Or.inl rfl, snd.full _⟩ (by rw [mul_one]; exact g0)
      exact ⟨.zero, _, h1, h2, fun h => absurd h (lt_irrefl _)⟩
    | succ n ih =>
      obtain ⟨h, E, h1, h2, h3⟩ := ih
      obtain ⟨a, b, c⟩ := doorClosed_tree_few (M := m n) (X := fun _ => Y n) (E := fun _ => E) (o' := o (n + 1)) (pos n) (fun _ => h1) (fun _ => h2) (if n = 0 then Finset.univ else ∅) (by split_ifs with c <;> simp [c, m7]) (fun j hj => h3 (by
        by_contra c
        exact hj (by rw [ite_eq_left (by omega)]; exact Finset.mem_univ j))) (c := fun _ => 1) (fun _ => rowLengths_one) (h₀ n) (g1 n)
      exact ⟨.succ (m1 n) (X := fun _ => Y n) (fun _ => h) (c := fun _ => 1) (fun _ => rowLengths_one) (h₀ n), _, a, b, fun _ => c (m1 n)⟩
  obtain ⟨κ, k0, k1, k2⟩ : ∃ κ : ℕ → MissKind, κ 0 = .into ∧ κ M = .out ∧ ∀ i, 0 < i → i < M → κ i = .pair :=
    ⟨fun i => if i = 0 then .into else if i = M then .out else .pair, by simp, by simp [show M ≠ 0 by omega], fun i i0 i1 => by simp [show i ≠ 0 by omega, show i ≠ M by omega]⟩
  have pat : DoorShortPattern M κ := ⟨by omega, k0, k1, fun i i0 i1 => Or.inl (Or.inr (Or.inl (k2 i i0 i1)))⟩
  obtain ⟨-, E, hY, -⟩ := ex n
  obtain ⟨⟨K, K1, K2⟩, r⟩ := doorClosed_tree (X := fun _ : Fin M => Y n) (E := fun _ => E) snd (pos n) (fun _ => hY) (c := fun _ => 1) (fun _ => rowLengths_one) pat
  exact ⟨Y, fun _ => rfl, fun i => ⟨(ex i).1, (ex i).2.imp fun _ h => h.1⟩, κ, pat, k2, K, K1, K2, fun I hI => r I (hI ▸ K1)⟩

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorClosed_no_family (snd : DoorPairsSound Ord) {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (M : ℕ) (X : Fin M → GrowthBox) (E : Fin M → ℝ) (o : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (κ : ℕ → MissKind),
    0 < o ∧ (∀ j, DoorClosedTree Ord o (E j) (X j)) ∧ (∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) ∧ DoorShortPattern M κ ∧ FirstCopy (missBox X o c κ) I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨M, X, E, o, c, κ, h0, h1, h2, h3, h4⟩, h5⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h5.trans ((doorClosed_tree snd h0 h1 h2 h3).2 I h4)

end Boxes

/-! ## Long ladders of single links: a closed tour below the price -/

section Ladder

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi w : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V}

omit [DecidableEq V] in
/-- **The ring**: out along the ports `p`, home along the ports `q`. -/
theorem doorClosed_ring {R : V → V → Prop} (w : Sym2 V → ℝ) (a1 : ∀ i < N, R (p i) (p (i + 1))) (a2 : ∀ i < N, R (q (i + 1)) (q i)) (last : p N = q N) : ∀ D i, i + D = N →
    ∃ T : List V, T.head? = some (p i) ∧ T.getLast? = some (q i) ∧ T.IsChain R ∧ (∀ v, v ∈ T ↔ ∃ j, i ≤ j ∧ j ≤ N ∧ (v = p j ∨ v = q j)) ∧ walkWeight w T = ∑ j ∈ Finset.Ico i N, (w s(p j, p (j + 1)) + w s(q j, q (j + 1)))
  | 0, i, h => by
    obtain rfl : i = N := h
    refine ⟨[p i], rfl, by simp [last], List.isChain_singleton _, fun v => ?_, by simp [walkWeight]⟩
    rw [List.mem_singleton]
    exact ⟨fun e => ⟨i, le_rfl, le_rfl, Or.inl e⟩, fun ⟨j, j1, j2, e⟩ => by
      obtain rfl : j = i := by omega
      exact e.elim id fun e => e.trans last.symm⟩
  | D + 1, i, h => by
    obtain ⟨T, t1, t2, t3, t4, t5⟩ := doorClosed_ring w a1 a2 last D (i + 1) (by omega)
    obtain ⟨l, rfl⟩ : ∃ l, T = p (i + 1) :: l := by
      match T, t1 with
      | x :: l, h => exact ⟨l, by rw [Option.some.inj h]⟩
    refine ⟨p i :: ((p (i + 1) :: l) ++ [q i]), rfl, by rw [← List.cons_append, List.getLast?_concat], ?_, fun v => ?_, ?_⟩
    · refine List.isChain_cons.2 ⟨fun y hy => ?_, List.isChain_append.2 ⟨t3, List.isChain_singleton _, fun x hx y hy => ?_⟩⟩
      · obtain rfl : p (i + 1) = y := by simpa using hy
        exact a1 i (by omega)
      · rw [t2] at hx
        obtain rfl : q (i + 1) = x := by simpa using hx
        obtain rfl : q i = y := by simpa using hy
        exact a2 i (by omega)
    · rw [List.mem_cons, List.mem_append, t4, List.mem_singleton]
      constructor
      · rintro (e | ⟨j, j1, j2, e⟩ | e)
        exacts [⟨i, le_rfl, by omega, Or.inl e⟩, ⟨j, by omega, j2, e⟩, ⟨i, le_rfl, by omega, Or.inr e⟩]
      · rintro ⟨j, j1, j2, e⟩
        rcases j1.eq_or_lt with rfl | j1
        · exact e.imp_right Or.inr
        · exact Or.inr (Or.inl ⟨j, j1, j2, e⟩)
    · rw [show walkWeight w (p i :: ((p (i + 1) :: l) ++ [q i])) = w s(p i, p (i + 1)) + walkWeight w ((p (i + 1) :: l) ++ [q i]) from rfl, branch_walkWeight_concat w (q i) _ _ t2, t5, Finset.sum_eq_sum_Ico_succ_bot (by omega : i < N), Sym2.eq_swap (a := q (i + 1))]
      ring

/-- **The price of a part that is one link is at least this link**: the robot goes out and back for `2 X`. -/
theorem doorClosed_rung {a b : V} {d h τ : ℝ} {X : (Sym2 V → ℝ) → ℝ} (P : DoorGrowthPart G lo hi {a, b} a b d h X τ) (ne : a ≠ b) (h0 : 0 ≤ w s(a, b)) (hw : GrowthOk G {a, b} lo hi w) : w s(a, b) ≤ X w := by
  obtain ⟨W, -, hW⟩ := (P.go {a, b} subset_rfl).round
  obtain ⟨way, all, cost⟩ := hW w
  have T := way.tour all
  have cost := cost hw
  have step : ∀ {x y}, BranchLink G {a, b} x y → w s(x, y) = w s(a, b) := fun {x y} h => by
    have hx := h.2.1
    have hy := h.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [absurd h.1 (G.loopless.irrefl _), rfl, by rw [Sym2.eq_swap], absurd h.1 (G.loopless.irrefl _)]
  have pos : ∀ l : List V, l.IsChain (BranchLink G {a, b}) → 0 ≤ walkWeight w l := fun l => by
    induction l with
    | nil => exact fun _ => le_rfl
    | cons x l ih =>
      intro hc
      match l, ih, hc with
      | [], _, _ => exact le_rfl
      | y :: l, ih, hc =>
        have hc := List.isChain_cons_cons.1 hc
        have := ih hc.2
        show 0 ≤ w s(x, y) + walkWeight w (y :: l)
        rw [step hc.1]; linarith
  have two : 2 * w s(a, b) ≤ walkWeight w (W w) := by
    have mb := (T.mem b).2 (by simp)
    match hl : W w, T.head, T.last, T.chain, mb with
    | [x], h1, _, _, mb =>
      obtain rfl : x = a := by simpa using h1
      exact absurd (List.mem_singleton.1 mb).symm ne
    | [x, y], h1, h2, h3, _ =>
      obtain rfl : x = a := by simpa using h1
      obtain rfl : y = x := by simpa using h2
      exact absurd (List.isChain_cons_cons.1 h3).1.1 (G.loopless.irrefl _)
    | x :: y :: z :: l, _, _, h3, _ =>
      have h3 := List.isChain_cons_cons.1 h3
      have h4 := List.isChain_cons_cons.1 h3.2
      have := pos _ h4.2
      show _ ≤ w s(x, y) + (w s(y, z) + walkWeight w (z :: l))
      rw [step h3.1, step h4.1]; linarith
  linarith

/-- **In a ladder of single links the ring is below every price**: sides of weight `1`, rungs of weight `10/9`, all inner cuts pairs.  `X i` may be any price of part `i` (`DoorGrowthPart`) and `n` any price of the cuts (`DoorGrowthPrice`) at growth `9/5`. -/
theorem doorClosed_ladder_row {H : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ} (F : MissFrame G lo N S p q H (fun _ => 1) k H') (N2 : 2 ≤ N) (pairs : ∀ i, 0 < i → i + 1 < N → k i = .pair) (nodes : ∀ i ≤ N, S i = {p i, q i}) (two : ∀ i, 0 < i → i < N → p i ≠ q i)
    (a1 : ∀ i < N, G.Adj (p i) (p (i + 1))) (a2 : ∀ i < N, G.Adj (q i) (q (i + 1))) (hw : GrowthOk G (growthNodes N S) lo hi w) (w1 : ∀ i < N, w s(p i, p (i + 1)) = 1 ∧ w s(q i, q (i + 1)) = 1) (w2 : ∀ i, 0 < i → i < N → w s(p i, q i) = 10 / 9) :
    ∃ T, ModesTour G (growthNodes N S) (p 0) (p 0) T ∧ ∀ (X n : ℕ → (Sym2 V → ℝ) → ℝ) (d h τ : ℕ → ℝ), (∀ i ≤ N, DoorGrowthPart G lo hi (S i) (p i) (q i) (d i) (h i) (X i) (τ i) ∧ 9 / 5 * d i ≤ 1) → DoorGrowthPrice G N p q d n →
      walkWeight w T + (N - 15) / 9 ≤ doorShortRow N X n w := by
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S ∧ q i ∈ growthNodes N S := fun i hi' => ⟨growth_sub hi' S (by rw [nodes i hi']; simp), growth_sub hi' S (by rw [nodes i hi']; simp)⟩
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := doorClosed_ring (R := BranchLink G (growthNodes N S)) w (fun i hi' => ⟨a1 i hi', (mem i hi'.le).1, (mem _ hi').1⟩) (fun i hi' => ⟨(a2 i hi').symm, (mem _ hi').2, (mem i hi'.le).2⟩) F.last N 0 (Nat.zero_add N)
  refine ⟨T, ⟨t1, by rw [t2, F.first], t3, fun v => ?_⟩, fun X n d h τ P L => ?_⟩
  · rw [t4, closed_nodes]
    exact ⟨fun ⟨j, _, j2, e⟩ => ⟨j, j2, by rw [nodes j j2]; simpa using e⟩, fun ⟨j, j2, e⟩ => ⟨j, Nat.zero_le _, j2, by rw [nodes j j2] at e; simpa using e⟩⟩
  have ring : walkWeight w T = 2 * N := by
    rw [t5, Finset.sum_congr rfl fun i hi' => show w s(p i, p (i + 1)) + w s(q i, q (i + 1)) = 2 by obtain ⟨a, b⟩ := w1 i (Finset.mem_Ico.1 hi').2; rw [a, b]; norm_num]
    simp; ring
  have low : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → 1 ≤ w s(x, y) := fun i hi' x y hx hy hxy =>
    (F.low i hi' x y hx hy hxy).trans (hw x y ⟨hxy, by rcases hx with rfl | rfl; exacts [(mem i hi'.le).1, (mem i hi'.le).2], by rcases hy with rfl | rfl; exacts [(mem _ hi').1, (mem _ hi').2]⟩).1
  have one : ∀ c < N, ∀ z : ℝ, ∑ i ∈ Finset.range N, (if i = c then z else 0) = z := fun c hc z => by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hc)]
  -- the parts
  have x1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (show 10 / 9 - (if i = 0 then 10 / 9 else 0) ≤ X i w by
    have iN := Finset.mem_range.1 hi'
    have Q := (P i iN.le).1
    have ok := port_row_sub iN.le hw
    split_ifs with i0
    · linarith [Q.base, (Q.num w ok).1]
    · rw [nodes i iN.le] at Q ok
      have r := w2 i (by omega) iN
      have := doorClosed_rung Q (two i (by omega) iN) (by rw [r]; norm_num) ok
      linarith)
  have x2 : 0 ≤ X N w := by
    have Q := (P N le_rfl).1
    linarith [Q.base, (Q.num w (port_row_sub le_rfl hw)).1]
  -- the cuts
  have x3 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (show 1 - (if i = 0 then 5 / 18 else 0) - (if i = N - 1 then 5 / 18 else 0) ≤ n i w by
    have iN := Finset.mem_range.1 hi'
    rcases L.one i iN w with ⟨x, u, hx, hu, hxu, e⟩ | ⟨u, hu, h1, h2, e⟩
    · have := low i iN x u hx hu hxu
      split_ifs <;> linarith
    · have l1 := low i iN _ u (Or.inl rfl) hu h1
      have l2 := low i iN _ u (Or.inr rfl) hu h2
      have l3 := (P i iN.le).2
      by_cases c : 0 < i ∧ i + 1 < N
      · exfalso
        have cut := F.cut i iN
        rw [pairs i c.1 c.2] at cut
        obtain ⟨a, a', b, b', g1, g2, -, -, n1, n2⟩ := cut
        rcases g1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases g2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu with rfl | rfl <;> contradiction
      · split_ifs <;> first | omega | linarith)
  simp only [Finset.sum_sub_distrib, one 0 (by omega), one (N - 1) (by omega), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at x1 x3
  unfold doorShortRow
  rw [Finset.sum_range_succ, ring]
  linarith

/-- The kinds of the cuts of the ladder: full at both ends, pairs between. -/
def doorClosedKind (M i : ℕ) : MissKind := if i = 0 ∨ i = M then .full else .pair

/-- A box that is one link with the interval `[5/9, 10/9]`. -/
noncomputable def doorClosedLink : GrowthBox := missBox (M := 0) (fun j => j.elim0) (5 / 9) (fun _ => 1) fun _ => .full

/-- **The ladder**: `M` single links in a row, `M + 1` cuts with intervals `[1, 2]`, growth `9/5`. -/
noncomputable def doorClosedLadder (M : ℕ) : GrowthBox := missBox (fun _ : Fin M => doorClosedLink) 1 (fun _ => 1) (doorClosedKind M)

/-- **For long ladders the bound for closed tours is false.**  The ladder with `M ≥ 15` single links is a tree of `EstimatesDoorPairs` at growth `9/5`, so it occurs inside the parts.  For the weights `w` (sides `1`, rungs `10/9`) there is a closed tour `T` that costs `(M - 14)/9` less than the row,
whatever prices `X i` its parts and `n i` its cuts have (`DoorGrowthPart`, `DoorGrowthPrice` at growth `9/5`).  So this row is no `ClosedPart` with the price of `doorGrowth_closed`, and the savings in `doorGrowth_closed_of` cannot be left out. -/
theorem doorClosed_ladder {M : ℕ} (hM : 15 ≤ M) :
    DoorPairsTree DoorNoFullOrder (9 / 5) (doorClosedLadder M) ∧
    let _ : DecidableEq (GrowthSum fun _ : Fin M => doorClosedLink) := (doorClosedLadder M).dec
    let G : SimpleGraph (GrowthSum fun _ : Fin M => doorClosedLink) := (doorClosedLadder M).G
    let lo : Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) → ℝ := (doorClosedLadder M).lo
    let hi : Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) → ℝ := (doorClosedLadder M).hi
    let p : ℕ → GrowthSum fun _ : Fin M => doorClosedLink := firstDoor _ false
    let q : ℕ → GrowthSum fun _ : Fin M => doorClosedLink := firstDoor _ true
    ∃ S : ℕ → Finset (GrowthSum fun _ : Fin M => doorClosedLink), DoorPairsLayout DoorNoFullOrder G lo hi (M + 1) S p q (fun _ => 1) 1 (doorClosedKind M) (9 / 5) ∧
      growthNodes (M + 1) S = @Finset.univ _ (doorClosedLadder M).fin ∧
      ∃ w, GrowthOk G (growthNodes (M + 1) S) lo hi w ∧ ∃ T, ModesTour G (growthNodes (M + 1) S) (p 0) (p 0) T ∧
        ∀ (X n : ℕ → (Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) → ℝ) → ℝ) (d h τ : ℕ → ℝ), (∀ i ≤ M + 1, DoorGrowthPart G lo hi (S i) (p i) (q i) (d i) (h i) (X i) (τ i) ∧ 9 / 5 * d i ≤ 1) → DoorGrowthPrice G (M + 1) p q d n →
          walkWeight w T + (M - 14) / 9 ≤ doorShortRow (M + 1) X n w ∧ ∀ D, ¬ ClosedPart G lo hi (growthNodes (M + 1) S) (p 0) (p (M + 1)) (doorShortRow (M + 1) X n) (doorShortRow (M + 1) X n) D := by
  have one := fun _ : Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) => rowLengths_one
  have link : DoorPairsTree DoorNoFullOrder 1 doorClosedLink := .row (by norm_num) (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, doorNoFull_sound.full _⟩ (by norm_num)
  have kind : ∀ i, 0 < i → i < M → doorClosedKind M i = .pair := fun i i0 i1 => ite_eq_right (by omega)
  have pat : DoorPairsPattern DoorNoFullOrder M (doorClosedKind M) := doorNoFull_pattern (ite_eq_left (Or.inl rfl)) (ite_eq_left (Or.inr rfl)) (Or.inl fun i _ => by unfold doorClosedKind; split_ifs <;> simp)
    fun i j _ h => absurd h.1 (by unfold doorClosedKind; split_ifs <;> simp)
  refine ⟨.row one_pos (fun _ => link) one pat (by norm_num), ?_⟩
  intro dec G lo hi p q
  obtain ⟨S, K, e0, e1, nodes, parts⟩ := doorPairs_box_layout (fun _ => link.good.2.2) one_pos one pat (le_of_eq (mul_one (9 / 5 : ℝ)))
  have K : DoorPairsLayout DoorNoFullOrder G lo hi (M + 1) S p q (fun _ => 1) 1 (doorClosedKind M) (9 / 5) := K
  have door : ∀ b {i}, i ≤ M + 1 → growthPos (firstDoor (fun _ : Fin M => doorClosedLink) b i) = i := fun b i hi => (firstLinks_door_pos b hi).1
  obtain ⟨l1, -, l3⟩ := mixedRow_first_cut (M := 0) (fun j => j.elim0) (5 / 9) (fun _ => 1) false
  have l0 : doorClosedLink.G.Adj (doorClosedLink.port false) (doorClosedLink.port true) := (missBox_adj (M := 0) (X := fun j => j.elim0) (κ := fun _ => .full) (Nat.zero_le _) false false).2 ⟨false, false, rfl, rfl, rfl⟩
  have l3 : doorClosedLink.hi s(doorClosedLink.port false, doorClosedLink.port true) = 10 / 9 := l3.trans (by norm_num)
  have out : ∀ u v : GrowthSum fun _ : Fin M => doorClosedLink, growthPos u ≠ growthPos v → lo s(u, v) = 1 := fun u v h =>
    (show lo s(u, v) = 1 * 1 from mixedGlue_out (X := fun _ : Fin M => doorClosedLink) (fun _ => doorClosedLink.lo) (fun _ => (1 : ℝ) * 1) h).trans (one_mul 1)
  have inn : ∀ j : Fin M, hi s(Sum.inr ⟨j, doorClosedLink.port false⟩, Sum.inr ⟨j, doorClosedLink.port true⟩) = 10 / 9 := fun j =>
    (show _ = doorClosedLink.hi s(doorClosedLink.port false, doorClosedLink.port true) from mixedGlue_in (X := fun _ : Fin M => doorClosedLink) (fun _ => doorClosedLink.hi) (fun _ => (2 : ℝ) * (1 * 1)) j _ _).trans l3
  have side : ∀ b, ∀ i < M + 1, G.Adj (firstDoor _ b i) (firstDoor _ b (i + 1)) := fun b i hi =>
    (missBox_adj (Nat.lt_succ_iff.1 hi) b b).2 ⟨b, b, by unfold doorClosedKind; split_ifs <;> simp [MissKind.mask], rfl, rfl⟩
  have rung : ∀ i, 0 < i → i < M + 1 → hi s(p i, q i) = 10 / 9 := fun i i0 i1 => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    show hi s(firstDoor _ false _, firstDoor _ true _) = _
    rw [firstLinks_door_box, firstLinks_door_box]
    exact inn j
  -- the parts
  have two : ∀ i ≤ M + 1, S i = {p i, q i} := fun i hi => by
    rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
    · rw [e0]; simp [p, q, firstLinks_door_zero]
    · rw [e1]; simp [p, q, firstLinks_door_last]
    · obtain ⟨f, f1, f2, f3, -⟩ := parts j
      let fj : Fintype doorClosedLink.V := doorClosedLink.fin
      simp only [p, q]
      rw [f1, f2, f3]
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(b | ⟨j, -⟩), rfl⟩
        · cases b
          exacts [Or.inl rfl, Or.inr rfl]
        · exact j.elim0
      · rintro (rfl | rfl)
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  obtain ⟨w, hw1, hw2⟩ : ∃ w : Sym2 (GrowthSum fun _ : Fin M => doorClosedLink) → ℝ, (∀ e, (∃ i ≤ M + 1, e = s(p i, q i)) → w e = hi e) ∧ ∀ e, (¬ ∃ i ≤ M + 1, e = s(p i, q i)) → w e = lo e := by
    classical exact ⟨fun e => if ∃ i ≤ M + 1, e = s(p i, q i) then hi e else lo e, fun e h => ite_eq_left h, fun e h => ite_eq_right h⟩
  have ws : ∀ b, ∀ i < M + 1, w s(firstDoor _ b i, firstDoor _ b (i + 1)) = 1 := fun b i hi => by
    have d1 := door b hi.le
    have d2 := door b (i := i + 1) hi
    refine (hw2 _ ?_).trans (out _ _ (by omega))
    rintro ⟨l, hl, e⟩
    have d3 := door false hl
    have d4 := door true hl
    rcases Sym2.eq_iff.1 e with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [a] at d1 <;> rw [c] at d2 <;> simp only [p, q] at d1 d2 <;> omega
  have ok : GrowthOk G (growthNodes (M + 1) S) lo hi w := fun a b hab => by
    have r : lo s(a, b) ≤ hi s(a, b) := (doorPairs_box_range (fun _ => link.good.2.1) one_pos one a b hab.1).2.1
    by_cases c : ∃ i ≤ M + 1, s(a, b) = s(p i, q i)
    · rw [hw1 _ c]; exact ⟨r, le_rfl⟩
    · rw [hw2 _ c]; exact ⟨le_rfl, r⟩
  obtain ⟨T, hT, less⟩ := doorClosed_ladder_row K.frame (by omega) (fun i i0 i1 => kind i i0 (by omega)) two K.two (side false) (side true) ok (fun i hi => ⟨ws false i hi, ws true i hi⟩)
    fun i i0 i1 => (hw1 _ ⟨i, i1.le, rfl⟩).trans (rung i i0 i1)
  refine ⟨S, K, nodes, w, ok, T, hT, fun X n d h τ P L => ?_⟩
  have key := less X n d h τ P L
  push_cast at key
  refine ⟨by linarith, fun D Q => ?_⟩
  have := closed_round_le Q ok hT
  have : (15 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

end Ladder

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorClosed
