module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorWalks

@[expose] public section

/-!
# Online exploration, variant `estimates`: runs of open cuts that begin or end at a single link, in rows with inner cuts of all six kinds, at `ϑ = 2`, for any length and any depth

Hub task #7636 (continues #7605, `EstimatesDoorWalks`, and #7601, `EstimatesOneSidedMix`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that one more family of graphs cannot prove it at `ϑ = 2`.  No statement of this file is in the paper.

A cut is *open* if it is full, a pair or has three links (`ThreeOpen`).  A *run* is a sequence of open cuts side by side.  A *single link* is an inner cut `one`, a first cut `into`, or a last cut `out`; its end at a part with two ports is a *door*.

## Results

**The first step to item (3)**, under the fields `once` and `lone` of `DoorAnyOrder`, so not in full (`DoorAnyLayout.good`, `doorAny_nested`, `doorAny_tree`, `doorAny_levels`).  In `EstimatesOneSidedMix` a run of open inner cuts begins after an `out` cut or at the first end of the row, and ends before an `into` cut or at the last end.  Here it may also begin
behind a single link, or end before one (`DoorAnyOrder`).  The rest is as there: inner cuts of all six kinds, any number of parts, parts of different lengths, depths and weights, growth `9/5`.  `EstimatesFullCuts.fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`.  Neither this constant nor the
growth depends on a length or on the depth.  Every tree of `EstimatesOneSidedMix` is a tree of this file (`doorAny_tree_mix`).  The pattern `doorAnyEleven` is not a `OneSidedMixPattern` (`doorAny_eleven`), and boxes with it occur at every depth (`doorAny_eleven_exists`); no theorem shows that these boxes lie outside `OneSidedMixTree`.

**What `DoorAnyOrder` still excludes.**  One single link serves one door:
* a run that begins right after an inner `into` cut, or ends right before an inner `out` cut (a door without a link of its own; item (1) of the task);
* a run with single links at both ends (`once`; two doors, item (2));
* inner runs on both sides of one single link (`lone`): both would need the same link.

**Not reached.**  Items (1) and (2), and item (3) in full (the step above holds only under `once` and `lone`).  Neither a proof nor a family that forces `2` is known for these rows.

## Why it works

As in `EstimatesOneSidedMix`, a one-sided cut has an articulation node, so the row is a chain of blocks with one common node each (`OneSidedMixBlock.series`).  There is one new sort of block: a node, a single link to a door, and a run up to a node (`EstimatesDoorWalks.doorWalks_run`), or its
mirror image.  `doorAny_run` makes this block, and the old one (`oneSidedMix_run`), from a run inside a row.  `DoorAnyLayout.good` goes through the row from its last part.  For each part `i` it proves three statements about the rest of the row: from a port of part `i`, if no run begins there; from a node
with links to both ports; and from a node with a single link to one port, if a run begins there that ends before a node.  A run that ends at a door is read from the node behind its single link (`doorAny_cut_rev`).  The link is then used up, so no run may begin at that node; this is the field `lone`.

## Status

"Order" is `DoorAnyOrder`: the fields `before`, `after`, `once`, `lone`.  "Links" are links with both ends of their interval in `[o, 2 (1 + 10^-10) o]`, `o > 0`.

| Source | Lean | Status |
|---|---|---|
| (none) a run between two nodes, one of which may hang at a door, is a block | `doorAny_run` | PROVED (hypotheses: `o > 0`; parts `0, …, D` are `OneSidedMixGood` at `o`, disjoint, with two ports; the `D` cuts between them are open; links; edges only between ports of neighbouring parts; `c`, `h` outside the parts, different, not adjacent; `h` linked to both ports of part `D`, `c` to both ports of part `0` or to exactly one) |
| (none) a cut read from the other end; the ends of a single link | `doorAny_cut_rev`, `doorAny_single` | PROVED (hypotheses: the cut has kind `κ`; for the first the ports of the second sequence are those of the first in reverse order; for the second `κ` is `one`, or `out` before a part with one port) |
| (none) the old conditions on the order are stronger | `doorAny_order_mix`, `doorAny_layout_mix`, `doorAny_pattern_mix` | PROVED (hypotheses: the fields `before` and `after` of `EstimatesOneSidedMix`; `OneSidedMixLayout`; `OneSidedMixPattern`) |
| (none) first step to item (3), under the fields `once` and `lone` of `DoorAnyOrder`: such a row is a part | `DoorAnyLayout.good` | PROVED (hypotheses: `OneSidedMixSpan`, that is `0 < ℓ ≤ u ≤ 201/100 ℓ`; `DoorAnyLayout`, that is `MissFrame` with one lower end `o`, upper ends `≤ 2 (1 + 10^-10) o`, `H i ≤ o`, `9/5 o ≤ H'`, two ports at inner parts, order with `once` and `lone`; parts `OneSidedMixGood`; so not item (3) in full) |
| (none) nested rows, copies; ratio at most `2 - 1/(1.5 · 10^11)` | `DoorAnyNest.good`, `DoorAnyNest.copy`, `doorAny_global`, `doorAny_nested` | PROVED (hypotheses: `OneSidedMixSpan` and `DoorAnyNest`, together `DoorAnyNested`; for `copy`: `f` keeps links and intervals on `S`) |
| (none) the ports of nested rows lie in them | `DoorAnyNest.mem` | PROVED (hypothesis: `DoorAnyNest G lo hi S p q H`) |
| (none) a `DoorAnyLayout` is an `OneSidedLayout` with zero part costs | `DoorAnyLayout.old` | PROVED (hypothesis: `DoorAnyLayout G lo hi N S p q H o k H'`) |
| (none) boxes: a row of good boxes; instances of the model | `doorAny_box`, `DoorAnyBox.nested`, `DoorAnyBox.known` | PROVED (hypotheses: boxes `DoorAnyBox` at `o > 0`, lower ends in `[o, (1 + 10^-10) o]`, `DoorAnyPattern`, `9/5 o ≤ o'`; for `known`: some interval is `[ℓ, 2 ℓ]`) |
| (none) a box read from the other end; a copy of a good box | `DoorAnyBox.flip`, `DoorAnyBox.chain` | PROVED (hypotheses: `DoorAnyBox X o`; for `chain` also an equivalence `e : X.V ≃ Fin m` and graphs and intervals matched by `e`) |
| (none) first step to item (3): trees of rows, and levels, at growth `9/5` | `doorAny_tree`, `doorAny_levels` | PROVED (hypotheses: `DoorAnyTree`; or `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`, `DoorAnyLevels`) |
| (none) a tree box is a good box | `DoorAnyTree.good` | PROVED (hypothesis: `DoorAnyTree o X`) |
| (none) levels are trees, and have at least `n + 2` nodes | `DoorAnyLevels.tree`, `doorAny_card` | PROVED (hypotheses: for the first `9/5 ≤ o 0`, `9/5 o n ≤ o (n + 1)` and `DoorAnyLevels o n X`; for the second `DoorAnyLevels o n X`) |
| (none) older trees are trees of this file | `doorAny_tree_mix` | PROVED (hypothesis: `OneSidedMixTree`) |
| (none) the instances exist, also new ones, at every depth | `doorAny_exists`, `doorAny_eleven`, `doorAny_eleven_exists` | PROVED (hypotheses: the growth as above; for the first also `M ≥ 1`, all lengths `≥ 1`, `DoorAnyPattern` for every row; none for the second) |
| (none) no family of these instances proves row E2 at `ϑ = 2` | `doorAny_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) items (1) and (2); item (3) without a condition on the order | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorAny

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

/-! ## A run of open cuts between two nodes, one of which may hang at a door -/

section Run

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o : ℝ} {S : ℕ → Finset V} {p q : ℕ → V} {k : ℕ → MissKind}

/-- The kinds of the cuts of a run, with the kind `κ` before it and a full cut behind it. -/
def doorAnyKinds (κ : MissKind) (D : ℕ) (k : ℕ → MissKind) : ℕ → MissKind
  | 0 => κ
  | n + 1 => if n < D then k n else .full

omit [DecidableEq V] in
/-- An open cut may be read from the other end, at any two places of two sequences. -/
theorem doorAny_cut_rev {p' q' : ℕ → V} {i m : ℕ} {κ : MissKind} (h : MissCut G p q i κ) (e1 : p' m = p (i + 1)) (e2 : q' m = q (i + 1)) (e3 : p' (m + 1) = p i) (e4 : q' (m + 1) = q i) : MissCut G p' q' m κ.rev := by
  have a : ∀ {b b'}, GrowthPair p q (i + 1) b b' → GrowthPair p' q' m b b' := fun h => by unfold GrowthPair at *; rwa [e1, e2]
  have b : ∀ {b b'}, GrowthPair p q i b b' → GrowthPair p' q' (m + 1) b b' := fun h => by unfold GrowthPair at *; rwa [e3, e4]
  cases κ with
  | full => intro x y hx hy; rw [e1, e2] at hx; rw [e3, e4] at hy; exact (h y x hy hx).symm
  | pair => obtain ⟨c, c', d, d', h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨d, d', c, c', a h2, b h1, h3.symm, h4.symm, fun h => h6 h.symm, fun h => h5 h.symm⟩
  | into => obtain ⟨d, d', h1, h2⟩ := h; exact ⟨d, d', a h1, fun y hy => by rw [e3, e4] at hy; exact ⟨(h2 y hy).1.symm, fun h => (h2 y hy).2 h.symm⟩⟩
  | out => obtain ⟨d, d', h1, h2⟩ := h; exact ⟨d, d', b h1, fun y hy => by rw [e1, e2] at hy; exact ⟨(h2 y hy).1.symm, fun h => (h2 y hy).2 h.symm⟩⟩
  | one => obtain ⟨c, c', d, d', h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨d, d', c, c', a h2, b h1, h3.symm, fun h => h5 h.symm, fun h => h4 h.symm, fun h => h6 h.symm⟩
  | three => obtain ⟨c, c', d, d', h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨d, d', c, c', a h2, b h1, h3.symm, h5.symm, h4.symm, fun h => h6 h.symm⟩

/-- **A run of open cuts between two nodes.**  The parts `0, …, D` have two ports each, and the `D` cuts between them are open.  The node `h` is linked to both ports of part `D`.  The node `c` is linked to both ports of part `0` (`oneSidedMix_run`), or, by a single
link, to one of them, the door (`doorWalks_run`).  In both cases `c`, the parts and `h` are a block with the reserve `6/10^5 o`. -/
theorem doorAny_run {D : ℕ} {c h : V} (o0 : 0 < o) (P : ∀ n ≤ D, OneSidedMixGood G lo hi (S n) (p n) (q n) o) (two : ∀ n ≤ D, p n ≠ q n) (cut : ∀ n < D, MissCut G p q n (k n)) (op : ∀ n < D, ThreeOpen (k n))
    (bnd : ∀ n < D, ∀ x y, (x = p n ∨ x = q n) → (y = p (n + 1) ∨ y = q (n + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * fullCutsBand * o)
    (apart : ∀ a b, a < b → b ≤ D → Disjoint (S a) (S b)) (only : ∀ a b, a < b → b ≤ D → ∀ x ∈ S a, ∀ y ∈ S b, G.Adj x y → b = a + 1 ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b))
    (hch : c ≠ h) (nch : ¬ G.Adj c h) (hc : ∀ n ≤ D, c ∉ S n) (hh : ∀ n ≤ D, h ∉ S n)
    (c1 : (∀ y, (y = p 0 ∨ y = q 0) → G.Adj c y) ∨ ∃ d d', GrowthPair p q 0 d d' ∧ G.Adj c d ∧ ¬ G.Adj c d') (c2 : ∀ n ≤ D, ∀ y ∈ S n, G.Adj c y → n = 0 ∧ (y = p 0 ∨ y = q 0) ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o)
    (h1 : ∀ x, (x = p D ∨ x = q D) → G.Adj x h) (h2 : ∀ n ≤ D, ∀ x ∈ S n, G.Adj x h → n = D ∧ (x = p D ∨ x = q D) ∧ o ≤ lo s(x, h) ∧ hi s(x, h) ≤ 2 * fullCutsBand * o)
    {E : Finset V} (hE : ∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S n) ∨ v = h) : OneSidedMixBlock G lo hi o E c h (6 / 100000 * o) := by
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
  obtain ⟨κ, hκ, k0⟩ : ∃ κ, (κ = .full ∨ κ = .into) ∧ MissCut G (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) 0 κ := by
    rcases c1 with a | ⟨d, d', a, a1, a2⟩
    · refine ⟨.full, Or.inl rfl, fun x y hx hy => ?_⟩
      rw [mid (Nat.zero_le D), mid (Nat.zero_le D)] at hy
      obtain rfl : x = c := hx.elim id id
      exact a y hy
    · refine ⟨.into, Or.inr rfl, d, d', ?_, fun x hx => ?_⟩
      · unfold GrowthPair at *; rwa [mid (Nat.zero_le D), mid (Nat.zero_le D)]
      · obtain rfl : x = c := hx.elim id id
        exact ⟨a1, a2⟩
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
  have cuts : ∀ m < D + 1 + 1, MissCut G (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) m (doorAnyKinds κ D k m) := fun m hm => by
    rcases ct m hm with rfl | ⟨n, hn, rfl⟩ | rfl
    · exact k0
    · rw [show doorAnyKinds κ D k (n + 1) = k n from ite_eq_left hn]
      exact oneSidedMix_cut_congr (cut n hn) (mid hn.le) (mid hn.le) (mid hn) (mid hn)
    · rw [show doorAnyKinds κ D k (D + 1) = .full from ite_eq_right (lt_irrefl D)]
      intro x y hx hy
      rw [mid le_rfl, mid le_rfl] at hx
      rw [oneSidedMix_ins_last, oneSidedMix_ins_last] at hy
      obtain rfl : y = h := hy.elim id id
      exact h1 x hx
  have opn : ∀ m, 0 < m → m < D + 1 + 1 → ThreeOpen (doorAnyKinds κ D k m) := fun m m0 hm => by
    rcases ct m hm with rfl | ⟨n, hn, rfl⟩ | rfl
    · omega
    · rw [show doorAnyKinds κ D k (n + 1) = k n from ite_eq_left hn]; exact op n hn
    · rw [show doorAnyKinds κ D k (D + 1) = .full from ite_eq_right (lt_irrefl D)]; exact Or.inl rfl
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
  have key : OneSidedMixBlock G lo hi o (growthNodes (D + 1 + 1) (oneSidedMixIns {c} {h} D 0 S)) (oneSidedMixIns c h D 0 p 0) (oneSidedMixIns c h D 0 p (D + 1 + 1)) (6 / 100000 * o) := by
    rcases hκ with rfl | rfl
    · have K : ThreeLayout G lo hi (D + 1 + 1) (oneSidedMixIns {c} {h} D 0 S) (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) (fun _ => o) (fun _ => o) (fun _ => 2 * fullCutsBand * o) (doorAnyKinds .full D k) (9 / 5 * o) :=
        ⟨⟨Nat.succ_pos _, rfl, eL, fun _ _ => o0, cuts, fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).1, dis', onl, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => le_rfl⟩, fun _ _ => by unfold fullCutsBand; constructor <;> linarith,
          fun m hm => (Nat.eq_zero_or_pos m).elim (fun e => by subst e; exact Or.inl rfl) fun m0 => opn m m0 hm, fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).2⟩
      exact oneSidedMix_run K (Nat.succ_pos D) PP rfl eN ne
    · have K : DoorWalksLayout G lo hi (D + 1 + 1) (oneSidedMixIns {c} {h} D 0 S) (oneSidedMixIns c h D 0 p) (oneSidedMixIns c h D 0 q) o (doorAnyKinds .into D k) :=
        { pos := o0, cut := cuts, kind := fun m hm => (Nat.eq_zero_or_pos m).elim (fun e => by subst e; exact Or.inr rfl) fun m0 => Or.inl (opn m m0 hm), low := fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).1,
          high := fun m hm x y hx hy hxy => (links m hm x y hx hy hxy).2, apart := dis', only := onl, some := by omega, first := rfl, last := eL, door := rfl, opened := opn }
      exact doorWalks_run K PP rfl eN ne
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

/-! ## Rows with inner cuts of all six kinds -/

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {o H' : ℝ} {N i : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {κ : MissKind}

/-- **The order of the cuts** `0, …, M` of a row.  A run of open inner cuts begins after an `out` cut, at the first end of the row, or behind a single link; it ends before an `into` cut, at the last end, or before a single link (`before`, `after`).  A single
link is a cut `one`, or a first cut `into`, or a last cut `out`.  One link serves one door: a run does not have single links at both ends (`once`), and inner runs do not stand on both sides of one single link (`lone`). -/
structure DoorAnyOrder (M : ℕ) (k : ℕ → MissKind) : Prop where
  before : ∀ i, i + 1 < M → ThreeOpen (k (i + 1)) → ThreeOpen (k i) ∨ k i = .out ∨ k i = .one ∨ (i = 0 ∧ k i = .into)
  after : ∀ i, 0 < i → i < M → ThreeOpen (k i) → ThreeOpen (k (i + 1)) ∨ k (i + 1) = .into ∨ k (i + 1) = .one ∨ (i + 1 = M ∧ k (i + 1) = .out)
  once : ∀ i j, i < j → j ≤ M → (k i = .one ∨ k i = .into) → (k j = .one ∨ k j = .out) → (∀ l, i < l → l < j → ThreeOpen (k l)) → j = i + 1
  lone : ∀ i, 0 < i → i + 2 < M → ThreeOpen (k i) → k (i + 1) = .one → ¬ ThreeOpen (k (i + 2))

/-- **The layout of a row**: that of `OneSidedMixLayout`, with the weaker condition `DoorAnyOrder` on the order of its cuts `0, …, N - 1`. -/
structure DoorAnyLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  frame : MissFrame G lo N S p q H (fun _ => o) k H'
  high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o
  two : ∀ i, 0 < i → i < N → p i ≠ q i
  order : DoorAnyOrder (N - 1) k

/-- Both conditions of `EstimatesOneSidedMix` on the order together are stronger. -/
theorem doorAny_order_mix {M : ℕ} {k : ℕ → MissKind} (h1 : ∀ i, i + 1 < M → ThreeOpen (k (i + 1)) → ThreeOpen (k i) ∨ k i = .out) (h2 : ∀ i, 0 < i → i < M → ThreeOpen (k i) → ThreeOpen (k (i + 1)) ∨ k (i + 1) = .into) : DoorAnyOrder M k := by
  refine ⟨fun i hi h => (h1 i hi h).imp id Or.inl, fun i i0 hi h => (h2 i i0 hi h).imp id Or.inl, fun i j hij hj a b c => ?_, fun i i0 hi a b => ?_⟩
  · by_contra hne
    rcases h1 i (by omega) (c (i + 1) (by omega) (by omega)) with (h | h | h) | h <;> rcases a with a | a <;> rw [a] at h <;> cases h
  · rcases h2 i i0 (by omega) a with (h | h | h) | h <;> rw [b] at h <;> cases h

omit [DecidableEq V] in
/-- Every row of `EstimatesOneSidedMix` has this layout. -/
theorem doorAny_layout_mix (X : OneSidedMixLayout G lo hi N S p q H o k H') : DoorAnyLayout G lo hi N S p q H o k H' :=
  ⟨X.frame, X.high, X.two, doorAny_order_mix (fun i hi => X.before i (by omega)) fun i i0 hi => X.after i i0 (by omega)⟩

omit [DecidableEq V] in
/-- A single link behind a part: its first node `d` and its last node `b`, and no other link in the cut. -/
theorem doorAny_single (hc : MissCut G p q i κ) (h : κ = .one ∨ κ = .out ∧ p (i + 1) = q (i + 1)) :
    ∃ d d' b, GrowthPair p q i d d' ∧ (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj d b ∧ ¬ G.Adj d' b ∧ ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → x = d ∧ y = b := by
  rcases h with rfl | ⟨rfl, e⟩
  · obtain ⟨c, c', b, b', h1, h2, h3, h4, h5, h6⟩ := hc
    refine ⟨c, c', b, h1, h2.left, h3, h5, fun x y hx hy hxy => ?_⟩
    rcases miss_port h1 hx with rfl | rfl <;> rcases miss_port h2 hy with rfl | rfl
    exacts [⟨rfl, rfl⟩, absurd hxy h4, absurd hxy h5, absurd hxy h6]
  · obtain ⟨c, c', h1, h2⟩ := hc
    refine ⟨c, c', p (i + 1), h1, Or.inl rfl, (h2 _ (Or.inl rfl)).1, (h2 _ (Or.inl rfl)).2, fun x y hx hy hxy => ⟨(miss_port h1 hx).resolve_right fun u => (h2 y hy).2 (u ▸ hxy), hy.elim id fun u => u.trans e.symm⟩⟩

/-- **A row whose runs of open cuts may also begin or end at a single link is a part**, for any number of parts (compare `OneSidedMixLayout.good`).  The numbers of the new part satisfy the same `OneSidedMixInv`, whatever the length is. -/
theorem DoorAnyLayout.good (X : DoorAnyLayout G lo hi N S p q H o k H') (hspan : OneSidedMixSpan G lo hi) (P₀ : ∀ i ≤ N, OneSidedMixGood G lo hi (S i) (p i) (q i) (H i)) : OneSidedMixGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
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
  -- from a port of part `i` to the end, if part `i` is not the beginning of open cuts
  let A : ℕ → Prop := fun i => (i + 1 < N → ¬ ThreeOpen (k i)) → ∀ b, (b = p i ∨ b = q i) → OneSidedMixBlock G lo hi o (T i) b (p N) 0
  -- from a node before part `i` to the end
  let B : ℕ → Prop := fun i => ∀ c, c ∉ T i → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
    OneSidedMixBlock G lo hi o (insert c (T i)) c (p N) (6 / 100000 * o)
  -- a run of open cuts that begins at part `i` and ends before a node
  let Q : ℕ → Prop := fun i => ∃ D h, i + D < N ∧ (∀ n < D, ThreeOpen (k (i + n))) ∧ OneSidedMixHub G p q (i + D) h ∧ (i + D + 1 < N → k (i + D) = .into)
  -- from a node before part `i` with a single link to it, if a run begins there and ends before a node
  let C : ℕ → Prop := fun i => Q i → ∀ c, c ∉ T i → ∀ d d', GrowthPair p q i d d' → G.Adj c d → ¬ G.Adj c d' → o ≤ lo s(c, d) ∧ hi s(c, d) ≤ 2 * fullCutsBand * o → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
    OneSidedMixBlock G lo hi o (insert c (T i)) c (p N) (6 / 100000 * o)
  -- from a node with links to the next part to the end
  have cont : ∀ i < N, A (i + 1) → B (i + 1) → C (i + 1) → ∀ c, (c = p i ∨ c = q i) → (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) → (i + 2 < N → ThreeOpen (k (i + 1)) → (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y) ∨ Q (i + 1)) →
      OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o) := by
    intro i hi hA hB hC c hc ⟨h, hh, hch⟩ nx
    have cS := port hi.le hc
    have cT := disj hi cS
    by_cases all : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y
    · exact hB c cT (fun y hy => ⟨all y hy, bnd hi hc hy (all y hy)⟩) fun y hy hcy => (edge cS hy hcy).2
    · obtain ⟨h', hhh⟩ := oneSided_other hh
      have no : ¬ G.Adj c h' := fun u => all fun z hz => by
        rcases miss_port hhh hz with rfl | rfl <;> assumption
      by_cases u : i + 2 < N ∧ ThreeOpen (k (i + 1))
      · exact hC ((nx u.1 u.2).resolve_left all) c cT h h' hhh hch no (bnd hi hc hh hch) fun y hy hcy => (edge cS hy hcy).2
      · exact ((hA (fun a b => u ⟨a, b⟩) h hh).hang cT hch (fun y hy hcy => (miss_port hhh (edge cS hy hcy).2).resolve_right fun e => no (e ▸ hcy)) o0 (bnd hi hc hh hch).1 (bnd hi hc hh hch).2).mono (by linarith)
  -- a piece in front of a door
  have door : ∀ i < N, ∀ {R : Finset V} {a c c'}, OneSidedMixBlock G lo hi o R a c 0 → S i ⊆ R → (∀ v ∈ R, v ∉ S i → v ∉ T i ∧ ∀ y ∈ T i, G.Adj v y → y = p i ∨ y = q i) → GrowthPair p q i c c' →
      (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c' y) → OneSidedMixBlock G lo hi o (insert c (T (i + 1))) c (p N) (6 / 100000 * o) → OneSidedMixBlock G lo hi o (R ∪ T i) a (p N) (6 / 100000 * o) := by
    intro i hi R a c c' hR hs hout hcc no hc
    have cS := port hi.le hcc.left
    have sub : ∀ {y}, y ∈ T (i + 1) → y ∈ T i := fun hy => by rw [split i hi]; exact Finset.mem_union_right _ hy
    have := hR.series hc (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
    · rw [zero_add] at this
      rwa [show R ∪ insert c (T (i + 1)) = R ∪ T i by
        ext v; rw [split i hi]; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          exacts [Or.inl h, Or.inl (hs cS), Or.inr (Or.inr h)]
        · rintro (h | h | h)
          exacts [Or.inl h, Or.inl (hs h), Or.inr (Or.inr h)]] at this
    · rcases Finset.mem_insert.1 hvT with h | h
      · exact h
      · by_cases hvS : v ∈ S i
        · exact absurd h (disj hi hvS)
        · exact absurd (sub h) (hout v hv hvS).1
    · rcases Finset.mem_insert.1 hy with h | h
      · exact Or.inr h
      · by_cases hxS : x ∈ S i
        · obtain ⟨e1, e2⟩ := edge hxS h hxy
          exact Or.inl ((miss_port hcc e1).resolve_right fun e => no y e2 (e ▸ hxy))
        · exact absurd h (disj hi (port hi.le ((hout x hx hxS).2 y (sub h) hxy)))
  -- where a run of open cuts ends: before a node, or at a door with a single link
  let J : ℕ → Prop := fun i => ∃ D, 0 < D ∧ i + D < N ∧ (∀ n < D, ThreeOpen (k (i + n))) ∧ (k (i + D) = .one ∨ k (i + D) = .out ∧ i + D + 1 = N)
  have stop : ∀ d i, i + 1 + d = N → 0 < i → (ThreeOpen (k i) ∨ k i = .into) → Q i ∨ J i := by
    intro d
    induction d with
    | zero =>
      intro i hd _ hk
      have e : p (i + 1) = q (i + 1) := by rw [show i + 1 = N by omega]; exact F.last
      obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (hk.symm.imp id fun h => ⟨h, e⟩)
      exact Or.inl ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun u => by omega⟩
    | succ d ih =>
      intro i hd i0 hk
      have more : ∀ {D}, ThreeOpen (k i) → (∀ n < D, ThreeOpen (k (i + 1 + n))) → ∀ n < D + 1, ThreeOpen (k (i + n)) := fun {D} h0 h n hn => by
        rcases n with _ | n
        · exact h0
        · rw [show i + (n + 1) = i + 1 + n by omega]; exact h n (by omega)
      rcases hk with hk | hk
      · have r : (ThreeOpen (k (i + 1)) ∨ k (i + 1) = .into) ∨ (k (i + 1) = .one ∨ k (i + 1) = .out ∧ i + 1 + 1 = N) := by
          rcases X.order.after i i0 (by omega) hk with h | h | h | ⟨h, h'⟩
          exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inl h), Or.inr (Or.inr ⟨h', by omega⟩)]
        rcases r with r | r
        · rcases ih (i + 1) (by omega) (by omega) r with ⟨D, h, a1, a2, a3, a4⟩ | ⟨D, a0, a1, a2, a3⟩
          · rw [show i + 1 + D = i + (D + 1) by omega] at a1 a3 a4
            exact Or.inl ⟨D + 1, h, a1, more hk a2, a3, a4⟩
          · rw [show i + 1 + D = i + (D + 1) by omega] at a1 a3
            exact Or.inr ⟨D + 1, by omega, a1, more hk a2, a3⟩
        · exact Or.inr ⟨1, one_pos, by omega, fun n hn => by obtain rfl : n = 0 := by omega
                                                             exact hk, r⟩
      · obtain ⟨h, hh⟩ := oneSidedMix_hub (F.cut i (by omega)) (Or.inl hk)
        exact Or.inl ⟨0, h, by omega, fun n hn => absurd hn (Nat.not_lt_zero n), hh, fun _ => hk⟩
  -- behind a single link a run ends before a node
  have ends : ∀ i, i + 2 < N → (k i = .one ∨ k i = .into) → ThreeOpen (k (i + 1)) → Q (i + 1) := fun i hi hk ho => by
    refine (stop (N - (i + 2)) (i + 1) (by omega) (Nat.succ_pos i) (Or.inl ho)).resolve_right fun ⟨D, a0, a1, a2, a3⟩ => ?_
    have := X.order.once i (i + 1 + D) (by omega) (by omega) hk (a3.imp id And.left) fun l l1 l2 => by
      have := a2 (l - (i + 1)) (by omega)
      rwa [show i + 1 + (l - (i + 1)) = l by omega] at this
    omega
  -- after an inner `into` cut there is no run
  have next : ∀ i, 0 < i → i < N → (i + 1 < N → k i = .into) → i + 1 + 1 < N → ¬ ThreeOpen (k (i + 1)) := fun i i0 hi hk u v => by
    have a := hk (by omega)
    rcases X.order.before i (by omega) v with (h | h | h) | h | h | h
    · rw [a] at h; cases h
    · rw [a] at h; cases h
    · rw [a] at h; cases h
    · rw [a] at h; cases h
    · rw [a] at h; cases h
    · omega
  have up : ∀ {i j v}, i ≤ j → v ∈ T j → v ∈ T i := fun hij hv => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv
    exact (hT _ _).2 ⟨l, by omega, b2, b3⟩
  have away : ∀ {i j v}, i < j → i ≤ N → v ∈ S i → v ∉ T j := fun hij hi hv hv' => by
    obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hv'
    exact Finset.disjoint_left.1 (F.apart _ hi l b2 (by omega)) hv b3
  -- a run between the node `c` before part `i` and the node `h` behind it, and then on from `h`
  have glue : ∀ {i D c h}, i + D < N → c ∉ T i → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → (h = p (i + D + 1) ∨ h = q (i + D + 1)) →
      (∀ x y, (x = p (i + D) ∨ x = q (i + D)) → (y = p (i + D + 1) ∨ y = q (i + D + 1)) → G.Adj x y → y = h) →
      (∀ E : Finset V, (∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h) → OneSidedMixBlock G lo hi o E c h (6 / 100000 * o)) → OneSidedMixBlock G lo hi o (T (i + D + 1)) h (p N) 0 →
      OneSidedMixBlock G lo hi o (insert c (T i)) c (p N) (6 / 100000 * o) := by
    intro i D c h a1 h0 h2 hh onl hR hA
    have hhS : h ∈ S (i + D + 1) := port a1 hh
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    obtain ⟨E, hE⟩ : ∃ E : Finset V, ∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h :=
      ⟨insert c (insert h ((Finset.range (D + 1)).biUnion fun n => S (i + n))), fun v => by simp; exact or_congr_right or_comm⟩
    have := (hR E hE).series hA (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
    · rw [add_zero] at this
      rwa [show E ∪ T (i + D + 1) = insert c (T i) by
        ext v
        rw [Finset.mem_union, hE, Finset.mem_insert]
        constructor
        · rintro ((u | ⟨n, hn, u⟩ | rfl) | u)
          exacts [Or.inl u, Or.inr ((hT _ _).2 ⟨i + n, by omega, by omega, u⟩), Or.inr (up (by omega) hhT), Or.inr (up (by omega) u)]
        · rintro (u | u)
          · exact Or.inl (Or.inl u)
          · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 u
            by_cases hl : l ≤ i + D
            · exact Or.inl (Or.inr (Or.inl ⟨l - i, by omega, by rwa [show i + (l - i) = l by omega]⟩))
            · exact Or.inr ((hT _ _).2 ⟨l, by omega, b2, b3⟩)] at this
    · rcases (hE v).1 hv with rfl | ⟨n, hn, u⟩ | u
      exacts [absurd (up (by omega) hvT) h0, absurd hvT (away (by omega) (by omega) u), u]
    · rcases (hE x).1 hx with rfl | ⟨n, hn, u⟩ | u
      · exact absurd hy (away (by omega) (by omega) (port (by omega) (h2 y (up (by omega) hy) hxy)))
      · obtain ⟨l, b1, b2, b3⟩ := (hT _ _).1 hy
        obtain ⟨e, e1, e2⟩ := F.only (i + n) l (by omega) b2 x u y b3 hxy
        obtain rfl : n = D := by omega
        obtain rfl : l = i + n + 1 := by omega
        exact Or.inr (onl x y e1 e2 hxy)
      · exact Or.inl u
  -- a run that ends before a node, from a node `c` with links to both ports or to one
  have ahead : ∀ {i D c h}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → OneSidedMixHub G p q (i + D) h → c ∉ T i → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
      ((∀ y, (y = p i ∨ y = q i) → G.Adj c y) ∨ ∃ d d', GrowthPair p q i d d' ∧ G.Adj c d ∧ ¬ G.Adj c d') → (∀ y, (y = p i ∨ y = q i) → G.Adj c y → o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = h) → OneSidedMixBlock G lo hi o E c h (6 / 100000 * o) := by
    intro i D c h i0 a1 a2 a3 h0 h2 c1 lim E hE
    have hhS : h ∈ S (i + D + 1) := port a1 a3.1
    have hhT : h ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hhS⟩
    refine doorAny_run (S := fun n => S (i + n)) (p := fun n => p (i + n)) (q := fun n => q (i + n)) (k := fun n => k (i + n)) o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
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
  -- a run that ends at a door, read from the node `b` behind its single link
  have astern : ∀ {i D c d d' b}, 0 < i → i + D < N → (∀ n < D, ThreeOpen (k (i + n))) → GrowthPair p q (i + D) d d' → (b = p (i + D + 1) ∨ b = q (i + D + 1)) → G.Adj d b → ¬ G.Adj d' b → c ∉ T i →
      (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 2 * fullCutsBand * o) →
      ∀ E : Finset V, (∀ v, v ∈ E ↔ v = c ∨ (∃ n ≤ D, v ∈ S (i + n)) ∨ v = b) → OneSidedMixBlock G lo hi o E c b (6 / 100000 * o) := by
    intro i D c d d' b i0 a1 a2 hdd hb hdb hdb' h0 h2 lim E hE
    have hbS : b ∈ S (i + D + 1) := port a1 hb
    have hbT : b ∈ T (i + D + 1) := (hT _ _).2 ⟨_, le_rfl, a1, hbS⟩
    have eq0 : i + (D - D) = i := by omega
    refine (doorAny_run (D := D) (S := fun n => S (i + (D - n))) (p := fun n => p (i + (D - n))) (q := fun n => q (i + (D - n))) (k := fun n => (k (i + (D - 1 - n))).rev) o0 (fun n hn => P _ (by omega)) (fun n hn => X.two _ (by omega) (by omega))
      (fun n hn => ?_) (fun n hn => threeOpen_rev (a2 _ (by omega))) (fun n hn x y hx hy hxy => ?_) (fun a b hab hb => F.apart _ (by omega) _ (by omega) (by omega))
      (fun a b hab hb x hx y hy hxy => ?_) (fun e => h0 (by rw [← e]; exact up (by omega) hbT)) (fun u => ?_) (fun n hn u => away (by omega) (by omega) u hbT) (fun n hn u => h0 ((hT _ _).2 ⟨i + (D - n), by omega, by omega, u⟩))
      (Or.inr ⟨d, d', hdd, hdb.symm, fun u => hdb' u.symm⟩) (fun n hn y hy hby => ?_) (fun x hx => ?_) (fun n hn x hx hxc => ?_) (c := b) (h := c) (E := E) fun v => ?_).flip
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      exact doorAny_cut_rev (F.cut (i + (D - 1 - n)) (by omega)) (congrArg p e) (congrArg q e) (congrArg p e') (congrArg q e')
    · have e : i + (D - n) = i + (D - 1 - n) + 1 := by omega
      have e' : i + (D - (n + 1)) = i + (D - 1 - n) := by omega
      simp only [e, e'] at hx hy
      rw [Sym2.eq_swap]; exact bnd (by omega) hy hx hxy.symm
    · obtain ⟨e, e1, e2⟩ := F.only (i + (D - b)) (i + (D - a)) (by omega) (by omega) y hy x hx hxy.symm
      exact ⟨by omega, e2, e1⟩
    · exact away (by omega) (by omega) (port (by omega) (h2 b (up (by omega) hbT) u.symm)) hbT
    · obtain ⟨e, e1, e2⟩ := F.only (i + (D - n)) (i + D + 1) (by omega) a1 y hy b hbS hby.symm
      obtain rfl : n = 0 := by omega
      rw [Sym2.eq_swap]
      exact ⟨rfl, e1, bnd (i := i + D) a1 e1 e2 hby.symm⟩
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
      constructor
      · rintro (u | ⟨n, hn, u⟩ | u)
        exacts [Or.inr (Or.inr u), Or.inr (Or.inl ⟨D - n, by omega, by rwa [show D - (D - n) = n by omega]⟩), Or.inl u]
      · rintro (u | ⟨n, hn, u⟩ | u)
        exacts [Or.inr (Or.inr u), Or.inr (Or.inl ⟨D - n, by omega, u⟩), Or.inl u]
  have main : ∀ d i, N ≤ i + d → i ≤ N → 0 < i → A i ∧ B i ∧ C i := by
    intro d
    induction d with
    | zero =>
      intro i hd hle _
      obtain rfl : i = N := by omega
      have e := F.last
      have one : ∀ {b}, (b = p i ∨ b = q i) → b = p i := fun h => h.elim id fun h => h.trans e.symm
      have PN : OneSidedMixBlock G lo hi o (T i) (p i) (p i) 0 := by
        have := (P i le_rfl).block le_rfl o0.le
        rw [← e] at this
        rwa [last]
      exact ⟨fun _ b hb => one hb ▸ PN, fun c hc h1 h2 => (PN.hang hc (h1 _ (Or.inl rfl)).1 (fun y hy h => one (h2 y hy h)) o0 (h1 _ (Or.inl rfl)).2.1 (h1 _ (Or.inl rfl)).2.2).mono (by linarith), fun ⟨D, _, u, _⟩ => by omega⟩
    | succ d ih =>
      intro i hd hle i0
      rcases Nat.lt_or_ge i N with hiN | hiN
      swap
      · exact ih i (by omega) hle i0
      obtain ⟨hA, hB, hC⟩ := ih (i + 1) (by omega) (by omega) (by omega)
      have ne : ∀ {a a'}, GrowthPair p q i a a' → a ≠ a' := fun h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [X.two i i0 hiN, (X.two i i0 hiN).symm]
      have hsub : S i ⊆ T i := by rw [split i hiN]; exact Finset.subset_union_left
      have uni : ∀ {c}, insert c (S i) ∪ T i = insert c (T i) := fun {c} => by rw [Finset.insert_union, Finset.union_eq_right.2 hsub]
      have kinds : (k i = .out ∨ k i = .one) ∨ (ThreeOpen (k i) ∨ k i = .into) := by
        unfold ThreeOpen; cases k i <;> simp
      refine and_assoc.1 ⟨?_, fun ⟨D, h, a1, a2, a3, a4⟩ c h0 d d' hdd g1 g2 lim h2 => ?_⟩
      swap
      · refine glue a1 h0 h2 a3.1 a3.2.2 (ahead i0 a1 a2 a3 h0 h2 (Or.inr ⟨d, d', hdd, g1, g2⟩) fun y hy hcy => ?_) ((ih (i + D + 1) (by omega) a1 (by omega)).1 (next (i + D) (by omega) a1 a4) h a3.1)
        rcases miss_port hdd hy with rfl | rfl
        exacts [lim, absurd hcy g2]
      rcases kinds with hk | hk
      · -- the part has a door
        obtain ⟨c, c', hcc, hy, no, out⟩ := oneSidedMix_door (F.cut i hiN) hk
        have K := cont i hiN hA hB hC c hcc.left hy fun u v => hk.elim (fun e => Or.inl (out e)) fun e => Or.inr (ends i u (Or.inl e) v)
        refine ⟨fun _ b hb => ?_, fun c₀ h0 h1 h2 => ?_⟩
        · have R : OneSidedMixBlock G lo hi o (S i) b c 0 := by
            rcases miss_port hcc hb with rfl | rfl
            exacts [((P' i hiN.le hcc).block le_rfl o0.le).close hspan o0, (P' i hiN.le (miss_swap hcc)).block le_rfl o0.le]
          have := door i hiN R subset_rfl (fun v h1 h2 => absurd h1 h2) hcc no K
          rw [Finset.union_eq_right.2 hsub] at this
          exact this.mono (by linarith)
        · have R := (P' i hiN.le hcc).fan (c := c₀) le_rfl (fun h => h0 (hsub h)) (ne hcc) (h1 _ hcc.left).1 (h1 _ hcc.right).1 (fun y hy h => miss_port hcc (h2 y (hsub hy) h)) o0 fun y hy => (h1 y (by
            rcases hy with rfl | rfl
            exacts [hcc.left, hcc.right])).2
          have := door i hiN R (Finset.subset_insert _ _) (fun v hv hn => by
            obtain rfl := (Finset.mem_insert.1 hv).resolve_right hn
            exact ⟨h0, h2⟩) hcc no K
          rwa [uni] at this
      · refine ⟨fun hn b hb => ?_, fun c h0 h1 h2 => ?_⟩
        · -- all links lead to one node of the next part
          obtain ⟨h, hh, all, onl⟩ : ∃ h, OneSidedMixHub G p q i h := by
            refine oneSidedMix_hub (F.cut i hiN) (hk.symm.imp id fun u => ⟨u, ?_⟩)
            have : i + 1 = N := by by_contra v; exact hn (by omega) u
            rw [this]; exact F.last
          have hhT : h ∈ T (i + 1) := (hT _ _).2 ⟨i + 1, le_rfl, hiN, port hiN hh⟩
          have hhS : h ∉ S i := fun h => disj hiN h hhT
          obtain ⟨b', hbb⟩ := oneSided_other hb
          have R := (P' i hiN.le hbb).fan (c := h) le_rfl hhS (ne hbb) (all _ hbb.left).symm (all _ hbb.right).symm (fun y hy hyh => miss_port hbb (edge hy hhT hyh.symm).1) o0 fun y hy => by
            have hy' : y = p i ∨ y = q i := by
              rcases hy with rfl | rfl
              exacts [hbb.left, hbb.right]
            rw [Sym2.eq_swap]; exact bnd hiN hy' hh (all y hy')
          have := R.flip.series (hA (next i i0 hiN fun u => hk.resolve_left (hn u)) h hh) (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
          · rw [zero_add] at this
            rwa [show insert h (S i) ∪ T (i + 1) = T i by rw [split i hiN, Finset.insert_union, Finset.insert_eq_self.2 (Finset.mem_union_right _ hhT)]] at this
          · exact (Finset.mem_insert.1 hv).resolve_right fun u => disj hiN u hvT
          · rcases Finset.mem_insert.1 hx with u | u
            · exact Or.inl u
            · obtain ⟨e1, e2⟩ := edge u hy hxy
              exact Or.inr (onl x y e1 e2 hxy)
        · -- a run of open cuts, or a single part between two nodes
          rcases stop (N - (i + 1)) i (by omega) i0 hk with ⟨D, h, a1, a2, a3, a4⟩ | ⟨D, a0, a1, a2, a3⟩
          · exact glue a1 h0 h2 a3.1 a3.2.2 (ahead i0 a1 a2 a3 h0 h2 (Or.inl fun y hy => (h1 y hy).1) fun y hy _ => (h1 y hy).2) ((ih (i + D + 1) (by omega) a1 (by omega)).1 (next (i + D) (by omega) a1 a4) h a3.1)
          · obtain ⟨d, d', b, g1, g2, g3, g4, g5⟩ := doorAny_single (F.cut (i + D) a1) (a3.imp id fun u => ⟨u.1, by rw [u.2]; exact F.last⟩)
            refine glue a1 h0 h2 g2 (fun x y hx hy hxy => (g5 x y hx hy hxy).2) (astern i0 a1 a2 g1 g2 g3 g4 h0 h2 h1) ((ih (i + D + 1) (by omega) a1 (by omega)).1 (fun u v => ?_) b g2)
            have e := a3.resolve_right fun w => by omega
            have := X.order.lone (i + D - 1) (by omega) (by omega) (by have := a2 (D - 1) (by omega); rwa [show i + (D - 1) = i + D - 1 by omega] at this) (by rwa [show i + D - 1 + 1 = i + D by omega])
            rw [show i + D - 1 + 2 = i + D + 1 by omega] at this
            exact this v
  -- the first part has one port only
  have N0 := F.some
  obtain ⟨hA, hB, hC⟩ := main N 1 (by omega) (by omega) one_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := oneSidedNest_some (F.cut 0 N0)
  have e0 := F.first
  have one : ∀ {x}, (x = p 0 ∨ x = q 0) → x = p 0 := fun h => h.elim id fun h => h.trans e0.symm
  have K := cont 0 N0 hA hB hC (p 0) (Or.inl rfl) ⟨y, hy, one hx ▸ hxy⟩ fun u v => by
    rcases X.order.before 0 (by omega) v with h | h | h | ⟨-, h⟩
    exacts [Or.inl (oneSidedMix_first (F.cut 0 N0) e0 (Or.inl h)), Or.inl (oneSidedMix_first (F.cut 0 N0) e0 (Or.inr h)), Or.inr (ends 0 u (Or.inl h) v), Or.inr (ends 0 u (Or.inr h) v)]
  have P0 := (P 0 N0.le).block le_rfl o0.le
  rw [← e0] at P0
  have R := P0.series K (fun v hv hvT => (Finset.mem_insert.1 hvT).resolve_right (disj N0 hv)) fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hy with h | h
    exacts [Or.inr h, Or.inl (one (edge hx h hxy).1)]
  rw [show S 0 ∪ insert (p 0) (T (0 + 1)) = growthNodes N S by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, hT, growthNodes, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (h | rfl | ⟨j, -, h2, h3⟩)
      exacts [⟨0, by omega, h⟩, ⟨0, by omega, P0.mem.1⟩, ⟨j, by omega, h3⟩]
    · rintro ⟨j, h1, h2⟩
      rcases Nat.eq_zero_or_pos j with rfl | h
      exacts [Or.inl h2, Or.inr (Or.inr ⟨j, by omega, by omega, h2⟩)]] at R
  exact (R.mono (by linarith)).good cap

end Row

/-! ## Nested rows, and the strategy -/

section Nest

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {H : ℝ} {S : Finset V} {p q : V}

/-- **Rows with inner cuts of all six kinds, nested to any depth.**  A part is a single node, or a row (`DoorAnyLayout`) of any number of parts; it may be read from its other end.  A single link is a row with one cut.  `H` is what a cut beside the part weighs
at least. -/
inductive DoorAnyNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : DoorAnyNest G lo hi {v} v v H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : DoorAnyNest G lo hi S p q H) : DoorAnyNest G lo hi S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorAnyLayout G lo hi N S p q H o k H') (h : ∀ i, i ≤ N → DoorAnyNest G lo hi (S i) (p i) (q i) (H i)) :
      DoorAnyNest G lo hi (growthNodes N S) (p 0) (p N) H'

/-- **Nested rows are parts, with one invariant** (`OneSidedMixInv`), whatever the kinds, the lengths and the depth are. -/
theorem DoorAnyNest.good (hs : OneSidedMixSpan G lo hi) (h : DoorAnyNest G lo hi S p q H) : OneSidedMixGood G lo hi S p q H := by
  induction h with
  | node v hH => exact oneSidedMix_node v hH
  | flip _ ih => exact ih.flip
  | row X _ ih => exact X.good hs ih

theorem DoorAnyNest.mem (h : DoorAnyNest G lo hi S p q H) : p ∈ S ∧ q ∈ S := by
  induction h with
  | node v => simp
  | flip _ ih => exact ih.symm
  | @row N S p q H o k H' X h ih => exact ⟨growth_sub (Nat.zero_le N) S (ih 0 (Nat.zero_le N)).1, growth_sub le_rfl S (ih N le_rfl).1⟩

omit [DecidableEq V] in
/-- The layout as one of `EstimatesOneSided`, with parts that cost nothing. -/
theorem DoorAnyLayout.old {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : DoorAnyLayout G lo hi N S p q H o k H') :
    OneSidedLayout G lo hi N S p q (fun _ => 0) (fun _ => 0) H (fun _ => o) (fun _ => 2 * fullCutsBand * o) k H' := by
  have o0 : 0 < o := X.frame.pos 0 X.frame.some
  have b : 2 * o ≤ 2 * fullCutsBand * o ∧ 2 * fullCutsBand * o ≤ 201 / 100 * o := by unfold fullCutsBand; constructor <;> linarith
  exact ⟨X.frame, fun _ _ => ⟨by linarith, by linarith⟩, X.high, fun _ _ => Or.inl (by linarith), fun _ _ => Or.inl (by linarith)⟩

/-- A copy of nested rows inside another graph. -/
theorem DoorAnyNest.copy (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} (h : DoorAnyNest G lo hi S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → DoorAnyNest G' lo' hi' (S.map f) (f p) (f q) H := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H o k H' X h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact DoorAnyNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, fun i h0 h1 e => X.two i h0 h1 (f.injective e), X.order⟩
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Nest

section Rule

variable {I : Instance}

/-- The graph with its announced intervals consists of nested rows of this file from `s` to `t`, and every interval is `[ℓ, u]` with `u ≤ 201/100 ℓ`. -/
def DoorAnyNested (K : Known) : Prop := OneSidedMixSpan K.G K.lo K.hi ∧ ∃ H, DoorAnyNest K.G K.lo K.hi Finset.univ K.s K.t H

theorem doorAny_global {K : Known} (h : DoorAnyNested K) : ∃ T, ModesGlobal K oneSidedMixRatio T := by
  obtain ⟨hs, H, h⟩ := h
  obtain ⟨T, hT⟩ := (h.good hs).plan
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Rows with inner cuts of all six kinds, nested to any depth**: `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights, all lengths and all depths. -/
theorem doorAny_nested (h : DoorAnyNested I.known) : ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  ((fullCutsRule_of_plan I).2.2 (fullCuts_global_mono oneSidedMix_ratio.2.2 (doorAny_global h))).trans (min_le_right _ _)

/-- **No family of these instances, or of those of `EstimatesOneSidedNest`, proves row E2 at `ϑ = 2`**: a bound that some of them force on every strategy is at most `2 - 1/(1.5 · 10^11)`. -/
theorem doorAny_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (DoorAnyNested I.known ∨ OneSidedNestAll I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, h1, h2⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h2.trans (h1.elim doorAny_nested oneSidedNest_all)

end Rule

/-! ## The instances exist -/

/-- **A good box** beside cuts of weight `o`: nested rows of this file, all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`, and two ports. -/
def DoorAnyBox (X : GrowthBox) (o : ℝ) : Prop :=
  @DoorAnyNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) o ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

/-- **The kinds of the cuts** `0, …, M` in a row of `M` boxes.  Each inner cut may have any of the six kinds; the first and the last cut may be full, the first also `into`, the last also `out`.  The order is that of `DoorAnyOrder`. -/
structure DoorAnyPattern (M : ℕ) (κ : ℕ → MissKind) : Prop where
  kind : ∀ i ≤ M, κ i = .full ∨ (κ i = .into ∧ i < M) ∨ (κ i = .out ∧ 1 ≤ i) ∨ (1 ≤ i ∧ i < M)
  order : DoorAnyOrder M κ

/-- Every pattern of `EstimatesOneSidedMix` is allowed. -/
theorem doorAny_pattern_mix {M : ℕ} {κ : ℕ → MissKind} (h : OneSidedMixPattern M κ) : DoorAnyPattern M κ := ⟨h.kind, doorAny_order_mix h.before h.after⟩

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- **A row of good boxes is good**, for every pattern and every length, if the next cuts weigh at least `9/5` as much. -/
theorem doorAny_box {o o' : ℝ} (h : ∀ j, DoorAnyBox (X j) o) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorAnyPattern M κ)
    (ho : 9 / 5 * o ≤ o') : DoorAnyBox (missBox X o c κ) o' := by
  have co : ∀ e, o ≤ c e * o ∧ c e * o ≤ fullCutsBand * o := fun e => ⟨le_mul_of_one_le_left h0.le (hc e).1, mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  refine ⟨?_, fun u v huv => ?_, fun h => by cases h⟩
  swap
  · show 0 < mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ∧ mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ≤ mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ∧
      mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ≤ 2 * mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v)
    rcases miss_adj_sub (show missAdj X κ u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
    · rw [mixedGlue_in, mixedGlue_in]; exact (h j).2.1 x y hxy
    · have ne : growthPos u ≠ growthPos v := by omega
      rw [mixedGlue_out _ _ ne, mixedGlue_out _ _ ne]
      have := (co s(u, v)).1
      exact ⟨by linarith, by linarith, le_rfl⟩
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let G : SimpleGraph (GrowthSum X) := (missBox X o c κ).G
  let l : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).lo) fun e => c e * o
  let u' : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * o)
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have parts : ∀ i ≤ M + 1, DoorAnyNest G l u' (S i) (firstDoor X false i) (firstDoor X true i) o := fun i hi => by
    rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
    · have e : S 0 = {Sum.inl false} := by
        ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
      rw [e]; exact .node _ h0.le
    · have e : S (M + 1) = {Sum.inl true} := by
        ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
      rw [e, firstLinks_door_last, firstLinks_door_last]; exact .node _ h0.le
    · let fj := (X j).fin
      let dj := (X j).dec
      let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
      have hz := (h j).1.copy f (G' := G) (lo' := l) (hi' := u') fun x _ y _ => by
        refine ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, fun _ => ⟨mixedGlue_in _ _ j x y, mixedGlue_in _ _ j x y⟩⟩
        rcases miss_adj_sub (show missAdj X κ _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
        · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
          have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
          cases e1; cases e2; exact e3
        · have : growthPos (f x) = growthPos (f y) := rfl
          omega
      have e : S (j + 1) = Finset.univ.map f := by
        ext u
        simp only [hS, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rcases u with (_ | _) | ⟨j', x⟩ <;> intro hu
          · exact absurd hu (by simp [growthPos])
          · exact absurd hu (by have := j.isLt; simp only [growthPos]; omega)
          · obtain rfl : j' = j := Fin.ext (by simpa [growthPos] using hu)
            exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; rfl
      rw [e, firstLinks_door_box, firstLinks_door_box]; exact hz
  have base := (firstLinks_box_layout h0 (H := fun _ => o) (fun _ _ => le_rfl) (fun i _ => hS i) (g := (growthRow X o).G) (l := (growthRow X o).lo) (u' := (growthRow X o).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have pos : ∀ {i x y}, i < M + 1 → (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) → growthPos x ≠ growthPos y := fun {i x y} hi hx hy => by
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    omega
  have K : DoorAnyLayout G l u' (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o) o κ o' := by
    refine ⟨⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi => miss_box_cut_of hκ.kind (fun j => (h j).2.2) (fun _ _ => Iff.rfl) (Nat.le_of_lt_succ hi),
      fun i hi x y hx hy _ => ?_, base.apart, fun i j hij hj x hx y hy hxy => base.only i j hij hj x hx y hy (miss_adj_sub hxy), base.heavy, fun _ _ => ho⟩,
      fun i hi x y hx hy _ => ?_, fun i i0 i1 e => ?_, hκ.order⟩
    · rw [show l s(x, y) = c s(x, y) * o from mixedGlue_out _ _ (pos hi hx hy)]
      exact (co _).1
    · rw [show u' s(x, y) = 2 * (c s(x, y) * o) from mixedGlue_out _ _ (pos hi hx hy)]
      linarith [(co s(x, y)).2]
    · exact absurd (miss_door_inj (fun j => (h j).2.2) i0 (by omega) e) (by simp)
  have := DoorAnyNest.row K parts
  rwa [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this

end Boxes

theorem DoorAnyBox.flip {X : GrowthBox} {o : ℝ} (h : DoorAnyBox X o) : DoorAnyBox (oneSidedFlip X) o := by
  let _ : DecidableEq (oneSidedFlip X).V := X.dec
  let _ : Fintype (oneSidedFlip X).V := X.fin
  exact ⟨DoorAnyNest.flip h.1, h.2.1, h.2.2.symm⟩

/-- A copy of a good box consists of nested rows. -/
theorem DoorAnyBox.chain {X : GrowthBox} {o : ℝ} (h : DoorAnyBox X o) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    OneSidedMixSpan G lo hi ∧ DoorAnyNest G lo hi Finset.univ (e (X.port false)) (e (X.port true)) o := by
  let fX := X.fin
  let dX := X.dec
  refine ⟨fun a b hab => ?_, by simpa using h.1.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨a1, a2, a3⟩ := h.2.1 a b ((h1 a b).1 hab)
  rw [(h2 a b).1, (h2 a b).2]
  exact ⟨a1, a2, by linarith⟩

/-- A copy of a good box is an instance of this file. -/
theorem DoorAnyBox.nested {X : GrowthBox} {o : ℝ} (h : DoorAnyBox X o) {K : Known} (hK : FirstCopy X K) : DoorAnyNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold DoorAnyNested
  rw [h3, h4]
  obtain ⟨a, b⟩ := h.chain e h1 h2
  exact ⟨a, o, b⟩

/-- **Every good box is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]` (compare `RowLengthsGood.known`). -/
theorem DoorAnyBox.known {X : GrowthBox} {o : ℝ} (h : DoorAnyBox X o) (h2 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) : ∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 := by
  let fX := X.fin
  let e : X.V ≃ Fin (Fintype.card X.V) := Fintype.equivFin X.V
  let G' : SimpleGraph (Fin (Fintype.card X.V)) := X.G.comap e.symm
  let lo' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.lo (E.map e.symm)
  let hi' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.hi (E.map e.symm)
  have hG : ∀ a b, G'.Adj (e a) (e b) ↔ X.G.Adj a b := fun a b => by simp [G']
  have hl : ∀ a b, lo' s(e a, e b) = X.lo s(a, b) ∧ hi' s(e a, e b) = X.hi s(a, b) := fun a b => by simp [lo', hi']
  have hE : ∀ E ∈ G'.edgeSet, 0 < lo' E ∧ lo' E ≤ hi' E ∧ hi' E ≤ 2 * lo' E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact h.2.1 (e.symm a) (e.symm b) hE
  obtain ⟨hs, hN⟩ := h.chain e hG hl
  obtain ⟨T, hT⟩ := (hN.good hs).plan
  have hT := hT.tour fun _ => 0
  have hconn : G'.Connected := by
    have hr : ∀ v, G'.Reachable (e (X.port false)) v := fun v => by
      match hl' : T fun _ => 0, hT with
      | [], hT => simpa using hT.head
      | x :: l, hT =>
        obtain rfl : x = e (X.port false) := by simpa using hT.head
        exact EstimatesLower.reachable_of_chain l _ (hT.chain.imp fun _ _ h => h.1) v ((hT.mem v).2 (Finset.mem_univ v))
    have : Nonempty (Fin (Fintype.card X.V)) := ⟨e (X.port false)⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  let K : Known :=
    { n := Fintype.card X.V
      G := G'
      connected := hconn
      lo := lo'
      hi := hi'
      lo_pos := fun E h => (hE E h).1
      lo_le_hi := fun E h => (hE E h).2.1
      s := e (X.port false)
      t := e (X.port true)
      s_ne_t := fun a => h.2.2 (e.injective a) }
  obtain ⟨a, b, h1, h2⟩ := h2
  have h3 : s(e a, e b) ∈ K.G.edgeSet := (hG a b).2 h1
  refine ⟨K, ⟨e, hG, hl, rfl, rfl⟩, le_antisymm ?_ ?_⟩
  · have : Nonempty K.G.edgeSet := ⟨⟨_, h3⟩⟩
    exact ciSup_le fun E => (div_le_iff₀ (hE E.1 E.2).1).2 (hE E.1 E.2).2.2
  · have h4 := hi_le_vartheta_mul K h3
    rw [show K.hi s(e a, e b) = 2 * K.lo s(e a, e b) from ((hl a b).2.trans h2).trans (congrArg _ (hl a b).1.symm)] at h4
    exact le_of_mul_le_mul_right h4 (hE _ h3).1

/-! ### Trees of rows, and levels -/

/-- **Trees of rows with cuts of all six kinds.**  `DoorAnyTree o' X`: the box `X` may stand beside cuts of weight `o'`.  A box is a row of any number `M` of boxes (`M = 0`: a single link), which may have different lengths, depths and weights; its cuts
have the weight `o` with `9/5 o ≤ o'`, and any `DoorAnyPattern`.  Every link has a lower end of its own in `[o, (1 + 10^-10) o]`, and twice that as upper end.  A box may be read from its other end. -/
inductive DoorAnyTree : ℝ → GrowthBox → Prop
  | flip {o : ℝ} {X : GrowthBox} (h : DoorAnyTree o X) : DoorAnyTree o (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ} (h0 : 0 < o) (h : ∀ j, DoorAnyTree o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorAnyPattern M κ)
      (ho : 9 / 5 * o ≤ o') : DoorAnyTree o' (missBox X o c κ)

theorem DoorAnyTree.good {o : ℝ} {X : GrowthBox} (h : DoorAnyTree o X) : DoorAnyBox X o := by
  induction h with
  | flip _ ih => exact ih.flip
  | row h0 _ hc hκ ho ih => exact doorAny_box ih h0 hc hκ ho

/-- **Rows with inner cuts of all six kinds, nested to any depth, of any lengths, with growth at least `9/5`.**  The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorAny_tree {o : ℝ} {X : GrowthBox} (h : DoorAnyTree o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  exact ⟨h.good.known link, fun I hI => doorAny_nested (h.good.nested hI)⟩

/-- **Every tree of `EstimatesOneSidedMix` is a tree of this file.** -/
theorem doorAny_tree_mix {o : ℝ} {X : GrowthBox} (h : OneSidedMixTree o X) : DoorAnyTree o X := by
  induction h with
  | flip _ ih => exact .flip ih
  | row h0 _ hc hκ ho ih => exact .row h0 ih hc (doorAny_pattern_mix hκ) ho

/-- **Levels.**  Level `0` is a single link `[1, 2]`.  A box of level `n + 1` is a row of any number `M ≥ 1` of boxes of level `n`, which may differ, with cuts of weight `o n`; each row has its own length and its own pattern. -/
inductive DoorAnyLevels (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : DoorAnyLevels o 0 oneSidedBase
  | flip {n : ℕ} {X : GrowthBox} (h : DoorAnyLevels o n X) : DoorAnyLevels o n (oneSidedFlip X)
  | succ {n M : ℕ} (hM : 1 ≤ M) {X : Fin M → GrowthBox} (h : ∀ j, DoorAnyLevels o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {κ : ℕ → MissKind} (hκ : DoorAnyPattern M κ) :
      DoorAnyLevels o (n + 1) (missBox X (o n) c κ)

section Levels

variable {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox}

theorem DoorAnyLevels.tree (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (h : DoorAnyLevels o n X) : DoorAnyTree (o n) X := by
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) (doorAny_pattern_mix (oneSidedMix_pattern_open fun _ _ => Or.inl rfl)) (by linarith)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (rowLengths_pos h0 h1 n) ih hc hκ (h1 n)

theorem doorAny_card (h : DoorAnyLevels o n X) : n + 2 ≤ Nat.card X.V := by
  have fin : ∀ X : GrowthBox, Finite X.V := fun X => let _ := X.fin; Finite.of_fintype _
  have h2 : Nat.card Bool = 2 := by simp
  induction h with
  | zero =>
    have := fin oneSidedBase
    have h := Nat.card_le_card_of_injective (β := oneSidedBase.V) (Sum.inl : Bool → GrowthSum _) Sum.inl_injective
    omega
  | flip _ ih => exact ih
  | @succ n M hM X h c hc k hk ih =>
    have := fin (missBox X (o n) c k)
    have := fin (X ⟨0, hM⟩)
    let f : Bool ⊕ (X ⟨0, hM⟩).V → GrowthSum X := Sum.map id fun x => ⟨⟨0, hM⟩, x⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => by simpa using h
    have h := Nat.card_le_card_of_injective (β := (missBox X (o n) c k).V) f hf
    rw [Nat.card_sum] at h
    have := ih ⟨0, hM⟩
    omega

/-- **Levels**: any depth, rows of any lengths, any growth `≥ 9/5`.  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` for all true weights. -/
theorem doorAny_levels (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (h : DoorAnyLevels o n X) : FullCutsSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := doorAny_tree (h.tree h0 h1)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  have := doorAny_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **All lengths and all patterns occur side by side, at every depth**: for any lengths `ℓ 0, …, ℓ (M - 1) ≥ 1`, any pattern `r j` in row `j` and any pattern `κ` of the cuts between the rows, there is a box of level `n + 2` with these rows as its boxes.  It is
solved, and its cuts have the kinds `κ`. -/
theorem doorAny_exists (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (ℓ : Fin M → ℕ) (hℓ : ∀ j, 1 ≤ ℓ j) (r : Fin M → ℕ → MissKind) (hr : ∀ j, DoorAnyPattern (ℓ j) (r j))
    {κ : ℕ → MissKind} (hκ : DoorAnyPattern M κ) :
    ∃ Y : ∀ j, Fin (ℓ j) → GrowthBox, (∀ j i, DoorAnyLevels o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) (r j)) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) (r j)) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) := by
  have ex : ∀ n, ∃ X, DoorAnyLevels o n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ le_rfl (X := fun _ : Fin 1 => X) (fun _ => hX) (c := fun _ => 1) (fun _ => rowLengths_one) (doorAny_pattern_mix (oneSidedMix_pattern_open (κ := fun _ => .full) fun _ _ => Or.inl rfl))⟩
  obtain ⟨X, hX⟩ := ex n
  have low : ∀ j, DoorAnyLevels o (n + 1) (missBox (fun _ : Fin (ℓ j) => X) (o n) (fun _ => 1) (r j)) := fun j => .succ (hℓ j) (fun _ => hX) (fun _ => rowLengths_one) (hr j)
  exact ⟨fun _ _ => X, fun _ _ => hX, doorAny_levels h0 h1 (.succ hM low (fun _ => rowLengths_one) hκ), fun i hi => miss_box_cut_of hκ.kind (fun j => ((low j).tree h0 h1).good.2.2) (fun _ _ => Iff.rfl) hi⟩

/-- Eleven cuts: `into`, pair, three links, full; `into`; `out`, pair, full; one; `into`; full.  The first run stands behind a single link, the second before one. -/
def doorAnyEleven : ℕ → MissKind
  | 0 => .into
  | 1 => .pair
  | 2 => .three
  | 4 => .into
  | 5 => .out
  | 6 => .pair
  | 8 => .one
  | 9 => .into
  | _ => .full

/-- It is a pattern of this file, and not one of `EstimatesOneSidedMix`. -/
theorem doorAny_eleven : DoorAnyPattern 10 doorAnyEleven ∧ ¬ OneSidedMixPattern 10 doorAnyEleven := by
  refine ⟨⟨fun i hi => ?_, fun i hi h => ?_, fun i i0 hi h => ?_, fun i j hij hj a b c => ?_, fun i i0 hi a b => ?_⟩, fun h => ?_⟩
  · interval_cases i <;> simp [doorAnyEleven]
  · unfold ThreeOpen at *
    have : i ≤ 8 := by omega
    interval_cases i <;> simp_all [doorAnyEleven]
  · unfold ThreeOpen at *
    interval_cases i <;> simp_all [doorAnyEleven]
  · have hi : i ≤ 9 := by omega
    have h4 := c 4
    have h5 := c 5
    clear c
    interval_cases i <;> simp [doorAnyEleven] at a <;> interval_cases j <;> simp_all [doorAnyEleven, ThreeOpen]
  · have : i ≤ 7 := by omega
    unfold ThreeOpen
    interval_cases i <;> simp_all [doorAnyEleven]
  · have := h.before 0 (by norm_num) (Or.inr (Or.inl rfl))
    simp [doorAnyEleven, ThreeOpen] at this

/-- **The new rows occur at every depth**: for every `n` there is a box of level `n + 2`, a row of ten rows of ten boxes of level `n`, in which every one of these rows, and the row of the rows, has the cuts `doorAnyEleven`.  It is an instance with `ϑ = 2`, and it is solved. -/
theorem doorAny_eleven_exists (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) :
    ∃ Y : Fin 10 → Fin 10 → GrowthBox, (∀ j i, DoorAnyLevels o n (Y j i)) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) doorAnyEleven) (o (n + 1)) (fun _ => 1) doorAnyEleven) ∧
      ∀ i ≤ 10, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) doorAnyEleven) (o (n + 1)) (fun _ => 1) doorAnyEleven).G (firstDoor _ false) (firstDoor _ true) i (doorAnyEleven i) :=
  doorAny_exists h0 h1 n (by norm_num) (fun _ => 10) (fun _ => by norm_num) (fun _ => doorAnyEleven) (fun _ => doorAny_eleven.1) doorAny_eleven.1

end Levels

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorAny
