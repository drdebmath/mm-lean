module

public import MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRules

@[expose] public section

/-!
# Infinite grid, round robin: the table phase of `A_ST` (Figure 9)

Source: [Cicerone2025Gathering] Tasks 1 and 3 pp.20-21, Figure 9.  Subtask of #1161.  On a
`TableClass` configuration the moves of `astT` are those of `tabEntries` (up to isometry); each
move leads to the nice star or to a configuration of lower rank (H 1; K, Y, Z 2; J, W, P5 3; LT,
T4, G2, F4 4; U, L3 5; U0, F6 6), or is a merge onto an occupied node that leaves a robot behind
(self-loop).  Movers never target mover nodes, so a configuration changes within one epoch, and
the nice star is reached within 6 epochs (bound stated: 8).

Proof structure.
* `tab_of_table`: every `TableClass` set is isometric to the set of an entry of `tabEntries`
  (`Tab`); the set is moved into the box `{0,1,2} × {0,1}` and the 64 subsets of the box are
  checked (`hclass`, `decide +kernel`).
* Isometry invariants: the cardinality, `tD` (sum of the pair weights `tWt`) and `tN` (the
  weights from one node).  `(card, tD)` separates the 15 entries; the rank is `tRk` of them.
* `rel_tab`: on a `Tab` set every move of `astT` is an entry move transported by an isometry
  (`EndRel` and the shrink move do not apply).  `hout` (`decide +kernel`) checks both outcomes
  `S - p + q` and `S + q` of every entry; `hnode` checks that targets are never mover nodes.
* `epoch`: within `k` rounds the occupied set changes (`rrAct_cover'`), and its rank drops or it
  is the nice star; `reach`: the star within `rank · k ≤ 6 k` rounds.

| Source | Lean name | Status |
| --- | --- | --- |
| Tasks 1, 3 p.20-21, Figure 9 | `table_reach` | PROVED (within `6 k ≤ 8 k` rounds) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTTable

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRun
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTEnd
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRules

/-! ## Isometry invariants -/

/-- Weight of a pair of nodes, invariant under the isometries. -/
def tWt (a b : ℤ × ℤ) : ℕ :=
  (a.1 - b.1).natAbs * (a.1 - b.1).natAbs + (a.2 - b.2).natAbs * (a.2 - b.2).natAbs +
    3 * (((a.1 - b.1).natAbs + (a.2 - b.2).natAbs) * ((a.1 - b.1).natAbs + (a.2 - b.2).natAbs))

/-- Total weight of a set. -/
def tD (S : Finset (ℤ × ℤ)) : ℕ := ∑ a ∈ S, ∑ b ∈ S, tWt a b

/-- Weight of a node relative to a set. -/
def tN (S : Finset (ℤ × ℤ)) (x : ℤ × ℤ) : ℕ := ∑ s ∈ S, tWt x s

/-- The rank of a table configuration, read from its cardinality and total weight. -/
def tRk (c d : ℕ) : ℕ :=
  if c = 2 ∧ d = 64 then 2 else -- K
  if c = 3 ∧ d = 100 then 1 else -- H
  if c = 3 ∧ d = 104 then 3 else -- J
  if c = 3 ∧ d = 88 then 3 else -- W
  if c = 4 ∧ d = 168 then 2 else -- Y
  if c = 4 ∧ d = 112 then 4 else -- T4
  if c = 4 ∧ d = 144 then 2 else -- Z
  if c = 4 ∧ d = 148 then 4 else -- LT
  if c = 5 ∧ d = 220 then 3 else -- P5
  if c = 4 ∧ d = 208 then 6 else -- U0
  if c = 5 ∧ d = 280 then 5 else -- U
  if c = 6 ∧ d = 360 then 6 else -- F6
  if c = 2 ∧ d = 32 then 4 else -- G2
  if c = 3 ∧ d = 48 then 5 else -- L3
  if c = 4 ∧ d = 88 then 4 else -- F4
  0

/-- The rank of a set. -/
def tMu (S : Finset (ℤ × ℤ)) : ℕ := tRk S.card (tD S)

/-- The 8 grid symmetries. -/
def G8 : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The box `{0,1,2} × {0,1}`. -/
def Bx : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}

/-- `S` is isometric to the set of an entry of the table. -/
def Tab (S : Finset (ℤ × ℤ)) : Prop := ∃ e ∈ tabEntries, ∃ g v, S.image (iso g v) = e.1

/-- All pairs of `S` are within `a` columns and `b` rows. -/
def BoxXY (S : Finset (ℤ × ℤ)) (a b : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (x.1 - y.1).natAbs ≤ a ∧ (x.2 - y.2).natAbs ≤ b

/-- A checkable nice star. -/
abbrev StarW (O : Finset (ℤ × ℤ)) : Prop :=
  ∃ a ∈ O, ∃ b ∈ O, (a.1 - b.1).natAbs = 1 ∧ (a.2 - b.2).natAbs = 1 ∧ O = {a, b}

/-- A checkable good outcome: the nice star or an isometric copy of an entry of lower rank. -/
abbrev OutOK (E O : Finset (ℤ × ℤ)) : Prop :=
  StarW O ∨ ∃ e ∈ tabEntries, O.card = e.1.card ∧ tD O = tD e.1 ∧
    tRk e.1.card (tD e.1) < tRk E.card (tD E) ∧
    ∃ g ∈ G8, ∃ o ∈ O, O.image (iso g (-gsym g o)) = e.1

/-! ## Finite checks -/

/-- Finite check for every entry `e` of `tabEntries`: the mover `e.2.1` lies in the entry set `e.1`, every pair of nodes of `e.1` differs by at most `2` in the first coordinate and at most `1` in the second, and the rank `tRk e.1.card (tD e.1)` lies between `1` and `6` inclusive. -/
theorem hchk : ∀ e ∈ tabEntries, e.2.1 ∈ e.1 ∧
    (∀ a ∈ e.1, ∀ b ∈ e.1, (a.1 - b.1).natAbs ≤ 2 ∧ (a.2 - b.2).natAbs ≤ 1) ∧
    1 ≤ tRk e.1.card (tD e.1) ∧ tRk e.1.card (tD e.1) ≤ 6 := by
  decide +kernel

/-- Finite check distinguishing targets from movers across entries: if `e` and `e'` have the same cardinality and the same `tD` and the target `e.2.2` lies in `e.1`, then the node weight `tN e.1 e.2.2` at that target differs from the node weight `tN e'.1 e'.2.1` at the mover `e'.2.1` of `e'`. -/
theorem hnode : ∀ e ∈ tabEntries, ∀ e' ∈ tabEntries, e.1.card = e'.1.card →
    tD e.1 = tD e'.1 → e.2.2 ∈ e.1 → tN e.1 e.2.2 ≠ tN e'.1 e'.2.1 := by
  decide +kernel

/-- Finite check of both possible outcomes of the entry move: replacing the mover `e.2.1` by the target `e.2.2` in `e.1` gives a good outcome `OutOK`, and inserting `e.2.2` into `e.1` either leaves `e.1` unchanged or also gives a good outcome `OutOK`. -/
theorem hout : ∀ e ∈ tabEntries, OutOK e.1 (insert e.2.2 (e.1.erase e.2.1)) ∧
    (insert e.2.2 e.1 = e.1 ∨ OutOK e.1 (insert e.2.2 e.1)) := by
  decide +kernel

/-- Classification of subsets of the box `Bx` by finite check: if `T ⊆ Bx` contains a node with first coordinate `0` and either contains a node with first coordinate `2` or has cardinality `4`, then some entry `e` of `tabEntries` has the same cardinality and `tD` as `T`, and `T` is carried to `e.1` by `iso g (-gsym g o)` for some `g ∈ G8` and `o ∈ T`. -/
theorem hclass : ∀ T ∈ Bx.powerset, (∃ z ∈ T, z.1 = 0) → ((∃ z ∈ T, z.1 = 2) ∨ T.card = 4) →
    ∃ e ∈ tabEntries, T.card = e.1.card ∧ tD T = tD e.1 ∧
      ∃ g ∈ G8, ∃ o ∈ T, T.image (iso g (-gsym g o)) = e.1 := by
  decide +kernel

/-! ## Isometries -/

/-- The isometry `iso g v` preserves absolute coordinate differences: if `g.1 = false` the first-coordinate and second-coordinate absolute differences of `x` and `y` are preserved separately, whereas if `g.1 = true` (the transposing case) the two absolute differences are swapped. -/
theorem iso_abs (g : Bool × Bool × Bool) (v x y : ℤ × ℤ) :
    (g.1 = false → ((iso g v x).1 - (iso g v y).1).natAbs = (x.1 - y.1).natAbs ∧
      ((iso g v x).2 - (iso g v y).2).natAbs = (x.2 - y.2).natAbs) ∧
    (g.1 = true → ((iso g v x).1 - (iso g v y).1).natAbs = (x.2 - y.2).natAbs ∧
      ((iso g v x).2 - (iso g v y).2).natAbs = (x.1 - y.1).natAbs) := by
  obtain ⟨s, c, d⟩ := g
  cases s <;> cases c <;> cases d <;> simp [iso, gsym] <;> omega

/-- The pair weight `tWt` is invariant under applying the same isometry `iso g v` to both nodes `a` and `b`. -/
theorem wt_iso (g : Bool × Bool × Bool) (v a b : ℤ × ℤ) :
    tWt (iso g v a) (iso g v b) = tWt a b := by
  cases hg : g.1
  · obtain ⟨e1, e2⟩ := (iso_abs g v a b).1 hg
    unfold tWt
    rw [e1, e2]
  · obtain ⟨e1, e2⟩ := (iso_abs g v a b).2 hg
    unfold tWt
    rw [e1, e2]
    ring

/-- The total weight `tD` is invariant under the image of a set `S` under `iso g v`. -/
theorem tD_iso (g : Bool × Bool × Bool) (v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    tD (S.image (iso g v)) = tD S := by
  have hi : ∀ x ∈ S, ∀ y ∈ S, iso g v x = iso g v y → x = y :=
    fun x _ y _ h => iso_inj g v h
  unfold tD
  rw [Finset.sum_image hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_image hi]
  exact Finset.sum_congr rfl fun b _ => wt_iso g v a b

/-- The node weight relative to a set is invariant when both the set `S` and the node `x` are transported by the same isometry `iso g v`. -/
theorem tN_iso (g : Bool × Bool × Bool) (v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    tN (S.image (iso g v)) (iso g v x) = tN S x := by
  have hi : ∀ x ∈ S, ∀ y ∈ S, iso g v x = iso g v y → x = y :=
    fun x _ y _ h => iso_inj g v h
  unfold tN
  rw [Finset.sum_image hi]
  exact Finset.sum_congr rfl fun b _ => wt_iso g v x b

/-- The rank `tMu` is invariant under the image of a set `S` under `iso g v`, since both its cardinality and `tD` are. -/
theorem tMu_iso (g : Bool × Bool × Bool) (v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    tMu (S.image (iso g v)) = tMu S := by
  unfold tMu
  rw [Finset.card_image_of_injective _ (iso_inj g v), tD_iso]

/-- Every isometry `iso g v` has a two-sided inverse of the same form: some symmetry `h` and translation `u` satisfy `iso h u (iso g v x) = x` and `iso g v (iso h u x) = x` for all `x`. -/
theorem iso_inv (g : Bool × Bool × Bool) (v : ℤ × ℤ) :
    ∃ h u, (∀ x, iso h u (iso g v x) = x) ∧ (∀ x, iso g v (iso h u x) = x) := by
  obtain ⟨h, u, hx⟩ := iso_comp g v (false, false, false) 0
  have hl : ∀ x, iso h u (iso g v x) = x := fun x => by rw [hx]; simp [iso, gsym]
  exact ⟨h, u, hl, fun x => iso_inj h u (hl (iso h u x))⟩

/-- Composing two isometry images corresponds to one isometry: the image of `S` under `iso g v` and then under `iso g' v'` equals the image of `S` under `iso (gcomp g' g) (v' + gsym g' v)`. -/
theorem image_image_iso (S : Finset (ℤ × ℤ)) (g : Bool × Bool × Bool) (v : ℤ × ℤ)
    (g' : Bool × Bool × Bool) (v' : ℤ × ℤ) :
    (S.image (iso g v)).image (iso g' v') = S.image (iso (gcomp g' g) (v' + gsym g' v)) := by
  rw [Finset.image_image]
  congr 1
  funext x
  simp only [Function.comp_apply, iso, gsym_add, gsym_comp]
  abel

/-- If `f` is a left inverse of `g` pointwise, then applying `g` and then `f` to the image of `S` recovers `S`; no injectivity hypothesis on `g` is needed. -/
theorem image_left_inv {f g : ℤ × ℤ → ℤ × ℤ} (h : ∀ x, f (g x) = x) (S : Finset (ℤ × ℤ)) :
    (S.image g).image f = S := by
  rw [Finset.image_image]
  have : f ∘ g = id := funext h
  rw [this, Finset.image_id]

theorem box_iso {S : Finset (ℤ × ℤ)} {a b : ℕ} (g : Bool × Bool × Bool) (v : ℤ × ℤ)
    (h : BoxXY S a b) : BoxXY (S.image (iso g v)) a b ∨ BoxXY (S.image (iso g v)) b a := by
  cases hg : g.1
  · left
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨e1, e2⟩ := (iso_abs g v x' y').1 hg
    rw [e1, e2]
    exact h x' hx' y' hy'
  · right
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨e1, e2⟩ := (iso_abs g v x' y').2 hg
    rw [e1, e2]
    exact ⟨(h x' hx' y' hy').2, (h x' hx' y' hy').1⟩

theorem not_xshr {T : Finset (ℤ × ℤ)} (h : BoxXY T 2 1 ∨ BoxXY T 1 2) : ¬ XShr T := by
  rintro (⟨a, ha, b, hb, hab⟩ | ⟨⟨a, ha, b, hb, hab⟩, ⟨c, hc, d, hd, hcd⟩⟩)
  · rcases h with h | h
    · have := (h b hb a ha).1
      omega
    · have := (h b hb a ha).1
      omega
  · rcases h with h | h
    · have := (h d hd c hc).2
      omega
    · have := (h b hb a ha).1
      omega

theorem tab_box {S : Finset (ℤ × ℤ)} (hT : Tab S) (g' : Bool × Bool × Bool) (v' : ℤ × ℤ) :
    BoxXY (S.image (iso g' v')) 2 1 ∨ BoxXY (S.image (iso g' v')) 1 2 := by
  obtain ⟨e, he, g, v, hS⟩ := hT
  obtain ⟨h, u, hl, -⟩ := iso_inv g v
  have hSe : S = e.1.image (iso h u) := by rw [← hS, image_left_inv hl]
  rw [hSe, image_image_iso]
  exact box_iso _ _ (hchk e he).2.1

theorem star_image {X : Finset (ℤ × ℤ)} (g : Bool × Bool × Bool) (v : ℤ × ℤ)
    (h : StarW (X.image (iso g v))) : IsStar X := by
  obtain ⟨h', u, hl, -⟩ := iso_inv g v
  obtain ⟨a, -, b, -, d1, d2, hab⟩ := h
  refine ⟨iso h' u a, iso h' u b, iso_diag h' u ⟨d1, d2⟩, ?_⟩
  rw [← image_left_inv hl X, hab, Finset.image_insert, Finset.image_singleton]

/-! ## Moves on table sets -/

theorem endRel_small {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (h : EndRel S p q) :
    InfiniteGridASTRules.Small S := by
  rcases h with ⟨hS, hA⟩ | ⟨b, hS, h1, h2, hD⟩ | ⟨b, hS, hD, -, -⟩
  · subst hS
    have e : (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 := hA
    refine ⟨le_trans Finset.card_le_two (by norm_num), ?_⟩
    intro z hz z' hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> exact ⟨by omega, by omega⟩
  · subst hS
    have e1 : (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 := h1
    have e2 : (q.1 - b.1).natAbs + (q.2 - b.2).natAbs = 1 := h2
    obtain ⟨d1, d2⟩ := hD
    refine ⟨Finset.card_le_three, ?_⟩
    intro z hz z' hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;>
      exact ⟨by omega, by omega⟩
  · subst hS
    obtain ⟨d1, d2⟩ := hD
    refine ⟨le_trans Finset.card_le_two (by norm_num), ?_⟩
    intro z hz z' hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> exact ⟨by omega, by omega⟩

/-- On a table set every move is an entry move transported by an isometry. -/
theorem rel_tab {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hT : Tab S) (h : Rel S p q) :
    ∃ e ∈ tabEntries, ∃ g v, S.image (iso g v) = e.1 ∧ iso g v p = e.2.1 ∧
      iso g v q = e.2.2 := by
  rcases h with hE | ⟨g', v', hB⟩
  · exfalso
    obtain ⟨e, he, g, v, hS⟩ := hT
    have hsm := small_iso g v S (endRel_small hE)
    rw [hS] at hsm
    exact no_base_small (p := e.2.1) (q := e.2.2) hsm (Or.inl he)
  · rcases hB with hT' | ⟨-, -, -, hX⟩
    · exact ⟨_, hT', g', v', rfl, rfl, rfl⟩
    · exact (not_xshr (tab_box hT g' v') hX).elim

theorem tab_mover {S : Finset (ℤ × ℤ)} (hT : Tab S) : ∃ p ∈ S, ∃ q, Rel S p q := by
  obtain ⟨e, he, g, v, hS⟩ := hT
  have hp : e.2.1 ∈ S.image (iso g v) := by rw [hS]; exact (hchk e he).1
  obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hp
  obtain ⟨h, u, -, hr⟩ := iso_inv g v
  refine ⟨s, hs, iso h u e.2.2, Or.inr ⟨g, v, Or.inl ?_⟩⟩
  rw [hS, hse, hr]
  exact he

/-- Targets are never mover nodes. -/
theorem tab_noTarget {S : Finset (ℤ × ℤ)} {y p q : ℤ × ℤ} (hT : Tab S) (h1 : Rel S y p)
    (h2 : Rel S p q) : False := by
  obtain ⟨e1, he1, g1, v1, hS1, -, hp1⟩ := rel_tab hT h1
  obtain ⟨e2, he2, g2, v2, hS2, hp2, -⟩ := rel_tab hT h2
  have hpS : p ∈ S := by
    have : iso g2 v2 p ∈ S.image (iso g2 v2) := by rw [hS2, hp2]; exact (hchk e2 he2).1
    exact (iso_inj g2 v2).mem_finset_image.1 this
  have hq1 : e1.2.2 ∈ e1.1 := by
    rw [← hS1, ← hp1]
    exact Finset.mem_image_of_mem _ hpS
  have hc : e1.1.card = e2.1.card := by
    rw [← hS1, ← hS2, Finset.card_image_of_injective _ (iso_inj g1 v1),
      Finset.card_image_of_injective _ (iso_inj g2 v2)]
  have hd : tD e1.1 = tD e2.1 := by rw [← hS1, ← hS2, tD_iso, tD_iso]
  apply hnode e1 he1 e2 he2 hc hd hq1
  rw [← hS1, ← hp1, ← hS2, ← hp2, tN_iso, tN_iso]

theorem out_transfer {S X E : Finset (ℤ × ℤ)} {g : Bool × Bool × Bool} {v : ℤ × ℤ}
    (hSE : S.image (iso g v) = E) (hO : OutOK E (X.image (iso g v))) :
    IsStar X ∨ (Tab X ∧ tMu X < tMu S) := by
  rcases hO with hs | ⟨e, he, hc, hD, hrk, g', -, o, -, himg⟩
  · exact Or.inl (star_image g v hs)
  · refine Or.inr ⟨⟨e, he, _, _, by rw [← image_image_iso]; exact himg⟩, ?_⟩
    have h1 : tMu X = tRk e.1.card (tD e.1) := by
      rw [← tMu_iso g v X]
      unfold tMu
      rw [hc, hD]
    have h2 : tMu S = tRk E.card (tD E) := by
      rw [← tMu_iso g v S, hSE]
      rfl
    omega

theorem tab_step {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hT : Tab S) (h : Rel S p q) :
    (IsStar (insert q (S.erase p)) ∨ (Tab (insert q (S.erase p)) ∧
      tMu (insert q (S.erase p)) < tMu S)) ∧
    (insert q S = S ∨ IsStar (insert q S) ∨ (Tab (insert q S) ∧ tMu (insert q S) < tMu S)) := by
  obtain ⟨e, he, g, v, hS, hp, hq⟩ := rel_tab hT h
  obtain ⟨hm, hpl⟩ := hout e he
  have im1 : (insert q (S.erase p)).image (iso g v) = insert e.2.2 (e.1.erase e.2.1) := by
    rw [Finset.image_insert, Finset.image_erase (iso_inj g v), hS, hp, hq]
  have im2 : (insert q S).image (iso g v) = insert e.2.2 e.1 := by
    rw [Finset.image_insert, hS, hq]
  refine ⟨out_transfer hS (by rw [im1]; exact hm), ?_⟩
  rcases hpl with heq | ho
  · left
    apply Finset.image_injective (iso_inj g v)
    rw [im2, heq, hS]
  · exact Or.inr (out_transfer hS (by rw [im2]; exact ho))

theorem tab_mu {S : Finset (ℤ × ℤ)} (hT : Tab S) : 1 ≤ tMu S ∧ tMu S ≤ 6 := by
  obtain ⟨e, he, g, v, hS⟩ := hT
  rw [← tMu_iso g v S, hS]
  exact (hchk e he).2.2

/-! ## Classification -/

theorem memB (z : ℤ × ℤ) (h1 : 0 ≤ z.1) (h2 : z.1 ≤ 2) (h3 : 0 ≤ z.2) (h4 : z.2 ≤ 1) :
    z ∈ Bx := by
  obtain ⟨x, y⟩ := z
  simp only at h1 h2 h3 h4
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy : y = 0 ∨ y = 1 := by omega
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Bx]

theorem tab_of_box (S : Finset (ℤ × ℤ)) (g : Bool × Bool × Bool) (v : ℤ × ℤ)
    (hsub : ∀ z ∈ S, 0 ≤ (iso g v z).1 ∧ (iso g v z).1 ≤ 2 ∧ 0 ≤ (iso g v z).2 ∧
      (iso g v z).2 ≤ 1)
    (h0 : ∃ z ∈ S, (iso g v z).1 = 0) (h2 : (∃ z ∈ S, (iso g v z).1 = 2) ∨ S.card = 4) :
    Tab S := by
  have hT : S.image (iso g v) ∈ Bx.powerset := by
    rw [Finset.mem_powerset]
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨a1, a2, a3, a4⟩ := hsub s hs
    exact memB _ a1 a2 a3 a4
  have c0 : ∃ z ∈ S.image (iso g v), z.1 = 0 := by
    obtain ⟨s, hs, h⟩ := h0
    exact ⟨_, Finset.mem_image_of_mem _ hs, h⟩
  have c2 : (∃ z ∈ S.image (iso g v), z.1 = 2) ∨ (S.image (iso g v)).card = 4 := by
    rcases h2 with ⟨s, hs, h⟩ | h
    · exact Or.inl ⟨_, Finset.mem_image_of_mem _ hs, h⟩
    · right
      rw [Finset.card_image_of_injective _ (iso_inj g v)]
      exact h
  obtain ⟨e, he, -, -, g', -, o, -, himg⟩ := hclass _ hT c0 c2
  exact ⟨e, he, _, _, by rw [← image_image_iso]; exact himg⟩

/-- Every table configuration is isometric to an entry of the table. -/
theorem tab_of_table (S : Finset (ℤ × ℤ)) (h : TableClass S) : Tab S := by
  obtain ⟨hns, hsp⟩ := h
  have nX3 : ∀ a ∈ S, ∀ b ∈ S, b.1 ≤ a.1 + 2 := fun a ha b hb => by
    by_contra hc
    exact hns (Or.inl (Or.inl ⟨a, ha, b, hb, by omega⟩))
  have nY3 : ∀ a ∈ S, ∀ b ∈ S, b.2 ≤ a.2 + 2 := fun a ha b hb => by
    by_contra hc
    exact hns (Or.inr (Or.inl ⟨a, ha, b, hb, by omega⟩))
  have nXY : ¬ (spanX S 2 ∧ spanY S 2) := fun h => hns (Or.inl (Or.inr h))
  have hne : S.Nonempty := by
    rcases hsp with ⟨a, ha, -⟩ | ⟨a, ha, -⟩ | h4
    · exact ⟨a, ha⟩
    · exact ⟨a, ha⟩
    · exact Finset.card_pos.1 (by omega)
  obtain ⟨m1, hm1, hm1'⟩ := Finset.exists_min_image S (fun z => z.1) hne
  obtain ⟨m2, hm2, hm2'⟩ := Finset.exists_min_image S (fun z => z.2) hne
  by_cases hX : spanX S 2
  · have nY : ∀ a ∈ S, ∀ b ∈ S, b.2 ≤ a.2 + 1 := fun a ha b hb => by
      by_contra hc
      exact nXY ⟨hX, a, ha, b, hb, by omega⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hX
    refine tab_of_box S (false, false, false) (-m1.1, -m2.2) ?_ ⟨m1, hm1, ?_⟩
      (Or.inl ⟨b, hb, ?_⟩)
    · intro z hz
      have := hm1' z hz
      have := hm2' z hz
      have := nX3 m1 hm1 z hz
      have := nY m2 hm2 z hz
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [iso, gsym] <;> omega
    · simp [iso, gsym]
    · have := nX3 m1 hm1 b hb
      have := hm1' a ha
      simp [iso, gsym]
      omega
  · have nXp : ∀ a ∈ S, ∀ b ∈ S, b.1 ≤ a.1 + 1 := fun a ha b hb => by
      by_contra hc
      exact hX ⟨a, ha, b, hb, by omega⟩
    by_cases hY : spanY S 2
    · obtain ⟨a, ha, b, hb, hab⟩ := hY
      refine tab_of_box S (true, false, false) (-m2.2, -m1.1) ?_ ⟨m2, hm2, ?_⟩
        (Or.inl ⟨b, hb, ?_⟩)
      · intro z hz
        have := hm1' z hz
        have := hm2' z hz
        have := nY3 m2 hm2 z hz
        have := nXp m1 hm1 z hz
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [iso, gsym] <;> omega
      · simp [iso, gsym]
      · have := nY3 m2 hm2 b hb
        have := hm2' a ha
        simp [iso, gsym]
        omega
    · have nYp : ∀ a ∈ S, ∀ b ∈ S, b.2 ≤ a.2 + 1 := fun a ha b hb => by
        by_contra hc
        exact hY ⟨a, ha, b, hb, by omega⟩
      have h4 : S.card = 4 := by
        rcases hsp with h | h | h
        · exact absurd h hX
        · exact absurd h hY
        · exact h
      refine tab_of_box S (false, false, false) (-m1.1, -m2.2) ?_ ⟨m1, hm1, ?_⟩ (Or.inr h4)
      · intro z hz
        have := hm1' z hz
        have := hm2' z hz
        have := nXp m1 hm1 z hz
        have := nYp m2 hm2 z hz
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [iso, gsym] <;> omega
      · simp [iso, gsym]

/-! ## Runs -/

theorem occ_step {T : Targets} {k : ℕ} {act : ℕ → Fin k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun T pos act) (t : ℕ) :
    occupied (pos (t + 1)) = insert (pos (t + 1) (act t)) ((occupied (pos t)).erase
      (pos t (act t))) ∨
    occupied (pos (t + 1)) = insert (pos (t + 1) (act t)) (occupied (pos t)) := by
  by_cases h : ∃ j, j ≠ act t ∧ pos t j = pos t (act t)
  · right
    ext z
    simp only [Finset.mem_insert, mem_occupied]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hja : j = act t
      · left
        rw [← hj, hja]
      · right
        exact ⟨j, by rw [← hj, hrun.stays t j hja]⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨act t, rfl⟩
      · by_cases hja : j = act t
        · obtain ⟨j', hj'ne, hj'⟩ := h
          exact ⟨j', by rw [hrun.stays t j' hj'ne, hj', hja]⟩
        · exact ⟨j, hrun.stays t j hja⟩
  · left
    push_neg at h
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase, mem_occupied]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hja : j = act t
      · left
        rw [← hj, hja]
      · right
        rw [← hj, hrun.stays t j hja]
        exact ⟨h j hja, j, rfl⟩
    · rintro (rfl | ⟨hne, j, rfl⟩)
      · exact ⟨act t, rfl⟩
      · by_cases hja : j = act t
        · exact (hne (by rw [hja])).elim
        · exact ⟨j, hrun.stays t j hja⟩

theorem run_step {k : ℕ} {act : ℕ → Fin k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun astT pos act) (t : ℕ) (hT : Tab (occupied (pos t))) :
    occupied (pos (t + 1)) = occupied (pos t) ∨ IsStar (occupied (pos (t + 1))) ∨
      (Tab (occupied (pos (t + 1))) ∧ tMu (occupied (pos (t + 1))) < tMu (occupied (pos t))) := by
  have hp : pos t (act t) ∈ occupied (pos t) := mem_occupied.2 ⟨_, rfl⟩
  rcases (mem_astT _ _ _).1 (hrun.lands t) with hr | ⟨-, heq⟩
  · obtain ⟨h1, h2⟩ := tab_step hT hr
    rcases occ_step hrun t with ho | ho <;> rw [ho]
    · exact Or.inr h1
    · exact h2
  · left
    rcases occ_step hrun t with ho | ho <;> rw [ho, heq]
    · exact Finset.insert_erase hp
    · exact Finset.insert_eq_of_mem hp

/-- Within one epoch the configuration becomes the nice star or drops in rank. -/
theorem epoch {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k) (pos : ℕ → Fin k → ℤ × ℤ)
    (hrun : IsTRun astT pos (rrAct π hk)) (t : ℕ) (hT : Tab (occupied (pos t))) :
    ∃ u, 1 ≤ u ∧ u ≤ k ∧ (IsStar (occupied (pos (t + u))) ∨
      (Tab (occupied (pos (t + u))) ∧ tMu (occupied (pos (t + u))) < tMu (occupied (pos t)))) := by
  classical
  obtain ⟨p0, hp0, q0, hr0⟩ := tab_mover hT
  have hex : ∃ u, u ≤ k ∧ occupied (pos (t + u)) ≠ occupied (pos t) := by
    by_contra hcon
    push_neg at hcon
    have inv : ∀ s, s ≤ k → ∀ j, pos (t + s) j = p0 → ∀ u, u < s → rrAct π hk (t + u) ≠ j := by
      intro s
      induction s with
      | zero => intro _ j _ u hu; omega
      | succ s ih =>
        intro hs j hj u hu
        have hne : rrAct π hk (t + s) ≠ j := by
          intro hja
          have hl := hrun.lands (t + s)
          rw [hja] at hl
          have hj' : pos (t + s + 1) j = p0 := hj
          rw [hj', hcon s (by omega)] at hl
          rcases (mem_astT _ _ _).1 hl with hr | ⟨hn, heq⟩
          · exact tab_noTarget hT hr hr0
          · exact hn ⟨q0, heq ▸ hr0⟩
        have hj2 : pos (t + s) j = p0 := by
          rw [← hrun.stays (t + s) j (Ne.symm hne)]
          exact hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
        · exact ih (by omega) j hj2 u hu
        · exact hne
    have hpk : p0 ∈ occupied (pos (t + k)) := by rw [hcon k le_rfl]; exact hp0
    obtain ⟨j, hj⟩ := mem_occupied.1 hpk
    obtain ⟨t', ht1, ht2, ht3⟩ := rrAct_cover' π hk t j
    exact inv k le_rfl j hj (t' - t) (by omega)
      (by rw [show t + (t' - t) = t' by omega]; exact ht3)
  have hu := Nat.find_spec hex
  have hu0 : Nat.find hex ≠ 0 := by
    intro h0
    apply hu.2
    rw [h0]
    rfl
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero hu0
  have hmin : occupied (pos (t + w)) = occupied (pos t) := by
    have := Nat.find_min hex (show w < Nat.find hex by omega)
    push_neg at this
    exact this (by omega)
  have hstep := run_step hrun (t + w) (by rw [hmin]; exact hT)
  rw [hmin] at hstep
  refine ⟨w + 1, by omega, by omega, ?_⟩
  rcases hstep with h | h | h
  · exact absurd h (by rw [hw] at hu; exact hu.2)
  · exact Or.inl h
  · exact Or.inr h

theorem reach {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k) (pos : ℕ → Fin k → ℤ × ℤ)
    (hrun : IsTRun astT pos (rrAct π hk)) : ∀ n t, Tab (occupied (pos t)) →
    tMu (occupied (pos t)) ≤ n → ∃ t', t ≤ t' ∧ t' ≤ t + n * k ∧ IsStar (occupied (pos t')) := by
  intro n
  induction n with
  | zero =>
    intro t hT hμ
    have := (tab_mu hT).1
    omega
  | succ n ih =>
    intro t hT hμ
    have hsm : (n + 1) * k = n * k + k := Nat.succ_mul n k
    obtain ⟨u, hu1, huk, h⟩ := epoch π hk pos hrun t hT
    rcases h with h | ⟨hT', hμ'⟩
    · exact ⟨t + u, by omega, by omega, h⟩
    · obtain ⟨t', h1, h2, h3⟩ := ih (t + u) hT' (by omega)
      exact ⟨t', by omega, by omega, h3⟩

/-- **The table phase**: from a table configuration, the nice star within `8 k` rounds. -/
theorem table_reach {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k) (pos : ℕ → Fin k → ℤ × ℤ)
    (hrun : IsTRun astT pos (rrAct π hk)) (t : ℕ) (hS : TableClass (occupied (pos t))) :
    ∃ t', t ≤ t' ∧ t' ≤ t + 8 * k ∧ IsStar (occupied (pos t')) := by
  have hT := tab_of_table _ hS
  obtain ⟨t', h1, h2, h3⟩ := reach π hk pos hrun 6 t hT (tab_mu hT).2
  exact ⟨t', h1, by omega, h3⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTTable
