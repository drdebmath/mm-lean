module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoPlan

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: connected without the material of a leaf

Hub task #7131, obligation **R** (`RestStmt`) of the plan in TwoPlan.lean (#7110), for the second design
of `compact_skyline` (#1765). **Our own schedule, not the printed one** of [Michail2019Transformation]
Theorem 19 (p. 32). The idea of holes in a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck,
Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2 (Phase I). `RestStmt` is a statement
about our own invariant `Ok`; no paper states it.

## Status

| source | Lean name | status |
|---|---|---|
| obligation R as named in TwoPlan.lean (own) | `restStmt` | PROVED (no hypothesis; `Ok σ`, `Leaf σ a b`, `b ≠ σ.r` and the two conditions on `S` are premises inside the statement `RestStmt`; inhabitants of `Ok σ` are given in TwoStart.lean) |
| the next cell of a filling order touches the thick block or the content (own) | `next_touch` | PROVED (premises: `NextFill`, `A ≠ B`, the content lies in `B`, the cell is a missing cell of the body of `B`) |
| a local run does not increase the number of components (own) | `Labels.run` | PROVED (premises: `LocalRun`, the first shape is finite) |
| the cells of a thick block are linked to each other (own) | `rest_thick` | PROVED (premise: `Thick`) |

No row of the survey is booked. The other obligations of the plan are not treated here.

**Proof.** Let `R` be the shape without the dead modules of `b`.

* A full block `x ≠ b` stays thick in `R`, so all its cells in `R` are linked to the cell `cen x`.
* Along the tree from the root: every full `x ≠ b` is linked to the root; a half filled block, and `b`
  itself, hangs on a full block `≠ b` that is linked to the root.
* The living cells are connected and touch the root (`Ok.att`). A path of living cells that meets an empty
  spot goes round it inside the thick block. This also reaches the living cells of `b`, and the full blocks
  outside the body, which hold living cells (`Ok.hole`).
* A module `y i` of a half filled block touches its parent, a living cell or an earlier `y i'`
  (`next_touch`): local moves never increase the number of components, and an isolated new cell would.

**Test before the proof** (evidence only): 1944 random literal states at side 40, no failure; if spots of
`b` itself may be empty as well, 41 of them fail. The test also met 9 failures, all on generated states
that violate `Ok.att` (notes of #7131).

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## Cells -/

private theorem rest_adj {a b : Cell} : grid.Adj a b ↔ (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨
    (b.1 = a.1 ∧ b.2 = a.2 + 1) ∨ (b.1 = a.1 - 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 = a.2 - 1) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have := mem_unit4_iff.1 hw
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · intro h
    refine ⟨b - a, mem_unit4_iff.2 ?_, (add_sub_cancel a b).symm⟩
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega

private theorem rest_adj_mk {x y x' y' : ℤ} (h : (x' = x + 1 ∧ y' = y) ∨ (x' = x ∧ y' = y + 1) ∨
    (x' = x - 1 ∧ y' = y) ∨ (x' = x ∧ y' = y - 1)) : grid.Adj ((x, y) : Cell) (x', y') :=
  rest_adj.2 h

private theorem rest_symm {R : Set Cell} {u v : Cell} (h : Rch R u v) : Rch R v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih => exact Relation.ReflTransGen.head ⟨hl.1.symm, hl.2.2, hl.2.1⟩ ih

private theorem rest_run_h {R : Set Cell} (x y : ℤ) (n : ℕ)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ n → ((x + i, y) : Cell) ∈ R) : Rch R (x, y) (x + n, y) := by
  induction n with
  | zero => simpa using (Relation.ReflTransGen.refl : Rch R (x, y) (x, y))
  | succ n ih =>
    refine (ih fun i h1 h2 => h i h1 (by push_cast; omega)).tail
      ⟨rest_adj.2 ?_, h n (by omega) (by push_cast; omega), h _ (by omega) le_rfl⟩
    push_cast
    omega

private theorem rest_run_v {R : Set Cell} (x y : ℤ) (n : ℕ)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ n → ((x, y + i) : Cell) ∈ R) : Rch R (x, y) (x, y + n) := by
  induction n with
  | zero => simpa using (Relation.ReflTransGen.refl : Rch R (x, y) (x, y))
  | succ n ih =>
    refine (ih fun i h1 h2 => h i h1 (by push_cast; omega)).tail
      ⟨rest_adj.2 ?_, h n (by omega) (by push_cast; omega), h _ (by omega) le_rfl⟩
    push_cast
    omega

/-! ## Thick blocks are connected -/

/-- A cell of the block `b` that is not a spot. -/
def cen (b : Cell) : Cell := (40 * b.1 + 1, 40 * b.2 + 1)

private theorem thick_mem {R : Set Cell} {b : Cell} (h : Thick R b) {x y : ℤ}
    (h1 : 40 * b.1 ≤ x ∧ x < 40 * b.1 + 40 ∧ 40 * b.2 ≤ y ∧ y < 40 * b.2 + 40)
    (h2 : ¬ ((x = 40 * b.1 ∨ x = 40 * b.1 + 39) ∧ (y = 40 * b.2 ∨ y = 40 * b.2 + 39)))
    (h3 : ¬ (4 ∣ x ∧ 4 ∣ y)) : ((x, y) : Cell) ∈ R :=
  mem_of_thick h ⟨h1, h2⟩ h3

theorem cen_mem {R : Set Cell} {b : Cell} (h : Thick R b) : cen b ∈ R :=
  thick_mem h (by omega) (by omega) (by omega)

/-- A spot lies in the body, and its neighbours are cells of the body that are not spots. -/
theorem spot_nb {b p : Cell} (hp : p ∈ spots b) :
    p ∈ body b ∧ ∀ q, grid.Adj p q → q ∈ body b ∧ ¬ (4 ∣ q.1 ∧ 4 ∣ q.2) := by
  obtain ⟨i, j, h1, h2, h3, h4, rfl⟩ := hp
  constructor
  · simp only [body, blk, Set.mem_ofPred_eq]
    omega
  · intro q hq
    have := rest_adj.1 hq
    simp only [body, blk, Set.mem_ofPred_eq]
    simp only at this
    omega

/-- All cells of a thick block are linked to `cen b`. -/
theorem rest_thick {R : Set Cell} {b : Cell} (h : Thick R b) {p : Cell} (hp : p ∈ R)
    (hb : p ∈ blk b) : Rch R (cen b) p := by
  have key : ∀ x y : ℤ, 40 * b.1 ≤ x → x < 40 * b.1 + 40 → 40 * b.2 + 1 ≤ y → y ≤ 40 * b.2 + 38 →
      ¬ 4 ∣ y → ((x, y) : Cell) ∈ R ∧ Rch R (cen b) (x, y) := by
    intro x y h1 h2 h3 h4 h5
    have v := rest_run_v (R := R) (40 * b.1 + 1) (40 * b.2 + 1) (y - (40 * b.2 + 1)).toNat
      (fun i i1 i2 => thick_mem h (by omega) (by omega) (by omega))
    have r : ∀ x' : ℤ, 40 * b.1 ≤ x' → x' < 40 * b.1 + 40 → Rch R (40 * b.1, y) (x', y) := by
      intro x' g1 g2
      have u := rest_run_h (R := R) (40 * b.1) y (x' - 40 * b.1).toNat
        (fun i i1 i2 => thick_mem h (by omega) (by omega) (by omega))
      rwa [show 40 * b.1 + ((x' - 40 * b.1).toNat : ℤ) = x' by omega] at u
    rw [show 40 * b.2 + 1 + ((y - (40 * b.2 + 1)).toNat : ℤ) = y by omega] at v
    exact ⟨thick_mem h (by omega) (by omega) (by omega),
      v.trans ((rest_symm (r _ (by omega) (by omega))).trans (r x h1 h2))⟩
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := hb
  simp only at h1 h2 h3 h4
  by_cases h5 : y = 40 * b.2 + 39
  · obtain ⟨g1, g2⟩ := key x (y - 1) h1 h2 (by omega) (by omega) (by omega)
    exact g2.tail ⟨rest_adj_mk (by omega), g1, hp⟩
  · by_cases h6 : 4 ∣ y
    · obtain ⟨g1, g2⟩ := key x (y + 1) h1 h2 (by omega) (by omega) (by omega)
      exact g2.tail ⟨rest_adj_mk (by omega), g1, hp⟩
    · exact (key x y h1 h2 (by omega) (by omega) h6).2

/-- Two adjacent thick blocks are linked. -/
theorem rest_next {R : Set Cell} {x y : Cell} (h : grid.Adj x y) (hx : Thick R x) (hy : Thick R y) :
    Rch R (cen x) (cen y) := by
  have key : ∀ u v : Cell, u ∈ blk x → v ∈ blk y → u ∈ R → v ∈ R → grid.Adj u v →
      Rch R (cen x) (cen y) := fun u v h1 h2 h3 h4 h5 =>
    ((rest_thick hx h3 h1).tail ⟨h5, h3, h4⟩).trans (rest_symm (rest_thick hy h4 h2))
  rcases rest_adj.1 h with h1 | h1 | h1 | h1
  · refine key (40 * x.1 + 39, 40 * x.2 + 1) (40 * x.1 + 40, 40 * x.2 + 1) ?_ ?_
      (thick_mem hx (by omega) (by omega) (by omega)) (thick_mem hy (by omega) (by omega) (by omega))
      (rest_adj_mk (by omega)) <;> simp only [blk, Set.mem_ofPred_eq] <;> omega
  · refine key (40 * x.1 + 1, 40 * x.2 + 39) (40 * x.1 + 1, 40 * x.2 + 40) ?_ ?_
      (thick_mem hx (by omega) (by omega) (by omega)) (thick_mem hy (by omega) (by omega) (by omega))
      (rest_adj_mk (by omega)) <;> simp only [blk, Set.mem_ofPred_eq] <;> omega
  · refine key (40 * x.1, 40 * x.2 + 1) (40 * x.1 - 1, 40 * x.2 + 1) ?_ ?_
      (thick_mem hx (by omega) (by omega) (by omega)) (thick_mem hy (by omega) (by omega) (by omega))
      (rest_adj_mk (by omega)) <;> simp only [blk, Set.mem_ofPred_eq] <;> omega
  · refine key (40 * x.1 + 1, 40 * x.2) (40 * x.1 + 1, 40 * x.2 - 1) ?_ ?_
      (thick_mem hx (by omega) (by omega) (by omega)) (thick_mem hy (by omega) (by omega) (by omega))
      (rest_adj_mk (by omega)) <;> simp only [blk, Set.mem_ofPred_eq] <;> omega

/-! ## Local runs do not increase the number of components -/

/-- The shape `S` has at least `k` components: there is a labelling, constant on neighbours, with at least
`k` labels on `S`. -/
def Labels (S : Set Cell) (k : ℕ) : Prop :=
  ∃ f : Cell → ℕ, (∀ u v, Lk S u v → f u = f v) ∧ k ≤ (f '' S).ncard

theorem Labels.back {S W : Set Cell} {a b d : Cell} {k : ℕ} (hS : S.Finite) (h : LocMv S W a b d)
    (hl : Labels (insert b (S \ {a})) k) : Labels S k := by
  classical
  obtain ⟨f, h1, h2⟩ := hl
  have hdu := h.legal.1
  have hd : a + d ∈ S \ {a} := h.legal.2.2.1 (Or.inl rfl)
  have had : grid.Adj (a + d) a := (show grid.Adj a (a + d) from ⟨d, hdu, rfl⟩).symm
  have hbd : f b = f (a + d) := by
    obtain ⟨w, hw, hb⟩ := h.legal.2.1
    have hwu : w ∈ unit4 := by
      have hd4 := mem_unit4_iff.1 hdu
      refine mem_unit4_iff.2 ?_
      rcases hw with rfl | rfl <;> simp only [rot90, Prod.fst_neg, Prod.snd_neg] <;> omega
    rcases hb with hb | hb
    · have e1 : b + d ∈ S \ {a} := h.legal.2.2.1 (Or.inr ⟨⟨w, hwu, hb⟩, rfl⟩)
      have e2 := h1 b (b + d) ⟨⟨d, hdu, rfl⟩, Or.inl rfl, Or.inr e1⟩
      have e3 := h1 (a + d) (b + d) ⟨⟨w, hwu, by rw [hb]; abel⟩, Or.inr hd, Or.inr e1⟩
      exact e2.trans e3.symm
    · exact (h1 (a + d) b ⟨⟨w, hwu, hb⟩, Or.inr hd, Or.inl rfl⟩).symm
  have hr : ∀ u v, Rch ((S ∩ W) \ {a}) u v → f u = f v := by
    intro u v huv
    induction huv with
    | refl => rfl
    | tail _ hl ih =>
      exact ih.trans (h1 _ _ ⟨hl.1, Or.inr ⟨hl.2.1.1.1, hl.2.1.2⟩, Or.inr ⟨hl.2.2.1.1, hl.2.2.2⟩⟩)
  have hn : ∀ v ∈ S, grid.Adj v a → f v = f (a + d) := fun v hv hva =>
    hr _ _ (h.detour v (a + d) hv hd.1 hva had)
  refine ⟨Function.update f a (f (a + d)), ?_, h2.trans (Set.ncard_le_ncard ?_ (hS.image _))⟩
  · rintro u v ⟨g1, g2, g3⟩
    by_cases hu : u = a
    · by_cases hv : v = a
      · rw [hu, hv]
      · rw [hu, Function.update_self, Function.update_of_ne hv]
        exact (hn v g3 (hu ▸ g1.symm)).symm
    · by_cases hv : v = a
      · rw [hv, Function.update_self, Function.update_of_ne hu]
        exact hn u g2 (hv ▸ g1)
      · rw [Function.update_of_ne hu, Function.update_of_ne hv]
        exact h1 u v ⟨g1, Or.inr ⟨g2, hu⟩, Or.inr ⟨g3, hv⟩⟩
  · rintro _ ⟨x, hx | hx, rfl⟩
    · refine ⟨a + d, hd.1, ?_⟩
      rw [Function.update_of_ne hd.2, show x = b from hx, hbd]
    · exact ⟨x, hx.1, Function.update_of_ne hx.2 _ _⟩

/-- **A local run does not increase the number of components.** -/
theorem Labels.run {c k : ℕ} {W S S' : Set Cell} (h : LocalRun c W S S') (hS : S.Finite)
    (hl : Labels S' k) : Labels S k := by
  obtain ⟨τ, h0, hc, hs⟩ := h
  have key : ∀ t ≤ c, (τ t).Finite ∧ (Labels (τ t) k → Labels S k) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨h0 ▸ hS, fun h => h0 ▸ h⟩
    | succ t ih =>
      intro ht
      obtain ⟨g1, g2⟩ := ih (by omega)
      rcases hs t (by omega) with h1 | ⟨a, b, d, h1, h2⟩
      · rw [h1]; exact ⟨g1, g2⟩
      · rw [h2]; exact ⟨(g1.subset Set.sdiff_subset).insert b, fun h => g2 (h.back g1 h1)⟩
  exact (key c le_rfl).2 (hc ▸ hl)

theorem Labels.max {S : Set Cell} (hS : S.Finite) : ∃ k, Labels S k ∧ ¬ Labels S (k + 1) := by
  by_contra hc
  have all : ∀ k, Labels S k := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0, fun _ _ _ => rfl, Nat.zero_le _⟩
    | succ k ih => exact by_contra fun h => hc ⟨k, ih, h⟩
  obtain ⟨f, -, h⟩ := all (S.ncard + 1)
  have := Set.ncard_image_le (f := f) hS
  omega

/-- **The next cell of a filling order touches the thick block or the content.** -/
theorem next_touch {c : ℕ} {A B : Cell} {X : Set Cell} {y : Cell} (hAB : A ≠ B) (hX : X ⊆ blk B)
    (hy : y ∈ body B \ X) (h : NextFill c A B X y) : ∃ p ∈ body A ∪ X, grid.Adj p y := by
  classical
  by_contra hn
  have hfin : (body A ∪ X).Finite :=
    ((blk_finite A).subset fun _ h => h.1).union ((blk_finite B).subset hX)
  have hyS : y ∉ body A ∪ X := by
    rintro (h1 | h1)
    · exact hAB (blk_unique h1.1 hy.1.1)
    · exact hy.2 h1
  obtain ⟨k, ⟨f, hf, hk⟩, hmax⟩ := Labels.max hfin
  obtain ⟨n, hn'⟩ := (hfin.image f).infinite_compl.nonempty
  have hrun := h (body A ∪ X) (mid A)
    (fun p hp => ⟨fun h1 => h1.resolve_left fun h2 => hAB (blk_unique h2.1 hp), Or.inr⟩)
    (fun p hp => absurd (Or.inl hp.1) hp.2) (mid_mem_spots A) (Or.inl (mid_mem_body A))
  refine hmax (Labels.run hrun hfin ⟨Function.update f y n, ?_, ?_⟩)
  · rintro u v ⟨g1, g2, g3⟩
    by_cases hu : u = y
    · by_cases hv : v = y
      · rw [hu, hv]
      · exact absurd ⟨v, (g3.resolve_left hv).1, hu ▸ g1.symm⟩ hn
    · by_cases hv : v = y
      · exact absurd ⟨u, (g2.resolve_left hu).1, hv ▸ g1⟩ hn
      · rw [Function.update_of_ne hu, Function.update_of_ne hv]
        exact hf u v ⟨g1, (g2.resolve_left hu).1, (g3.resolve_left hv).1⟩
  · have e : (insert n (f '' (body A ∪ X))).ncard = (f '' (body A ∪ X)).ncard + 1 :=
      Set.ncard_insert_of_notMem hn' (hfin.image f)
    have hsub : insert n (f '' (body A ∪ X)) ⊆
        Function.update f y n '' insert y ((body A ∪ X) \ {mid A}) := by
      rintro _ (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨y, Or.inl rfl, Function.update_self _ _ _⟩
      · by_cases hxq : x = mid A
        · have ha : grid.Adj (mid A) ((mid A).1 + 1, (mid A).2) := rest_adj.2 (Or.inl ⟨rfl, rfl⟩)
          have h1 := ((spot_nb (mid_mem_spots A)).2 _ ha).1
          refine ⟨((mid A).1 + 1, (mid A).2), Or.inr ⟨Or.inl h1, fun h2 => ?_⟩, ?_⟩
          · have := congrArg Prod.fst (show ((mid A).1 + 1, (mid A).2) = mid A from h2)
            simp only at this
            omega
          · rw [Function.update_of_ne fun h2 => hyS (by rw [← h2]; exact Or.inl h1), hxq]
            exact (hf _ _ ⟨ha, Or.inl (mid_mem_body A), Or.inl h1⟩).symm
        · exact ⟨x, Or.inr ⟨hx, hxq⟩, Function.update_of_ne (fun h2 => hyS (by rw [← h2]; exact hx)) _ _⟩
    have := Set.ncard_le_ncard hsub (((hfin.subset Set.sdiff_subset).insert y).image _)
    omega

/-! ## The obligation -/

/-- **R**: without the material of a leaf the shape is connected, whatever spots of the other full blocks
are empty. -/
theorem restStmt : RestStmt := by
  intro σ a b S hσ hab hbr hS hmiss
  obtain ⟨R, hR⟩ : ∃ R, R = S \ (σ.fil ∩ blk b) := ⟨_, rfl⟩
  rw [← hR]
  have hmem : ∀ p ∈ S, p ∉ blk b → p ∈ R := fun p h1 h2 => hR ▸ ⟨h1, fun h3 => h2 h3.2⟩
  have hth : ∀ x, x ≠ b → Full σ x → Thick R x := by
    rintro x h1 h2 p ⟨hp, hpR⟩
    have hpS : p ∉ S := fun h => hpR (hmem p h fun h3 => h1 (blk_unique hp.1 h3))
    obtain ⟨x', -, -, h4⟩ := hmiss p (h2 hp) hpS
    obtain rfl := blk_unique hp.1 (spot_nb h4).1.1
    exact h4
  have hrT := hth σ.r hbr.symm hσ.rootFull
  have hblk : ∀ x, x ≠ b → Full σ x → Rch R (cen σ.r) (cen x) → ∀ p ∈ R, p ∈ blk x →
      Rch R (cen σ.r) p := fun x h1 h2 h3 p hp hpx => h3.trans (rest_thick (hth x h1 h2) hp hpx)
  -- the tree
  have htree : ∀ x, Relation.ReflTransGen σ.H.Adj σ.r x →
      (Full σ x ∧ x ≠ b ∧ Rch R (cen σ.r) (cen x)) ∨
      ∃ z, Leaf σ z x ∧ Full σ z ∧ z ≠ b ∧ Rch R (cen σ.r) (cen z) := by
    intro x hx
    induction hx with
    | refl => exact Or.inl ⟨hσ.rootFull, hbr.symm, Relation.ReflTransGen.refl⟩
    | @tail x x' _ hl ih =>
      rcases ih with ⟨h1, h2, h3⟩ | ⟨z, h1, h2, h3, h4⟩
      · by_cases hx' : x' = b
        · subst hx'
          obtain rfl := hab.2 x hl
          exact Or.inr ⟨x, hab, h1, h2, h3⟩
        · obtain ⟨-, hT, hg⟩ := hσ.edge x x' hl
          rcases hσ.part x' hT with h4 | ⟨a', m, y, j, h4, -⟩
          · exact Or.inl ⟨h4, hx', h3.trans (rest_next hg (hth x h2 h1) (hth x' hx' h4))⟩
          · obtain rfl := h4.2 x hl
            exact Or.inr ⟨x, h4, h1, h2, h3⟩
      · obtain rfl := h1.2 x' hl.symm
        exact Or.inl ⟨h2, h3, h4⟩
  -- the living cells
  have hal : ∀ p ∈ σ.al, p ∈ R ∨ ∃ x, x ≠ b ∧ Full σ x ∧ p ∈ spots x := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact Or.inl (hR ▸ ⟨hpS, fun h => Set.disjoint_left.1 hσ.dis hp h.1⟩)
    · exact Or.inr (hmiss p (Or.inl hp) hpS)
  have hlive : ∀ p ∈ σ.al, (p ∈ R ∧ Rch R (cen σ.r) p) ∨
      ∃ x, x ≠ b ∧ Full σ x ∧ p ∈ spots x ∧ Rch R (cen σ.r) (cen x) := by
    rcases hσ.att with h0 | ⟨p, hp, hpr⟩
    · intro p hp
      rw [h0] at hp
      exact absurd hp (Set.notMem_empty p)
    have base : (p ∈ R ∧ Rch R (cen σ.r) p) ∨
        ∃ x, x ≠ b ∧ Full σ x ∧ p ∈ spots x ∧ Rch R (cen σ.r) (cen x) := by
      by_cases hpb : p ∈ blk σ.r
      · rcases hal p hp with h1 | ⟨x, h1, h2, h3⟩
        · exact Or.inl ⟨h1, rest_thick hrT h1 hpb⟩
        · obtain rfl := blk_unique hpb (spot_nb h3).1.1
          exact Or.inr ⟨_, h1, h2, h3, Relation.ReflTransGen.refl⟩
      · obtain ⟨q, hq, hpq⟩ := hpr.resolve_left hpb
        have hqR : q ∈ R := by
          by_contra hqR
          exact hpb ((spot_nb (hrT ⟨hq, hqR⟩)).2 p hpq.symm).1.1
        rcases hal p hp with h1 | ⟨x, h1, h2, h3⟩
        · exact Or.inl ⟨h1, (rest_thick hrT hqR hq.1).tail ⟨hpq.symm, hqR, h1⟩⟩
        · have h4 := ((spot_nb h3).2 q hpq).1.1
          obtain rfl := blk_unique hq.1 h4
          exact absurd (spot_nb h3).1.1 hpb
    have hc : ConnectedShape σ.al := by
      rcases hσ.alive with h0 | h0
      · rw [h0] at hp
        exact absurd hp (Set.notMem_empty p)
      · exact h0
    intro p' hp'
    have hr := rch_of_conn hc hp hp'
    clear hp'
    induction hr with
    | refl => exact base
    | @tail u v _ hl ih =>
      obtain ⟨g1, g2, g3⟩ := hl
      rcases hal v g3 with h1 | ⟨x, h1, h2, h3⟩
      · refine Or.inl ⟨h1, ?_⟩
        rcases ih with ⟨h4, h5⟩ | ⟨x, h4, h5, h6, h7⟩
        · exact h5.tail ⟨g1, h4, h1⟩
        · exact hblk x h4 h5 h7 v h1 ((spot_nb h6).2 v g1).1.1
      · refine Or.inr ⟨x, h1, h2, h3, ?_⟩
        have h8 := ((spot_nb h3).2 u g1.symm).1.1
        rcases ih with ⟨h4, h5⟩ | ⟨x', -, -, h6, h7⟩
        · exact h5.trans (rest_symm (rest_thick (hth x h1 h2) h4 h8))
        · obtain rfl := blk_unique h8 (spot_nb h6).1.1
          exact h7
  have hlive' : ∀ p ∈ σ.al, p ∈ R → Rch R (cen σ.r) p := by
    intro p hp hpR
    rcases hlive p hp with h1 | ⟨x, h1, h2, h3, h4⟩
    · exact h1.2
    · exact hblk x h1 h2 h4 p hpR (spot_nb h3).1.1
  -- all cells
  refine conn_of_rch (cen_mem hrT) fun p hpR => ?_
  have hpS : p ∈ S ∧ p ∉ σ.fil ∩ blk b := by rw [hR] at hpR; exact hpR
  rcases hS hpS.1 with hp | hp
  · exact hlive' p hp hpR
  obtain ⟨x, hx, hpx⟩ := hσ.home p hp
  have hxb : x ≠ b := by
    rintro rfl
    exact hpS.2 ⟨hp, hpx⟩
  by_cases hxT : x ∈ σ.T
  · have hreach := htree x ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hσ.reach x hxT))
    by_cases hxf : Full σ x
    · rcases hreach with ⟨-, -, h1⟩ | ⟨z, h1, h2, h3, h4⟩
      · exact hblk x hxb hxf h1 p hpR hpx
      · have h5 := rest_next (hσ.edge z x h1.1).2.2 (hth z h3 h2) (hth x hxb hxf)
        exact hblk x hxb hxf (h4.trans h5) p hpR hpx
    · obtain ⟨z, h1, h2, h3, h4⟩ := hreach.resolve_left fun h => hxf h.1
      obtain ⟨a', m, y, j, g1, -, g3, g4, g5⟩ := (hσ.part x hxT).resolve_left hxf
      obtain rfl := g1.unique h1
      have hzx : a' ≠ x := g1.1.ne
      have hall : ∀ q ∈ blk x, q ∈ σ.al ∪ σ.fil → q ∈ R := by
        intro q hq hqU
        refine hmem q ?_ fun h => hxb (blk_unique hq h)
        by_contra hqS
        obtain ⟨x', -, k1, k2⟩ := hmiss q hqU hqS
        obtain rfl := blk_unique hq (spot_nb k2).1.1
        exact hxf k1
      have hy : ∀ i, i < j → y i ∈ body x ∧ y i ∈ R := by
        intro i hi
        have k := ((g3.cells (y i)).2 ⟨i, hi.trans g4, rfl⟩).1
        exact ⟨k, hall _ k.1 (Or.inr ((g5 _ k.1).2 ⟨i, hi, rfl⟩))⟩
      have hlink : ∀ i, i < j → Rch R (cen σ.r) (y i) := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
        intro hi
        have hnot : y i ∉ (σ.al ∩ blk x) ∪ {p | ∃ i' < i, p = y i'} := by
          rintro (k | ⟨i', k1, k2⟩)
          · exact ((g3.cells (y i)).2 ⟨i, hi.trans g4, rfl⟩).2 k
          · have := g3.inj i (hi.trans g4) i' (k1.trans (hi.trans g4)) k2
            omega
        have hsub : (σ.al ∩ blk x) ∪ {p | ∃ i' < i, p = y i'} ⊆ blk x := by
          rintro q (k | ⟨i', k1, rfl⟩)
          · exact k.2
          · exact (hy i' (k1.trans hi)).1.1
        obtain ⟨q, hq, hqa⟩ := next_touch hzx hsub ⟨(hy i hi).1, hnot⟩ (g3.next i (hi.trans g4))
        rcases hq with hq | hq | ⟨i', k1, rfl⟩
        · have hqR : q ∈ R := by
            by_contra hqR
            have k := ((spot_nb (hth a' h3 h2 ⟨hq, hqR⟩)).2 _ hqa).1.1
            exact hzx (blk_unique k (hy i hi).1.1)
          exact (hblk a' h3 h2 h4 q hqR hq.1).tail ⟨hqa, hqR, (hy i hi).2⟩
        · have hqR := hall q hq.2 (Or.inl hq.1)
          exact (hlive' q hq.1 hqR).tail ⟨hqa, hqR, (hy i hi).2⟩
        · exact (ih i' k1 (k1.trans hi)).tail ⟨hqa, (hy i' (k1.trans hi)).2, (hy i hi).2⟩
      obtain ⟨i, hi, rfl⟩ := (g5 p hpx).1 hp
      exact hlink i hi
  · obtain ⟨hxf, h1⟩ := hσ.hole x (hx.resolve_left hxT)
    obtain ⟨q, hq, hqx⟩ := (h1 hxT).1
    refine hblk x hxb hxf ?_ p hpR hpx
    rcases hlive q hq with ⟨h2, h3⟩ | ⟨x', -, -, h2, h3⟩
    · exact h3.trans (rest_symm (rest_thick (hth x hxb hxf) h2 hqx))
    · obtain rfl := blk_unique hqx (spot_nb h2).1.1
      exact h3

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
