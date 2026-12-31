module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# Separated families of edges are light (hub task #6286)

The graph-theoretic part of [Baligacs2026Constant] (arXiv 2612.00170), section 3.3.

| source | Lean name | status |
|---|---|---|
| Lemma 11 (forest selection), p. 10, in the form "the edges merge at least half as many components" | `card_merge`, `basis`, `rank_le` | PROVED |
| proof of Lemma 12, p. 11: a tree on `Z` pruned to at most `2 abs Z` abstract edges | `prune` | PROVED |
| Observation 10 (packing), p. 10, in the form used: few designated endpoints see another endpoint | `far_edges`, `bad_card` | PROVED |
| Lemma 12 (tree exchange), p. 11 | `exchange` | PROVED (constant 132 for 64) |
| Theorem 9 (separated families are light), p. 10 | `lightness` | PROVED (constant 132 for 64) |

Differences from the paper, none of which weakens the use made of the theorem.
* A tree is a finite set of weighted triples `(u, v, c)`; a triple stands for a walk of weight at
  most `c`.  Connectivity is the generated equivalence `cn`.
* The start tree need not be a minimum spanning tree: any closed or open walk through all nodes
  serves, so the bound is against the weight of a tour.
* The separation constant is `132` (the paper has `γ ≥ 64`), because the packing step here
  uses disjoint balls instead of a depth-first tour.
* Only the edges of the family need weights that are powers of two times `W0`.
-/

namespace MobilityMatters.Survey.OnlineExploration.Constant

open Classical

/-! ## Walks with a bound on their weight -/

section Walks

variable {V : Type} {R R' : V → V → Prop} {c c' : V → V → ℝ}

/-- **A walk of weight at most `r`** from `u` to `v` along `R`; `l` lists the nodes after `u`. -/
def Pth (R : V → V → Prop) (c : V → V → ℝ) : V → List V → V → ℝ → Prop
  | u, [], v, r => u = v ∧ 0 ≤ r
  | u, a :: l, v, r => R u a ∧ Pth R c a l v (r - c u a)

/-- **`v` is within `r` of `u`** along `R`. -/
def Nr (R : V → V → Prop) (c : V → V → ℝ) (u v : V) (r : ℝ) : Prop := ∃ l, Pth R c u l v r

/-- A walk witnessing `Pth R c u l v r` also witnesses `Pth R c u l v r'`
when `r ≤ r'`: the same list `l` and the same steps along `R` are used, only
the budget is enlarged. -/
theorem Pth.mono_r : ∀ {l : List V} {u v : V} {r r' : ℝ}, Pth R c u l v r → r ≤ r' →
    Pth R c u l v r'
  | [], _, _, _, _, h, hr => ⟨h.1, h.2.trans hr⟩
  | _ :: _, _, _, _, _, h, hr => ⟨h.1, Pth.mono_r h.2 (by linarith)⟩

/-- Transfer a walk from `(R, c)` to `(R', c')` when `h` says every `R`-step
is also an `R'`-step and costs no more under `c'` than under `c`. The walk
`Pth R c u l v r` with the same list `l` is then a walk `Pth R' c' u l v r`
with the same budget `r`. -/
theorem Pth.imp (h : ∀ a b, R a b → R' a b ∧ c' a b ≤ c a b) : ∀ {l : List V} {u v : V} {r : ℝ},
    Pth R c u l v r → Pth R' c' u l v r
  | [], _, _, _, hp => hp
  | _ :: _, _, _, _, hp =>
    ⟨(h _ _ hp.1).1, Pth.mono_r (Pth.imp h hp.2) (by linarith [(h _ _ hp.1).2])⟩

/-- Concatenating two walks along the same `R` and `c`: a walk
`Pth R c u l v r` followed by a walk `Pth R c v l' w r'` gives a walk
`Pth R c u (l ++ l') w (r + r')`, with the budgets added. -/
theorem Pth.append : ∀ {l l' : List V} {u v w : V} {r r' : ℝ}, Pth R c u l v r →
    Pth R c v l' w r' → Pth R c u (l ++ l') w (r + r')
  | [], _, _, _, _, _, _, h, h' => by
    obtain ⟨rfl, h0⟩ := h
    exact Pth.mono_r h' (by linarith)
  | _ :: _, _, _, _, _, _, _, h, h' =>
    ⟨h.1, Pth.mono_r (Pth.append h.2 h') (by linarith)⟩

/-- If every `R`-step has nonnegative cost (`hc`), then any budget `r` of a
walk `Pth R c u l v r` satisfies `0 ≤ r`: the empty walk requires `0 ≤ r`
directly, and each step subtracts a nonnegative cost. -/
theorem Pth.nonneg (hc : ∀ a b, R a b → 0 ≤ c a b) : ∀ {l : List V} {u v : V} {r : ℝ},
    Pth R c u l v r → 0 ≤ r
  | [], _, _, _, h => h.2
  | _ :: _, _, _, _, h => by
    have := Pth.nonneg hc h.2
    have := hc _ _ h.1
    linarith

/-- Reflexivity of `Nr`: with `0 ≤ r`, the empty list witnesses
`Nr R c u u r`. -/
theorem Nr.refl {u : V} {r : ℝ} (h : 0 ≤ r) : Nr R c u u r := ⟨[], rfl, h⟩

/-- Enlarging the budget of an `Nr` witness: if `Nr R c u v r` and
`r ≤ r'`, then `Nr R c u v r'` with the same witnessing list. -/
theorem Nr.mono {u v : V} {r r' : ℝ} (h : Nr R c u v r) (hr : r ≤ r') : Nr R c u v r' :=
  h.imp fun _ hl => hl.mono_r hr

/-- Transfer an `Nr` witness from `(R, c)` to `(R', c')` when `h` says every
`R`-step is an `R'`-step of no greater `c'`-cost than `c`-cost: the same list
and budget witness `Nr R' c' u v r`. -/
theorem Nr.imp (h : ∀ a b, R a b → R' a b ∧ c' a b ≤ c a b) {u v : V} {r : ℝ}
    (hn : Nr R c u v r) : Nr R' c' u v r := Exists.imp (fun _ hl => Pth.imp h hl) hn

/-- Transitivity of `Nr` along `R` and `c`: witnesses for `u` to `v` with
budget `r` and for `v` to `w` with budget `r'` concatenate to a witness for
`u` to `w` with budget `r + r'`. -/
theorem Nr.trans {u v w : V} {r r' : ℝ} (h : Nr R c u v r) (h' : Nr R c v w r') :
    Nr R c u w (r + r') := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨_, hl.append hl'⟩

/-- A single `R`-step `h : R u v` gives the witness `[v]` for
`Nr R c u v (c u v)`, with budget exactly the cost of that step. -/
theorem Nr.single {u v : V} (h : R u v) : Nr R c u v (c u v) := ⟨[v], h, rfl, by simp⟩

/-- If every `R`-step has nonnegative cost (`hc`), then the budget `r` of
any `Nr R c u v r` satisfies `0 ≤ r`, via the underlying `Pth` witness. -/
theorem Nr.nonneg (hc : ∀ a b, R a b → 0 ≤ c a b) {u v : V} {r : ℝ} (h : Nr R c u v r) :
    0 ≤ r := by
  obtain ⟨l, hl⟩ := h
  exact hl.nonneg hc

/-- Symmetry of `Nr` when `R` is symmetric (`hR`) and `c` is symmetric
(`hc`): a witness `Nr R c u v r` reverses, step by step, to a witness
`Nr R c v u r` with the same budget `r`. -/
theorem Nr.symm (hR : ∀ a b, R a b → R b a) (hc : ∀ a b, c a b = c b a) {u v : V} {r : ℝ}
    (h : Nr R c u v r) : Nr R c v u r := by
  obtain ⟨l, hl⟩ := h
  induction l generalizing u r with
  | nil => obtain ⟨rfl, h0⟩ := hl; exact Nr.refl h0
  | cons a l ih =>
    have h1 := (ih hl.2).trans (Nr.single (c := c) (hR _ _ hl.1))
    exact h1.mono (by rw [hc a u]; linarith)

end Walks

/-! ## Components of a finite set of weighted triples -/

section Components

variable {V : Type}

/-- The connectivity of a finite set of triples `(u, v, c)`. -/
def cn (E : Finset (V × V × ℝ)) : Setoid V :=
  Relation.EqvGen.setoid fun a b => ∃ c, (a, b, c) ∈ E

/-- `cn E` is the equivalence generated by the endpoint pairs of the triples
in `E`. If `h` gives `s e.1 e.2.1` for every `e ∈ E`, then `cn E a b`
implies `s a b`: induction on the generated equivalence, using `h` for the
generating steps and the reflexivity, symmetry and transitivity of `s`. -/
theorem cn_le {E : Finset (V × V × ℝ)} {s : Setoid V} (h : ∀ e ∈ E, s e.1 e.2.1) {a b : V}
    (hab : cn E a b) : s a b := by
  have hab' : Relation.EqvGen (fun a b => ∃ c, (a, b, c) ∈ E) a b := hab
  induction hab' with
  | rel x y hxy => obtain ⟨c, hc⟩ := hxy; exact h _ hc
  | refl x => exact s.refl x
  | symm x y h1 ih => exact s.symm (ih h1)
  | trans x y z h1 h2 ih1 ih2 => exact s.trans (ih1 h1) (ih2 h2)

/-- A triple `e ∈ E` is a generating step for `cn E`, witnessed by its weight `e.2.2`: the endpoints `e.1` and `e.2.1` are therefore `cn E`-equivalent. -/
theorem cn_mem {E : Finset (V × V × ℝ)} {e : V × V × ℝ} (h : e ∈ E) : cn E e.1 e.2.1 :=
  Relation.EqvGen.rel _ _ ⟨e.2.2, h⟩

/-- Widening the triple set preserves connectivity: if `E ⊆ E'` and `hab : cn E a b`, then `a` and `b` are also `cn E'`-equivalent, since every generating triple of `E` is one of `E'`. -/
theorem cn_mono {E E' : Finset (V × V × ℝ)} (h : E ⊆ E') {a b : V} (hab : cn E a b) :
    cn E' a b := cn_le (fun _ he => cn_mem (h he)) hab

/-- Extensionality for `cn`: if every triple of `E` joins its endpoints in `cn E'` (`h`) and every triple of `E'` joins its endpoints in `cn E` (`h'`), then `cn E = cn E'` as setoids. -/
theorem cn_ext {E E' : Finset (V × V × ℝ)} (h : ∀ e ∈ E, cn E' e.1 e.2.1)
    (h' : ∀ e ∈ E', cn E e.1 e.2.1) : cn E = cn E' :=
  Setoid.ext fun _ _ => ⟨cn_le h, cn_le h'⟩

/-- The number of components. -/
noncomputable def cc (E : Finset (V × V × ℝ)) : ℕ := Nat.card (Quotient (cn E))

variable [Finite V]

/-- An edge between two components merges them. -/
theorem cc_insert_lt {A : Finset (V × V × ℝ)} {e : V × V × ℝ} (h : ¬ cn A e.1 e.2.1) :
    cc (insert e A) + 1 ≤ cc A := by
  let f : Quotient (cn A) → Quotient (cn (insert e A)) :=
    Quotient.map' id fun a b hab => cn_mono (Finset.subset_insert e A) hab
  have hs : Function.Surjective f := by
    intro k
    induction k using Quotient.inductionOn with
    | h a => exact ⟨Quotient.mk _ a, rfl⟩
  have hi : ¬ Function.Injective f := by
    intro hi
    refine h (Quotient.exact (hi (a₁ := Quotient.mk _ e.1) (a₂ := Quotient.mk _ e.2.1) ?_))
    exact Quotient.sound (cn_mem (Finset.mem_insert_self e A))
  have := Fintype.ofFinite (Quotient (cn A))
  have := Fintype.ofFinite (Quotient (cn (insert e A)))
  unfold cc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective f hs hi

/-- One edge merges at most two components. -/
theorem cc_le_insert (A : Finset (V × V × ℝ)) (e : V × V × ℝ) : cc A ≤ cc (insert e A) + 1 := by
  let ψ : V → Quotient (cn A) := fun a =>
    if (Quotient.mk (cn A) a) = Quotient.mk _ e.2.1 then Quotient.mk _ e.1 else Quotient.mk _ a
  have hψ : ∀ a b, cn (insert e A) a b → ψ a = ψ b := by
    intro a b hab
    refine cn_le (s := Setoid.ker ψ) ?_ hab
    intro x hx
    show ψ x.1 = ψ x.2.1
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp [ψ]
    · have : Quotient.mk (cn A) x.1 = Quotient.mk _ x.2.1 := Quotient.sound (cn_mem hx)
      simp only [ψ, this]
  let f : Quotient (cn A) → Option (Quotient (cn (insert e A))) := fun k =>
    if k = Quotient.mk _ e.2.1 then none else some
      (Quotient.map' id (fun a b hab => cn_mono (Finset.subset_insert e A) hab) k)
  have hi : Function.Injective f := by
    intro k k' hk
    by_cases h1 : k = Quotient.mk _ e.2.1
    · by_cases h2 : k' = Quotient.mk _ e.2.1
      · rw [h1, h2]
      · simp [f, h1, h2] at hk
    · by_cases h2 : k' = Quotient.mk _ e.2.1
      · simp [f, h1, h2] at hk
      · simp only [f, ite_eq_right h1, ite_eq_right h2, Option.some.injEq] at hk
        induction k using Quotient.inductionOn with
        | h a =>
          induction k' using Quotient.inductionOn with
          | h b =>
            have := hψ a b (Quotient.exact hk)
            simpa only [ψ, ite_eq_right h1, ite_eq_right h2] using this
  have := Nat.card_le_card_of_injective f hi
  rwa [Finite.card_option] at this

/-- Adding `B` lowers the number of components by at most `abs B`. -/
theorem rank_le (A B : Finset (V × V × ℝ)) : cc A ≤ cc (A ∪ B) + B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert e B he ih =>
    rw [Finset.card_insert_of_notMem he, Finset.union_insert]
    have := cc_le_insert (A ∪ B) e
    omega

/-- **A basis of `B` over `A`**: a subset with the same connectivity and no redundant edge. -/
theorem basis (A B : Finset (V × V × ℝ)) :
    ∃ B' ⊆ B, cn (A ∪ B') = cn (A ∪ B) ∧ B'.card + cc (A ∪ B) ≤ cc A := by
  induction B using Finset.induction_on with
  | empty => exact ⟨∅, le_refl _, rfl, by simp⟩
  | insert e B he ih =>
    obtain ⟨B', hs, hcn, hcard⟩ := ih
    by_cases h : cn (A ∪ B) e.1 e.2.1
    · have h2 : cn (A ∪ insert e B) = cn (A ∪ B) := by
        refine cn_ext (fun x hx => ?_) fun x hx => cn_mem ?_
        · rw [Finset.union_insert] at hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h
          · exact cn_mem hx
        · rw [Finset.union_insert]; exact Finset.mem_insert_of_mem hx
      refine ⟨B', hs.trans (Finset.subset_insert _ _), hcn.trans h2.symm, ?_⟩
      unfold cc at hcard ⊢
      rw [h2]; exact hcard
    · refine ⟨insert e B', Finset.insert_subset_insert _ hs, ?_, ?_⟩
      · rw [Finset.union_insert, Finset.union_insert]
        refine cn_ext (fun x hx => ?_) fun x hx => ?_
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact cn_mem (Finset.mem_insert_self _ _)
          · refine cn_mono (Finset.subset_insert _ _) ?_
            rw [← hcn]; exact cn_mem hx
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact cn_mem (Finset.mem_insert_self _ _)
          · refine cn_mono (Finset.subset_insert _ _) ?_
            rw [hcn]; exact cn_mem hx
      · have h1 := cc_insert_lt h
        have h2 := Finset.card_insert_le e B'
        rw [Finset.union_insert]
        omega

/-- **Forest selection, counted**: if every node of `G` is joined by the coarser relation `s'` to
a node it is not joined to by `s`, and the nodes of `G` lie in distinct `s`-components, then `s'`
has at least `abs G / 2` components fewer than `s`. -/
theorem card_merge {s s' : Setoid V} (hss : ∀ a b, s a b → s' a b) (G : Finset V)
    (hG : ∀ p ∈ G, ∀ p' ∈ G, s p p' → p = p') (hq : ∀ p ∈ G, ∃ q, s' p q ∧ ¬ s p q) :
    2 * Nat.card (Quotient s') + G.card ≤ 2 * Nat.card (Quotient s) := by
  have := Fintype.ofFinite (Quotient s)
  have := Fintype.ofFinite (Quotient s')
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let π : Quotient s → Quotient s' := Quotient.map' id hss
  have e1 : Fintype.card (Quotient s) =
      ∑ C : Quotient s', (Finset.univ.filter fun k => π k = C).card :=
    Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  have e2 : G.card = ∑ C : Quotient s', (G.filter fun p => Quotient.mk s' p = C).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun p => Quotient.mk s' p) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  have e3 : Fintype.card (Quotient s') = ∑ _C : Quotient s', 1 := by simp
  rw [e1, e2, e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun C _ => ?_
  set K := Finset.univ.filter fun k => π k = C with hK
  set g := G.filter fun p => Quotient.mk s' p = C with hg
  have h1 : g.card ≤ K.card := by
    refine Finset.card_le_card_of_injOn (fun p => Quotient.mk s p) ?_ ?_
    · intro p hp
      have hp := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.2⟩)
    · intro p hp p' hp' he
      exact hG p (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1 p'
        (Finset.mem_filter.1 (Finset.mem_coe.1 hp')).1 (Quotient.exact he)
  have h2 : 1 ≤ K.card := by
    induction C using Quotient.inductionOn with
    | h a => exact Finset.card_pos.2 ⟨Quotient.mk s a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  rcases Nat.eq_zero_or_pos g.card with h0 | h0
  · omega
  · obtain ⟨p, hp⟩ := Finset.card_pos.1 h0
    have hp := Finset.mem_filter.1 hp
    obtain ⟨q, hq1, hq2⟩ := hq p hp.1
    have : 1 < K.card := by
      refine Finset.one_lt_card.2 ⟨Quotient.mk s p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.2⟩,
        Quotient.mk s q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, fun h => hq2 (Quotient.exact h)⟩
      rw [← hp.2]; exact Quotient.sound (s'.symm hq1)
    omega

end Components

/-! ## Pruning -/

section Prune

variable {V : Type} [Fintype V]

omit [Fintype V] in
/-- The sum of `f` over `A ∪ B` is at most the sum over `A` plus the sum over `B`. Only nonnegativity on `B` (`h`) is needed: elements of `A ∩ B` are counted twice on the right, and their contribution is nonnegative because `A ∩ B ⊆ B`. -/
theorem sum_union_le {α : Type} [DecidableEq α] {f : α → ℝ} {A B : Finset α} (h : ∀ x ∈ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  rw [← Finset.sum_union_inter]
  have : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x hx => h x (Finset.mem_inter.1 hx).2
  linarith

omit [Fintype V] in
/-- If a map `φ` that fixes `Z` sends every edge of `E` into a component of `E'`, then `E'`
connects the nodes of `Z` that `E` connects. -/
theorem cn_of_map {E E' : Finset (V × V × ℝ)} (φ : V → V)
    (h : ∀ e ∈ E, cn E' (φ e.1) (φ e.2.1)) {a b : V} (hab : cn E a b) : cn E' (φ a) (φ b) :=
  cn_le (s := (cn E').comap φ) h hab

/-- **Pruning**: edges that connect `Z` can be replaced by at most `2 abs Z` edges that connect
`Z`, without increasing the weight.  `D u v c` says that a walk of weight at most `c` exists. -/
theorem prune {D : V → V → ℝ → Prop} (hsymm : ∀ u v c, D u v c → D v u c)
    (htr : ∀ u v x c c', D u v c → D v x c' → D u x (c + c')) (hnn : ∀ u v c, D u v c → 0 ≤ c)
    (Z : Finset V) : ∀ (n : ℕ) (E : Finset (V × V × ℝ)), E.card = n →
      (∀ e ∈ E, D e.1 e.2.1 e.2.2) → (∀ z ∈ Z, ∀ z' ∈ Z, cn E z z') →
      ∃ E' : Finset (V × V × ℝ), (∀ e ∈ E', D e.1 e.2.1 e.2.2) ∧
        (∀ z ∈ Z, ∀ z' ∈ Z, cn E' z z') ∧
        ∑ e ∈ E', e.2.2 ≤ ∑ e ∈ E, e.2.2 ∧ E'.card ≤ 2 * Z.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hn hval hZ
  by_cases hsmall : E.card ≤ 2 * Z.card
  · exact ⟨E, hval, hZ, le_refl _, hsmall⟩
  have hc0 : ∀ e ∈ E, 0 ≤ e.2.2 := fun e he => hnn _ _ _ (hval e he)
  -- no redundant edge
  obtain ⟨B, hBE, hBcn, hBcard⟩ := basis (∅ : Finset (V × V × ℝ)) E
  rw [Finset.empty_union, Finset.empty_union] at hBcn
  rw [Finset.empty_union] at hBcard
  by_cases hBeq : B = E
  swap
  · have hlt : B.card < n := hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hBE, hBeq⟩)
    obtain ⟨E', h1, h2, h3, h4⟩ := ih _ hlt B rfl (fun e he => hval e (hBE he))
      (by rw [hBcn]; exact hZ)
    exact ⟨E', h1, h2, h3.trans (Finset.sum_le_sum_of_subset_of_nonneg hBE fun e he _ => hc0 e he),
      h4⟩
  rw [hBeq] at hBcard
  let deg : V → ℕ := fun v => (E.filter fun e => e.1 = v).card + (E.filter fun e => e.2.1 = v).card
  have hdeg : ∑ v, deg v = 2 * E.card := by
    have a1 : E.card = ∑ v : V, (E.filter fun e => e.1 = v).card :=
      Finset.card_eq_sum_card_fiberwise (s := E) (f := fun e : V × V × ℝ => e.1) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    have a2 : E.card = ∑ v : V, (E.filter fun e => e.2.1 = v).card :=
      Finset.card_eq_sum_card_fiberwise (s := E) (f := fun e : V × V × ℝ => e.2.1) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    simp only [deg, Finset.sum_add_distrib]
    omega
  have hpos : ∀ e ∈ E, deg e.1 ≠ 0 ∧ deg e.2.1 ≠ 0 := by
    intro e he
    have b1 : 0 < (E.filter fun x => x.1 = e.1).card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, rfl⟩⟩
    have b2 : 0 < (E.filter fun x => x.2.1 = e.2.1).card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, rfl⟩⟩
    simp only [deg]
    omega
  by_cases hv : ∃ v, v ∉ Z ∧ deg v ≠ 0 ∧ deg v ≤ 2
  · obtain ⟨v, hvZ, hv0, hv2⟩ := hv
    set Ev := E.filter fun e => e.1 = v ∨ e.2.1 = v with hEv
    set E0 := E.filter fun e => ¬ (e.1 = v ∨ e.2.1 = v) with hE0
    have hcards : Ev.card + E0.card = E.card := Finset.card_filter_add_card_filter_not _
    have hsums : ∑ e ∈ Ev, e.2.2 + ∑ e ∈ E0, e.2.2 = ∑ e ∈ E, e.2.2 :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hEv2 : Ev.card ≤ 2 := by
      have : Ev.card ≤ deg v := by
        rw [hEv, Finset.filter_or]; exact Finset.card_union_le _ _
      omega
    have hEv0 : 0 < Ev.card := by
      by_contra h0
      have h0 : Ev = ∅ := Finset.card_eq_zero.1 (by omega)
      apply hv0
      have c1 : (E.filter fun e => e.1 = v) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e he => ?_
        have he := Finset.mem_filter.1 he
        have : e ∈ Ev := Finset.mem_filter.2 ⟨he.1, Or.inl he.2⟩
        rw [h0] at this; exact absurd this (Finset.notMem_empty _)
      have c2 : (E.filter fun e => e.2.1 = v) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e he => ?_
        have he := Finset.mem_filter.1 he
        have : e ∈ Ev := Finset.mem_filter.2 ⟨he.1, Or.inr he.2⟩
        rw [h0] at this; exact absurd this (Finset.notMem_empty _)
      simp only [deg, c1, c2, Finset.card_empty]
    -- the other endpoint of an edge at `v`
    have hother : ∀ e ∈ Ev, ∃ u, D u v e.2.2 ∧ ((e.1 = v ∧ e.2.1 = u) ∨ (e.1 = u ∧ e.2.1 = v)) := by
      intro e he
      have he := Finset.mem_filter.1 he
      rcases he.2 with h | h
      · exact ⟨e.2.1, hsymm _ _ _ (h ▸ hval e he.1), Or.inl ⟨h, rfl⟩⟩
      · exact ⟨e.1, h ▸ hval e he.1, Or.inr ⟨rfl, h⟩⟩
    -- the reduction, with the new edge set as a parameter
    have finish : ∀ (E1 : Finset (V × V × ℝ)) (u : V), E1.card < E.card →
        (∀ e ∈ E1, D e.1 e.2.1 e.2.2) → ∑ e ∈ E1, e.2.2 ≤ ∑ e ∈ E, e.2.2 → E0 ⊆ E1 →
        (∀ e ∈ Ev, cn E1 (if e.1 = v then u else e.1) (if e.2.1 = v then u else e.2.1)) →
        ∃ E' : Finset (V × V × ℝ), (∀ e ∈ E', D e.1 e.2.1 e.2.2) ∧
          (∀ z ∈ Z, ∀ z' ∈ Z, cn E' z z') ∧
          ∑ e ∈ E', e.2.2 ≤ ∑ e ∈ E, e.2.2 ∧ E'.card ≤ 2 * Z.card := by
      intro E1 u hc1 hval1 hsum1 h01 hEv1
      have hconn : ∀ z ∈ Z, ∀ z' ∈ Z, cn E1 z z' := by
        intro z hz z' hz'
        have hz1 : z ≠ v := fun h => hvZ (h ▸ hz)
        have hz2 : z' ≠ v := fun h => hvZ (h ▸ hz')
        have := cn_of_map (E' := E1) (fun a => if a = v then u else a) (fun e he => ?_) (hZ z hz z' hz')
        · simpa only [ite_eq_right hz1, ite_eq_right hz2] using this
        · by_cases hev : e.1 = v ∨ e.2.1 = v
          · exact hEv1 e (Finset.mem_filter.2 ⟨he, hev⟩)
          · have hm : e ∈ E1 := h01 (Finset.mem_filter.2 ⟨he, hev⟩)
            push Not at hev
            simp only [ite_eq_right hev.1, ite_eq_right hev.2]
            exact cn_mem hm
      obtain ⟨E', h1, h2, h3, h4⟩ := ih _ (hn ▸ hc1) E1 rfl hval1 hconn
      exact ⟨E', h1, h2, h3.trans hsum1, h4⟩
    have hE0val : ∀ e ∈ E0, D e.1 e.2.1 e.2.2 := fun e he => hval e (Finset.mem_filter.1 he).1
    have hEvE : ∀ e ∈ Ev, e ∈ E := fun e he => (Finset.mem_filter.1 he).1
    have hcases : Ev.card = 1 ∨ Ev.card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
      obtain ⟨u, -, hu⟩ := hother e (by rw [he]; exact Finset.mem_singleton_self _)
      refine finish E0 u (by omega) hE0val ?_ (Finset.Subset.refl _) ?_
      · have : 0 ≤ ∑ e ∈ Ev, e.2.2 := Finset.sum_nonneg fun x hx => hc0 x (hEvE x hx)
        linarith
      · intro x hx
        rw [he, Finset.mem_singleton] at hx
        subst hx
        have : (if x.1 = v then u else x.1) = (if x.2.1 = v then u else x.2.1) := by
          rcases hu with ⟨a, b⟩ | ⟨a, b⟩
          · rw [ite_eq_left a, b]; split_ifs <;> rfl
          · rw [ite_eq_left b, a]; split_ifs <;> rfl
        rw [this]
    · obtain ⟨e, f, hef, he⟩ := Finset.card_eq_two.1 h2
      obtain ⟨u, hDu, hu⟩ := hother e (by rw [he]; simp)
      obtain ⟨x, hDx, hx⟩ := hother f (by rw [he]; simp)
      have hnew : D u x (e.2.2 + f.2.2) := htr _ _ _ _ _ hDu (hsymm _ _ _ hDx)
      have hsumEv : ∑ e ∈ Ev, e.2.2 = e.2.2 + f.2.2 := by rw [he, Finset.sum_pair hef]
      refine finish (insert (u, x, e.2.2 + f.2.2) E0) u ?_ ?_ ?_ (Finset.subset_insert _ _) ?_
      · have := Finset.card_insert_le (u, x, e.2.2 + f.2.2) E0
        omega
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hnew
        · exact hE0val y hy
      · by_cases hm : (u, x, e.2.2 + f.2.2) ∈ E0
        · rw [Finset.insert_eq_of_mem hm]
          have := hnn _ _ _ hnew
          linarith
        · rw [Finset.sum_insert hm]
          simp only
          linarith
      · intro y hy
        rw [he] at hy
        have hedge : cn (insert (u, x, e.2.2 + f.2.2) E0) u x :=
          cn_mem (e := (u, x, e.2.2 + f.2.2)) (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.1 hy with rfl | hy
        · have : (if y.1 = v then u else y.1) = (if y.2.1 = v then u else y.2.1) := by
            rcases hu with ⟨a, b⟩ | ⟨a, b⟩
            · rw [ite_eq_left a, b]; split_ifs <;> rfl
            · rw [ite_eq_left b, a]; split_ifs <;> rfl
          rw [this]
        · rw [Finset.mem_singleton] at hy
          subst hy
          rcases hx with ⟨a, b⟩ | ⟨a, b⟩
          · rw [ite_eq_left a, b]
            split_ifs
            · exact (cn _).refl _
            · exact hedge
          · rw [ite_eq_left b, a]
            split_ifs
            · exact (cn _).refl _
            · exact (cn _).symm hedge
  · -- all touched nodes outside `Z` have degree at least three: few edges
    exfalso
    push Not at hv
    apply hsmall
    set T := Finset.univ.filter fun v => deg v = 0 with hT
    have hTcc : T.card ≤ cc E := by
      have := Fintype.ofFinite (Quotient (cn E))
      unfold cc
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun v => Quotient.mk (cn E) v)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro a ha b hb hab
      have ha := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      have hb := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
      have := cn_le (s := Setoid.ker fun v => if deg v = 0 then some v else none) (fun e he => ?_)
        (Quotient.exact hab)
      · have h' : (if deg a = 0 then some a else none) = (if deg b = 0 then some b else none) := this
        rw [ite_eq_left ha, ite_eq_left hb] at h'
        exact Option.some.inj h'
      · show (if deg e.1 = 0 then some e.1 else none) = (if deg e.2.1 = 0 then some e.2.1 else none)
        rw [ite_eq_right (hpos e he).1, ite_eq_right (hpos e he).2]
    have hcc0 : cc (∅ : Finset (V × V × ℝ)) ≤ Fintype.card V := by
      unfold cc
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_surjective (fun v => Quotient.mk (cn ∅) v) Quotient.mk_surjective
    have hTn : T.card + (Finset.univ.filter fun v => ¬ deg v = 0).card = Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_filter_add_card_filter_not _
    have hkey : ∑ v : V, (if ¬ deg v = 0 then 3 else 0) ≤ ∑ v : V, (deg v + if v ∈ Z then 2 else 0) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h0 : deg v = 0
      · simp [h0]
      · by_cases hz : v ∈ Z
        · simp only [h0, hz, not_false_eq_true, ite_true]; omega
        · have := hv v hz h0
          simp only [h0, hz, not_false_eq_true, ite_true, ite_false]; omega
    rw [Finset.sum_add_distrib, hdeg, ← Finset.sum_filter, Finset.sum_const, ← Finset.sum_filter,
      Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, smul_eq_mul, smul_eq_mul]
      at hkey
    omega

end Prune

/-! ## The exchange step -/

section Exchange

variable {V : Type} {A : V → V → Prop} {w : V → V → ℝ}

/-- The edges lighter than `W`. -/
def Lt (A : V → V → Prop) (w : V → V → ℝ) (W : ℝ) (a b : V) : Prop := A a b ∧ w a b < W

/-- The weight `w_i` of the paper: edges of weight at least `W` count twice. -/
noncomputable def lv (w : V → V → ℝ) (W : ℝ) (a b : V) : ℝ :=
  if w a b < W then w a b else 2 * w a b

/-- A walk of `lv w W`-weight at most `r < 2 * W` (with all `w` weights nonnegative, `hw`) is already a walk of light steps: the same list `l`, endpoints `u` and `v`, and budget `r` witness `Pth (Lt A w W) w u l v r`, i.e. every step is an `A`-step of `w`-weight below `W`. The bound `r < 2 * W` rules out any step at weight `W` or above, which `lv w W` would have counted twice. -/
theorem light_of_lt (hw : ∀ a b, 0 ≤ w a b) {W : ℝ} : ∀ {l : List V} {u v : V} {r : ℝ},
    Pth A (lv w W) u l v r → r < 2 * W → Pth (Lt A w W) w u l v r
  | [], _, _, _, h, _ => h
  | a :: l, u, v, r, h, hr => by
    have h0 : 0 ≤ lv w W u a := by
      unfold lv; split_ifs <;> linarith [hw u a]
    have h1 := h.2.nonneg fun x y _ => (by unfold lv; split_ifs <;> linarith [hw x y])
    have h2 : w u a < W := by
      by_contra hn
      unfold lv at h1
      rw [ite_eq_right hn] at h1
      linarith
    have h3 : lv w W u a = w u a := ite_eq_left h2
    refine ⟨⟨h.1, h2⟩, ?_⟩
    have := light_of_lt hw h.2 (by linarith)
    rwa [h3] at this

/-- **Edges near `p`**: along a path of light triples from `p` to a node at distance at least `ρ`,
the triples that start within `ρ` weigh at least `ρ - 2 W`. -/
theorem far_edges (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) {W : ℝ} (hW : 0 < W)
    {L : Finset (V × V × ℝ)}
    (hL : ∀ e ∈ L, Nr (Lt A w W) w e.1 e.2.1 e.2.2 ∧ 0 ≤ e.2.2 ∧ e.2.2 < 2 * W)
    {H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → ∃ c, (a, b, c) ∈ L ∨ (b, a, c) ∈ L) {p t : V}
    (P : H.Walk p t) : P.IsPath → ∀ ρ : ℝ, (∀ r, Nr (Lt A w W) w p t r → ρ ≤ r) →
      ∃ B ⊆ L, ρ - 2 * W ≤ ∑ e ∈ B, e.2.2 ∧ ∀ e ∈ B, (∃ r < ρ, Nr (Lt A w W) w p e.1 r) ∧
        e.1 ∈ P.support ∧ e.2.1 ∈ P.support := by
  have hsy : ∀ {a b : V} {r : ℝ}, Nr (Lt A w W) w a b r → Nr (Lt A w W) w b a r :=
    fun h => h.symm (fun a b hab => ⟨hA _ _ hab.1, hws a b ▸ hab.2⟩) hws
  induction P with
  | nil =>
    intro _ ρ hρ
    have := hρ 0 (Nr.refl le_rfl)
    exact ⟨∅, Finset.empty_subset _, by simp; linarith, by simp⟩
  | @cons p v t h P ih =>
    intro hP ρ hρ
    rw [SimpleGraph.Walk.cons_isPath_iff] at hP
    obtain ⟨c, hc⟩ := hH _ _ h
    obtain ⟨e, heL, hec, hep⟩ : ∃ e ∈ L, e.2.2 = c ∧ ((e.1 = p ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = p)) := by
      rcases hc with hc | hc
      · exact ⟨_, hc, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, hc, rfl, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨hn, hc0, hc2⟩ := hL e heL
    rw [hec] at hn hc0 hc2
    have hpv : Nr (Lt A w W) w p v c := by
      rcases hep with ⟨a, b⟩ | ⟨a, b⟩
      · rwa [a, b] at hn
      · rw [a, b] at hn; exact hsy hn
    by_cases hle : ρ ≤ c
    · exact ⟨∅, Finset.empty_subset _, by simp; linarith, by simp⟩
    push Not at hle
    obtain ⟨B, hBL, hBs, hB⟩ := ih hP.1 (ρ - c) fun r hr => by linarith [hρ _ (hpv.trans hr)]
    have heB : e ∉ B := by
      intro he
      have := (hB e he).2
      rcases hep with ⟨a, b⟩ | ⟨a, b⟩
      · exact hP.2 (a ▸ this.1)
      · exact hP.2 (b ▸ this.2)
    refine ⟨insert e B, Finset.insert_subset heL hBL, ?_, ?_⟩
    · rw [Finset.sum_insert heB, hec]; linarith
    · intro x hx
      rw [SimpleGraph.Walk.support_cons]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rcases hep with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
          exact ⟨⟨0, by linarith, Nr.refl le_rfl⟩, List.mem_cons_self,
            List.mem_cons_of_mem _ P.start_mem_support⟩
        · rw [a, b]
          exact ⟨⟨c, hle, hpv⟩, List.mem_cons_of_mem _ P.start_mem_support, List.mem_cons_self⟩
      · obtain ⟨⟨r, hr, hr'⟩, h1, h2⟩ := hB x hx
        exact ⟨⟨c + r, by linarith, hpv.trans hr'⟩, List.mem_cons_of_mem _ h1,
          List.mem_cons_of_mem _ h2⟩

/-- **Packing**: designated endpoints that are joined by light triples to a node at distance at
least `132 W` are few, `64 W` of light triples for each. -/
theorem bad_card (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) {W : ℝ} (hW : 0 < W)
    {L : Finset (V × V × ℝ)}
    (hL : ∀ e ∈ L, Nr (Lt A w W) w e.1 e.2.1 e.2.2 ∧ 0 ≤ e.2.2 ∧ e.2.2 < 2 * W) (Q : Finset V)
    (hQ : ∀ p ∈ Q, ∃ t, cn L p t ∧ ∀ r, Nr (Lt A w W) w p t r → 132 * W ≤ r)
    (hsep : ∀ p ∈ Q, ∀ p' ∈ Q, p ≠ p' → ∀ r, Nr (Lt A w W) w p p' r → 132 * W ≤ r) :
    (Q.card : ℝ) * (64 * W) ≤ ∑ e ∈ L, e.2.2 := by
  have hsy : ∀ {a b : V} {r : ℝ}, Nr (Lt A w W) w a b r → Nr (Lt A w W) w b a r :=
    fun h => h.symm (fun a b hab => ⟨hA _ _ hab.1, hws a b ▸ hab.2⟩) hws
  let H : SimpleGraph V := SimpleGraph.fromRel fun a b => ∃ c, (a, b, c) ∈ L
  have hH : ∀ a b, H.Adj a b → ∃ c, (a, b, c) ∈ L ∨ (b, a, c) ∈ L := by
    rintro a b ⟨-, ⟨c, hc⟩ | ⟨c, hc⟩⟩
    · exact ⟨c, Or.inl hc⟩
    · exact ⟨c, Or.inr hc⟩
  have hex : ∀ p ∈ Q, ∃ B ⊆ L, 64 * W ≤ ∑ e ∈ B, e.2.2 ∧
      ∀ e ∈ B, ∃ r < 66 * W, Nr (Lt A w W) w p e.1 r := by
    intro p hp
    obtain ⟨t, ht, hr⟩ := hQ p hp
    have hreach : H.Reachable p t := by
      refine cn_le (s := H.reachableSetoid) (fun e he => ?_) ht
      by_cases h : e.1 = e.2.1
      · show H.Reachable e.1 e.2.1
        rw [h]
      · exact SimpleGraph.Adj.reachable ⟨h, Or.inl ⟨e.2.2, he⟩⟩
    obtain ⟨P, hP⟩ := hreach.exists_isPath
    obtain ⟨B, h1, h2, h3⟩ := far_edges hA hws hW hL hH P hP (66 * W)
      fun r h => by linarith [hr r h]
    exact ⟨B, h1, by linarith, fun e he => (h3 e he).1⟩
  choose! B hBL hBs hB using hex
  have hdisj : ∀ p ∈ Q, ∀ p' ∈ Q, p ≠ p' → Disjoint (B p) (B p') := by
    intro p hp p' hp' hne
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨r, hr, h1⟩ := hB p hp e he
    obtain ⟨r', hr', h2⟩ := hB p' hp' e he'
    linarith [hsep p hp p' hp' hne _ (h1.trans (hsy h2))]
  calc (Q.card : ℝ) * (64 * W) = ∑ _p ∈ Q, 64 * W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ Q, ∑ e ∈ B p, e.2.2 := Finset.sum_le_sum hBs
    _ = ∑ e ∈ Q.biUnion B, e.2.2 := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ e ∈ L, e.2.2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.biUnion_subset.2 hBL) fun e he _ => (hL e he).2.1

variable [Fintype V]

/-- **Tree exchange** ([Baligacs2026Constant] Lemma 12, p. 11).  `P` holds the designated endpoints
of the edges `(p, q p)` of weight `W`; `E` connects `Z`, measured with weights from `W` on
doubled.  A new set connects `Z`, measured with weights from `2 W` on doubled, and is lighter by
`W abs P / 2 - W abs Z / 32`. -/
theorem exchange (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) (hw : ∀ a b, 0 ≤ w a b)
    {W : ℝ} (hW : 0 < W) (Z P : Finset V) (q : V → V) (hPZ : P ⊆ Z) (hqZ : ∀ p ∈ P, q p ∈ Z)
    (hPA : ∀ p ∈ P, A p (q p) ∧ w p (q p) = W)
    (hsep1 : ∀ p ∈ P, ∀ r, Nr (Lt A w W) w p (q p) r → 132 * W ≤ r)
    (hsep2 : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ∀ r, Nr (Lt A w W) w p p' r → 132 * W ≤ r)
    (E : Finset (V × V × ℝ)) (hE : ∀ e ∈ E, Nr A (lv w W) e.1 e.2.1 e.2.2)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, cn E z z') :
    ∃ E' : Finset (V × V × ℝ), (∀ e ∈ E', Nr A (lv w (2 * W)) e.1 e.2.1 e.2.2) ∧
      (∀ z ∈ Z, ∀ z' ∈ Z, cn E' z z') ∧
      ∑ e ∈ E', e.2.2 + W * P.card / 2 ≤ ∑ e ∈ E, e.2.2 + W * Z.card / 32 := by
  have hlvs : ∀ (X : ℝ) a b, lv w X a b = lv w X b a := fun X a b => by unfold lv; rw [hws a b]
  have hlv0 : ∀ (X : ℝ) a b, 0 ≤ lv w X a b := fun X a b => by
    unfold lv; split_ifs <;> linarith [hw a b]
  obtain ⟨E1, hE1, hZ1, hsum1, hcard1⟩ := prune (D := Nr A (lv w W))
    (fun u v c h => h.symm hA (hlvs W)) (fun u v x c c' h h' => h.trans h')
    (fun u v c h => h.nonneg fun a b _ => hlv0 W a b) Z _ E rfl hE hZ
  have hE10 : ∀ e ∈ E1, 0 ≤ e.2.2 := fun e he => (hE1 e he).nonneg fun a b _ => hlv0 W a b
  set L := E1.filter fun e => e.2.2 < 2 * W with hLdef
  set M := E1.filter fun e => ¬ e.2.2 < 2 * W with hMdef
  have hLM : L ∪ M = E1 := Finset.filter_union_filter_not_eq _ _
  have hLMs : ∑ e ∈ L, e.2.2 + ∑ e ∈ M, e.2.2 = ∑ e ∈ E1, e.2.2 :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hL : ∀ e ∈ L, Nr (Lt A w W) w e.1 e.2.1 e.2.2 ∧ 0 ≤ e.2.2 ∧ e.2.2 < 2 * W := by
    intro e he
    have he := Finset.mem_filter.1 he
    obtain ⟨l, hl⟩ := hE1 e he.1
    exact ⟨⟨l, light_of_lt hw hl he.2⟩, hE10 e he.1, he.2⟩
  have hLcost : ∑ e ∈ L, e.2.2 ≤ 4 * W * Z.card := by
    have h1 : ∑ e ∈ L, e.2.2 ≤ L.card • (2 * W) :=
      Finset.sum_le_card_nsmul _ _ _ fun e he => (hL e he).2.2.le
    have h2 : (L.card : ℝ) ≤ 2 * Z.card := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hcard1
    rw [nsmul_eq_mul] at h1
    nlinarith
  -- bad and good designated endpoints
  let isBad : V → Prop := fun p => cn L p (q p) ∨ ∃ p' ∈ P, p' ≠ p ∧ cn L p p'
  set Q := P.filter isBad with hQdef
  set G := P.filter fun p => ¬ isBad p with hGdef
  have hQG : Q.card + G.card = P.card := Finset.card_filter_add_card_filter_not _
  have hQcard : (Q.card : ℝ) * (64 * W) ≤ ∑ e ∈ L, e.2.2 := by
    refine bad_card hA hws hW hL Q (fun p hp => ?_) fun p hp p' hp' hne =>
      hsep2 p (Finset.mem_filter.1 hp).1 p' (Finset.mem_filter.1 hp').1 hne
    have hp := Finset.mem_filter.1 hp
    rcases hp.2 with h | ⟨p', hp', hne, h⟩
    · exact ⟨_, h, hsep1 p hp.1⟩
    · exact ⟨_, h, hsep2 p hp.1 p' hp' hne.symm⟩
  have hQcard' : (Q.card : ℝ) ≤ Z.card / 16 := by
    have : (Q.card : ℝ) * (64 * W) ≤ (Z.card / 16) * (64 * W) := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  -- the new edges
  set N : Finset (V × V × ℝ) := G.image fun p => (p, q p, W) with hNdef
  have hNmem : ∀ e ∈ N, e.1 ∈ P ∧ e.2.1 = q e.1 ∧ e.2.2 = W := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
    exact ⟨(Finset.mem_filter.1 hp).1, rfl, rfl⟩
  have hmerge : 2 * cc (L ∪ N) + G.card ≤ 2 * cc L := by
    refine card_merge (fun a b h => cn_mono Finset.subset_union_left h) G ?_ ?_
    · intro p hp p' hp' h
      by_contra hne
      exact (Finset.mem_filter.1 hp).2 (Or.inr ⟨p', (Finset.mem_filter.1 hp').1, Ne.symm hne, h⟩)
    · intro p hp
      refine ⟨q p, cn_mem (e := (p, q p, W)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩)),
        fun h => (Finset.mem_filter.1 hp).2 (Or.inl h)⟩
  obtain ⟨N', hN'N, hN'cn, hN'card⟩ := basis L N
  obtain ⟨M', hM'M, hM'cn, hM'card⟩ := basis (L ∪ N') M
  have hcn1 : cn (L ∪ N' ∪ M) = cn E1 := by
    refine cn_ext (fun e he => ?_) fun e he => cn_mem ?_
    · rcases Finset.mem_union.1 he with he | he
      · rcases Finset.mem_union.1 he with he | he
        · exact cn_mem (Finset.mem_filter.1 he).1
        · obtain ⟨h1, h2, -⟩ := hNmem e (hN'N he)
          rw [h2]; exact hZ1 _ (hPZ h1) _ (hqZ _ h1)
      · exact cn_mem (Finset.mem_filter.1 he).1
    · rw [← hLM] at he
      rcases Finset.mem_union.1 he with he | he
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
      · exact Finset.mem_union_right _ he
  have hrank := rank_le L M
  rw [hLM] at hrank
  have hcc1 : cc (L ∪ N' ∪ M) = cc E1 := by unfold cc; rw [hcn1]
  have hcc2 : cc (L ∪ N') = cc (L ∪ N) := by unfold cc; rw [hN'cn]
  rw [hcc1, hcc2] at hM'card
  refine ⟨L ∪ N' ∪ M', ?_, ?_, ?_⟩
  · have hup : ∀ e ∈ E1, Nr A (lv w (2 * W)) e.1 e.2.1 e.2.2 := fun e he =>
      (hE1 e he).imp fun a b hab => ⟨hab, by
        unfold lv
        have := hw a b
        split_ifs <;> linarith⟩
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · rcases Finset.mem_union.1 he with he | he
      · exact hup e (Finset.mem_filter.1 he).1
      · obtain ⟨h1, h2, h3⟩ := hNmem e (hN'N he)
        have h4 := hPA _ h1
        have : lv w (2 * W) e.1 (q e.1) = W := by
          unfold lv; rw [h4.2, ite_eq_left (by linarith)]
        rw [h2, h3]
        have h5 := Nr.single (c := lv w (2 * W)) h4.1
        rwa [this] at h5
    · exact hup e (Finset.mem_filter.1 (hM'M he)).1
  · rw [hM'cn, hcn1]; exact hZ1
  · have hM0 : ∀ e ∈ M, 2 * W ≤ e.2.2 := fun e he => not_lt.1 (Finset.mem_filter.1 he).2
    have s1 : ∑ e ∈ L ∪ N' ∪ M', e.2.2 ≤ ∑ e ∈ L, e.2.2 + ∑ e ∈ N', e.2.2 + ∑ e ∈ M', e.2.2 := by
      refine (sum_union_le fun e he => ?_).trans (add_le_add_left (sum_union_le fun e he => ?_) _)
      · linarith [hM0 e (hM'M he)]
      · rw [(hNmem e (hN'N he)).2.2]; exact hW.le
    have s2 : ∑ e ∈ N', e.2.2 = N'.card * W := by
      rw [Finset.sum_congr rfl fun e he => (hNmem e (hN'N he)).2.2, Finset.sum_const, nsmul_eq_mul]
    have s3 : ∑ e ∈ M', e.2.2 + (M \ M').card * (2 * W) ≤ ∑ e ∈ M, e.2.2 := by
      have h1 : (M \ M').card • (2 * W) ≤ ∑ e ∈ M \ M', e.2.2 :=
        Finset.card_nsmul_le_sum _ _ _ fun e he => hM0 e (Finset.mem_sdiff.1 he).1
      have h2 := Finset.sum_sdiff (f := fun e : V × V × ℝ => e.2.2) hM'M
      rw [nsmul_eq_mul] at h1
      linarith
    have s4 : (M \ M').card + M'.card = M.card := Finset.card_sdiff_add_card_eq_card hM'M
    -- integers
    have k1 : 2 * N'.card + G.card ≤ 2 * (M \ M').card + 2 * (M \ M').card - 2 * N'.card +
        2 * N'.card - 2 * (M \ M').card + 2 * N'.card := by omega
    have k2 : N'.card ≤ (M \ M').card := by omega
    have k3 : G.card ≤ 2 * (M \ M').card := by omega
    have k2' : (N'.card : ℝ) ≤ (M \ M').card := by exact_mod_cast k2
    have k4 : G.card + 2 * N'.card ≤ 4 * (M \ M').card := by omega
    have k3' : (G.card : ℝ) ≤ 2 * (M \ M').card := by exact_mod_cast k3
    have k5 : (Q.card : ℝ) + G.card = P.card := by exact_mod_cast hQG
    have m1 := mul_le_mul_of_nonneg_left k2' hW.le
    have m2 := mul_le_mul_of_nonneg_left k3' hW.le
    have m3 := mul_le_mul_of_nonneg_left hQcard' hW.le
    have m4 : W * P.card = W * Q.card + W * G.card := by rw [← k5]; ring
    nlinarith

end Exchange

/-! ## Lightness -/

section Lightness

variable {V : Type} {A : V → V → Prop} {w : V → V → ℝ}

/-- The edges of a walk as triples, with every weight doubled. -/
theorem walk_triples (hw : ∀ a b, 0 ≤ w a b) (W : ℝ) : ∀ {l : List V} {u v : V} {r : ℝ},
    Pth A w u l v r → ∃ E : Finset (V × V × ℝ), (∀ e ∈ E, Nr A (lv w W) e.1 e.2.1 e.2.2) ∧
      ∑ e ∈ E, e.2.2 ≤ 2 * r ∧ ∀ x ∈ u :: l, cn E u x
  | [], u, v, r, h => ⟨∅, by simp, by simpa using h.2, by
      intro x hx; rw [List.mem_singleton] at hx; subst hx; exact (cn _).refl _⟩
  | a :: l, u, v, r, h => by
    obtain ⟨E, h1, h2, h3⟩ := walk_triples hw W h.2
    have hle : lv w W u a ≤ 2 * w u a := by unfold lv; split_ifs <;> linarith [hw u a]
    have hsub : E ⊆ insert (u, a, 2 * w u a) E := Finset.subset_insert _ _
    have hua : cn (insert (u, a, 2 * w u a) E) u a :=
      cn_mem (e := (u, a, 2 * w u a)) (Finset.mem_insert_self _ _)
    refine ⟨insert (u, a, 2 * w u a) E, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact (Nr.single h.1).mono hle
      · exact h1 e he
    · by_cases hm : (u, a, 2 * w u a) ∈ E
      · rw [Finset.insert_eq_of_mem hm]; linarith [hw u a]
      · rw [Finset.sum_insert hm]; simp only; linarith
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (cn _).refl _
      · exact (cn _).trans hua (cn_mono hsub (h3 x hx))

variable [Fintype V]

/-- All endpoints of the family at the first `n` levels. -/
noncomputable def ends (P : ℕ → Finset V) (q : ℕ → V → V) (n : ℕ) : Finset V :=
  (Finset.range n).biUnion fun k => P k ∪ (P k).image (q k)

omit [Fintype V] in
/-- The endpoints `ends P q n` collect, for each level `k < n`, the nodes of `P k` and their images under `q k`. Each level contributes at most `2 * (P k).card` nodes, so the total cardinality is at most twice the sum of the cardinalities of the `P k` for `k < n`. -/
theorem ends_card (P : ℕ → Finset V) (q : ℕ → V → V) (n : ℕ) :
    ((ends P q n).card : ℝ) ≤ 2 * ∑ k ∈ Finset.range n, ((P k).card : ℝ) := by
  have h : (ends P q n).card ≤ ∑ k ∈ Finset.range n, 2 * (P k).card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
    have h1 := Finset.card_union_le (P k) ((P k).image (q k))
    have h2 := Finset.card_image_le (s := P k) (f := q k)
    omega
  rw [Finset.mul_sum]
  exact_mod_cast h

/-- The levels, one exchange each. -/
theorem levels (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) (hw : ∀ a b, 0 ≤ w a b) :
    ∀ (n : ℕ) (P : ℕ → Finset V) (q : ℕ → V → V) (W : ℝ), 0 < W →
      (∀ k, ∀ p ∈ P k, A p (q k p) ∧ w p (q k p) = W * 2 ^ k) →
      (∀ k, ∀ p ∈ P k, ∀ r, Nr (Lt A w (W * 2 ^ k)) w p (q k p) r → 132 * (W * 2 ^ k) ≤ r) →
      (∀ k, ∀ p ∈ P k, ∀ p' ∈ P k, p ≠ p' → ∀ r, Nr (Lt A w (W * 2 ^ k)) w p p' r →
        132 * (W * 2 ^ k) ≤ r) →
      ∀ E : Finset (V × V × ℝ), (∀ e ∈ E, Nr A (lv w W) e.1 e.2.1 e.2.2) →
        (∀ z ∈ ends P q n, ∀ z' ∈ ends P q n, cn E z z') →
        ∑ k ∈ Finset.range n, ((P k).card : ℝ) * (W * (2 ^ k / 2 - (2 ^ (k + 1) - 1) / 16)) ≤
          ∑ e ∈ E, e.2.2 := by
  intro n
  induction n with
  | zero =>
    intro P q W _ _ _ _ E hE _
    rw [Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg fun e he => (hE e he).nonneg fun a b _ => by
      unfold lv; split_ifs <;> linarith [hw a b]
  | succ n ih =>
    intro P q W hW h1 h2 h3 E hE hZ
    have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.succ_pos n)
    have hp0 : (W : ℝ) * 2 ^ 0 = W := by simp
    obtain ⟨E', hE', hZ', hcost⟩ := exchange hA hws hw hW (ends P q (n + 1)) (P 0) (q 0)
      (fun p hp => Finset.mem_biUnion.2 ⟨0, h0mem, Finset.mem_union_left _ hp⟩)
      (fun p hp => Finset.mem_biUnion.2 ⟨0, h0mem, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hp)⟩)
      (fun p hp => hp0 ▸ h1 0 p hp) (fun p hp => by have := h2 0 p hp; rwa [hp0] at this)
      (fun p hp p' hp' hne => by have := h3 0 p hp p' hp' hne; rwa [hp0] at this) E hE hZ
    have hpk : ∀ k : ℕ, 2 * W * 2 ^ k = W * 2 ^ (k + 1) := fun k => by ring
    have hsub : ends (fun k => P (k + 1)) (fun k => q (k + 1)) n ⊆ ends P q (n + 1) := by
      intro x hx
      obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.1 hx
      exact Finset.mem_biUnion.2 ⟨k + 1, Finset.mem_range.2 (Nat.succ_lt_succ (Finset.mem_range.1 hk)), hx⟩
    have hrec := ih (fun k => P (k + 1)) (fun k => q (k + 1)) (2 * W) (by linarith)
      (fun k p hp => by rw [hpk]; exact h1 (k + 1) p hp)
      (fun k p hp => by rw [hpk]; exact h2 (k + 1) p hp)
      (fun k p hp p' hp' hne => by rw [hpk]; exact h3 (k + 1) p hp p' hp' hne) E' hE'
      (fun z hz z' hz' => hZ' z (hsub hz) z' (hsub hz'))
    have hcardZ := ends_card P q (n + 1)
    rw [Finset.sum_range_succ'] at hcardZ ⊢
    have hsplit : ∑ k ∈ Finset.range n, ((P (k + 1)).card : ℝ) *
          (W * (2 ^ (k + 1) / 2 - (2 ^ (k + 1 + 1) - 1) / 16)) =
        ∑ k ∈ Finset.range n, ((P (k + 1)).card : ℝ) *
          (2 * W * (2 ^ k / 2 - (2 ^ (k + 1) - 1) / 16)) -
        W / 16 * ∑ k ∈ Finset.range n, ((P (k + 1)).card : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    have m := mul_le_mul_of_nonneg_left hcardZ hW.le
    simp only [pow_zero, zero_add, pow_one]
    nlinarith

/-- **Separated families are light** ([Baligacs2026Constant] Theorem 9, p. 10): `P k` holds the
designated endpoints of the edges of weight `W 2^k`, `q k p` is the other endpoint; no walk of
lighter edges of weight below `132 W 2^k` joins the endpoints of an edge or two designated endpoints
of the same level.  Then the family weighs at most `8` times a walk through all nodes. -/
theorem lightness (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) (hw : ∀ a b, 0 ≤ w a b)
    (n : ℕ) (P : ℕ → Finset V) (q : ℕ → V → V) {W : ℝ} (hW : 0 < W)
    (h1 : ∀ k, ∀ p ∈ P k, A p (q k p) ∧ w p (q k p) = W * 2 ^ k)
    (h2 : ∀ k, ∀ p ∈ P k, ∀ r, Nr (Lt A w (W * 2 ^ k)) w p (q k p) r → 132 * (W * 2 ^ k) ≤ r)
    (h3 : ∀ k, ∀ p ∈ P k, ∀ p' ∈ P k, p ≠ p' → ∀ r, Nr (Lt A w (W * 2 ^ k)) w p p' r →
      132 * (W * 2 ^ k) ≤ r) {l : List V} {u v : V} {r : ℝ} (hl : Pth A w u l v r)
    (hall : ∀ x, x ∈ u :: l) :
    ∑ k ∈ Finset.range n, ((P k).card : ℝ) * (W * 2 ^ k) ≤ 8 * r := by
  obtain ⟨E, e1, e2, e3⟩ := walk_triples hw W hl
  have := levels hA hws hw n P q W hW h1 h2 h3 E e1 fun z _ z' _ =>
    (cn E).trans ((cn E).symm (e3 z (hall z))) (e3 z' (hall z'))
  have h4 : ∑ k ∈ Finset.range n, ((P k).card : ℝ) * (W * 2 ^ k) ≤
      4 * ∑ k ∈ Finset.range n, ((P k).card : ℝ) * (W * (2 ^ k / 2 - (2 ^ (k + 1) - 1) / 16)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hc : (0 : ℝ) ≤ (P k).card := Nat.cast_nonneg _
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have : W * 2 ^ k ≤ 4 * (W * (2 ^ k / 2 - (2 ^ (k + 1) - 1) / 16)) := by
      rw [pow_succ]; nlinarith
    calc ((P k).card : ℝ) * (W * 2 ^ k)
        ≤ (P k).card * (4 * (W * (2 ^ k / 2 - (2 ^ (k + 1) - 1) / 16))) :=
          mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  linarith

end Lightness

end MobilityMatters.Survey.OnlineExploration.Constant
