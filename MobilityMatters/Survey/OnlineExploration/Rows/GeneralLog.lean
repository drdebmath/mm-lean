module

public import MobilityMatters.Formalization.Bound.OnlineExploration.General
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Fintype.List
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Online exploration of general weighted graphs with ratio `O(log n)` (hub task #6285)

The nearest-neighbour walk over `Common.model_general`: walk to a nearest unvisited node, along a
lightest known path; when every node is visited, walk back to the start along a lightest path.

## The argument (Rosenkrantz, Stearns and Lewis)

* **The view suffices** (`next_nearest`).  A lightest path from the current node to the unvisited
  nodes has only visited nodes before its last one, so all its edges are revealed (`trunc`); and the
  agent sees whether a node is still unvisited, since the graph is connected (`vtgt_iff`).  Among the
  lightest paths the walk takes one with the fewest edges, so edges of weight `0` cannot trap it, and
  the decision depends on the view only.
* **Charging** (`Inv`).  Each node `x` is charged the length `l x` of the path chosen when `x` was
  discovered.  Then any walk between `x ≠ y` weighs at least `min (l x) (l y)`.
* **Counting** (`sep`, `sum_le`).  `k` nodes with charge at least `t` are pairwise `t` apart, so a tour
  weighs at least `(k - 1) t`; removing the least charge again and again gives
  `∑ l ≤ 2 · H_n · OPT`, with `H_n` the harmonic number.
* `nn_main`: the walk explores every instance and weighs at most `2 (2 + log₂ n) · OPT`.

## Table

| Source | Lean name | Status |
|---|---|---|
| nearest-neighbour rule, upper bound `O(log n)` of Rosenkrantz, Stearns and Lewis, as reported in [Baligacs2026Exploration] p. 3 | `nn_main` | PROVED |
| [Baligacs2026Exploration] row `general_3`: time `O(log n)` | `obligation_Baligacs2026Exploration_general_3` | PROVED |
| [Baligacs2026Exploration] Theorem 2, Corollary 13(c): `Blocking` with parameter `log n` | - | NOT STATED |
| lower bound `Ω(log n)` for the nearest-neighbour rule, as reported on p. 3 | - | NOT STATED |

## Declared deviations

* The row asks for some algorithm of ratio `O(log n)`.  It is proved with the nearest-neighbour walk,
  not with `Blocking`, the algorithm of the cited theorem.
* The paper of Rosenkrantz, Stearns and Lewis is not in the bibliography; the proof here is our own
  write-up of their argument, with the constant `2 (2 + log₂ n)`, which is not optimised.
* `Common.model_general` admits only instances with `OPT > 0` and simple graphs (audit #2494).
  `nn_main` needs no such restriction on `OPT`.
* A constant ratio is known and proved in `Rows/GeneralConstant.lean` (#6286); it is not used here.
-/

namespace MobilityMatters.Survey.OnlineExploration.Rows.GeneralLog

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.OnlineExploration.WeightedCycles
open MobilityMatters.Survey.OnlineExploration.Common

/-! ## Lists -/

/-- The default last element of `p ++ u :: q` is the default last element of `q`, with default `u`:
prepending `p` before `u` does not change the last element, or the default used when `q` is empty.
The default `x` for the whole list is therefore irrelevant. -/
theorem lastD_append {α : Type} : ∀ (p : List α) (u : α) (q : List α) (x : α),
    (p ++ u :: q).getLastD x = q.getLastD u
  | [], u, q, x => by rw [List.nil_append, List.getLastD_cons]
  | a :: p, u, q, x => by rw [List.cons_append, List.getLastD_cons]; exact lastD_append p u q a

/-- Mapping a list by `f` maps its default last element by `f`: the last element of `m.map f`
(with default `f u`) is `f` applied to the last element of `m` (with default `u`). -/
theorem lastD_map {α β : Type} (f : α → β) : ∀ (m : List α) (u : α),
    (m.map f).getLastD (f u) = f (m.getLastD u)
  | [], _ => rfl
  | a :: m, u => by
    rw [List.map_cons, List.getLastD_cons, List.getLastD_cons]; exact lastD_map f m a

/-- Appending a prefix does not make a walk lighter: under the hypothesis `hw`, that every edge
weight `w e` is nonnegative, `walkWeight w q ≤ walkWeight w (p ++ q)` for all lists `p` and `q`,
since the extra edges of `p ++ q` contribute nonnegative weight. -/
theorem weight_suffix {α : Type} {w : Sym2 α → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∀ (p q : List α), walkWeight w q ≤ walkWeight w (p ++ q)
  | [], _ => le_refl _
  | [a], [] => le_refl _
  | [a], b :: q => by
    have := hw s(a, b)
    show _ ≤ w s(a, b) + walkWeight w (b :: q)
    linarith
  | a :: b :: p, q => by
    have h1 := weight_suffix hw (b :: p) q
    have h2 := hw s(a, b)
    show _ ≤ w s(a, b) + walkWeight w (b :: p ++ q)
    linarith

/-- Appending a final node `a` to the walk `x :: H` adds exactly one edge weight: the weight of
`x :: H ++ [a]` is the weight of `x :: H` plus `w s(H.getLastD x, a)`, the weight of the edge
from the last node of `H` (defaulting to `x` when `H` is empty) to `a`. -/
theorem weight_snoc {α : Type} {w : Sym2 α → ℝ} (a : α) : ∀ (H : List α) (x : α),
    walkWeight w (x :: H ++ [a]) = walkWeight w (x :: H) + w s(H.getLastD x, a)
  | [], x => by simp [walkWeight]
  | y :: H, x => by
    have h := weight_snoc (w := w) a H y
    rw [List.getLastD_cons]
    show w s(x, y) + walkWeight w (y :: H ++ [a]) = w s(x, y) + walkWeight w (y :: H) + _
    rw [h]; ring

/-- **Loops can be cut out**: a walk contains a walk without repeated nodes, with the same ends, not
heavier and not longer. -/
theorem short {α : Type} {R : α → α → Prop} {w : Sym2 α → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∀ (m : List α) (u : α), (u :: m).IsChain R → ∃ m' : List α, (u :: m').Nodup ∧
      (u :: m').IsChain R ∧ m'.getLastD u = m.getLastD u ∧
      walkWeight w (u :: m') ≤ walkWeight w (u :: m) ∧ m'.length ≤ m.length
  | [], u, h => ⟨[], by simp, h, rfl, le_refl _, le_refl _⟩
  | b :: m, u, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨m1, h1, h2, h3, h4, h5⟩ := short hw m b h.2
    have h0 := hw s(u, b)
    by_cases hu : u ∈ b :: m1
    · obtain ⟨p, q, e⟩ := List.append_of_mem hu
      refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e] at h1; exact h1.sublist (List.sublist_append_right _ _)
      · exact h2.suffix ⟨p, e.symm⟩
      · rw [List.getLastD_cons, ← h3, ← lastD_append p u q b, ← e, List.getLastD_cons]
      · have := weight_suffix hw p (u :: q)
        rw [← e] at this
        show _ ≤ w s(u, b) + walkWeight w (b :: m)
        linarith
      · have := congrArg List.length e
        simp only [List.length_cons, List.length_append] at this ⊢
        omega
    · refine ⟨b :: m1, List.nodup_cons.2 ⟨hu, h1⟩, List.isChain_cons_cons.2 ⟨h.1, h2⟩, ?_, ?_, ?_⟩
      · rw [List.getLastD_cons, List.getLastD_cons, h3]
      · show w s(u, b) + walkWeight w (b :: m1) ≤ w s(u, b) + walkWeight w (b :: m)
        linarith
      · simp only [List.length_cons]; omega

/-! ## Walks of the graph -/

section Inst

variable {I : Instance}

/-- There is a walk of weight `r` from the first node to the second. -/
inductive Reach (I : Instance) : Fin I.n → Fin I.n → ℝ → Prop
  | nil (u) : Reach I u u 0
  | cons {u v t r} : I.G.Adj u v → Reach I v t r → Reach I u t (I.w s(u, v) + r)

/-- A walk in the instance `I` has nonnegative weight: if `h : Reach I u t r`, witnessed by a
chain of `I.G.Adj` steps weighted by `I.w`, then `0 ≤ r`, since every edge weight is nonnegative
by `I.w_nonneg`. -/
theorem Reach.nonneg {u t : Fin I.n} {r : ℝ} (h : Reach I u t r) : 0 ≤ r := by
  induction h with
  | nil => exact le_refl _
  | cons _ _ ih => exact add_nonneg (I.w_nonneg _) ih

/-- Extending a walk by one edge: if `h : Reach I u t r` and `hx : I.G.Adj t x`, then there is a
walk from `u` to `x` of weight `r + I.w s(t, x)`, obtained by following `h` and then the edge
from `t` to `x`. -/
theorem Reach.snoc {u t x : Fin I.n} {r : ℝ} (h : Reach I u t r) (hx : I.G.Adj t x) :
    Reach I u x (r + I.w s(t, x)) := by
  induction h with
  | nil u =>
    have := Reach.cons hx (Reach.nil x)
    rwa [add_comm] at this
  | cons h1 _ ih =>
    have := Reach.cons h1 (ih hx)
    rwa [← add_assoc] at this

/-- Walks can be reversed at the same weight: if `h : Reach I u t r`, then `Reach I t u r`,
by traversing the same edges backwards, using symmetry of `I.G.Adj` and of the undirected
edge `s(u, v)`. -/
theorem Reach.symm {u t : Fin I.n} {r : ℝ} (h : Reach I u t r) : Reach I t u r := by
  induction h with
  | nil u => exact Reach.nil u
  | cons h1 _ ih =>
    have := ih.snoc h1.symm
    rwa [add_comm, Sym2.eq_swap] at this

/-- The instance graph is connected, so some walk joins any two nodes: for all `u t : Fin I.n`
there exists a weight `r` with `Reach I u t r`. -/
theorem exists_reach (u t : Fin I.n) : ∃ r, Reach I u t r := by
  obtain ⟨p⟩ := I.connected.preconnected u t
  induction p with
  | nil => exact ⟨0, Reach.nil _⟩
  | cons h _ ih => obtain ⟨r, hr⟩ := ih; exact ⟨_, Reach.cons h hr⟩

/-- A walk that leaves a set crosses its boundary. -/
theorem Reach.cross {H : List (Fin I.n)} {u t : Fin I.n} {r : ℝ} (h : Reach I u t r) (hu : u ∈ H)
    (ht : t ∉ H) : ∃ x ∈ H, ∃ y, y ∉ H ∧ I.G.Adj x y := by
  induction h with
  | nil => exact absurd hu ht
  | @cons u v _ _ h1 _ ih =>
    by_cases hv : v ∈ H
    · exact ih hv ht
    · exact ⟨u, hu, v, hv, h1⟩

/-! ## Known paths to a target -/

/-- The revealed edges after the walk `H`. -/
def K (H : List (Fin I.n)) (a b : Fin I.n) : Prop := (a ∈ H ∨ b ∈ H) ∧ I.G.Adj a b

/-- The targets: the unvisited nodes, or the start when there are none. -/
def Tgt (H : List (Fin I.n)) (x : Fin I.n) : Prop :=
  ((∀ y, y ∈ H) ∧ x = I.s) ∨ ((∃ y, y ∉ H) ∧ x ∉ H)

/-- `u :: m` is a known path to a target. -/
def Cand (H : List (Fin I.n)) (u : Fin I.n) (m : List (Fin I.n)) : Prop :=
  (u :: m).IsChain (K H) ∧ Tgt H (m.getLastD u)

/-- `u :: m` is a lightest known path to a target, with the fewest edges among the lightest. -/
def Opt (H : List (Fin I.n)) (u : Fin I.n) (m : List (Fin I.n)) : Prop :=
  Cand H u m ∧ ∀ m', Cand H u m' → walkWeight I.w (u :: m) < walkWeight I.w (u :: m') ∨
    (walkWeight I.w (u :: m) ≤ walkWeight I.w (u :: m') ∧ m.length ≤ m'.length)

/-- An optimal known path is no heavier than any known path: if `h : Opt H u m` and
`h' : Cand H u m'`, then `walkWeight I.w (u :: m) ≤ walkWeight I.w (u :: m')`. The conclusion
drops the tie-break on length in the definition of `Opt`. -/
theorem Opt.le {H : List (Fin I.n)} {u : Fin I.n} {m m' : List (Fin I.n)} (h : Opt H u m)
    (h' : Cand H u m') : walkWeight I.w (u :: m) ≤ walkWeight I.w (u :: m') :=
  (h.2 m' h').elim le_of_lt And.left

/-- Whether `u :: m` is a known path to a target depends on the visited list only through its
membership: if `h` says `H'` and `H` contain the same nodes, then `Cand H' u m ↔ Cand H u m`,
since both `K` and `Tgt` test membership only. -/
theorem cand_congr {H H' : List (Fin I.n)} (h : ∀ y, y ∈ H' ↔ y ∈ H) (u : Fin I.n)
    (m : List (Fin I.n)) : Cand H' u m ↔ Cand H u m := by
  have hK : K H' = K H := by funext a b; simp only [K, h]
  have hT : Tgt H' (m.getLastD u) ↔ Tgt H (m.getLastD u) := by simp only [Tgt, h]
  unfold Cand
  rw [hK, hT]

/-- An optimal known path exists whenever a known path exists: if `h : Cand H u m`, then some
`m'` satisfies `Opt H u m'` — a lightest known path from `u`, with the fewest edges among the
lightest. -/
theorem exists_opt {H : List (Fin I.n)} {u : Fin I.n} {m : List (Fin I.n)} (h : Cand H u m) :
    ∃ m', Opt H u m' := by
  have hf : {l : List (Fin I.n) | l.Nodup ∧ Cand H u l}.Finite :=
    Set.Finite.subset (s := {l : List (Fin I.n) | l.Nodup})
      (Set.finite_coe_iff.1 (inferInstanceAs (Finite {l : List (Fin I.n) // l.Nodup})))
      fun _ hl => hl.1
  have key : ∀ m', Cand H u m' → ∃ l, (l.Nodup ∧ Cand H u l) ∧
      walkWeight I.w (u :: l) ≤ walkWeight I.w (u :: m') ∧ l.length ≤ m'.length := by
    intro m' hm'
    obtain ⟨l, h1, h2, h3, h4, h5⟩ := short I.w_nonneg m' u hm'.1
    exact ⟨l, ⟨(List.nodup_cons.1 h1).2, h2, by rw [h3]; exact hm'.2⟩, h4, h5⟩
  obtain ⟨l0, hl0, -⟩ := key m h
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _
    (fun l : List (Fin I.n) => toLex (walkWeight I.w (u :: l), l.length)) hf ⟨l0, hl0⟩
  refine ⟨a, ha.2, fun m' hm' => ?_⟩
  obtain ⟨l, hl, h1, h2⟩ := key m' hm'
  have := hmin l hl
  rw [Prod.Lex.toLex_le_toLex] at this
  rcases this with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_of_lt_of_le h3 h1)
  · exact Or.inr ⟨le_trans (le_of_eq h3) h1, le_trans h4 h2⟩

/-- **The revealed part suffices**: every walk of the graph from a visited node to a target is at
least as heavy as some known path to a target. -/
theorem trunc {H : List (Fin I.n)} {a t : Fin I.n} {r : ℝ} (h : Reach I a t r) (ha : a ∈ H)
    (ht : Tgt H t) : ∃ m, Cand H a m ∧ walkWeight I.w (a :: m) ≤ r := by
  induction h with
  | nil u => exact ⟨[], ⟨List.isChain_singleton _, ht⟩, le_refl _⟩
  | @cons u v t r h1 h2 ih =>
    by_cases hv : v ∈ H
    · obtain ⟨m, hm, hr⟩ := ih hv ht
      refine ⟨v :: m, ⟨List.isChain_cons_cons.2 ⟨⟨Or.inl ha, h1⟩, hm.1⟩, ?_⟩, ?_⟩
      · rw [List.getLastD_cons]; exact hm.2
      · show I.w s(u, v) + walkWeight I.w (v :: m) ≤ _
        linarith
    · refine ⟨[v], ⟨List.isChain_cons_cons.2 ⟨⟨Or.inl ha, h1⟩, List.isChain_singleton _⟩,
        Or.inr ⟨⟨v, hv⟩, hv⟩⟩, ?_⟩
      have := h2.nonneg
      show I.w s(u, v) + 0 ≤ _
      linarith

/-! ## Separated nodes make a walk heavy -/

/-- A walk through all nodes of `A`, which are pairwise at least `t` apart, weighs at least
`(|A| - 1) t`; `r` is the weight already walked since the last node of `A`. -/
theorem sep (t : ℝ) : ∀ (P : List (Fin I.n)) (u : Fin I.n) (r : ℝ) (A : Finset (Fin I.n)),
    (u :: P).IsChain I.G.Adj → (∀ a ∈ A, a ∈ u :: P) → 0 ≤ r →
    (∀ a ∈ A, ∀ r', Reach I u a r' → t ≤ r + r') →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ r', Reach I a b r' → t ≤ r') →
    (A.card : ℝ) * t ≤ r + walkWeight I.w (u :: P)
  | [], u, r, A, _, hA, hr, h1, _ => by
    have hs : A ⊆ {u} := fun a ha => by simpa using hA a ha
    show _ ≤ r + 0
    rcases Finset.subset_singleton_iff.1 hs with rfl | rfl
    · simpa using hr
    · have := h1 u (Finset.mem_singleton_self u) 0 (Reach.nil u)
      simpa using this
  | v :: P, u, r, A, hc, hA, hr, h1, h2 => by
    rw [List.isChain_cons_cons] at hc
    have hw := I.w_nonneg s(u, v)
    show _ ≤ r + (I.w s(u, v) + walkWeight I.w (v :: P))
    by_cases hu : u ∈ A
    · have h3 := h1 u hu 0 (Reach.nil u)
      have h4 := sep t P v (I.w s(u, v)) (A.erase u) hc.2
        (fun a ha => by
          rw [Finset.mem_erase] at ha
          exact (List.mem_cons.1 (hA a ha.2)).resolve_left ha.1) hw
        (fun a ha r' hr' => by
          rw [Finset.mem_erase] at ha
          exact h2 u hu a ha.2 (Ne.symm ha.1) _ (Reach.cons hc.1 hr'))
        (fun a ha b hb => h2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      have h5 : ((A.erase u).card : ℝ) + 1 = A.card := by
        exact_mod_cast Finset.card_erase_add_one hu
      rw [← h5]
      linarith
    · have h4 := sep t P v (r + I.w s(u, v)) A hc.2
        (fun a ha => (List.mem_cons.1 (hA a ha)).resolve_left fun h => hu (h ▸ ha))
        (add_nonneg hr hw)
        (fun a ha r' hr' => by
          have := h1 a ha _ (Reach.cons hc.1 hr')
          linarith) h2
      linarith

/-- The form for a tour. -/
theorem sep_tour {P : List (Fin I.n)} (hP : IsTour I P) {t : ℝ} (ht : 0 ≤ t) (A : Finset (Fin I.n))
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ r', Reach I a b r' → t ≤ r') :
    (A.card : ℝ) * t ≤ t + walkWeight I.w P := by
  obtain ⟨-, -, h3, h4⟩ := hP
  match P, h3, h4 with
  | [], _, h4 => exact absurd (h4 I.s) (by simp)
  | u :: P, h3, h4 =>
    exact sep t P u t A h3 (fun a _ => h4 a) ht
      (fun a _ r' hr' => by have := hr'.nonneg; linarith) h

/-- **The counting step of Rosenkrantz, Stearns and Lewis**: charges `l` with
`min (l x) (l y) ≤ dist x y` and `l x ≤ w(P)` sum to at most `2 H_k w(P)` over `k` nodes. -/
theorem sum_le {P : List (Fin I.n)} (hP : IsTour I P) (l : Fin I.n → ℝ) (h0 : ∀ x, 0 ≤ l x)
    (hle : ∀ x, l x ≤ walkWeight I.w P)
    (hs : ∀ x y, x ≠ y → ∀ r, Reach I x y r → min (l x) (l y) ≤ r) :
    ∀ (k : ℕ) (A : Finset (Fin I.n)), A.card = k →
      ∑ x ∈ A, l x ≤ 2 * walkWeight I.w P * (harmonic k : ℝ)
  | 0, A, hA => by
    rw [Finset.card_eq_zero] at hA
    subst hA
    simp
  | k + 1, A, hA => by
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image A l hne
    have h1 := sum_le hP l h0 hle hs k (A.erase p) (by rw [Finset.card_erase_of_mem hp]; omega)
    have h2 := sep_tour hP (h0 p) A fun a ha b hb hab r hr =>
      (le_min (hmin a ha) (hmin b hb)).trans (hs a b hab r hr)
    have h3 := hle p
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h4 : l p ≤ 2 * walkWeight I.w P * (((k + 1 : ℕ) : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hk, ← hA]
      linarith
    rw [← Finset.add_sum_erase A l hp, harmonic_succ]
    push_cast at h4 ⊢
    rw [mul_add]
    linarith

/-! ## The invariant of the walk -/

/-- **The invariant**: after the walk `H`, `m` is the rest of the chosen path and `l` the charges;
`P` is a tour to compare with. -/
structure Inv (P H m : List (Fin I.n)) (l : Fin I.n → ℝ) : Prop where
  hd : H.head? = some I.s
  cur : H.getLastD I.s ∈ H
  opt : Opt H (H.getLastD I.s) m
  nn : ∀ x, 0 ≤ l x
  le : ∀ x, l x ≤ walkWeight I.w P
  cost : walkWeight I.w H + walkWeight I.w (H.getLastD I.s :: m) ≤ ∑ x ∈ H.toFinset, l x
  sep : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ∀ r, Reach I x y r → min (l x) (l y) ≤ r
  out : ∀ x ∈ H, ∀ y, y ∉ H → ∀ r, Reach I x y r → l x ≤ r

/-- **A new node** `a` is charged the distance to the nearest target. -/
theorem enter {P H : List (Fin I.n)} (hP : IsTour I P) {a : Fin I.n} {l : Fin I.n → ℝ} (ha : a ∉ H)
    (hd : (H ++ [a]).head? = some I.s) (nn : ∀ x, 0 ≤ l x) (le : ∀ x, l x ≤ walkWeight I.w P)
    (cost : walkWeight I.w (H ++ [a]) ≤ ∑ x ∈ H.toFinset, l x)
    (hsep : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ∀ r, Reach I x y r → min (l x) (l y) ≤ r)
    (out : ∀ x ∈ H, ∀ y, y ∉ H → ∀ r, Reach I x y r → l x ≤ r) :
    ∃ m l', Inv P (H ++ [a]) m l' := by
  have hlast : (H ++ [a]).getLastD I.s = a := lastD_append H a [] I.s
  have haH : a ∈ H ++ [a] := by simp
  obtain ⟨t, ht⟩ : ∃ t, Tgt (H ++ [a]) t := by
    by_cases h : ∀ y, y ∈ H ++ [a]
    · exact ⟨I.s, Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨y, hy⟩ := not_forall.1 h
      exact ⟨y, Or.inr ⟨⟨y, hy⟩, hy⟩⟩
  obtain ⟨r0, hr0⟩ := exists_reach a t
  obtain ⟨m0, hm0, -⟩ := trunc hr0 haH ht
  obtain ⟨m, hm⟩ := exists_opt hm0
  set D := walkWeight I.w (a :: m) with hDdef
  have hD0 : 0 ≤ D := walkWeight_nonneg I.w_nonneg _
  have hD : ∀ t r, Tgt (H ++ [a]) t → Reach I a t r → D ≤ r := by
    intro t r ht hr
    obtain ⟨m', h1, h2⟩ := trunc hr haH ht
    exact (hm.le h1).trans h2
  have hDP : D ≤ walkWeight I.w P := by
    by_cases hat : a = t
    · subst hat
      exact (hD a 0 ht (Reach.nil a)).trans (walkWeight_nonneg I.w_nonneg _)
    · have h1 := sep_tour hP hD0 {a, t} (by
        intro x hx y hy hxy r hr
        rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact hD _ r ht hr
        · exact hD _ r ht hr.symm
        · exact absurd rfl hxy)
      rw [Finset.card_pair hat] at h1
      push_cast at h1
      linarith
  have hne : ∀ x ∈ H, x ≠ a := fun x hx h => ha (h ▸ hx)
  have hold : ∀ x ∈ H, Function.update l a D x = l x := fun x hx =>
    Function.update_of_ne (hne x hx) _ _
  have hnew : Function.update l a D a = D := Function.update_self _ _ _
  have hmem : ∀ x, x ∈ H ++ [a] → x ∈ H ∨ x = a := fun x hx => by simpa using hx
  refine ⟨m, Function.update l a D, hd, by rw [hlast]; exact haH, by rw [hlast]; exact hm,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x = a
    · rw [h, hnew]; exact hD0
    · rw [Function.update_of_ne h]; exact nn x
  · intro x
    by_cases h : x = a
    · rw [h, hnew]; exact hDP
    · rw [Function.update_of_ne h]; exact le x
  · have h1 : (H ++ [a]).toFinset = insert a H.toFinset := by
      ext x; simp
    rw [hlast, h1, Finset.sum_insert (by simpa using ha), hnew,
      Finset.sum_congr rfl fun x hx => hold x (List.mem_toFinset.1 hx)]
    linarith
  · intro x hx y hy hxy r hr
    rcases hmem x hx with hx' | rfl <;> rcases hmem y hy with hy' | rfl
    · rw [hold x hx', hold y hy']; exact hsep x hx' y hy' hxy r hr
    · rw [hold x hx']; exact (min_le_left _ _).trans (out x hx' _ ha r hr)
    · rw [hold y hy']; exact (min_le_right _ _).trans (out y hy' _ ha r hr.symm)
    · exact absurd rfl hxy
  · intro x hx y hy r hr
    rcases hmem x hx with hx | rfl
    · rw [hold x hx]
      exact out x hx y (fun h => hy (List.mem_append_left _ h)) r hr
    · rw [hnew]; exact hD y r (Or.inr ⟨⟨y, hy⟩, hy⟩) hr

/-- **One step along the chosen path.** -/
theorem Inv.step {P H m : List (Fin I.n)} {l : Fin I.n → ℝ} (hP : IsTour I P) (h : Inv P H m l)
    (hnd : ¬ Done I H) : ∃ a m1, m = a :: m1 ∧ I.G.Adj (H.getLastD I.s) a ∧
      (a ∈ H → Inv P (H ++ [a]) m1 l) ∧ (a ∉ H → ∃ m' l', Inv P (H ++ [a]) m' l') := by
  have hcur := h.cur
  have hopt := h.opt
  have hcost := h.cost
  have hhd := h.hd
  match m, hopt, hcost with
  | [], hopt, _ =>
    exfalso
    rcases hopt.1.2 with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact hnd ⟨h2, h1⟩
    · exact h2 hcur
  | a :: m1, hopt, hcost =>
    obtain ⟨⟨hc, hT⟩, hmin⟩ := hopt
    have hc' := List.isChain_cons_cons.1 hc
    have hlast : (H ++ [a]).getLastD I.s = a := lastD_append H a [] I.s
    have hhd' : (H ++ [a]).head? = some I.s := by
      cases H with
      | nil => simp at hhd
      | cons x H => simpa using hhd
    have hsn : walkWeight I.w (H ++ [a]) = walkWeight I.w H + I.w s(H.getLastD I.s, a) := by
      cases H with
      | nil => simp at hhd
      | cons x H => rw [List.getLastD_cons]; exact weight_snoc a H x
    have hw1 : walkWeight I.w (H.getLastD I.s :: a :: m1) =
      I.w s(H.getLastD I.s, a) + walkWeight I.w (a :: m1) := rfl
    have hnn := walkWeight_nonneg I.w_nonneg (a :: m1)
    refine ⟨a, m1, rfl, hc'.1.2, fun haH => ?_, fun haH => ?_⟩
    · have hmem : ∀ y, y ∈ H ++ [a] ↔ y ∈ H := fun y => by
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.elim id fun h => h ▸ haH, Or.inl⟩
      have hfs : (H ++ [a]).toFinset = H.toFinset := by
        ext y; rw [List.mem_toFinset, List.mem_toFinset, hmem]
      refine ⟨hhd', by rw [hlast]; exact (hmem a).2 haH, ?_, h.nn, h.le, ?_, ?_, ?_⟩
      · rw [hlast]
        refine ⟨(cand_congr hmem _ _).2 ⟨hc'.2, by rwa [List.getLastD_cons] at hT⟩, fun m' hm' => ?_⟩
        have hm' := (cand_congr hmem _ _).1 hm'
        have h1 := hmin (a :: m') ⟨List.isChain_cons_cons.2 ⟨hc'.1, hm'.1⟩, by
          rw [List.getLastD_cons]; exact hm'.2⟩
        have hw2 : walkWeight I.w (H.getLastD I.s :: a :: m') =
          I.w s(H.getLastD I.s, a) + walkWeight I.w (a :: m') := rfl
        rw [hw1, hw2] at h1
        rcases h1 with h1 | ⟨h1, h2⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, by simpa using h2⟩
      · rw [hlast, hfs, hsn]; linarith
      · intro x hx y hy; exact h.sep x ((hmem x).1 hx) y ((hmem y).1 hy)
      · intro x hx y hy; exact h.out x ((hmem x).1 hx) y (fun h => hy ((hmem y).2 h))
    · refine enter hP haH hhd' h.nn h.le ?_ h.sep h.out
      rw [hsn]; linarith

/-! ## The algorithm -/

/-- The targets, in labels: a known unvisited node, or the start when there is none. -/
def VTgt (v : View) (x : ℕ) : Prop :=
  ((∀ a b, v.Nbr a b → b ∈ v.walk) ∧ x = v.start) ∨ ((∃ a b, v.Nbr a b ∧ b ∉ v.walk) ∧ x ∉ v.walk)

/-- A known path to a target, in labels. -/
def VCand (v : View) (c : ℕ) (l : List ℕ) : Prop :=
  (c :: l).IsChain v.Nbr ∧ VTgt v (l.getLastD c)

/-- A lightest known path to a target, with the fewest edges, in labels. -/
def VOpt (v : View) (c : ℕ) (l : List ℕ) : Prop :=
  VCand v c l ∧ ∀ l', VCand v c l' → v.chainWeight (c :: l) < v.chainWeight (c :: l') ∨
    (v.chainWeight (c :: l) ≤ v.chainWeight (c :: l') ∧ l.length ≤ l'.length)

/-- **The nearest-neighbour walk** as an online algorithm: the next node on a lightest known path to
an unvisited node, or to the start when all nodes are visited.  It uses the view only. -/
noncomputable def nearest : Algorithm where
  next v := if h : ∃ l, VOpt v v.cur l then (Classical.choose h).head? else none

/-- Neighbourhood in the view is the known-edge relation on labels: for nodes `u v`, the labels
`I.label u` and `I.label v` are neighbours in `I.view H` if and only if `K H u v` holds, i.e.
one of `u`, `v` has been visited and `I.G.Adj u v`. -/
theorem nbr_label {H : List (Fin I.n)} {u v : Fin I.n} :
    (I.view H).Nbr (I.label u) (I.label v) ↔ K H u v := by
  unfold View.Nbr K
  rw [Instance.view_known_label]
  split_ifs with h
  · simpa using h
  · simpa using h

/-- If `a` and `b` are neighbours in the view of `H`, then `b` is a label: there is a node `v` with `I.label v = b`. The view's neighbourhood is only defined between labels of actual nodes, so a label `b` that is not in the range of `I.label` cannot occur on the right of `Nbr`. -/
theorem nbr_right {H : List (Fin I.n)} {a b : ℕ} (h : (I.view H).Nbr a b) :
    ∃ v, I.label v = b := by
  by_contra hn
  have hb : I.node b = none := Instance.node_eq_none fun u hu => hn ⟨u, hu⟩
  unfold View.Nbr Instance.view at h
  cases ha : I.node a <;> simp [ha, hb] at h

/-- If `a` and `b` are neighbours in the view of `H`, then `a` is a label: there is a node `u` with `I.label u = a`. The view's neighbourhood is only defined between labels of actual nodes, so a label `a` that is not in the range of `I.label` cannot occur on the left of `Nbr`. -/
theorem nbr_left {H : List (Fin I.n)} {a b : ℕ} (h : (I.view H).Nbr a b) :
    ∃ u, I.label u = a := by
  by_contra hn
  have ha : I.node a = none := Instance.node_eq_none fun u hu => hn ⟨u, hu⟩
  unfold View.Nbr Instance.view at h
  simp [ha] at h

/-- If `h : K H u v`, i.e. one of `u` and `v` has been visited (`u ∈ H ∨ v ∈ H`) and `I.G.Adj u v`, then the view of `H` gives the edge between the labels `I.label u` and `I.label v` exactly the instance weight `I.w s(u, v)`: the edge is known, so its weight is revealed. -/
theorem wt_label {H : List (Fin I.n)} {u v : Fin I.n} (h : K H u v) :
    (I.view H).wt (I.label u) (I.label v) = I.w s(u, v) := by
  have h' : (u ∈ H ∨ v ∈ H) ∧ I.G.Adj u v := h
  unfold View.wt
  rw [Instance.view_known_label]
  simp [h']

/-- A label is in the view's walk exactly when the corresponding node has been visited: `I.label x ∈ (I.view H).walk ↔ x ∈ H`. The view's walk is `H` mapped by `I.label`, and `I.label` is injective. -/
theorem mem_walk {H : List (Fin I.n)} {x : Fin I.n} : I.label x ∈ (I.view H).walk ↔ x ∈ H :=
  List.mem_map_of_injective I.label_inj

/-- **The agent sees whether everything is visited.** -/
theorem vtgt_iff {H : List (Fin I.n)} (hd : H.head? = some I.s) (x : Fin I.n) :
    VTgt (I.view H) (I.label x) ↔ Tgt H x := by
  have hs : (I.view H).start = I.label I.s := by
    cases H with
    | nil => simp at hd
    | cons y H =>
      have : y = I.s := by simpa using hd
      subst this; rfl
  have hsH : I.s ∈ H := List.mem_of_mem_head? hd
  have hall : (∀ a b, (I.view H).Nbr a b → b ∈ (I.view H).walk) ↔ ∀ y, y ∈ H := by
    constructor
    · intro h y
      by_contra hy
      obtain ⟨r, hr⟩ := exists_reach I.s y
      obtain ⟨a, ha, b, hb, hab⟩ := hr.cross hsH hy
      exact hb (mem_walk.1 (h _ _ (nbr_label.2 ⟨Or.inl ha, hab⟩)))
    · intro h a b hab
      obtain ⟨v, rfl⟩ := nbr_right hab
      exact mem_walk.2 (h v)
  have hex : (∃ a b, (I.view H).Nbr a b ∧ b ∉ (I.view H).walk) ↔ ∃ y, y ∉ H := by
    have := not_congr hall
    push Not at this
    exact this
  unfold VTgt Tgt
  rw [hall, hex, hs, mem_walk, I.label_inj.eq_iff]

/-- Mapping a chain by labels sends a chain in the known-edge relation `K H` to a chain in the view's neighbourhood relation: for every list `m` of nodes and every starting node `u`, if `(u :: m).IsChain (K H)`, then `(I.label u :: m.map I.label).IsChain (I.view H).Nbr`, and the view's `chainWeight` of the mapped list equals `walkWeight I.w (u :: m)`, since each known edge keeps its weight (`wt_label`). -/
theorem chain_to {H : List (Fin I.n)} : ∀ (m : List (Fin I.n)) (u : Fin I.n),
    (u :: m).IsChain (K H) → (I.label u :: m.map I.label).IsChain (I.view H).Nbr ∧
      (I.view H).chainWeight (I.label u :: m.map I.label) = walkWeight I.w (u :: m)
  | [], u, _ => ⟨List.isChain_singleton _, rfl⟩
  | a :: m, u, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨h1, h2⟩ := chain_to m a h.2
    refine ⟨List.isChain_cons_cons.2 ⟨nbr_label.2 h.1, h1⟩, ?_⟩
    show (I.view H).wt (I.label u) (I.label a) + (I.view H).chainWeight (I.label a :: m.map I.label) =
      I.w s(u, a) + walkWeight I.w (a :: m)
    rw [h2, wt_label h.1]

/-- Every chain in the view's neighbourhood relation starting at a label comes from a chain in the known-edge relation: for every list `l` of labels and every node `u`, if `(I.label u :: l).IsChain (I.view H).Nbr`, then there is a list `m` of nodes with `l = m.map I.label` and `(u :: m).IsChain (K H)`. Each label occurring in such a chain is a label of a node (`nbr_right`), and each neighbour step is a known edge (`nbr_label`). -/
theorem chain_from {H : List (Fin I.n)} : ∀ (l : List ℕ) (u : Fin I.n),
    (I.label u :: l).IsChain (I.view H).Nbr →
      ∃ m : List (Fin I.n), l = m.map I.label ∧ (u :: m).IsChain (K H)
  | [], u, _ => ⟨[], rfl, List.isChain_singleton _⟩
  | b :: l, u, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨a, rfl⟩ := nbr_right h.1
    obtain ⟨m, rfl, hm⟩ := chain_from l a h.2
    exact ⟨a :: m, rfl, List.isChain_cons_cons.2 ⟨nbr_label.1 h.1, hm⟩⟩

/-- A known path to a target in the instance maps to a known path to a target in the view: if `H.head? = some I.s` and `h : Cand H u m`, then `VCand (I.view H) (I.label u) (m.map I.label)`. The chain and its weight transfer by `chain_to`, and the target property transfers by `vtgt_iff`, which needs the hypothesis `hd`. -/
theorem vcand_map {H : List (Fin I.n)} (hd : H.head? = some I.s) {u : Fin I.n}
    {m : List (Fin I.n)} (h : Cand H u m) : VCand (I.view H) (I.label u) (m.map I.label) :=
  ⟨(chain_to m u h.1).1, by rw [lastD_map, vtgt_iff hd]; exact h.2⟩

/-- A known path to a target in the view comes from one in the instance: if `H.head? = some I.s` and `h : VCand (I.view H) (I.label u) l`, then there is a list `m` of nodes with `l = m.map I.label` and `Cand H u m`. The chain transfers back by `chain_from`, and the target property transfers by `vtgt_iff`, which needs the hypothesis `hd`. -/
theorem vcand_from {H : List (Fin I.n)} (hd : H.head? = some I.s) {u : Fin I.n} {l : List ℕ}
    (h : VCand (I.view H) (I.label u) l) : ∃ m, l = m.map I.label ∧ Cand H u m := by
  obtain ⟨m, rfl, hm⟩ := chain_from l u h.1
  have h2 := h.2
  rw [lastD_map, vtgt_iff hd] at h2
  exact ⟨m, rfl, hm, h2⟩

/-- **The view of the model lets the agent find a nearest unvisited node**: the algorithm steps along
a path that is lightest, with the fewest edges, in the graph of the instance. -/
theorem next_nearest {H : List (Fin I.n)} (hd : H.head? = some I.s) {m : List (Fin I.n)}
    (h : Opt H (H.getLastD I.s) m) : ∃ m', Opt H (H.getLastD I.s) m' ∧
      nearest.next (I.view H) = (m'.map I.label).head? := by
  have hc : (I.view H).cur = I.label (H.getLastD I.s) := by
    cases H with
    | nil => simp at hd
    | cons y H =>
      show ((y :: H).map I.label).getLastD 0 = _
      rw [List.map_cons, List.getLastD_cons, List.getLastD_cons, lastD_map]
  have hex : ∃ l, VOpt (I.view H) (I.view H).cur l := by
    refine ⟨m.map I.label, ?_⟩
    rw [hc]
    refine ⟨vcand_map hd h.1, fun l' hl' => ?_⟩
    obtain ⟨m', rfl, hm'⟩ := vcand_from hd hl'
    rw [(chain_to m _ h.1.1).2, (chain_to m' _ hm'.1).2, List.length_map, List.length_map]
    exact h.2 m' hm'
  have h1 : nearest.next (I.view H) = (Classical.choose hex).head? := dite_eq_left hex
  have h2 := Classical.choose_spec hex
  rw [h1]
  generalize Classical.choose hex = l at h2
  rw [hc] at h2
  obtain ⟨m', rfl, hm'⟩ := vcand_from hd h2.1
  refine ⟨m', ⟨hm', fun m'' hm'' => ?_⟩, rfl⟩
  have h3 := h2.2 _ (vcand_map hd hm'')
  rwa [(chain_to m' _ hm'.1).2, (chain_to m'' _ hm''.1).2, List.length_map, List.length_map] at h3

/-! ## The run -/

/-- One step of the run preserves the invariant and shortens the remaining path: if `h : Inv P (run nearest I j) m l` and `hnd : ¬ Done I (run nearest I j)`, then there are a node `a` and a list `m1` with `m1.length < m.length` and `run nearest I (j + 1) = run nearest I j ++ [a]`, and the invariant holds for the extended walk with `m1` and the same charges `l` when `a` was already visited, or with some new `m'` and charges `l'` when `a` is a new node. -/
theorem run_step {P : List (Fin I.n)} (hP : IsTour I P) {j : ℕ} {m : List (Fin I.n)}
    {l : Fin I.n → ℝ} (h : Inv P (run nearest I j) m l) (hnd : ¬ Done I (run nearest I j)) :
    ∃ a m1, m1.length < m.length ∧ run nearest I (j + 1) = run nearest I j ++ [a] ∧
      (a ∈ run nearest I j → Inv P (run nearest I (j + 1)) m1 l) ∧
      (a ∉ run nearest I j → ∃ m' l', Inv P (run nearest I (j + 1)) m' l') := by
  obtain ⟨m', hm', hnext⟩ := next_nearest h.hd h.opt
  have hle := hm'.le h.opt.1
  have hlen : m'.length ≤ m.length := by
    rcases hm'.2 m h.opt.1 with h1 | h1
    · exact absurd (h.opt.le hm'.1) (not_le.2 h1)
    · exact h1.2
  have h' : Inv P (run nearest I j) m' l :=
    ⟨h.hd, h.cur, hm', h.nn, h.le, by have := h.cost; linarith, h.sep, h.out⟩
  obtain ⟨a, m1, rfl, hadj, h1, h2⟩ := h'.step hP hnd
  have hrun : run nearest I (j + 1) = run nearest I j ++ [a] := by
    show move I (nearest.next (I.view (run nearest I j))) (run nearest I j) = _
    unfold move
    rw [ite_eq_right hnd, hnext]
    simp only [List.map_cons, List.head?_cons, Option.bind_some, Instance.node_label]
    exact ite_eq_left hadj
  rw [hrun]
  exact ⟨a, m1, by simpa using hlen, rfl, h1, h2⟩

/-- The invariant holds at every step of the run: for every `j`, there are a list `m` and charges `l` with `Inv P (run nearest I j) m l`. This is proved by induction on `j`, starting from `enter` at the empty walk and using `run_step` while the walk is not `Done`, and keeping `m` and `l` unchanged once it is done. -/
theorem inv_run {P : List (Fin I.n)} (hP : IsTour I P) :
    ∀ j, ∃ m l, Inv P (run nearest I j) m l
  | 0 => enter (H := []) (a := I.s) (l := fun _ => 0) hP (by simp) rfl (fun _ => le_refl _)
      (fun _ => walkWeight_nonneg I.w_nonneg _) (by simp [walkWeight]) (by simp) (by simp)
  | j + 1 => by
    obtain ⟨m, l, h⟩ := inv_run hP j
    by_cases hnd : Done I (run nearest I j)
    · rw [run_succ_of_done hnd]; exact ⟨m, l, h⟩
    · obtain ⟨a, m1, -, -, h1, h2⟩ := run_step hP h hnd
      by_cases ha : a ∈ run nearest I j
      · exact ⟨m1, l, h1 ha⟩
      · exact h2 ha

/-- **The walk ends**: every step shortens the chosen path or discovers a node. -/
theorem explores {P : List (Fin I.n)} (hP : IsTour I P) : Explores nearest I := by
  have key : ∀ c L j m l, Inv P (run nearest I j) m l →
      (Finset.univ \ (run nearest I j).toFinset).card = c → m.length = L → Explores nearest I := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ihc =>
      intro L
      induction L using Nat.strong_induction_on with
      | _ L ihL =>
        intro j m l h hc hL
        by_cases hnd : Done I (run nearest I j)
        · exact ⟨j, hnd⟩
        · obtain ⟨a, m1, hlen, hrun, h1, h2⟩ := run_step hP h hnd
          by_cases ha : a ∈ run nearest I j
          · refine ihL m1.length (by omega) (j + 1) m1 l (h1 ha) ?_ rfl
            rw [← hc, hrun]
            congr 2
            ext y
            simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
            exact ⟨fun h => h.elim id fun h => h ▸ ha, Or.inl⟩
          · obtain ⟨m', l', h3⟩ := h2 ha
            refine ihc _ ?_ m'.length (j + 1) m' l' h3 rfl rfl
            rw [← hc, hrun]
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => ?_, fun he => ?_⟩
            · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset,
                List.mem_append, not_or] at hy ⊢
              exact hy.1
            · have : a ∈ Finset.univ \ (run nearest I j).toFinset := by simpa using ha
              rw [← he] at this
              simp at this
  obtain ⟨m, l, h⟩ := inv_run hP 0
  exact key _ _ 0 m l h rfl rfl

/-- The harmonic number is bounded by `2` plus the base-`2` logarithm: for every `n : ℕ`, `(harmonic n : ℝ) ≤ 2 + (Nat.log2 n : ℝ)`. It follows from `harmonic_le_one_add_log` together with `Real.log n ≤ (Nat.log2 n : ℝ) + 1`. -/
theorem harmonic_le_log2 (n : ℕ) : (harmonic n : ℝ) ≤ 2 + (Nat.log2 n : ℝ) := by
  have h1 := harmonic_le_one_add_log n
  have h2 : Real.log n ≤ (Nat.log2 n : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h3 : (n : ℝ) ≤ 2 ^ (Nat.log2 n + 1) := by exact_mod_cast (Nat.lt_log2_self).le
      have h4 := Real.log_le_log (by exact_mod_cast hn) h3
      rw [Real.log_pow] at h4
      have h5 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have h6 : (0 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := by positivity
      have h7 := mul_le_mul_of_nonneg_left h5 h6
      push_cast at h4 h7
      linarith
  linarith

/-- **The nearest-neighbour walk explores every weighted graph with ratio `2 (2 + log₂ n)`.** -/
theorem nn_main (I : Instance) : Explores nearest I ∧
    travelled nearest I ≤ (2 * (2 + (Nat.log2 I.n : ℝ))) * opt I := by
  obtain ⟨P0, hP0⟩ := exists_tour I
  have hE : Explores nearest I := explores hP0
  refine ⟨hE, ?_⟩
  have hpos : (0 : ℝ) < 2 * (2 + (Nat.log2 I.n : ℝ)) := by positivity
  rw [← div_le_iff₀' hpos]
  refine le_csInf ⟨_, P0, hP0, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  rw [div_le_iff₀' hpos]
  obtain ⟨m, l, h⟩ := inv_run hP (Nat.find hE)
  have hd : Done I (run nearest I (Nat.find hE)) := Nat.find_spec hE
  have h1 : travelled nearest I = walkWeight I.w (run nearest I (Nat.find hE)) := dite_eq_left hE
  have h2 := h.cost
  have h3 := walkWeight_nonneg I.w_nonneg ((run nearest I (Nat.find hE)).getLastD I.s :: m)
  have h4 := sum_le hP l h.nn h.le (fun x y => h.sep x (hd.2 x) y (hd.2 y)) I.n
    (run nearest I (Nat.find hE)).toFinset (by
      rw [show (run nearest I (Nat.find hE)).toFinset = Finset.univ by
        ext y; simpa using hd.2 y, Finset.card_univ, Fintype.card_fin])
  have h5 := mul_le_mul_of_nonneg_left (harmonic_le_log2 I.n)
    (mul_nonneg zero_le_two (walkWeight_nonneg I.w_nonneg P))
  rw [h1]
  linarith

end Inst

/-! ## The row -/

/-- The time of the model, the ratio rounded up, is at most `4 log₂ n + 4`. -/
theorem time_le (I : Instance) : model_general.time nearest I ≤ 4 * Nat.log2 I.n + 4 := by
  show ⌈familyCost generalClass nearest I⌉₊ ≤ _
  refine Nat.ceil_le.2 ?_
  push_cast
  have h0 : (0 : ℝ) ≤ (Nat.log2 I.n : ℝ) := by positivity
  by_cases h : Adm generalClass I
  · have := (familyCost_le_iff h nearest _).2 (nn_main I).2
    linarith
  · have h1 : familyCost generalClass nearest I = 0 := by simp [familyCost, h]
    rw [h1]; linarith

/-- **[Baligacs2026Exploration], ratio `O(log n)` on all weighted graphs**, by the nearest-neighbour
walk (Rosenkrantz, Stearns and Lewis, as reported on p. 3). -/
theorem obligation_Baligacs2026Exploration_general_3 :
    Claims.online_exploration.obligation_Baligacs2026Exploration_general_3_at_model := by
  refine ⟨nearest, 4, ?_, trivial, trivial, ⟨⟨4, fun I _ => ?_⟩, fun _ _ => trivial⟩,
    fun I _ => (nn_main I).1⟩
  · obtain ⟨I, hI⟩ := general_nonvacuous nearest
    exact ⟨I, hI, trivial⟩
  · exact time_le I

end MobilityMatters.Survey.OnlineExploration.Rows.GeneralLog
