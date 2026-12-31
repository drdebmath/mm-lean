module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# The shifting path of the `dynamic-global` solver (11 Nov 2026)

Lemma (b) of the plan of `proof/dispersion-dynamics.md` §6.  In a connected graph, from an
occupied node `x₀` to an empty node there is a path whose nodes are pairwise distinct and all
occupied, and whose last node is adjacent to an empty node: take a path from `x₀` to the empty
node and cut it before its first empty node.  The solver shifts the agents along such a path.
-/

namespace MobilityMatters.Survey.Dispersion.DynGlobalPath

/-- **Cut a chain before its first node outside `P`.** -/
theorem chain_prefix {α : Type*} (R : α → α → Prop) (P : α → Prop) :
    ∀ (x : α) (l : List α), List.IsChain R (x :: l) → P x → (∃ z ∈ l, ¬ P z) →
      ∃ xs : List α, (x :: xs) <+: (x :: l) ∧ (∀ y ∈ x :: xs, P y) ∧
        ∃ z, ¬ P z ∧ R ((x :: xs).getLast (List.cons_ne_nil _ _)) z
  | _, [], _, _, ⟨_, hz, _⟩ => absurd hz List.not_mem_nil
  | x, y :: l, hc, hx, ⟨z, hz, hnz⟩ => by
    rw [List.isChain_cons_cons] at hc
    by_cases hy : P y
    · have hz' : z ∈ l := by
        rcases List.mem_cons.1 hz with h | h
        · exact absurd (h ▸ hy) hnz
        · exact h
      obtain ⟨xs, hpre, hall, z', hz'', hR⟩ := chain_prefix R P y l hc.2 hy ⟨z, hz', hnz⟩
      refine ⟨y :: xs, ?_, ?_, z', hz'', ?_⟩
      · exact List.cons_prefix_cons.2 ⟨rfl, hpre⟩
      · intro u hu
        rcases List.mem_cons.1 hu with h | h
        · exact h ▸ hx
        · exact hall u h
      · rwa [List.getLast_cons (List.cons_ne_nil _ _)]
    · refine ⟨[], List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩, ?_, y, hy, ?_⟩
      · intro u hu
        rw [List.mem_singleton] at hu
        exact hu ▸ hx
      · simpa using hc.1

/-- **The shifting path.**  In a connected graph, from a node `x₀` in `P` to a node outside
`P`, there is a list `x₀ :: xs` of pairwise distinct nodes of `P`, consecutive nodes adjacent,
whose last node is adjacent to a node outside `P`. -/
theorem exists_shift_path {V : Type*} [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (P : V → Prop) (x₀ z : V) (hx : P x₀) (hz : ¬ P z) :
    ∃ xs : List V, (x₀ :: xs).Nodup ∧ (∀ y ∈ x₀ :: xs, P y) ∧
      List.IsChain (fun a b => G.Adj a b ∧ P a ∧ P b) (x₀ :: xs) ∧
      ∃ z', ¬ P z' ∧ G.Adj ((x₀ :: xs).getLast (List.cons_ne_nil _ _)) z' := by
  let p := (hG.preconnected x₀ z).some.toPath
  have hsupp : p.1.support = x₀ :: p.1.support.tail := (SimpleGraph.Walk.cons_tail_support _).symm
  have hchain : List.IsChain G.Adj (x₀ :: p.1.support.tail) := by
    rw [← hsupp]; exact p.1.isChain_adj_support
  have hnodup : (x₀ :: p.1.support.tail).Nodup := by
    rw [← hsupp]; exact p.2.support_nodup
  have hzmem : z ∈ p.1.support.tail := by
    have h1 : z ∈ p.1.support := p.1.end_mem_support
    rw [hsupp] at h1
    rcases List.mem_cons.1 h1 with h | h
    · exact absurd (h ▸ hx) hz
    · exact h
  obtain ⟨xs, hpre, hall, z', hz', hR⟩ :=
    chain_prefix G.Adj P x₀ p.1.support.tail hchain hx ⟨z, hzmem, hz⟩
  refine ⟨xs, hpre.nodup hnodup, hall, ?_, z', hz', hR⟩
  have hc : List.IsChain G.Adj (x₀ :: xs) := hchain.prefix hpre
  rw [List.isChain_iff_getElem] at hc ⊢
  intro i hi
  exact ⟨hc i hi, hall _ (List.getElem_mem _), hall _ (List.getElem_mem _)⟩

end MobilityMatters.Survey.Dispersion.DynGlobalPath
