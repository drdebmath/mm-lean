module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# The minimum degree of a spanning tree, `Δ*(G)` (task #62, step 2a, 16 Nov 2026)

New, Mathlib-only module (APPROVAL #62 (2/4), R2).  [Czyzowicz2017Collisionfree], §3.2, p. 8
(printed; PDF p. 9): "We say that T is a spanning tree of G if T is a tree such that
V(T) = V(G) and E(T) ⊆ E(G). Then, T is a minimum degree spanning tree of G if T is a spanning
tree of G and the degree of T is minimum over the degrees of all spanning trees of G. Define
∆*(G) = ∆(T), where T is a minimum degree spanning tree of G."

`minSpanningTreeDegree G` is that number: the least `d` such that some tree `T ≤ G` on the
vertices of `G` has every degree at most `d`.  It is an **integer** (a natural number); the
fractional spanning tree LP (6)-(9) of the paper is only the device of its lower-bound proof
(with Claim [11], pp. 9-10 (printed; PDF pp. 10-11)) and is not defined here.

**Non-vacuity** (APPROVAL #62 (3/4), C1).  `sInf ∅ = 0`, so the definition would be junk on a
disconnected graph.  For a connected `G` the set is nonempty and the minimum is attained
(`exists_isTree_degree_le_minSpanningTreeDegree`, with `minSpanningTreeDegree_le` it is exactly
`∆(T)` of a minimum degree spanning tree); it is at most the maximum degree
(`minSpanningTreeDegree_le_maxDegree`) and at least `1` on two or more vertices
(`one_le_minSpanningTreeDegree`).

| statement | Lean | status |
|---|---|---|
| the definition of `∆*(G)`, p. 8 (printed; PDF p. 9) | `minSpanningTreeDegree` | DEFINED |
| a connected graph has a spanning tree (so the set is nonempty) | `spanningTreeDegrees_nonempty` | PROVED |
| the minimum is attained by a spanning tree | `exists_isTree_degree_le_minSpanningTreeDegree` | PROVED |
| a degree bound of any spanning tree bounds `∆*` | `minSpanningTreeDegree_le` | PROVED |
| `∆*(G) ≤ ∆(G)` | `minSpanningTreeDegree_le_of_degree_le`, `minSpanningTreeDegree_le_maxDegree` | PROVED |
| `1 ≤ ∆*(G)` for a connected `G` on at least two vertices | `one_le_minSpanningTreeDegree` | PROVED |
-/

namespace MobilityMatters.Graphs

open Classical in
/-- **`∆*(G)`** [Czyzowicz2017Collisionfree, p. 8 (printed; PDF p. 9)]: the least `d` such that
some spanning tree `T` of `G` (a tree `T ≤ G` on the vertices of `G`) has every degree at most
`d`, that is the maximum degree of a minimum degree spanning tree.  `0` (junk) when `G` has no
spanning tree; on a connected graph it is attained (`exists_isTree_degree_le_minSpanningTreeDegree`). -/
noncomputable def minSpanningTreeDegree {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {d | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.degree v ≤ d}

section

open Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A connected graph has a spanning tree, so the set of `minSpanningTreeDegree` is nonempty. -/
theorem spanningTreeDegrees_nonempty (hG : G.Connected) :
    {d | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.degree v ≤ d}.Nonempty := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  exact ⟨Finset.univ.sup fun v => T.degree v, T, hle, hT,
    fun v => Finset.le_sup (f := fun v => T.degree v) (Finset.mem_univ v)⟩

/-- Every spanning tree with all degrees at most `d` bounds `∆*(G)` by `d`. -/
theorem minSpanningTreeDegree_le {T : SimpleGraph V} {d : ℕ} (hle : T ≤ G) (hT : T.IsTree)
    (h : ∀ v, T.degree v ≤ d) : minSpanningTreeDegree G ≤ d :=
  Nat.sInf_le ⟨T, hle, hT, h⟩

/-- **The minimum is attained**: a connected graph has a spanning tree with every degree at most
`∆*(G)`; by `minSpanningTreeDegree_le` its maximum degree is `∆*(G)`. -/
theorem exists_isTree_degree_le_minSpanningTreeDegree (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.degree v ≤ minSpanningTreeDegree G :=
  Nat.sInf_mem (spanningTreeDegrees_nonempty hG)

/-- `∆*(G)` is at most every bound on the degrees of a connected `G`. -/
theorem minSpanningTreeDegree_le_of_degree_le (hG : G.Connected) {d : ℕ}
    (h : ∀ v, G.degree v ≤ d) : minSpanningTreeDegree G ≤ d := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  exact minSpanningTreeDegree_le hle hT fun v => (SimpleGraph.degree_le_of_le hle).trans (h v)

/-- `∆*(G) ≤ ∆(G)` for a connected `G`. -/
theorem minSpanningTreeDegree_le_maxDegree (hG : G.Connected) :
    minSpanningTreeDegree G ≤ G.maxDegree :=
  minSpanningTreeDegree_le_of_degree_le hG fun v => G.degree_le_maxDegree v

/-- `1 ≤ ∆*(G)` for a connected `G` on at least two vertices. -/
theorem one_le_minSpanningTreeDegree [Nontrivial V] (hG : G.Connected) :
    1 ≤ minSpanningTreeDegree G := by
  obtain ⟨T, -, hT, h⟩ := exists_isTree_degree_le_minSpanningTreeDegree hG
  obtain ⟨v⟩ := hG.nonempty
  exact (hT.connected.preconnected.degree_pos_of_nontrivial v).trans_le (h v)

end

end MobilityMatters.Graphs
