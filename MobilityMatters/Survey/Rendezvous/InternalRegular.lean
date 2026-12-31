module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Finite internally regular trees (hub task 310, R8 and R9)

The class of instances on which the rows of [Bhagat2024Deterministic] on the variant
`rendezvous/labelled-infinite-trees` are stated (coordinator ruling of 28 Nov 2026).  The source's
trees are infinite and regular (§1.1, PDF p.2; Theorem 2.1, PDF p.18); the engine holds finite
graphs only (`GraphAgentInstance` has the nodes `Fin n`), so the rows read the source's own finite
reading (§4, PDF p.25): "All our algorithms work for finite trees as well, without change of
complexity. (In the case of finite trees, 'regular' means that all internal nodes have the same
degree.)"

`InternalRegular w`: the instance has at least two nodes, and all its internal nodes (the nodes
of degree at least two) have one degree.  That the graph is a tree is not repeated here: it is
the `topology = tree` axis of the variant's model, and the rows read the class only on the
instances the model admits (`ClaimTOn`, `NeedsOmegaTimeT`).  The path (internal degree `2`, the
case `Δ = 2` of the source) and every finite ball of a regular tree belong to the class.

| item | Lean | status |
|---|---|---|
| number of neighbours of a node | `nbrCount`, `nbrCount_eq_degree` (Mathlib's `degree`) | DEFINED, PROVED |
| internally regular graph on `Fin k` | `InternalRegularGraph` | DEFINED |
| the class of the instances | `InternalRegular` | DEFINED |
| non-vacuity: the paths on 3 and 4 nodes | `path3_internalRegular`, `path4_internalRegular` | PROVED |
| non-vacuity: a tree that is not a path or a star (6 nodes, internal degree 3) | `doubleStar_internalRegular` | PROVED |
| exclusion: a spider with internal degrees 3 and 2 | `spider_not_internalRegular` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous

open MobilityMatters.Assemble.GraphAgents

/-- The number of neighbours of the node `v` of a graph on `Fin k`. -/
def nbrCount {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (v : Fin k) : ℕ :=
  (Finset.univ.filter (H.Adj v)).card

/-- `nbrCount` is Mathlib's degree. -/
theorem nbrCount_eq_degree {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (v : Fin k) :
    nbrCount H v = H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rfl

/-- **An internally regular graph on `Fin k`**: at least two nodes, and one degree `d` shared by
every internal node (a node with at least two neighbours) ([Bhagat2024Deterministic] §4, PDF
p.25). -/
def InternalRegularGraph {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : Prop :=
  2 ≤ k ∧ ∃ d : ℕ, ∀ v : Fin k, 2 ≤ nbrCount H v → nbrCount H v = d

/-- **The class of the rows of [Bhagat2024Deterministic]** on `labelled-infinite-trees`: the
underlying graph of the instance is internally regular (the model's `topology = tree` axis makes
it a tree). -/
def InternalRegular (w : GraphAgentInstance) : Prop :=
  @InternalRegularGraph w.n w.H w.hAdj

/-- `InternalRegular w` unfolds (definitionally, `Iff.rfl`) to `InternalRegularGraph` of the instance's
underlying graph `w.H`: at least two nodes, and one degree `d` for every node with at least two
neighbours, counted by `nbrCount`. -/
theorem internalRegular_iff (w : GraphAgentInstance) :
    InternalRegular w ↔
      2 ≤ w.n ∧ ∃ d : ℕ, ∀ v : Fin w.n, 2 ≤ @nbrCount w.n w.H w.hAdj v →
        @nbrCount w.n w.H w.hAdj v = d :=
  Iff.rfl

namespace InternalRegular

/-- A graph on `Fin k` given by a symmetric, irreflexive Boolean adjacency. -/
def boolGraph {k : ℕ} (e : Fin k → Fin k → Bool) (hs : ∀ a b, e a b = e b a)
    (hl : ∀ a, e a a = false) : SimpleGraph (Fin k) where
  Adj a b := e a b = true
  symm := ⟨fun a b h => by rw [hs]; exact h⟩
  loopless := ⟨fun a h => by rw [hl] at h; exact Bool.false_ne_true h⟩

instance {k : ℕ} (e : Fin k → Fin k → Bool) (hs : ∀ a b, e a b = e b a)
    (hl : ∀ a, e a a = false) : DecidableRel (boolGraph e hs hl).Adj :=
  fun a b => inferInstanceAs (Decidable (e a b = true))

/-- The adjacency of the graph with the undirected edges `es` (pairs of node indices). -/
def edgeAdj (k : ℕ) (es : List (ℕ × ℕ)) (a b : Fin k) : Bool :=
  decide ((a.val, b.val) ∈ es) || decide ((b.val, a.val) ∈ es)

/-- The path `0 - 1 - 2`. -/
abbrev path3 : SimpleGraph (Fin 3) :=
  boolGraph (edgeAdj 3 [(0, 1), (1, 2)]) (by decide) (by decide)

/-- The path `0 - 1 - 2 - 3`. -/
abbrev path4 : SimpleGraph (Fin 4) :=
  boolGraph (edgeAdj 4 [(0, 1), (1, 2), (2, 3)]) (by decide) (by decide)

/-- The double star: the adjacent nodes `0`, `1`, with the leaves `2`, `3` on `0` and `4`, `5` on
`1`.  A tree that is neither a path nor a star; both internal nodes have degree `3`. -/
abbrev doubleStar : SimpleGraph (Fin 6) :=
  boolGraph (edgeAdj 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]) (by decide) (by decide)

/-- A spider: the centre `0` with the legs `0 - 1 - 4`, `0 - 2`, `0 - 3`; the internal nodes `0`
and `1` have the degrees `3` and `2`. -/
abbrev spider : SimpleGraph (Fin 5) :=
  boolGraph (edgeAdj 5 [(0, 1), (0, 2), (0, 3), (1, 4)]) (by decide) (by decide)

/-- Non-vacuity: the path on 3 nodes is internally regular (internal degree `2`). -/
theorem path3_internalRegular : InternalRegularGraph path3 :=
  ⟨by decide, 2, by decide⟩

/-- Non-vacuity: the path on 4 nodes is internally regular (internal degree `2`). -/
theorem path4_internalRegular : InternalRegularGraph path4 :=
  ⟨by decide, 2, by decide⟩

/-- Non-vacuity: the double star on 6 nodes, a tree that is neither a path nor a star, is internally
regular with internal degree `3`. -/
theorem doubleStar_internalRegular : InternalRegularGraph doubleStar :=
  ⟨by decide, 3, by decide⟩

/-- Exclusion: the spider on 5 nodes is not internally regular, since its internal nodes `0` and `1`
have the different degrees `3` and `2`. -/
theorem spider_not_internalRegular : ¬ InternalRegularGraph spider := by
  rintro ⟨-, d, hd⟩
  have h0 : nbrCount spider 0 = 3 := by decide
  have h1 : nbrCount spider 1 = 2 := by decide
  have e0 := hd 0 (by rw [h0]; decide)
  have e1 := hd 1 (by rw [h1])
  omega

end InternalRegular

end MobilityMatters.Survey.Rendezvous
