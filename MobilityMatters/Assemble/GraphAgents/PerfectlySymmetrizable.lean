module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Perfectly symmetrizable start nodes (task #48, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #48 (2/3) (i), 15 Nov 2026).  Definition 1.2 of
[Fraigniaud2013Delays] (PDF p.2 = printed p.2), written from scratch over the **underlying simple
graph** `w.H` of an instance.  It does not reuse `PortSym` of `Survey/Rendezvous/Proofs.lean`, which
fixes the instance's own port graph `w.G`: Definition 1.2 quantifies over **every** port labelling.

The paper (p.2): "A function assigning port numbers to every edge is called a port labeling"; at a
node `v` "edges incident to `v` have distinct labels in `{0, …, d − 1}`, where `d` is the degree of
`v`" (p.1).  An automorphism `f` "preserves a given port labeling `µ`, if for any `w, w'`, the port
number corresponding to edge `{w, w'}` at node `w` is equal to the port number corresponding to edge
`{f(w), f(w')}` at node `f(w)`" (p.2).  "Definition 1.2 Nodes `u` and `v` of a tree `T` are
perfectly symmetrizable if there exists a port labeling `µ` of `T` and an automorphism of the tree
preserving `µ` that carries one node on the other."  Fact 1.1 (p.2): two agents can solve
rendezvous in a tree iff their initial positions are not perfectly symmetrizable.

The definition is stated for every simple graph; the paper uses it on trees.  On an instance, the
two start nodes are those of agents `0` and `1` (the rendezvous task has a team of two); an
instance with fewer than two agents is not perfectly symmetrizable.  Two equal start nodes are
perfectly symmetrizable (the identity), as in the paper, whose agents start at two distinct nodes.

| paper | Lean | status |
|---|---|---|
| port labelling ([Fraigniaud2013Delays] §1, p.1) | `IsPortLabelling` | DEFINED |
| Definition 1.2 (p.2) | `PerfectlySymmetrizableNodes` | DEFINED |
| Definition 1.2 on the start nodes of an instance | `PerfectlySymmetrizable` | DEFINED |
-/

namespace MobilityMatters.Assemble.GraphAgents

/-- **A port labelling** of a simple graph ([Fraigniaud2013Delays] §1, PDF p.1): at every node `v`,
`μ v` numbers the neighbours of `v` bijectively by `{0, …, deg v − 1}` (`μ v u` is the port number
of the edge `{v, u}` at `v`). -/
def IsPortLabelling {V : Type*} (H : SimpleGraph V) [∀ v, Fintype (H.neighborSet v)]
    (μ : V → V → ℕ) : Prop :=
  ∀ v, Set.BijOn (μ v) (H.neighborSet v) (Set.Iio (H.degree v))

/-- **Perfectly symmetrizable nodes** ([Fraigniaud2013Delays] Definition 1.2, PDF p.2): some port
labelling `μ` of `H` and some automorphism `f` of `H` preserving `μ` with `f u = v`. -/
def PerfectlySymmetrizableNodes {V : Type*} (H : SimpleGraph V) [∀ v, Fintype (H.neighborSet v)]
    (u v : V) : Prop :=
  ∃ μ : V → V → ℕ, IsPortLabelling H μ ∧
    ∃ f : H ≃g H, (∀ x y, H.Adj x y → μ (f x) (f y) = μ x y) ∧ f u = v

/-- **The start nodes of the instance are perfectly symmetrizable** ([Fraigniaud2013Delays]
Definition 1.2, PDF p.2): the team has two agents at least, and the start nodes of agents `0` and
`1` are perfectly symmetrizable in the underlying graph `w.H`. -/
def PerfectlySymmetrizable (w : GraphAgentInstance) : Prop :=
  letI := w.hAdj
  ∃ h : 2 ≤ w.team,
    PerfectlySymmetrizableNodes w.H (w.start ⟨0, by omega⟩) (w.start ⟨1, h⟩)

end MobilityMatters.Assemble.GraphAgents
