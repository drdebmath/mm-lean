module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Dynamics `temporal` with a budget of transient edges (task #63, step 2a, 16 Nov 2026)

NOT GENERATED. New, additive module (APPROVAL #63, 16 Nov 2026, D2, D3). The value file
`Dynamics/Temporal.lean` and its `reading` are unchanged; this file adds the reading of the
class `H(η)` of [Gotoh2021Dynamic]: the snapshots of a run are spanning subgraphs of the
footprint, the temporal graph is temporally connected, and at most `η` of the footprint's edges
are **transient**.

[Gotoh2021Dynamic] §2.1, p. 3: "An edge e ∈ E is said to be recurrent if ∀t ∈ Z+, ∃t' > t :
ρ(e, t') = 1 … An edge e ∈ E that is not recurrent is said to be transient; in other words, a
transient edge appears only in a finite number of snapshots. … the number η(G) = |E⁻| = |E| − σ(G)
of transient edges is called the evanescence of G". An edge of the footprint that never appears
is transient, as in the paper (it appears in finitely many, zero, snapshots).

Def. 1, §2.2, p. 4: temporally connected means `J(u, v, t) ≠ ∅` for all `t, u, v`, with the
journeys of §2.1, p. 3, whose times increase strictly (`t_{i+1} > t_i`). This is
`Graphs.StrictJourney`; the library's `Graphs.TemporallyConnected` (and the survey's gloss) uses
non-decreasing times, a larger class (D2). §3.1, p. 5: `H(η) = {G ∈ H : η(G) ≤ η}`.

| source | Lean | status |
|---|---|---|
| journeys, §2.1 p. 3; Def. 1 p. 4 | `StrictTemporallyConnected` | DEFINED |
| transient edges `E⁻`, §2.1 p. 3 | `transientEdges` | DEFINED |
| evanescence `η(G)`, §2.1 p. 3 | `transientCount` | DEFINED |
| the class `H(η)` on a footprint, §3.1 p. 5 | `reading` | DEFINED |
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.TemporalBudget

open MobilityMatters.Assemble.GraphAgents

/-- **Temporally connected** in the sense of [Gotoh2021Dynamic] Def. 1 (p. 4): from every node,
at every time, a journey with strictly increasing times reaches every node. -/
def StrictTemporallyConnected {V : Type*} (G : ℕ → SimpleGraph V) : Prop :=
  ∀ u v t, Graphs.StrictJourney G t u v

/-- The **transient edges** of the temporal graph `G` on the footprint `w.H`
([Gotoh2021Dynamic] §2.1, p. 3): the edges of the footprint present in finitely many
snapshots (an edge never present included). -/
def transientEdges (w : GraphAgentInstance) (G : ℕ → SimpleGraph (Fin w.n)) :
    Set (Sym2 (Fin w.n)) :=
  {e | e ∈ w.H.edgeSet ∧ {t : ℕ | e ∈ (G t).edgeSet}.Finite}

/-- The **evanescence** `η(G)` ([Gotoh2021Dynamic] §2.1, p. 3): the number of transient edges.
The set is finite (it is a set of edges of a graph on `Fin w.n`), so `ncard` is its size. -/
noncomputable def transientCount (w : GraphAgentInstance) (G : ℕ → SimpleGraph (Fin w.n)) : ℕ :=
  (transientEdges w G).ncard

/-- **The spanning graphs of the rounds, in the class `H(η)`** ([Gotoh2021Dynamic] §3.1, p. 5):
every snapshot is a spanning subgraph of the footprint `w.H`, the temporal graph is temporally
connected (Def. 1, p. 4), and at most `eta` edges are transient. -/
def reading (w : GraphAgentInstance) (eta : ℕ) (G : ℕ → SimpleGraph (Fin w.n)) : Prop :=
  (∀ t, G t ≤ w.H) ∧ StrictTemporallyConnected G ∧ transientCount w G ≤ eta

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.TemporalBudget
