module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge

@[expose] public section

/-!
# Knowledge `map`

The agents have a map.

The survey's assumption: `site/assumptions/a/exploration--knowledge--map.html`, `site/assumptions/a/black-hole-search--knowledge--map.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).

## The map input (hub task #366, Step-1 contract approved 6 Dec 2026)

The value gives the program the **map**: the port-labelled graph of the instance with its own
node names and ports, *unanchored* (not where the agents start).  `MapInput` and `mapOf` are the
input; the model transformer that hands it to the program is `withGraphMap` in
`Assemble/GraphAgents/WithMap.lean` (a leaf, routed by the generator; `meaning` is unchanged).

| source | Lean name | status |
|---|---|---|
| survey `knowledge = map` ("the agents have a map") | `MapInput`, `mapOf` | DEFINED |
| the map holds the instance's graph and ports | `mapOf_n`, `mapOf_D`, `mapOf_G`, `mapOf_degree`, `mapOf_nbr` | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Map

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Knowledge `map`**. -/
def meaning : Meaning where
  control := fun _ u => Nat.clog 2 u
  isUnknown := (MobilityMatters.Assemble.GraphAgents.Knowledge.map = .unknown)
  knowsBound := false

/-- The plain reading of the guard. -/
theorem isUnknown_iff : meaning.isUnknown ↔ False := by
  simp [meaning]

/-- **The map of the instance** (knowledge `map`, #366 Step-1 contract approved 6 Dec 2026): the
port-labelled graph, with the instance's own node names `Fin n` and its own ports.  It is
*unanchored*: it does not say where the agents start. -/
structure MapInput where
  /-- the number of nodes -/
  n : ℕ
  /-- the degree bound of the port graph -/
  D : ℕ
  /-- the port-labelled graph -/
  G : PortGraph (Fin n) D

/-- The map given to the program on the instance `w`: its graph with its ports. -/
def mapOf (w : GraphAgentInstance) : MapInput := ⟨w.n, w.D, w.G⟩

@[simp] theorem mapOf_n (w : GraphAgentInstance) : (mapOf w).n = w.n := rfl
@[simp] theorem mapOf_D (w : GraphAgentInstance) : (mapOf w).D = w.D := rfl
/-- The map carries the instance's own port graph. -/
theorem mapOf_G (w : GraphAgentInstance) : (mapOf w).G = w.G := rfl
/-- The degree of every node is read off the map. -/
theorem mapOf_degree (w : GraphAgentInstance) (v : Fin w.n) : (mapOf w).G.degree v = w.G.degree v :=
  rfl
/-- The neighbour behind every port is read off the map. -/
theorem mapOf_nbr (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D) :
    (mapOf w).G.nbr v p = w.G.nbr v p := rfl

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Map
