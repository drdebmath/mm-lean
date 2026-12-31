module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Map

@[expose] public section

/-!
# Knowledge `known`

The graph is known (decontamination).

The survey's assumption: `site/assumptions/a/decontamination--knowledge--known.html`.  Part of the split of
the graph-agent engine by assumption (13 Nov 2026, `ownscratch/assumption-split-agents/`); the old engine's
reading of the value (`Assemble/GraphAgents.lean`) is this meaning (`Assemble/GraphAgents/SplitCheck.lean`).

## The anchored map input (hub task #366, Step-1 contract approved 6 Dec 2026)

The value gives the program the **anchored map**: the map of `Knowledge/Map.lean` together with
the home base, as in [Barriere2002Capture] (SPAA 2002, pp. 202-206: the strategy is computed from
the known tree `T` and the homebase `x`).  The model transformer is `withKnownMap` in
`Assemble/GraphAgents/WithMap.lean`; `meaning` is unchanged (the guard still switches off the
Monotone clause, a recorded reading, not the input).

| source | Lean name | status |
|---|---|---|
| survey `knowledge = known` (graph known, decontamination) | `AnchoredMap`, `homeOf`, `anchoredMapOf` | DEFINED |
| in a rooted start the home base is every agent's start | `homeOf_eq_start` | PROVED |
| the anchored map carries the map | `anchoredMapOf_map`, `anchoredMapOf_home` | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Known

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- **Knowledge `known`**. -/
def meaning : Meaning where
  control := fun _ u => Nat.clog 2 u
  isUnknown := (MobilityMatters.Assemble.GraphAgents.Knowledge.known = .unknown)
  knowsBound := false

/-- The plain reading of the guard. -/
theorem isUnknown_iff : meaning.isUnknown ↔ False := by
  simp [meaning]

/-- **The anchored map** (knowledge `known`, decontamination; #366 Step-1 contract approved
6 Dec 2026): the map of the instance together with the home base, the node the strategy is
computed from ([Barriere2002Capture]: the strategy is computed from the known tree `T` and the
homebase `x`). -/
structure AnchoredMap where
  /-- the map (graph and ports) -/
  map : Map.MapInput
  /-- the home base, a node of the map -/
  home : Fin map.n

/-- **The home base** of the instance: the start of the first agent.  In a rooted start (the
`initial` axis value `rooted`, every agent starts at the home base) it is the start of every
agent (`homeOf_eq_start`). -/
def homeOf (w : GraphAgentInstance) : Fin w.n := w.start ⟨0, Nat.lt_of_lt_of_le Nat.one_pos w.hteam⟩

/-- In a rooted start the home base is where every agent starts. -/
theorem homeOf_eq_start (w : GraphAgentInstance) (h : ∀ i j, w.start i = w.start j)
    (i : Fin w.team) : homeOf w = w.start i := h _ _

/-- The anchored map given to the program on the instance `w`. -/
def anchoredMapOf (w : GraphAgentInstance) : AnchoredMap := ⟨Map.mapOf w, homeOf w⟩

/-- The map component of the anchored map on the instance `w` is the unanchored map `Map.mapOf w`
(by `rfl`; a `simp` lemma). -/
@[simp] theorem anchoredMapOf_map (w : GraphAgentInstance) :
    (anchoredMapOf w).map = Map.mapOf w := rfl
/-- The home base component of the anchored map on the instance `w` is `homeOf w`, the start of
the first agent (by `rfl`). -/
theorem anchoredMapOf_home (w : GraphAgentInstance) : (anchoredMapOf w).home = homeOf w := rfl

end MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Known
