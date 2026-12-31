module

public import MobilityMatters.Assemble.GraphAgents.DirectedCore
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication

@[expose] public section

/-! The directed model assembled from the communication meaning. The h-hop field controls outgoing-neighbour visibility. Other instance restrictions are the fixed directed engine model.

Engine finding GA-dir-mem (hub task 363): `dBits` charges the least register bound `B` with
`MemBound`, and `0` when there is none, so a solver needs a register bound for its memory to
mean anything. The main engine has this bound in `Parts.graphTask` (`Parts.RegBoundedOn`). The
helpers below give such a bound from a bound on the register values (`memBound_of_le`). -/

namespace MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents

noncomputable def composeDirected (axes : GraphAgentAxes) (goal : GraphAgentGoal) (communication : GraphAgents.Assumptions.Model.Communication.Meaning) : Model where
  assumptions := axesToAssumptions axes goal
  World := DInstance
  Algo := DProgram
  goal alg w := (∃ t, DispersedAt communication.hHop alg w t) ∧
    ∃ B, MemBound communication.hHop alg w B
  Solves alg w := (∃ t, DispersedAt communication.hHop alg w t) ∧
    ∃ B, MemBound communication.hHop alg w B
  team w := w.team
  size w := w.n
  edges w := w.G.arcs
  degree w := w.G.maxOut
  diameter w := w.G.diameter
  agents _ := 0
  colours _ := 0
  bits alg w := dBits communication.hHop alg w
  time alg w := dTime communication.hHop alg w
  admits _ w := InstanceOk w
  timeBounded alg w := ∃ T, DTimeBound communication.hHop alg w T
  teamAt _ w := w.team

/-- **A bound on the register values gives a register bound**: `Nat.size V` bits. -/
theorem memBound_of_le {hop : Bool} {alg : DProgram} {w : DInstance} {V : ℕ}
    (h : ∀ t i, (run hop alg w t i).2 ≤ V) : MemBound hop alg w (Nat.size V) :=
  fun t i => Nat.size_le_size (h t i)

end MobilityMatters.Assemble.DirectedAgents
