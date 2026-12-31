module

public import MobilityMatters.Assemble.GraphAgents.DirectedCore

@[expose] public section

namespace MobilityMatters.Assemble.DirectedAgents

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents

/-- **The model of a directed dispersion variant**: the 1-hop view when the variant records
`communication = h-hop`. -/
noncomputable def assemble (axes : GraphAgentAxes) (goal : GraphAgentGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := DInstance
  Algo := DProgram
  goal alg w := (∃ t, DispersedAt (decide (axes.communication = .hHop)) alg w t) ∧
    ∃ B, MemBound (decide (axes.communication = .hHop)) alg w B
  Solves alg w := (∃ t, DispersedAt (decide (axes.communication = .hHop)) alg w t) ∧
    ∃ B, MemBound (decide (axes.communication = .hHop)) alg w B
  team w := w.team
  size w := w.n
  edges w := w.G.arcs
  degree w := w.G.maxOut
  diameter w := w.G.diameter
  agents _ := 0
  colours _ := 0
  bits alg w := dBits (decide (axes.communication = .hHop)) alg w
  time alg w := dTime (decide (axes.communication = .hHop)) alg w
  admits _ w := InstanceOk w
  timeBounded alg w := ∃ T, DTimeBound (decide (axes.communication = .hHop)) alg w T
  teamAt _ w := w.team

/-- The assumptions of the assembled directed model are exactly those obtained from the given axes and goal by `axesToAssumptions`; the statement holds by `rfl`, since `assemble` sets its `assumptions` field to that value. -/
theorem assemble_assumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes goal := rfl

end MobilityMatters.Assemble.DirectedAgents
