module

public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabelsCore

@[expose] public section

/-! The arbitrary-positive-label model composed from assumption meanings. Its instance predicate preserves the old conjunct order; the legacy builder is retained as an equality reference. Limit (L1): `composeArbitrary` has closed per-variant equalities with the legacy builder only; no general equality for every parts record and goal is proved. -/

namespace MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
noncomputable section


/-- The well-formed instances of the arbitrary-positive-label model: the conjuncts of
`Parts.instanceOk` in the same order, except that the label bound `labels i < team + labelBound` is
replaced by positivity `0 < labels i`, so labels are unbounded. The rest is the meaning guards of
the parts: count, ids, good count (between 1 and the team, equal to the team without faults),
initial placement, topology and its connectedness, undirectedness, team, graph size, node ids, and
the axes record's label space (`LabelSpaceOk`). Used by `composeArbitrary`,
`composeArbitraryRooted` (in `Rooted.lean`) and `DormantStart.lean`. -/
def Parts.arbitraryInstanceOk (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance) : Prop :=
  letI := w.hAdj
  X.count.ok w.team w.n ∧
    X.ids.admits w.labels ∧
    (∀ i, 0 < w.labels i) ∧
    (1 ≤ w.goodCount ∧ w.goodCount ≤ w.team ∧ (X.faults.isNone → w.goodCount = w.team)) ∧
    X.initial.ok w.start ∧
    X.topology.ok w ∧
    (X.topology.connected → w.H.Connected) ∧
    (X.direction.isUndirected → ∀ u v, w.H.Adj u v → w.H.Adj v u) ∧
    X.team.ok w.team w.n ∧
    X.graphSize.ok w ∧
    X.nodeIds.ok w ∧
    LabelSpaceOk axes.labelSpace w

/-- The **composed model with arbitrary positive labels**: `compose axes goal epochs X` with
admission restricted to instances whose team equals the algorithm's agent count and which satisfy
`Parts.arbitraryInstanceOk`, and with the label measures `labelSpace` (largest label), `minLabel`
(smallest label) and `startDistance` (largest distance between start nodes) of
`GraphAgentsArbitraryLabels`. Everything else is inherited from `compose`. -/
def composeArbitrary (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) : Model :=
  { compose axes goal epochs X with
    admits := fun alg w => w.team = alg.1.program.agents ∧ X.arbitraryInstanceOk axes w
    labelSpace := GraphAgentsArbitraryLabels.labelSpace
    minLabel := GraphAgentsArbitraryLabels.minLabel
    startDistance := GraphAgentsArbitraryLabels.startDistance }

end
end MobilityMatters.Assemble.GraphAgents.Compose
