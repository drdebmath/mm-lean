module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-! Axis-independent label measures used by both the legacy arbitrary-label engine and the parts-based builder. Declaration names are preserved. -/

namespace MobilityMatters.Assemble.GraphAgentsArbitraryLabels

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents

/-- The largest label: the smallest upper endpoint `L` for the instance's labels. -/
def labelSpace (w : GraphAgentInstance) : ℕ := Finset.univ.sup w.labels

/-- The smallest label `λ` of the instance. -/
noncomputable def minLabel (w : GraphAgentInstance) : ℕ := sInf (Set.range w.labels)

/-- The initial distance `d`: the largest distance in the underlying graph between two start
nodes (for two agents, the distance between them). -/
noncomputable def startDistance (w : GraphAgentInstance) : ℕ :=
  Finset.univ.sup fun ij : Fin w.team × Fin w.team => w.H.dist (w.start ij.1) (w.start ij.2)

/-- Every label is bounded above by `L`. -/
theorem label_le_space (w : GraphAgentInstance) (i : Fin w.team) :
    w.labels i ≤ labelSpace w := by
  exact Finset.le_sup (Finset.mem_univ i)

/-- `λ` is no larger than either agent's label. -/
theorem minLabel_le (w : GraphAgentInstance) (i : Fin w.team) :
    minLabel w ≤ w.labels i :=
  Nat.sInf_le ⟨i, rfl⟩

/-- The minimum is attained by an agent, since every instance has a nonempty team. -/
theorem minLabel_attained (w : GraphAgentInstance) :
    ∃ i, w.labels i = minLabel w := by
  have h : (Set.range w.labels).Nonempty := ⟨_, ⟨⟨0, by have := w.hteam; omega⟩, rfl⟩⟩
  exact Nat.sInf_mem h


end MobilityMatters.Assemble.GraphAgentsArbitraryLabels
