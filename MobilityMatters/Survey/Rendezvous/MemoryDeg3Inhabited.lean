module

public import MobilityMatters.Assemble.GraphAgents.RendezvousMemory
public import MobilityMatters.Survey.Rendezvous.FeasibleStartsTrees

@[expose] public section

/-!
# `model_deg3` is inhabited (hub task #103, sanity fact)

`RendezvousMemory.model_deg3` (`model_anonymous_trees_simultaneous_feasible` on the instances of
degree bound at most 3) admits and is met by some algorithm on some instance, so the lower bound
`RendezvousMemory.lb0_memory` is not vacuous for want of instances.  Intended witness: the leaf
program on `FeasibleStarts.pathLeafCentre` (#880 W2: 3-node path, agents at a leaf and the centre,
`D = 2`), `FeasibleStartsTrees.trees_simultaneous_solves_pathLeafCentre` and
`FeasibleStartsTrees.not_perfectlySymmetrizable_pathLeafCentre`.

The proof unfolds the two `Model.excluding` layers (`Model.excluding_admits`,
`Model.excluding_solves`, both `Iff.rfl`): the base model's admission and meeting from
`trees_simultaneous_solves_pathLeafCentre`, the kept predicate `¬ PerfectlySymmetrizable` from
`not_perfectlySymmetrizable_pathLeafCentre`, and the degree bound `D = 2 ≤ 3`.

| source | Lean | status |
|---|---|---|
| `model_deg3` is inhabited | `model_deg3_inhabited` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.MemoryDeg3Inhabited

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents.RendezvousMemory

/-- **`model_deg3` is inhabited**: some algorithm is admitted and meets on some instance. -/
theorem model_deg3_inhabited :
    ∃ alg : model_deg3.Algo, ∃ w : model_deg3.World,
      model_deg3.admits alg w ∧ model_deg3.Solves alg w := by
  obtain ⟨alg, ha, hs⟩ := FeasibleStartsTrees.trees_simultaneous_solves_pathLeafCentre
  have hps := FeasibleStartsTrees.not_perfectlySymmetrizable_pathLeafCentre
  have hD : FeasibleStarts.pathLeafCentre.D ≤ 3 := show (2 : ℕ) ≤ 3 by decide
  exact ⟨alg, FeasibleStarts.pathLeafCentre, ⟨⟨ha, hps⟩, hD⟩, ⟨⟨hs, hps⟩, hD⟩⟩

end MobilityMatters.Survey.Rendezvous.MemoryDeg3Inhabited
