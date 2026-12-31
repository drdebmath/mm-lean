module

public import MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemoryCore
public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabels

@[expose] public section

/-!
# Unrestricted working registers for asynchronous labelled rendezvous (finding of hub task #6247)

NOT GENERATED. The labelled counterpart of `RendezvousAsyncMemory.compose` (hub task #2980): the model
`Compose.composeArbitrary` with its task replaced by `RendezvousAsyncMemory.task`, which does not
contain `Parts.RegBoundedOn`. Admitted instances (arbitrary distinct positive labels), algorithms, bits,
time and label measures are those of `Compose.composeArbitrary`.

**Why.** Under the register bound no algorithm solves every admitted instance of the variant `async`
(`Survey.Rendezvous.RowsAsync.no_solver`). The sources put no bound on the memory
([Czyzowicz2012Everywhere] p. 2: Turing machines).

`bits` is a quantitative reading only under `Parts.RegBoundedOn`, as in `RendezvousAsyncMemory`: a
numeric memory row of the variant needs a boundedness guard.

| fact | Lean | status |
|---|---|---|
| the model | `composeArbitrary` | DEFINED |
| same assumptions, admitted instances, bits, time | `composeArbitrary_assumptions`, `composeArbitrary_admits_iff`, `composeArbitrary_bits`, `composeArbitrary_time`, `composeArbitrary_timeBounded` | PROVED (`rfl`) |
| old success = new success and `RegBoundedOn` (goal not live) | `old_arbitrary_solves_iff` | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemory

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

noncomputable section

/-- The composed model with arbitrary distinct positive labels and **unrestricted registers**:
`Compose.composeArbitrary` with the task of `RendezvousAsyncMemory.compose`. -/
def composeArbitrary (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    Model :=
  { compose axes goal epochs X with
    admits := fun alg w => w.team = alg.1.program.agents ∧ X.arbitraryInstanceOk axes w
    labelSpace := GraphAgentsArbitraryLabels.labelSpace
    minLabel := GraphAgentsArbitraryLabels.minLabel
    startDistance := GraphAgentsArbitraryLabels.startDistance }

variable (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts)

/-- The assumptions are those of the axes and the goal. -/
theorem composeArbitrary_assumptions :
    (composeArbitrary axes goal epochs X).assumptions = axesToAssumptions axes goal := rfl

/-- The admitted instances are those of `Compose.composeArbitrary`. -/
theorem composeArbitrary_admits_iff (a : (composeArbitrary axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (composeArbitrary axes goal epochs X).admits a w ↔
      (Compose.composeArbitrary axes goal epochs X).admits a w := Iff.rfl

/-- The memory measure is that of `Compose.composeArbitrary`. -/
theorem composeArbitrary_bits (a : (composeArbitrary axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (composeArbitrary axes goal epochs X).bits a w =
      (Compose.composeArbitrary axes goal epochs X).bits a w := rfl

/-- The time measure is that of `Compose.composeArbitrary`. -/
theorem composeArbitrary_time (a : (composeArbitrary axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (composeArbitrary axes goal epochs X).time a w =
      (Compose.composeArbitrary axes goal epochs X).time a w := rfl

/-- The time is bounded exactly when it is bounded in `Compose.composeArbitrary`. -/
theorem composeArbitrary_timeBounded (a : (composeArbitrary axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (composeArbitrary axes goal epochs X).timeBounded a w ↔
      (Compose.composeArbitrary axes goal epochs X).timeBounded a w := Iff.rfl

/-- **Success under the register bound is success without it, and the bound** (goal not live). -/
theorem old_arbitrary_solves_iff (hLive : X.goal.live = false)
    (a : (Compose.composeArbitrary axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (Compose.composeArbitrary axes goal epochs X).Solves a w ↔
      (composeArbitrary axes goal epochs X).Solves a w ∧ X.RegBoundedOn axes w a.1.program :=
  old_solves_iff axes goal epochs X hLive a w

end

end MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemory
