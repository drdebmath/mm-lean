module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

namespace MobilityMatters.Assemble.GraphAgents

/-- The **configuration** of the agents of the assembler: the position, the
memory and the private state of each agent. -/
abbrev GraphAgentConf (w : GraphAgentInstance) (p : GraphAgentProgram) : Type :=
  Common.Configuration (graphAgentSystem w p) p.stateType

/-- The **round** of the engine on the configuration `c`: every agent acts, and
the environment is the trivial one (the whiteboards are empty). -/
noncomputable def graphAgentRound (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : GraphAgentConf w p) : GraphAgentConf w p :=
  Common.step (graphAgentSystem w p) (p.toAlgorithm w) Set.univ
    ⟨fun _ => 0, ()⟩ c

/-- The **run** of the program `p` on the instance `w`, with the fully synchronous
schedule and the trivial environment. -/
noncomputable def graphAgentRun (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c₀ : GraphAgentConf w p) : ℕ → GraphAgentConf w p
  | 0 => c₀
  | t + 1 => graphAgentRound w p (graphAgentRun w p c₀ t)

/-- The **fully synchronous execution** of the program `p` on the instance `w`,
from the configuration `c₀`.  It is an admissible execution of the axes: the
schedule is fully synchronous, and the whiteboards are empty. -/
noncomputable def graphAgentExecution (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c₀ : GraphAgentConf w p) :
    Common.Execution (graphAgentSystem w p) (p.toAlgorithm w) where
  conf := graphAgentRun w p c₀
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, ()⟩
  step_eq := by intro t; rfl


end MobilityMatters.Assemble.GraphAgents
