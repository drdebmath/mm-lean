module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Survey.ExplorationLuminous.Proofs.RingObliviousAsyncStop

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of `exploration-luminous`: Engine

Moved verbatim from `Survey/ExplorationLuminous/Proofs.lean` on 13 Nov 2026 (stage 3 of the
split of the graph-robot engine by assumption, `ownscratch/assumption-split-3/`), in the same
namespace, so every full name is unchanged; `Proofs.lean` imports this file.  This file holds
the facts about the **old graph-robot engine itself** (its generic models `graphModel`, `gridModel`, `torusModel`, the frozen execution of its `async` value, the admissibility of the two-node program read off the old axes).  They import the old engine, which is the reference of `Assemble/GraphRobots/SplitCheck*.lean`; nothing but the umbrella `Proofs.lean` imports this file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Problems
open MobilityMatters.Schedule

/-! ## §1. The repaired model

### The team of the robots is a measure of the algorithm -/

/-- **The measure `agents` of the model of the rings is the team of the algorithm**:
the number of robots a program uses is a measure of the algorithm, and no instance of
the family fixes it. -/
theorem model_ring_agents {axes : GraphRobotAxes} {kind : GoalKind}
    (alg : { alg : GraphRobotAlgorithm // alg.Admissible axes }) :
    (graphModel axes .explorationLuminous kind).agents alg = alg.1.program.robots := rfl

/-- **The measure `agents` of the model of the grids is the team of the algorithm**. -/
theorem model_grid_agents {axes : GraphRobotAxes} {kind : GoalKind}
    (alg : { alg : GridRobotAlgorithm // alg.Admissible axes }) :
    (gridModel axes .explorationLuminous kind).agents alg = alg.1.program.robots := rfl

/-- **The measure `agents` of the model of the tori is the team of the algorithm**. -/
theorem model_torus_agents {axes : GraphRobotAxes} {kind : GoalKind}
    (alg : { alg : TorusRobotAlgorithm // alg.Admissible axes }) :
    (torusModel axes .explorationLuminous kind).agents alg = alg.1.program.robots := rfl

/-! ### The frozen execution is not admitted any more -/

/-- **The frozen execution of a program is not admitted by the asynchronous semantics**:
the execution in which nobody is ever activated is not the trace of a fair asynchronous
execution, so it is not one of the executions of an asynchronous variant.

This is the theorem that withdraws the vacuous discharges of the previous version of this
file: the model of an asynchronous variant is no longer empty of "real" executions. -/
theorem frozen_not_admitted {c K : ℕ} (p : GraphRobotProgram c K) (n : ℕ) (hn : 2 ≤ n)
    (φ : ℕ) (hk : 1 ≤ p.robots) :
    ¬ Scheduler.holds .async
      (frozenExecution (alg := p.toAlgorithm n hn φ)
        (p.initialConfig n hn φ) (fun _ => fun _ => Frame.identity (RobotRing n))) := by
  letI : Nonempty (Fin p.robots) := ⟨⟨0, by omega⟩⟩
  exact Scheduler.frozen_not_admitted _ _ _

/-- **The algorithm of the two standing robots is admissible for the variant "Rings,
oblivious, ASYNC, terminating, φ = 1"**: it has one colour and one state, as the
*oblivious* value of the memory axis requires. -/
theorem twoNodeObliviousAlgorithm_admissible :
    twoNodeObliviousAlgorithm.Admissible axes_ring_oblivious_async_stop := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by decide, rfl⟩

end MobilityMatters.Survey.ExplorationLuminous.Proofs
