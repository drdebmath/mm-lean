module

public import MobilityMatters.Theorems.GridTwoRobotsFail
public import MobilityMatters.Survey.ExplorationLuminous.GridOpen

@[expose] public section

/-!
# Theorem 1 of the two-robot grid impossibility, in the survey's statement

**Linkage to the survey (artifact audit, hub task 329).**  Class: a supporting file of a row proof
(Theorem 1 conditional on the strip lemma `StripNS`); used by `GridTwoRobotsTheorem`, which
discharges `StripNS` and proves `open_grid_fsync_stop_exploration_luminous_0`.  Reachable (root
import).

`TwoRobotsFail` (`Survey/ExplorationLuminous/GridOpen.lean`), and so the agent complexity 3 of
`grid-fsync-stop`, follow from the strip lemma `StripNS` (Lemmas 5 and 6 of
`proof/grid-two-robots.md`) for every two-robot algorithm (`fails_of_strip`).
-/

namespace MobilityMatters.Theorems.GridTwoRobotsFinal

open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsFail
open MobilityMatters.Survey.ExplorationLuminous.GridOpen

/-- **`TwoRobotsFail` from the strip lemma.** -/
theorem twoRobotsFail_of_strip (h : ∀ alg : GridAlgo, alg.robots = 2 → StripNS alg) :
    TwoRobotsFail := by
  intro alg h2
  obtain ⟨N, hN, hf⟩ := fails_of_strip alg h2 (h alg h2)
  exact ⟨⟨(N, N), Or.inl ⟨by omega, hN⟩⟩, hf⟩

/-- **The number of robots of `grid-fsync-stop` is 3, from the strip lemma.** -/
theorem agentComplexity_three_of_strip (h : ∀ alg : GridAlgo, alg.robots = 2 → StripNS alg) :
    MobilityMatters.Formalization.AgentComplexityIs assemble 3 :=
  agentComplexity_three (twoRobotsFail_of_strip h)

end MobilityMatters.Theorems.GridTwoRobotsFinal

#print axioms MobilityMatters.Theorems.GridTwoRobotsFinal.twoRobotsFail_of_strip
#print axioms MobilityMatters.Theorems.GridTwoRobotsFinal.agentComplexity_three_of_strip
