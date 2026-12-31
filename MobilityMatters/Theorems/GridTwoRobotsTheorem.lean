module

public import MobilityMatters.Theorems.GridTwoRobotsStrip
public import MobilityMatters.Theorems.GridTwoRobotsFinal

@[expose] public section

/-!
# Theorem 1 of the two-robot grid impossibility, unconditionally

**Linkage to the survey (artifact audit, hub task 329).**  Class: a proof of a generated row.
`open_question_answered` states `Claims.exploration_luminous.open_grid_fsync_stop_exploration_luminous_0`
over the generated model `model_grid_fsync_stop = assemble` (record
`exploration-luminous/grid-fsync-stop/open/content-8c435d4577f0dd7bedda783a6ba979ab7df582ecb97dc8d0c2c9adac23235065`, "three or four robots?"), with the
value `3` (`agentComplexity_three_grid`).  It closes the chain `GridTwoRobotsSym`, `Phases`, `Iso`,
`Window`, `StripLine`, `StripDepth`, `StripNF`, `StripOrbit`, `Strip`, `Final` of this audit.
Reachable (root import).

Two robots, with any number of colours, FSYNC, `φ = 1`, no chirality, towers allowed, cannot
explore every grid of the survey's range and terminate (`twoRobotsFail`), so the number of
robots of the variant `grid-fsync-stop` of `exploration-luminous` is exactly 3
(`agentComplexity_three_grid`).

This is `GridTwoRobotsFinal.twoRobotsFail_of_strip` with the strip lemma
`GridTwoRobotsStrip.stripNS` (Lemmas 5 and 6 of `proof/grid-two-robots.md`).
-/

namespace MobilityMatters.Theorems.GridTwoRobotsTheorem

open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Survey.ExplorationLuminous.GridOpen

/-- **Two robots fail** (Theorem 1 of `proof/grid-two-robots.md`). -/
theorem twoRobotsFail : TwoRobotsFail :=
  GridTwoRobotsFinal.twoRobotsFail_of_strip GridTwoRobotsStrip.stripNS

/-- **The number of robots of `grid-fsync-stop` is 3.** -/
theorem agentComplexity_three_grid : MobilityMatters.Formalization.AgentComplexityIs assemble 3 :=
  GridTwoRobotsFinal.agentComplexity_three_of_strip GridTwoRobotsStrip.stripNS

/-- **The open question of `grid-fsync-stop`, answered: three robots** ("three or four?"),
over the generated model `model_grid_fsync_stop = assemble`.  The row is restated by hub task
245 to `AgentComplexityIs M 3 ∨ AgentComplexityIs M 4` (`OPEN_STATED` of `scripts/formalize.py`;
the earlier statement was `∃ c, AgentComplexityIs M c`); the proof covers both readings, so it
does not depend on the order of the regeneration. -/
theorem open_question_answered :
    Claims.exploration_luminous.open_grid_fsync_stop_exploration_luminous_0 assemble rfl := by
  first
    | exact Or.inl agentComplexity_three_grid
    | exact ⟨3, agentComplexity_three_grid⟩

end MobilityMatters.Theorems.GridTwoRobotsTheorem

#print axioms MobilityMatters.Theorems.GridTwoRobotsTheorem.twoRobotsFail
#print axioms MobilityMatters.Theorems.GridTwoRobotsTheorem.agentComplexity_three_grid
#print axioms MobilityMatters.Theorems.GridTwoRobotsTheorem.open_question_answered
