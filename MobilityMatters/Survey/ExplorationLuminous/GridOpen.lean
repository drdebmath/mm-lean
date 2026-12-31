module

public import MobilityMatters.Theorems.GridTwoRobotsGlobal
public import MobilityMatters.Assemble.LuminousGrid.GridFsyncStop

@[expose] public section

set_option linter.unusedVariables false

/-!
# The open question of `grid-fsync-stop`: the number of robots

The survey's open question of the variant "Grids, FSYNC, terminating, no chirality, `φ = 1`"
asks for the number of robots: `∃ c, AgentComplexityIs M c`.  It is stated over the model of
Nagahama, Ooshita and Inoue (`Assemble/LuminousGrid.lean`, `assemble`).

* **Upper half**: three robots suffice (`threeAlgo_solves`, or with two colours
  `twoAlgo_solves`).
* **One robot fails** (`one_robot_fails`, `Theorems/GridTwoRobotsGlobal.lean`), so every
  algorithm that solves every instance has at least two robots (`two_le_agents`).
* **What is proved**:
  * `agentComplexity_bounds`: the number `c`, if it exists, is 2 or 3.
  * `open_question`: the earlier statement of the row (`∃ c`, before its restatement 'three or
    four' by hub task 245, answered in `GridTwoRobotsTheorem`).  It asks only that the number
    *exists*, so it holds by a case split: either some two-robot algorithm solves every grid of
    the range (then `c = 2`), or none does (then `c = 3`).
  * `agentComplexity_three_iff`: `c = 3` holds exactly when two robots fail
    (`TwoRobotsFail`).
* **What is open**: Theorem 1 of `proof/grid-two-robots.md` §4.1 (two robots with any number of
  colours fail on every large grid) is not formalised in full.  Lemmas 2 and 3 are in
  `Theorems/GridTwoRobotsGlobal.lean`, Lemma 4 (the centre) in
  `Theorems/GridTwoRobotsCentre.lean`; Lemmas 5 and 6 (the strips) and the counting remain.  `TwoRobotsFail` is the precise
  statement that remains, and `agentComplexity_three` derives `c = 3` from it.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridOpen

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal

/-- The instance `2 × 3` of the survey's range. -/
def w23 : GridWorld := ⟨(2, 3), Or.inl ⟨le_refl _, le_refl _⟩⟩

/-- An algorithm that solves every instance has at least two robots. -/
theorem two_le_agents (alg : GridAlgo) (h : ∀ w : assemble.World, assemble.admits alg w →
    assemble.Solves alg w) : 2 ≤ alg.robots :=
  two_le_robots alg (h w23 trivial)

/-- **The statement that remains**: Theorem 1 of the report, for the instances of the range —
every two-robot algorithm fails on some grid of the survey's range. -/
def TwoRobotsFail : Prop :=
  ∀ alg : GridAlgo, alg.robots = 2 → ∃ w : GridWorld, ¬ SolvesGrid alg w.1.1 w.1.2

/-- Three robots suffice. -/
theorem three_solves : ∀ w : assemble.World, assemble.admits threeAlgo w →
    assemble.Solves threeAlgo w :=
  fun w _ => threeAlgo_solves w.1.1 w.1.2 w.2

/-- **The number of robots is 3 if two robots fail.** -/
theorem agentComplexity_three (h : TwoRobotsFail) : AgentComplexityIs assemble 3 := by
  refine ⟨⟨threeAlgo, le_refl 3, ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, three_solves⟩, fun alg halg => ?_⟩
  have h2 := two_le_agents alg halg
  show 3 ≤ alg.robots
  by_contra hlt
  obtain ⟨w, hw⟩ := h alg (by omega)
  exact hw (halg w trivial)

/-- **The number of robots is 3 exactly when two robots fail.** -/
theorem agentComplexity_three_iff : AgentComplexityIs assemble 3 ↔ TwoRobotsFail := by
  refine ⟨fun h alg h2 => ?_, agentComplexity_three⟩
  by_contra hno
  push Not at hno
  have := h.2 alg (fun w _ => hno w)
  show False
  have : 3 ≤ alg.robots := this
  omega

/-- **The number of robots, if it exists, is 2 or 3.** -/
theorem agentComplexity_bounds (c : ℕ) (h : AgentComplexityIs assemble c) : 2 ≤ c ∧ c ≤ 3 := by
  obtain ⟨⟨alg, hc, -, hs⟩, hlow⟩ := h
  exact ⟨(two_le_agents alg hs).trans hc, hlow threeAlgo three_solves⟩

/-- **The earlier statement of the open question of `grid-fsync-stop`**, written out (the row
was restated to `AgentComplexityIs M 3 ∨ AgentComplexityIs M 4` by hub task 245 and is answered
in `GridTwoRobotsTheorem.open_question_answered`): the number of robots exists.  It is 2 if
some two-robot algorithm explores every grid of the range, and 3 otherwise; which of the two
holds is Theorem 1 (`TwoRobotsFail`). -/
theorem open_question : ∃ c, AgentComplexityIs assemble c := by
  by_cases h : TwoRobotsFail
  · exact ⟨3, agentComplexity_three h⟩
  · refine ⟨2, ?_, fun alg halg => two_le_agents alg halg⟩
    unfold TwoRobotsFail at h
    push Not at h
    obtain ⟨alg, h2, hs⟩ := h
    exact ⟨alg, by show alg.robots ≤ 2; omega, ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, fun w _ => hs w⟩

/-- **[Bramas2023Chirality], `grid-fsync-stop`: at least two robots — PROVED over the generated
model** (previously only vacuously): an algorithm of one robot does not explore the `2 × 3` grid
and terminate (`one_robot_fails`). -/
theorem lb_Bramas2023Chirality_grid_fsync_stop_0 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_0 assemble rfl := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have h1 : alg.robots ≤ 1 := ha w23
  have := two_le_agents alg (fun w hw => hall w hw trivial)
  omega

/-- **Not vacuous**: three robots meet the goal on every instance of the range, so on the
`2 × 3` grid in particular. -/
theorem lb_Bramas2023Chirality_grid_fsync_stop_0_met :
    MobilityMatters.Formalization.QuestionOn.Met assemble (fun _ => True) :=
  ⟨threeAlgo, w23, trivial, trivial, three_solves w23 trivial⟩

end MobilityMatters.Survey.ExplorationLuminous.GridOpen

#print axioms MobilityMatters.Survey.ExplorationLuminous.GridOpen.open_question
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridOpen.agentComplexity_three_iff
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridOpen.agentComplexity_bounds
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridOpen.lb_Bramas2023Chirality_grid_fsync_stop_0
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridOpen.lb_Bramas2023Chirality_grid_fsync_stop_0_met
