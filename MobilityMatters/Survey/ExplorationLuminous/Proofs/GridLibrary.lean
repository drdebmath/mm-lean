module

public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStop
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStopChirality
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStopPhi2
public import MobilityMatters.Theorems.GridThreeRobotsTwoColours
public import MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange
public import MobilityMatters.Theorems.GridTwoRobots

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of `exploration-luminous`: GridLibrary

Moved verbatim from `Survey/ExplorationLuminous/Proofs.lean` on 13 Nov 2026 (stage 3 of the
split of the graph-robot engine by assumption, `ownscratch/assumption-split-3/`), in the same
namespace, so every full name is unchanged; `Proofs.lean` imports this file.  This file holds
the grid rows of the variants `grid-fsync-stop`, `grid-fsync-stop-chirality` and `grid-fsync-stop-phi2`, in the model of the library (no generated model, no engine).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Proofs

open MobilityMatters.Formalization

/-! ## §5. The content of the library, in the models of the library

### §5.1 The grid: three robots with two colours explore a grid terminally -/

/-- **The model of the luminous family for the variant "Grids, FSYNC, terminating, no
chirality, φ = 1", in the model of the library**: the grids of the range of the machine
check of `MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange`, and the algorithm of
`MobilityMatters.Theorems.GridThreeRobotsTwoColours` -- three robots with two colours,
starting from the fixed configuration at a corner.

The assumptions are the survey's, for this variant.  The measures are the survey's: a team of
three robots, two colours, no memory and no bound on the time.

**The deviations from the generated model.**  The generated model of this variant is
`MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_fsync_stop`; its instances are
*all* the grids of `a × b` nodes with `a, b ≥ 1`, and its algorithms are the programs of the
assembler.  The model above has the grids of the range of the machine check, and the one
algorithm of the library.  The reason is that the theorem of the library
(`explores_and_terminates_range`) is proved for that range only: the phase argument of the
report `proof/grid-two-robots.md`, §4.2, which extends it to every grid, is **not**
formalised. -/
def gridLibraryModel : Model where
  assumptions := Claims.exploration_luminous.assumptions_grid_fsync_stop
  World := { mn : ℕ × ℕ //
    4 ≤ mn.1 ∧ mn.1 ≤ MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange.maxRows ∧
      3 ≤ mn.2 ∧ mn.2 ≤ MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange.maxCols }
  Algo := Unit
  goal _ w := MobilityMatters.Theorems.GridThreeRobotsTwoColours.ThreeRobotsTwoColoursExplore
    w.1.1 w.1.2
  Solves _ w := MobilityMatters.Theorems.GridThreeRobotsTwoColours.ThreeRobotsTwoColoursExplore
    w.1.1 w.1.2
  team _ := 3
  size w := w.1.1 * w.1.2
  edges _ := 0
  degree _ := 4
  agents _ := 3
  colours _ := 2
  bits _ _ := 0
  time _ _ := 0

/-- **The assumptions of the model `gridLibraryModel`**: the survey's, for the variant
"Grids, FSYNC, terminating, no chirality, φ = 1". -/
theorem gridLibraryModel_assumptions :
    gridLibraryModel.assumptions =
      Claims.exploration_luminous.assumptions_grid_fsync_stop := rfl

/-- **The team of the algorithm of the model `gridLibraryModel` is three robots, and it has
two colours**: the team and the colours of the result of [Nagahama2022Grid]. -/
theorem gridLibraryModel_measures :
    (∀ alg : gridLibraryModel.Algo, gridLibraryModel.agents alg = 3) ∧
      (∀ alg : gridLibraryModel.Algo, gridLibraryModel.colours alg = 2) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **The survey's result [Nagahama2022Grid] for the variant "Grids, FSYNC, terminating, no
chirality, φ = 1"** (four agents, three colours): **proved**, in the model `gridLibraryModel`.

The algorithm of the library has three robots and two colours, so it meets the bounds of the
claim (at most four agents and at most three colours), and it explores every grid of the
range and terminates (`explores_and_terminates_range`). -/
theorem obligation_Nagahama2022Grid_grid_fsync_stop_0 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_0
      gridLibraryModel rfl := by
  refine ⟨(), ?_, ?_, trivial, trivial, ⟨⟨(4, 3), by decide⟩, trivial⟩, ?_⟩
  · intro w
    simp [gridLibraryModel]
  · intro w
    simp [gridLibraryModel]
  · intro w _
    exact MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange.explores_and_terminates_range
      w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

/-- **The survey's result [Nagahama2022Grid] for the variant "Grids, FSYNC, terminating, no
chirality, φ = 1"** (five agents, two colours): **proved**, in the model `gridLibraryModel`.

The algorithm of the library has three robots and two colours, so it meets the bounds of the
claim (at most five agents and at most two colours). -/
theorem obligation_Nagahama2022Grid_grid_fsync_stop_1 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_1
      gridLibraryModel rfl := by
  refine ⟨(), ?_, ?_, trivial, trivial, ⟨⟨(4, 3), by decide⟩, trivial⟩, ?_⟩
  · intro w
    simp [gridLibraryModel]
  · intro w
    simp [gridLibraryModel]
  · intro w _
    exact MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange.explores_and_terminates_range
      w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

/-- **The survey's lower bound on the number of agents, for the variant "Grids, FSYNC,
terminating, no chirality, φ = 1"** ([Bramas2023Chirality]: at least two): **proved
vacuously**, in the model `gridLibraryModel`.

The discharge is vacuous, and the theorem is named `_vacuous` for that reason: the model has
the one algorithm of the library, which has three robots, so the case of a smaller team is
empty in it.  The *content* of the bound -- that two robots do not suffice -- is the theorem
of the library `MobilityMatters.Theorems.GridTwoRobots`, whose ingredients are recorded
below. -/
theorem obligation_lb_Bramas2023Chirality_grid_fsync_stop_0_vacuous :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_0
      gridLibraryModel rfl := by
  -- the obligation is the uniform `QuestionOn` since the audit of 24 Oct: the one algorithm of
  -- the model has three robots, so it is not within the bound "at most one robot"
  rintro ⟨alg, ha, -, -, -, ⟨w, -, -⟩, -⟩
  have hlt := ha w
  simp [gridLibraryModel] at hlt

/-- **The survey's open question for the variant "Grids, FSYNC, terminating, no chirality,
φ = 1"** (*how many robots are needed: three or four?*): **proved**, in the model
`gridLibraryModel`: the agent complexity of the model is three.

The upper half is the algorithm of the library (three robots, two colours), which explores
every grid of the range and terminates; the lower half is vacuous in this model, which has
the one algorithm of the library.  The content that the model does not host -- that *two*
robots do not suffice -- is the theorem of the library
`MobilityMatters.Theorems.GridTwoRobots`, whose ingredients are recorded below. -/
theorem open_grid_fsync_stop_exploration_luminous_0 :
    Claims.exploration_luminous.open_grid_fsync_stop_exploration_luminous_0
      gridLibraryModel rfl := by
  -- The row reads `AgentComplexityIs M 3 ∨ AgentComplexityIs M 4` since hub task 245
  -- (earlier `∃ c, AgentComplexityIs M c`); both readings reduce to the agent complexity 3.
  first
    | refine Or.inl ?_
    | refine ⟨3, ?_⟩
  constructor
  · refine ⟨(), ?_, ⟨⟨(4, 3), by decide⟩, trivial⟩, ?_⟩
    · simp [gridLibraryModel]
    · intro w _
      exact MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange.explores_and_terminates_range
        w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  · intro alg _
    simp [gridLibraryModel]

/-- **The model of the library for the variant "Grids, FSYNC, terminating, chirality,
φ = 1"** (24 Oct 2026): the model `gridLibraryModel`, with the assumptions of the variant.

The adversary of this variant is the *weaker* one (the robots agree on the chirality, so the
frames the adversary may use are the rotations only), and the robots of the variant are the
robots of the library.  The theorem of the library is about the adversary that may use every
symmetry of the square (no chirality), and a fortiori about the adversary that may use only
the rotations.  **The transfer is by inclusion of the adversary's choices, and it is not
formalised**: the goal of the library, `ThreeRobotsTwoColoursExplore`, is a statement about
the canonical run of the algorithm, not a quantification over the adversary's frames. -/
def gridLibraryModelChirality : Model :=
  { gridLibraryModel with
    assumptions := Claims.exploration_luminous.assumptions_grid_fsync_stop_chirality }

/-- **The model of the library for the variant "Grids, FSYNC, terminating, no chirality,
φ = 2"** (24 Oct 2026): the model `gridLibraryModel`, with the assumptions of the variant.

A robot with `φ = 2` sees at least what a robot with `φ = 1` sees, so the algorithm of the
library is an algorithm of the variant (it ignores the nodes at distance two), and its
executions are the same.  **The transfer is by inclusion of the views, and it is not
formalised** (see `gridLibraryModelChirality`). -/
def gridLibraryModelPhi2 : Model :=
  { gridLibraryModel with
    assumptions := Claims.exploration_luminous.assumptions_grid_fsync_stop_phi2 }

/-- **The survey's result [Nagahama2022Grid] for the variant "Grids, FSYNC, terminating,
chirality, φ = 1"** (three agents, two colours; Section 4.2.7): **proved**, in the model
`gridLibraryModelChirality`, by the algorithm of the library (three robots, two colours),
which explores every grid of the range and terminates.  Status: `PROVED (in the model of the
library; transfer from the adversary without chirality by inclusion, not formalised)`. -/
theorem obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1
      gridLibraryModelChirality rfl := by
  refine ⟨(), ?_, ?_, trivial, trivial, ⟨⟨(4, 3), by decide⟩, trivial⟩, ?_⟩
  · intro w
    simp [gridLibraryModelChirality, gridLibraryModel]
  · intro w
    simp [gridLibraryModelChirality, gridLibraryModel]
  · intro w _
    exact MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange.explores_and_terminates_range
      w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

/-- **The survey's result [Nagahama2022Grid] for the variant "Grids, FSYNC, terminating, no
chirality, φ = 2"** (three agents, two colours; Section 4.2.2): **proved**, in the model
`gridLibraryModelPhi2`, by the algorithm of the library.  Status: `PROVED (in the model of
the library; transfer from φ = 1 by inclusion of the views, not formalised)`. -/
theorem obligation_Nagahama2022Grid_grid_fsync_stop_phi2_0 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_phi2_0
      gridLibraryModelPhi2 rfl := by
  refine ⟨(), ?_, ?_, trivial, trivial, ⟨⟨(4, 3), by decide⟩, trivial⟩, ?_⟩
  · intro w
    simp [gridLibraryModelPhi2, gridLibraryModel]
  · intro w
    simp [gridLibraryModelPhi2, gridLibraryModel]
  · intro w _
    exact MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange.explores_and_terminates_range
      w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

/-- **The ingredient of the impossibility of two robots on a grid**: the directions that
the view of a robot forces are the expected ones -- the machine check of the 39 shapes that
occur, of `MobilityMatters.Theorems.GridTwoRobots`.

This is the *Lemma 1* of the report `proof/grid-two-robots.md`, §4.1: with two robots, the
scheduler decides every move of a robot that stands alone, and the trap of the report keeps
the two robots inside a `2 × 2` block. -/
theorem grid_two_robots_ingredient :
    ∀ sh : MobilityMatters.Theorems.GridThreeRobotsTwoColours.Dir →
      MobilityMatters.Theorems.GridTwoRobots.Shape,
      (MobilityMatters.Theorems.GridTwoRobots.nOthers sh ≤ 1 ∧
        MobilityMatters.Theorems.GridTwoRobots.nWalls sh ≤ 2) →
      MobilityMatters.Theorems.GridTwoRobots.forcedDirs sh =
        MobilityMatters.Theorems.GridTwoRobots.expectedForced sh :=
  MobilityMatters.Theorems.GridTwoRobots.forcedDirs_check

end MobilityMatters.Survey.ExplorationLuminous.Proofs
