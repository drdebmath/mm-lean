module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement
public import MobilityMatters.Assemble.Search.Assumptions.Goal

@[expose] public section

/-!
# Search in geometric domains: the assembler composed from the assumptions

The model of a variant of the families `evacuation`, `linear-search`, `patrolling` and
`chauffeuring`, **composed from the meanings of its own assumptions** (the split of the engine by
assumption, 13 Nov 2026, `ownscratch/assumption-split-search/inventory.md`).  A variant gives a
`Parts`: one meaning per axis the engine reads (communication, faults, speeds, algorithm, domain,
exits, robots, movement), the goal of its family, and the fault budget of the variant (a parameter
of the variant, not an assumption).  The assembler matches on no value of any axis; the axes record
and the goal record only name the variant (`assumptions := axesToAssumptions axes goal`).

The construction is in two steps, as for the matter engine: `Parts.readings` flattens the parts
into the `Readings` the model is built from (the well-formed instances, the admissible strategies,
the task, the task within the claimed bound, the measure), and `modelOf` builds the model from
readings.  The old engine's `assemble` and `assemblePatrol` (`Assemble/Search.lean`, kept as the
reference) are `modelOf` at the old engine's readings, and the readings of a variant's parts are
**definitionally** the old ones (`Assemble/Search/SplitCheck.lean`), so a composed model *is* the
old model (`rfl`), and the proof files that reach a model by unfolding it compile unchanged.

The conditions are stated in the old engine's order and nesting (`WellFormed`, `Admissible`,
`CommOkF`), the component of each conjunct being the meaning of the axis the old engine read
there.
-/

namespace MobilityMatters.Assemble.Search.Compose

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-! ## The parts and the readings -/

/-- The **parts** of a variant: the meaning of each assumption the engine reads, the goal of the
family, and the fault budget of the variant. -/
structure Parts where
  /-- the communication (`Assumptions/Model/Communication/<Value>.lean`) -/
  communication : Model.Communication.Meaning
  /-- the faults (`Assumptions/Model/Faults/<Value>.lean`) -/
  faults : Model.Faults.Meaning
  /-- the speeds (`Assumptions/Model/Speeds/<Value>.lean`) -/
  speeds : Model.Speeds.Meaning
  /-- the randomness of the algorithm (`Assumptions/Model/Algorithm/<Value>.lean`) -/
  algorithm : Model.Algorithm.Meaning
  /-- the domain (`Assumptions/Family/Domain/<Value>.lean`) -/
  domain : Family.Domain.Meaning
  /-- the number of exits (`Assumptions/Family/Exits/<Value>.lean`) -/
  exits : Family.Exits.Meaning
  /-- the size of the team (`Assumptions/Family/Robots/<Value>.lean`) -/
  robots : Family.Robots.Meaning
  /-- the direction of movement (`Assumptions/Family/Patrolling/Movement/<Value>.lean`) -/
  movement : Family.Patrolling.Movement.Meaning
  /-- the goal of the family (`Assumptions/Family/<Family>/Goal…`) -/
  goal : Goal.Meaning
  /-- the **fault budget** of the variant: the number of robots that may misbehave -/
  budget : ℕ

/-- The **readings** a model of the class is built from. -/
structure Readings where
  /-- the well-formed instances -/
  wellFormed : SearchInstance → Prop
  /-- the admissible strategies -/
  admissible : SearchStrategy → Prop
  /-- the task, without a bound -/
  task : SearchStrategy → SearchInstance → Prop
  /-- the task within the bound the strategy claims -/
  solves : SearchStrategy → SearchInstance → Prop
  /-- the measure the strategy claims -/
  measure : SearchStrategy → SearchInstance → ℝ

/-- An **instance is well formed** for the parts (the old `WellFormed`): the team, the exits, the
domain, the queen and the active robot are robots of the team, the adversary's choice of the
faulty robots fits the budget, the speeds fit the profile, the weight fits the goal. -/
def WellFormed (P : Parts) (w : SearchInstance) : Prop :=
  P.robots.ok w.k ∧ P.exits.ok P.domain.exitOn w ∧ P.domain.ok w ∧
    w.queen < w.k ∧ w.active < w.k ∧ w.faulty.card ≤ P.budget ∧
    P.speeds.profile (P.domain.speedRange P.goal.everyRobot) w.speeds ∧ P.goal.weightOk w

/-- The **communication condition** (the old `CommOkF`): the movements of a robot differ between
two instances the fault model compares only once news has reached it, through a channel of the
communication model, in the run that carries the news. -/
def CommOk (P : Parts) (alg : SearchStrategy) (w w' : SearchInstance) : Prop :=
  P.faults.shape w w' →
    ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ),
      alg.γ w r i s ≠ alg.γ w' r i s →
      ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
        P.faults.newsReaches P.communication.learns alg w w' r j i u s

/-- A **strategy is admissible** for the parts (the old `Admissible`, and `PatrolAdmissible` for
the goal of `patrolling`): the team, the start, the speeds, the domain, the communication, the
reports, the random choices, the nominal speeds. -/
def Admissible (P : Parts) (alg : SearchStrategy) : Prop :=
  P.robots.ok alg.k ∧
    (∀ (w : SearchInstance), WellFormed P w → P.goal.startOk alg w) ∧
    (∀ (w : SearchInstance), WellFormed P w → P.speeds.ok alg w) ∧
    (∀ (w : SearchInstance), WellFormed P w →
      ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k) (t : ℝ), 0 ≤ t → alg.γ w r i t ∈ w.domain) ∧
    (∀ (w w' : SearchInstance), WellFormed P w → WellFormed P w' → CommOk P alg w w') ∧
    (∀ (w : SearchInstance), WellFormed P w → P.faults.ok alg w) ∧
    P.algorithm.ignoresCoins alg ∧
    P.speeds.nominal alg

/-- The strategy with the deadline `d` in place of its claimed bound (the old `taskStrategy`). -/
noncomputable abbrev withDeadline (alg : SearchStrategy) (d : ℝ) : SearchStrategy :=
  { alg with T := d }

/-- The **readings of the parts**. -/
def Parts.readings (P : Parts) : Readings where
  wellFormed := WellFormed P
  admissible := Admissible P
  task alg w := P.movement.constrain P.domain.closedFence alg w (P.goal.task P.algorithm alg w)
  solves alg w := P.movement.constrain P.domain.closedFence alg w
    (P.goal.within P.algorithm (withDeadline alg (P.goal.deadline P.domain P.speeds alg w)) w)
  measure alg w := P.goal.measure P.domain P.speeds alg w

/-! ## The model -/

/-- The **model built from readings** (the fields of the old `assemble`): the world is the
well-formed instances, the algorithms the admissible strategies, the team the measure of the
algorithm, admitted on the instances of its own team; the time and the cost are the claimed
measure (its expectation over the strategy's distribution). -/
noncomputable def modelOf (asm : Assumptions) (R : Readings) : Model where
  assumptions := asm
  World := { w : SearchInstance // R.wellFormed w }
  Algo := { alg : SearchStrategy // R.admissible alg }
  goal alg w := alg.1.k = w.1.k ∧ R.task alg.1 w.1
  Solves alg w := R.solves alg.1 w.1
  team w := w.1.k
  size w := w.1.exits.card
  edges _ := 0
  degree _ := 2
  agents alg := alg.1.k
  colours _ := 0
  bits _ _ := 0
  time alg w := Nat.ceil (R.measure alg.1 w.1)
  cost alg w := alg.1.dist.expect fun _ => R.measure alg.1 w.1
  admits alg w := w.1.k = alg.1.k
  realParam p w := searchParam p w.1

/-- The **composed model** of a variant: the axes and the goal record name it (its assumptions),
the parts give its meaning. -/
noncomputable def assemble (axes : SearchAxes) (goal : SearchGoal) (P : Parts) : Model :=
  modelOf (axesToAssumptions axes goal) P.readings

/-- The composed model **carries the assumptions of the variant**. -/
theorem assemble_assumptions (axes : SearchAxes) (goal : SearchGoal) (P : Parts) :
    (assemble axes goal P).assumptions = axesToAssumptions axes goal := rfl

end MobilityMatters.Assemble.Search.Compose
