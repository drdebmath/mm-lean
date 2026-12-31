module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Exclusive
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRobot
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRound
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Strong
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Weak
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Arbitrary
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.Common
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Both
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Both
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.ExclusivePerpetual
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Terminating
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.FCom
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.FSta
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Oblivious
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView
public import MobilityMatters.Assemble.ObliviousGridFull
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo
public import MobilityMatters.Assemble.GridEgo
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.FSync
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.SSync
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Sequential
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi2
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi3
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.StrongByzantine
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.WeakByzantine
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Ring
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Triangular

@[expose] public section

/-!
# The split of the graph-robot engine by assumption: the checks

Nothing imports this file but the root (13 Nov 2026, `ownscratch/assumption-split/design.md`).  It
says that the split changes how the models are written and not what they mean:

* **every value file means what the old engine meant at that value**: the meaning of the value is
  the old engine's reading of the enumerated value, packaged as a meaning (`schedulerOf`,
  `memoryOf`, …): by `rfl` for the values whose file states the old engine's form (scheduler,
  visibility, start, multiplicity, goal), and by extensionality for the 14 values whose file states
  the plain reading since 13 Nov 2026 (memory, chirality, exclusivity, faults, frame consistency)
  (section *values*);
* **every topology assembler is the old engine on that topology**: `assemble axes goal` is the
  topology's `assemble` of the parts read from the axes by the old engine (`ringParts axes …`),
  for every axes on that topology (section *topologies*);
* **every converted variant's model is the old engine's model**: `model_<v> =
  Assemble.GraphRobots.assemble axes_<v> goal_<v>`, in the generated file
  `Assemble/GraphRobots/SplitCheckVariants.lean` (by rewriting the variant's parts with the value
  theorems, then the topology theorem; `rfl` until stage 2);
* **the engine lemmas the proofs were restated with are the old ones** (section *stage 2*:
  the composed system and start configuration, `AdmitsFSync`), and the models
  `Survey/ObliviousExploration/Bridge.lean` builds are the old engine's
  (`SplitCheckProofs.lean`).
-/

namespace MobilityMatters.Assemble.GraphRobots.SplitCheck

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.Assumptions

/-! ## The old engine's readings, packaged as meanings -/

/-- The old engine's reading of a scheduler. -/
def schedulerOf (s : Scheduler) : Family.Scheduler.Meaning := ⟨fun e => s.holdsRun e⟩

/-- The old engine's reading of a memory (`<Topo>Algorithm.Admissible`). -/
def memoryOf (m : LightAccess) : Family.Memory.Meaning :=
  ⟨fun c s => (m = .none → c = 1 ∧ s = 1) ∧ (m = .both → 1 ≤ c) ∧ s = 1⟩

/-- The old engine's reading of a visibility. -/
def visibilityOf (v : Visibility) : Family.Visibility.Meaning := ⟨v.range⟩

/-- The old engine's reading of a chirality (the guard of the first conjunct of `<topo>Env`). -/
def chiralityOf (c : Graphs.Chirality) : Family.Chirality.Meaning := ⟨c = .common⟩

/-- The old engine's reading of an exclusivity. -/
def exclusivityOf (x : Graphs.Exclusivity) : Engine.Exclusivity.Meaning :=
  ⟨fun {ι} {_} {_} {_} e => x = .exclusive →
    ∀ (t : ℕ) (i j : ι), i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1⟩

/-- The old engine's reading of the faults (four conjuncts of `<topo>Env`). -/
def faultsOf (x : Faults) : Model.Faults.Meaning where
  noFaults e := x = .none → NoFaults e
  crash f {_} {_} {_} {_} e := x = .crash → CrashFaults f e
  weak f {_} {_} {_} {_} e := x = .weakByzantine → Byzantine f e
  strong f {_} {_} {_} {_} e := x = .strongByzantine → Byzantine f e

/-- The starts the papers' view allows (`ObliviousRingProgram.StartOk`), read off a policy. -/
def startAllows {k : ℕ} {V : Type} (s : StartPolicy) (program pos : Fin k → V) : Prop :=
  match s with
  | .designated => pos = program
  | .towerFree => Function.Injective pos
  | .arbitrary => True

/-- Whether the old engine starts the robots with their designated lights (`GridEgo`'s
`EgoProgram.startConfig`: the value `designated`). -/
def startLightsOf (s : StartPolicy) : Bool :=
  match s with
  | .designated => true
  | _ => false

/-- The old engine's reading of a start policy. -/
def startOf (s : StartPolicy) : Engine.Start.Meaning :=
  ⟨fun pos => s.ok pos, fun a b => s.pick a b, fun a b => startAllows s a b, startLightsOf s⟩

/-- The old engine's reading of a multiplicity detection. -/
def multiplicityOf (d : Multiplicity) : Engine.Multiplicity.Meaning := ⟨multiplicityReading d⟩

/-- The old engine's reading of a frame consistency. -/
def frameConsistencyOf (x : FrameConsistency) : Engine.FrameConsistency.Meaning :=
  ⟨x = .perRobot⟩

/-- The old engine's reading of the goal of a family (`graphGoal`, `triGoal`,
`obliviousRingGoal`), with the crash budget as a parameter. -/
def goalOf (family : GraphRobotFamily) (kind : GoalKind) : Family.Goal.Meaning where
  run f {_} {_} {_} {_} e :=
    match family with
    | .explorationLuminous =>
      match kind with
      | .terminating => Survey.ObliviousExploration.TerminatingGoal e.conf
      | .perpetual =>
        ∀ d : CrashData e, AtMostFaulty f d.crashed →
          Survey.ExplorationLuminous.PerpetualGoalWithCrashes e.conf
            (fun t r => r ∉ d.crashed ∨ d.crashAt r > t)
      | .both =>
        Problems.BothGoals (Survey.ObliviousExploration.TerminatingGoal e.conf)
          (Survey.ExplorationLuminous.PerpetualGoal e.conf)
      | .exclusivePerpetual => False
    | .obliviousExploration =>
      match kind with
      | .terminating => Survey.ObliviousExploration.TerminatingGoal e.conf
      | .exclusivePerpetual =>
        Survey.ObliviousExploration.ExclusivePerpetualGoal e.conf (runExclusive e)
      | .both => Survey.ObliviousExploration.BothGoal e.conf (runExclusive e)
      | .perpetual => False
    | .ringDeployment => False

/-! ## Values: each value file means what the old engine meant at that value -/

theorem scheduler_async : Family.Scheduler.Async.meaning = schedulerOf .async := rfl
theorem scheduler_ssync : Family.Scheduler.SSync.meaning = schedulerOf .ssync := rfl
theorem scheduler_fsync : Family.Scheduler.FSync.meaning = schedulerOf .fsync := rfl
theorem scheduler_sequential :
    Family.Scheduler.Sequential.meaning = schedulerOf .sequential := rfl
theorem memory_oblivious :
    Family.Memory.Oblivious.meaning = memoryOf .none := by
  unfold Family.Memory.Oblivious.meaning memoryOf; congr 1; funext; simp
theorem memory_fsta :
    Family.Memory.FSta.meaning = memoryOf .own := by
  unfold Family.Memory.FSta.meaning memoryOf; congr 1; funext; simp
theorem memory_fcom :
    Family.Memory.FCom.meaning = memoryOf .others := by
  unfold Family.Memory.FCom.meaning memoryOf; congr 1; funext; simp
theorem memory_lights :
    Family.Memory.Lights.meaning = memoryOf .both := by
  unfold Family.Memory.Lights.meaning memoryOf; congr 1; funext; simp
theorem visibility_phi1 : Family.Visibility.Phi1.meaning = visibilityOf .phi1 := rfl
theorem visibility_phi2 : Family.Visibility.Phi2.meaning = visibilityOf .phi2 := rfl
theorem visibility_phi3 : Family.Visibility.Phi3.meaning = visibilityOf .phi3 := rfl
theorem chirality_none :
    Family.Chirality.None.meaning = chiralityOf .none := by
  unfold Family.Chirality.None.meaning chiralityOf; simp
theorem chirality_common :
    Family.Chirality.Common.meaning = chiralityOf .common := by
  unfold Family.Chirality.Common.meaning chiralityOf; simp
theorem exclusivity_towers :
    Engine.Exclusivity.Towers.meaning = exclusivityOf .towers := by
  unfold Engine.Exclusivity.Towers.meaning exclusivityOf; congr 1; funext; simp
theorem exclusivity_exclusive :
    Engine.Exclusivity.Exclusive.meaning = exclusivityOf .exclusive := by
  unfold Engine.Exclusivity.Exclusive.meaning exclusivityOf; congr 1; funext; simp
theorem faults_none :
    Model.Faults.None.meaning = faultsOf .none := by
  unfold Model.Faults.None.meaning faultsOf; congr 1 <;> (funext; simp)
theorem faults_crash :
    Model.Faults.Crash.meaning = faultsOf .crash := by
  unfold Model.Faults.Crash.meaning faultsOf; congr 1 <;> (funext; simp)
theorem faults_weakByzantine :
    Model.Faults.WeakByzantine.meaning = faultsOf .weakByzantine := by
  unfold Model.Faults.WeakByzantine.meaning faultsOf; congr 1 <;> (funext; simp)
theorem faults_strongByzantine :
    Model.Faults.StrongByzantine.meaning = faultsOf .strongByzantine := by
  unfold Model.Faults.StrongByzantine.meaning faultsOf; congr 1 <;> (funext; simp)
theorem start_designated : Engine.Start.Designated.meaning = startOf .designated := rfl
theorem start_towerFree : Engine.Start.TowerFree.meaning = startOf .towerFree := rfl
theorem start_arbitrary : Engine.Start.Arbitrary.meaning = startOf .arbitrary := rfl
theorem multiplicity_none : Engine.Multiplicity.None.meaning = multiplicityOf .none := rfl
theorem multiplicity_weak : Engine.Multiplicity.Weak.meaning = multiplicityOf .weak := rfl
theorem multiplicity_strong : Engine.Multiplicity.Strong.meaning = multiplicityOf .strong := rfl
theorem frameConsistency_perRound :
    Engine.FrameConsistency.PerRound.meaning = frameConsistencyOf .perRound := by
  unfold Engine.FrameConsistency.PerRound.meaning frameConsistencyOf; simp
theorem frameConsistency_perRobot :
    Engine.FrameConsistency.PerRobot.meaning = frameConsistencyOf .perRobot := by
  unfold Engine.FrameConsistency.PerRobot.meaning frameConsistencyOf; simp
theorem goal_el_terminating :
    Family.Goal.ExplorationLuminous.Terminating.meaning = goalOf .explorationLuminous .terminating :=
  rfl
theorem goal_el_perpetual :
    Family.Goal.ExplorationLuminous.Perpetual.meaning = goalOf .explorationLuminous .perpetual :=
  rfl
theorem goal_el_both :
    Family.Goal.ExplorationLuminous.Both.meaning = goalOf .explorationLuminous .both := rfl
theorem goal_oe_terminating :
    Family.Goal.ObliviousExploration.Terminating.meaning =
      goalOf .obliviousExploration .terminating := rfl
theorem goal_oe_exclusivePerpetual :
    Family.Goal.ObliviousExploration.ExclusivePerpetual.meaning =
      goalOf .obliviousExploration .exclusivePerpetual := rfl
theorem goal_oe_both :
    Family.Goal.ObliviousExploration.Both.meaning = goalOf .obliviousExploration .both := rfl

/-! ## Topologies: each topology assembler is the old engine on that topology -/

/-- The parts the old engine reads off the axes on a ring. -/
def ringParts (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    Model.Topology.Ring.Parts where
  scheduler := schedulerOf axes.scheduler
  memory := memoryOf axes.memory
  visibility := visibilityOf axes.visibility
  chirality := chiralityOf axes.chirality
  exclusivity := exclusivityOf axes.exclusivity
  faults := faultsOf axes.faults
  crashes := axes.crashes
  start := startOf axes.start
  goal := goalOf family kind

/-- **On a ring of `exploration-luminous`, the old engine is the composed assembler** of the parts
it reads off the axes, for every axes. -/
theorem assemble_eq_ring (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (hf : goal.family = .explorationLuminous) (ht : axes.topology = .ring) :
    assemble axes goal =
      Model.Topology.Ring.assemble axes goal (ringParts axes goal.family goal.goal) := by
  obtain ⟨family, kind, measure⟩ := goal
  cases hf
  cases axes
  simp only at ht
  subst ht
  cases kind <;> rfl

/-- The parts the old engine reads off the axes on the triangular grid. -/
def triParts (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    Model.Topology.Triangular.Parts where
  scheduler := schedulerOf axes.scheduler
  memory := memoryOf axes.memory
  visibility := visibilityOf axes.visibility
  chirality := chiralityOf axes.chirality
  exclusivity := exclusivityOf axes.exclusivity
  faults := faultsOf axes.faults
  crashes := axes.crashes
  start := startOf axes.start
  frameConsistency := frameConsistencyOf axes.frameConsistency
  goal := goalOf family kind

/-- **On the triangular grid, the old engine is the composed assembler**, for every axes. -/
theorem assemble_eq_triangular (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (hf : goal.family = .explorationLuminous) (ht : axes.topology = .triangular) :
    assemble axes goal =
      Model.Topology.Triangular.assemble axes goal (triParts axes goal.family goal.goal) := by
  obtain ⟨family, kind, measure⟩ := goal
  cases hf
  cases axes
  simp only at ht
  subst ht
  cases kind <;> rfl

/-- The parts the old engine reads off the axes on a ring with the papers' view. -/
def wholeViewParts (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    Model.Topology.RingWholeView.Parts where
  scheduler := schedulerOf axes.scheduler
  chirality := chiralityOf axes.chirality
  exclusivity := exclusivityOf axes.exclusivity
  faults := faultsOf axes.faults
  crashes := axes.crashes
  start := startOf axes.start
  multiplicity := multiplicityOf axes.multiplicity
  goal := goalOf family kind

/-- **On a ring of `oblivious-exploration`, the old engine is the composed assembler with the
papers' view**, for every axes. -/
theorem assemble_eq_ringWholeView (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (hf : goal.family = .obliviousExploration) (ht : axes.topology = .ring) :
    assemble axes goal =
      Model.Topology.RingWholeView.assemble axes goal
        (wholeViewParts axes goal.family goal.goal) := by
  obtain ⟨family, kind, measure⟩ := goal
  cases hf
  cases axes with
  | mk scheduler memory visibility planeVisibility chirality frames goal topology faults algorithm
      ids multiplicity exclusivity dynamics direction body opacity movement crashes start
      faultsConsistent frameConsistency =>
    simp only at ht
    subst ht
    cases start <;> cases kind <;> rfl

/-- The parts the old engine reads off the axes on a grid with the papers' whole view
(`Assemble/ObliviousGridFull.lean`, stage 3 of the split, 13 Nov 2026). -/
def gridWholeViewParts (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    Model.Topology.GridWholeView.Parts where
  scheduler := schedulerOf axes.scheduler
  memory := memoryOf axes.memory
  chirality := chiralityOf axes.chirality
  exclusivity := exclusivityOf axes.exclusivity
  faults := faultsOf axes.faults
  crashes := axes.crashes
  start := startOf axes.start
  goal := goalOf family kind

/-- **On a grid of `oblivious-exploration`, the old full-view assembler is the composed assembler
with the papers' whole view**, for every axes. -/
theorem assemble_eq_gridWholeView (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (hf : goal.family = .obliviousExploration) (ht : axes.topology = .grid) :
    Assemble.ObliviousGridFull.assemble axes goal =
      Model.Topology.GridWholeView.assemble axes goal
        (gridWholeViewParts axes goal.family goal.goal) := by
  obtain ⟨family, kind, measure⟩ := goal
  cases hf
  cases kind <;> rfl

/-- The parts the old engine reads off the axes on the egocentric grid (`Assemble/GridEgo.lean`,
stage 3 of the split, 13 Nov 2026). -/
def gridEgoParts (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    Model.Topology.GridEgo.Parts where
  scheduler := schedulerOf axes.scheduler
  memory := memoryOf axes.memory
  visibility := visibilityOf axes.visibility
  chirality := chiralityOf axes.chirality
  exclusivity := exclusivityOf axes.exclusivity
  faults := faultsOf axes.faults
  crashes := axes.crashes
  start := startOf axes.start
  goal := goalOf family kind

open Assemble.GridEgo in
/-- The model of the egocentric grid as a function of its admissibility predicate and its task:
the old assembler and the composed one are both this function, at their own predicate and task. -/
noncomputable def gridEgoModelOf (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (adm : EgoAlgorithm → Prop) (T : EgoAlgorithm → GridRobotInstance → Prop)
    (adw : EgoAlgorithm → GridRobotInstance → Prop) : Formalization.Model where
  assumptions := axesToAssumptions axes goal
  World := GridRobotInstance
  Algo := { alg : EgoAlgorithm // adm alg }
  goal alg w := T alg.1 w
  Solves alg w := T alg.1 w
  team _ := 0
  size w := w.a * w.b
  edges w := w.a * (w.b - 1) + w.b * (w.a - 1)
  degree w := if w.a ≤ 2 ∧ w.b ≤ 2 then 2 else if w.a ≤ 2 ∨ w.b ≤ 2 then 3 else 4
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := adw alg.1 w

open Assemble.GridEgo in
/-- The old egocentric start configuration is the composed one at the old engine's reading of the
start policy. -/
theorem gridEgo_startConfig_eq {c K : ℕ} (s : StartPolicy) (p : EgoProgram c K)
    (w : GridRobotInstance) (φ : ℕ) :
    Model.Topology.GridEgo.startConfig (startOf s) p w φ = p.startConfig s w φ := by
  cases s <;> rfl

open Assemble.GridEgo in
/-- The old egocentric admissibility is the composed one at the old engine's reading of the memory
(the same four conjuncts, grouped differently). -/
theorem gridEgo_admissible_iff (axes : GraphRobotAxes) (family : GraphRobotFamily)
    (kind : GoalKind) (per : Bool) (alg : EgoAlgorithm) :
    alg.Admissible axes per ↔
      Model.Topology.GridEgo.Admissible (gridEgoParts axes family kind) per alg :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

open Assemble.GridEgo in
/-- The old egocentric task of `exploration-luminous` is the composed one at the parts the old
engine reads off the axes, for every axes and goal kind. -/
theorem gridEgo_task_eq (axes : GraphRobotAxes) (kind : GoalKind) (alg : EgoAlgorithm)
    (w : GridRobotInstance) :
    egoTask axes .explorationLuminous kind alg w =
      Model.Topology.GridEgo.task (gridEgoParts axes .explorationLuminous kind) alg w := by
  cases axes with
  | mk scheduler memory visibility planeVisibility chirality frames goal topology faults algorithm
      ids multiplicity exclusivity dynamics direction body opacity movement crashes start
      faultsConsistent frameConsistency =>
    cases start <;> cases kind <;> rfl

open Assemble.GridEgo in
/-- **On a grid of `exploration-luminous`, the old egocentric assembler is the composed one**, for
every axes and every `perRobotLights`, at the parts the old engine reads off the axes (whose
instance condition `fits` is the default `True`).  Not `rfl`: the old admissibility is the memory's
three guards and the lights' clause as one conjunction, the composed one is the memory's meaning
(the three guards) and the lights' clause, so the two predicates are equal by `propext`
(`gridEgo_admissible_iff`); the two tasks are equal definitionally once the start policy and the
goal are cases (`gridEgo_task_eq`); the composed `admits` is `True ∧` the old one (`true_and`,
hub task #375).  Both models are `gridEgoModelOf` at their own predicate, task and `admits`. -/
theorem assemble_eq_gridEgo (axes : GraphRobotAxes) (goal : GraphRobotGoal) (per : Bool)
    (hf : goal.family = .explorationLuminous) (_ht : axes.topology = .grid) :
    Assemble.GridEgo.assemble axes goal per =
      Model.Topology.GridEgo.assemble axes goal per (gridEgoParts axes goal.family goal.goal) := by
  obtain ⟨family, kind, measure⟩ := goal
  cases hf
  have hadm : (fun alg => EgoAlgorithm.Admissible axes per alg) =
      (fun alg => Model.Topology.GridEgo.Admissible
        (gridEgoParts axes .explorationLuminous kind) per alg) :=
    funext fun alg => propext (gridEgo_admissible_iff axes .explorationLuminous kind per alg)
  have hT : (fun alg w => egoTask axes .explorationLuminous kind alg w) =
      (fun alg w => Model.Topology.GridEgo.task (gridEgoParts axes .explorationLuminous kind)
        alg w) :=
    funext fun alg => funext fun w => gridEgo_task_eq axes kind alg w
  have hW : (fun (alg : EgoAlgorithm) (w : GridRobotInstance) => axes.start.ok (w.start alg.team)) =
      (fun alg w => True ∧ axes.start.ok (w.start alg.team)) :=
    funext fun _ => funext fun _ => (true_and _).symm
  calc Assemble.GridEgo.assemble axes ⟨.explorationLuminous, kind, measure⟩ per
      = gridEgoModelOf axes ⟨.explorationLuminous, kind, measure⟩
          (fun alg => EgoAlgorithm.Admissible axes per alg)
          (fun alg w => egoTask axes .explorationLuminous kind alg w)
          (fun alg w => axes.start.ok (w.start alg.team)) := rfl
    _ = gridEgoModelOf axes ⟨.explorationLuminous, kind, measure⟩
          (fun alg => Model.Topology.GridEgo.Admissible
            (gridEgoParts axes .explorationLuminous kind) per alg)
          (fun alg w => Model.Topology.GridEgo.task (gridEgoParts axes .explorationLuminous kind)
            alg w)
          (fun alg w => True ∧ axes.start.ok (w.start alg.team)) := by rw [hadm, hT, hW]
    _ = _ := rfl

open Assemble.GridEgo in
/-- **A variant with an instance condition is the old egocentric assembler restricted to it**
(engine finding GR4, hub task #375): the composed model at the parts the old engine reads off the
axes, with the instance condition `fits := F` of the variant's source, is the old engine's model
whose `admits` also asks `F` of the team and the grid; every other field is the old engine's.  The
generated split check (`SplitCheckVariants.lean`) states the variants with a tabled condition this
way, the others by `assemble_eq_gridEgo`. -/
theorem assemble_withFits_eq_gridEgo (axes : GraphRobotAxes) (goal : GraphRobotGoal) (per : Bool)
    (F : ℕ → GridRobotInstance → Prop)
    (hf : goal.family = .explorationLuminous) (_ht : axes.topology = .grid) :
    Model.Topology.GridEgo.assemble axes goal per
        { gridEgoParts axes goal.family goal.goal with fits := F } =
      { Assemble.GridEgo.assemble axes goal per with
        admits := fun alg w => F alg.1.team w ∧ (Assemble.GridEgo.assemble axes goal per).admits alg w } := by
  obtain ⟨family, kind, measure⟩ := goal
  cases hf
  have hadm : (fun alg => EgoAlgorithm.Admissible axes per alg) =
      (fun alg => Model.Topology.GridEgo.Admissible
        (gridEgoParts axes .explorationLuminous kind) per alg) :=
    funext fun alg => propext (gridEgo_admissible_iff axes .explorationLuminous kind per alg)
  have hT : (fun alg w => egoTask axes .explorationLuminous kind alg w) =
      (fun alg w => Model.Topology.GridEgo.task (gridEgoParts axes .explorationLuminous kind)
        alg w) :=
    funext fun alg => funext fun w => gridEgo_task_eq axes kind alg w
  symm
  calc ({ Assemble.GridEgo.assemble axes ⟨.explorationLuminous, kind, measure⟩ per with
        admits := fun alg w => F alg.1.team w ∧
          (Assemble.GridEgo.assemble axes ⟨.explorationLuminous, kind, measure⟩ per).admits alg w } :
        Formalization.Model)
      = gridEgoModelOf axes ⟨.explorationLuminous, kind, measure⟩
          (fun alg => EgoAlgorithm.Admissible axes per alg)
          (fun alg w => egoTask axes .explorationLuminous kind alg w)
          (fun alg w => F alg.team w ∧ axes.start.ok (w.start alg.team)) := rfl
    _ = gridEgoModelOf axes ⟨.explorationLuminous, kind, measure⟩
          (fun alg => Model.Topology.GridEgo.Admissible
            (gridEgoParts axes .explorationLuminous kind) per alg)
          (fun alg w => Model.Topology.GridEgo.task (gridEgoParts axes .explorationLuminous kind)
            alg w)
          (fun alg w => F alg.team w ∧ axes.start.ok (w.start alg.team)) := by rw [hadm, hT]
    _ = _ := rfl

/-! ## Stage 2 of the split (the proofs, 13 Nov 2026): the restated engine lemmas -/

/-- The composed system of the ring with the papers' view, at the reading of a multiplicity value,
is the old engine's system at that value (the file `Topology/RingWholeView/System.lean` keeps the
latter for the proofs that vary the multiplicity). -/
theorem system_eq_obliviousRingSystem (n k : ℕ) (d : Multiplicity) :
    Model.Topology.RingWholeView.system n k (multiplicityReading d) = obliviousRingSystem n k d :=
  rfl

/-- The composed start configuration on the triangular grid, at the meaning of a start policy,
is the old engine's. -/
theorem triangular_startConfig_eq {c K : ℕ} (s : StartPolicy) (p : TriRobotProgram c K)
    (w : TriRobotInstance) (φ : ℕ) :
    Model.Topology.Triangular.startConfig (startOf s) p w φ = p.startConfig s w φ := rfl

/-- **`AdmitsFSync` is the old engine's `Scheduler.holdsRun_of_fsync`**: the meaning of every
scheduler value but `sequential` admits the fully synchronous executions. -/
theorem schedulerOf_admitsFSync (s : Scheduler) (hs : s ≠ .sequential) :
    (schedulerOf s).AdmitsFSync :=
  fun e h => Scheduler.holdsRun_of_fsync s hs e h

end MobilityMatters.Assemble.GraphRobots.SplitCheck
