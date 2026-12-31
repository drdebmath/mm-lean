module

public import MobilityMatters.Assemble.GraphRobots

@[expose] public section

/-!
# The luminous robots on graphs: the example variants and the sanity theorems

Split from `Assemble/GraphRobots.lean` on 12 Nov 2026, verbatim and in the same namespace (the
full names are unchanged): the example variants, the non-vacuity of the model, the asynchronous
semantics, the structural flaws ruled out and the inclusions between the values of the axes.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The three example variants -/

/-- The axes of the variant `ring-fsync-perpetual` of the family
`exploration-luminous`: "Rings, FSYNC, perpetual, φ = 1" ([Ooshita2022Ring]). -/
def ringFsyncPerpetualAxes : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
  frames := .none
  goal := .perpetual
  topology := .ring
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  multiplicity := .strong
  exclusivity := .towers
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  crashes := 0
  start := .designated
  faultsConsistent := by decide

/-- The goal of the variant `ring-fsync-perpetual`: perpetual exploration, scored
by the number of robots and the number of colours. -/
def ringFsyncPerpetualGoal : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The axes of the variant `ring` of the family `oblivious-exploration`:
"Rings, ASYNC, terminating" ([Flocchini2013Ring]). -/
def obliviousRingAxes : GraphRobotAxes where
  scheduler := .async
  memory := .none
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
  frames := .none
  goal := .terminating
  topology := .ring
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  multiplicity := .strong
  exclusivity := .towers
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  crashes := 0
  start := .towerFree
  faultsConsistent := by decide

/-- The goal of the variant `ring`: terminating exploration, scored by the number
of robots and the total number of moves. -/
def obliviousRingGoalSpec : GraphRobotGoal where
  family := .obliviousExploration
  goal := .terminating
  measure := .robotsAndMoves

/-- The axes of the variant `oriented` of the family `ring-deployment`:
"Oriented ring, asynchronous, oblivious" ([Flocchini2008Deployment]). -/
def ringDeploymentOrientedAxes : GraphRobotAxes where
  scheduler := .async
  memory := .none
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
  frames := .chirality
  goal := .terminating
  topology := .ring
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  multiplicity := .none
  exclusivity := .towers
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  crashes := 0
  start := .arbitrary
  faultsConsistent := by decide

/-- The goal of the variant `oriented`: uniform deployment, scored by the time
and the number of colours. -/
def ringDeploymentOrientedGoal : GraphRobotGoal where
  family := .ringDeployment
  goal := .terminating
  measure := .timeAndColours

/-! ## The model is not vacuous on a grid and on a torus

The two models above are not vacuous either: the algorithm that does nothing
does not meet the goal of the family, on the instance of the family.  The
argument is the one of the rings: the idle robot stands still for ever, so the
other nodes of the grid (of the torus) are never visited. -/

/-- The **identity frame** of a grid is one of the rotations of the grid: the
robots that agree on the orientation of the grid may use it. -/
theorem gridIdentity_mem_rotations (a b : ℕ) :
    MobilityMatters.Graphs.Frame.identity (MobilityMatters.Graphs.gridGraph a b) ∈
      MobilityMatters.Graphs.gridRotations a b := by
  simp [MobilityMatters.Graphs.gridRotations, MobilityMatters.Graphs.gridIdentity]

/-- The **program** of the robots on a grid that does nothing. -/
def idleGridProgram : GridRobotProgram 1 1 where
  robots := 1
  initPos := fun _ _ _ _ _ => (⟨0, by omega⟩, ⟨0, by omega⟩)
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ _ s _ => (s, ⟨0, by decide⟩, .stay)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ _ => ⟨rfl, rfl⟩

/-- The **algorithm** of the robots on a grid that does nothing. -/
def idleGridAlgorithm : GridRobotAlgorithm where
  colours := 1
  states := 1
  program := idleGridProgram

/-- The idle algorithm on a grid is admissible for every set of axes. -/
theorem idleGridAlgorithm_admissible (axes : GraphRobotAxes) :
    idleGridAlgorithm.Admissible axes := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by decide, rfl⟩

/-- An instance of the exploration families on a grid: a grid of two rows and two
columns. -/
def gridInstance : GridRobotInstance where
  a := 2
  b := 2
  ha := by decide
  hb := by decide
  start := fun _ _ => (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- The configurations of the **execution of the idle algorithm** on the grid:
the robot stands on the first node for ever. -/
def idleGridConf :
    ℕ → Configuration
      (gridSystem gridInstance.a gridInstance.b 1 (Fin idleGridAlgorithm.colours)
        idleGridAlgorithm.program.robots) (Fin idleGridAlgorithm.states) :=
  fun _ i => ((idleGridAlgorithm.program.initPos gridInstance.a gridInstance.b
      gridInstance.ha gridInstance.hb i, ⟨0, by decide⟩), ⟨0, by decide⟩)

/-- The schedule of the execution of the idle algorithm on the grid: every round
is fully synchronous. -/
def idleGridSched : RoundSchedule (Fin idleGridAlgorithm.program.robots) := fun _ => Set.univ

/-- The adversary of the execution of the idle algorithm on the grid: every robot
uses the identity frame, which is one of the rotations of the grid. -/
def idleGridAdv :
    Fin idleGridAlgorithm.program.robots → Graphs.Frame (RobotGrid gridInstance.a gridInstance.b) :=
  fun _ => Graphs.Frame.identity (RobotGrid gridInstance.a gridInstance.b)

/-- **The idle program never moves** on a grid. -/
theorem idleGrid_step (active : Set (Fin idleGridAlgorithm.program.robots))
    (adv : (gridSystem gridInstance.a gridInstance.b 1 (Fin idleGridAlgorithm.colours)
      idleGridAlgorithm.program.robots).Adv) (t : ℕ) (i : Fin idleGridAlgorithm.program.robots) :
    step (gridSystem gridInstance.a gridInstance.b 1 (Fin idleGridAlgorithm.colours)
        idleGridAlgorithm.program.robots)
      (idleGridAlgorithm.program.toAlgorithm gridInstance.a gridInstance.b 1)
      active adv (idleGridConf t) i = idleGridConf t i := by
  by_cases hi : i ∈ active
  · have hcomp :
        (idleGridAlgorithm.program.toAlgorithm gridInstance.a gridInstance.b 1).compute
          (idleGridConf t i).2
          ((gridSystem gridInstance.a gridInstance.b 1 (Fin idleGridAlgorithm.colours)
            idleGridAlgorithm.program.robots).look adv (fun j => (idleGridConf t j).1) i)
          = ((idleGridConf t i).2, ⟨0, by decide⟩, .stay) := rfl
    have hpos : (step (gridSystem gridInstance.a gridInstance.b 1
        (Fin idleGridAlgorithm.colours) idleGridAlgorithm.program.robots)
        (idleGridAlgorithm.program.toAlgorithm gridInstance.a gridInstance.b 1)
        active adv (idleGridConf t) i).1.1 = (idleGridConf t i).1.1 := by
      rw [step_active_position _ _ _ _ _ hi, hcomp]
      simp [gridSystem, Graphs.robotSystem]
    have hlight : (step (gridSystem gridInstance.a gridInstance.b 1
        (Fin idleGridAlgorithm.colours) idleGridAlgorithm.program.robots)
        (idleGridAlgorithm.program.toAlgorithm gridInstance.a gridInstance.b 1)
        active adv (idleGridConf t) i).1.2 = (idleGridConf t i).1.2 := by
      rw [step_active_light _ _ _ _ _ hi, hcomp]
      rfl
    have hstate : (step (gridSystem gridInstance.a gridInstance.b 1
        (Fin idleGridAlgorithm.colours) idleGridAlgorithm.program.robots)
        (idleGridAlgorithm.program.toAlgorithm gridInstance.a gridInstance.b 1)
        active adv (idleGridConf t) i).2 = (idleGridConf t i).2 := by
      rw [step_active _ _ _ _ _ hi, hcomp]
    have h : (step (gridSystem gridInstance.a gridInstance.b 1
        (Fin idleGridAlgorithm.colours) idleGridAlgorithm.program.robots)
        (idleGridAlgorithm.program.toAlgorithm gridInstance.a gridInstance.b 1)
        active adv (idleGridConf t) i) = idleGridConf t i := by
      apply Prod.ext
      · apply Prod.ext
        · exact hpos
        · exact hlight
      · exact hstate
    exact h
  · exact step_inactive _ _ _ _ _ hi

/-- The **execution** of the idle algorithm on the grid. -/
def idleGridExec (φ : ℕ) :
    GridRobotProgram.Execution idleGridAlgorithm.program gridInstance.a gridInstance.b
      gridInstance.ha gridInstance.hb φ where
  conf := idleGridConf
  sched := idleGridSched
  adv := fun _ => idleGridAdv
  step_eq := by
    intro t
    funext i
    rw [show idleGridConf (t + 1) i = idleGridConf t i from rfl]
    exact (idleGrid_step (idleGridSched t) idleGridAdv t i).symm

/-- The idle execution on the grid starts from the **initial configuration the
idle program prescribes**. -/
theorem idleGridExec_initial (φ : ℕ) :
    (idleGridExec φ).conf 0 =
      idleGridAlgorithm.program.initialConfig gridInstance.a gridInstance.b
        gridInstance.ha gridInstance.hb φ := by
  funext i
  rfl

/-- The idle execution on the grid starts from the **start configuration of every
start policy**. -/
theorem idleGridExec_start (s : StartPolicy) (φ : ℕ) :
    (idleGridExec φ).conf 0 = idleGridAlgorithm.program.startConfig s gridInstance φ := by
  funext i
  cases s <;> rfl

/-- The robot of the idle execution on the grid stands on the first node of the
grid in every round: it never moves. -/
theorem idleGridExec_conf (φ : ℕ) (t : ℕ) (r : Fin idleGridAlgorithm.program.robots) :
    ((idleGridExec φ).conf t r).1.1 = (⟨0, by decide⟩, ⟨0, by decide⟩) := rfl

/-- The second node of the grid is never visited by the idle execution. -/
theorem idleGridExec_not_visit (φ : ℕ) (t : ℕ) (r : Fin idleGridAlgorithm.program.robots) :
    ((idleGridExec φ).conf t r).1.1 ≠ (⟨1, by decide⟩, ⟨0, by decide⟩) := by
  rw [idleGridExec_conf]
  intro h
  have hval := congrArg (fun p => p.1.1) h
  have hval' : (0 : ℕ) = 1 := by
    simpa only [Prod.fst, Prod.snd, Fin.val_mk] using hval
  omega

/-- The **perpetual goal** of the family `exploration-luminous` fails on the idle
execution on the grid. -/
theorem idleGridExec_not_perpetualGoal (φ : ℕ) :
    ¬ Survey.ExplorationLuminous.PerpetualGoal (idleGridExec φ).conf := by
  intro h
  obtain ⟨t, ht, r, hr⟩ := h (⟨1, by decide⟩, ⟨0, by decide⟩) 0
  exact idleGridExec_not_visit φ t r hr

/-- The **terminating goal** of the family `exploration-luminous` fails on the
idle execution on the grid. -/
theorem idleGridExec_not_terminatingGoal (φ : ℕ) :
    ¬ Survey.ExplorationLuminous.TerminatingGoal (idleGridExec φ).conf (fun _ => True) := by
  intro h
  obtain ⟨hexpl, -⟩ := h
  obtain ⟨t, r, ht⟩ := hexpl (⟨1, by decide⟩, ⟨0, by decide⟩)
  exact idleGridExec_not_visit φ t r ht

/-- The **terminating goal** of the family `oblivious-exploration` fails on the
idle execution on the grid. -/
theorem idleGridExec_not_obliviousTerminating (φ : ℕ) :
    ¬ Survey.ObliviousExploration.TerminatingGoal (idleGridExec φ).conf := by
  intro h
  obtain ⟨hexpl, -⟩ := h
  obtain ⟨t, ⟨r, ht⟩⟩ := hexpl (⟨1, by decide⟩, ⟨0, by decide⟩)
  exact idleGridExec_not_visit φ t r ht

/-- The robots of the idle execution on the grid never collide: there is only one
of them. -/
theorem idleGridExec_runExclusive (φ : ℕ) : runExclusive (idleGridExec φ).toRelaxed := by
  intro t i j hne
  have hk : idleGridAlgorithm.program.robots = 1 := rfl
  have hil : i.val < idleGridAlgorithm.program.robots := i.isLt
  have hjl : j.val < idleGridAlgorithm.program.robots := j.isLt
  have hieq : i = j := Fin.ext (by omega)
  intro h
  exact hne hieq

/-- The **exclusive perpetual goal** of the family `oblivious-exploration` fails
on the idle execution on the grid. -/
theorem idleGridExec_not_exclusivePerpetual (φ : ℕ) :
    ¬ Survey.ObliviousExploration.ExclusivePerpetualGoal (idleGridExec φ).conf
      (runExclusive (idleGridExec φ).toRelaxed) := by
  intro h
  obtain ⟨hinf, -⟩ := h
  obtain ⟨t', ht', hr⟩ :=
    hinf (⟨0, by decide⟩ : Fin idleGridAlgorithm.program.robots)
      (⟨1, by decide⟩, ⟨0, by decide⟩) 0
  have hne : ((idleGridExec φ).conf t' (⟨0, by decide⟩ : Fin idleGridAlgorithm.program.robots)).1.1
      ≠ (⟨1, by decide⟩, ⟨0, by decide⟩) :=
    idleGridExec_not_visit φ t' ⟨0, by decide⟩
  exact absurd hr hne

/-- The idle robot **follows the algorithm** in every round on the grid: it is a
correct robot, and it never crashes. -/
theorem idleGridExec_followsStep (φ : ℕ) (t : ℕ) (i : Fin idleGridAlgorithm.program.robots) :
    (idleGridExec φ).toRelaxed.FollowsStep t i := by
  show (idleGridExec φ).conf (t + 1) i
    = step (gridSystem gridInstance.a gridInstance.b 1 (Fin idleGridAlgorithm.colours)
        idleGridAlgorithm.program.robots)
      (idleGridAlgorithm.program.toAlgorithm gridInstance.a gridInstance.b 1)
      (idleGridSched t) (idleGridAdv) (idleGridConf t) i
  rw [show (idleGridExec φ).conf (t + 1) i = idleGridConf (t + 1) i from rfl,
    show idleGridConf (t + 1) i = idleGridConf t i from rfl]
  exact (idleGrid_step (idleGridSched t) idleGridAdv t i).symm

/-- The **crash data** of the idle execution on the grid: no robot crashes. -/
def idleGridCrashData (φ : ℕ) : CrashData (idleGridExec φ).toRelaxed :=
  emptyCrashData (idleGridExec φ).toRelaxed (idleGridExec_followsStep φ)

/-- The **environment** of the idle execution on the grid satisfies every set of
axes: the frames are rotations (so they are allowed even with a common
chirality), there is a single robot (so the robots are exclusive), and no robot
crashes. -/
theorem idleGridExec_env (axes : GraphRobotAxes) (φ : ℕ) (hφ : φ = axes.visibility.range) :
    gridEnv (ha := gridInstance.ha) (hb := gridInstance.hb) axes (idleGridExec φ).toRelaxed := by
  subst hφ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i hchir
    have hfr : (idleGridExec axes.visibility.range).toRelaxed.adv t i =
        Graphs.Frame.identity (RobotGrid gridInstance.a gridInstance.b) := rfl
    rw [hfr]
    simp only [Graphs.GridChirality.Allowed]
    exact gridIdentity_mem_rotations gridInstance.a gridInstance.b
  · intro hexcl t i j hne
    have hk : idleGridAlgorithm.program.robots = 1 := rfl
    have hil : i.val < idleGridAlgorithm.program.robots := i.isLt
    have hjl : j.val < idleGridAlgorithm.program.robots := j.isLt
    have hieq : i = j := Fin.ext (by omega)
    intro h
    exact hne hieq
  · intro hnone t i
    exact idleGridExec_followsStep axes.visibility.range t i
  · intro hcrash
    exact ⟨idleGridCrashData axes.visibility.range,
      by simp [idleGridCrashData, emptyCrashData, AtMostFaulty]⟩
  · intro hweak
    exact ⟨∅, by simp [AtMostFaulty], fun t i _ => idleGridExec_followsStep axes.visibility.range t i⟩
  · intro hstrong
    exact ⟨∅, by simp [AtMostFaulty], fun t i _ => idleGridExec_followsStep axes.visibility.range t i⟩

/-- The schedule of the idle execution on the grid satisfies the predicate of
**every** scheduler: with one robot, the schedule in which every robot acts in
every round is fully synchronous, semi-synchronous and sequential. -/
theorem idleGridExec_sched (axes : GraphRobotAxes) :
    Scheduler.holds axes.scheduler (idleGridExec axes.visibility.range) := by
  cases axes with
  | mk scheduler _ visibility _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases scheduler with
    | fsync =>
      show ExecUnder IsFSync (idleGridExec visibility.range)
      intro t
      rfl
    | ssync =>
      show ExecUnder IsSSync (idleGridExec visibility.range)
      refine ⟨fun _ => ⟨⟨0, by decide⟩, Set.mem_univ _⟩, fun _ t => ⟨t, le_rfl, Set.mem_univ _⟩⟩
    | sequential =>
      show ExecUnder IsSequential (idleGridExec visibility.range)
      have hk : idleGridAlgorithm.program.robots = 1 := rfl
      refine ⟨fun t => ⟨⟨0, by decide⟩, ?_⟩, fun _ t => ⟨t, le_rfl, Set.mem_univ _⟩⟩
      simp only [idleGridExec, idleGridSched, gridInstance]
      ext x
      simp only [Set.mem_univ, true_iff]
      have hx : x.val < 1 := x.isLt
      exact Fin.ext (by omega)
    | async =>
      haveI : Nonempty (Fin idleGridAlgorithm.program.robots) := ⟨⟨0, by decide⟩⟩
      refine ⟨?_, ?_⟩
      · intro a t
        refine ⟨t, le_rfl, ?_⟩
        simp [idleGridExec, idleGridSched]
      · exact AsyncRun.of_fair (idleGridExec visibility.range) (by
          intro a t
          refine ⟨t, le_rfl, ?_⟩
          simp [idleGridExec, idleGridSched])

/-- The goal of the two exploration families fails on the idle execution on the
grid. -/
theorem gridGoal_idle_fails (axes : GraphRobotAxes) (family : GraphRobotFamily)
    (kind : GoalKind) (φ : ℕ) :
    ¬ gridGoal (ha := gridInstance.ha) (hb := gridInstance.hb) axes family kind
      (idleGridExec φ).toRelaxed := by
  match family, kind with
  | .explorationLuminous, .terminating => exact idleGridExec_not_obliviousTerminating φ
  | .explorationLuminous, .perpetual =>
    intro h
    have hgoal := h (idleGridCrashData φ) (by simp [idleGridCrashData, emptyCrashData, AtMostFaulty])
    have halive : ∀ t r, r ∉ (idleGridCrashData φ).crashed ∨ (idleGridCrashData φ).crashAt r > t := by
      intro t r
      exact Or.inl (by simp [idleGridCrashData, emptyCrashData])
    have hper : Survey.ExplorationLuminous.PerpetualGoal (idleGridExec φ).conf :=
      (Survey.ExplorationLuminous.perpetualGoalWithCrashes_of_alive (idleGridExec φ).conf
        (fun t r => r ∉ (idleGridCrashData φ).crashed ∨ (idleGridCrashData φ).crashAt r > t)
        halive).mp hgoal
    exact idleGridExec_not_perpetualGoal φ hper
  | .explorationLuminous, .both => exact fun h => idleGridExec_not_obliviousTerminating φ h.1
  | .explorationLuminous, .exclusivePerpetual => exact fun h => h.elim
  | .obliviousExploration, .terminating => exact idleGridExec_not_obliviousTerminating φ
  | .obliviousExploration, .exclusivePerpetual => exact idleGridExec_not_exclusivePerpetual φ
  | .obliviousExploration, .both => exact fun h => idleGridExec_not_obliviousTerminating φ h.1
  | .obliviousExploration, .perpetual => exact fun h => h.elim
  | .ringDeployment, _ => exact fun h => h.elim

/-- The **task** of the two exploration families on a grid fails for the algorithm
that does nothing. -/
theorem gridTask_idle_fails (family : GraphRobotFamily) (kind : GoalKind)
    (axes : GraphRobotAxes) :
    ¬ gridTask axes family kind idleGridAlgorithm gridInstance := by
  intro h
  have hP := idleGridExec_sched axes
  have henv := idleGridExec_env axes axes.visibility.range rfl
  have hinit := idleGridExec_start axes.start axes.visibility.range
  exact gridGoal_idle_fails axes family kind axes.visibility.range
    (h (idleGridExec axes.visibility.range).toRelaxed hinit henv
      ((Scheduler.holdsRun_toRelaxed _ _).mpr hP))

/-! ### The same on a torus -/

/-- The **program** of the robots on a torus that does nothing. -/
def idleTorusProgram : TorusRobotProgram 1 1 where
  robots := 1
  initPos := fun _ _ _ _ _ => (⟨0, by omega⟩, ⟨0, by omega⟩)
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ _ s _ => (s, ⟨0, by decide⟩, .stay)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ _ => ⟨rfl, rfl⟩

/-- The **algorithm** of the robots on a torus that does nothing. -/
def idleTorusAlgorithm : TorusRobotAlgorithm where
  colours := 1
  states := 1
  program := idleTorusProgram

/-- The idle algorithm on a torus is admissible for every set of axes. -/
theorem idleTorusAlgorithm_admissible (axes : GraphRobotAxes) :
    idleTorusAlgorithm.Admissible axes := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by decide, rfl⟩

/-- An instance of the exploration families on a torus: a torus with sides three
and three. -/
def torusInstance : TorusRobotInstance where
  m := 3
  n := 3
  hm := by decide
  hn := by decide
  start := fun _ _ => (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- The configurations of the **execution of the idle algorithm** on the torus. -/
def idleTorusConf :
    ℕ → Configuration
      (torusSystem torusInstance.m torusInstance.n torusInstance.hm torusInstance.hn 1
        (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots)
      (Fin idleTorusAlgorithm.states) :=
  fun _ i => ((idleTorusAlgorithm.program.initPos torusInstance.m torusInstance.n
      torusInstance.hm torusInstance.hn i, ⟨0, by decide⟩), ⟨0, by decide⟩)

/-- The schedule of the execution of the idle algorithm on the torus. -/
def idleTorusSched : RoundSchedule (Fin idleTorusAlgorithm.program.robots) := fun _ => Set.univ

/-- The adversary of the execution of the idle algorithm on the torus: every
robot uses the translation by nothing, which is one of the translations of the
torus. -/
def idleTorusAdv :
    (torusSystem torusInstance.m torusInstance.n torusInstance.hm torusInstance.hn 1
      (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots).Adv := by
  letI : NeZero torusInstance.m := torusNeZero torusInstance.m torusInstance.hm
  letI : NeZero torusInstance.n := torusNeZero torusInstance.n torusInstance.hn
  exact fun _ => Graphs.torusTranslation torusInstance.hm torusInstance.hn
    ⟨0, by decide⟩ ⟨0, by decide⟩

/-- **The idle program never moves** on a torus. -/
theorem idleTorus_step (active : Set (Fin idleTorusAlgorithm.program.robots))
    (adv : (torusSystem torusInstance.m torusInstance.n torusInstance.hm torusInstance.hn 1
      (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots).Adv)
    (t : ℕ) (i : Fin idleTorusAlgorithm.program.robots) :
    step (torusSystem torusInstance.m torusInstance.n torusInstance.hm torusInstance.hn 1
        (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots)
      (idleTorusAlgorithm.program.toAlgorithm torusInstance.m torusInstance.n
        torusInstance.hm torusInstance.hn 1)
      active adv (idleTorusConf t) i = idleTorusConf t i := by
  by_cases hi : i ∈ active
  · have hcomp :
        (idleTorusAlgorithm.program.toAlgorithm torusInstance.m torusInstance.n
          torusInstance.hm torusInstance.hn 1).compute
          (idleTorusConf t i).2
          ((torusSystem torusInstance.m torusInstance.n torusInstance.hm torusInstance.hn 1
            (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots).look
              adv (fun j => (idleTorusConf t j).1) i)
          = ((idleTorusConf t i).2, ⟨0, by decide⟩, .stay) := rfl
    have hpos : (step (torusSystem torusInstance.m torusInstance.n torusInstance.hm
        torusInstance.hn 1 (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots)
        (idleTorusAlgorithm.program.toAlgorithm torusInstance.m torusInstance.n
          torusInstance.hm torusInstance.hn 1)
        active adv (idleTorusConf t) i).1.1 = (idleTorusConf t i).1.1 := by
      rw [step_active_position _ _ _ _ _ hi, hcomp]
      simp [torusSystem, Graphs.robotSystem]
    have hlight : (step (torusSystem torusInstance.m torusInstance.n torusInstance.hm
        torusInstance.hn 1 (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots)
        (idleTorusAlgorithm.program.toAlgorithm torusInstance.m torusInstance.n
          torusInstance.hm torusInstance.hn 1)
        active adv (idleTorusConf t) i).1.2 = (idleTorusConf t i).1.2 := by
      rw [step_active_light _ _ _ _ _ hi, hcomp]
      rfl
    have hstate : (step (torusSystem torusInstance.m torusInstance.n torusInstance.hm
        torusInstance.hn 1 (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots)
        (idleTorusAlgorithm.program.toAlgorithm torusInstance.m torusInstance.n
          torusInstance.hm torusInstance.hn 1)
        active adv (idleTorusConf t) i).2 = (idleTorusConf t i).2 := by
      rw [step_active _ _ _ _ _ hi, hcomp]
    have h : (step (torusSystem torusInstance.m torusInstance.n torusInstance.hm
        torusInstance.hn 1 (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots)
        (idleTorusAlgorithm.program.toAlgorithm torusInstance.m torusInstance.n
          torusInstance.hm torusInstance.hn 1)
        active adv (idleTorusConf t) i) = idleTorusConf t i := by
      apply Prod.ext
      · apply Prod.ext
        · exact hpos
        · exact hlight
      · exact hstate
    exact h
  · exact step_inactive _ _ _ _ _ hi

/-- The **execution** of the idle algorithm on the torus. -/
def idleTorusExec (φ : ℕ) :
    TorusRobotProgram.Execution idleTorusAlgorithm.program torusInstance.m torusInstance.n
      torusInstance.hm torusInstance.hn φ where
  conf := idleTorusConf
  sched := idleTorusSched
  adv := fun _ => idleTorusAdv
  step_eq := by
    intro t
    funext i
    rw [show idleTorusConf (t + 1) i = idleTorusConf t i from rfl]
    exact (idleTorus_step (idleTorusSched t) idleTorusAdv t i).symm

/-- The idle execution on the torus starts from the **initial configuration the
idle program prescribes**. -/
theorem idleTorusExec_initial (φ : ℕ) :
    (idleTorusExec φ).conf 0 =
      idleTorusAlgorithm.program.initialConfig torusInstance.m torusInstance.n
        torusInstance.hm torusInstance.hn φ := by
  funext i
  rfl

/-- The idle execution on the torus starts from the **start configuration of
every start policy**. -/
theorem idleTorusExec_start (s : StartPolicy) (φ : ℕ) :
    (idleTorusExec φ).conf 0 = idleTorusAlgorithm.program.startConfig s torusInstance φ := by
  funext i
  cases s <;> rfl

/-- The robot of the idle execution on the torus stands on the first node in
every round: it never moves. -/
theorem idleTorusExec_conf (φ : ℕ) (t : ℕ) (r : Fin idleTorusAlgorithm.program.robots) :
    ((idleTorusExec φ).conf t r).1.1 = (⟨0, by decide⟩, ⟨0, by decide⟩) := rfl

/-- The second node of the torus is never visited by the idle execution. -/
theorem idleTorusExec_not_visit (φ : ℕ) (t : ℕ) (r : Fin idleTorusAlgorithm.program.robots) :
    ((idleTorusExec φ).conf t r).1.1 ≠ (⟨1, by decide⟩, ⟨0, by decide⟩) := by
  rw [idleTorusExec_conf]
  intro h
  have hval := congrArg (fun p => p.1.1) h
  have hval' : (0 : ℕ) = 1 := by
    simpa only [Prod.fst, Prod.snd, Fin.val_mk] using hval
  omega

/-- The **perpetual goal** of the family `exploration-luminous` fails on the idle
execution on the torus. -/
theorem idleTorusExec_not_perpetualGoal (φ : ℕ) :
    ¬ Survey.ExplorationLuminous.PerpetualGoal (idleTorusExec φ).conf := by
  intro h
  obtain ⟨t, ht, r, hr⟩ := h (⟨1, by decide⟩, ⟨0, by decide⟩) 0
  exact idleTorusExec_not_visit φ t r hr

/-- The **terminating goal** of the family `exploration-luminous` fails on the
idle execution on the torus. -/
theorem idleTorusExec_not_terminatingGoal (φ : ℕ) :
    ¬ Survey.ExplorationLuminous.TerminatingGoal (idleTorusExec φ).conf (fun _ => True) := by
  intro h
  obtain ⟨hexpl, -⟩ := h
  obtain ⟨t, r, ht⟩ := hexpl (⟨1, by decide⟩, ⟨0, by decide⟩)
  exact idleTorusExec_not_visit φ t r ht

/-- The **terminating goal** of the family `oblivious-exploration` fails on the
idle execution on the torus. -/
theorem idleTorusExec_not_obliviousTerminating (φ : ℕ) :
    ¬ Survey.ObliviousExploration.TerminatingGoal (idleTorusExec φ).conf := by
  intro h
  obtain ⟨hexpl, -⟩ := h
  obtain ⟨t, ⟨r, ht⟩⟩ := hexpl (⟨1, by decide⟩, ⟨0, by decide⟩)
  exact idleTorusExec_not_visit φ t r ht

/-- The robots of the idle execution on the torus never collide. -/
theorem idleTorusExec_runExclusive (φ : ℕ) : runExclusive (idleTorusExec φ).toRelaxed := by
  intro t i j hne
  have hk : idleTorusAlgorithm.program.robots = 1 := rfl
  have hil : i.val < idleTorusAlgorithm.program.robots := i.isLt
  have hjl : j.val < idleTorusAlgorithm.program.robots := j.isLt
  have hieq : i = j := Fin.ext (by omega)
  intro h
  exact hne hieq

/-- The **exclusive perpetual goal** of the family `oblivious-exploration` fails
on the idle execution on the torus. -/
theorem idleTorusExec_not_exclusivePerpetual (φ : ℕ) :
    ¬ Survey.ObliviousExploration.ExclusivePerpetualGoal (idleTorusExec φ).conf
      (runExclusive (idleTorusExec φ).toRelaxed) := by
  intro h
  obtain ⟨hinf, -⟩ := h
  obtain ⟨t', ht', hr⟩ :=
    hinf (⟨0, by decide⟩ : Fin idleGridAlgorithm.program.robots)
      (⟨1, by decide⟩, ⟨0, by decide⟩) 0
  have hne : ((idleTorusExec φ).conf t' (⟨0, by decide⟩ : Fin idleTorusAlgorithm.program.robots)).1.1
      ≠ (⟨1, by decide⟩, ⟨0, by decide⟩) :=
    idleTorusExec_not_visit φ t' ⟨0, by decide⟩
  exact absurd hr hne

/-- The idle robot **follows the algorithm** in every round on the torus. -/
theorem idleTorusExec_followsStep (φ : ℕ) (t : ℕ) (i : Fin idleTorusAlgorithm.program.robots) :
    (idleTorusExec φ).toRelaxed.FollowsStep t i := by
  show (idleTorusExec φ).conf (t + 1) i
    = step (torusSystem torusInstance.m torusInstance.n torusInstance.hm torusInstance.hn 1
        (Fin idleTorusAlgorithm.colours) idleTorusAlgorithm.program.robots)
      (idleTorusAlgorithm.program.toAlgorithm torusInstance.m torusInstance.n
        torusInstance.hm torusInstance.hn 1)
      (idleTorusSched t) (idleTorusAdv) (idleTorusConf t) i
  rw [show (idleTorusExec φ).conf (t + 1) i = idleTorusConf (t + 1) i from rfl,
    show idleTorusConf (t + 1) i = idleTorusConf t i from rfl]
  exact (idleTorus_step (idleTorusSched t) idleTorusAdv t i).symm

/-- The **crash data** of the idle execution on the torus: no robot crashes. -/
def idleTorusCrashData (φ : ℕ) : CrashData (idleTorusExec φ).toRelaxed :=
  emptyCrashData (idleTorusExec φ).toRelaxed (idleTorusExec_followsStep φ)

/-- The **environment** of the idle execution on the torus satisfies every set of
axes. -/
theorem idleTorusExec_env (axes : GraphRobotAxes) (φ : ℕ) (hφ : φ = axes.visibility.range) :
    torusEnv axes (idleTorusExec φ).toRelaxed := by
  subst hφ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i hchir
    letI : NeZero torusInstance.m := torusNeZero torusInstance.m torusInstance.hm
    letI : NeZero torusInstance.n := torusNeZero torusInstance.n torusInstance.hn
    have hfr : (idleTorusExec axes.visibility.range).toRelaxed.adv t i =
        Graphs.torusTranslation torusInstance.hm torusInstance.hn
          ⟨0, by decide⟩ ⟨0, by decide⟩ := rfl
    rw [hfr]
    simp only [Graphs.TorusChirality.Allowed, Graphs.torusTranslations]
    exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, rfl⟩
  · intro hexcl t i j hne
    have hk : idleTorusAlgorithm.program.robots = 1 := rfl
    have hil : i.val < idleTorusAlgorithm.program.robots := i.isLt
    have hjl : j.val < idleTorusAlgorithm.program.robots := j.isLt
    have hieq : i = j := Fin.ext (by omega)
    intro h
    exact hne hieq
  · intro hnone t i
    exact idleTorusExec_followsStep axes.visibility.range t i
  · intro hcrash
    exact ⟨idleTorusCrashData axes.visibility.range,
      by simp [idleTorusCrashData, emptyCrashData, AtMostFaulty]⟩
  · intro hweak
    exact ⟨∅, by simp [AtMostFaulty], fun t i _ => idleTorusExec_followsStep axes.visibility.range t i⟩
  · intro hstrong
    exact ⟨∅, by simp [AtMostFaulty], fun t i _ => idleTorusExec_followsStep axes.visibility.range t i⟩

/-- The schedule of the idle execution on the torus satisfies the predicate of
**every** scheduler. -/
theorem idleTorusExec_sched (axes : GraphRobotAxes) :
    Scheduler.holds axes.scheduler (idleTorusExec axes.visibility.range) := by
  cases axes with
  | mk scheduler _ visibility _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases scheduler with
    | fsync =>
      show ExecUnder IsFSync (idleTorusExec visibility.range)
      intro t
      rfl
    | ssync =>
      show ExecUnder IsSSync (idleTorusExec visibility.range)
      refine ⟨fun _ => ⟨⟨0, by decide⟩, Set.mem_univ _⟩, fun _ t => ⟨t, le_rfl, Set.mem_univ _⟩⟩
    | sequential =>
      show ExecUnder IsSequential (idleTorusExec visibility.range)
      have hk : idleTorusAlgorithm.program.robots = 1 := rfl
      refine ⟨fun t => ⟨⟨0, by decide⟩, ?_⟩, fun _ t => ⟨t, le_rfl, Set.mem_univ _⟩⟩
      simp only [idleTorusExec, idleTorusSched, torusInstance]
      ext x
      simp only [Set.mem_univ, true_iff]
      have hx : x.val < 1 := x.isLt
      exact Fin.ext (by omega)
    | async =>
      haveI : Nonempty (Fin idleTorusAlgorithm.program.robots) := ⟨⟨0, by decide⟩⟩
      refine ⟨?_, ?_⟩
      · intro a t
        refine ⟨t, le_rfl, ?_⟩
        simp [idleTorusExec, idleTorusSched]
      · exact AsyncRun.of_fair (idleTorusExec visibility.range) (by
          intro a t
          refine ⟨t, le_rfl, ?_⟩
          simp [idleTorusExec, idleTorusSched])

/-- The goal of the two exploration families fails on the idle execution on the
torus. -/
theorem torusGoal_idle_fails (axes : GraphRobotAxes) (family : GraphRobotFamily)
    (kind : GoalKind) (φ : ℕ) :
    ¬ torusGoal axes family kind (idleTorusExec φ).toRelaxed := by
  match family, kind with
  | .explorationLuminous, .terminating => exact idleTorusExec_not_obliviousTerminating φ
  | .explorationLuminous, .perpetual =>
    intro h
    have hgoal := h (idleTorusCrashData φ) (by simp [idleTorusCrashData, emptyCrashData, AtMostFaulty])
    have halive : ∀ t r, r ∉ (idleTorusCrashData φ).crashed ∨ (idleTorusCrashData φ).crashAt r > t := by
      intro t r
      exact Or.inl (by simp [idleTorusCrashData, emptyCrashData])
    have hper : Survey.ExplorationLuminous.PerpetualGoal (idleTorusExec φ).conf :=
      (Survey.ExplorationLuminous.perpetualGoalWithCrashes_of_alive (idleTorusExec φ).conf
        (fun t r => r ∉ (idleTorusCrashData φ).crashed ∨ (idleTorusCrashData φ).crashAt r > t)
        halive).mp hgoal
    exact idleTorusExec_not_perpetualGoal φ hper
  | .explorationLuminous, .both => exact fun h => idleTorusExec_not_obliviousTerminating φ h.1
  | .explorationLuminous, .exclusivePerpetual => exact fun h => h.elim
  | .obliviousExploration, .terminating => exact idleTorusExec_not_obliviousTerminating φ
  | .obliviousExploration, .exclusivePerpetual => exact idleTorusExec_not_exclusivePerpetual φ
  | .obliviousExploration, .both => exact fun h => idleTorusExec_not_obliviousTerminating φ h.1
  | .obliviousExploration, .perpetual => exact fun h => h.elim
  | .ringDeployment, _ => exact fun h => h.elim

/-- The **task** of the two exploration families on a torus fails for the
algorithm that does nothing. -/
theorem torusTask_idle_fails (family : GraphRobotFamily) (kind : GoalKind)
    (axes : GraphRobotAxes) :
    ¬ torusTask axes family kind idleTorusAlgorithm torusInstance := by
  intro h
  have hP := idleTorusExec_sched axes
  have henv := idleTorusExec_env axes axes.visibility.range rfl
  have hinit := idleTorusExec_start axes.start axes.visibility.range
  exact torusGoal_idle_fails axes family kind axes.visibility.range
    (h (idleTorusExec axes.visibility.range).toRelaxed hinit henv
      ((Scheduler.holdsRun_toRelaxed _ _).mpr hP))

/-! ### The same on a triangular grid -/

/-- The **program** of the robots on a triangular grid that does nothing. -/
def idleTriProgram : TriRobotProgram 1 1 where
  robots := 1
  initPos := fun _ _ _ _ _ => (⟨0, by omega⟩, ⟨0, by omega⟩)
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ _ s _ => (s, ⟨0, by decide⟩, .stay)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ _ => ⟨rfl, rfl⟩

/-- The **algorithm** of the robots on a triangular grid that does nothing. -/
def idleTriAlgorithm : TriRobotAlgorithm where
  colours := 1
  states := 1
  program := idleTriProgram

/-- The idle algorithm on a triangular grid is admissible for every set of axes. -/
theorem idleTriAlgorithm_admissible (axes : GraphRobotAxes) :
    idleTriAlgorithm.Admissible axes := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by decide, rfl⟩

/-- An instance of the exploration families on a triangular grid: a grid of three
columns of three nodes. -/
def triInstance : TriRobotInstance where
  a := 3
  b := 3
  ha := by decide
  hb := by decide
  start := fun _ _ => (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- The configurations of the **execution of the idle algorithm** on the triangular grid:
the robot stands on the first node for ever. -/
def idleTriConf :
    ℕ → Configuration
      (triSystem triInstance.a triInstance.b 1 (Fin idleTriAlgorithm.colours)
        idleTriAlgorithm.program.robots) (Fin idleTriAlgorithm.states) :=
  fun _ i => ((idleTriAlgorithm.program.initPos triInstance.a triInstance.b
      triInstance.ha triInstance.hb i, ⟨0, by decide⟩), ⟨0, by decide⟩)

/-- The schedule of the execution of the idle algorithm on the triangular grid: every round
is fully synchronous. -/
def idleTriSched : RoundSchedule (Fin idleTriAlgorithm.program.robots) := fun _ => Set.univ

/-- The adversary of the execution of the idle algorithm on the triangular grid: every
robot uses the identity frame, which is one of the rotations of the hexagon. -/
def idleTriAdv :
    (triSystem triInstance.a triInstance.b 1 (Fin idleTriAlgorithm.colours)
      idleTriAlgorithm.program.robots).Adv :=
  fun _ => Graphs.TriFrame.identity

/-- **The idle program never moves** on a triangular grid. -/
theorem idleTri_step (active : Set (Fin idleTriAlgorithm.program.robots))
    (adv : (triSystem triInstance.a triInstance.b 1 (Fin idleTriAlgorithm.colours)
      idleTriAlgorithm.program.robots).Adv) (t : ℕ) (i : Fin idleTriAlgorithm.program.robots) :
    step (triSystem triInstance.a triInstance.b 1 (Fin idleTriAlgorithm.colours)
        idleTriAlgorithm.program.robots)
      (idleTriAlgorithm.program.toAlgorithm triInstance.a triInstance.b 1)
      active adv (idleTriConf t) i = idleTriConf t i := by
  by_cases hi : i ∈ active
  · have hcomp :
        (idleTriAlgorithm.program.toAlgorithm triInstance.a triInstance.b 1).compute
          (idleTriConf t i).2
          ((triSystem triInstance.a triInstance.b 1 (Fin idleTriAlgorithm.colours)
            idleTriAlgorithm.program.robots).look adv (fun j => (idleTriConf t j).1) i)
          = ((idleTriConf t i).2, ⟨0, by decide⟩, .stay) := rfl
    have hpos : (step (triSystem triInstance.a triInstance.b 1
        (Fin idleTriAlgorithm.colours) idleTriAlgorithm.program.robots)
        (idleTriAlgorithm.program.toAlgorithm triInstance.a triInstance.b 1)
        active adv (idleTriConf t) i).1.1 = (idleTriConf t i).1.1 := by
      rw [step_active_position _ _ _ _ _ hi, hcomp]
      simp [triSystem, Graphs.triSystem]
    have hlight : (step (triSystem triInstance.a triInstance.b 1
        (Fin idleTriAlgorithm.colours) idleTriAlgorithm.program.robots)
        (idleTriAlgorithm.program.toAlgorithm triInstance.a triInstance.b 1)
        active adv (idleTriConf t) i).1.2 = (idleTriConf t i).1.2 := by
      rw [step_active_light _ _ _ _ _ hi, hcomp]
      rfl
    have hstate : (step (triSystem triInstance.a triInstance.b 1
        (Fin idleTriAlgorithm.colours) idleTriAlgorithm.program.robots)
        (idleTriAlgorithm.program.toAlgorithm triInstance.a triInstance.b 1)
        active adv (idleTriConf t) i).2 = (idleTriConf t i).2 := by
      rw [step_active _ _ _ _ _ hi, hcomp]
    have h : (step (triSystem triInstance.a triInstance.b 1
        (Fin idleTriAlgorithm.colours) idleTriAlgorithm.program.robots)
        (idleTriAlgorithm.program.toAlgorithm triInstance.a triInstance.b 1)
        active adv (idleTriConf t) i) = idleTriConf t i := by
      apply Prod.ext
      · apply Prod.ext
        · exact hpos
        · exact hlight
      · exact hstate
    exact h
  · exact step_inactive _ _ _ _ _ hi

/-- The **execution** of the idle algorithm on the triangular grid. -/
def idleTriExec (φ : ℕ) :
    TriRobotProgram.Execution idleTriAlgorithm.program triInstance.a triInstance.b
      triInstance.ha triInstance.hb φ where
  conf := idleTriConf
  sched := idleTriSched
  adv := fun _ => idleTriAdv
  step_eq := by
    intro t
    funext i
    rw [show idleTriConf (t + 1) i = idleTriConf t i from rfl]
    exact (idleTri_step (idleTriSched t) idleTriAdv t i).symm

/-- The idle execution on the triangular grid starts from the **initial configuration the
idle program prescribes**. -/
theorem idleTriExec_initial (φ : ℕ) :
    (idleTriExec φ).conf 0 =
      idleTriAlgorithm.program.initialConfig triInstance.a triInstance.b
        triInstance.ha triInstance.hb φ := by
  funext i
  rfl

/-- The idle execution on the triangular grid starts from the **start configuration of every
start policy**. -/
theorem idleTriExec_start (s : StartPolicy) (φ : ℕ) :
    (idleTriExec φ).conf 0 = idleTriAlgorithm.program.startConfig s triInstance φ := by
  funext i
  cases s <;> rfl

/-- The robot of the idle execution on the triangular grid stands on the first node of the
grid in every round: it never moves. -/
theorem idleTriExec_conf (φ : ℕ) (t : ℕ) (r : Fin idleTriAlgorithm.program.robots) :
    ((idleTriExec φ).conf t r).1.1 = (⟨0, by decide⟩, ⟨0, by decide⟩) := rfl

/-- The second node of the triangular grid is never visited by the idle execution. -/
theorem idleTriExec_not_visit (φ : ℕ) (t : ℕ) (r : Fin idleTriAlgorithm.program.robots) :
    ((idleTriExec φ).conf t r).1.1 ≠ (⟨1, by decide⟩, ⟨0, by decide⟩) := by
  rw [idleTriExec_conf]
  intro h
  have hval := congrArg (fun p => p.1.1) h
  have hval' : (0 : ℕ) = 1 := by
    simpa only [Prod.fst, Prod.snd, Fin.val_mk] using hval
  omega

/-- The **perpetual goal** of the family `exploration-luminous` fails on the idle
execution on the triangular grid. -/
theorem idleTriExec_not_perpetualGoal (φ : ℕ) :
    ¬ Survey.ExplorationLuminous.PerpetualGoal (idleTriExec φ).conf := by
  intro h
  obtain ⟨t, ht, r, hr⟩ := h (⟨1, by decide⟩, ⟨0, by decide⟩) 0
  exact idleTriExec_not_visit φ t r hr

/-- The **terminating goal** of the family `exploration-luminous` fails on the
idle execution on the triangular grid. -/
theorem idleTriExec_not_terminatingGoal (φ : ℕ) :
    ¬ Survey.ExplorationLuminous.TerminatingGoal (idleTriExec φ).conf (fun _ => True) := by
  intro h
  obtain ⟨hexpl, -⟩ := h
  obtain ⟨t, r, ht⟩ := hexpl (⟨1, by decide⟩, ⟨0, by decide⟩)
  exact idleTriExec_not_visit φ t r ht

/-- The **terminating goal** of the family `oblivious-exploration` fails on the
idle execution on the triangular grid. -/
theorem idleTriExec_not_obliviousTerminating (φ : ℕ) :
    ¬ Survey.ObliviousExploration.TerminatingGoal (idleTriExec φ).conf := by
  intro h
  obtain ⟨hexpl, -⟩ := h
  obtain ⟨t, ⟨r, ht⟩⟩ := hexpl (⟨1, by decide⟩, ⟨0, by decide⟩)
  exact idleTriExec_not_visit φ t r ht

/-- The robots of the idle execution on the triangular grid never collide: there is only one
of them. -/
theorem idleTriExec_runExclusive (φ : ℕ) : runExclusive (idleTriExec φ).toRelaxed := by
  intro t i j hne
  have hk : idleTriAlgorithm.program.robots = 1 := rfl
  have hil : i.val < idleTriAlgorithm.program.robots := i.isLt
  have hjl : j.val < idleTriAlgorithm.program.robots := j.isLt
  have hieq : i = j := Fin.ext (by omega)
  intro h
  exact hne hieq

/-- The **exclusive perpetual goal** of the family `oblivious-exploration` fails
on the idle execution on the triangular grid. -/
theorem idleTriExec_not_exclusivePerpetual (φ : ℕ) :
    ¬ Survey.ObliviousExploration.ExclusivePerpetualGoal (idleTriExec φ).conf
      (runExclusive (idleTriExec φ).toRelaxed) := by
  intro h
  obtain ⟨hinf, -⟩ := h
  obtain ⟨t', ht', hr⟩ :=
    hinf (⟨0, by decide⟩ : Fin idleTriAlgorithm.program.robots)
      (⟨1, by decide⟩, ⟨0, by decide⟩) 0
  have hne : ((idleTriExec φ).conf t' (⟨0, by decide⟩ : Fin idleTriAlgorithm.program.robots)).1.1
      ≠ (⟨1, by decide⟩, ⟨0, by decide⟩) :=
    idleTriExec_not_visit φ t' ⟨0, by decide⟩
  exact absurd hr hne

/-- The idle robot **follows the algorithm** in every round on the triangular grid: it is a
correct robot, and it never crashes. -/
theorem idleTriExec_followsStep (φ : ℕ) (t : ℕ) (i : Fin idleTriAlgorithm.program.robots) :
    (idleTriExec φ).toRelaxed.FollowsStep t i := by
  show (idleTriExec φ).conf (t + 1) i
    = step (triSystem triInstance.a triInstance.b 1 (Fin idleTriAlgorithm.colours)
        idleTriAlgorithm.program.robots)
      (idleTriAlgorithm.program.toAlgorithm triInstance.a triInstance.b 1)
      (idleTriSched t) (idleTriAdv) (idleTriConf t) i
  rw [show (idleTriExec φ).conf (t + 1) i = idleTriConf (t + 1) i from rfl,
    show idleTriConf (t + 1) i = idleTriConf t i from rfl]
  exact (idleTri_step (idleTriSched t) idleTriAdv t i).symm

/-- The **crash data** of the idle execution on the triangular grid: no robot crashes. -/
noncomputable def idleTriCrashData (φ : ℕ) : CrashData (idleTriExec φ).toRelaxed :=
  emptyCrashData (idleTriExec φ).toRelaxed (idleTriExec_followsStep φ)

/-- The **environment** of the idle execution on the triangular grid satisfies every set of
axes: the frames are rotations (so they are allowed even with a common
chirality), there is a single robot (so the robots are exclusive), and no robot
crashes. -/
theorem idleTriExec_env (axes : GraphRobotAxes) (φ : ℕ) (hφ : φ = axes.visibility.range) :
    triEnv (ha := triInstance.ha) (hb := triInstance.hb) axes (idleTriExec φ).toRelaxed := by
  subst hφ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i hchir
    have hfr : (idleTriExec axes.visibility.range).toRelaxed.adv t i =
        Graphs.TriFrame.identity := rfl
    rw [hfr]
    rfl
  · intro hexcl t i j hne
    have hk : idleTriAlgorithm.program.robots = 1 := rfl
    have hil : i.val < idleTriAlgorithm.program.robots := i.isLt
    have hjl : j.val < idleTriAlgorithm.program.robots := j.isLt
    have hieq : i = j := Fin.ext (by omega)
    intro h
    exact hne hieq
  · intro hnone t i
    exact idleTriExec_followsStep axes.visibility.range t i
  · intro hcrash
    exact ⟨idleTriCrashData axes.visibility.range,
      by simp [idleTriCrashData, emptyCrashData, AtMostFaulty]⟩
  · intro hweak
    exact ⟨∅, by simp [AtMostFaulty], fun t i _ => idleTriExec_followsStep axes.visibility.range t i⟩
  · intro hstrong
    exact ⟨∅, by simp [AtMostFaulty], fun t i _ => idleTriExec_followsStep axes.visibility.range t i⟩
  · intro _ t i
    rfl

/-- The schedule of the idle execution on the triangular grid satisfies the predicate of
**every** scheduler: with one robot, the schedule in which every robot acts in
every round is fully synchronous, semi-synchronous and sequential. -/
theorem idleTriExec_sched (axes : GraphRobotAxes) :
    Scheduler.holds axes.scheduler (idleTriExec axes.visibility.range) := by
  cases axes with
  | mk scheduler _ visibility _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases scheduler with
    | fsync =>
      show ExecUnder IsFSync (idleTriExec visibility.range)
      intro t
      rfl
    | ssync =>
      show ExecUnder IsSSync (idleTriExec visibility.range)
      refine ⟨fun _ => ⟨⟨0, by decide⟩, Set.mem_univ _⟩, fun _ t => ⟨t, le_rfl, Set.mem_univ _⟩⟩
    | sequential =>
      show ExecUnder IsSequential (idleTriExec visibility.range)
      have hk : idleTriAlgorithm.program.robots = 1 := rfl
      refine ⟨fun t => ⟨⟨0, by decide⟩, ?_⟩, fun _ t => ⟨t, le_rfl, Set.mem_univ _⟩⟩
      simp only [idleTriExec, idleTriSched, triInstance]
      ext x
      simp only [Set.mem_univ, true_iff]
      have hx : x.val < 1 := x.isLt
      exact Fin.ext (by omega)
    | async =>
      haveI : Nonempty (Fin idleTriAlgorithm.program.robots) := ⟨⟨0, by decide⟩⟩
      refine ⟨?_, ?_⟩
      · intro a t
        refine ⟨t, le_rfl, ?_⟩
        simp [idleTriExec, idleTriSched]
      · exact AsyncRun.of_fair (idleTriExec visibility.range) (by
          intro a t
          refine ⟨t, le_rfl, ?_⟩
          simp [idleTriExec, idleTriSched])

/-- The goal of the two exploration families fails on the idle execution on the
grid. -/
theorem triGoal_idle_fails (axes : GraphRobotAxes) (family : GraphRobotFamily)
    (kind : GoalKind) (φ : ℕ) :
    ¬ triGoal (ha := triInstance.ha) (hb := triInstance.hb) axes family kind
      (idleTriExec φ).toRelaxed := by
  match family, kind with
  | .explorationLuminous, .terminating => exact idleTriExec_not_obliviousTerminating φ
  | .explorationLuminous, .perpetual =>
    intro h
    have hgoal := h (idleTriCrashData φ) (by simp [idleTriCrashData, emptyCrashData, AtMostFaulty])
    have halive : ∀ t r, r ∉ (idleTriCrashData φ).crashed ∨ (idleTriCrashData φ).crashAt r > t := by
      intro t r
      exact Or.inl (by simp [idleTriCrashData, emptyCrashData])
    have hper : Survey.ExplorationLuminous.PerpetualGoal (idleTriExec φ).conf :=
      (Survey.ExplorationLuminous.perpetualGoalWithCrashes_of_alive (idleTriExec φ).conf
        (fun t r => r ∉ (idleTriCrashData φ).crashed ∨ (idleTriCrashData φ).crashAt r > t)
        halive).mp hgoal
    exact idleTriExec_not_perpetualGoal φ hper
  | .explorationLuminous, .both => exact fun h => idleTriExec_not_obliviousTerminating φ h.1
  | .explorationLuminous, .exclusivePerpetual => exact fun h => h.elim
  | .obliviousExploration, .terminating => exact idleTriExec_not_obliviousTerminating φ
  | .obliviousExploration, .exclusivePerpetual => exact idleTriExec_not_exclusivePerpetual φ
  | .obliviousExploration, .both => exact fun h => idleTriExec_not_obliviousTerminating φ h.1
  | .obliviousExploration, .perpetual => exact fun h => h.elim
  | .ringDeployment, _ => exact fun h => h.elim

/-- The **task** of the two exploration families on a triangular grid fails for the algorithm
that does nothing. -/
theorem triTask_idle_fails (family : GraphRobotFamily) (kind : GoalKind)
    (axes : GraphRobotAxes) :
    ¬ triTask axes family kind idleTriAlgorithm triInstance := by
  intro h
  have hP := idleTriExec_sched axes
  have henv := idleTriExec_env axes axes.visibility.range rfl
  have hinit := idleTriExec_start axes.start axes.visibility.range
  exact triGoal_idle_fails axes family kind axes.visibility.range
    (h (idleTriExec axes.visibility.range).toRelaxed hinit henv
      ((Scheduler.holdsRun_toRelaxed _ _).mpr hP))

/-! ## The model is not vacuous -/

/-- **The identity frame is one of the rotations of the ring**: the robots that
agree on the clockwise direction may use it ([Bramas2023Chirality]). -/
theorem Graphs.ringIdentity_mem_rotations (n : ℕ) (hn : 2 ≤ n) :
    Graphs.Frame.identity (Graphs.RingGraph n) ∈ Graphs.ringRotations n hn := by
  intro x
  simp [Graphs.Frame.identity_apply]

/-- The **program** that does nothing: every robot stays where it is and never
changes its light.  It places its single robot on the first node of the ring. -/
def idleGraphProgram : GraphRobotProgram 1 1 where
  robots := 1
  initPos := fun _ hn _ => ⟨0, by omega⟩
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ s _ => (s, ⟨0, by decide⟩, .stay)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ => ⟨rfl, rfl⟩

/-- The **algorithm** that does nothing.  It is the algorithm that does not meet
the goal of the exploration families, since the robots never leave the node they
start on. -/
def idleProgram : GraphRobotAlgorithm where
  colours := 1
  states := 1
  program := idleGraphProgram

/-- The idle algorithm is admissible for every set of axes: it has a light with a
single colour and a single state, that is, no light and no memory at all. -/
theorem idleAlgorithm_admissible (axes : GraphRobotAxes) :
    idleProgram.Admissible axes := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by decide, rfl⟩

/-- An instance of the exploration families: a ring of three nodes.  The robot
that walks on it is the one of the algorithm, and it starts where the algorithm
says. -/
def ringInstance : GraphRobotInstance where
  n := 3
  hn := by decide
  start := fun _ _ => ⟨0, by decide⟩

/-- The configurations of the **execution of the idle algorithm** on the
instance: the robot stands on the first node for ever. -/
def idleConf :
    ℕ → Configuration
      (graphSystem ringInstance.n ringInstance.hn 1 (Fin idleProgram.colours) idleProgram.program.robots)
      (Fin idleProgram.states) :=
  fun _ i => ((idleProgram.program.initPos ringInstance.n ringInstance.hn i, ⟨0, by decide⟩),
    ⟨0, by decide⟩)

/-- The schedule of the execution of the idle algorithm: every round is fully
synchronous. -/
def idleSched : RoundSchedule (Fin idleProgram.program.robots) := fun _ => Set.univ

/-- The adversary of the execution of the idle algorithm: every robot uses the
frame that leaves the ring as it is labelled, which is a rotation and hence
allowed under the common chirality as well. -/
def idleAdv : Fin idleProgram.program.robots → Graphs.Frame (RobotRing ringInstance.n) :=
  fun _ => Graphs.Frame.identity (RobotRing ringInstance.n)

/-- **The idle program never moves**: whatever the schedule and the adversary,
the configuration of the idle robots is unchanged by a round. -/
theorem idleGraph_step (active : Set (Fin idleProgram.program.robots))
    (adv : (graphSystem ringInstance.n ringInstance.hn 1 (Fin idleProgram.colours)
      idleProgram.program.robots).Adv) (t : ℕ) (i : Fin idleProgram.program.robots) :
    step (graphSystem ringInstance.n ringInstance.hn 1 (Fin idleProgram.colours) idleProgram.program.robots)
      (idleProgram.program.toAlgorithm ringInstance.n ringInstance.hn 1)
      active adv (idleConf t) i = idleConf t i := by
  by_cases hi : i ∈ active
  · have hcomp :
        (idleProgram.program.toAlgorithm ringInstance.n ringInstance.hn 1).compute
          (idleConf t i).2
          ((graphSystem ringInstance.n ringInstance.hn 1 (Fin idleProgram.colours)
            idleProgram.program.robots).look adv (fun j => (idleConf t j).1) i)
          = ((idleConf t i).2, ⟨0, by decide⟩, .stay) := rfl
    have hpos : (step (graphSystem ringInstance.n ringInstance.hn 1 (Fin idleProgram.colours)
        idleProgram.program.robots) (idleProgram.program.toAlgorithm ringInstance.n ringInstance.hn 1)
        active adv (idleConf t) i).1.1 = (idleConf t i).1.1 := by
      rw [step_active_position _ _ _ _ _ hi, hcomp]
      simp [graphSystem, Graphs.robotSystem]
    have hlight : (step (graphSystem ringInstance.n ringInstance.hn 1 (Fin idleProgram.colours)
        idleProgram.program.robots) (idleProgram.program.toAlgorithm ringInstance.n ringInstance.hn 1)
        active adv (idleConf t) i).1.2 = (idleConf t i).1.2 := by
      rw [step_active_light _ _ _ _ _ hi, hcomp]
      rfl
    have hstate : (step (graphSystem ringInstance.n ringInstance.hn 1 (Fin idleProgram.colours)
        idleProgram.program.robots) (idleProgram.program.toAlgorithm ringInstance.n ringInstance.hn 1)
        active adv (idleConf t) i).2 = (idleConf t i).2 := by
      rw [step_active _ _ _ _ _ hi, hcomp]
    have h : (step (graphSystem ringInstance.n ringInstance.hn 1 (Fin idleProgram.colours)
        idleProgram.program.robots) (idleProgram.program.toAlgorithm ringInstance.n ringInstance.hn 1)
        active adv (idleConf t) i) = (idleConf t i) := by
      apply Prod.ext
      · apply Prod.ext
        · exact hpos
        · exact hlight
      · exact hstate
    exact h
  · exact step_inactive _ _ _ _ _ hi

/-- The **execution** of the idle algorithm on the instance, with the given
visibility range: the robot stands on the first node for ever, and every round
is fully synchronous. -/
def idleExec (φ : ℕ) :
    GraphRobotProgram.Execution idleProgram.program ringInstance.n ringInstance.hn φ where
  conf := idleConf
  sched := idleSched
  adv := fun _ => idleAdv
  step_eq := by
    intro t
    funext i
    rw [show idleConf (t + 1) i = idleConf t i from rfl]
    exact (idleGraph_step (idleSched t) idleAdv t i).symm

/-- The idle execution starts from the **initial configuration the idle program
prescribes**: the instance fixes neither the team nor the start. -/
theorem idleExec_initial (φ : ℕ) :
    (idleExec φ).conf 0 = idleProgram.program.initialConfig ringInstance.n ringInstance.hn φ := by
  funext i
  rfl

/-- The idle execution starts from the **start configuration of every start
policy**: the program's placement and the instance's coincide. -/
theorem idleExec_start (s : StartPolicy) (φ : ℕ) :
    (idleExec φ).conf 0 = idleProgram.program.startConfig s ringInstance φ := by
  funext i
  cases s <;> rfl

/-- The robot of the idle execution stands on the first node of the ring in
every round: it never moves. -/
theorem idleExec_conf (φ : ℕ) (t : ℕ) (r : Fin idleProgram.program.robots) :
    ((idleExec φ).conf t r).1.1 = ⟨0, by decide⟩ := rfl

/-- The second node of the ring is never visited by the idle execution. -/
theorem idleExec_not_visit (φ : ℕ) (t : ℕ) (r : Fin idleProgram.program.robots) :
    ((idleExec φ).conf t r).1.1 ≠ ⟨1, by decide⟩ := by
  rw [idleExec_conf]
  intro h
  have hval : (0 : ℕ) = 1 := congrArg Fin.val h
  omega

/-- The **perpetual goal** of the family `exploration-luminous` fails on the
idle execution: the second node of the ring is never visited. -/
theorem idleExec_not_perpetualGoal (φ : ℕ) :
    ¬ Survey.ExplorationLuminous.PerpetualGoal (idleExec φ).conf := by
  intro h
  obtain ⟨t, ht, r, hr⟩ := h ⟨1, by decide⟩ 0
  exact idleExec_not_visit φ t r hr

/-- The **terminating goal** of the family `exploration-luminous` fails on the
idle execution: the second node of the ring is never visited. -/
theorem idleExec_not_terminatingGoal (φ : ℕ) :
    ¬ Survey.ExplorationLuminous.TerminatingGoal (idleExec φ).conf (fun _ => True) := by
  intro h
  obtain ⟨hexpl, -⟩ := h
  obtain ⟨t, r, ht⟩ := hexpl ⟨1, by decide⟩
  exact idleExec_not_visit φ t r ht

/-- The **terminating goal** of the family `oblivious-exploration` fails on the
idle execution: the second node of the ring is never visited. -/
theorem idleExec_not_obliviousTerminating (φ : ℕ) :
    ¬ Survey.ObliviousExploration.TerminatingGoal (idleExec φ).conf := by
  intro h
  obtain ⟨hexpl, -⟩ := h
  obtain ⟨t, ⟨r, ht⟩⟩ := hexpl ⟨1, by decide⟩
  exact idleExec_not_visit φ t r ht

/-- The robots of the idle execution never collide: there is only one of them. -/
theorem idleExec_runExclusive (φ : ℕ) : runExclusive (idleExec φ).toRelaxed := by
  intro t i j hne
  have hk : idleProgram.program.robots = 1 := rfl
  have hil : i.val < idleProgram.program.robots := i.isLt
  have hjl : j.val < idleProgram.program.robots := j.isLt
  have hieq : i = j := Fin.ext (by omega)
  intro h
  exact hne hieq

/-- The **exclusive perpetual goal** of the family `oblivious-exploration` fails
on the idle execution: the second node of the ring is never visited. -/
theorem idleExec_not_exclusivePerpetual (φ : ℕ) :
    ¬ Survey.ObliviousExploration.ExclusivePerpetualGoal (idleExec φ).conf
      (runExclusive (idleExec φ).toRelaxed) := by
  intro h
  obtain ⟨hinf, -⟩ := h
  obtain ⟨t', ht', hr⟩ := hinf ⟨0, by decide⟩ ⟨1, by decide⟩ 0
  have hne : ((idleExec φ).conf t' (⟨0, by decide⟩ : Fin idleProgram.program.robots)).1.1 ≠ ⟨1, by decide⟩ :=
    idleExec_not_visit φ t' ⟨0, by decide⟩
  exact absurd hr hne

/-- The idle robot **follows the algorithm** in every round: it is a correct
robot, and it never crashes. -/
theorem idleExec_followsStep (φ : ℕ) (t : ℕ) (i : Fin idleProgram.program.robots) :
    (idleExec φ).toRelaxed.FollowsStep t i := by
  show (idleExec φ).conf (t + 1) i
    = step (graphSystem ringInstance.n ringInstance.hn 1 (Fin idleProgram.colours)
        idleProgram.program.robots)
      (idleProgram.program.toAlgorithm ringInstance.n ringInstance.hn 1)
      (idleSched t) (idleAdv) (idleConf t) i
  rw [show (idleExec φ).conf (t + 1) i = idleConf (t + 1) i from rfl,
    show idleConf (t + 1) i = idleConf t i from rfl]
  exact (idleGraph_step (idleSched t) idleAdv t i).symm

/-- The **crash data** of the idle execution: no robot crashes. -/
def idleCrashData (φ : ℕ) : CrashData (idleExec φ).toRelaxed :=
  emptyCrashData (idleExec φ).toRelaxed (idleExec_followsStep φ)

/-- The **environment** of the idle execution satisfies every set of axes: the
frames are rotations (so they are allowed even with a common chirality), there
is a single robot (so the robots are exclusive), and no robot crashes. -/
theorem idleExec_env (axes : GraphRobotAxes) (φ : ℕ) (hφ : φ = axes.visibility.range) :
    graphEnv axes (idleExec φ).toRelaxed := by
  subst hφ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i hchir
    have hfr : (idleExec axes.visibility.range).toRelaxed.adv t i =
        Graphs.Frame.identity (RobotRing ringInstance.n) := rfl
    rw [hfr]
    simp only [Graphs.RingChirality.Allowed]
    exact Graphs.ringIdentity_mem_rotations ringInstance.n ringInstance.hn
  · intro hexcl t i j hne
    have hk : idleProgram.program.robots = 1 := rfl
    have hil : i.val < idleProgram.program.robots := i.isLt
    have hjl : j.val < idleProgram.program.robots := j.isLt
    have hieq : i = j := Fin.ext (by omega)
    intro h
    exact hne hieq
  · intro hnone t i
    exact idleExec_followsStep axes.visibility.range t i
  · intro hcrash
    exact ⟨idleCrashData axes.visibility.range,
      by simp [idleCrashData, emptyCrashData, AtMostFaulty]⟩
  · intro hweak
    exact ⟨∅, by simp [AtMostFaulty], fun t i _ => idleExec_followsStep axes.visibility.range t i⟩
  · intro hstrong
    exact ⟨∅, by simp [AtMostFaulty], fun t i _ => idleExec_followsStep axes.visibility.range t i⟩

/-- The goal of the two exploration families fails on the idle execution, for
every value of the goal axis. -/
theorem graphGoal_idle_fails (axes : GraphRobotAxes) (family : GraphRobotFamily)
    (kind : GoalKind) (φ : ℕ) :
    ¬ graphGoal axes family kind (idleExec φ).toRelaxed := by
  match family, kind with
  | .explorationLuminous, .terminating => exact idleExec_not_obliviousTerminating φ
  | .explorationLuminous, .perpetual =>
    intro h
    have hgoal := h (idleCrashData φ) (by simp [idleCrashData, emptyCrashData, AtMostFaulty])
    have halive : ∀ t r, r ∉ (idleCrashData φ).crashed ∨ (idleCrashData φ).crashAt r > t := by
      intro t r
      exact Or.inl (by simp [idleCrashData, emptyCrashData])
    have hper : Survey.ExplorationLuminous.PerpetualGoal (idleExec φ).conf :=
      (Survey.ExplorationLuminous.perpetualGoalWithCrashes_of_alive (idleExec φ).conf
        (fun t r => r ∉ (idleCrashData φ).crashed ∨ (idleCrashData φ).crashAt r > t)
        halive).mp hgoal
    exact idleExec_not_perpetualGoal φ hper
  | .explorationLuminous, .both => exact fun h => idleExec_not_obliviousTerminating φ h.1
  | .explorationLuminous, .exclusivePerpetual => exact fun h => h.elim
  | .obliviousExploration, .terminating => exact idleExec_not_obliviousTerminating φ
  | .obliviousExploration, .exclusivePerpetual => exact idleExec_not_exclusivePerpetual φ
  | .obliviousExploration, .both => exact fun h => idleExec_not_obliviousTerminating φ h.1
  | .obliviousExploration, .perpetual => exact fun h => h.elim
  | .ringDeployment, _ => exact fun h => h.elim

/-- The idle execution satisfies the constraint of **every** scheduler: with one
robot, the schedule in which every robot acts in every round is fully
synchronous, semi-synchronous and sequential, and it is **fair**, so the
execution is the trace of a fair asynchronous execution -- the `async` value of
the axis (`AsyncRun.of_fair`). -/
theorem idleExec_sched (axes : GraphRobotAxes) :
    Scheduler.holds axes.scheduler (idleExec axes.visibility.range) := by
  cases axes with
  | mk scheduler _ visibility _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases scheduler with
    | fsync =>
      show ExecUnder IsFSync (idleExec visibility.range)
      intro t
      rfl
    | ssync =>
      show ExecUnder IsSSync (idleExec visibility.range)
      refine ⟨fun _ => ⟨⟨0, by decide⟩, Set.mem_univ _⟩, fun _ t => ⟨t, le_rfl, Set.mem_univ _⟩⟩
    | sequential =>
      show ExecUnder IsSequential (idleExec visibility.range)
      have hk : idleProgram.program.robots = 1 := rfl
      refine ⟨fun t => ⟨⟨0, by decide⟩, ?_⟩, fun _ t => ⟨t, le_rfl, Set.mem_univ _⟩⟩
      simp only [idleExec, idleSched, ringInstance]
      ext x
      simp only [Set.mem_univ, true_iff]
      have hx : x.val < 1 := x.isLt
      exact Fin.ext (by omega)
    | async =>
      haveI : Nonempty (Fin idleProgram.program.robots) := ⟨⟨0, by decide⟩⟩
      refine ⟨?_, ?_⟩
      · intro a t
        refine ⟨t, le_rfl, ?_⟩
        simp [idleExec, idleSched]
      · exact AsyncRun.of_fair (idleExec visibility.range) (by
          intro a t
          refine ⟨t, le_rfl, ?_⟩
          simp [idleExec, idleSched])

/-- The **task** of the two exploration families fails for the algorithm that
does nothing: the robots never leave the node they start on. -/
theorem graphTask_idle_fails (family : GraphRobotFamily) (kind : GoalKind)
    (axes : GraphRobotAxes) :
    ¬ graphTask axes family kind idleProgram ringInstance := by
  intro h
  have hP := idleExec_sched axes
  have henv := idleExec_env axes axes.visibility.range rfl
  have hinit := idleExec_start axes.start axes.visibility.range
  exact graphGoal_idle_fails axes family kind axes.visibility.range
    (h (idleExec axes.visibility.range).toRelaxed hinit henv
      ((Scheduler.holdsRun_toRelaxed _ _).mpr hP))

/-- The **program** of the robots on a circle that does nothing. -/
def idleCircleProgram : CircleProgram 1 1 where
  robots := 2
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ _ s _ => (s, ⟨0, by decide⟩, 0)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ _ => ⟨rfl, rfl⟩

/-- The **algorithm** of the robots on a circle that does nothing. -/
def idleCircleAlgorithm : CircleAlgorithm where
  colours := 1
  states := 1
  program := idleCircleProgram

/-- The idle algorithm of the circle is admissible for every set of axes. -/
theorem idleCircleAlgorithm_admissible (axes : GraphRobotAxes) :
    idleCircleAlgorithm.Admissible axes := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by decide, rfl⟩

/-- **Adding the origin to a point of the circle gives the point back**: the
robots that do not move stay where they are. -/
theorem circle_add_origin (L : ℝ) (x : AddCircle L) : x + ((0 : ℝ) : AddCircle L) = x := by
  simp

/-- An instance of the family `ring-deployment`: a circle of length one, and the
placement the adversary chooses: the two robots that walk on it start at the
same point. -/
def circleInstance : CircleInstance where
  L := 1
  hL := by norm_num
  start := fun _ _ => ((0 : ℝ) : AddCircle (1 : ℝ))

/-- The assembled model has **an algorithm and an instance**. -/
theorem assemble_nonempty (axes : GraphRobotAxes) (goal : GraphRobotGoal) :
    Nonempty (assemble axes goal).Algo ∧ Nonempty (assemble axes goal).World := by
  cases goal with
  | mk family kind measure =>
    cases family with
    | explorationLuminous =>
      unfold assemble buildModel
      cases htop : axes.topology with
      | grid =>
        exact ⟨⟨idleGridAlgorithm, idleGridAlgorithm_admissible axes⟩, ⟨gridInstance⟩⟩
      | torus =>
        exact ⟨⟨idleTorusAlgorithm, idleTorusAlgorithm_admissible axes⟩, ⟨torusInstance⟩⟩
      | triangular =>
        exact ⟨⟨idleTriAlgorithm, idleTriAlgorithm_admissible axes⟩, ⟨triInstance⟩⟩
      | _ =>
        exact ⟨⟨idleProgram, idleAlgorithm_admissible axes⟩, ⟨ringInstance⟩⟩
    | obliviousExploration =>
      unfold assemble buildModel
      cases htop : axes.topology with
      | grid =>
        exact ⟨⟨idleGridAlgorithm, idleGridAlgorithm_admissible axes⟩, ⟨gridInstance⟩⟩
      | torus =>
        exact ⟨⟨idleTorusAlgorithm, idleTorusAlgorithm_admissible axes⟩, ⟨torusInstance⟩⟩
      | triangular =>
        exact ⟨⟨idleTriAlgorithm, idleTriAlgorithm_admissible axes⟩, ⟨triInstance⟩⟩
      | _ =>
        exact ⟨⟨idleRingProgram⟩, ⟨obliviousRingInstance3⟩⟩
    | ringDeployment =>
      exact ⟨⟨idleCircleAlgorithm, idleCircleAlgorithm_admissible axes⟩, ⟨circleInstance⟩⟩

/-- The assembled model of the two exploration families is **not vacuous**: the
goal of the family is false of the algorithm that does nothing, on the instance
of the family.

The model of the family `ring-deployment` is assembled as well (with the
survey's own goal, read on the positions of an execution), but the failure of
its goal for the algorithm that does nothing is not proved here: the step of the
circle's system is the addition on the circle, and the computation of that
addition is not settled in this file. -/
theorem assemble_goal_fails_for_the_idle_algorithm (axes : GraphRobotAxes)
    (goal : GraphRobotGoal) (hfam : goal.family ≠ .ringDeployment) :
    ∃ alg : (assemble axes goal).Algo, ∃ w : (assemble axes goal).World,
      ¬ (assemble axes goal).goal alg w := by
  cases goal with
  | mk family kind measure =>
    cases family with
    | explorationLuminous =>
      unfold assemble buildModel
      cases htop : axes.topology with
      | grid =>
        exact ⟨⟨idleGridAlgorithm, idleGridAlgorithm_admissible axes⟩, gridInstance,
          gridTask_idle_fails .explorationLuminous kind axes⟩
      | torus =>
        exact ⟨⟨idleTorusAlgorithm, idleTorusAlgorithm_admissible axes⟩, torusInstance,
          torusTask_idle_fails .explorationLuminous kind axes⟩
      | triangular =>
        exact ⟨⟨idleTriAlgorithm, idleTriAlgorithm_admissible axes⟩, triInstance,
          triTask_idle_fails .explorationLuminous kind axes⟩
      | _ =>
        exact ⟨⟨idleProgram, idleAlgorithm_admissible axes⟩, ringInstance,
          graphTask_idle_fails .explorationLuminous kind axes⟩
    | obliviousExploration =>
      unfold assemble buildModel
      cases htop : axes.topology with
      | grid =>
        exact ⟨⟨idleGridAlgorithm, idleGridAlgorithm_admissible axes⟩, gridInstance,
          gridTask_idle_fails .obliviousExploration kind axes⟩
      | torus =>
        exact ⟨⟨idleTorusAlgorithm, idleTorusAlgorithm_admissible axes⟩, torusInstance,
          torusTask_idle_fails .obliviousExploration kind axes⟩
      | triangular =>
        exact ⟨⟨idleTriAlgorithm, idleTriAlgorithm_admissible axes⟩, triInstance,
          triTask_idle_fails .obliviousExploration kind axes⟩
      | _ =>
        exact ⟨idleRingProgram, obliviousRingInstance3,
          obliviousRingTask_idle_fails axes kind⟩
    | ringDeployment => exact absurd rfl hfam



/-! ## The asynchronous semantics of the variants

The `async` value of the scheduler axis is the one value whose semantics is not
a condition on the round schedule alone: the executions of an asynchronous
variant are the **asynchronous** ones -- the events, with the fairness -- and
the *frozen* execution, the one in which nobody is ever activated, is **not**
among them.

The two theorems below are the sanity checks of that semantics: the
asynchronous executions are not empty, and the frozen one is excluded. -/

/-- **An asynchronous execution in which all the robots are activated exists**:
the asynchronous expansion of the idle execution is **fair** -- every robot
looks, computes and moves infinitely often -- so it is an execution in which
the robots act.

What it rules out: that the asynchronous semantics of the model is *vacuous* --
that there is no execution at all in which the robots act, and that the model
of an asynchronous variant has no execution to say anything about. -/
theorem graphAsync_execution_exists (φ : ℕ) :
    ∃ (ae : Async.AsyncExecution
        (graphSystem ringInstance.n ringInstance.hn φ (Fin idleProgram.colours)
          idleProgram.program.robots)
        (idleProgram.program.toAlgorithm ringInstance.n ringInstance.hn φ)),
      ae.Fair ∧ (∀ i, ∃ t, ae.ev t = .move i) := by
  haveI : Nonempty (Fin idleProgram.program.robots) := ⟨⟨0, by decide⟩⟩
  have hfair : (idleExec φ).toAsync.Fair := (idleExec φ).toAsync_fair (by
    intro a t
    refine ⟨t, le_rfl, ?_⟩
    simp [idleExec, idleSched])
  refine ⟨(idleExec φ).toAsync, hfair, ?_⟩
  intro i
  obtain ⟨hl, hc, hm⟩ := hfair i
  obtain ⟨t, ht, hev⟩ := hm 0
  exact ⟨t, hev⟩

/-- **The frozen execution of the model is not admitted**: the execution in which
nobody is ever activated -- the one the adversary chooses when the model leaves
the round schedule unconstrained -- does not satisfy the asynchronous
constraint of the model.

What it rules out: that the `async` value of the scheduler axis admits the
*frozen* execution, in which the configuration never changes.  Such an execution
is what makes every asynchronous obligation of the family vacuous: no
algorithm ever meets the goal, because the goal is about a run in which the
robots move, and the frozen run is the only one the model admits. -/
theorem graphAsync_frozen_not_admitted (φ : ℕ) :
    ¬ Scheduler.holds .async
      (frozenExecution (alg := idleProgram.program.toAlgorithm ringInstance.n ringInstance.hn φ)
        (idleProgram.program.initialConfig ringInstance.n ringInstance.hn φ)
        (fun _ => idleAdv)) := by
  haveI : Nonempty (Fin idleProgram.program.robots) := ⟨⟨0, by decide⟩⟩
  exact Scheduler.frozen_not_admitted _ _ _

/-- An instance of the family `ring-deployment`: a circle of length one, and
the placement of the adversary: the two robots of a team start at the origin. -/
def circleInstanceOne : CircleInstance where
  L := 1
  hL := by norm_num
  start := fun _ _ => ((0 : ℝ) : AddCircle (1 : ℝ))

/-- Another instance of the family `ring-deployment`: the same circle, and
another placement of the adversary: the two robots of a team start half a turn
apart. -/
noncomputable def circleInstanceHalf : CircleInstance where
  L := 1
  hL := by norm_num
  start := fun _ _ => ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

/-- **The instances of the model do not all share a start**: the two instances
`circleInstanceOne` and `circleInstanceHalf` are two instances of the family --
the same circle of length one -- and they place the robots of the same team of
two robots differently.  So a claim of the survey cannot be discharged by one
particular placement: the program has to cope with *every* placement the
instance admits, which is the content of the result of [Flocchini2008Deployment]
-- the robots are initially distributed arbitrarily on the ring.

What this rules out: a model in which the *program* chooses the start.  Every
program that meets the task would then have to start already uniformly
deployed -- the *frozen* execution, in which nobody ever acts, forces it -- and
the model could not say that the robots deploy themselves *from an arbitrary
configuration*. -/
theorem circle_instances_do_not_share_a_start :
    circleInstanceOne.start 2 ≠ circleInstanceHalf.start 2 := by
  intro h
  haveI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hne : ((0 : ℝ) : AddCircle (1 : ℝ)) ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    intro hh
    have h1 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (by norm_num) (by norm_num)).mp hh
    linarith
  exact hne (congrFun h (⟨0, by decide⟩))


/-! ## The two structural flaws are ruled out

Two properties of the model make the shape of the model fit the survey's
claims, and the theorems of this section are the ones that rule out their
opposites.

* **The team is a measure of the algorithm.**  The number of robots that walk
  on the ring is the measure `agents` of the algorithm, and the initial
  configuration is the one of the variant's start policy (S5: the program's
  `GraphRobotProgram.initPos` when designated, the instance's otherwise).  No
  instance of the family fixes the team, so an algorithm with a team of its own has an instance to work on, at
  every admissible size.  A model in which the *instance* fixed the team would
  refute every claim of the survey for the shape of the model alone.
* **The crash budget is a parameter of the variant.**  The number `f` of the
  robots that may crash is the field `crashes` of the axes, and the environment
  and the goal read it from there.  A fault-free variant has budget `0` (the
  field `faultsConsistent` says so, and it is a field of the axes, so that the
  environment of a fault-free variant is never empty).  A model in which the
  *instance* carried the budget would let an instance ask for a crash in a
  fault-free variant. -/

/-- The goal of the family `exploration-luminous`: perpetual exploration, scored
by the number of robots and the number of colours. -/
def explorationLuminousFamilyGoal : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The goal of the family `oblivious-exploration`: terminating exploration,
scored by the number of robots and the total number of moves. -/
def obliviousExplorationFamilyGoal : GraphRobotGoal where
  family := .obliviousExploration
  goal := .terminating
  measure := .robotsAndMoves

/-- The goal of the family `ring-deployment`: uniform deployment, scored by the
time and the number of colours. -/
def ringDeploymentFamilyGoal : GraphRobotGoal where
  family := .ringDeployment
  goal := .terminating
  measure := .timeAndColours

/-- **The measure `agents` of the model of the rings is the team of the
algorithm**: the number of robots an algorithm uses is a measure of the
algorithm, and not of the instance. -/
theorem graphModel_agents_is_the_team (axes : GraphRobotAxes) (family : GraphRobotFamily)
    (kind : GoalKind) (alg : { alg : GraphRobotAlgorithm // alg.Admissible axes }) :
    (graphModel axes family kind).agents alg = alg.1.team := rfl

/-- **The measure `agents` of the model of the circle is the team of the
algorithm**: the number of robots an algorithm uses is a measure of the
algorithm, and not of the instance. -/
theorem circleModel_agents_is_the_team (axes : GraphRobotAxes)
    (alg : { alg : CircleAlgorithm // alg.Admissible axes }) :
    (circleModel axes).agents alg = alg.1.team := rfl

/-- **The assembled model has the measure of the model it is built from**: the
team of an algorithm of the assembled model is the number of robots its program
declares (`graphModel_agents_is_the_team`, `circleModel_agents_is_the_team`). -/
theorem assemble_team_is_the_measure_of_the_algorithm (axes : GraphRobotAxes)
    (goal : GraphRobotGoal) :
    (assemble axes goal).agents = (buildModel axes goal).agents := rfl

/-- **The team of an instance is `0`**: the instance of the rings says nothing
about the robots that walk on it. -/
theorem graphModel_team_is_zero (axes : GraphRobotAxes) (family : GraphRobotFamily)
    (kind : GoalKind) (w : GraphRobotInstance) :
    (graphModel axes family kind).team w = 0 := rfl

/-- **The team of the model is the constant function `0`**: the instances of the
families say nothing about the robots that walk on them -- the team is the
measure `agents` of the algorithm (`graphModel_agents_is_the_team`). -/
theorem assemble_team_is_the_constant_zero (axes : GraphRobotAxes) (goal : GraphRobotGoal) :
    (assemble axes goal).team = fun _ => 0 := by
  cases goal with
  | mk family kind measure =>
    cases family with
    | explorationLuminous =>
      unfold assemble buildModel
      cases htop : axes.topology <;> rfl
    | obliviousExploration =>
      unfold assemble buildModel
      cases htop : axes.topology <;> rfl
    | ringDeployment => rfl

/-- **The team of an instance of the assembled model is `0`**: the instance says
nothing about the robots that walk on it -- the team is the measure `agents` of
the algorithm. -/
theorem assemble_team_of_an_instance_is_zero (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (w : (assemble axes goal).World) : (assemble axes goal).team w = 0 :=
  congrFun (assemble_team_is_the_constant_zero axes goal) w

/-- **The team of an instance of the circle is `0`**: the instance says nothing
about the robots that walk on it. -/
theorem circleModel_team_is_zero (axes : GraphRobotAxes) (w : CircleInstance) :
    (circleModel axes).team w = 0 := rfl

/-- **Instances exist for the algorithm's team, at every admissible size.**

For the two exploration families the admissible sizes are the sizes `n ≥ 2` of
the ring, and for the family `ring-deployment` they are the lengths `L > 0` of
the circle.  The instance says nothing about the team, so *every* algorithm has
an instance to work on, at *every* admissible size: a claim of the survey is
not vacuous for want of instances.  (The instance does not depend on the
algorithm -- that is the content of the theorem: the instance carries a
placement for a team of every size.)

What this rules out: a model in which the instance fixes the team -- the first
flaw.  Such a model has no instance for an algorithm whose team differs from
the one of the instances, and every claim of the survey is then false for the
shape of the model alone, and not because of anything the survey says. -/
theorem assemble_has_an_instance_at_every_admissible_size (axes : GraphRobotAxes)
    (goal : GraphRobotGoal) :
    (∀ _alg : (assemble axes goal).Algo, Nonempty (assemble axes goal).World) ∧
    (goal.family = .ringDeployment →
      ∀ L : ℝ, 0 < L → ∃ w : CircleInstance, w.L = L) ∧
    (goal.family ≠ .ringDeployment → axes.topology = .ring →
      ∀ n : ℕ, 2 ≤ n → ∃ w : GraphRobotInstance, w.n = n) ∧
    (goal.family ≠ .ringDeployment → axes.topology = .grid →
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∃ w : GridRobotInstance, w.a = a ∧ w.b = b) ∧
    (goal.family ≠ .ringDeployment → axes.topology = .torus →
      ∀ m n : ℕ, 3 ≤ m → 3 ≤ n → ∃ w : TorusRobotInstance, w.m = m ∧ w.n = n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _alg
    exact (assemble_nonempty axes goal).2
  · intro h L hL
    exact ⟨⟨L, hL, fun _ _ => ((0 : ℝ) : AddCircle L)⟩, rfl⟩
  · intro h htop n hn
    exact ⟨⟨n, hn, fun _ _ => ⟨0, by omega⟩⟩, rfl⟩
  · intro h htop a b ha hb
    exact ⟨⟨a, b, ha, hb, fun _ _ => (⟨0, by omega⟩, ⟨0, by omega⟩)⟩, ⟨rfl, rfl⟩⟩
  · intro h htop m n hm hn
    exact ⟨⟨m, n, hm, hn, fun _ _ => (⟨0, by omega⟩, ⟨0, by omega⟩)⟩, ⟨rfl, rfl⟩⟩

/-- **Instances exist at every admissible size of the triangular grid**: for the two
exploration families on a triangular grid, every number of columns and every column
length of at least three has an instance, whatever the algorithm's team is.  (The
statement of `assemble_has_an_instance_at_every_admissible_size` for the other
topologies.) -/
theorem assemble_has_an_instance_at_every_triangular_size (axes : GraphRobotAxes)
    (goal : GraphRobotGoal) (hfam : goal.family ≠ .ringDeployment)
    (htop : axes.topology = .triangular) :
    ∀ a b : ℕ, 3 ≤ a → 3 ≤ b →
      ∃ w : TriRobotInstance, w.a = a ∧ w.b = b := by
  intro a b ha hb
  exact ⟨⟨a, b, ha, hb, fun _ _ => (⟨0, by omega⟩, ⟨0, by omega⟩)⟩, ⟨rfl, rfl⟩⟩

/-- **A fault-free variant has no crash budget**: the budget of a variant is a
field of its axes, and the axes say that a variant without faults has budget
`0`.  This is what rules out the second flaw -- the budget being a property of
the instance: the budget of the variant is `0` whatever the instance is, and
the environment of a fault-free variant is never empty (which would make every
claim of the variant vacuously true). -/
theorem GraphRobotAxes.faultFree_has_no_budget (axes : GraphRobotAxes)
    (h : axes.faults = .none) : axes.crashes = 0 :=
  axes.faultsConsistent h

/-- **The crash budget is read from the axes**: the environment of an execution
of a crash-tolerant variant allows at most `axes.crashes` crashed robots.  The
budget is not read from the instance -- the instance says nothing about the
faults. -/
theorem graphEnv_reads_the_budget_from_the_axes {c K : ℕ} {p : GraphRobotProgram c K}
    {n : ℕ} {hn : 2 ≤ n} {φ : ℕ} (axes : GraphRobotAxes)
    (e : GraphRobotProgram.Run p n hn φ) (hcrash : axes.faults = .crash)
    (henv : graphEnv axes e) : CrashFaults axes.crashes e :=
  henv.2.2.2.1 hcrash

/-- A **program with three robots and two colours**: the team and the colours of
the result of [Ooshita2022Ring] (§2: three robots with a light of two colours
explore a ring for ever).  The robots stay where they are: what the theorem
below needs is that such a program *is* a program of the model. -/
def threeTwoProgram : GraphRobotProgram 2 1 where
  robots := 3
  initPos := fun n hn i => ⟨i.val % n, Nat.mod_lt _ (by omega)⟩
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ s _ => (s, ⟨0, by decide⟩, .stay)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ => ⟨rfl, rfl⟩

/-- The **algorithm with three robots and two colours**. -/
def threeTwoAlgorithm : GraphRobotAlgorithm where
  colours := 2
  states := 1
  program := threeTwoProgram

/-- **The claim of [Ooshita2022Ring] is not refuted by the shape of the model**:
the model of the family `exploration-luminous` *admits* an algorithm with three
robots and two colours -- the team and the colours of the result -- so that the
claim of the survey is a claim about an algorithm the model has.

What this rules out: a model in which no algorithm with the team and the
colours of a known result exists -- the shape of the model would then refute
the result of the survey for the shape alone, and not because of anything the
survey says. -/
theorem explorationLuminous_admits_three_robots_two_colours (axes : GraphRobotAxes)
    (haxes : axes.memory = .both) :
    ∃ alg : (graphModel axes .explorationLuminous .perpetual).Algo,
      (graphModel axes .explorationLuminous .perpetual).agents alg = 3 ∧
        (graphModel axes .explorationLuminous .perpetual).colours alg = 2 := by
  refine ⟨⟨threeTwoAlgorithm, ⟨?_, ?_, rfl⟩⟩, rfl, rfl⟩
  · intro h
    rw [haxes] at h
    exact absurd h (by decide)
  · intro _
    decide

/-- **The model of the variant `ring-fsync-perpetual` admits an algorithm with
three robots and two colours**: the model of the survey's variant -- the ring,
FSYNC, perpetual, with a full light -- is the model of the result of
[Ooshita2022Ring], and it admits the team and the colours of that result.

What this rules out: a model in which no algorithm with the team and the
colours of a known result exists -- the shape of the model would then refute
the result of the survey for the shape alone, and not because of anything the
survey says. -/
theorem model_ring_fsync_perpetual_admits_three_robots_two_colours :
    ∃ alg : (assemble ringFsyncPerpetualAxes ringFsyncPerpetualGoal).Algo,
      (assemble ringFsyncPerpetualAxes ringFsyncPerpetualGoal).agents alg = 3 ∧
        (assemble ringFsyncPerpetualAxes ringFsyncPerpetualGoal).colours alg = 2 := by
  refine ⟨⟨threeTwoAlgorithm, ⟨?_, ?_, rfl⟩⟩, rfl, rfl⟩
  · intro h
    exact absurd h (by decide)
  · intro _
    decide

/-- A **program with `k` robots and one colour**: the team of any algorithm, and
no light at all. -/
def graphProgramOfTeam (k : ℕ) : GraphRobotProgram 1 1 where
  robots := k
  initPos := fun n hn i => ⟨i.val % n, Nat.mod_lt _ (by omega)⟩
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ s _ => (s, ⟨0, by decide⟩, .stay)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ => ⟨rfl, rfl⟩

/-- The **algorithm with `k` robots and one colour**. -/
def graphAlgorithmOfTeam (k : ℕ) : GraphRobotAlgorithm where
  colours := 1
  states := 1
  program := graphProgramOfTeam k

/-- **The model of the family `oblivious-exploration` admits an algorithm with
any team**: the team is a measure of the algorithm, and the model does not
restrict it.  What this rules out: a model that refutes a claim of the survey
because it has no algorithm with the team of the claim. -/
theorem obliviousExploration_admits_any_team (axes : GraphRobotAxes) (k : ℕ) :
    ∃ alg : (graphModel axes .obliviousExploration .terminating).Algo,
      (graphModel axes .obliviousExploration .terminating).agents alg = k := by
  refine ⟨⟨graphAlgorithmOfTeam k, ⟨?_, ?_, rfl⟩⟩, rfl⟩
  · intro _
    exact ⟨rfl, rfl⟩
  · intro _
    simp [graphAlgorithmOfTeam]

/-- A **program of the circle with `k` robots**. -/
def circleProgramOfTeam (k : ℕ) : CircleProgram 1 1 where
  robots := k
  init := ⟨0, by decide⟩
  initLight := ⟨0, by decide⟩
  compute := fun _ _ s _ => (s, ⟨0, by decide⟩, 0)
  stopped := fun _ => True
  staysWhenStopped := fun _ _ _ _ _ => ⟨rfl, rfl⟩

/-- The **algorithm of the circle with `k` robots**. -/
def circleAlgorithmOfTeam (k : ℕ) : CircleAlgorithm where
  colours := 1
  states := 1
  program := circleProgramOfTeam k

/-- **The model of the family `ring-deployment` admits an algorithm with any
team**: the team is a measure of the algorithm, and the model does not
restrict it.  What this rules out: a model that refutes a claim of the survey
because it has no algorithm with the team of the claim. -/
theorem ringDeployment_admits_any_team (axes : GraphRobotAxes) (k : ℕ) :
    ∃ alg : (assemble axes ringDeploymentFamilyGoal).Algo,
      (assemble axes ringDeploymentFamilyGoal).agents alg = k := by
  refine ⟨⟨circleAlgorithmOfTeam k, ⟨?_, ?_, rfl⟩⟩, rfl⟩
  · intro _
    exact ⟨rfl, rfl⟩
  · intro _
    simp [circleAlgorithmOfTeam]


/-! ## The inclusions between the values of the axes -/

/-- **The fully synchronous scheduler is included in the semi-synchronous one**:
the fully synchronous executions are among the semi-synchronous ones, so an
algorithm that works under SSYNC works under FSYNC (`IsFSync.isSSync`). -/
theorem fsync_isSSync_exec {ι : Type*} [Nonempty ι] {sys : System ι} {S : Type}
    {alg : Algorithm sys S} {e : Execution sys alg} (h : ExecUnder IsFSync e) :
    ExecUnder IsSSync e :=
  IsFSync.isSSync h

/-- **A robot that sees further sees everything a nearer-sighted robot sees**:
the view at range `φ'` determines the view at range `φ` when `φ ≤ φ'`
(`Graphs.HopView.determines_of_le`). -/
theorem visibility_determines {a b : Visibility} (h : a.range ≤ b.range)
    (c : ℕ) (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (adv : Fin k → Graphs.Frame (RobotRing n)) (conf : Fin k → Fin n × Fin c) (i : Fin k) :
    (Graphs.hopView (RobotRing n) (Graphs.ringDist_isHopDistance n hn) a.range adv conf i).visible ⊆
      (Graphs.hopView (RobotRing n) (Graphs.ringDist_isHopDistance n hn) b.range adv conf i).visible :=
  Graphs.hopView_visible_mono (G := RobotRing n) (d := Graphs.ringDist_isHopDistance n hn)
    h adv conf i

/-- **The robots with a common chirality are among those without one**: the
frames the adversary may use with a common chirality are among the frames it may
use without one (`Graphs.RingChirality.allowed_common_le_none`). -/
theorem chirality_common_le_none (n : ℕ) (hn : 2 ≤ n) :
    Graphs.RingChirality.Allowed n hn .common ⊆ Graphs.RingChirality.Allowed n hn .none :=
  Graphs.RingChirality.allowed_common_le_none n hn

end MobilityMatters.Assemble.GraphRobots
