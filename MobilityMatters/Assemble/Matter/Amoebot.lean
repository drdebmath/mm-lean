module

public import MobilityMatters.Assemble.Matter.Amoebot.Base
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement
public import MobilityMatters.Assemble.Matter.Assumptions.Goal
public import MobilityMatters.Formalization.TeamFromInstance.Construction

@[expose] public section

/-!
# Programmable matter: the assembler of the amoebot families

The model of a variant of an amoebot family, **composed from the meanings of its own
assumptions** (the split of the engine by assumption, 13 Nov 2026,
`ownscratch/assumption-split-matter/inventory.md`).  A variant gives a `Parts`: one meaning per
axis the engine reads (orientation, scheduler, activation, memory, shape, connectivity, movement)
and the goal of its family; the assembler matches on no value of any axis.  The axes record and
the goal record only name the variant (`assumptions := axesToAssumptions axes goal`).

The construction is in two steps.  `Parts.readings` flattens the parts into the `Readings` the
model is built from (the admissible programs, the environment of a run, the initial shape, the
connectivity and movement conditions, the task, the task at a step, the input condition), and
`modelOf` builds the fixed-team model from readings; `modelTOf` the team-from-instance model and
`restrictedOf` its restriction to the family's inputs.  The old engine's models are the same
builders at the old engine's readings (`Assemble/Matter/SplitCheck.lean`), so the equality of a
composed model with the old one is an equality of readings.

The semantics is the old engine's (`Assemble/Matter.lean`, `Assemble/MatterTeam.lean`, kept as
the reference): the team is a measure of the fixed-team algorithm and the instance's in the
team-from-instance model, the model class is fault-free, the time is the least uniform bound in
activation epochs.  The **moves** (task 113, 17 Nov 2026) are a second measure, `Model.moves`:
the least uniform bound on the expansions and contractions of all particles over every admitted
run (`Readings.moves`); the generator states the survey's `moves` rows on `Model.onMoves`.
-/

namespace MobilityMatters.Assemble.Matter.Amoebot

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-! ## The parts and the readings -/

/-- The **parts** of an amoebot variant: the meaning of each assumption the engine reads, and the
goal of the family. -/
structure Parts where
  /-- the orientation (`Assumptions/Model/Orientation/<Value>.lean`) -/
  orientation : Assumptions.Model.Orientation.Meaning
  /-- the scheduler (`Assumptions/Model/Scheduler/<Value>.lean`) -/
  scheduler : Assumptions.Model.Scheduler.Meaning
  /-- the activation (`Assumptions/Family/ScatteringAmoebots/Activation/<Value>.lean`) -/
  activation : Assumptions.Family.ScatteringAmoebots.Activation.Meaning
  /-- the memory (`Assumptions/Model/Memory/<Value>.lean`) -/
  memory : Assumptions.Model.Memory.Meaning
  /-- the initial shape (`Assumptions/Model/Shape/<Value>.lean`) -/
  shape : Assumptions.Model.Shape.Meaning
  /-- the connectivity (`Assumptions/Model/Connectivity/<Value>.lean`) -/
  connectivity : Assumptions.Model.Connectivity.Meaning
  /-- the movement (`Assumptions/Family/LeaderElectionAmoebots/Movement/<Value>.lean`) -/
  movement : Assumptions.Family.LeaderElectionAmoebots.Movement.Meaning
  /-- the goal of the family (`Assumptions/Goal/<Family>.lean`) -/
  goal : Assumptions.Goal.Meaning

/-- The **readings** the amoebot model is built from (all binders explicit). -/
structure Readings where
  /-- the programs the model allows -/
  adm : (k q : ℕ) → MatterProgram k q → Prop
  /-- the environment of a run -/
  env : (n : ℕ) → (S : Type) → (alg : Algorithm (amoebaSystem (Fin n)) S) →
    Execution (amoebaSystem (Fin n)) alg → Prop
  /-- the initial shapes -/
  shape : Set Node → Prop
  /-- the connectivity condition on a run, given the program's endpoint -/
  conn : ℕ → (ℕ → Set Node) → Prop
  /-- the movement condition on a run -/
  mov : (ι : Type) → (ℕ → ι → Amp) → Prop
  /-- the family's task -/
  task : (k q : ℕ) → (p : MatterProgram k q) → (w : MatterInstance) →
    Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n) → Prop
  /-- the family's task at a step -/
  taskAt : (k q : ℕ) → (p : MatterProgram k q) → (w : MatterInstance) →
    Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n) → ℕ → Prop
  /-- the family's input condition -/
  input : MatterInstance → Prop

/-- A program is **admissible** for the parts: it is written for a team of particles, and its
memory is the one of the variant. -/
def Admissible (P : Parts) {k q : ℕ} (p : MatterProgram k q) : Prop :=
  0 < p.particles ∧ P.memory.admissible p.init p.compute

/-- The **environment** of a run: the activation (under the scheduler) allows it, it is
fault-free (the model class has no faults), and the local orientations of every round are
allowed by the orientation. -/
def env (P : Parts) {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) : Prop :=
  P.activation.run P.scheduler e ∧ MatterFaults.holdsRun 0 e ∧
    (∀ t, P.orientation.holds (e.adv t))

/-- The readings of the parts. -/
def Parts.readings (P : Parts) : Readings where
  adm _ _ p := Admissible P p
  env _ _ _ e := env P e
  shape S := P.shape.holds S
  conn T S := P.connectivity.holds T S
  mov _ occ := P.movement.holds occ
  task _ _ p w e := P.goal.task p w e
  taskAt _ _ p w e T := P.goal.taskAt p w e T
  input w := P.goal.input w

/-! ## The moves of a run -/

/-- The number of **moves** in the round `t` of a run: the particles whose occupied nodes change
from `t` to `t + 1`.  A particle that expands into an empty neighbour and a particle that contracts
into one of its two nodes each perform one move; a handover is two moves, the contraction of the
pulling particle and the expansion of the pulled one.  This is the papers' work, "the total number
of contraction and expansion operations" ([DiLuna2020Shape], §2; [Derakhshandeh2015Leader], p. 23),
the reading of the shape-formation goal's `moved`; it is not `Matter.Moves` (`Matter/LCM.lean`),
which counts actions that the engine may disable.  (Task 113, 17 Nov 2026.) -/
noncomputable def roundMoves {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    ((e.conf (t + 1) i).1.1).occupied ≠ ((e.conf t i).1.1).occupied).card

/-- The number of moves in the first `T` rounds of a run. -/
noncomputable def movesUpTo {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, roundMoves e t

/-! ## Reachability, correctness and time, over readings -/

namespace Readings

variable (R : Readings)

/-- **Successful-run reachability**: some allowed initialized run satisfies the connectivity,
the movement and the task (the old `MatterGoal.holds`). -/
def holds {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance) : Prop :=
  ∃ (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)),
    e.conf 0 = initialConfiguration (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)
      (fun i => w.init i) ∧
    R.env _ _ _ e ∧
    R.shape (w.occupied) ∧
    R.conn p.bound (fun t => occupiedNodes (fun i => (e.conf t i).1.1)) ∧
    R.mov _ (fun t i => (e.conf t i).1.1) ∧
    R.task _ _ p w e

/-- An initialized run allowed by the environment (the old `MatterGoal.runAdmissible`). -/
def runAdmissible {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) : Prop :=
  e.conf 0 = initialConfiguration (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)
      (fun i => w.init i) ∧ R.env _ _ _ e

/-- **Universal correctness** (the old `MatterGoal.solves`). -/
def solves {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance) : Prop :=
  (∃ e, R.runAdmissible p w e) ∧
    ∀ e, R.runAdmissible p w e →
      R.conn p.bound (fun t => occupiedNodes (fun i => (e.conf t i).1.1)) ∧
      R.mov _ (fun t i => (e.conf t i).1.1) ∧
        R.task _ _ p w e

/-- A success has occurred by the given engine step (the old `MatterDoneBy`). -/
def DoneBy {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) (T : ℕ) : Prop :=
  ∃ t ≤ T, R.taskAt _ _ p w e t

/-- Every admitted run exists, succeeds, and has succeeded by every endpoint of `m` epochs (the
old `MatterTimeBound`). -/
def TimeBound {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance) (m : ℕ) : Prop :=
  (∃ e, R.runAdmissible p w e) ∧
  ∀ e, R.runAdmissible p w e →
    (∃ T, R.DoneBy p w e T) ∧
    ∀ T, MatterEpochs e.sched m 0 T → R.DoneBy p w e T

/-- The least uniform epoch bound, with zero outside the admitted domain or when there is no
bound (the old `matterTime`). -/
noncomputable def time {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance) : ℕ := by
  classical
  exact if w.n = p.particles ∧ R.shape w.occupied ∧ w.PhysicallyValid then
    if h : ∃ m, R.TimeBound p w m then Nat.find h else 0
  else 0

theorem time_le {k q : ℕ} {p : MatterProgram k q} {w : MatterInstance} {m : ℕ}
    (h : R.TimeBound p w m) : R.time p w ≤ m := by
  classical
  unfold time
  split_ifs with ha hb
  · exact Nat.find_min' hb h
  · omega
  · omega

/-- Every admitted run exists and makes at most `m` moves in all (over the whole run, as the
sources' algorithms stop moving: [DiLuna2020Shape], §2, "no particle ever contracts or expands after
that stage").  The move bound of the model (task 113), parallel to `TimeBound`. -/
def MoveBound {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance) (m : ℕ) : Prop :=
  (∃ e, R.runAdmissible p w e) ∧
  ∀ e, R.runAdmissible p w e → ∀ T, movesUpTo e T ≤ m

/-- The least uniform move bound, with zero outside the admitted domain or when there is no
bound (`Model.moves`; the rounds stay the time measure `time`). -/
noncomputable def moves {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance) : ℕ := by
  classical
  exact if w.n = p.particles ∧ R.shape w.occupied ∧ w.PhysicallyValid then
    if h : ∃ m, R.MoveBound p w m then Nat.find h else 0
  else 0

theorem moves_le {k q : ℕ} {p : MatterProgram k q} {w : MatterInstance} {m : ℕ}
    (h : R.MoveBound p w m) : R.moves p w ≤ m := by
  classical
  unfold moves
  split_ifs with ha hb
  · exact Nat.find_min' hb h
  · omega
  · omega

/-- A universally correct solver supplies a successful run whenever the instance satisfies the
shape condition. -/
theorem solves_implies_holds {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (hsolve : R.solves p w) (hshape : R.shape w.occupied) : R.holds p w := by
  obtain ⟨e, he⟩ := hsolve.1
  obtain ⟨hconn, hmovement, htask⟩ := hsolve.2 e he
  exact ⟨e, he.1, he.2, hshape, hconn, hmovement, htask⟩

end Readings

/-! ## The models, over readings -/

/-- The algorithms of readings: a program with its numbers of states and orientations (the old
`MatterAlgorithm`). -/
abbrev AlgoOf (R : Readings) : Type := Σ k q : ℕ, { p : MatterProgram k q // R.adm k q p }

/-- The **fixed-team amoebot model** of readings (the old `amoebaModel`): the team is the
number of particles the program is written for. -/
noncomputable def modelOf (asm : Assumptions) (R : Readings) : Model where
  assumptions := asm
  World := MatterInstance
  Algo := AlgoOf R
  goal alg w := R.holds alg.2.2.1 w
  Solves alg w := R.solves alg.2.2.1 w
  team w := w.n
  size w := w.config.card
  edges _ := 0
  degree _ := 6
  agents alg := alg.2.2.1.particles
  teamAt _ w := w.n
  colours alg := alg.2.1
  bits alg _ := bits (S := Fin alg.1)
  time alg w := R.time alg.2.2.1 w
  timeBounded alg w := ∃ m, R.TimeBound alg.2.2.1 w m
  admits alg w := w.n = alg.2.2.1.particles ∧
    R.shape w.occupied ∧ w.PhysicallyValid
  moves alg w := R.moves alg.2.2.1 w
  movesBounded alg w := ∃ m, R.MoveBound alg.2.2.1 w m

/-- A program with fixed state and orientation alphabets, independent of the team (the old
`UniformMatterProgram`). -/
abbrev Uniform (R : Readings) : Type :=
  Σ k q : ℕ, {p : MatterProgram k q // R.adm k q p ∧ p.particles = 1}

/-- Readings whose admissible programs do not depend on the team they are written for, beyond
its being positive. -/
def Readings.SetParticles (R : Readings) : Prop :=
  ∀ (k q : ℕ) (p : MatterProgram k q), R.adm k q p → ∀ n, 0 < n →
    R.adm k q ({p with particles := n} : MatterProgram k q)

/-- Instantiate a uniform program at a count (the old `UniformMatterProgram.run`). -/
def Uniform.run {R : Readings} (hR : R.SetParticles) (u : Uniform R) (n : ℕ) : AlgoOf R :=
  ⟨u.1, u.2.1, {u.2.2.1 with particles := max 1 n},
    hR u.1 u.2.1 u.2.2.1 u.2.2.2.1 (max 1 n) (by omega)⟩

/-- The **team-from-instance amoebot model** of readings (the old `amoebaModelT`): one rule for
every positive team. -/
noncomputable def modelTOf (asm : Assumptions) (R : Readings) (hR : R.SetParticles) : Model :=
  (modelOf asm R).teamFromInstance (Uniform R) (Knowledge.nothing _)
    (fun u _ n => Uniform.run hR u n)

/-- The team-from-instance model **restricted to the family's inputs** (the old
`restrictedAmoebaModelT`). -/
noncomputable def restrictedOf (asm : Assumptions) (R : Readings) (hR : R.SetParticles) : Model :=
  { modelTOf asm R hR with
    admits := fun u w => (modelTOf asm R hR).admits u w ∧ R.input w }

/-! ## The models of the parts -/

/-- The admissible programs of parts do not depend on the team, beyond its being positive: the
memory reads only the initial state and the *Compute* phase. -/
theorem setParticles (P : Parts) : P.readings.SetParticles :=
  fun _ _ _ hp _ hn => ⟨hn, hp.2⟩

/-- The **fixed-team model** of a variant composed from its parts. -/
noncomputable def model (axes : MatterAxes) (goal : MatterGoal) (P : Parts) : Model :=
  modelOf (axesToAssumptions axes goal) P.readings

/-- The **team-from-instance model** of a variant composed from its parts. -/
noncomputable def modelT (axes : MatterAxes) (goal : MatterGoal) (P : Parts) : Model :=
  modelTOf (axesToAssumptions axes goal) P.readings (setParticles P)

/-- **The assembler of the amoebot families**: the team-from-instance model of the parts,
restricted to the inputs of the family's goal.  It matches on no value. -/
noncomputable def assembleT (axes : MatterAxes) (goal : MatterGoal) (P : Parts) : Model :=
  restrictedOf (axesToAssumptions axes goal) P.readings (setParticles P)

@[simp] theorem assembleT_assumptions (axes : MatterAxes) (goal : MatterGoal) (P : Parts) :
    (assembleT axes goal P).assumptions = axesToAssumptions axes goal := rfl

theorem assembleT_teamAt (axes : MatterAxes) (goal : MatterGoal) {P : Parts}
    (u : (assembleT axes goal P).Algo) (w : (assembleT axes goal P).World) :
    (assembleT axes goal P).teamAt u w = (assembleT axes goal P).team w := rfl

/-- When every instance is an input of the family (leader election), the assembled model is the
team-from-instance model itself. -/
theorem assembleT_eq_modelT (axes : MatterAxes) (goal : MatterGoal) (P : Parts)
    (hin : ∀ w, P.goal.input w) : assembleT axes goal P = modelT axes goal P := by
  have h : (fun u w => (modelT axes goal P).admits u w ∧ P.readings.input w) =
      (modelT axes goal P).admits := by
    funext u w
    exact propext (and_iff_left (hin w))
  have upd : ∀ (M : Model) (A : M.Algo → M.World → Prop), A = M.admits →
      ({ M with admits := A } : Model) = M := by
    intro M A hA
    subst hA
    rfl
  exact upd _ _ h

/-! ## Facts over the parts -/

/-- Under an atomic scheduler and an activation that keeps it atomic, every allowed run from a
physically valid instance stays physically valid (the old
`MatterGoal.runAdmissible_physicallyValid`, whose hypothesis `scheduler = strong ∨ sequential`
is the property `Atomic` of the scheduler's meaning; every activation value keeps it). -/
theorem runAdmissible_physicallyValid (P : Parts)
    (hs : P.scheduler.Atomic) (ha : P.activation.KeepsAtomic)
    {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n))
    (hw : w.PhysicallyValid) (he : P.readings.runAdmissible p w e) :
    ∀ t, (∀ i, ((e.conf t i).1.1).WellFormed) ∧
      Exclusive (fun i => (e.conf t i).1.1) := by
  have hpositions : (fun i => (e.conf 0 i).1.1) = w.init := by
    funext i
    rw [he.1]
    rfl
  apply Matter.Execution.physicallyValid_of_atMostOne (p.toAlgorithm w.n) (e := e)
    (ha P.scheduler hs e he.2.1)
  · simpa only [← hpositions] using hw.1
  · simpa only [← hpositions] using hw.2

/-- **There is an instance at every positive size** whose start is a line: a connected,
physically valid start (the old `amoebaModel_has_an_instance_at_every_admissible_size`, whose
`Shape.holds .holes` is `ConnectedShape`). -/
theorem exists_line_instance (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : MatterInstance, w.n = k ∧ ConnectedShape w.occupied ∧ w.PhysicallyValid := by
  refine ⟨lineInstance k, rfl, ?_, lineInstance_physicallyValid k⟩
  rw [lineInstance_occupied]
  exact lineNodes_connected k hk

/-- The instances the uniform model admits: a positive team, the shape, physical validity
(the old `amoebaModelT_admits`). -/
theorem modelT_admits (axes : MatterAxes) (goal : MatterGoal) (P : Parts)
    (u : (modelT axes goal P).Algo) (w : MatterInstance) :
    (modelT axes goal P).admits u w ↔
      0 < w.n ∧ P.shape.holds w.occupied ∧ w.PhysicallyValid := by
  change (w.n = max 1 w.n ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h, hs, hp⟩
    have : 1 ≤ w.n := by omega
    exact ⟨by omega, hs, hp⟩
  · rintro ⟨hn, hs, hp⟩
    exact ⟨Nat.max_eq_right (by omega) |>.symm, hs, hp⟩

/-- The instances the assembled model admits: those of the uniform model that are inputs of the
family. -/
theorem assembleT_admits (axes : MatterAxes) (goal : MatterGoal) (P : Parts)
    (u : (assembleT axes goal P).Algo) (w : MatterInstance) :
    (assembleT axes goal P).admits u w ↔
      (0 < w.n ∧ P.shape.holds w.occupied ∧ w.PhysicallyValid) ∧ P.goal.input w := by
  exact and_congr_left' (modelT_admits axes goal P u w)

/-! ## Uniform programs -/

/-- Forget the per-team count without changing the program (the old `uniformOfAlgorithm`). -/
def uniformOfAlgorithm {R : Readings} (hR : R.SetParticles) (a : AlgoOf R) : Uniform R :=
  ⟨a.1, a.2.1, {a.2.2.1 with particles := 1}, hR _ _ _ a.2.2.2 1 (by decide), rfl⟩

/-- Instantiation reverses forgetting at the original team, when the readings ask for a positive
team (the old `uniformOfAlgorithm_run`). -/
theorem uniformOfAlgorithm_run (P : Parts) (a : AlgoOf P.readings) :
    Uniform.run (setParticles P)
      (uniformOfAlgorithm (setParticles P) a) a.2.2.1.particles = a := by
  obtain ⟨k, q, p, hp⟩ := a
  have hn : 0 < p.particles := hp.1
  simp only [uniformOfAlgorithm, Uniform.run, Nat.max_eq_right (by omega : 1 ≤ p.particles)]

end MobilityMatters.Assemble.Matter.Amoebot
