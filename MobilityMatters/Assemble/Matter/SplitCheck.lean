module

public import MobilityMatters.Assemble.MatterTeam
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Centralised
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Direction
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Full
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm.Randomized
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Any
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.MayDisconnect
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Free
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.EventDriven
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.ThreeD
public import MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.TwoD
public import MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Rotation
public import MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Sliding
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.AlignmentAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.BridgingAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.CompressionAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ConvexHullAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.EnergyDistributionAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.HybridShapeFormation
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ScatteringAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.SeparationAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots

@[expose] public section

/-!
# The split of the programmable-matter engine by assumption: the checks

The old engine (`Assemble/Matter.lean`, `Assemble/MatterTeam.lean`) reads every axis by a `match`
on its value; the split (13 Nov 2026, `ownscratch/assumption-split-matter/inventory.md`) gives
every value its own file with its plain meaning, and composes the models from the meanings
(`Amoebot.lean`, `Centralised.lean`).  This file proves that nothing changed:

* **per value**: the meaning in its file is the old engine's reading at that value (`rfl`, but the
  memory, whose old reading carries the team conjunct, and the hybrid input, whose old reading is
  an equation on the value: by extensionality);
* **per assembler**: the old engine's models are the builders of `Amoebot.lean` at the old
  engine's readings (`rfl`), the old readings are the readings of the parts the old engine's
  values give (`oldReadings_eq`), so the old `assembleT` is the new one at those parts, for every
  axes and every family (`assembleT_eq_amoebot`, `assembleT_eq_amoebot_leaderElection`,
  `assembleT_eq_centralised`).

The per-variant equalities are generated: `SplitCheckVariants.lean`.  Nothing imports this file
but those and the root.
-/

namespace MobilityMatters.Assemble.Matter.SplitCheck

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.Assumptions

/-! ## The meaning of each value -/

/-- The meaning of a value of the orientation axis. -/
def orientationOf : Orientation → Assumptions.Model.Orientation.Meaning
  | .none => Assumptions.Model.Orientation.None.meaning
  | .chirality => Assumptions.Model.Orientation.Chirality.meaning
  | .direction => Assumptions.Model.Orientation.Direction.meaning
  | .full => Assumptions.Model.Orientation.Full.meaning

/-- The meaning of a value of the scheduler axis. -/
def schedulerOf : Scheduler → Assumptions.Model.Scheduler.Meaning
  | .weak => Assumptions.Model.Scheduler.Weak.meaning
  | .strong => Assumptions.Model.Scheduler.Strong.meaning
  | .sequential => Assumptions.Model.Scheduler.Sequential.meaning

/-- The meaning of a value of the activation axis. -/
def activationOf : Activation → Family.ScatteringAmoebots.Activation.Meaning
  | .adversarial => Family.ScatteringAmoebots.Activation.Adversarial.meaning
  | .eventDriven => Family.ScatteringAmoebots.Activation.EventDriven.meaning

/-- The meaning of a value of the memory axis. -/
def memoryOf : Memory → Assumptions.Model.Memory.Meaning
  | .oblivious => Assumptions.Model.Memory.Oblivious.meaning
  | .constant => Assumptions.Model.Memory.Constant.meaning

/-- The meaning of a value of the algorithm axis (not read by the engine). -/
def algorithmOf : Randomness → Assumptions.Model.Algorithm.Meaning
  | .deterministic => Assumptions.Model.Algorithm.Deterministic.meaning
  | .randomized => Assumptions.Model.Algorithm.Randomized.meaning

/-- The meaning of a value of the shape axis. -/
def shapeOf : Shape → Assumptions.Model.Shape.Meaning
  | .holes => Assumptions.Model.Shape.Holes.meaning
  | .simplyConnected => Assumptions.Model.Shape.SimplyConnected.meaning
  | .any => Assumptions.Model.Shape.Any.meaning

/-- The meaning of a value of the connectivity axis. -/
def connectivityOf : Connectivity → Assumptions.Model.Connectivity.Meaning
  | .connected => Assumptions.Model.Connectivity.Connected.meaning
  | .mayDisconnect => Assumptions.Model.Connectivity.MayDisconnect.meaning
  | .free => Assumptions.Model.Connectivity.Free.meaning

/-- The meaning of a value of the movement axis. -/
def movementOf : Movement → Family.LeaderElectionAmoebots.Movement.Meaning
  | .stationary => Family.LeaderElectionAmoebots.Movement.Stationary.meaning
  | .moving => Family.LeaderElectionAmoebots.Movement.Moving.meaning

/-- The meaning of a value of the space axis. -/
def spaceOf : Space → Family.HybridShapeFormation.Space.Meaning
  | .threeD => Family.HybridShapeFormation.Space.ThreeD.meaning
  | .twoD => Family.HybridShapeFormation.Space.TwoD.meaning

/-- The meaning of a value of the mechanism axis. -/
def mechanismOf : Mechanism → Family.CentralisedTransformations.Mechanism.Meaning
  | .rotation => Family.CentralisedTransformations.Mechanism.Rotation.meaning
  | .sliding => Family.CentralisedTransformations.Mechanism.Sliding.meaning

/-- The goal the old engine's `MatterTask` reads for the family `centralised-transformations` (a
branch the amoebot assembler never reaches: the family has a model of its own). -/
def centralisedNoGoal : Assumptions.Goal.Meaning where
  task _ _ _ := True
  taskAt _ _ _ _ := True
  input _ := True

/-- The goal of a family (the hybrid one reads the space). -/
def goalOf (f : MatterFamily) (s : Family.HybridShapeFormation.Space.Meaning) :
    Assumptions.Goal.Meaning :=
  match f with
  | .alignment => Assumptions.Goal.AlignmentAmoebots.meaning
  | .bridging => Assumptions.Goal.BridgingAmoebots.meaning
  | .centralisedTransformations => centralisedNoGoal
  | .coating => Assumptions.Goal.CoatingAmoebots.meaning
  | .compression => Assumptions.Goal.CompressionAmoebots.meaning
  | .convexHull => Assumptions.Goal.ConvexHullAmoebots.meaning
  | .energyDistribution => Assumptions.Goal.EnergyDistributionAmoebots.meaning
  | .hybridShapeFormation => Assumptions.Goal.HybridShapeFormation.meaning s
  | .leaderElection => Assumptions.Goal.LeaderElectionAmoebots.meaning
  | .scattering => Assumptions.Goal.ScatteringAmoebots.meaning
  | .separation => Assumptions.Goal.SeparationAmoebots.meaning
  | .shapeFormation => Assumptions.Goal.ShapeFormationAmoebots.meaning

/-! ## Each value is the old engine's reading -/

theorem orientation_holds (o : Orientation) {ι : Type} (adv : ι → LocalOrientation) :
    Orientation.holds o adv = (orientationOf o).holds adv := by
  cases o <;> rfl

theorem scheduler_run (s : Scheduler) {n : ℕ} {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg) :
    Scheduler.holdsRun s e = (schedulerOf s).run e := by
  cases s <;> rfl

theorem scheduler_activationRun_weak {ι : Type} (r : Run ι) :
    Scheduler.run .weak r = Assumptions.Model.Scheduler.Weak.activationRun r := rfl

theorem scheduler_activationRun_strong {ι : Type} (r : Run ι) :
    Scheduler.run .strong r = Assumptions.Model.Scheduler.Strong.activationRun r := rfl

theorem scheduler_activationRun_sequential {ι : Type} (r : Run ι) :
    Scheduler.run .sequential r = Assumptions.Model.Scheduler.Sequential.activationRun r := rfl

theorem activation_run (a : Activation) (s : Scheduler) {n : ℕ} {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg) :
    Activation.holdsRun a s e = (activationOf a).run (schedulerOf s) e := by
  cases a <;> cases s <;> rfl

/-- The old admissibility is the team conjunct and the memory's meaning (by extensionality: the
old reading of `constant` is the team conjunct alone). -/
theorem admissible_eq (axes : MatterAxes) {k q : ℕ} (p : MatterProgram k q) :
    p.Admissible axes = (0 < p.particles ∧ (memoryOf axes.memory).admissible p.init p.compute) := by
  unfold MatterProgram.Admissible
  cases axes.memory
  · rfl
  · exact propext ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem memory_rule_oblivious (View Act Q : Type) [Fintype Q] :
    Memory.rule .oblivious View Act Q = Assumptions.Model.Memory.Oblivious.rule View Act Q := rfl

theorem memory_rule_constant (View Act Q : Type) [Fintype Q] :
    Memory.rule .constant View Act Q = Assumptions.Model.Memory.Constant.rule View Act Q := rfl

theorem algorithm_rule (r : Randomness) (I O : Type) :
    Randomness.rule r I O = (algorithmOf r).rule I O := by
  cases r <;> rfl

theorem shape_holds (s : Shape) (S : Set Node) : Shape.holds s S = (shapeOf s).holds S := by
  cases s <;> rfl

theorem connectivity_holds (c : Connectivity) (T : ℕ) (S : ℕ → Set Node) :
    Connectivity.holds c T S = (connectivityOf c).holds T S := by
  cases c <;> rfl

theorem movement_holds (m : Movement) {ι : Type} (occ : ℕ → ι → Amp) :
    Movement.holds m occ = (movementOf m).holds occ := by
  cases m <;> rfl

theorem space_nodes (s : Space) : Space.nodes s = (spaceOf s).nodes := by
  cases s <;> rfl

/-- The old hybrid input (`axes.space = .twoD`) is the planarity of the space's meaning. -/
theorem space_planar (s : Space) : (s = .twoD) = (spaceOf s).planar := by
  cases s
  · exact propext ⟨fun h => Space.noConfusion h, fun h => False.elim h⟩
  · exact propext ⟨fun _ => trivial, fun _ => rfl⟩

theorem mechanism_move (m : Mechanism) : Mechanism.move m = (mechanismOf m).move := by
  cases m <;> rfl

theorem goal_task (f : MatterFamily) (s : Family.HybridShapeFormation.Space.Meaning)
    {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) :
    MatterTask f p w e = (goalOf f s).task p w e := by
  cases f <;> rfl

theorem goal_taskAt (f : MatterFamily) (s : Family.HybridShapeFormation.Space.Meaning)
    {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) (T : ℕ) :
    MatterTaskAt f p w e T = (goalOf f s).taskAt p w e T := by
  cases f <;> rfl

theorem goal_input (axes : MatterAxes) (f : MatterFamily) (w : MatterInstance) :
    familyInput axes f w = (goalOf f (spaceOf axes.space)).input w := by
  cases f <;> try rfl
  exact space_planar axes.space

/-! ## The old engine's models are the new builders at the old readings -/

/-- The **readings of the old engine** for the axes and the goal of a variant. -/
def oldReadings (axes : MatterAxes) (goal : MatterGoal) : Amoebot.Readings where
  adm _ _ p := p.Admissible axes
  env _ _ _ e := MatterEnv axes 0 e
  shape S := Shape.holds axes.shape S
  conn T S := Connectivity.holds axes.connectivity T S
  mov _ occ := Movement.holds axes.movement occ
  task _ _ p w e := MatterTask goal.family p w e
  taskAt _ _ p w e T := MatterTaskAt goal.family p w e T
  input w := familyInput axes goal.family w

theorem oldReadings_setParticles (axes : MatterAxes) (goal : MatterGoal) :
    (oldReadings axes goal).SetParticles :=
  fun _ _ p hp n hn => admissible_set_particles p hp n hn

theorem amoebaModel_eq (axes : MatterAxes) (goal : MatterGoal) :
    amoebaModel axes goal =
      Amoebot.modelOf (axesToAssumptions axes goal) (oldReadings axes goal) := rfl

theorem amoebaModelT_eq (axes : MatterAxes) (goal : MatterGoal) :
    amoebaModelT axes goal =
      Amoebot.modelTOf (axesToAssumptions axes goal) (oldReadings axes goal)
        (oldReadings_setParticles axes goal) := rfl

theorem restrictedAmoebaModelT_eq (axes : MatterAxes) (goal : MatterGoal) :
    restrictedAmoebaModelT axes goal =
      Amoebot.restrictedOf (axesToAssumptions axes goal) (oldReadings axes goal)
        (oldReadings_setParticles axes goal) := rfl

/-! ## The old readings are the readings of the parts of the old values -/

/-- The **parts the old engine's values give**: each slot is the meaning of the value in the
axes; the goal is the family's (the hybrid one with the space of the axes). -/
def partsOf (axes : MatterAxes) (goal : MatterGoal) : Amoebot.Parts where
  orientation := orientationOf axes.orientation
  scheduler := schedulerOf axes.scheduler
  activation := activationOf axes.activation
  memory := memoryOf axes.memory
  shape := shapeOf axes.shape
  connectivity := connectivityOf axes.connectivity
  movement := movementOf axes.movement
  goal := goalOf goal.family (spaceOf axes.space)

theorem env_eq (axes : MatterAxes) (goal : MatterGoal) {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (T : ℕ) :
    MatterEnv axes T e = Amoebot.env (partsOf axes goal) e := by
  unfold MatterEnv Amoebot.env
  rw [axes.faultsConsistent, activation_run]
  simp only [orientation_holds]
  rfl

theorem oldReadings_eq (axes : MatterAxes) (goal : MatterGoal) :
    oldReadings axes goal = (partsOf axes goal).readings := by
  unfold oldReadings Amoebot.Parts.readings
  congr 1
  · funext k q p
    exact admissible_eq axes p
  · funext n S alg e
    exact env_eq axes goal e 0
  · funext S
    exact shape_holds _ S
  · funext T S
    exact connectivity_holds _ T S
  · funext ι occ
    exact movement_holds _ occ
  · funext k q p w e
    exact goal_task _ _ p w e
  · funext k q p w e T
    exact goal_taskAt _ _ p w e T
  · funext w
    exact goal_input axes _ w

theorem restrictedOf_congr {asm : Formalization.Assumptions} {R₁ R₂ : Amoebot.Readings}
    (h : R₁ = R₂) (h₁ : R₁.SetParticles) (h₂ : R₂.SetParticles) :
    Amoebot.restrictedOf asm R₁ h₁ = Amoebot.restrictedOf asm R₂ h₂ := by
  subst h
  rfl

theorem modelTOf_congr {asm : Formalization.Assumptions} {R₁ R₂ : Amoebot.Readings}
    (h : R₁ = R₂) (h₁ : R₁.SetParticles) (h₂ : R₂.SetParticles) :
    Amoebot.modelTOf asm R₁ h₁ = Amoebot.modelTOf asm R₂ h₂ := by
  subst h
  rfl

/-- A restriction to inputs that every instance is is no restriction. -/
theorem restrictedOf_of_input {asm : Formalization.Assumptions} {R : Amoebot.Readings}
    (hR : R.SetParticles) (hin : ∀ w, R.input w) :
    Amoebot.restrictedOf asm R hR = Amoebot.modelTOf asm R hR := by
  have h : (fun u w => (Amoebot.modelTOf asm R hR).admits u w ∧ R.input w) =
      (Amoebot.modelTOf asm R hR).admits := by
    funext u w
    exact propext (and_iff_left (hin w))
  have upd : ∀ (M : Formalization.Model) (A : M.Algo → M.World → Prop), A = M.admits →
      ({ M with admits := A } : Formalization.Model) = M := by
    intro M A hA
    subst hA
    rfl
  exact upd _ _ h

/-- The old fixed-team model is the new one at the parts of the old values. -/
theorem amoebaModel_eq_model (axes : MatterAxes) (goal : MatterGoal) :
    amoebaModel axes goal = Amoebot.model axes goal (partsOf axes goal) := by
  rw [amoebaModel_eq, oldReadings_eq]
  rfl

/-- The old team-from-instance model is the new one at the parts of the old values. -/
theorem amoebaModelT_eq_modelT (axes : MatterAxes) (goal : MatterGoal) :
    amoebaModelT axes goal = Amoebot.modelT axes goal (partsOf axes goal) := by
  rw [amoebaModelT_eq]
  exact modelTOf_congr (oldReadings_eq axes goal) _ _

/-- The old universal correctness is the new one at the parts of the old values. -/
theorem solves_eq (axes : MatterAxes) (goal : MatterGoal) {k q : ℕ} (p : MatterProgram k q)
    (w : MatterInstance) :
    MatterGoal.solves axes goal p w = (partsOf axes goal).readings.solves p w := by
  show (oldReadings axes goal).solves p w = _
  rw [oldReadings_eq]

/-- The old epoch bound is the new one at the parts of the old values. -/
theorem timeBound_eq (axes : MatterAxes) (goal : MatterGoal) {k q : ℕ} (p : MatterProgram k q)
    (w : MatterInstance) (m : ℕ) :
    MatterTimeBound axes goal p w m = (partsOf axes goal).readings.TimeBound p w m := by
  show (oldReadings axes goal).TimeBound p w m = _
  rw [oldReadings_eq]

/-! ## The old values have the properties of their meanings -/

theorem schedulerOf_atomic {s : Scheduler} (h : s = .strong ∨ s = .sequential) :
    (schedulerOf s).Atomic := by
  rcases h with rfl | rfl
  · exact Assumptions.Model.Scheduler.Strong.atomic
  · exact Assumptions.Model.Scheduler.Sequential.atomic

theorem schedulerOf_admitsFairTraces {s : Scheduler} (h : s = .weak) :
    (schedulerOf s).AdmitsFairTraces := by
  subst h
  exact Assumptions.Model.Scheduler.Weak.admitsFairTraces

theorem activationOf_plain {a : Activation} (h : a = .adversarial) : (activationOf a).Plain := by
  subst h
  exact Family.ScatteringAmoebots.Activation.Adversarial.plain

theorem activationOf_keepsAtomic (a : Activation) : (activationOf a).KeepsAtomic := by
  cases a
  · exact Family.ScatteringAmoebots.Activation.Adversarial.keepsAtomic
  · exact Family.ScatteringAmoebots.Activation.EventDriven.keepsAtomic

theorem orientationOf_admitsAligned (o : Orientation) : (orientationOf o).AdmitsAligned := by
  cases o
  · exact Assumptions.Model.Orientation.None.admitsAligned
  · exact Assumptions.Model.Orientation.Chirality.admitsAligned
  · exact Assumptions.Model.Orientation.Direction.admitsAligned
  · exact Assumptions.Model.Orientation.Full.admitsAligned

theorem orientationOf_ofChirality {o : Orientation} (h : o = .chirality ∨ o = .none) :
    (orientationOf o).OfChirality := by
  rcases h with rfl | rfl
  · exact Assumptions.Model.Orientation.Chirality.ofChirality
  · exact Assumptions.Model.Orientation.None.ofChirality

theorem memoryOf_admitsEvery {m : Memory} (h : m = .constant) : (memoryOf m).AdmitsEvery := by
  subst h
  exact Assumptions.Model.Memory.Constant.admitsEvery

/-- Every shape value but `any` (hub task 147) asks for a connected start.  The hypothesis is
discharged automatically when the caller knows the value (`hholes : axes.shape = .holes`). -/
theorem shapeOf_connected (s : Shape) (h : s ≠ .any := by first | decide | simp_all) :
    (shapeOf s).Connected := by
  cases s with
  | holes => exact Assumptions.Model.Shape.Holes.connected
  | simplyConnected => exact Assumptions.Model.Shape.SimplyConnected.connected
  | any => exact (h rfl).elim

theorem shapeOf_ofConnected {s : Shape} (h : s = .holes) : (shapeOf s).OfConnected := by
  subst h
  exact Assumptions.Model.Shape.Holes.ofConnected

theorem connectivityOf_ofStays (c : Connectivity) : (connectivityOf c).OfStays := by
  cases c
  · exact Assumptions.Model.Connectivity.Connected.ofStays
  · exact Assumptions.Model.Connectivity.MayDisconnect.ofStays
  · exact Assumptions.Model.Connectivity.Free.ofStays

theorem movementOf_free {m : Movement} (h : m = .moving) : (movementOf m).Free := by
  subst h
  exact Family.LeaderElectionAmoebots.Movement.Moving.free

theorem movementOf_pins {m : Movement} (h : m = .stationary) : (movementOf m).Pins := by
  subst h
  exact Family.LeaderElectionAmoebots.Movement.Stationary.pins

/-! ## The old assemblers are the new ones -/

/-- **For every axes and every amoebot family but leader election**, the old `assembleT` is the
new assembler at the parts of the old values. -/
theorem assembleT_eq_amoebot (axes : MatterAxes) (goal : MatterGoal)
    (hc : goal.family ≠ .centralisedTransformations) (hl : goal.family ≠ .leaderElection) :
    assembleT axes goal = Amoebot.assembleT axes goal (partsOf axes goal) := by
  have h : assembleT axes goal = restrictedAmoebaModelT axes goal := by
    rcases goal with ⟨f, m⟩
    cases f <;> first | rfl | exact absurd rfl hc | exact absurd rfl hl
  rw [h, restrictedAmoebaModelT_eq]
  exact restrictedOf_congr (oldReadings_eq axes goal) _ _

/-- **For every axes, leader election**: the old (unrestricted) `assembleT` is the new assembler
at the parts of the old values; the family's input is every instance. -/
theorem assembleT_eq_amoebot_leaderElection (axes : MatterAxes) (goal : MatterGoal)
    (hl : goal.family = .leaderElection) :
    assembleT axes goal = Amoebot.assembleT axes goal (partsOf axes goal) := by
  have h : assembleT axes goal = amoebaModelT axes goal := by
    rcases goal with ⟨f, m⟩
    cases hl
    rfl
  have hin : ∀ w, (partsOf axes goal).readings.input w := fun w => by
    show (goalOf goal.family (spaceOf axes.space)).input w
    rw [hl]
    trivial
  rw [h, amoebaModelT_eq, modelTOf_congr (oldReadings_eq axes goal) _
    (Amoebot.setParticles (partsOf axes goal))]
  unfold Amoebot.assembleT
  rw [restrictedOf_of_input (Amoebot.setParticles (partsOf axes goal)) hin]

/-- The parts of the old value of the mechanism. -/
def centralPartsOf (axes : MatterAxes) : Centralised.Parts := ⟨mechanismOf axes.mechanism⟩

/-- **For every axes, centralised transformations**: the old `assembleT` is the new centralised
assembler at the meaning of the old mechanism. -/
theorem assembleT_eq_centralised (axes : MatterAxes) (goal : MatterGoal)
    (hc : goal.family = .centralisedTransformations) :
    assembleT axes goal = Centralised.assembleT axes goal (centralPartsOf axes) := by
  rcases goal with ⟨f, m⟩
  cases hc
  rcases axes with ⟨o, s, me, a, sh, c, mech, sp, mv, act, fb, hfb⟩
  cases mech <;> rfl

end MobilityMatters.Assemble.Matter.SplitCheck
