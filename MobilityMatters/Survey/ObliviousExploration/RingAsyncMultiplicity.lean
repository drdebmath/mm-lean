module

public import MobilityMatters.Survey.ObliviousExploration.SourceOperational

@[expose] public section

/-!
# Multiplicity simulation for serial asynchronous events

The exact-count interface can implement any formal multiplicity reading. This
is about the `Common.Async` serial-event engine, not simultaneous batches or
source-paper fidelity. No safety or freshness condition is imposed.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingAsyncMultiplicity

open MobilityMatters.Common MobilityMatters.Common.Async
open MobilityMatters.Assemble.GraphRobots

/-- The same private memory and initial light, with readings postprocessed. -/
def upgrade {n k : ℕ} {S : Type*} {d : Multiplicity}
    (a : Algorithm (obliviousRingSystem n k d) S) :
    Algorithm (obliviousRingSystem n k .strong) S where
  init := a.init
  initLight := a.initLight
  compute := fun s v => a.compute s (fun x => multiplicityReading d (v x))

/-- This identity holds for arbitrary configurations, including towers. -/
theorem look_factor {n k : ℕ} {d : Multiplicity}
    (adv : Fin k → Bool) (c : Fin k → ZMod n × Unit) (i : Fin k) :
    (obliviousRingSystem n k d).look adv c i =
      fun x => multiplicityReading d ((obliviousRingSystem n k .strong).look adv c i x) := rfl

/-- Map even stale snapshots; retain the saved full configuration and action. -/
def project {n k : ℕ} {S : Type*} (d : Multiplicity)
    (s : AState (obliviousRingSystem n k .strong) S) :
    AState (obliviousRingSystem n k d) S where
  conf := s.conf
  snap := fun i => (s.snap i).map (fun v x => multiplicityReading d (v x))
  act := s.act
  seen := s.seen

/-- Initialization is independent of the multiplicity interface. -/
theorem initial_eq {n k : ℕ} {S : Type*} {d : Multiplicity}
    (a : Algorithm (obliviousRingSystem n k d) S) (pos : Fin k → ZMod n) :
    initialConfiguration (obliviousRingSystem n k d) a pos =
      initialConfiguration (obliviousRingSystem n k .strong) (upgrade a) pos := rfl

/-- Projection commutes with each individual event, even for out-of-order
 events and stale snapshots. -/
theorem project_run {n k : ℕ} {S : Type*} {d : Multiplicity}
    (a : Algorithm (obliviousRingSystem n k d) S)
    (s : AState (obliviousRingSystem n k .strong) S)
    (adv : Fin k → Bool) (ev : Event (Fin k)) :
    project d (s.run (upgrade a) adv ev) = (project d s).run a adv ev := by
  classical
  cases ev with
  | idle => rfl
  | look i =>
    simp only [AState.run, project]
    congr 1
    funext j
    by_cases h : j = i <;> simp [Function.update, h, obliviousRingSystem, multiplicityReading]
  | compute i =>
    cases hs : s.snap i with
    | none => simp [AState.run, project, hs, Option.map]
    | some v => simp [AState.run, project, hs, upgrade, Option.map]; rfl
  | move i =>
    cases ha : s.act i <;> cases hc : s.seen i <;>
      simp [AState.run, project, ha, hc, obliviousRingSystem]

/-- Reinterpret the same initial configuration, serial events and frames. -/
def originalExecution {n k : ℕ} {S : Type*} {d : Multiplicity}
    (a : Algorithm (obliviousRingSystem n k d) S)
    (e : AsyncExecution (obliviousRingSystem n k .strong) (upgrade a)) :
    AsyncExecution (obliviousRingSystem n k d) a where
  c₀ := e.c₀
  ev := e.ev
  adv := e.adv

/-- All event states agree after mapping snapshots; in particular saved full
configurations and pending actions agree, even when snapshots are stale. -/
theorem state_simulation {n k : ℕ} {S : Type*} {d : Multiplicity}
    (a : Algorithm (obliviousRingSystem n k d) S)
    (e : AsyncExecution (obliviousRingSystem n k .strong) (upgrade a)) (t : ℕ) :
    project d (e.state t) = (originalExecution a e).state t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change project d ((e.state t).run (upgrade a) (e.adv t) (e.ev t)) =
      ((originalExecution a e).state t).run a (e.adv t) (e.ev t)
    calc
      _ = (project d (e.state t)).run a (e.adv t) (e.ev t) :=
        project_run a (e.state t) (e.adv t) (e.ev t)
      _ = _ := by rw [ih]

/-- Equality at every event time, not only at cycle boundaries. -/
theorem conf_simulation {n k : ℕ} {S : Type*} {d : Multiplicity}
    (a : Algorithm (obliviousRingSystem n k d) S)
    (e : AsyncExecution (obliviousRingSystem n k .strong) (upgrade a)) :
    (originalExecution a e).conf = e.conf := by
  funext t
  exact (congrArg AState.conf (state_simulation a e t)).symm

/-- Transfer the complete serial-event task, including its scheduler conditions. -/
theorem task_transfer {n k : ℕ} {S : Type*} {d : Multiplicity}
    (kind : SourceOperational.SourceGoal)
    (a : Algorithm (obliviousRingSystem n k d) S)
    (h : SourceOperational.AlgorithmAsyncTask kind a) :
    SourceOperational.AlgorithmAsyncTask kind (upgrade a) := by
  intro pos hp e hi he
  have hg := h pos hp (originalExecution a e) hi he
  rw [conf_simulation] at hg
  exact hg

/-- Any strong-interface serial-event impossibility immediately applies to
all multiplicity readings. This does not assert an impossibility premise. -/
theorem impossibility_transfer {n k : ℕ} {S : Type*} {d : Multiplicity}
    (kind : SourceOperational.SourceGoal)
    (a : Algorithm (obliviousRingSystem n k d) S)
    (h : ¬ SourceOperational.AlgorithmAsyncTask kind (upgrade a)) :
    ¬ SourceOperational.AlgorithmAsyncTask kind a :=
  fun ha => h (task_transfer kind a ha)

/- The concrete even-team and periodic corollaries require importing
`RingRoundAsyncAdapter`, whose compiled module was unavailable during this
isolated check. They follow by applying `impossibility_transfer` to its
`source_even_team_impossible_async` and `source_periodic_impossible_async`
respectively. No simultaneous-batch conclusion is asserted here. -/

#print axioms look_factor
#print axioms project_run
#print axioms state_simulation
#print axioms conf_simulation
#print axioms task_transfer
#print axioms impossibility_transfer

end MobilityMatters.Survey.ObliviousExploration.RingAsyncMultiplicity
