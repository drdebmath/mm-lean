module

public import MobilityMatters.Survey.ObliviousExploration.SourceOperational

@[expose] public section

/-!
# Simultaneous asynchronous phase products on rings

The source asynchronous semantics allows a set of robots to perform their
current Look, Compute or Move at one event. All operations read the pre-event
state. This file combines the actual single-robot `Async.AState.run` updates,
projecting only each selected robot's own fields. It therefore includes stale
snapshots and simultaneous phase products without serializing physical moves.

An explicit cycle phase starts at Look, and the frame selected in Look is
retained until Move. These are engine data, never additional algorithm memory.
Safety is a goal, not a legality condition on a batch. The source contract is
Bérard et al. 2016, Section 3, with instantaneous graph moves. Source-to-model
coverage and source algorithm correctness are separate proof obligations.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches

open Classical MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open SourceOperational

inductive Phase where
  | look
  | compute
  | move
  deriving DecidableEq

def Phase.next : Phase → Phase
  | .look => .compute
  | .compute => .move
  | .move => .look

def Phase.event {k : ℕ} (i : Fin k) : Phase → Async.Event (Fin k)
  | .look => .look i
  | .compute => .compute i
  | .move => .move i

/-- Reuse the shared pending-snapshot/action state. Phase and saved frames
are execution control, invisible to the anonymous program. -/
structure State (n k : ℕ) (d : Multiplicity) (S : Type*) where
  core : Async.AState (obliviousRingSystem n k d) S
  phase : Fin k → Phase
  lookFrame : Fin k → Bool

/-- A local update is exactly the shared event engine's update. Move uses
the saved Look frame; Look uses the adversary's new frame for this cycle. -/
noncomputable def actorUpdate {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (frames : Fin k → Bool) (s : State n k d S) (i : Fin k) :
    Async.AState (obliviousRingSystem n k d) S :=
  s.core.run alg (if s.phase i = .move then s.lookFrame else frames)
    ((s.phase i).event i)

/-- All selected actors read the same pre-event state; each writes only its
own fields. In particular simultaneous moves are committed simultaneously. -/
noncomputable def step {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (active : Set (Fin k)) (frames : Fin k → Bool) (s : State n k d S) : State n k d S where
  core :=
    { conf := fun i => if i ∈ active then (actorUpdate alg frames s i).conf i else s.core.conf i
      snap := fun i => if i ∈ active then (actorUpdate alg frames s i).snap i else s.core.snap i
      act := fun i => if i ∈ active then (actorUpdate alg frames s i).act i else s.core.act i
      seen := fun i => if i ∈ active then (actorUpdate alg frames s i).seen i else s.core.seen i }
  phase := fun i => if i ∈ active then (s.phase i).next else s.phase i
  lookFrame := fun i => if i ∈ active ∧ s.phase i = .look then frames i else s.lookFrame i

/-- Initially every robot is ready to Look, with no pending action or snapshot. -/
def ready {n k : ℕ} {d : Multiplicity} {S : Type*}
    (cfg : Configuration (obliviousRingSystem n k d) S) : State n k d S :=
  ⟨⟨cfg, fun _ => none, fun _ => none, fun _ => none⟩, fun _ => .look, fun _ => true⟩

theorem inactive_conf {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (active : Set (Fin k)) (frames : Fin k → Bool) (s : State n k d S)
    (i : Fin k) (hi : i ∉ active) : (step alg active frames s).core.conf i = s.core.conf i := by
  simp only [step, ite_eq_right hi]

theorem phase_step {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (active : Set (Fin k)) (frames : Fin k → Bool) (s : State n k d S) (i : Fin k) :
    (step alg active frames s).phase i =
      if i ∈ active then (s.phase i).next else s.phase i := rfl

/-- A Look records the actual source view and this cycle's own frame. -/
theorem look_snapshot {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (active : Set (Fin k)) (frames : Fin k → Bool) (s : State n k d S)
    (i : Fin k) (hi : i ∈ active) (hp : s.phase i = .look) :
    (step alg active frames s).core.snap i =
      some ((obliviousRingSystem n k d).look frames (fun j => (s.core.conf j).1) i) ∧
      (step alg active frames s).lookFrame i = frames i := by
  simp [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, Function.update]

/-- A Move applies the stored command to the stored Look configuration in the
stored Look frame. Changing the current frame cannot reverse a pending move. -/
theorem move_saved_command {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (active : Set (Fin k)) (frames : Fin k → Bool) (s : State n k d S)
    (i : Fin k) (hi : i ∈ active) (hp : s.phase i = .move)
    (a : RingStep) (cf : Fin k → ZMod n × Unit)
    (ha : s.core.act i = some a) (hc : s.core.seen i = some cf) :
    ((step alg active frames s).core.conf i).1.1 =
      (obliviousRingSystem n k d).move s.lookFrame cf i a := by
  simp [step, actorUpdate, hi, hp, Phase.event, Async.AState.run, ha, hc, Function.update]

/-- A complete simultaneous LCM round is represented by three actual batches.
Frames may change arbitrarily in Compute and Move; the physical update still
uses exactly the Look frame. This is not an assumed simulation certificate. -/
theorem three_batches_eq_round {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (active : Set (Fin k)) (lookFrames computeFrames moveFrames : Fin k → Bool)
    (cfg : Configuration (obliviousRingSystem n k d) S) :
    (step alg active moveFrames
      (step alg active computeFrames (step alg active lookFrames (ready cfg)))).core.conf =
        MobilityMatters.Common.step (obliviousRingSystem n k d) alg active lookFrames cfg := by
  funext i
  by_cases hi : i ∈ active
  · simp [step, actorUpdate, ready, Phase.next, Phase.event, Async.AState.run,
      MobilityMatters.Common.step, hi, Function.update, obliviousRingSystem]
  · simp [step, ready, MobilityMatters.Common.step, hi]

/-- Deterministic execution of arbitrary simultaneous phase products. -/
noncomputable def trace {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (active : RoundSchedule (Fin k)) (frames : ℕ → Fin k → Bool) : ℕ → State n k d S
  | 0 => ready cfg
  | t + 1 => step alg (active t) (frames t) (trace alg cfg active frames t)

/-- Fairness in completed source cycles: every robot performs infinitely many
Move phases. All intermediate phases follow the fixed LCM order by construction. -/
def Fair {n k : ℕ} {d : Multiplicity} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k d) S)
    (cfg : Configuration (obliviousRingSystem n k d) S)
    (active : RoundSchedule (Fin k)) (frames : ℕ → Fin k → Bool) : Prop :=
  ∀ i T, ∃ t ≥ T, i ∈ active t ∧ (trace alg cfg active frames t).phase i = .move

/-- Source task over all fair simultaneous products and arbitrary cycle-local
frames. No node or edge safety predicate occurs in the execution assumptions. -/
def Task {n k : ℕ} {d : Multiplicity} {S : Type*} (kind : SourceGoal)
    (alg : Algorithm (obliviousRingSystem n k d) S) : Prop :=
  ∀ pos : Fin k → ZMod n, Function.Injective pos →
    ∀ active : RoundSchedule (Fin k), ∀ frames : ℕ → Fin k → Bool,
      Fair alg (initialConfiguration (obliviousRingSystem n k d) alg pos) active frames →
      Goal kind (fun t => (trace alg
        (initialConfiguration (obliviousRingSystem n k d) alg pos) active frames t).core.conf)

end MobilityMatters.Survey.ObliviousExploration.RingAsyncBatches
