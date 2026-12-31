module

public import MobilityMatters.Assemble.Matter.Amoebot.Base
public import MobilityMatters.Common.Async

@[expose] public section

/-!
# Programmable matter: the axis `scheduler`

The axis `scheduler` of the model `programmable-matter` (survey ids `weak`, `strong`,
`sequential`; `synchronous` has no engine): how the particles are activated.  Its meaning is a
condition on a run of the round engine, and whether an activation is atomic (the event-driven
activation of `scattering-amoebots` reads that).

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- What the engine reads of the scheduler. -/
structure Meaning where
  /-- the runs the scheduler allows -/
  run : ∀ {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S},
    Execution (amoebaSystem (Fin n)) alg → Prop
  /-- whether an activation (look, compute and move) is **atomic** -/
  atomic : Bool

/-- The scheduler is **atomic and fair, one particle per event**: its activations are atomic,
and its runs are exactly those whose round schedule selects one particle per step, every particle
infinitely often.  The values `strong` and `sequential` have it; it restates the old hypothesis
`axes.scheduler = .strong ∨ axes.scheduler = .sequential` over the meaning of the axis. -/
def Meaning.Atomic (M : Meaning) : Prop :=
  M.atomic = true ∧
    ∀ {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
      (e : Execution (amoebaSystem (Fin n)) alg), M.run e ↔ IsSequential e.sched

/-- The scheduler **allows every fair asynchronous trace**: a run whose round schedule is fair and
which is the trace of a fair asynchronous execution is allowed.  The value `weak` has it. -/
def Meaning.AdmitsFairTraces (M : Meaning) : Prop :=
  ∀ {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg), e.sched.Fair → Async.IsFairTrace alg e.conf →
      M.run e

end MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler
