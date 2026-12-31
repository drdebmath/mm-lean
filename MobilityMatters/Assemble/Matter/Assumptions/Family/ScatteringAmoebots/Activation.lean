module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler
public import MobilityMatters.Matter.Activation

@[expose] public section

/-!
# Programmable matter: the axis `activation`

The axis `activation` of the family `scattering-amoebots` (survey ids `adversarial`,
`event-driven`): when a particle may be activated.  The engine reads it for **every** amoebot
family (the other families take `adversarial`, the default of the field).  Its meaning refines
the scheduler's condition on a run.

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- What the engine reads of the activation: the runs it allows under a scheduler. -/
structure Meaning where
  /-- the runs the activation allows, given the scheduler's meaning -/
  run : Model.Scheduler.Meaning → ∀ {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S},
    Execution (amoebaSystem (Fin n)) alg → Prop

/-- The activation **adds nothing to the scheduler**: its runs are the scheduler's.  The value
`adversarial` has it. -/
def Meaning.Plain (M : Meaning) : Prop :=
  ∀ (Sc : Model.Scheduler.Meaning) {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg), M.run Sc e ↔ Sc.run e

/-- Under an atomic scheduler the activation **activates at most one particle per step**.  Both
values have it (`Activation.holdsRun_atMostOne` of the old engine held for every value). -/
def Meaning.KeepsAtomic (M : Meaning) : Prop :=
  ∀ (Sc : Model.Scheduler.Meaning), Sc.Atomic → ∀ {n : ℕ} {S : Type}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg),
    M.run Sc e → ∀ t, Set.Subsingleton (e.sched t)

/-- An activation that adds nothing to the scheduler keeps an atomic scheduler atomic. -/
theorem Meaning.Plain.keepsAtomic {M : Meaning} (h : M.Plain) : M.KeepsAtomic := by
  intro Sc hSc n S alg e he t i hi j hj
  obtain ⟨b, hb⟩ := ((hSc.2 e).mp ((h Sc e).mp he)).1 t
  rw [hb] at hi hj
  exact hi.trans hj.symm

end MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation
