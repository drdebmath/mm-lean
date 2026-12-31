module

public import MobilityMatters.Assemble.Matter.Amoebot.Base

@[expose] public section

/-!
# Programmable matter: the axis `memory`

The axis `memory` of the model `programmable-matter` (survey ids `oblivious`, `constant`): how
much a particle remembers.  Its meaning is a condition on the program of the particles: on
its initial state and its *Compute* phase (not on the team it is written for).

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Memory

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- What the engine reads of the memory: the programs it allows, read off the initial state and
the *Compute* phase of the program. -/
structure Meaning where
  /-- the programs the memory allows -/
  admissible : ∀ {k : ℕ}, Fin k →
    (AmpView → Fin k → (ZMod 6 → Option (Fin k)) →
      AmpAction × Fin k × (ZMod 6 → Option (Fin k))) → Prop

/-- The memory **allows every program**.  The value `constant` has it. -/
def Meaning.AdmitsEvery (M : Meaning) : Prop :=
  ∀ {k : ℕ} (init : Fin k)
    (compute : AmpView → Fin k → (ZMod 6 → Option (Fin k)) →
      AmpAction × Fin k × (ZMod 6 → Option (Fin k))), M.admissible init compute

end MobilityMatters.Assemble.Matter.Assumptions.Model.Memory
