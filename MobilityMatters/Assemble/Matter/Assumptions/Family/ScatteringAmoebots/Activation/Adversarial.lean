module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation

@[expose] public section

/-!
# Programmable matter: activation `adversarial`

The value `adversarial`: the scheduler of the setting decides, fairly, when each particle is
activated.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Adversarial**: the scheduler's condition, unchanged. -/
def meaning : Activation.Meaning where
  run Sc _ _ _ e := Sc.run e

theorem plain : meaning.Plain := fun _ _ _ _ _ => Iff.rfl

theorem keepsAtomic : meaning.KeepsAtomic := by
  intro Sc hSc n S alg e he t i hi j hj
  obtain ⟨b, hb⟩ := ((hSc.2 e).mp he).1 t
  rw [hb] at hi hj
  exact hi.trans hj.symm

end MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
