module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# A counting step for Ignorance

If the destroyed agents can be injected into the ports incident to the black hole,
a team larger than the number of those ports has a survivor.  Establishing that
injection for the actual protocol remains a separate invariant.
-/

namespace MobilityMatters.Papers.BlackHoleIgnoranceSafety

open MobilityMatters.Papers.BlackHoleModel

/-- Distinct destroyed agents charged to distinct black-hole ports leave a survivor. -/
theorem survivor_of_injective_dead_charge {V S W : Type*} {D k d : ℕ}
    (c : Config V S W D k) (hk : d < k)
    (charge : {i : Fin k // c.status i = .dead} → Fin d)
    (hinj : Function.Injective charge) : ∃ i, Alive c i := by
  by_contra h
  have hdead : ∀ i : Fin k, c.status i = .dead := by
    intro i
    by_contra hi
    exact h ⟨i, hi⟩
  let f : Fin k → Fin d := fun i => charge ⟨i, hdead i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq := hinj hij
    exact congrArg Subtype.val heq
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

#print axioms survivor_of_injective_dead_charge

end MobilityMatters.Papers.BlackHoleIgnoranceSafety
