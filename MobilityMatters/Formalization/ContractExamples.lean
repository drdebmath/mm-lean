module

public import MobilityMatters.Formalization.Contracts
public import MobilityMatters.Formalization.Framework.Omega

@[expose] public section

/-!
# Semantic regression examples for scoped claims

These small models document distinctions in the claim quantifiers. They are
interface regressions only; they are not discharges of survey statements.
-/

namespace MobilityMatters.Formalization.ContractExamples

open MobilityMatters.Formalization

/-! ## An unrelated world must not break a scoped bound -/

abbrev scopedTimeModel : Model := {
  assumptions := []
  World := ℕ
  Algo := Unit
  goal := fun _ _ => True
  Solves := fun _ _ => True
  team := fun _ => 1
  size := fun _ => 1
  edges := fun _ => 0
  degree := fun _ => 0
  agents := fun _ => 1
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := fun _ w => w
  admits := fun _ w => w = 0
}

abbrev worldZeroScope : ClaimScope scopedTimeModel := {
  worlds := fun w => w = 0
  programs := fun _ => True
}
theorem scoped_zero_time_claim_succeeds :
    ScopedClaim scopedTimeModel worldZeroScope
      .finite .finite .finite (.exact 0) := by
  refine ⟨(), trivial, trivial, trivial, trivial, ?_, ?_, ?_⟩
  · intro w hw
    rcases hw with ⟨_, hw⟩
    change w = 0 at hw
    simpa [scopedTimeModel] using hw
  · exact ⟨0, ⟨rfl, rfl⟩⟩
  · intro w hw
    exact trivial

theorem legacy_zero_time_claim_fails :
    ¬ Claim scopedTimeModel .finite .finite .finite (.exact 0) := by
  intro h
  rcases h with ⟨a, _, _, _, htime, _⟩
  have h1 := htime.1 1
  change scopedTimeModel.time a 1 = 0 at h1
  norm_num [scopedTimeModel] at h1

/-! ## A claim needs a nonempty admitted class -/

abbrev emptyClassModel : Model := {
  assumptions := []
  World := ℕ
  Algo := Unit
  goal := fun _ _ => True
  Solves := fun _ _ => True
  team := fun _ => 1
  size := fun _ => 1
  edges := fun _ => 0
  degree := fun _ => 0
  agents := fun _ => 1
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := fun _ _ => 0
  admits := fun _ _ => False
}

abbrev emptyScope : ClaimScope emptyClassModel := {
  worlds := fun _ => True
  programs := fun _ => True
}

/-- Since 5 Nov 2026 the Framework's `Claim` carries the inhabitation guard as well, so an
empty admitted class refutes it (it used to make it vacuously true). -/
theorem legacy_finite_claim_rejects_empty_class :
    ¬ Claim emptyClassModel .finite .finite .finite .finite := by
  rintro ⟨_, _, _, _, _, ⟨w, hw⟩, _⟩
  exact hw.elim

theorem scoped_claim_rejects_empty_class :
    ¬ ScopedClaim emptyClassModel emptyScope
      .finite .finite .finite .finite := by
  rintro ⟨_, _, _, _, _, _, ⟨w, hadmitted⟩, _⟩
  exact hadmitted.1.elim

/-! ## Pointwise solvability is weaker than one uniform algorithm -/

abbrev pointwiseModel : Model := {
  assumptions := []
  World := ℕ
  Algo := ℕ
  goal := fun a w => a = w
  Solves := fun a w => a = w
  team := fun _ => 1
  size := fun _ => 1
  edges := fun _ => 0
  degree := fun _ => 0
  agents := fun _ => 1
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := fun _ _ => 0
  admits := fun _ _ => True
}

abbrev allPointwiseScope : ClaimScope pointwiseModel := {
  worlds := fun _ => True
  programs := fun _ => True
}

theorem every_world_has_a_solving_algorithm :
    ∀ w : pointwiseModel.World, ∃ a : pointwiseModel.Algo,
      pointwiseModel.Solves a w := by
  intro w
  exact ⟨w, rfl⟩

theorem pointwise_solvability_does_not_give_scoped_claim :
    ¬ ScopedClaim pointwiseModel allPointwiseScope
      .finite .finite .finite .finite := by
  rintro ⟨a, _, _, _, _, _, _, hs⟩
  have h := hs (a + 1) ⟨trivial, trivial⟩
  change a = a + 1 at h
  have hlt : a < a + 1 := by simp
  exact (Nat.ne_of_gt hlt) h.symm

/-! ## A worst-case hard instance must be admitted -/

abbrev hardInstanceModel : Model := {
  assumptions := []
  World := ℕ
  Algo := Unit
  goal := fun _ _ => True
  Solves := fun _ _ => True
  team := fun _ => 1
  size := fun w => w
  edges := fun _ => 0
  degree := fun _ => 0
  agents := fun _ => 1
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := fun _ _ => 0
  admits := fun _ w => w = 0
}

abbrev hardInstanceScope : ClaimScope hardInstanceModel := {
  worlds := fun _ => True
  programs := fun _ => True
}

/-- Before the repair of 1 November 2026, the legacy `NeedsOmega` held here by choosing the
**unadmitted** worlds `N + 1` as witnesses (`legacy_needsOmega_can_choose_unadmitted_hard_instances`).
The repaired shape asks for an admitted witness of every size, and the only admitted
world is `0`, so it now fails, as `ScopedNeedsOmega` does. -/
theorem repaired_needsOmega_rejects_unadmitted_hard_instances :
    ¬ NeedsOmega hardInstanceModel (fun _ w => w) (fun _ => 1) := by
  intro h
  obtain ⟨_, _, hlarge⟩ := h () (by intro _ _; trivial)
  obtain ⟨v, hadmitted, hsize, _⟩ := hlarge 1
  have h0 : v = 0 := hadmitted
  have h1 : v ≥ 1 := hsize
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem scoped_needsOmega_requires_admitted_hard_instances :
    ¬ ScopedNeedsOmega hardInstanceModel hardInstanceScope
      (fun _ w => w) (fun _ => 1) := by
  intro h
  have hinhabited : hardInstanceScope.inhabitedFor () :=
    ⟨0, ⟨rfl, trivial⟩⟩
  obtain ⟨_, _, hlarge⟩ := h () trivial hinhabited (by intro w _; trivial)
  obtain ⟨w, hadmitted, hsize, _⟩ := hlarge 1
  rcases hadmitted with ⟨hw, _⟩
  change w = 0 at hw
  change 1 ≤ w at hsize
  rw [hw] at hsize
  exact (Nat.not_succ_le_zero 0) hsize

end MobilityMatters.Formalization.ContractExamples
