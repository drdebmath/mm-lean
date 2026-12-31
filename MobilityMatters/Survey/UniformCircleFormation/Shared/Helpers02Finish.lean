module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Shared helper lemmas of the ASYNC uniform circle formation proofs (batch 02, finish sets)

The two batch-02 helpers that need the principal relocation (`std_principalReloc_spec`, in
`AsyncCircleFrameTargets`). They are kept apart from `Shared/Helpers02` so that file imports
definitions only. Source: [Flocchini2017Uniform] (arXiv version), §4.1, tentative finish set and
finish set pp. 29-30. No survey row is stated here.

| Source | Lean name | Status |
| --- | --- | --- |
| the tentative finish set is a relocation (p. 29) | `tentativeFinish_isRelocation` | PROVED |
| the finish set lies on `SEC` (p. 30) | `finishSet_onSEC` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The tentative finish set of a Valid set is a relocation. -/
theorem tentativeFinish_isRelocation {S : Finset P} (hS : IsValid S) :
    IsRelocation S (tentativeFinish S) := by
  classical
  have hp := (std_principalReloc_spec hS).1
  unfold tentativeFinish
  split_ifs <;> assumption

/-- The finish set of a Valid set lies on `SEC`. -/
theorem finishSet_onSEC {S : Finset P} (hS : IsValid S) : ∀ x ∈ finishSet S, OnSEC S x := by
  classical
  have hs := isRelocation_onSEC (tentativeFinish_isRelocation hS)
  have hR : ∀ x ∈ tentativeFinish S, OnSEC S x :=
    fun x hx => hs x (Finset.mem_union_right _ hx)
  intro x hx
  unfold finishSet at hx
  dsimp only at hx
  split_ifs at hx with hl hu hc hp
  · obtain rfl := Finset.mem_singleton.1 hx
    obtain ⟨r, hr, u, hu', v, hv, h₁, h₂, h₃, h₄, h₅⟩ := Classical.choose_spec hc.exists
    rw [h₅]
    exact antipode_onSEC (hs v hv)
  · exact hR x hx
  · exact isRelocation_onSEC (Classical.choose_spec hp.exists).1 x (Finset.mem_union_right _ hx)
  · exact hR x hx
  · exact hR x hx

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
