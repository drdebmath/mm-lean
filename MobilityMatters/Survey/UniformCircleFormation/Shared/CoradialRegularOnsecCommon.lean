module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSub

@[expose] public section

/-!
# Shared: vertices of a Regular set are on SEC; the SED is kept by SEC points

Source: [Flocchini2017Uniform] §4.1 p. 19 (smallest enclosing disk), Lemma 5.3.3, Lemma 5.3.5.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 19: the SED is kept when the points of SEC stay | `dupCoradial_sed_keep` | PROVED |
| Regular set: every vertex is on SEC | `dupCoradial_regular_onSEC` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The smallest enclosing disk is kept when the points of `SEC` stay and no point leaves the
disk. -/
theorem dupCoradial_sed_keep {S S' : Finset P} (hS : S.Nonempty)
    (hin : ∀ y ∈ S', dist y (center S) ≤ radius S) (hsec : ∀ y ∈ S, OnSEC S y → y ∈ S') :
    center S' = center S ∧ radius S' = radius S := by
  classical
  have h0 := isSED_center hS
  have hE := ucf_sed_sub h0 (Finset.filter_subset (fun x => OnSEC S x) S)
    (fun x hx hd => Finset.mem_filter.2 ⟨hx, hd⟩)
  have h1 : IsSED S' (center S) (radius S) := by
    refine ⟨hin, fun c' ρ' h => hE.2 c' ρ' fun x hx => h x ?_⟩
    obtain ⟨hxS, hxo⟩ := Finset.mem_filter.1 hx
    exact hsec x hxS hxo
  exact isSED_unique (isSED_center (isSED_nonempty h1)) h1

/-- Every vertex of a Regular configuration is on its SEC. -/
theorem dupCoradial_regular_onSEC {S : Finset P} (hn : 5 ≤ S.card) (h : IsRegular S) :
    ∀ q ∈ S, OnSEC S q := by
  obtain ⟨o, ρ, φ, hρ, hS⟩ := h
  have hc := acc_poly_center o hρ φ (n := S.card) (by omega)
  rw [← hS] at hc
  intro q hq
  have hq' := hq
  rw [hS] at hq'
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq'
  unfold OnSEC
  rw [hc.1, hc.2, dist_eq_norm]
  exact acc_poly_norm o hρ.le φ _ j

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
