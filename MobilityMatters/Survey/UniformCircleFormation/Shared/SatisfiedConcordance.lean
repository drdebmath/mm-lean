module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance

@[expose] public section

/-!
# Satisfied points of a Valid set on its SEC are pairwise concordant

One proof shared by `mlug_satisfied_pair`, `mll_satisfied_conc` and
`satisfied_sub_concordanceClass`, which are thin applications of `satisfied_concordant_pair`.

| Source | Lean name | Status |
| --- | --- | --- |
| Target definition pp. 25–26, Obs. 4.1.15 p. 26, Lemma 5.3.11 pp. 67–68 | `satisfied_concordant_pair` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- In a Valid set on its SEC with no axis, any two satisfied points are concordant: both are
fixed by the target map, hence vertices of the target regular polygon. -/
theorem satisfied_concordant_pair {S : Finset P} (hv : IsValid S)
    (hS : ∀ z ∈ S, OnSEC S z) (ha : ¬ HasAxis S) {x y : P}
    (hx : x ∈ S) (hy : y ∈ S) (hsx : Satisfied S x) (hsy : Satisfied S y) :
    Concordant S x y := by
  have hr := ft_radius_pos hv
  have hn₂ : 2 ≤ S.card := by have h := hv.1; omega
  have hn₀ : 0 < S.card := by omega
  have hex := acc_exists_target hv hS ha
  have ht : ∀ z, target S z = Classical.choose hex z := by
    intro z
    unfold target
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨σ, φ, τ, hbody⟩ := Classical.choose_spec hex
  dsimp only at hbody
  rw [acc_primeSet hr hS] at hbody
  obtain ⟨-, hσ, hτ, hcomp, -⟩ := hbody
  have hfix : ∀ z ∈ S, Satisfied S z → τ z = z := by
    intro z hz hsat
    have he : z ∈ extPts S := Finset.mem_filter.2 ⟨hz, hS z hz⟩
    unfold Satisfied at hsat
    rw [mlg_foot_self hr (hS z hz), ht z, hcomp z hz, hσ z he] at hsat
    exact hsat.symm
  let G := (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)
  have hxG : x ∈ G := by rw [← hfix x hx hsx]; exact hτ.1.mapsTo hx
  have hyG : y ∈ G := by rw [← hfix y hy hsy]; exact hτ.1.mapsTo hy
  exact (mlg_concordant hτ (acc_poly_center (center S) hr φ hn₂).1 hv.2.1
    (acc_poly_noCoRad (center S) hr φ hn₂) (acc_poly_card (center S) hr φ hn₀)
    hx hy (hfix x hx hsx) (hfix y hy hsy)).1
      (acc_poly_conc (center S) hr φ hn₂ hxG hyG)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
