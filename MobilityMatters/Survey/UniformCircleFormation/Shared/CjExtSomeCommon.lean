module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm

@[expose] public section

/-!
# Shared: transport of `extClass` along radial moves

Source: [Flocchini2017Uniform] §5.3 (Lemmas 5.3.8–5.3.9, 5.3.3).

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) `extClass` is `none` iff no class covers `extPts` with an internal point | `extClass_eq_none_iff_shared` | PROVED |
| (helper) a `some` value of `extClass` is such a class | `extClass_spec_shared` | PROVED |
| (helper) a unique such class is the value of `extClass` | `extClass_eq_some_shared` | PROVED |
| (helper) `extClass = none` is transported along index-preserving maps | `ext_none_shared` | PROVED |
| (helper) `extClass = some (M.image a)` is transported along index-preserving maps | `ext_some_shared` | PROVED |

Cleanup of task #7042: one copy of the lemmas previously proved separately as
`cj_*` in `AsyncCircleCautiousJob` and as `igm_*` in
`AsyncCirclePhaseInvalidGeometry`. Those names stay as thin applications.
No survey claim.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

open Classical in
theorem extClass_eq_none_iff_shared (cls : P → Finset P) (S : Finset P) :
    extClass cls S = none ↔
      ¬ ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y := by
  unfold extClass
  by_cases h0 : ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y
  · rw [dite_eq_left h0]; exact ⟨fun h => (by cases h), fun h => absurd h0 h⟩
  · rw [dite_eq_right h0]; exact ⟨fun _ => h0, fun _ => rfl⟩

open Classical in
theorem extClass_spec_shared {cls : P → Finset P} {S C : Finset P} (h : extClass cls S = some C) :
    (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y := by
  unfold extClass at h
  by_cases h0 : ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y
  · rw [dite_eq_left h0] at h
    rw [← Option.some.inj h]
    exact Classical.choose_spec h0
  · rw [dite_eq_right h0] at h
    cases h

open Classical in
theorem extClass_eq_some_shared {cls : P → Finset P} {S C : Finset P}
    (hC : (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y)
    (huniq : ∀ C', ((∃ e ∈ extPts S, C' = cls e) ∧ extPts S ⊆ C' ∧ ∃ y ∈ C', ¬ OnSEC S y) →
      C' = C) :
    extClass cls S = some C := by
  have h0 : ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y := ⟨C, hC⟩
  unfold extClass
  rw [dite_eq_left h0, huniq _ (Classical.choose_spec h0)]

open Classical in
theorem ext_none_shared {n : ℕ} {I S : Finset P} {a b : Fin n → P} (hI : I = Finset.univ.image a)
    (hS : S = Finset.univ.image b) (hai : Function.Injective a) (hbi : Function.Injective b)
    (hext : ∀ i, OnSEC I (a i) → OnSEC S (b i)) (hEn : (extPts I).Nonempty)
    {clsI clsS : P → Finset P} (κ : Fin n → List ℝ)
    (hcI : ∀ i, clsI (a i) = (Finset.univ.filter fun j => κ j = κ i).image a)
    (hcS : ∀ i, clsS (b i) = (Finset.univ.filter fun j => κ j = κ i).image b)
    (h : extClass clsI I = none) : extClass clsS S = none := by
  rw [extClass_eq_none_iff_shared] at h ⊢
  rintro ⟨C, ⟨e', he', rfl⟩, hsub, y', hy', hyint⟩
  apply h
  have hbmem : ∀ j, b j ∈ S := fun j => by
    rw [hS]; exact Finset.mem_image_of_mem b (Finset.mem_univ j)
  obtain ⟨e, he⟩ := hEn
  obtain ⟨heI, heo⟩ := Finset.mem_filter.1 he
  rw [hI] at heI
  obtain ⟨ie, -, rfl⟩ := Finset.mem_image.1 heI
  obtain ⟨heS', -⟩ := Finset.mem_filter.1 he'
  rw [hS] at heS'
  obtain ⟨je, -, rfl⟩ := Finset.mem_image.1 heS'
  rw [hcS] at hsub hy'
  have hk : κ ie = κ je := by
    have := hsub (Finset.mem_filter.2 ⟨hbmem ie, hext ie heo⟩)
    simpa [hbi.eq_iff] using this
  refine ⟨clsI (a ie), ⟨a ie, he, rfl⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxI, hxo⟩ := Finset.mem_filter.1 hx
    rw [hI] at hxI
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxI
    have := hsub (Finset.mem_filter.2 ⟨hbmem j, hext j hxo⟩)
    rw [hcI]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hai.eq_iff,
      hbi.eq_iff, exists_eq_right] at this ⊢
    exact this.trans hk.symm
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy'
    refine ⟨a j, ?_, fun h => hyint (hext j h)⟩
    rw [hcI]
    exact Finset.mem_image_of_mem a
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.trans hk.symm⟩)

open Classical in
theorem ext_some_shared {n : ℕ} {I S : Finset P} {a b : Fin n → P} (hI : I = Finset.univ.image a)
    (hS : S = Finset.univ.image b) (hai : Function.Injective a) (hbi : Function.Injective b)
    (hext : ∀ i, OnSEC I (a i) → OnSEC S (b i))
    {clsI clsS : P → Finset P} (κ : Fin n → List ℝ)
    (hcI : ∀ i, clsI (a i) = (Finset.univ.filter fun j => κ j = κ i).image a)
    (hcS : ∀ i, clsS (b i) = (Finset.univ.filter fun j => κ j = κ i).image b)
    (M : Finset (Fin n)) (i0 : Fin n) (hi0 : i0 ∈ M) (hint0 : ¬ OnSEC S (b i0))
    (hkeep : ∀ i ∉ M, OnSEC S (b i) → OnSEC I (a i))
    (h : extClass clsI I = some (M.image a)) : extClass clsS S = some (M.image b) := by
  obtain ⟨⟨e, he, hCe⟩, hsub, -⟩ := extClass_spec_shared h
  obtain ⟨heI, heo⟩ := Finset.mem_filter.1 he
  rw [hI] at heI
  obtain ⟨ie, -, rfl⟩ := Finset.mem_image.1 heI
  have hbmem : ∀ j, b j ∈ S := fun j => by
    rw [hS]; exact Finset.mem_image_of_mem b (Finset.mem_univ j)
  have hamem : ∀ j, a j ∈ I := fun j => by
    rw [hI]; exact Finset.mem_image_of_mem a (Finset.mem_univ j)
  have hMk : ∀ j, j ∈ M ↔ κ j = κ ie := by
    intro j
    have : a j ∈ M.image a ↔ a j ∈ clsI (a ie) := by rw [hCe]
    simpa [hcI, hai.eq_iff] using this
  have hbe : b ie ∈ extPts S := Finset.mem_filter.2 ⟨hbmem ie, hext ie heo⟩
  have hCb : M.image b = clsS (b ie) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [hcS]
      exact Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hMk j).1 hj⟩)
    · intro hx
      rw [hcS] at hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image_of_mem b ((hMk j).2 (Finset.mem_filter.1 hj).2)
  have hprop : (∃ e ∈ extPts S, M.image b = clsS e) ∧ extPts S ⊆ M.image b ∧
      ∃ y ∈ M.image b, ¬ OnSEC S y := by
    refine ⟨⟨b ie, hbe, hCb⟩, ?_, ⟨b i0, Finset.mem_image_of_mem b hi0, hint0⟩⟩
    intro x hx
    obtain ⟨hxS, hxo⟩ := Finset.mem_filter.1 hx
    rw [hS] at hxS
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxS
    by_cases hj : j ∈ M
    · exact Finset.mem_image_of_mem b hj
    · exfalso
      have hoI := hkeep j hj hxo
      have : a j ∈ M.image a := hsub (Finset.mem_filter.2 ⟨hamem j, hoI⟩)
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 this
      exact hj (by rwa [← hai hkj])
  apply extClass_eq_some_shared hprop
  rintro C ⟨⟨e', he', rfl⟩, hsub', -⟩
  obtain ⟨heS', -⟩ := Finset.mem_filter.1 he'
  rw [hS] at heS'
  obtain ⟨je, -, rfl⟩ := Finset.mem_image.1 heS'
  have hk : κ ie = κ je := by
    have := hsub' hbe
    rw [hcS] at this
    simpa [hbi.eq_iff] using this
  rw [hCb, hcS, hcS, hk]
