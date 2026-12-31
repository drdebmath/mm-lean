module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentative
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedUni

@[expose] public section

/-!
# Prove progress from a locked configuration without class mergers

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 pp. 68–70, with the definitions of
the tentative finish set and finish set (pp. 29–30). The landing set of the standard finish rule
is the exact `finishSet` of the intermediate set `M = manyLinkMiddle A` (`mll_landing`): every
internal point of `M` lands on `SEC`, so the `∃!` guard of `stdFinish` holds there and its choice
is the value of every finish correspondence onto `finishSet M`. The tentative finish set is the
principal relocation (subtask `many_link_locked_tentative`), and the Bi- and Uni-aperiodic cases
are the subtasks `many_link_locked_bi` and `many_link_locked_uni`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 pp. 68–70 | `many_link_locked_without_merge` | PROVED (from the proved subtasks `many_link_locked_tentative`, `many_link_locked_bi`, `many_link_locked_uni`) |
| pp. 29–30 (finish rule reads `finishSet`) | `mll_landing` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If every internal point of `M` is sent onto `SEC(M)` by the standard finish rule, the landing
points together with `E(M)` are exactly `E(M) ∪ finishSet M`. -/
theorem mll_landing {M : Finset P} (hon : ∀ x ∈ intPts M, OnSEC M (stdFinish M x))
    (hne : (intPts M).Nonempty) :
    extPts M ∪ (intPts M).image (stdFinish M) = extPts M ∪ finishSet M := by
  classical
  have huniq : ∀ x ∈ intPts M, ∃! y, ∃ g, IsFinishCorr M g (finishSet M) ∧ g x = y := by
    intro x hx
    by_contra hn
    have hfx : stdFinish M x = x := by
      rw [show stdFinish M x = (if h : ∃! y, ∃ g, IsFinishCorr M g (finishSet M) ∧ g x = y
        then Classical.choose h.exists else x) from rfl, dite_eq_right hn]
    exact (fc_int_mem hx).2 (hfx ▸ hon x hx)
  have hspec : ∀ x ∈ intPts M,
      ∃ g, IsFinishCorr M g (finishSet M) ∧ g x = stdFinish M x := by
    intro x hx
    rw [show stdFinish M x = (if h : ∃! y, ∃ g, IsFinishCorr M g (finishSet M) ∧ g x = y
      then Classical.choose h.exists else x) from rfl, dite_eq_left (huniq x hx)]
    exact Classical.choose_spec (huniq x hx).exists
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨g0, hg0, -⟩ := hspec x0 hx0
  have hEI : ∀ z ∈ M, z ∉ extPts M → z ∈ intPts M := fun z hz he =>
    Finset.mem_filter.2 ⟨hz, fun ho => he (Finset.mem_filter.2 ⟨hz, ho⟩)⟩
  apply Finset.Subset.antisymm
  · intro y hy
    rcases Finset.mem_union.1 hy with he | hl
    · exact Finset.mem_union_left _ he
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨g, hgc, hgx⟩ := hspec x hx
      have hxE : x ∉ extPts M := fun he => (fc_int_mem hx).2 (fc_ext_mem he).2
      have hm := hgc.1.1.mapsTo (fc_int_mem hx).1
      rw [ite_eq_right hxE, hgx] at hm
      exact hm
  · intro y hy
    by_cases hyE : y ∈ extPts M
    · exact Finset.mem_union_left _ hyE
    · obtain ⟨z, hz, hzy⟩ := hg0.1.1.surjOn hy
      dsimp only at hzy
      have hzE : z ∉ extPts M := fun he => hyE (by rw [ite_eq_left he] at hzy; exact hzy ▸ he)
      rw [ite_eq_right hzE] at hzy
      have hzI := hEI z hz hzE
      obtain ⟨g, hgc, hgz⟩ := hspec z hzI
      have heq : g0 z = stdFinish M z :=
        (huniq z hzI).unique ⟨g0, hg0, rfl⟩ ⟨g, hgc, hgz⟩
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨z, hzI, by rw [← heq]; exact hzy⟩)

theorem many_link_locked_without_merge {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e) :
    ¬ IsLocked B ∨
      ((B.image (analogyClass B)).filter fun C => ¬ IsMovable B C).card <
        ((A.image (analogyClass A)).filter fun C => ¬ IsMovable A C).card := by
  have hI : (intPts (manyLinkMiddle A)).Nonempty := by
    rw [hm.internal]; exact h.2.2.2.1.image _
  have hB0 : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A := h.2.2.2.2
  have hB : B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A) := by
    rw [hB0]
    refine mll_landing ?_ hI
    intro x hx
    have hxB : stdFinish (manyLinkMiddle A) x ∈ B := by
      rw [hB0]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    have h1 := hg.onSEC _ hxB
    unfold OnSEC at h1 ⊢
    rw [hg.center_eq, hg.radius_eq] at h1
    rw [hm.center_eq, hm.radius_eq]
    exact h1
  have hR := many_link_locked_tentative hn h hm hg hp hl hc hsep
  by_cases hbi : alphaMin A = betaMin A
  · exact many_link_locked_bi hn h hm hg hp hl hc hsep hR hB hbi
  · exact many_link_locked_uni hn h hm hg hp hl hc hsep hR hB hbi

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
