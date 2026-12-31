module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkUnlockedNoAxis
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkUnlockedTargetReloc
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkUnlockedTargetSat

@[expose] public section

/-!
# Unlocked many-link step: the walkers land on the target relocation of the middle set

`M = manyLinkMiddle A`, `R = (intPts M).image (target M)`. Step (i) `¬ HasAxis (primeSet M)`
(`mlug_prime_no_axis`, #1082), step (ii) the first `tentativeFinish` branch is excluded
(`mlug_not_first_branch`, #1082), step (iii) `R` is a relocation (`mlug_target_reloc`, #1083),
so `tentativeFinish M = R`; step (iv) every point of `R` is satisfied in `E(M) ∪ R`
(`mlug_target_satisfied`, #1084), so `FinishOverride M R` fails (`n > 5`) and `finishSet M = R`;
step (v) `stdFinish M` maps `I(M)` onto `finishSet M \ E(M)` (#758 `finishSet_corr`,
`sro_image_eq`) and a relocation avoids `E(M)` (`mlug_reloc_sdiff`), so `manyLinkLanding A = R`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 66–68, finish rules pp. 29–30, Props. 4.1.16–4.1.22 pp. 26–32 | `mlug_landing_target` | PROVED (from subtasks #1082 `mlug_prime_no_axis`, `mlug_not_first_branch`; #1083 `mlug_target_reloc`; #1084 `mlug_target_satisfied`, all sorry-free) |
| relocations avoid the external points | `mlug_reloc_sdiff` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A relocation of `I(S)` avoids the external points (it lies inside open sectors). -/
theorem mlug_reloc_sdiff {S R : Finset P} (hR : IsRelocation S R) : R \ extPts S = R := by
  obtain ⟨f, ⟨-, hf⟩, rfl⟩ := hR
  rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
  intro y hy he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have h0 : cw (center S) (f x) (f x) = 0 := by unfold cw; rw [sub_self, fc_tm_zero]
  rcases (hf x hx).2 with hs | hs
  · exact lt_irrefl _ (hs _ he)
  · have := hs _ he
    rw [h0] at this
    linarith [(fc_cw_mem (center S) (f x) x).1]

theorem mlug_landing_target {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hu : ¬ IsLocked A) :
    ¬ HasAxis (primeSet (manyLinkMiddle A)) ∧
      IsRelocation (manyLinkMiddle A)
        ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))) ∧
      manyLinkLanding A = (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)) := by
  have hT := mlug_prime_no_axis hn h hm hg hp ha hb hsep hu
  have hR := mlug_target_reloc hn h hm hg hp ha hb hsep hu hT
  have hsat := mlug_target_satisfied hn h hm hg hp ha hb hsep hu hT hR
  have hnf := mlug_not_first_branch hn h hm hg hp ha hb hsep hu hT
  set M := manyLinkMiddle A with hM
  set R := (intPts M).image (target M) with hRdef
  have htf : tentativeFinish M = R := by
    unfold tentativeFinish
    simp only [hnf, ↓reduceIte]
    exact (ite_eq_left_iff.2 fun h => absurd hR h)
  have hcard : M.card = n := by rw [hM, hm.card_eq]; exact h.1
  have hfs : finishSet M = R := by
    have hno : ¬ FinishOverride M R := by
      rintro (hc | hne | ⟨x, hx, hns⟩)
      · omega
      · exact hne rfl
      · exact hns (hsat x hx)
    unfold finishSet
    simp only [htf]
    have hc : ¬ (IsLocked (extPts M ∪ R) ∧ IsUnlocking (extPts M ∪ R) R ∧ FinishOverride M R) :=
      fun hc => hno hc.2.2
    simp only [hc, ↓reduceIte]
  obtain ⟨⟨g, hg'⟩, -, huniq⟩ := finishSet_corr hn hcard hm.valid hm.ready
  refine ⟨hT, hR, ?_⟩
  unfold manyLinkLanding
  rw [← hM, sro_image_eq hg' huniq, hfs, mlug_reloc_sdiff hR]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
