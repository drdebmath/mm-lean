module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymmetry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePrincipalAnalogous
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk

@[expose] public section

/-!
# Unlocked many-link step: no axis of the principal-relocated middle set (non-first branch)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.11 p. 67 ("We claim that S* cannot be
symmetric"), Props. 4.1.4 and 4.1.22 (pp. 22-32), finish rules pp. 29-30. Subtask #1104 of #1082.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 67 ("We claim that S* cannot be symmetric"), Props. 4.1.4, 4.1.22 | `mlug_axis_nonfirst` | PROVED |

Proof. Let `M` be the middle set, `E = E(M)`, `P` its principal relocation and `T = E ∪ P`.
If `T` had an axis `v`, its reflection `F` (a frame, `mlgRef_reflect`) maps `T` onto itself.
(a) By Prop. 4.1.22 (`tpa_principal_analogous`) and `hnf`, `P` is an analogy class of `T`, so
`F` fixes `P` and hence `E` setwise (`mu_frame`). (b) The tentative finish set `R` is then
`F`-invariant: it is `P` or the target image, and targets commute with `F`
(`tts_target_symm`). (c) The finish set is `F`-invariant: without the override it is `R`; the
Uni-aperiodic override cannot occur since `F` reverses orientation and fixes `E ∪ R`
(`fc_alphaMin`); in the antipodal-pair override the unique pair is mapped to a pair with the
same defining properties (`tss_reloc_image`, `onSEC_frame`, `fc_isAnalogyClass_frame`).
(d) `manyLinkLanding A = finishSet M \ E` (`finishSet_corr`, `sro_image_eq`), so
`B = E ∪ finishSet M` is `F`-invariant and, with `center B = center T`, `v` is an axis of `B`,
contradicting `hb`. Uses `h`, `hm`, `hg.center_eq`, `hb`, `hnf`; the hypotheses `hp`, `ha`,
`hsep`, `hu` of the fixed stub are not needed. Standard axioms only.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The reflection in the line through `c` with direction `v` keeps antipodality about `c`:
if `x - c = -(y - c)` then the reflected points satisfy the same relation. Used in step (c)
to map the antipodal finish pair to an antipodal pair. -/
theorem mlug_reflect_anti {c v x y : P} (h : x - c = -(y - c)) :
    reflect c v x - c = -(reflect c v y - c) := by
  have hy : y = c - (x - c) := by
    calc y = c - (-(y - c)) := by abel
      _ = c - (x - c) := by rw [h]
  subst hy
  apply mlg_pt_ext <;>
    simp only [reflect, dot, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul] <;> ring

/-- No point of a relocation `R` of `I(S)` is an external point of `S`: each relocated point
shares a main sector of `E(S)` with an internal point (`fr_sameSector_ne`). -/
theorem mlug_reloc_disj {S R : Finset P} (hR : IsRelocation S R) :
    ∀ p ∈ R, p ∉ extPts S := by
  intro p hp
  obtain ⟨f, hf, rfl⟩ := hR
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
  exact fr_sameSector_ne (hf.2 z hz).2

/-- For a Valid `S` and a relocation `R` of `I(S)`, the set `E(S) ∪ R` has the centre and radius
of `SED(S)`: it contains `E(S)` and lies on `SEC(S)` (`ft_center_radius`). -/
theorem mlug_reloc_center {S R : Finset P} (hS : IsValid S) (hR : IsRelocation S R) :
    center (extPts S ∪ R) = center S ∧ radius (extPts S ∪ R) = radius S :=
  ft_center_radius (ft_valid_nonempty hS) Finset.subset_union_left (by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact (Finset.mem_filter.1 h).2
    · exact fr_reloc_onSEC hR h)

/-- Lemma 5.3.11 p. 67 ("S* cannot be symmetric"), non-first branch: for `n > 5` and a standard
Valid link `A → B` with the radial and relocation facts, if `B` has no axis and no analogy class
of `E(M) ∪ P` strictly contains the principal relocation `P` (`hnf`, so the first branch of the
tentative finish set is excluded), then `primeSet M = E(M) ∪ P` of the middle set
`M = manyLinkMiddle A` has no axis. The hypotheses `hp`, `ha`, `hsep`, `hu` are not used. -/
theorem mlug_axis_nonfirst {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hu : ¬ IsLocked A)
    (hnf : ¬ ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C) :
    ¬ HasAxis (primeSet (manyLinkMiddle A)) := by
  obtain ⟨hcard, -, -, -, hB0⟩ := h
  have hB : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A := hB0
  set M := manyLinkMiddle A with hMdef
  have hMv : IsValid M := hm.valid
  have hMr : IsReady M := hm.ready
  have hMcard : M.card = n := by rw [hm.card_eq, hcard]
  have hn' : 5 < M.card := by omega
  have hprime : primeSet M = extPts M ∪ principalReloc M := by
    simp only [primeSet, hMr, ite_true]
  intro hax
  rw [hprime] at hax
  obtain ⟨v, hv0, hvimg⟩ := hax
  have hPrel : IsRelocation M (principalReloc M) := (std_principalReloc_spec hMv).1
  have hPE := mlug_reloc_disj hPrel
  obtain ⟨hTV, -⟩ := std_relocation_valid hMv hPrel
  have hTne : (extPts M ∪ principalReloc M).Nonempty := ft_valid_nonempty hTV
  have hTC : ¬ IsCoRadial (extPts M ∪ principalReloc M) := hTV.2.1
  obtain ⟨hcT, hrT⟩ := mlug_reloc_center hMv hPrel
  have hs : dot v v ≠ 0 := by
    rw [← mlg_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv0)
  obtain ⟨F, hFe, hdet⟩ : ∃ F : Frame,
      F.toLocal = reflect (center (extPts M ∪ principalReloc M)) v ∧ ¬ 0 < F.R.det :=
    ⟨mlgFrame _ (mlgRef v v) (mlgRef_orth hs rfl), funext (mlgRef_reflect hs),
      mlgRef_det hs rfl⟩
  have hFT : (extPts M ∪ principalReloc M).image F.toLocal = extPts M ∪ principalReloc M := by
    rw [hFe]; exact hvimg
  have hcardF : ∀ X : Finset P, (X.image F.toLocal).card = X.card :=
    fun X => Finset.card_image_of_injective _ (frame_injective F)
  have hmuF : ∀ z ∈ extPts M ∪ principalReloc M,
      mu (extPts M ∪ principalReloc M) (F.toLocal z) = mu (extPts M ∪ principalReloc M) z := by
    intro z hz; have := mu_frame F hTne hTC hz; rwa [hFT] at this
  have hFmem : ∀ z ∈ extPts M ∪ principalReloc M,
      F.toLocal z ∈ extPts M ∪ principalReloc M := by
    intro z hz; rw [← hFT]; exact Finset.mem_image_of_mem _ hz
  -- (a) `P` is an analogy class of `T`
  have hpa := tpa_principal_analogous hn' hMv hMr
  have hcls : ∀ p ∈ principalReloc M,
      analogyClass (extPts M ∪ principalReloc M) p = principalReloc M := by
    intro p hp
    have hsub : principalReloc M ⊆ analogyClass (extPts M ∪ principalReloc M) p := fun q hq =>
      Finset.mem_filter.2 ⟨Finset.mem_union_right _ hq, hpa q hq p hp⟩
    by_contra hne
    exact hnf ⟨_, ⟨p, Finset.mem_union_right _ hp, rfl⟩,
      Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hne h.symm⟩⟩
  -- (b) `F` fixes `P` and `E`
  have hFP : (principalReloc M).image F.toLocal = principalReloc M := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
      rw [← hcls q0 hq0]
      exact Finset.mem_filter.2 ⟨hFmem _ (Finset.mem_union_right _ hq0),
        hmuF _ (Finset.mem_union_right _ hq0)⟩
    · rw [hcardF]
  have hFE : (extPts M).image F.toLocal = extPts M := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
      rcases Finset.mem_union.1 (hFmem _ (Finset.mem_union_left _ hq0)) with h | h
      · exact h
      · exfalso
        rw [← hFP] at h
        obtain ⟨q1, hq1, hq1e⟩ := Finset.mem_image.1 h
        have h10 : q1 = q0 := frame_injective F hq1e
        exact hPE q1 hq1 (by rw [h10]; exact hq0)
    · rw [hcardF]
  -- the target image is `F`-invariant
  have hFTr : IsRelocation M ((intPts M).image (target M)) →
      ((intPts M).image (target M)).image F.toLocal = (intPts M).image (target M) := by
    intro hrel
    by_cases hτ : ∃ τ, IsTargetMap M τ
    swap
    · rcases (intPts M).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
      · rw [h0]; simp
      · exfalso
        have hon := fr_reloc_onSEC hrel (Finset.mem_image_of_mem (target M) ha)
        have hta : target M a = a := by
          rw [target, dite_eq_right_of_eq_false (eq_false hτ)]
        rw [hta] at hon
        exact (Finset.mem_filter.1 ha).2 hon
    obtain ⟨σ, hσ, hσE, hsym⟩ := tts_target_symm hn' hMv hMr hτ
    rw [hprime] at hσ
    have hextS : extPts M ⊆ M := Finset.filter_subset _ _
    have hσI : ∀ a ∈ intPts M, σ a ∈ principalReloc M := by
      intro a ha
      have haS : a ∈ M := (Finset.mem_filter.1 ha).1
      have hmem : σ a ∈ extPts M ∪ principalReloc M := hσ.1.mapsTo (Finset.mem_coe.2 haS)
      rcases Finset.mem_union.1 hmem with h | h
      · exfalso
        have h1 : σ (σ a) = σ a := hσE _ h
        have h2 : σ a = a :=
          hσ.1.injOn (Finset.mem_coe.2 (hextS h)) (Finset.mem_coe.2 haS) h1
        have hon : OnSEC M (σ a) := (Finset.mem_filter.1 h).2
        rw [h2] at hon
        exact (Finset.mem_filter.1 ha).2 hon
      · exact h
    have hσsurj : ∀ p ∈ principalReloc M, ∃ b ∈ intPts M, σ b = p := by
      intro p hp
      obtain ⟨b, hb, hbp⟩ :=
        hσ.1.surjOn (Finset.mem_coe.2 (Finset.mem_union_right (extPts M) hp))
      have hb' : b ∈ M := Finset.mem_coe.1 hb
      refine ⟨b, Finset.mem_filter.2 ⟨hb', fun hon => ?_⟩, hbp⟩
      have hbE : b ∈ extPts M := Finset.mem_filter.2 ⟨hb', hon⟩
      exact hPE p hp (by rw [← hbp, hσE b hbE]; exact hbE)
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hq0
      have hm' : F.toLocal (σ a') ∈ principalReloc M := by
        rw [← hFP]; exact Finset.mem_image_of_mem _ (hσI a' ha')
      obtain ⟨b', hb', hbe⟩ := hσsurj _ hm'
      rw [hsym F hFE hFP a' ha' b' hb' hbe.symm]
      exact Finset.mem_image_of_mem _ hb'
    · rw [hcardF]
  -- (b') the tentative finish set is a relocation and `F`-invariant
  have hRspec : IsRelocation M (tentativeFinish M) ∧
      (tentativeFinish M).image F.toLocal = tentativeFinish M := by
    unfold tentativeFinish
    rw [ite_eq_right hnf]
    split_ifs with hrel
    · exact ⟨hrel, hFTr hrel⟩
    · exact ⟨hPrel, hFP⟩
  obtain ⟨hRrel, hFR⟩ := hRspec
  -- (c) the finish set is `F`-invariant
  have hOn : ∀ z, OnSEC M z → OnSEC M (F.toLocal z) := by
    intro z hz
    have h1 : OnSEC (extPts M ∪ principalReloc M) z := by
      unfold OnSEC at hz ⊢; rw [hcT, hrT]; exact hz
    have h2 := (onSEC_frame F hTne z).2 h1
    rw [hFT] at h2
    unfold OnSEC at h2 ⊢; rw [hcT, hrT] at h2; exact h2
  have hFin : (finishSet M).image F.toLocal = finishSet M := by
    have hT'img : (extPts M ∪ tentativeFinish M).image F.toLocal =
        extPts M ∪ tentativeFinish M := by
      rw [Finset.image_union, hFE, hFR]
    obtain ⟨hT'V, -⟩ := std_relocation_valid hMv hRrel
    have hnotU : ¬ IsUniAperiodic (extPts M ∪ tentativeFinish M) := by
      rintro ⟨-, hne⟩
      apply hne
      have := fc_alphaMin F (ft_valid_nonempty hT'V) hT'V.2.1
      rw [hT'img, ite_eq_right hdet] at this
      exact this
    unfold finishSet
    dsimp only
    by_cases hL : IsLocked (extPts M ∪ tentativeFinish M) ∧
        IsUnlocking (extPts M ∪ tentativeFinish M) (tentativeFinish M) ∧
        FinishOverride M (tentativeFinish M)
    · rw [ite_eq_left hL, ite_eq_right hnotU]
      by_cases hR' : ∃! R', IsRelocation M R' ∧ R'.card = 2 ∧
          (∀ x ∈ R', ∀ y ∈ R', x ≠ y → Antipodal M x y) ∧ IsAnalogyClass (extPts M ∪ R') R'
      · rw [dite_eq_left hR']
        obtain ⟨hrel', hc2, hant, hcl⟩ := Classical.choose_spec hR'.exists
        have hC' : ¬ IsCoRadial (extPts M ∪ Classical.choose hR'.exists) :=
          (std_relocation_valid hMv hrel').1.2.1
        refine hR'.unique ⟨?_, ?_, ?_, ?_⟩ ⟨hrel', hc2, hant, hcl⟩
        · exact tss_reloc_image hMv F hFE hPrel (by rw [hFP]; exact hPrel) hrel'
        · rw [hcardF]; exact hc2
        · intro x' hx' y' hy' hne
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
          have hxy : x ≠ y := fun h => hne (by rw [h])
          obtain ⟨hox, hoy, hd⟩ := hant x hx y hy hxy
          refine ⟨hOn x hox, hOn y hoy, ?_⟩
          rw [← hcT] at hd ⊢
          rw [hFe]
          exact mlug_reflect_anti hd
        · have := (fc_isAnalogyClass_frame F hC').2 hcl
          rwa [Finset.image_union, hFE] at this
      · rw [dite_eq_right hR']; exact hFR
    · rw [ite_eq_right hL]; exact hFR
  -- (d) the landing set and `B`
  obtain ⟨⟨g, hg'⟩, -, huniq⟩ := finishSet_corr hn hMcard hMv hMr
  have hL : manyLinkLanding A = finishSet M \ extPts M := by
    unfold manyLinkLanding
    rw [← hMdef, sro_image_eq hg' huniq]
  have hFB : B.image F.toLocal = B := by
    rw [hB, hL, Finset.union_sdiff_self_eq_union, Finset.image_union, hFE, hFin]
  have hBc : center B = center (extPts M ∪ principalReloc M) := by
    rw [hg.center_eq, hcT, hm.center_eq]
  exact hb ⟨v, hv0, by rw [hBc, ← hFe]; exact hFB⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
