module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymWalkerOrder
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymFixedTargetTransport
public import MobilityMatters.Survey.UniformCircleFormation.Shared.MsgImprovable

@[expose] public section

/-!
# Symmetric unlocked link: the walker-target relocation is satisfied

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 (pp. 66-68), finish set (pp. 29-30), with the FinishOverride guard (hub #984 deviation). Subtask of #1058.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 67-68 (the target relocation is satisfied) | `many_link_symmetric_reloc_satisfied` | PROVED (via the sorry-free subtask files AsyncManyLinkSymWalkerOrder (#1094) and AsyncManyLinkSymFixedTargetTransport (#1095); hn, hg, hp, hT are part of the frozen statement and unused) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- An unlocked source with walkers selects an improvable analogy class (thin application of the
shared `stdWalker_isImprovable_of_unlocked`, Shared/MsgImprovable.lean). -/
private theorem msr_improvable {n : ℕ} {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) (hu : ¬ IsLocked A) :
    IsImprovable A (stdWalker A) :=
  stdWalker_isImprovable_of_unlocked h hu

/-- The targets of the original walkers form a relocation of the intermediate
internal points, by reachability at the source and radial invariance. -/
private theorem msr_source_target_relocation {n : ℕ} {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) (hm : ManyLinkRadialFacts A)
    (himp : IsImprovable A (stdWalker A))
    (hinj : Set.InjOn (target A) (A : Set P)) :
    IsRelocation (manyLinkMiddle A) ((stdWalker A).image (target A)) := by
  classical
  let M := manyLinkMiddle A
  let W := stdWalker A
  have hWSub (x : P) (hx : x ∈ W) : x ∈ A := (Finset.mem_filter.mp hx).1
  have hA := h.2.1
  have hon := h.2.2.1
  have hrad := ft_radius_pos hA
  have hwit (z : P) (hz : z ∈ intPts M) : ∃ w ∈ W, antiFoot A w = z := by
    change z ∈ intPts (manyLinkMiddle A) at hz
    rw [hm.internal] at hz
    exact Finset.mem_image.mp hz
  let source (z : P) : P := if hz : z ∈ intPts M then Classical.choose (hwit z hz) else z
  have hsource (z : P) (hz : z ∈ intPts M) :
      source z ∈ W ∧ antiFoot A (source z) = z := by
    simp only [source, dite_eq_left hz]
    exact Classical.choose_spec (hwit z hz)
  let f : P → P := target A ∘ source
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy he
    change target A (source x) = target A (source y) at he
    have hx' := hsource x hx
    have hy' := hsource y hy
    have hxy := hinj (hWSub _ hx'.1) (hWSub _ hy'.1) he
    exact hx'.2.symm.trans ((congrArg (antiFoot A) hxy).trans hy'.2)
  · intro z hz
    have hs := hsource z hz
    have ht := std_target_onSEC hA hon (hWSub _ hs.1)
    constructor
    · change dist (target A (source z)) (center M) = radius M
      rwa [show center M = center A from hm.center_eq, show radius M = radius A from hm.radius_eq]
    · have hreach := himp.2.2 (source z) hs.1
      have harg : argAt (center A) (antiFoot A (source z)) = argAt (center A) (source z) :=
        mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hrad (hon _ (hWSub _ hs.1)))
      have he (e : P) (he : e ∈ extPts M) : e ∈ A.erase (source z) := by
        have hfix : e ∈ A \ W := by
          change e ∈ extPts (manyLinkMiddle A) at he
          rwa [hm.external] at he
        obtain ⟨heA, heW⟩ := Finset.mem_sdiff.mp hfix
        exact Finset.mem_erase.mpr ⟨fun h => heW (h.symm ▸ hs.1), heA⟩
      change SameSector (center M) (extPts M) z (target A (source z))
      rw [show center M = center A from hm.center_eq]
      nth_rw 1 [← hs.2]
      rcases hreach with hreach | hreach
      · exact Or.inl fun e he' => by
          simpa only [cw, harg] using hreach e (he e he')
      · exact Or.inr fun e he' => by
          simpa only [cw, harg] using hreach e (he e he')
  · ext q
    constructor
    · intro hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have hz : antiFoot A w ∈ intPts M := by
        change antiFoot A w ∈ intPts (manyLinkMiddle A)
        rw [hm.internal]
        exact Finset.mem_image_of_mem _ hw
      have hs := hsource _ hz
      have hradIso := mlg_rad_facts hA hon hm
      have hEq : source (antiFoot A w) = w := by
        apply hradIso.1.injOn (hWSub _ hs.1) (hWSub _ hw)
        have hsW : source (antiFoot A w) ∈ stdWalker A := hs.1
        simpa only [mlgRad, ite_eq_left hsW, ite_eq_left hw] using hs.2
      exact Finset.mem_image.mpr ⟨antiFoot A w, hz, congrArg (target A) hEq⟩
    · intro hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image_of_mem _ (hsource z hz).1

theorem many_link_symmetric_reloc_satisfied {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A)
    (hT : tentativeFinish (manyLinkMiddle A) = (stdWalker A).image (target A)) :
    ∀ x ∈ (stdWalker A).image (target A),
      Satisfied (extPts (manyLinkMiddle A) ∪ (stdWalker A).image (target A)) x := by
  classical
  have _unused : 5 < n ∧ ManyLinkRelocationFacts A B ∧
      IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)) ∧
      tentativeFinish (manyLinkMiddle A) = (stdWalker A).image (target A) :=
    ⟨hn, hg, hp, hT⟩
  clear _unused hn hg hp hT
  let W := stdWalker A
  let M := manyLinkMiddle A
  let R := W.image (target A)
  let T := extPts M ∪ R
  let f (z : P) := if z ∈ W then target A z else z
  have hv := h.2.1
  have hon := h.2.2.1
  have hW : W ⊆ A := Finset.filter_subset _ _
  have hE : extPts M = A \ W := hm.external
  have himp := msr_improvable h hu
  have hτ : IsTargetMap A (target A) := by
    have hex : ∃ τ, IsTargetMap A τ := by
      by_contra hnone
      obtain ⟨w, hw, hns⟩ := hm.some_unsatisfied
      apply hns
      exact (mlg_foot_self (ft_radius_pos hv) (hon w (hW hw))).trans
        (show target A w = w from dite_eq_right hnone).symm
    have heq : target A = Classical.choose hex := by
      funext x
      exact dite_eq_left hex
    rw [heq]
    exact Classical.choose_spec hex
  have hinj : Set.InjOn (target A) (A : Set P) := by
    obtain ⟨σ, φ, τ, hσ, -, ht, hcomp, -⟩ := hτ
    intro x hx y hy he
    rw [hcomp x hx, hcomp y hy] at he
    exact hσ.1.injOn hx hy (ht.1.injOn (hσ.1.mapsTo hx) (hσ.1.mapsTo hy) he)
  have hRel : IsRelocation M R := msr_source_target_relocation h hm himp hinj
  obtain ⟨hTv, honT⟩ := std_relocation_valid hm.valid hRel
  have hcr : center T = center A ∧ radius T = radius A := by
    obtain ⟨g, hg, hR⟩ := hRel
    have hOnM : ∀ z ∈ T, OnSEC M z := by
      intro z hz
      apply fc_union_onSEC hg
      rw [← hR]
      exact hz
    have hMne : M.Nonempty := Finset.card_pos.1 (by
      change 0 < (manyLinkMiddle A).card
      rw [hm.card_eq]
      have := hv.1
      omega)
    obtain ⟨hc, hr⟩ := ft_center_radius hMne (T := T) Finset.subset_union_left hOnM
    exact ⟨hc.trans hm.center_eq, hr.trans hm.radius_eq⟩
  have hfix (z : P) (hz : z ∈ A \ W) : f z = z :=
    ite_eq_right (Finset.mem_sdiff.1 hz).2
  have hmove (z : P) (hz : z ∈ W) : f z = target A z ∧ Reachable A z (target A z) :=
    ⟨ite_eq_left hz, himp.2.2 z hz⟩
  have havoid (w : P) (hw : w ∈ W) (z : P) (hz : z ∈ A \ W) : target A w ≠ z := by
    intro he
    have hz' := Finset.mem_sdiff.1 hz
    have hze : z ∈ A.erase w := Finset.mem_erase.2 ⟨fun e => hz'.2 (e.symm ▸ hw), hz'.1⟩
    exact fr_sameSector_ne (hmove w hw).2 (he.symm ▸ hze)
  have hf : Set.BijOn f (A : Set P) (T : Set P) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      by_cases hw : z ∈ W
      · change f z ∈ T
        rw [(hmove z hw).1]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
      · have hz' := Finset.mem_sdiff.2 ⟨hz, hw⟩
        change f z ∈ T
        rw [hfix z hz']
        exact Finset.mem_union_left _ (hE.symm ▸ hz')
    · intro x hx y hy hxy
      by_cases hxw : x ∈ W <;> by_cases hyw : y ∈ W
      · rw [(hmove x hxw).1, (hmove y hyw).1] at hxy
        exact hinj hx hy hxy
      · have hy' := Finset.mem_sdiff.2 ⟨hy, hyw⟩
        rw [(hmove x hxw).1, hfix y hy'] at hxy
        exact (havoid x hxw y hy' hxy).elim
      · have hx' := Finset.mem_sdiff.2 ⟨hx, hxw⟩
        rw [hfix x hx', (hmove y hyw).1] at hxy
        exact (havoid y hyw x hx' hxy.symm).elim
      · rwa [hfix x (Finset.mem_sdiff.2 ⟨hx, hxw⟩),
          hfix y (Finset.mem_sdiff.2 ⟨hy, hyw⟩)] at hxy
    · intro z hz
      change z ∈ extPts M ∪ R at hz
      rcases Finset.mem_union.1 hz with he | hr
      · have hz' := hE ▸ he
        exact ⟨z, Finset.sdiff_subset hz', hfix z hz'⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨w, hW hw, (hmove w hw).1⟩
  have hne : (A \ W).Nonempty := Finset.sdiff_nonempty.mpr fun hh =>
    hm.movable.2.1 (Finset.Subset.antisymm hW hh)
  have horder := many_link_walker_target_order hv hon hTv hcr.1 hτ hW hfix hne hmove hf
  obtain ⟨v, hvax⟩ := ha
  have hs : dot v v ≠ 0 := by rw [← inner_eq_dot]; exact inner_self_ne_zero.2 hvax.1
  let F := mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)
  have hF : F.toLocal = reflect (center A) v := funext (mlgRef_reflect hs)
  have hFA : A.image F.toLocal = A := by rw [hF]; exact hvax.2
  have hFAmem (z : P) (hz : z ∈ A) : F.toLocal z ∈ A :=
    hFA ▸ Finset.mem_image_of_mem _ hz
  obtain ⟨w, -, hw⟩ := hm.movable.1
  have hFW (z : P) (hz : z ∈ A) : F.toLocal z ∈ W ↔ z ∈ W := by
    have hmu := mu_frame F ⟨z, hz⟩ hv.2.1 hz
    rw [hFA] at hmu
    change F.toLocal z ∈ stdWalker A ↔ z ∈ stdWalker A
    rw [hw]
    simp only [analogyClass, Finset.mem_filter, hmu, hFAmem z hz, hz]
  have hfF (z : P) (hz : z ∈ A) : f (F.toLocal z) = F.toLocal (f z) := by
    by_cases hzw : z ∈ W
    · rw [(hmove _ ((hFW z hz).2 hzw)).1, (hmove _ hzw).1]
      have ht := std_target_frame F hv hz
      rwa [hFA] at ht
    · rw [hfix _ (Finset.mem_sdiff.2 ⟨hFAmem z hz, fun hw => hzw ((hFW z hz).1 hw)⟩),
        hfix _ (Finset.mem_sdiff.2 ⟨hz, hzw⟩)]
  have hImg : A.image f = T := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact hf.image_eq
  have hvT : IsAxis T v := by
    refine ⟨hvax.1, ?_⟩
    rw [hcr.1, ← hF]
    calc
      T.image F.toLocal = (A.image f).image F.toLocal := by rw [hImg]
      _ = (A.image F.toLocal).image f := by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr (fun z hz => (hfF z hz).symm)
      _ = T := by rw [hFA, hImg]
  obtain ⟨e, he⟩ := hne
  have heA := Finset.sdiff_subset he
  have hFe : f (reflect (center A) v e) = reflect (center A) v e := by
    rw [← hF, hfF e heA, hfix e he]
  have htransport := symmetric_target_transport_of_fixed_reflection_pair hv hTv hon honT
    hcr.1 hcr.2 horder hvax hvT heA (hfix e he) hFe
  intro x hx
  have hxT : x ∈ T := Finset.mem_union_right _ hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  have heq := htransport z (hW hz)
  rw [(hmove z hz).1] at heq
  change Satisfied T (target A z)
  unfold Satisfied
  rw [mlg_foot_self (ft_radius_pos hTv) (honT _ hxT), heq]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
