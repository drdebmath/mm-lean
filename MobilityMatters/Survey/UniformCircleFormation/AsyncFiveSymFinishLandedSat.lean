module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishRelocGeom
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishRelocUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTUnsat
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Five robots, Bi finish: exactly one satisfied point after landing

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_sym_finish_landed_satisfied` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Middle configuration of a five-robot Bi finish link. Given a valid chain link `A → B` with a common axis `v` of `A` and `B`, and the Bi finish guard on the middle set `M` (walkers replaced by their anti-feet), it shows: `M` is valid with the same centre and radius as `A`; `principalReloc M` is a relocation of `M`; `extPts M` has 3 points; and both `extPts M` and `principalReloc M` are invariant under the reflection in `v` through the centre of `A`. -/
private theorem fsls_mid {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) :
    let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
    IsValid M ∧ center M = center A ∧ radius M = radius A ∧
      IsRelocation M (principalReloc M) ∧ (extPts M).card = 3 ∧
      (extPts M).image (reflect (center A) v) = extPts M ∧
      (principalReloc M).image (reflect (center A) v) = principalReloc M := by
  intro M
  obtain ⟨hM5, hMv, hcM, hrM⟩ : M.card = 5 ∧ IsValid M ∧ center M = center A ∧
      radius M = radius A := five_sym_finish_middle h hvA hvB hguard
  have hrel := (std_principalReloc_spec hMv).1
  have hP2 : (principalReloc M).card = 2 := hguard.2.1
  have hI2 : (intPts M).card = 2 := by
    obtain ⟨f, hf, hP⟩ := hrel
    rw [hP, Finset.card_image_of_injOn hf.1] at hP2
    exact hP2
  have hE3 : (extPts M).card = 3 := by
    have hpart : (extPts M).card + (intPts M).card = M.card :=
      Finset.card_filter_add_card_filter_not (s := M) (OnSEC M)
    omega
  have hs := (fsru_dot_pos hvA.1).ne'
  let F := mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)
  have hF : F.toLocal = reflect (center A) v := funext (mlgRef_reflect hs)
  have hAF : A.image F.toLocal = A := hF.symm ▸ hvA.2
  have hWF := walkerEquivariant_fiveWalker F A h.2.1
  rw [hAF] at hWF
  have hAnti : ((fiveWalker A).image (antiFoot A)).image F.toLocal =
      ((fiveWalker A).image F.toLocal).image (antiFoot A) := by
    simp only [Finset.image_image]
    apply Finset.image_congr
    intro x _
    have hx := antiFoot_frame F (ft_valid_nonempty h.2.1) x
    rw [hAF] at hx
    exact hx.symm
  have hMF : M.image F.toLocal = M := by
    dsimp only [M]
    rw [Finset.image_union, Finset.image_sdiff _ _ (frame_injective F), hAF, hAnti, ← hWF]
  have hEF := extPts_frame F (ft_valid_nonempty hMv)
  have hPF := std_principalReloc_frame F hMv
  rw [hMF, hF] at hEF hPF
  exact ⟨hMv, hcM, hrM, hrel, hE3, hEF.symm, hPF.symm⟩

/-- For `e ≠ c` and `x ≠ c`, the cosine of the clockwise angle `cw c e x`, times `‖e - c‖ * ‖x - c‖`, equals the dot product `dot (e - c) (x - c)`. -/
private theorem fsls_cos {c e x : P} (he : e ≠ c) (hx : x ≠ c) :
    Real.cos (cw c e x) * (‖e - c‖ * ‖x - c‖) = dot (e - c) (x - c) := by
  simpa only [mlg_cplx_norm] using mlg_cos_cw he hx

/-- If `v ≠ 0` and `cross v w = 0` (so `w` is parallel to `v`), then `w` is the scalar multiple `(dot v w / dot v v) • v`. -/
private theorem fsls_parallel {v w : P} (hv : v ≠ 0) (hw : cross v w = 0) :
    w = (dot v w / dot v v) • v := by
  have hs := (fsru_dot_pos hv).ne'
  apply mlg_pt_ext
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hs).2
    unfold dot cross at *
    linear_combination -v.ofLp 1 * hw
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hs).2
    unfold dot cross at *
    linear_combination v.ofLp 0 * hw

/-- The dot product is homogeneous in the first argument: `dot (k • v) w = k * dot v w`. -/
private theorem fsls_dot_smul (k : ℝ) (v w : P) : dot (k • v) w = k * dot v w := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Orientation of a pair swapped by an involutive isometry `s` about `c`. Assume `s (s x) = x`, `s` preserves the distance to `c`, the angle at `e` satisfies `cw c e (s x) = cw c x e`, and `x ≠ s x`. Then the pair `{x, s x}` can be written as `{z, s z}` with `0 < cw c e z < π` and `cw c e (s z) = 2π - cw c e z`, i.e. one of the two points lies in the open half-turn from `e`. -/
private theorem fsls_orient {c : P} {s : P → P} {e x : P}
    (hInv : s (s x) = x) (hd : ‖s x - c‖ = ‖x - c‖)
    (hangle : cw c e (s x) = cw c x e) (hne : x ≠ s x) :
    ∃ z, {x, s x} = ({z, s z} : Finset P) ∧ 0 < cw c e z ∧ cw c e z < Real.pi ∧
      cw c e (s z) = 2 * Real.pi - cw c e z := by
  have hneq : cw c e x ≠ cw c e (s x) := fun h => hne (mlg_eq_of_cw hd.symm h)
  have hpos : 0 < cw c e x := by
    by_contra! hn
    have hz := le_antisymm hn (fc_cw_mem c e x).1
    have he := mht_cw_ge (e := e) (p := x) (q := e) (by rw [hz, fc_cw_self])
    rw [hangle, he, hz, fc_cw_self, sub_zero] at hneq
    exact hneq rfl
  have hs : cw c e (s x) = 2 * Real.pi - cw c e x := by
    rw [hangle, mht_cw_lt (e := e) (p := x) (q := e) (by rwa [fc_cw_self])]
    rw [fc_cw_self]
    ring
  rcases lt_or_gt_of_ne hneq with h | h
  · exact ⟨x, rfl, hpos, by linarith, hs⟩
  · refine ⟨s x, by rw [hInv, Finset.pair_comm], by linarith [(fc_cw_mem c e x).2],
      by linarith, ?_⟩
    rw [hInv, hs]
    ring

/-- Satisfaction criterion for a point of a valid set. For a valid `S` all of whose points lie on its smallest enclosing circle and which has an axis, a point `x ∈ S` is `Satisfied` exactly when the sum of the clockwise angles `cw (center S) x z` over `z ∈ S` equals `π * (|S| - 1)`. -/
private theorem fsls_sat_iff {S : Finset P} (hS : IsValid S) (hsec : ∀ z ∈ S, OnSEC S z)
    (ha : HasAxis S) {x : P} (hx : x ∈ S) :
    Satisfied S x ↔ ∑ z ∈ S, cw (center S) x z = Real.pi * ((S.card : ℝ) - 1) := by
  have ht := target_eq_of_isTargetMap_axis hS (by rw [primeSet_eq_of_onSEC hS hsec]; exact ha)
    (symMeanTarget_isTargetMap hS hsec ha) x hx
  let d : ℝ := ((∑ z ∈ S, cw (center S) x z) - Real.pi * ((S.card : ℝ) - 1)) / S.card
  have hdform : symMeanTarget S x = fr_pt (center S) (radius S) (argAt (center S) x - d) := by
    simp [symMeanTarget, symMeanPhase, d, polyVertex, fr_pt]
  rw [Satisfied, mlg_foot_self (ft_radius_pos hS) (hsec x hx), ht, hdform]
  have hN : 1 < (S.card : ℝ) := by
    exact_mod_cast (show 1 < S.card by have := hS.1; omega)
  have hNp : 0 < (S.card : ℝ) := by linarith
  have hzero : d = 0 ↔ (∑ z ∈ S, cw (center S) x z) = Real.pi * ((S.card : ℝ) - 1) := by
    dsimp [d]
    rw [div_eq_zero_iff, or_iff_left hNp.ne', sub_eq_zero]
  rw [← hzero]
  have hcw : cw (center S) x (fr_pt (center S) (radius S) (argAt (center S) x - d)) =
      toIcoMod Real.two_pi_pos 0 d := by
    rw [fr_cw_pt_right _ _ (ft_radius_pos hS)]
    congr 1
    ring
  have hslo : 0 ≤ ∑ z ∈ S, cw (center S) x z :=
    Finset.sum_nonneg fun z _ => (fc_cw_mem _ _ _).1
  have hshi : (∑ z ∈ S, cw (center S) x z) ≤ (S.card : ℝ) * (2 * Real.pi) := by
    calc
      _ ≤ ∑ _z ∈ S, 2 * Real.pi :=
        Finset.sum_le_sum fun z _ => (fc_cw_mem (center S) x z).2.le
      _ = _ := by simp
  have hl : -(2 * Real.pi) < d := (lt_div_iff₀ hNp).2
    (by nlinarith [mul_pos (by linarith : 0 < (S.card : ℝ) + 1) Real.pi_pos])
  have hu : d < 2 * Real.pi := (div_lt_iff₀ hNp).2
    (by nlinarith [mul_pos (sub_pos.mpr hN) Real.pi_pos])
  constructor
  · intro he
    rw [← he, fc_cw_self] at hcw
    by_cases hnonneg : 0 ≤ d
    · rwa [fc_tm_nonneg hnonneg hu, eq_comm] at hcw
    · rw [fc_tm_neg hl.le (lt_of_not_ge hnonneg)] at hcw
      linarith
  · intro hd
    apply mlg_eq_of_cw (p := x)
    · rw [← dist_eq_norm, ← dist_eq_norm, fr_pt_dist _ (ft_radius_pos hS).le]
      exact hsec x hx
    · rw [fc_cw_self, hcw, hd, fc_tm_zero]

/-- Validity and centre facts for the landed set and the intermediate set. Under a valid chain link with common axis `v`, the Bi finish guard, `B = extPts M ∪ R` and `R` a relocation of the middle set `M`, it shows: `B` is valid, all its points lie on its smallest enclosing circle, and its centre is that of `A`; and the same three facts hold for `T = extPts M ∪ principalReloc M`, which additionally has `v` as an axis. -/
private theorem fsls_sets {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard : FiveBiFinishCase
      (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
        principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)))
      (principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))))
    {R : Finset P}
    (hB : B = extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪ R)
    (hrel : IsRelocation ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) R) :
    IsValid B ∧ (∀ x ∈ B, OnSEC B x) ∧ center B = center A ∧
      IsValid (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
        principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) ∧
      (∀ x ∈ extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
        principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)),
        OnSEC (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
          principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) x) ∧
      center (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
        principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) = center A ∧
      IsAxis (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
        principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) v := by
  let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
  obtain ⟨hMv, hcM, _, hP, _, hEimg, hPimg⟩ := fsls_mid h hvA hvB hguard
  have hcenter {Q : Finset P} (hQ : IsRelocation M Q) :
      center (extPts M ∪ Q) = center A :=
    (ft_center_radius (ft_valid_nonempty hMv) Finset.subset_union_left (by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact (fc_ext_mem hz).2
      · exact fr_reloc_onSEC hQ hz)).1.trans hcM
  obtain ⟨hBv, hBsec⟩ := std_relocation_valid hMv hrel
  obtain ⟨hTv, hTsec⟩ := std_relocation_valid hMv hP
  have hcB := hcenter hrel
  have hcT := hcenter hP
  refine ⟨hB.symm ▸ hBv, hB.symm ▸ hBsec, hB.symm ▸ hcB, hTv, hTsec, hcT, hvA.1, ?_⟩
  rw [hcT, Finset.image_union, hEimg, hPimg]

/-- Coordinates of the exterior and principal relocation points. Under a valid chain link with common axis `v` and the Bi finish guard, there are `e0, e1, p1` with `extPts M = {e0, e1, s e1}` and `principalReloc M = {p1, s p1}` (where `s` is the reflection in `v` through the centre of `A`), `e0` on the axis (`cross v (e0 - c) = 0`), the clockwise angles from `e0` ordered `0 < cw e0 p1 < cw e0 e1 < π`, and the mirrored points having angles `2π` minus those of `e1` and `p1`. The guard is used to rule out the other order of `p1` and `e1`. -/
private theorem fsls_ep {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard : FiveBiFinishCase
      (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
        principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)))
      (principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)))) :
    ∃ e0 e1 p1 : P,
      extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) =
        {e0, e1, reflect (center A) v e1} ∧
      principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) =
        {p1, reflect (center A) v p1} ∧
      cross v (e0 - center A) = 0 ∧
      0 < cw (center A) e0 p1 ∧ cw (center A) e0 p1 < cw (center A) e0 e1 ∧
      cw (center A) e0 e1 < Real.pi ∧
      cw (center A) e0 (reflect (center A) v e1) = 2 * Real.pi - cw (center A) e0 e1 ∧
      cw (center A) e0 (reflect (center A) v p1) = 2 * Real.pi - cw (center A) e0 p1 := by
  let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
  let c := center A
  let s := reflect c v
  let E := extPts M
  let Pr := principalReloc M
  obtain ⟨hMv, hcM, _, hPr, hE3, hEs, hPs⟩ := fsls_mid h hvA hvB hguard
  change IsValid M at hMv
  change center M = c at hcM
  change IsRelocation M Pr at hPr
  change E.card = 3 at hE3
  change E.image s = E at hEs
  change Pr.image s = Pr at hPs
  have hr := ft_radius_pos hMv
  have hv := (fsru_dot_pos hvA.1).ne'
  let F := mlgFrame c (mlgRef v v) (mlgRef_orth hv rfl)
  have hF : F.toLocal = s := funext (mlgRef_reflect hv)
  have hFc : F.toLocal c = c := mlgFrame_center _ _ _
  have hdet : ¬ 0 < F.R.det := mlgRef_det hv rfl
  have hsInv (x : P) : s (s x) = x := ucf_reflect_reflect c v x hv
  have hsNorm (x : P) : ‖s x - c‖ = ‖x - c‖ := by
    have hd := frame_dist F x c
    rw [hFc, hF] at hd
    simpa [F, mlgFrame, secFrame, dist_eq_norm] using hd
  have hangle {e x : P} (he : s e = e) (hec : e ≠ c) (hxc : x ≠ c) :
      cw c e (s x) = cw c x e := by
    simpa only [hFc, hF, he, ite_eq_right hdet] using frame_cw F c e x hec hxc
  have hEd (x : P) (hx : x ∈ E) : dist x c = radius M := by
    rw [← hcM]
    exact (fc_ext_mem hx).2
  have hPd (x : P) (hx : x ∈ Pr) : dist x c = radius M := by
    rw [← hcM]
    exact fr_reloc_onSEC hPr hx
  have hne (x : P) (hx : dist x c = radius M) : x ≠ c := by
    rintro rfl
    rw [dist_self] at hx
    linarith
  have hEn (x : P) (hx : x ∈ E) := hne x (hEd x hx)
  have hPn (x : P) (hx : x ∈ Pr) := hne x (hPd x hx)
  have hfixTwo {e x : P} (he : s e = e) (hx : s x = x) (hec : e ≠ c) (hxc : x ≠ c)
      (hd : dist x c = dist e c) : x = e ∨ x = c - (e - c) := by
    have ha := hangle he hec hxc
    rw [hx] at ha
    have hd' : ‖x - c‖ = ‖e - c‖ := by simpa only [dist_eq_norm] using hd
    by_cases hz : cw c e x = 0
    · exact Or.inl (mlg_eq_of_cw hd' (hz.trans (fc_cw_self c e).symm))
    · have hp : 0 < cw c e x := lt_of_le_of_ne (fc_cw_mem c e x).1 (Ne.symm hz)
      rw [mht_cw_lt (e := e) (p := x) (q := e) (by rwa [fc_cw_self]), fc_cw_self] at ha
      apply Or.inr
      apply mlg_eq_of_cw
      · rw [show c - (e - c) - c = -(e - c) by abel, norm_neg]
        exact hd'
      · rw [mht_cw_pi hec]
        linarith
  have hsE (x : P) (hx : x ∈ E) : s x ∈ E := hEs ▸ Finset.mem_image_of_mem _ hx
  have hsP (x : P) (hx : x ∈ Pr) : s x ∈ Pr := hPs ▸ Finset.mem_image_of_mem _ hx
  obtain ⟨b, hbE, hbs⟩ : ∃ x ∈ E, x ≠ s x := by
    by_contra! hfix
    obtain ⟨e, he⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
    have hsub : E ⊆ {e, c - (e - c)} := by
      intro x hx
      exact Finset.mem_insert.2 ((hfixTwo (hfix e he).symm (hfix x hx).symm (hEn e he)
        (hEn x hx) ((hEd x hx).trans (hEd e he).symm)).imp id Finset.mem_singleton.mpr)
    have hle := Finset.card_le_card hsub
    have hpair := Finset.card_le_two (a := e) (b := c - (e - c))
    omega
  have hpair : ({b, s b} : Finset P) ⊆ E :=
    Finset.insert_subset hbE (Finset.singleton_subset_iff.2 (hsE b hbE))
  obtain ⟨e, he⟩ : ∃ e, E \ {b, s b} = {e} := by
    apply Finset.card_eq_one.1
    have hh := Finset.card_sdiff_add_card_eq_card hpair
    rw [Finset.card_pair hbs] at hh
    omega
  have heD : e ∈ E \ {b, s b} := he ▸ Finset.mem_singleton_self e
  obtain ⟨heE, heb⟩ := Finset.mem_sdiff.1 heD
  have hse : s e = e := by
    have hse' : s e ∈ E \ {b, s b} := by
      refine Finset.mem_sdiff.2 ⟨hsE e heE, ?_⟩
      intro hm
      apply heb
      rcases (show s e = b ∨ s e = s b by simpa using hm) with h | h
      · have he' : e = s b := by simpa only [hsInv] using congrArg s h
        simp [he']
      · have he' : e = b := by simpa only [hsInv] using congrArg s h
        simp [he']
    simpa only [he, Finset.mem_singleton] using hse'
  have hEform : E = {e, b, s b} := by
    calc
      E = (E \ {b, s b}) ∪ {b, s b} := (Finset.sdiff_union_of_subset hpair).symm
      _ = _ := by rw [he, Finset.singleton_union]
  have hPcard : Pr.card = 2 := hguard.2.1
  have hDisj (x : P) (hx : x ∈ Pr) : x ∉ E := by
    obtain ⟨f, hf, himg⟩ := hPr
    rw [himg] at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact mht_not_mem (hf.2 i hi).2
  obtain ⟨p, hpP, hps⟩ : ∃ x ∈ Pr, x ≠ s x := by
    by_contra! hfix
    have hsub : Pr ⊆ ({c - (e - c)} : Finset P) := by
      intro x hx
      rcases hfixTwo hse (hfix x hx).symm (hEn e heE) (hPn x hx)
        ((hPd x hx).trans (hEd e heE).symm) with hxe | hq
      · exact (hDisj x hx (hxe.symm ▸ heE)).elim
      · exact Finset.mem_singleton.2 hq
    have hh := Finset.card_le_card hsub
    rw [Finset.card_singleton, hPcard] at hh
    omega
  have hPform : Pr = {p, s p} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hpP (Finset.singleton_subset_iff.2 (hsP p hpP))
    · rw [Finset.card_pair hps, hPcard]
  obtain ⟨b', hb', hb0, hbpi, hbr⟩ :=
    fsls_orient (hsInv b) (hsNorm b) (hangle hse (hEn e heE) (hEn b hbE)) hbs
  obtain ⟨p', hp', hp0, hppi, hpr⟩ :=
    fsls_orient (hsInv p) (hsNorm p) (hangle hse (hEn e heE) (hPn p hpP)) hps
  rw [hb'] at hEform
  rw [hp'] at hPform
  change E = {e, b', s b'} at hEform
  change Pr = {p', s p'} at hPform
  have hp'P : p' ∈ Pr := by rw [hPform]; simp
  have hsp'P : s p' ∈ Pr := hsP p' hp'P
  have hb'E : b' ∈ E := by rw [hEform]; simp
  have hple : cw c e p' < cw c e b' := by
    by_contra! hpge
    have hpgt : cw c e b' < cw c e p' := by
      apply lt_of_le_of_ne hpge
      intro heq
      have hEq : b' = p' :=
        mlg_eq_of_cw (by simpa only [dist_eq_norm] using (hEd b' hb'E).trans (hPd p' hp'P).symm) heq
      exact hDisj p' hp'P (hEq ▸ hb'E)
    let T := E ∪ Pr
    have hTc : center T = c := by
      rw [← hcM]
      exact (ft_center_radius (ft_valid_nonempty hMv) Finset.subset_union_left (by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact (fc_ext_mem hx).2
        · exact fr_reloc_onSEC hPr hx)).1
    have hTv : IsValid T := (std_relocation_valid hMv hPr).1
    have hpNe : p' ≠ s p' := by
      intro heq
      have heq' := congrArg (cw c e) heq
      linarith
    have hcw : cwNext T p' = s p' := by
      apply fc_next_eq hTv.2.1
      · exact Finset.mem_erase.2 ⟨hpNe.symm, Finset.mem_union_right _ hsp'P⟩
      · intro x hx
        obtain ⟨hnp, hx⟩ := Finset.mem_erase.1 hx
        rw [hTc, mht_cw_ge (show cw c e p' ≤ cw c e (s p') by linarith)]
        rcases Finset.mem_union.1 hx with hx | hx
        · rw [hEform] at hx
          rcases (show x = e ∨ x = b' ∨ x = s b' by simpa using hx) with hxe | rfl | rfl
          · rw [hxe, mht_cw_lt (e := e) (p := p') (q := e) (by rwa [fc_cw_self]), fc_cw_self]
            linarith
          · rw [mht_cw_lt hpgt]
            linarith
          · rw [mht_cw_ge (show cw c e p' ≤ cw c e (s b') by linarith)]
            linarith
        · rw [hPform] at hx
          rcases (show x = p' ∨ x = s p' by simpa using hx) with rfl | rfl
          · exact (hnp rfl).elim
          · exact (mht_cw_ge (show cw c e p' ≤ cw c e (s p') by linarith)).ge
    exact hguard.2.2.1 _ hp'P _ hsp'P ⟨hpNe, Or.inl hcw⟩
  exact ⟨e, b', p', hEform, hPform, fsru_fix hse, hp0, hple, hbpi, hbr, hpr⟩

/-- Position of an arbitrary two-point antipodal relocation. Under the hypotheses of `fsls_ep` (valid link, common axis `v`, Bi finish guard), let `R` be a relocation of two antipodal points whose offsets from the centre are perpendicular to `v`, and let `extPts M = {e0, e1, s e1}` with `e0` on the axis. Then `R = {r1, r2}` with `cw e0 r1 = π/2`, `cw e0 r2 = 3π/2`, and moreover `π/2 < cw e0 e1`. -/
private theorem fsls_reloc {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard : FiveBiFinishCase
      (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
        principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)))
      (principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))))
    {R : Finset P}
    (hcard : R.card = 2)
    (hanti : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      Antipodal ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) x y)
    (hperp : ∀ x ∈ R, dot v (x - center A) = 0)
    {e0 e1 : P}
    (hE : extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) =
        {e0, e1, reflect (center A) v e1})
    (he0 : cross v (e0 - center A) = 0)
    (he2 : cw (center A) e0 (reflect (center A) v e1) = 2 * Real.pi - cw (center A) e0 e1) :
    ∃ r1 r2 : P, R = {r1, r2} ∧ cw (center A) e0 r1 = Real.pi / 2 ∧
      cw (center A) e0 r2 = 3 * Real.pi / 2 ∧ Real.pi / 2 < cw (center A) e0 e1 := by
  let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
  let c := center A
  let b := reflect c v e1
  obtain ⟨_, hMv, hcM, _⟩ := five_sym_finish_middle h hvA hvB hguard
  change IsValid M at hMv
  change center M = c at hcM
  have hr := ft_radius_pos hMv
  have hEd (x : P) (hx : x ∈ extPts M) : dist x c = radius M := by
    rw [← hcM]
    exact (fc_ext_mem hx).2
  have he0E : e0 ∈ extPts M := by rw [hE]; simp
  have hne (x : P) (hx : dist x c = radius M) : x ≠ c := by
    rintro rfl
    rw [dist_self] at hx
    linarith
  have he0n := hne e0 (hEd e0 he0E)
  let k := dot v (e0 - c) / dot v v
  have hk : e0 - c = k • v := fsls_parallel hvA.1 he0
  have hk0 : k ≠ 0 := by
    intro hk0
    exact (sub_ne_zero.2 he0n) (by rw [hk, hk0, zero_smul])
  have hd (x : P) : dot (e0 - c) (x - c) = k * dot v (x - c) := by
    conv_lhs => rw [hk]
    exact fsls_dot_smul _ _ _
  have hfar : Real.pi / 2 < cw c e0 e1 := by
    by_contra! hsmall
    have hall (x : P) (hx : x ∈ extPts M) : 0 ≤ dot (e0 - c) (x - c) := by
      rw [← fsls_cos he0n (hne x (hEd x hx))]
      refine mul_nonneg ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hpos : 0 ≤ Real.cos (cw c e0 e1) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le
          (by linarith [(fc_cw_mem c e0 e1).1, Real.pi_pos]) hsmall
      rw [hE] at hx
      rcases (show x = e0 ∨ x = e1 ∨ x = b by simpa only [Finset.mem_insert,
        Finset.mem_singleton, b] using hx) with rfl | rfl | rfl
      · simp [fc_cw_self]
      · exact hpos
      · change 0 ≤ Real.cos (cw c e0 (reflect c v e1))
        rw [he2, Real.cos_two_pi_sub]
        exact hpos
    obtain ⟨_, _, _, _, _, ⟨x, hxE, hxn⟩, ⟨y, hyE, hyp⟩⟩ :=
      five_sym_finish_reloc_geom h hvA hvB hguard
    rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
    · have hnonneg := hall y hyE
      rw [hd] at hnonneg
      exact (mul_neg_of_neg_of_pos hkneg hyp).not_ge hnonneg
    · have hnonneg := hall x hxE
      rw [hd] at hnonneg
      exact (mul_neg_of_pos_of_neg hkpos hxn).not_ge hnonneg
  let r₁ := fr_pt c (radius M) (argAt c e0 - Real.pi / 2)
  let r₂ := c - (r₁ - c)
  have hr₁ : dist r₁ c = radius M := fr_pt_dist _ hr.le _
  have hr₁n := hne r₁ hr₁
  have hou : cw c e0 r₁ = Real.pi / 2 := by
    dsimp only [r₁]
    rw [fr_cw_pt_right _ _ hr, show argAt c e0 - (argAt c e0 - Real.pi / 2) = Real.pi / 2 by ring]
    exact fc_tm_nonneg (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hod : cw c e0 r₂ = 3 * Real.pi / 2 := by
    have hπ : cw c r₁ r₂ = Real.pi := mht_cw_pi hr₁n
    rcases le_or_gt (cw c e0 r₁) (cw c e0 r₂) with hl | hl
    · rw [mht_cw_ge hl, hou] at hπ
      linarith
    · rw [mht_cw_lt hl, hou] at hπ
      linarith [(fc_cw_mem c e0 r₂).1, Real.pi_pos]
  have hrv : dot v (r₁ - c) = 0 := by
    have hcos := fsls_cos he0n hr₁n
    rw [hou, Real.cos_pi_div_two, zero_mul, hd] at hcos
    exact (mul_eq_zero.1 hcos.symm).resolve_left hk0
  obtain ⟨u, hu, hR, _⟩ := fsru_pair hcard hanti
  change OnSEC M u at hu
  change R = {u, center M - (u - center M)} at hR
  rw [hcM] at hR
  have huN : dist u c = radius M := by rw [← hcM]; exact hu
  have huR : u ∈ R := by rw [hR]; simp
  have hnorm : dot (u - c) (u - c) = dot (r₁ - c) (r₁ - c) := by
    rw [← mlg_norm_sq, ← mlg_norm_sq, ← dist_eq_norm, ← dist_eq_norm, huN, hr₁]
  refine ⟨r₁, r₂, ?_, hou, hod, hfar⟩
  rcases fsru_pm hvA.1 (hperp u huR) hrv hnorm with he | he
  · rw [hR, sub_left_injective he]
  · have hEq : u = r₂ := by
      dsimp only [r₂]
      calc
        u = (u - c) + c := by abel
        _ = c - (r₁ - c) := by rw [he]; abel
    rw [hR, hEq, show c - (r₂ - c) = r₁ by dsimp only [r₂]; abel, Finset.pair_comm]

/-- The two mirrored exterior points are unsatisfied. For a valid set `T = {e0, e1, s e1, p1, s p1}` with axis `v`, centre `c` and the stated clockwise-angle ordering from `e0`, if the guard says that any two consecutive points with equal `mu` are both unsatisfied, then neither `e1` nor its reflection `reflect c v e1` is `Satisfied T`. The proof shows they are consecutive and have equal `mu` by reflection symmetry. -/
private theorem fsls_unsat {T : Finset P} {c v e0 e1 p1 : P} (hT : IsValid T)
    (hax : IsAxis T v) (hc : center T = c)
    (hTe : T = {e0, e1, reflect c v e1, p1, reflect c v p1})
    (hs0 : 0 < cw c e0 p1) (hst : cw c e0 p1 < cw c e0 e1) (ht : cw c e0 e1 < Real.pi)
    (he2 : cw c e0 (reflect c v e1) = 2 * Real.pi - cw c e0 e1)
    (hp2 : cw c e0 (reflect c v p1) = 2 * Real.pi - cw c e0 p1)
    (hguard : ∀ x ∈ T, ∀ y ∈ T, Consecutive T x y → mu T x = mu T y →
      ¬ Satisfied T x ∧ ¬ Satisfied T y) :
    ¬ Satisfied T e1 ∧ ¬ Satisfied T (reflect c v e1) := by
  have he1T : e1 ∈ T := by rw [hTe]; simp
  have he2T : reflect c v e1 ∈ T := by rw [hTe]; simp
  have hne : e1 ≠ reflect c v e1 := by
    intro he
    have h := congrArg (cw c e0) he
    linarith
  have hnext : cwNext T e1 = reflect c v e1 := by
    apply fc_next_eq hT.2.1 (Finset.mem_erase.2 ⟨hne.symm, he2T⟩)
    intro z hz
    obtain ⟨hz1, hz⟩ := Finset.mem_erase.1 hz
    rw [hTe, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hz
    have hb : cw c e0 e1 ≤ cw c e0 (reflect c v e1) := by linarith
    rw [hc, mht_cw_ge hb]
    rcases hz with hze | rfl | rfl | rfl | rfl
    · rw [hze, mht_cw_lt (e := e0) (p := e1) (q := e0) (by rw [fc_cw_self]; linarith),
        fc_cw_self]
      linarith
    · exact (hz1 rfl).elim
    · exact (mht_cw_ge hb).ge
    · rw [mht_cw_lt hst]
      linarith
    · rw [mht_cw_ge (show cw c e0 e1 ≤ cw c e0 (reflect c v p1) by linarith)]
      linarith
  have hs := (fsru_dot_pos hax.1).ne'
  let F := mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)
  have hF : F.toLocal = reflect c v := funext (mlgRef_reflect hs)
  have hTF : T.image F.toLocal = T := by rw [hF, ← hc]; exact hax.2
  have hmu := mu_frame F (ft_valid_nonempty hT) hT.2.1 he1T
  rw [hTF, hF] at hmu
  exact hguard _ he1T _ he2T ⟨hne, Or.inl hnext⟩ hmu.symm

/-- For five pairwise distinct points `a, b, c, d, e`, the sum of `f` over `{a, b, c, d, e}` is `f a + f b + f c + f d + f e`, and the cardinality of the set (cast to `ℝ`) is `5`. -/
private theorem fsls_sum5 (f : P → ℝ) {a b c d e : P} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) :
    ∑ z ∈ ({a, b, c, d, e} : Finset P), f z = f a + f b + f c + f d + f e ∧
      (({a, b, c, d, e} : Finset P).card : ℝ) = 5 := by
  constructor
  · rw [Finset.sum_insert (by simp [hab, hac, had, hae]),
      Finset.sum_insert (by simp [hbc, hbd, hbe]), Finset.sum_insert (by simp [hcd, hce]),
      Finset.sum_insert (by simp [hde]), Finset.sum_singleton]
    ring
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
    norm_num

/-- Flocchini2017Uniform, Thm 5.4.3, pp. 74–75. For five robots in a valid chain link `A → B` of the walker/finish rules, with common axis `v`, the Bi finish guard, and `B = extPts M ∪ R` where `R` is a relocation of the middle set `M` consisting of two antipodal points perpendicular to `v` in the analogy class of `B`, exactly one point of `B` is satisfied after landing: `(B.filter (Satisfied B)).card = 1`. The satisfied point is the axis point `e0`. -/
theorem five_sym_finish_landed_satisfied {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    {R : Finset P}
    (hB : B = extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪ R)
    (hrel : IsRelocation ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) R)
    (hcard : R.card = 2)
    (hanti : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      Antipodal ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) x y)
    (hcl : IsAnalogyClass B R)
    (hperp : ∀ x ∈ R, dot v (x - center A) = 0) :
    (B.filter (Satisfied B)).card = 1 := by
  have _ := hcl
  have hg : FiveBiFinishCase
      (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
        principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)))
      (principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) := hguard
  obtain ⟨hBv, hBsec, hBc, hTv, hTsec, hTc, hTax⟩ :=
    fsls_sets h hvA hvB hg hB hrel
  obtain ⟨e0, e1, p1, hE, hP, he0, hs0, hst, ht, he2, hp2⟩ := fsls_ep h hvA hvB hg
  obtain ⟨r1, r2, hR, hr1, hr2, htr⟩ :=
    fsls_reloc h hvA hvB hg hcard hanti hperp hE he0 he2
  set M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A) with hM
  set T := extPts M ∪ principalReloc M with hT
  set c := center A with hc
  set e2 := reflect c v e1 with he2d
  set p2 := reflect c v p1 with hp2d
  have hTe : T = {e0, e1, e2, p1, p2} := by
    rw [hT, hE, hP]
    simp only [Finset.insert_union, Finset.singleton_union]
  have hBe : B = {e0, e1, e2, r1, r2} := by
    rw [hB, hE, hR]
    simp only [Finset.insert_union, Finset.singleton_union]
  obtain ⟨hu1, hu2⟩ := fsls_unsat hTv hTax hTc hTe hs0 hst ht he2 hp2 hg.2.2.2
  have hpi := Real.pi_pos
  have h00 : cw c e0 e0 = 0 := fc_cw_self c e0
  have hd : ∀ x y : P, cw c e0 x ≠ cw c e0 y → x ≠ y := fun x y hxy he => hxy (by rw [he])
  have d01 : e0 ≠ e1 := hd _ _ (by linarith)
  have d02 : e0 ≠ e2 := hd _ _ (by linarith)
  have d0p1 : e0 ≠ p1 := hd _ _ (by linarith)
  have d0p2 : e0 ≠ p2 := hd _ _ (by linarith)
  have d0r1 : e0 ≠ r1 := hd _ _ (by linarith)
  have d0r2 : e0 ≠ r2 := hd _ _ (by linarith)
  have d12 : e1 ≠ e2 := hd _ _ (by linarith)
  have d1p1 : e1 ≠ p1 := hd _ _ (by linarith)
  have d1p2 : e1 ≠ p2 := hd _ _ (by linarith)
  have d1r1 : e1 ≠ r1 := hd _ _ (by linarith)
  have d1r2 : e1 ≠ r2 := hd _ _ (by linarith)
  have d2p1 : e2 ≠ p1 := hd _ _ (by linarith)
  have d2p2 : e2 ≠ p2 := hd _ _ (by linarith)
  have d2r1 : e2 ≠ r1 := hd _ _ (by linarith)
  have d2r2 : e2 ≠ r2 := hd _ _ (by linarith)
  have dpp : p1 ≠ p2 := hd _ _ (by linarith)
  have drr : r1 ≠ r2 := hd _ _ (by linarith)
  obtain ⟨hsumB, hcardB⟩ := fsls_sum5 (f := fun _ => (0 : ℝ)) d01 d02 d0r1 d0r2 d12 d1r1 d1r2
    d2r1 d2r2 drr
  obtain ⟨-, hcardT⟩ := fsls_sum5 (f := fun _ => (0 : ℝ)) d01 d02 d0p1 d0p2 d12 d1p1 d1p2
    d2p1 d2p2 dpp
  clear hsumB
  have hsB : ∀ x ∈ B, (Satisfied B x ↔
      cw c x e0 + cw c x e1 + cw c x e2 + cw c x r1 + cw c x r2 = 4 * Real.pi) := by
    intro x hx
    rw [fsls_sat_iff hBv hBsec ⟨v, hvB⟩ hx, hBc, hBe, hcardB,
      (fsls_sum5 (cw c x) d01 d02 d0r1 d0r2 d12 d1r1 d1r2 d2r1 d2r2 drr).1]
    constructor <;> intro hh <;> linarith
  have hsT : ∀ x ∈ T, (Satisfied T x ↔
      cw c x e0 + cw c x e1 + cw c x e2 + cw c x p1 + cw c x p2 = 4 * Real.pi) := by
    intro x hx
    rw [fsls_sat_iff hTv hTsec ⟨v, hTax⟩ hx, hTc, hTe, hcardT,
      (fsls_sum5 (cw c x) d01 d02 d0p1 d0p2 d12 d1p1 d1p2 d2p1 d2p2 dpp).1]
    constructor <;> intro hh <;> linarith
  have he1T : e1 ∈ T := by rw [hTe]; simp
  have he2T : e2 ∈ T := by rw [hTe]; simp
  have hkey : ∀ x ∈ B, (Satisfied B x ↔ x = e0) := by
    intro x hx
    rw [hsB x hx]
    have hx' := hx
    rw [hBe] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with hx0 | hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
    · simp only [iff_true]
      rw [h00]
      linarith
    · simp only [d01.symm, iff_false]
      have k0 := mht_cw_lt (c := c) (e := e0) (p := e1) (q := e0) (by linarith)
      have k2 := mht_cw_ge (c := c) (e := e0) (p := e1) (q := e2) (by linarith)
      have k3 := mht_cw_lt (c := c) (e := e0) (p := e1) (q := r1) (by linarith)
      have k4 := mht_cw_ge (c := c) (e := e0) (p := e1) (q := r2) (by linarith)
      have k5 := mht_cw_lt (c := c) (e := e0) (p := e1) (q := p1) (by linarith)
      have k6 := mht_cw_ge (c := c) (e := e0) (p := e1) (q := p2) (by linarith)
      have hself := fc_cw_self c e1
      intro hh
      exact hu1 ((hsT e1 he1T).2 (by linarith))
    · simp only [d02.symm, iff_false]
      have k0 := mht_cw_lt (c := c) (e := e0) (p := e2) (q := e0) (by linarith)
      have k1 := mht_cw_lt (c := c) (e := e0) (p := e2) (q := e1) (by linarith)
      have k3 := mht_cw_lt (c := c) (e := e0) (p := e2) (q := r1) (by linarith)
      have k4 := mht_cw_ge (c := c) (e := e0) (p := e2) (q := r2) (by linarith)
      have k5 := mht_cw_lt (c := c) (e := e0) (p := e2) (q := p1) (by linarith)
      have k6 := mht_cw_ge (c := c) (e := e0) (p := e2) (q := p2) (by linarith)
      have hself := fc_cw_self c e2
      intro hh
      exact hu2 ((hsT e2 he2T).2 (by linarith))
    · simp only [d0r1.symm, iff_false]
      have k0 := mht_cw_lt (c := c) (e := e0) (p := r1) (q := e0) (by linarith)
      have k1 := mht_cw_ge (c := c) (e := e0) (p := r1) (q := e1) (by linarith)
      have k2 := mht_cw_ge (c := c) (e := e0) (p := r1) (q := e2) (by linarith)
      have k4 := mht_cw_ge (c := c) (e := e0) (p := r1) (q := r2) (by linarith)
      have hself := fc_cw_self c r1
      intro hh
      linarith
    · simp only [d0r2.symm, iff_false]
      have k0 := mht_cw_lt (c := c) (e := e0) (p := r2) (q := e0) (by linarith)
      have k1 := mht_cw_lt (c := c) (e := e0) (p := r2) (q := e1) (by linarith)
      have k2 := mht_cw_lt (c := c) (e := e0) (p := r2) (q := e2) (by linarith)
      have k3 := mht_cw_lt (c := c) (e := e0) (p := r2) (q := r1) (by linarith)
      have hself := fc_cw_self c r2
      intro hh
      linarith
  have hfil : B.filter (Satisfied B) = {e0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hs⟩
      exact (hkey x hx).1 hs
    · rintro rfl
      have hx : x ∈ B := by rw [hBe]; simp
      exact ⟨hx, (hkey x hx).2 rfl⟩
  rw [hfil, Finset.card_singleton]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
