module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsgHalfdisk

@[expose] public section

/-!
# Lemma 5.3.12, Bi-aperiodic locked case: the perpendicular antipodal pair is a relocation

Source: [Flocchini2017Uniform] (arXiv version), finish-set definition p. 30 (Bi-aperiodic
branch), Proposition 4.1.20 and Lemma 5.3.12 pp. 68-69. Subtask of #1050.

| Source | Lean name | Status |
| --- | --- | --- |
| finish set p. 30, Prop. 4.1.20 p. 30 (R' = l' ∩ SEC is a relocation) | `mllbe_reloc` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The dot product of two plane vectors is symmetric. -/
private theorem mllbe_dot_comm (v w : P) : dot v w = dot w v := by
  unfold dot
  ring

/-- A scalar `t` pulls out of the first argument of the dot product: `dot (t • v) w = t * dot v w`. -/
private theorem mllbe_dot_smul (t : ℝ) (v w : P) : dot (t • v) w = t * dot v w := by
  simp only [dot, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Reflection in the line through `c` with direction `v` does not change when `v` is rescaled by a nonzero `t`; `v` must have nonzero squared norm. -/
private theorem mllbe_scale_reflect (c v : P) {t : ℝ} (ht : t ≠ 0)
    (hv : dot v v ≠ 0) : reflect c (t • v) = reflect c v := by
  funext x
  unfold reflect
  rw [mllbe_dot_comm (x - c) (t • v), mllbe_dot_smul, mllbe_dot_comm v (x - c),
    mllbe_dot_smul, mllbe_dot_comm v (t • v), mllbe_dot_smul, smul_smul]
  have h : 2 * (t * dot (x - c) v) / (t * (t * dot v v)) * t =
      2 * dot (x - c) v / dot v v := by
    field_simp
  rw [h]

/-- For `v` with nonzero squared norm, reflection in the line through `c` with direction `v` preserves the component along `v`: `dot v (reflect c v x - c) = dot v (x - c)`. -/
private theorem mllbe_dot_reflect {c v : P} (hv : dot v v ≠ 0) (x : P) :
    dot v (reflect c v x - c) = dot v (x - c) := by
  have h : reflect c v x - c = (2 * dot (x - c) v / dot v v) • v - (x - c) := by
    unfold reflect
    abel
  rw [h, mllbe_dot_comm v, show ∀ a b w : P, dot (a - b) w = dot a w - dot b w by
    intro a b w
    simp only [dot, WithLp.ofLp_sub, Pi.sub_apply]
    ring, mllbe_dot_smul, mllbe_dot_comm (x - c)]
  field_simp
  ring

/-- For a locked set `A` with more than five points, all on the smallest enclosing circle (positive radius), a nonempty standard walker class `stdWalker A` is an unlocking class of `A`. -/
private theorem mllbe_pick_unlocking {A : Finset P} (hr : 0 < radius A)
    (hsec : ∀ x ∈ A, OnSEC A x) (hbig : 5 < A.card) (hl : IsLocked A)
    (hne : (stdWalker A).Nonempty) : IsUnlocking A (stdWalker A) := by
  have hfoot : footSet A = A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hx
      rw [mlg_foot_self hr (hsec a ha)] at e
      exact e ▸ ha
    · intro hx
      exact Finset.mem_image.2 ⟨x, hx, mlg_foot_self hr (hsec x hx)⟩
  have hw : stdWalker A = walkersOnSEC A := by
    ext x
    have hsub : walkersOnSEC A ⊆ A := by
      rw [walkersOnSEC, ite_eq_right (not_le_of_gt hl.1),
        ite_eq_right (not_not_intro hl), ite_eq_left hbig]
      unfold pickClass
      split
      · exact Finset.filter_subset _ _
      · exact Finset.empty_subset _
    change (x ∈ A.filter fun y => foot A y ∈ walkersOnSEC (footSet A)) ↔
      x ∈ walkersOnSEC A
    rw [hfoot, Finset.mem_filter]
    exact ⟨fun ⟨hx, hs⟩ => by rwa [mlg_foot_self hr (hsec x hx)] at hs,
      fun hs => ⟨hsub hs, by rwa [mlg_foot_self hr (hsec x (hsub hs))]⟩⟩
  have hchosen {Q : Finset P → Prop} (hne : (pickClass A Q).Nonempty) :
      Q (pickClass A Q) := by
    classical
    by_cases hQ : (A.filter fun x => Q (analogyClass A x)).Nonempty
    · obtain ⟨x, hx, he⟩ :=
        Finset.mem_image.1 (Finset.min'_mem _ (hQ.image (mu A)))
      rw [pickClass, dite_eq_left hQ, ← he]
      exact (Finset.mem_filter.1 hx).2
    · simp [pickClass, hQ] at hne
  rw [hw, walkersOnSEC, ite_eq_right (not_le_of_gt hl.1),
    ite_eq_right (not_not_intro hl), ite_eq_left hbig] at hne ⊢
  exact (hchosen hne).1

/-- Along an open clockwise gap with opposite signs at its endpoints, a perpendicular
point exists strictly before the next point. -/
private theorem mllbe_crossing {A : Finset P} (hr : 0 < radius A) {a b v : P}
    (ha : OnSEC A a) (hb : OnSEC A b)
    (ha' : 0 < dot v (a - center A)) (hb' : dot v (b - center A) < 0) :
    ∃ r, OnSEC A r ∧ dot v (r - center A) = 0 ∧
      cw (center A) a r < cw (center A) a b := by
  let c := center A
  let D := cw c a b
  let arc := fun t : ℝ => fr_pt c (radius A) (argAt c a - t)
  have hd := fc_cw_mem c a b
  have hdist (t : ℝ) : dist (arc t) c = radius A := fr_pt_dist c hr.le _
  have hcw (t : ℝ) (ht : 0 ≤ t) (ht' : t < 2 * Real.pi) : cw c a (arc t) = t := by
    dsimp only [arc]
    rw [fr_cw_pt_right c a hr, sub_sub_cancel, fc_tm_nonneg ht ht']
  have ha0 : arc 0 = a := by
    apply fr_circ_eq (hdist 0) ha
    apply fr_cw_right (a := a)
    rw [hcw 0 le_rfl Real.two_pi_pos, fc_cw_self]
  have hbD : arc D = b := by
    apply fr_circ_eq (hdist D) hb
    apply fr_cw_right (a := a)
    exact hcw D hd.1 hd.2
  let f := fun t : ℝ => dot v (arc t - c)
  have hf : Continuous f := by
    have heq : f = fun t =>
        v.ofLp 0 * (radius A * Real.cos (argAt c a - t)) +
        v.ofLp 1 * (radius A * Real.sin (argAt c a - t)) := by
      funext t
      simp [f, arc, fr_pt, dot]
    rw [heq]
    fun_prop
  have hf0 : 0 < f 0 := by simpa only [f, ha0] using ha'
  have hfD : f D < 0 := by simpa only [f, hbD] using hb'
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hd.1 hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f D) (f 0) from ⟨hfD.le, hf0.le⟩)
  have htD : t < D := lt_of_le_of_ne ht.2 (fun eq => hfD.ne (eq ▸ he))
  refine ⟨arc t, hdist t, he, ?_⟩
  rw [hcw t ht.1 (htD.trans hd.2)]
  exact htD

/-- If `r` lies in the same sector of `E` as the point `a` of `A` on the smallest enclosing circle (seen from the centre of `A`), then `r` lies in the same sector as the anti-foot `antiFoot A a`, since the anti-foot is a positive rescaling of `a` about the centre. -/
private theorem mllbe_anti_sector {A E : Finset P} (hr : 0 < radius A) {a r : P}
    (ha : OnSEC A a) (h : SameSector (center A) E a r) :
    SameSector (center A) E (antiFoot A a) r := by
  have he := mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hr ha)
  simpa only [SameSector, cw, he] using h

/-- The pair `R' = l' ∩ SEC` (`l'` perpendicular at the centre to the axis `l` of `A`) is a
relocation of `I(M)`; `E(M)` is symmetric in `l`, has exactly the two points of the non-movable
class `U` strictly on one side of `l'`, some point strictly on the other, and no point on `l'`. -/
theorem mllbe_reloc {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hR : tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A))
    (hB : B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A))
    (hbi : alphaMin A = betaMin A)
    (hLU : IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) ∧
      IsUnlocking (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
        (principalReloc (manyLinkMiddle A)))
    (hnu : ¬ IsUniAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))) :
    ∃ r v : P, IsRelocation (manyLinkMiddle A) {r, antipode (manyLinkMiddle A) r} ∧
      OnSEC (manyLinkMiddle A) r ∧ 0 < radius (manyLinkMiddle A) ∧ v ≠ 0 ∧
      dot v (r - center (manyLinkMiddle A)) = 0 ∧
      (extPts (manyLinkMiddle A)).image (reflect (center (manyLinkMiddle A)) v) =
        extPts (manyLinkMiddle A) ∧
      ((extPts (manyLinkMiddle A)).filter fun x =>
        dot v (x - center (manyLinkMiddle A)) < 0).card = 2 ∧
      (∃ x ∈ extPts (manyLinkMiddle A), 0 < dot v (x - center (manyLinkMiddle A))) ∧
      4 ≤ (extPts (manyLinkMiddle A)).card ∧
      r ∉ extPts (manyLinkMiddle A) ∧ antipode (manyLinkMiddle A) r ∉ extPts (manyLinkMiddle A) := by
  classical
  -- These link hypotheses are used by the other parts of the parent argument.
  clear hg hp hc hsep hR hB hLU hnu
  obtain ⟨hcard, hAv, hsec, hWne, -⟩ := h
  have hbig : 5 < A.card := hcard ▸ hn
  have hr := fr_radius_pos hAv
  have hBi : IsBiAperiodic A := ⟨locked_sec_aperiodic hAv hsec hl, hbi⟩
  obtain ⟨u, hu, hU⟩ := lcl_bi_axis hAv hsec hBi
  obtain ⟨p, hpA, q, hqA, hpq, hUp, hUnm, huniq⟩ := locked_bi_nonmovable hAv hsec hl hbi
  let c := center A
  let W := stdWalker A
  let U : Finset P := {p, q}
  let E := A \ W
  have hclass (x : P) (hx : x ∈ A) : x ∈ analogyClass A x :=
    Finset.mem_filter.2 ⟨hx, rfl⟩
  have hUp' : analogyClass A p = U := hUp
  have hUnm' : ¬ IsMovable A (analogyClass A p) := hUp' ▸ hUnm
  have hUcard : U.card = 2 := by
    simp [U, hpq.1]
  have hWU : IsUnlocking A W := mllbe_pick_unlocking hr hsec hbig hl hWne
  obtain ⟨-, -, a₀, ha₀W, b₀, hb₀A, hab₀, hb₀nm⟩ := hWU
  obtain ⟨w, hwA, hW'⟩ := hm.movable.1
  have hW : W = analogyClass A w := hW'
  have hWA : W ⊆ A := by
    intro x hx
    rw [hW] at hx
    exact (Finset.mem_filter.1 hx).1
  have hdisj (x : P) (hx : x ∈ U) : x ∉ W := by
    intro hw
    have h1 := fc_analogy_uniq A p x (hUp'.symm ▸ hx)
    have h2 := fc_analogy_uniq A w x (hW ▸ hw)
    exact hUnm' ((h2.symm.trans h1) ▸ (hW ▸ hm.movable))
  have hnotU (x : P) (hx : x ∈ W) : x ∉ U := fun h => hdisj x h hx
  obtain ⟨t, htpos, htnonpos⟩ := lcl_bi_side hAv hsec hu hU hpA hUnm'
  have ht : t ≠ 0 := by
    have hp := htpos a₀ (hWA ha₀W) (by simpa only [hUp'] using hnotU a₀ ha₀W)
    rintro rfl
    simp at hp
  let v : P := t • u
  have hv : v ≠ 0 := smul_ne_zero ht hu.1
  have hnorm {v : P} (hv : v ≠ 0) : dot v v ≠ 0 := by
    rw [← mlg_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  let σ := reflect c v
  have hscale : σ = reflect c u := mllbe_scale_reflect c u ht (hnorm hu.1)
  have himage : A.image σ = A := hscale.symm ▸ hu.2
  have hcl (x : P) (hx : x ∈ A) : analogyClass A x = {x, σ x} := by
    rw [hscale]
    exact hU x hx
  have hsym (x : P) (hx : x ∈ A) : σ x ∈ A := by
    rw [← himage]
    exact Finset.mem_image_of_mem _ hx
  have hclSym (x : P) (hx : x ∈ A) : analogyClass A (σ x) = analogyClass A x :=
    fc_analogy_uniq A x (σ x) (by rw [hcl x hx]; simp)
  have hclW (x : P) (hx : x ∈ W) : analogyClass A x = W :=
    (fc_analogy_uniq A w x (hW ▸ hx)).trans hW.symm
  have hpos (x : P) (hx : x ∈ A) (hxU : x ∉ U) : 0 < dot v (x - c) := by
    rw [mllbe_dot_smul]
    exact htpos x hx (hUp'.symm ▸ hxU)
  have hnpos (x : P) (hx : x ∈ U) : dot v (x - c) ≤ 0 := by
    rw [mllbe_dot_smul]
    exact htnonpos x (hUp'.symm ▸ hx)
  have hUorb : U = {p, σ p} := hUp'.symm.trans (hcl p hpA)
  have hnegP : dot v (p - c) < 0 := by
    apply lt_of_le_of_ne (hnpos p (by simp [U]))
    intro hz
    apply hAv.2.2.1
    apply ucf_halfdisk_of_nonneg_dot hv
    intro x hx
    by_cases hxU : x ∈ U
    · rw [hUorb, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with rfl | rfl
      · exact hz.ge
      · rw [mllbe_dot_reflect (hnorm hv)]
        exact hz.ge
    · exact (hpos x hx hxU).le
  have hneg (x : P) (hx : x ∈ U) : dot v (x - c) < 0 := by
    rw [hUorb, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hnegP
    · exact (mllbe_dot_reflect (hnorm hv) p) ▸ hnegP
  have hsign (x : P) (hx : x ∈ A) : dot v (x - c) ≠ 0 := by
    by_cases hxU : x ∈ U
    · exact (hneg x hxU).ne
    · exact (hpos x hx hxU).ne'
  let F := mlgFrame c (mlgRef v v) (mlgRef_orth (hnorm hv) rfl)
  have hF : F.toLocal = σ := funext (mlgRef_reflect (hnorm hv))
  have hFc : F.toLocal c = c := mlgFrame_center _ _ _
  have hnext (x : P) (hx : x ∈ A) : cwNext A (σ (cwNext A x)) = σ x := by
    have he := fc_next_refl F ⟨x, hx⟩ hAv.2.1 (mlgRef_det (hnorm hv) rfl) hx
    rwa [hF, himage] at he
  have hb₀class : analogyClass A b₀ = U := huniq b₀ hb₀A hb₀nm
  have hb₀U : b₀ ∈ U := hb₀class ▸ hclass b₀ hb₀A
  have hσW (x : P) (hx : x ∈ A) : σ x ∈ W ↔ x ∈ W := by
    constructor
    · intro hσ
      rw [← hclW (σ x) hσ, hclSym x hx]
      exact hclass x hx
    · intro h
      rw [← hclW x h, hcl x hx]
      simp
  have hσU (b : P) (hb : b ∈ A) (hbU : b ∈ U) : U = {b, σ b} :=
    hUp'.symm.trans ((fc_analogy_uniq A p b (hUp'.symm ▸ hbU)).symm.trans (hcl b hb))
  have hex : ∃ a ∈ W, ∃ b ∈ A, b ∈ U ∧ cwNext A a = b := by
    rcases hab₀.2 with hnext' | hnext'
    · exact ⟨a₀, ha₀W, b₀, hb₀A, hb₀U, hnext'⟩
    · refine ⟨σ a₀, (hσW a₀ (hWA ha₀W)).2 ha₀W, σ b₀, hsym b₀ hb₀A, ?_, ?_⟩
      · rw [hσU b₀ hb₀A hb₀U]
        simp
      · simpa only [hnext'] using hnext b₀ hb₀A
  obtain ⟨a, haW, b, hbA, hbU, hab⟩ := hex
  have haA := hWA haW
  have haU := hnotU a haW
  have hba : b ≠ a := fun hh => haU (hh ▸ hbU)
  have hbPair := hσU b hbA hbU
  have hbNe : b ≠ σ b := by
    intro hh
    rw [hbPair, ← hh] at hUcard
    simp at hUcard
  have hbOrder : cwNext A b = σ b ∨ cwNext A (σ b) = b := by
    have hb' : b = p ∨ b = q := by simpa [U] using hbU
    have hr' : σ b = p ∨ σ b = q := by
      have hm : σ b ∈ U := by rw [hbPair]; simp
      simpa [U] using hm
    rcases hb' with e₁ | e₁ <;> rcases hr' with e₂ | e₂
    · exact False.elim (hbNe (e₁.trans e₂.symm))
    · rw [e₂, e₁]
      exact hpq.2
    · rw [e₂, e₁]
      exact hpq.2.symm
    · exact False.elim (hbNe (e₁.trans e₂.symm))
  have haNe : a ≠ σ a := by
    intro hh
    have hrev := hnext a haA
    rw [hab, ← hh] at hrev
    rcases hbOrder with h1 | h2
    · have hcycle : cwSeq A a 3 = a := by
        change cwNext A (cwNext A (cwNext A a)) = a
        rw [hab, h1, hrev]
      have hrank := fc_seq_rank hAv.2.1 haA 3 (by omega : 3 < A.card)
      rw [hcycle, fc_cw_self, Finset.filter_false_of_mem
        (fun z _ => not_lt_of_ge (fc_cw_mem c a z).1), Finset.card_empty] at hrank
      omega
    · exact hba (h2.symm.trans hrev)
  have hWpair : W = {a, σ a} := (hclW a haW).symm.trans (hcl a haA)
  have hWcard : W.card = 2 := by simp [hWpair, haNe]
  have hEsub : E ⊆ A := Finset.sdiff_subset
  have hEimage : E.image σ = E := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hyA, hyW⟩ := Finset.mem_sdiff.1 hy
      exact Finset.mem_sdiff.2 ⟨hsym y hyA, fun h => hyW ((hσW y hyA).1 h)⟩
    · intro hx
      obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (himage.symm ▸ hxA)
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hy, fun h => hxW ((hσW y hy).2 h)⟩)
  have hEcard : 4 ≤ E.card := by
    have hdiff := Finset.card_sdiff_add_card_eq_card hWA
    change E.card + W.card = A.card at hdiff
    omega
  have hfilter : (E.filter fun x => dot v (x - c) < 0) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxE, hxneg⟩ := Finset.mem_filter.1 hx
      by_contra hnU
      exact (hpos x (hEsub hxE) hnU).not_gt hxneg
    · intro hx
      have hxA : x ∈ A := by
        have hmem : x ∈ analogyClass A p := hUp'.symm ▸ hx
        exact (Finset.mem_filter.1 hmem).1
      exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hxA, hdisj x hx⟩, hneg x hx⟩
  have hEpos : ∃ x ∈ E, 0 < dot v (x - c) := by
    have hne : (E \ U).Nonempty := by
      by_contra hnone
      have hsub : E ⊆ U := by
        intro x hx
        by_contra hxU
        exact hnone ⟨x, Finset.mem_sdiff.2 ⟨hx, hxU⟩⟩
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxE, hxU⟩ := Finset.mem_sdiff.1 hx
    exact ⟨x, hxE, hpos x (hEsub hxE) hxU⟩
  obtain ⟨r, hrSEC, hrperp, hrGap⟩ :=
    mllbe_crossing hr (hsec a haA) (hsec b hbA) (hpos a haA haU) (hneg b hbU)
  have hrSector : SameSector c E a r := by
    left
    intro e he
    have hne : e ≠ a := fun h => (Finset.mem_sdiff.1 he).2 (h.symm ▸ haW)
    have hmin := (fc_next_spec (show (A.erase a).Nonempty from
      ⟨b, Finset.mem_erase.2 ⟨hba, hbA⟩⟩)).2 e (Finset.mem_erase.2 ⟨hne, hEsub he⟩)
    rw [hab] at hmin
    exact hrGap.trans_le hmin
  let M := manyLinkMiddle A
  let r' := antipode M r
  have hcM : center M = c := hm.center_eq
  have hrM : radius M = radius A := hm.radius_eq
  have heM : extPts M = E := hm.external
  have hrMSEC : OnSEC M r := by
    simpa only [OnSEC, hcM, hrM] using hrSEC
  have hr'v : r' - c = -(r - c) := by
    unfold r' antipode
    rw [hcM]
    abel
  have hr'perp : dot v (r' - c) = 0 := by
    rw [hr'v, ← neg_one_smul ℝ (r - c), mllbe_dot_comm v, mllbe_dot_smul,
      mllbe_dot_comm (r - c), hrperp, mul_zero]
  have hr'SEC : OnSEC M r' := by
    rw [OnSEC, hcM, dist_eq_norm, hr'v, norm_neg, ← dist_eq_norm, ← hcM]
    exact hrMSEC
  have hrs : σ r = r' := by
    unfold σ reflect r' antipode
    rw [hcM, mllbe_dot_comm (r - c), hrperp]
    simp
  have hrNe : r ≠ r' := by
    intro hh
    have hnz : ‖r - c‖ ≠ 0 := by
      rw [← dist_eq_norm]
      exact hrSEC ▸ hr.ne'
    have he : r - c = -(r - c) := by
      calc
        r - c = r' - c := congrArg (· - c) hh
        _ = -(r - c) := hr'v
    have h0 := congrArg (fun x : P => x.ofLp 0) he
    have h1 := congrArg (fun x : P => x.ofLp 1) he
    simp only [WithLp.ofLp_neg, Pi.neg_apply] at h0 h1
    have hzero : r - c = 0 := mlg_pt_ext (by simpa using (show (r - c).ofLp 0 = 0 by linarith))
      (by simpa using (show (r - c).ofLp 1 = 0 by linarith))
    exact hnz (by simp [hzero])
  have hncenter (x : P) (hx : OnSEC A x) : x ≠ c := by
    intro h
    have hd : dist x c = radius A := hx
    rw [h, dist_self] at hd
    exact hr.ne' hd.symm
  have hr'Sector : SameSector c E (σ a) r' := by
    have hs := (sameSector_frame F c E a r (hncenter a (hsec a haA))
      (hncenter r hrSEC) (fun e he => hncenter e (hsec e (hEsub he)))).2 hrSector
    simpa only [hFc, hF, hEimage, hrs] using hs
  have ha' := hsym a haA
  let x := antiFoot A a
  let y := antiFoot A (σ a)
  have hI : intPts M = {x, y} := by
    rw [hm.internal]
    change W.image (antiFoot A) = {x, y}
    rw [hWpair, Finset.image_insert, Finset.image_singleton]
  have hxy : x ≠ y := by
    intro h
    have he := congrArg (· - c) h
    change antiFoot A a - c = antiFoot A (σ a) - c at he
    rw [mlg_anti_sub hr (hsec a haA), mlg_anti_sub hr (hsec (σ a) ha')] at he
    have hg := congrArg (fun z : P => (3 : ℝ) • z) he
    simp only [smul_smul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, one_smul] at hg
    exact haNe (sub_left_inj.1 hg)
  let f : P → P := fun z => if z = x then r else r'
  have hfx : f x = r := ite_eq_left rfl
  have hfy : f y = r' := ite_eq_right hxy.symm
  have hRel : IsRelocation M {r, r'} := by
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro z hz w hw hzw
      change z ∈ intPts M at hz
      change w ∈ intPts M at hw
      rw [hI, Finset.mem_insert, Finset.mem_singleton] at hz hw
      rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
      · rfl
      · exact False.elim (hrNe (hfx.symm.trans (hzw.trans hfy)))
      · exact False.elim (hrNe (hfx.symm.trans (hzw.symm.trans hfy)))
      · rfl
    · intro z hz
      rw [hI, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · rw [hfx, hcM, heM]
        exact ⟨hrMSEC, mllbe_anti_sector hr (hsec a haA) hrSector⟩
      · rw [hfy, hcM, heM]
        exact ⟨hr'SEC, mllbe_anti_sector hr (hsec (σ a) ha') hr'Sector⟩
    · rw [hI, Finset.image_insert, Finset.image_singleton, hfx, hfy]
  refine ⟨r, v, hRel, hrMSEC, hrM.symm ▸ hr, hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hcM]
  · rwa [hcM, heM]
  · rw [hcM, heM, hfilter, hUcard]
  · rwa [hcM, heM]
  · rwa [heM]
  · intro h
    exact hsign r (hEsub (heM ▸ h)) hrperp
  · intro h
    exact hsign r' (hEsub (heM ▸ h)) hr'perp

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
