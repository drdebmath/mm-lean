module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymMiddle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairHalfTurn

@[expose] public section

/-!
# Five robots: reflection with two antipodal pairs

Source: Flocchini2017Uniform, arXiv Theorem 5.4.3 (p. 75), asymmetric case.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The half-turn about `c` is an involution: applying it twice to `z` returns `z`. -/
theorem tpa_HH (c z : P) : c - (c - (z - c) - c) = z := by abel

/-- Two distinct points `p`, `x` at the same distance from `c` have a nonzero clockwise angle `cw c p x`. -/
theorem tpa_cw_ne_zero {c p x : P} (hd : ‖p - c‖ = ‖x - c‖) (hne : p ≠ x) : cw c p x ≠ 0 :=
  fun h => hne (mlg_eq_of_cw (p := p) hd (by rw [fc_cw_self, h]))

/-- If the clockwise angle `cw c p x` is nonzero, then the reverse angle `cw c x p` equals `2π` minus it. -/
theorem tpa_swap {c p x : P} (h : cw c p x ≠ 0) : cw c x p = 2 * Real.pi - cw c p x := by
  obtain ⟨h0, h1⟩ := fc_cw_mem c p x
  have hpos : 0 < cw c p x := lt_of_le_of_ne h0 (Ne.symm h)
  rw [fc_cw_trans c p x p, fc_cw_self, fc_tm_neg (by linarith) (by linarith)]
  ring

/-- For `x ≠ c`, the clockwise angle from `p` to the half-turn image of `x` about `c` differs from `cw c p x` by exactly `π`, added or subtracted. -/
theorem tpa_anti {c p x : P} (hx : x ≠ c) :
    cw c p (c - (x - c)) = cw c p x + Real.pi ∨ cw c p (c - (x - c)) = cw c p x - Real.pi := by
  have h := fc_cw_trans c p x (c - (x - c))
  rw [mht_cw_pi hx] at h
  obtain ⟨a0, a1⟩ := fc_cw_mem c p x
  obtain ⟨b0, b1⟩ := fc_cw_mem c p (c - (x - c))
  rcases le_or_gt 0 (cw c p (c - (x - c)) - cw c p x) with hd | hd
  · rw [fc_tm_nonneg hd (by linarith)] at h
    left; linarith
  · rw [fc_tm_neg (by linarith) hd] at h
    right; linarith

/-- Two points `x`, `y` at the same distance from `c` with equal clockwise angles `cw c x p = cw c y p` to `p` are equal. -/
theorem tpa_eq_left {c p x y : P} (hd : ‖x - c‖ = ‖y - c‖) (h : cw c x p = cw c y p) : x = y :=
  mlg_eq_of_cw (p := p) hd
    (by rw [fc_cw_trans c x p x, fc_cw_trans c y p y, fc_cw_self, fc_cw_self, h])

/-- The principal relocation of the fifth point yields an axis when four points are paired. -/
theorem five_asym_two_pair_axis {A : Finset P} {w p : P} (hcard : A.card = 5)
    (hA : IsValid A) (hsec : ∀ x ∈ A, OnSEC A x) (hw : w ∈ A)
    (hcount : (antipodalPts A).card = 4) (hwn : w ∉ antipodalPts A)
    (hm : FiveAsymMiddle A w p) :
    HasAxis (insert p (A.erase w)) := by
  have hB := hm.projected_valid
  have hcB := hm.projected_center
  have hr := ft_radius_pos hA
  have hpE : p ∉ A.erase w := mht_not_mem hm.principal_sector
  have hE4 : (A.erase w).card = 4 := by
    have := Finset.card_erase_of_mem hw
    omega
  have hN : ∀ x ∈ insert p (A.erase w), ‖x - center A‖ = radius A := by
    intro x hx
    have h := hm.projected_sec x hx
    unfold OnSEC at h
    rwa [hcB, hm.projected_radius, dist_eq_norm] at h
  have hNE : ∀ x ∈ A.erase w, ‖x - center A‖ = radius A :=
    fun x hx => hN x (Finset.mem_insert_of_mem hx)
  have hNp : ‖p - center A‖ = radius A := hN p (Finset.mem_insert_self _ _)
  have hpc : p ≠ center A := by
    intro h
    have h2 := hNp
    rw [h, sub_self, norm_zero] at h2
    linarith
  have hEc : ∀ e ∈ A.erase w, e ≠ center A := by
    intro e he h
    have h2 := hNE e he
    rw [h, sub_self, norm_zero] at h2
    linarith
  have hpne : ∀ e ∈ A.erase w, p ≠ e := fun e he h => hpE (h ▸ he)
  have hsw : ∀ e ∈ A.erase w, cw (center A) e p = 2 * Real.pi - cw (center A) p e :=
    fun e he => tpa_swap (tpa_cw_ne_zero (hNp.trans (hNE e he).symm) (hpne e he))
  -- the four external points are the antipodal points, closed under the half-turn
  have hsub : antipodalPts A ⊆ A.erase w := by
    intro x hx
    refine Finset.mem_erase.2 ⟨fun h => hwn (h ▸ hx), ?_⟩
    simp only [antipodalPts, Finset.mem_filter] at hx
    exact hx.1
  have hEq : antipodalPts A = A.erase w :=
    Finset.eq_of_subset_of_card_le hsub (hE4.le.trans hcount.symm.le)
  have hEH : ∀ e ∈ A.erase w, center A - (e - center A) ∈ A.erase w := by
    intro e he
    rw [← hEq] at he ⊢
    unfold antipodalPts at he ⊢
    obtain ⟨heA, y, hyA, hant⟩ := Finset.mem_filter.1 he
    unfold Antipodal at hant
    obtain ⟨h1, h2, h3⟩ := hant
    have hy : y = center A - (e - center A) := by rw [h3]; abel
    subst hy
    refine Finset.mem_filter.2 ⟨hyA, e, heA, ?_⟩
    unfold Antipodal
    exact ⟨h2, h1, by abel⟩
  -- the principal point is the midpoint of its sector
  have hBe : (insert p (A.erase w)).erase p = A.erase w := Finset.erase_insert hpE
  have hEne : (A.erase w).Nonempty := Finset.card_pos.1 (by omega)
  have hne : ((insert p (A.erase w)).erase p).Nonempty := by rw [hBe]; exact hEne
  have hnx : cwNext (insert p (A.erase w)) p ∈ A.erase w := by
    have := (fc_next_spec hne).1
    rwa [hBe] at this
  have hpv : ∀ q ∈ insert p (A.erase w), cwNext (insert p (A.erase w)) q = p →
      q ∈ A.erase w := by
    intro q hq hqn
    rcases Finset.mem_insert.1 hq with h | h
    · rw [h] at hqn
      have := (fc_next_spec hne).1
      rw [hqn] at this
      exact absurd rfl (Finset.mem_erase.1 this).1
    · exact h
  have hmid0 := mht_mid hB (Finset.subset_insert p (A.erase w)) (Finset.mem_insert_self p _)
    hpE hm.midpoint hnx hpv
  rw [hcB] at hmid0
  obtain ⟨u, hu, v, hv, hum, hvm, huv⟩ := hmid0
  -- the two sector ends are distinct and not antipodal
  have huv' : u ≠ v := by
    intro h
    rw [← h] at huv
    have h1 := hsw u hu
    rcases tpa_anti (p := p) (hEc u hu) with h2 | h2
    · have := (fc_cw_mem (center A) p (center A - (u - center A))).2
      linarith
    · have := hum _ (hEH u hu)
      linarith [Real.pi_pos]
  have hneg : ∀ x, x ≠ center A → x ≠ center A - (x - center A) := by
    intro x hx h
    have := mht_cw_pi hx
    rw [← h, fc_cw_self] at this
    exact Real.pi_ne_zero this.symm
  have huv2 : u ≠ center A - (v - center A) := by
    intro h
    have hv' : v = center A - (u - center A) := by rw [h]; abel
    have hsv := hsw v hv
    have ha := tpa_anti (p := p) (hEc u hu)
    rw [← hv'] at ha
    have hv1 : v ∈ (A.erase w).erase u := Finset.mem_erase.2 ⟨huv'.symm, hv⟩
    have hc2 : (((A.erase w).erase u).erase v).card = 2 := by
      have h1 := Finset.card_erase_of_mem hv1
      have h2 := Finset.card_erase_of_mem hu
      omega
    obtain ⟨e, he2⟩ :=
      Finset.card_pos.1 (show 0 < (((A.erase w).erase u).erase v).card by omega)
    obtain ⟨hev, he1⟩ := Finset.mem_erase.1 he2
    obtain ⟨heu, he⟩ := Finset.mem_erase.1 he1
    have hne1 : cw (center A) p u ≠ cw (center A) p e := fun h' =>
      heu (mlg_eq_of_cw (p := p) ((hNE u hu).trans (hNE e he).symm) h').symm
    have hne2 : cw (center A) p e ≠ cw (center A) p v := fun h' =>
      hev (mlg_eq_of_cw (p := p) ((hNE e he).trans (hNE v hv).symm) h')
    have hlo := lt_of_le_of_ne (hum e he) hne1
    have hle := hvm e he
    rw [hsw e he, hsv] at hle
    have hhi : cw (center A) p e < cw (center A) p v := lt_of_le_of_ne (by linarith) hne2
    have he' := hEH e he
    have hlo' := hum _ he'
    have hle' := hvm _ he'
    rw [hsw _ he', hsv] at hle'
    have hae := tpa_anti (p := p) (hEc e he)
    rcases ha with ha | ha <;> rcases hae with hae | hae <;> linarith
  have hvnu : v ≠ center A - (u - center A) := by
    intro h
    apply huv2
    rw [h]
    abel
  have hnn : center A - (u - center A) ≠ center A - (v - center A) := by
    intro h
    apply huv'
    have h2 := congrArg (fun z => center A - (z - center A)) h
    simp only [tpa_HH] at h2
    exact h2
  have hS4 : ({u, v, center A - (u - center A), center A - (v - center A)} : Finset P).card
      = 4 := by
    have h1 := Finset.card_insert_of_notMem
      (s := {v, center A - (u - center A), center A - (v - center A)}) (a := u)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huv', hneg u (hEc u hu), huv2⟩)
    have h2 := Finset.card_insert_of_notMem
      (s := {center A - (u - center A), center A - (v - center A)}) (a := v)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hvnu, hneg v (hEc v hv)⟩)
    have h3 := Finset.card_pair hnn
    omega
  have hS4E : ({u, v, center A - (u - center A), center A - (v - center A)} : Finset P)
      = A.erase w := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hu, hv, hEH _ hu, hEH _ hv]
    · exact hE4.le.trans hS4.symm.le
  -- the reflection in the line through the principal point
  have hs : dot (p - center A) (p - center A) ≠ 0 := by
    rw [← mlg_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hpc))
  obtain ⟨F, hF⟩ : ∃ F : Frame,
      F = mlgFrame (center A) (mlgRef (p - center A) (p - center A)) (mlgRef_orth hs rfl) :=
    ⟨_, rfl⟩
  have hFr : ∀ z, F.toLocal z = reflect (center A) (p - center A) z := by
    intro z
    subst hF
    exact mlgRef_reflect hs z
  have hFc : F.toLocal (center A) = center A := by
    subst hF
    exact mlgFrame_center _ _ _
  have hdet : ¬ 0 < F.R.det := by
    subst hF
    exact mlgRef_det hs rfl
  have hsc : F.scale = 1 := by
    subst hF
    rfl
  have hFcw : ∀ a b, a ≠ center A → b ≠ center A →
      cw (center A) (F.toLocal a) (F.toLocal b) = cw (center A) b a := by
    intro a b ha hb
    have h := frame_cw F (center A) a b ha hb
    rwa [hFc, if_neg hdet] at h
  have hFn : ∀ z, ‖F.toLocal z - center A‖ = ‖z - center A‖ := by
    intro z
    have h := toLocal_sub' F z (center A)
    rw [hFc] at h
    rw [h, norm_linF, hsc, one_mul]
  have hFanti : ∀ z, F.toLocal (center A - (z - center A)) =
      center A - (F.toLocal z - center A) := by
    intro z
    have h1 := toLocal_sub' F (center A - (z - center A)) (center A)
    have h2 := toLocal_sub' F z (center A)
    rw [hFc] at h1 h2
    rw [show center A - (z - center A) - center A = -(z - center A) by abel, map_neg, ← h2] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  have hFp : F.toLocal p = p := by
    rw [hFr]
    unfold reflect
    rw [mul_div_assoc, div_self hs, mul_one, two_smul]
    abel
  have hFu : F.toLocal u = v := by
    apply tpa_eq_left (p := p) (by rw [hFn]; exact (hNE u hu).trans (hNE v hv).symm)
    have h := hFcw u p (hEc u hu) hpc
    rw [hFp] at h
    rw [h, huv]
  have hFv : F.toLocal v = u := by
    apply mlg_eq_of_cw (p := p) (by rw [hFn]; exact (hNE v hv).trans (hNE u hu).symm)
    have h := hFcw p v hpc (hEc v hv)
    rw [hFp] at h
    rw [h, ← huv]
  have hFE : ∀ x ∈ A.erase w, F.toLocal x ∈ A.erase w := by
    intro x hx
    rw [← hS4E] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> rw [h]
    · rw [hFu]; exact hv
    · rw [hFv]; exact hu
    · rw [hFanti, hFu]; exact hEH v hv
    · rw [hFanti, hFv]; exact hEH u hu
  have hsubB : (insert p (A.erase w)).image F.toLocal ⊆ insert p (A.erase w) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h, hFp]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hFE x h)
  have himg : (insert p (A.erase w)).image F.toLocal = insert p (A.erase w) :=
    Finset.eq_of_subset_of_card_le hsubB
      (Finset.card_image_of_injective _ (frame_injective F)).symm.le
  unfold HasAxis IsAxis
  refine ⟨p - center A, sub_ne_zero.2 hpc, ?_⟩
  rw [hcB]
  have hfun : reflect (center A) (p - center A) = F.toLocal := funext fun z => (hFr z).symm
  rw [hfun]
  exact himg

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
