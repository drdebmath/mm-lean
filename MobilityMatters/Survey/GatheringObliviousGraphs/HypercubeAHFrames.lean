module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHShapeD

@[expose] public section

/-!
# Algorithm `A_H`: two frames of one set differ by an automorphism of `Q_3` (session 4)

* **`frame_change`**: if `T₁.image (phi h₁) = T₂.image (phi h₂)`, some `g₃ : Auto 3` has
  `T₂ = g₃ T₁` and `phi h₂ ∘ g₃ = phi h₁` on `T₁`.
* `rankQ3_actSet`: the rank of `Q_3` is invariant under its 48 automorphisms (`decide`), so the
  rank of a set of `Q_d` with `b ≤ 3`, read in any frame, is well defined (`rank_frame`).
* `flips_empty_frame`: whether the robot at `phi h y` moves on `Q_d` is whether `y` moves on
  `Q_3`, in any frame.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

variable {d : ℕ}

/-! ## The rank is invariant -/

theorem chkRankInv : ∀ m < 256, ∀ c ∈ codesLit, rankN (imgN c m) = rankN m := by decide +kernel

theorem setN_maskOf (T : Finset (W 3)) : setN (maskOf T) = T := by
  ext x; rw [mem_setN, ← mem_iff_testBit_maskOf]

theorem maskOf_actSet (g : Auto 3) (T : Finset (W 3)) :
    maskOf (actSet g T) = imgN (codeOf g) (maskOf T) :=
  ((actSet_eq_setN_iff g T (maskOf_lt _)).1 (setN_maskOf _).symm).symm

theorem rankQ3_actSet (g : Auto 3) (T : Finset (W 3)) : rankQ3 (actSet g T) = rankQ3 T := by
  unfold rankQ3; rw [maskOf_actSet]
  exact chkRankInv _ (maskOf_lt T) _ (codeOf_mem g)

/-! ## Free coordinates through `emb` -/

theorem free_image_emb (hd : 3 ≤ d) (T : Finset (W 3)) :
    free (T.image (emb : W 3 → W d)) = (free T).image (eIdx hd) := by
  ext i
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    exists_exists_and_eq_and]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    by_cases hi : i.val < 3
    · refine ⟨⟨i.val, hi⟩, ⟨u, hu, v, hv, ?_⟩, rfl⟩
      rwa [mem_range_eIdx hd hi, emb_eIdx, emb_eIdx] at huv
    · exact absurd (by rw [emb_ge hi, emb_ge hi]) huv
  · rintro ⟨t, ⟨u, hu, v, hv, huv⟩, rfl⟩
    exact ⟨u, hu, v, hv, by rwa [emb_eIdx, emb_eIdx]⟩

theorem card_free_image_phi (hd : 3 ≤ d) (h : Auto d) (T : Finset (W 3)) :
    (free (T.image (phi hd h))).card ≤ 3 := by
  rw [← actSet_image_emb hd, card_free_actSet, free_image_emb hd]
  exact Finset.card_image_le.trans (by have := Finset.card_le_univ (free T); simpa using this)

/-! ## The change of frame -/

theorem frame_change (hd : 3 ≤ d) {h1 h2 : Auto d} {T1 T2 : Finset (W 3)}
    (e : T1.image (phi hd h1) = T2.image (phi hd h2)) :
    ∃ g3 : Auto 3, T2 = actSet g3 T1 ∧ ∀ y ∈ T1, phi hd h2 (act g3 y) = phi hd h1 y := by
  classical
  rcases T1.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · refine ⟨1, ?_, by simp⟩
    rw [Finset.image_empty] at e
    simpa [actSet] using (Finset.image_eq_empty.1 e.symm)
  set g : Auto d := h2⁻¹ * h1 with hg
  -- `g` maps the copy of `T1` onto the copy of `T2`
  have hX : actSet g (T1.image emb) = T2.image emb := by
    rw [hg, actSet_mul, actSet_image_emb hd h1, e, ← actSet_image_emb hd h2, actSet_inv_actSet]
  have hgy : ∀ y ∈ T1, ∃ y' ∈ T2, act g (emb y) = emb y' := by
    intro y hy
    have : act g (emb y) ∈ T2.image emb := by
      rw [← hX]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)
    obtain ⟨y', hy', e'⟩ := Finset.mem_image.1 this
    exact ⟨y', hy', e'.symm⟩
  have hfree : (free T2).image (eIdx hd) = ((free T1).image (eIdx hd)).image g.perm := by
    rw [← free_image_emb hd, ← hX, free_actSet, free_image_emb hd]
  -- the bijection of free coordinates
  have hF : ∀ t : {t // t ∈ free T1}, ∃ s : {s // s ∈ free T2},
      g.perm (eIdx hd t) = eIdx hd s := by
    intro t
    have : g.perm (eIdx hd t) ∈ (free T2).image (eIdx hd) := by
      rw [hfree]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ t.2)
    obtain ⟨s, hs, e'⟩ := Finset.mem_image.1 this
    exact ⟨⟨s, hs⟩, e'.symm⟩
  choose F hF using hF
  have hFinj : Function.Injective F := fun a b hab => by
    have := (hF a).trans ((congrArg (fun s : {s // s ∈ free T2} => eIdx hd s) hab).trans (hF b).symm)
    exact Subtype.ext (eIdx_injective hd (g.perm.injective this))
  have hFsurj : Function.Surjective F := by
    intro s
    have : eIdx hd s ∈ ((free T1).image (eIdx hd)).image g.perm := by
      rw [← hfree]; exact Finset.mem_image_of_mem _ s.2
    obtain ⟨i, hi, e1⟩ := Finset.mem_image.1 this
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    refine ⟨⟨t, ht⟩, Subtype.ext (eIdx_injective hd ?_)⟩
    rw [← hF, e1]
  let eq : {t // t ∈ free T1} ≃ {s // s ∈ free T2} := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
  let p3 : Equiv.Perm (Fin 3) := eq.extendSubtype
  have hp3 : ∀ t (ht : t ∈ free T1), g.perm (eIdx hd t) = eIdx hd (p3 t) := by
    intro t ht
    rw [Equiv.extendSubtype_apply_of_mem eq t ht]
    exact hF ⟨t, ht⟩
  have hp3mem : ∀ t, t ∈ free T1 → p3 t ∈ free T2 := fun t ht =>
    Equiv.extendSubtype_mem eq t ht
  have hsymm_in : ∀ s, s ∈ free T2 → p3.symm s ∈ free T1 ∧
      g.perm.symm (eIdx hd s) = eIdx hd (p3.symm s) := by
    intro s hs
    obtain ⟨t, ht⟩ := hFsurj ⟨s, hs⟩
    have hts : p3 t.1 = s := by
      rw [Equiv.extendSubtype_apply_of_mem eq t.1 t.2]
      exact congrArg Subtype.val ht
    have h1 : p3.symm s = t.1 := by rw [← hts]; simp
    refine ⟨h1 ▸ t.2, ?_⟩
    rw [h1, Equiv.symm_apply_eq, hp3 t.1 t.2, hts]
  have hsymm_out : ∀ s, s ∉ free T2 → p3.symm s ∉ free T1 := fun s hs ht =>
    hs (by have := hp3mem _ ht; rwa [Equiv.apply_symm_apply] at this)
  -- the mask
  let m3 : W 3 := fun s => xor (y0 (p3.symm s)) (act g (emb y0) (eIdx hd s))
  let g3 : Auto 3 := ⟨p3, m3⟩
  have const1 : ∀ y ∈ T1, ∀ t, t ∉ free T1 → y t = y0 t := fun y hy t ht => by
    by_contra hne
    exact ht (by simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
                 exact ⟨y, hy, y0, hy0, hne⟩)
  have const2 : ∀ y ∈ T2, ∀ s, s ∉ free T2 → ∀ y' ∈ T2, y s = y' s := fun y hy s hs y' hy' => by
    by_contra hne
    exact hs (by simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
                 exact ⟨y, hy, y', hy', hne⟩)
  have claim : ∀ y ∈ T1, (emb (act g3 y) : W d) = act g (emb y) := by
    intro y hy
    obtain ⟨y', hy', hy'e⟩ := hgy y hy
    obtain ⟨y0', hy0', hy0'e⟩ := hgy y0 hy0
    funext i
    by_cases hi : i.val < 3
    · rw [mem_range_eIdx hd hi, emb_eIdx]
      set s : Fin 3 := ⟨i.val, hi⟩
      show xor (y (p3.symm s)) (m3 s) = _
      simp only [m3]
      by_cases hs : s ∈ free T2
      · obtain ⟨-, hgs⟩ := hsymm_in s hs
        have ha : ∀ x : W 3, act g (emb x) (eIdx hd s) =
            xor (x (p3.symm s)) (g.mask (eIdx hd s)) := by
          intro x; simp only [act]; rw [hgs, emb_eIdx]
        rw [ha y, ha y0]
        cases y (p3.symm s) <;> cases y0 (p3.symm s) <;> cases g.mask (eIdx hd s) <;> rfl
      · rw [const1 y hy _ (hsymm_out s hs), hy'e, hy0'e, emb_eIdx, emb_eIdx,
          const2 y' hy' s hs y0' hy0']
        cases y0 (p3.symm s) <;> cases y0' s <;> rfl
    · rw [emb_ge hi, hy'e, emb_ge hi]
  have hphi : ∀ y ∈ T1, phi hd h2 (act g3 y) = phi hd h1 y := by
    intro y hy
    unfold phi
    rw [claim y hy, hg, act_mul, act_act_inv]
  refine ⟨g3, ?_, hphi⟩
  apply Finset.image_injective (phi_injective hd h2)
  rw [← e, actSet, Finset.image_image]
  exact Finset.image_congr (fun y hy => (hphi y hy).symm)

/-! ## Consequences -/

/-- **The rank does not depend on the frame.** -/
theorem rank_frame (hd : 3 ≤ d) {h1 h2 : Auto d} {T1 T2 : Finset (W 3)}
    (e : T1.image (phi hd h1) = T2.image (phi hd h2)) : rankQ3 T1 = rankQ3 T2 := by
  obtain ⟨g3, rfl, -⟩ := frame_change hd e
  exact (rankQ3_actSet g3 T1).symm

/-- **Whether a robot moves does not depend on the frame.** -/
theorem flips_empty_frame (hd : 3 ≤ d) {S : Finset (W d)} (h1 : ¬ S.card ≤ 1)
    (h3 : (free S).card ≤ 3) (h8 : S.card ≠ 8) {h : Auto d} {T : Finset (W 3)}
    (hST : S = T.image (phi hd h)) {y : W 3} (hy : y ∈ T) :
    ahFlips S (phi hd h y) = ∅ ↔ ahFlips T y = ∅ := by
  constructor
  · intro hem
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have := (mem_ahFlips_transport hd h1 h3 h8 _ (h.perm (eIdx hd t))).2
      ⟨h, T, y, t, hST, rfl, rfl, ht⟩
    rw [hem] at this; simp at this
  · intro hem
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨h', T', y', t, hST', hp', -, ht⟩ := (mem_ahFlips_transport hd h1 h3 h8 _ j).1 hj
    obtain ⟨g3, rfl, hg⟩ := frame_change hd (hST.symm.trans hST')
    have hyy : y' = act g3 y := phi_injective hd h' (by rw [hg y hy, hp'])
    rw [hyy, ahFlips_actSet, hem] at ht
    simp at ht

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
