module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuomcPick
public import MobilityMatters.Survey.UniformCircleFormation.Shared.WgArgatSmul

@[expose] public section

/-!
# Send the standard walkers inward

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 66 and Observation 4.1.19 p. 29 | `many_link_radial` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The intermediate set of Lemma 5.3.11, with the walkers at their anti-footprints. -/
noncomputable def manyLinkMiddle (A : Finset P) : Finset P :=
  (A \ stdWalker A) ∪ (stdWalker A).image (antiFoot A)

/-- Finish points of the intermediate configuration, read on the enclosing circle. -/
noncomputable def manyLinkLanding (A : Finset P) : Finset P :=
  (intPts (manyLinkMiddle A)).image (stdFinish (manyLinkMiddle A))

/-- The correspondence leaving the other points fixed and following each walker to its finish. -/
noncomputable def manyLinkMap (A : Finset P) (x : P) : P :=
  if x ∈ stdWalker A then stdFinish (manyLinkMiddle A) (antiFoot A x) else x

/-- Facts of Lemma 5.3.11: the standard walkers of `A` form a movable set with an unsatisfied walker, and the intermediate configuration `manyLinkMiddle A` is valid and ready, keeps the cardinality, center and radius of `A`, and has external points `A \ stdWalker A` and internal points the walkers' anti-footprints. -/
structure ManyLinkRadialFacts (A : Finset P) : Prop where
  movable : IsMovable A (stdWalker A)
  some_unsatisfied : ∃ x ∈ stdWalker A, ¬ Satisfied A x
  valid : IsValid (manyLinkMiddle A)
  ready : IsReady (manyLinkMiddle A)
  card_eq : (manyLinkMiddle A).card = A.card
  center_eq : center (manyLinkMiddle A) = center A
  radius_eq : radius (manyLinkMiddle A) = radius A
  external : extPts (manyLinkMiddle A) = A \ stdWalker A
  internal : intPts (manyLinkMiddle A) = (stdWalker A).image (antiFoot A)

/-- If `pickClass A Q` is nonempty, the class it picks satisfies `Q` (an application of the shared `pickClass_prop_of_nonempty`). -/
private theorem manyLink_radial_pick {A : Finset P} {Q : Finset P → Prop}
    (h : (pickClass A Q).Nonempty) : Q (pickClass A Q) :=
  pickClass_prop_of_nonempty h

/-- For `A` with more than five points and a nonempty `walkersOnSEC A`, that set is movable in `A` and contains a walker that is not satisfied. -/
private theorem manyLink_radial_selected {A : Finset P} (hbig : 5 < A.card)
    (h : (walkersOnSEC A).Nonempty) :
    IsMovable A (walkersOnSEC A) ∧ ∃ x ∈ walkersOnSEC A, ¬ Satisfied A x := by
  classical
  by_cases hnum : numClasses A ≤ 1
  · simp [walkersOnSEC, hnum] at h
  by_cases hl : IsLocked A
  · have hnl : ¬ ¬ IsLocked A := fun hn => hn hl
    rw [walkersOnSEC, if_neg hnum, if_neg hnl, if_pos hbig] at h ⊢
    have hs := manyLink_radial_pick h
    exact ⟨hs.1.2.1, hs.2⟩
  · rw [walkersOnSEC, if_neg hnum, if_pos hl] at h ⊢
    have hs := manyLink_radial_pick h
    exact ⟨hs.1, hs.2.1⟩

/-- For positive radius and `x` on the smallest enclosing circle, the anti-footprint of `x` lies at one third of the vector from the center to `x`. -/
private theorem manyLink_radial_anti_sub {A : Finset P} {x : P}
    (hr : 0 < radius A) (hx : OnSEC A x) :
    antiFoot A x - center A = (1 / 3 : ℝ) • (x - center A) := by
  have hd : dist x (center A) = radius A := hx
  have hq : radius A / 3 / radius A = (1 / 3 : ℝ) := by
    field_simp [hr.ne'] <;> ring
  unfold antiFoot
  rw [add_sub_cancel_left, hd, hq]

/-- For positive radius and `x` on the smallest enclosing circle, the anti-footprint of `x` is at distance `radius A / 3` from the center. -/
private theorem manyLink_radial_anti_dist {A : Finset P} {x : P}
    (hr : 0 < radius A) (hx : OnSEC A x) :
    dist (antiFoot A x) (center A) = radius A / 3 := by
  have hd : dist x (center A) = radius A := hx
  rw [dist_eq_norm, manyLink_radial_anti_sub hr hx, norm_smul, ← dist_eq_norm,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), hd]
  ring

/-- Scaling `x - c` by a positive factor `t` to get `y - c` leaves the argument seen from `c` unchanged.
Thin application of `ucf_argAt_smul` (`Shared/WgArgatSmul`). -/
private theorem manyLink_radial_arg {c x y : P} {t : ℝ} (ht : 0 < t)
    (h : y - c = t • (x - c)) : argAt c y = argAt c x :=
  ucf_argAt_smul ht h

/-- Lemma 5.3.11 (with Observation 4.1.19): if `n > 5` and `B` follows `A` by a valid chain link of standard walkers and finishes, then `ManyLinkRadialFacts A` holds. -/
theorem many_link_radial {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) : ManyLinkRadialFacts A := by
  classical
  obtain ⟨hAn, hvalid, hsec, hwalk, -⟩ := h
  have hbig : 5 < A.card := by rwa [hAn]
  have hr := ft_radius_pos hvalid
  have hfoot (x : P) (hx : x ∈ A) : foot A x = x := by
    have hd : dist x (center A) = radius A := hsec x hx
    unfold foot
    rw [hd, div_self hr.ne', one_smul]
    abel
  have hfeet : footSet A = A := by
    change A.image (foot A) = A
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rwa [hfoot y hy]
    · intro hx
      exact Finset.mem_image.2 ⟨x, hx, hfoot x hx⟩
  let W := stdWalker A
  have hnorm (x : P) : x ∈ W ↔ x ∈ A ∧ x ∈ walkersOnSEC A := by
    change (x ∈ A.filter fun y => foot A y ∈ walkersOnSEC (footSet A)) ↔ _
    rw [Finset.mem_filter, hfeet]
    constructor
    · rintro ⟨hx, hw⟩
      exact ⟨hx, by simpa only [hfoot x hx] using hw⟩
    · rintro ⟨hx, hw⟩
      exact ⟨hx, by rwa [hfoot x hx]⟩
  have hselected := manyLink_radial_selected hbig (show (walkersOnSEC A).Nonempty from by
    obtain ⟨x, hx⟩ := hwalk
    exact ⟨x, ((hnorm x).1 hx).2⟩)
  have hsub : walkersOnSEC A ⊆ A := by
    obtain ⟨x, -, he⟩ := hselected.1.1
    rw [he]
    exact Finset.filter_subset _ _
  have hWeq : W = walkersOnSEC A := by
    ext x
    exact (hnorm x).trans ⟨And.right, fun hx => ⟨hsub hx, hx⟩⟩
  obtain ⟨hmov, hunsat⟩ : IsMovable A W ∧ ∃ x ∈ W, ¬ Satisfied A x := by
    rw [hWeq]
    exact hselected
  have hWsub : W ⊆ A := by
    intro x hx
    exact ((hnorm x).1 hx).1
  let E := A \ W
  let I := W.image (antiFoot A)
  let M := E ∪ I
  have hEne : E.Nonempty := by
    by_contra he
    apply hmov.2.1
    ext x
    constructor
    · exact fun hx => hWsub hx
    · intro hx
      by_contra hw
      exact he ⟨x, Finset.mem_sdiff.2 ⟨hx, hw⟩⟩
  have hMne : M.Nonempty := by
    obtain ⟨x, hx⟩ := hEne
    exact ⟨x, Finset.mem_union_left I hx⟩
  have hEdist {x : P} (hx : x ∈ E) : dist x (center A) = radius A :=
    hsec x (Finset.mem_sdiff.1 hx).1
  have hIdist {x : P} (hx : x ∈ I) : dist x (center A) = radius A / 3 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact manyLink_radial_anti_dist hr (hsec y (hWsub hy))
  have hEsed : IsSED E (center A) (radius A) := by
    rw [← hmov.2.2.1, ← hmov.2.2.2]
    exact isSED_center hEne
  have hMsed : IsSED M (center A) (radius A) := by
    refine ⟨?_, fun c r hcov => hEsed.2 c r fun x hx => hcov x (Finset.mem_union_left I hx)⟩
    intro x hx
    rcases Finset.mem_union.1 hx with he | hi
    · exact (hEdist he).le
    · rw [hIdist hi]
      linarith
  have hcr := isSED_unique (isSED_center hMne) hMsed
  have hEon {x : P} (hx : x ∈ E) : OnSEC M x := by
    change dist x (center M) = radius M
    rw [hcr.1, hcr.2]
    exact hEdist hx
  have hI3 {x : P} (hx : x ∈ I) : dist x (center M) = radius M / 3 := by
    rw [hcr.1, hcr.2]
    exact hIdist hx
  have hInot {x : P} (hx : x ∈ I) : ¬ OnSEC M x := by
    intro he
    change dist x (center M) = radius M at he
    rw [hI3 hx, hcr.2] at he
    linarith
  have hExt : extPts M = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨hm, ho⟩ := fc_ext_mem hx
      rcases Finset.mem_union.1 hm with he | hi
      · exact he
      · exact (hInot hi ho).elim
    · intro hx
      exact Finset.mem_filter.2 ⟨Finset.mem_union_left I hx, hEon hx⟩
  have hInt : intPts M = I := by
    ext x
    constructor
    · intro hx
      obtain ⟨hm, ho⟩ := fc_int_mem hx
      rcases Finset.mem_union.1 hm with he | hi
      · exact (ho (hEon he)).elim
      · exact hi
    · intro hx
      exact Finset.mem_filter.2 ⟨Finset.mem_union_right E hx, hInot hx⟩
  let f : P → P := fun x => if x ∈ W then antiFoot A x else x
  let t : P → ℝ := fun x => if x ∈ W then 1 / 3 else 1
  have ht (x : P) : 0 < t x := by
    dsimp only [t]
    split <;> norm_num
  have hf (x : P) (hx : x ∈ A) : f x - center A = t x • (x - center A) := by
    by_cases hw : x ∈ W
    · simpa only [f, t, if_pos hw] using manyLink_radial_anti_sub hr (hsec x hx)
    · simp only [f, t, if_neg hw, one_smul]
  have harg (x : P) (hx : x ∈ A) : argAt (center A) (f x) = argAt (center A) x :=
    manyLink_radial_arg (ht x) (hf x hx)
  have hinj : Set.InjOn f (A : Set P) := by
    intro x hx y hy he
    have ha : argAt (center A) x = argAt (center A) y := by
      rw [← harg x hx, ← harg y hy, he]
    apply fc_inj hvalid.2.1 hx hy
    unfold cw
    rw [ha, sub_self, fc_tm_zero]
  have himage : A.image f = M := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      by_cases hw : x ∈ W
      · simp only [f, if_pos hw]
        exact Finset.mem_union_right E (Finset.mem_image_of_mem _ hw)
      · simp only [f, if_neg hw]
        exact Finset.mem_union_left I (Finset.mem_sdiff.2 ⟨hx, hw⟩)
    · intro hz
      rcases Finset.mem_union.1 hz with he | hi
      · obtain ⟨hx, hw⟩ := Finset.mem_sdiff.1 he
        exact Finset.mem_image.2 ⟨z, hx, if_neg hw⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_image.2 ⟨x, hWsub hx, if_pos hx⟩
  have hcard : M.card = A.card := by
    rw [← himage, Finset.card_image_of_injOn hinj]
  have hCo : ¬ IsCoRadial M := by
    rintro ⟨u, hu, v, hv, huv, hRay⟩
    rw [← himage] at hu hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    apply hvalid.2.1
    refine ⟨x, hx, y, hy, fun he => huv (congrArg f he), ?_⟩
    change SameRay ℝ (x - center A) (y - center A)
    change SameRay ℝ (f x - center M) (f y - center M) at hRay
    rw [hcr.1, hf x hx, hf y hy] at hRay
    rcases hRay with hz | hz | ⟨a, b, ha, hb, hab⟩
    · exact Or.inl ((smul_eq_zero.1 hz).resolve_left (ht x).ne')
    · exact Or.inr (Or.inl ((smul_eq_zero.1 hz).resolve_left (ht y).ne'))
    · exact Or.inr (Or.inr ⟨a * t x, b * t y, mul_pos ha (ht x), mul_pos hb (ht y),
        by simpa only [smul_smul] using hab⟩)
  have hHalf : ¬ IsHalfDisk M := by
    rintro ⟨v, hv, hh⟩
    apply hvalid.2.2.1
    refine ⟨v, hv, fun x hx => ?_⟩
    have hfx : f x ∈ M := by
      rw [← himage]
      exact Finset.mem_image_of_mem f hx
    have hle := hh (f x) hfx
    rw [hcr.1, hf x hx, ft_cross_smul] at hle
    by_contra hnpos
    exact (not_lt_of_ge hle) (mul_pos (ht x) (lt_of_not_ge hnpos))
  have hback {x : P} (hx : x ∈ W) : foot M (antiFoot A x) = x := by
    have ho := hsec x (hWsub hx)
    have hq : radius A / (radius A / 3) = (3 : ℝ) := by
      field_simp [hr.ne'] <;> ring
    unfold foot
    rw [hcr.1, hcr.2, manyLink_radial_anti_dist hr ho, hq,
      manyLink_radial_anti_sub hr ho, smul_smul,
      show (3 : ℝ) * (1 / 3) = 1 by norm_num, one_smul]
    abel
  have hreloc : IsRelocationMap M (foot M) := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv he
      have huI : u ∈ I := by rw [← hInt]; exact hu
      have hvI : v ∈ I := by rw [← hInt]; exact hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 huI
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hvI
      rw [hback hx, hback hy] at he
      exact congrArg (antiFoot A) he
    · intro u hu
      rw [hInt] at hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      have hxA := hWsub hx
      rw [hback hx]
      refine ⟨?_, Or.inl ?_⟩
      · change dist x (center M) = radius M
        rw [hcr.1, hcr.2]
        exact hsec x hxA
      · intro e he
        rw [hExt] at he
        obtain ⟨heA, heW⟩ := Finset.mem_sdiff.1 he
        have hpos : 0 < cw (center A) x e := by
          refine lt_of_le_of_ne (fc_cw_mem (center A) x e).1 ?_
          intro hz
          exact heW (fc_inj hvalid.2.1 hxA heA hz.symm ▸ hx)
        have ha := manyLink_radial_arg (by norm_num : (0 : ℝ) < 1 / 3)
          (manyLink_radial_anti_sub hr (hsec x hxA))
        rw [hcr.1]
        unfold cw
        rw [ha, sub_self, fc_tm_zero]
        exact hpos
  have hRimage : (intPts M).image (foot M) = W := by
    rw [hInt]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      rwa [hback hz]
    · intro hx
      exact Finset.mem_image.2 ⟨antiFoot A x, Finset.mem_image_of_mem _ hx, hback hx⟩
  have hEW : E ∪ W = A := by
    ext x
    simp only [E, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hWsub hx
    · intro hx
      by_cases hw : x ∈ W
      · exact Or.inr hw
      · exact Or.inl ⟨hx, hw⟩
  have hready : IsReady M := by
    refine ⟨?_, ⟨W, ?_, ?_⟩⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with he | hi
      · exact Or.inl (hEon he)
      · exact Or.inr (hI3 hi).le
    · refine ⟨foot M, hreloc, ?_⟩
      first | exact hRimage | exact hRimage.symm
    · rw [hExt, hEW]
      exact hmov.1
  have hMvalid : IsValid M := by
    refine ⟨?_, hCo, hHalf, Or.inl hready⟩
    rw [hcard]
    exact hvalid.1
  exact ⟨hmov, hunsat, hMvalid, hready, hcard, hcr.1, hcr.2, hExt, hInt⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
