module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousDisk
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CjExtNonempty
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupCjClsImage
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CjExtSomeCommon

@[expose] public section

/-!
# The selected cohort during a radial cautious move

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.8–5.3.9 | `cautious_radial_job` | PROVED |

Proof notes. If `S = I` the rays force `b = a`. Otherwise `S` is not Ready and some point is
strictly inside `SEC` (a moved inward walker or the unfinished outward mover), so `S` is not
Regular (`coRadial_regular_onSEC`). Angle sequences, `μ`, classes, period and Double-biangularity
are transported along the rays (`radial_alphaSeq`). Inward: internal points of `S` are walkers,
which share one `μ` because `W(F(I))` is an analogy class, so `S` is Valid Waiting with
`W S = movers.image b`. Outward: `selectC` is transported (`extClass` and `pickClass` see the same
classes, the selected class keeping its unfinished internal mover), and the Valid Waiting or
not-Waiting branch is preserved.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

open Classical in
theorem cj_extClass_eq_none_iff (cls : P → Finset P) (S : Finset P) :
    extClass cls S = none ↔
      ¬ ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y := extClass_eq_none_iff_shared cls S

open Classical in
theorem cj_extClass_spec {cls : P → Finset P} {S C : Finset P} (h : extClass cls S = some C) :
    (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y := extClass_spec_shared h

open Classical in
theorem cj_extClass_eq_some {cls : P → Finset P} {S C : Finset P}
    (hC : (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y)
    (huniq : ∀ C', ((∃ e ∈ extPts S, C' = cls e) ∧ extPts S ⊆ C' ∧ ∃ y ∈ C', ¬ OnSEC S y) →
      C' = C) :
    extClass cls S = some C := extClass_eq_some_shared hC huniq

open Classical in
theorem cj_ext_nonempty {S : Finset P} (h : S.Nonempty) : (extPts S).Nonempty :=
  ext_nonempty_shared h

open Classical in
/-- A class given by a key, on an indexed set, is the image of the index class. -/
theorem cj_cls_image {n : ℕ} {S : Finset P} {b : Fin n → P} (hS : S = Finset.univ.image b)
    (cls : P → Finset P) (κS : P → List ℝ) (κ : Fin n → List ℝ)
    (hcls : ∀ x y, y ∈ cls x ↔ y ∈ S ∧ κS y = κS x) (h : ∀ i, κS (b i) = κ i) (i : Fin n) :
    cls (b i) = (Finset.univ.filter fun j => κ j = κ i).image b :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.cls_image_shared hS cls κS κ hcls h i

open Classical in
theorem cj_ext_none {n : ℕ} {I S : Finset P} {a b : Fin n → P} (hI : I = Finset.univ.image a)
    (hS : S = Finset.univ.image b) (hai : Function.Injective a) (hbi : Function.Injective b)
    (hext : ∀ i, OnSEC I (a i) → OnSEC S (b i)) (hEn : (extPts I).Nonempty)
    {clsI clsS : P → Finset P} (κ : Fin n → List ℝ)
    (hcI : ∀ i, clsI (a i) = (Finset.univ.filter fun j => κ j = κ i).image a)
    (hcS : ∀ i, clsS (b i) = (Finset.univ.filter fun j => κ j = κ i).image b)
    (h : extClass clsI I = none) : extClass clsS S = none := ext_none_shared hI hS hai hbi hext hEn _ hcI hcS h

open Classical in
theorem cj_ext_some {n : ℕ} {I S : Finset P} {a b : Fin n → P} (hI : I = Finset.univ.image a)
    (hS : S = Finset.univ.image b) (hai : Function.Injective a) (hbi : Function.Injective b)
    (hext : ∀ i, OnSEC I (a i) → OnSEC S (b i))
    {clsI clsS : P → Finset P} (κ : Fin n → List ℝ)
    (hcI : ∀ i, clsI (a i) = (Finset.univ.filter fun j => κ j = κ i).image a)
    (hcS : ∀ i, clsS (b i) = (Finset.univ.filter fun j => κ j = κ i).image b)
    (M : Finset (Fin n)) (i0 : Fin n) (hi0 : i0 ∈ M) (hint0 : ¬ OnSEC S (b i0))
    (hkeep : ∀ i ∉ M, OnSEC S (b i) → OnSEC I (a i))
    (h : extClass clsI I = some (M.image a)) : extClass clsS S = some (M.image b) := ext_some_shared hI hS hai hbi hext _ hcI hcS M i0 hi0 hint0 hkeep h

open Classical in
theorem cj_pick {n : ℕ} {I S : Finset P} {a b : Fin n → P} (hI : I = Finset.univ.image a)
    (hS : S = Finset.univ.image b) (hai : Function.Injective a)
    (hμ : ∀ i, mu S (b i) = mu I (a i)) {QI QS : Finset P → Prop}
    (hQ : ∀ i, QS (analogyClass S (b i)) ↔ QI (analogyClass I (a i)))
    (M : Finset (Fin n)) (hM : M.Nonempty) (h : pickClass I QI = M.image a) :
    pickClass S QS = M.image b := by
  have hbmem : ∀ j, b j ∈ S := fun j => by
    rw [hS]; exact Finset.mem_image_of_mem b (Finset.mem_univ j)
  have hamem : ∀ j, a j ∈ I := fun j => by
    rw [hI]; exact Finset.mem_image_of_mem a (Finset.mem_univ j)
  have hfS : S.filter (fun x => QS (analogyClass S x)) =
      (Finset.univ.filter fun i => QI (analogyClass I (a i))).image b := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hq⟩
      rw [hS] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hQ i).1 hq⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hbmem i, (hQ i).2 (Finset.mem_filter.1 hi).2⟩
  have hfI : I.filter (fun x => QI (analogyClass I x)) =
      (Finset.univ.filter fun i => QI (analogyClass I (a i))).image a := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hq⟩
      rw [hI] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hamem i, (Finset.mem_filter.1 hi).2⟩
  have hmS : (S.filter fun x => QS (analogyClass S x)).image (mu S) =
      (Finset.univ.filter fun i => QI (analogyClass I (a i))).image (fun i => mu I (a i)) := by
    rw [hfS, Finset.image_image]
    apply Finset.image_congr
    intro i _
    exact hμ i
  have hmI : (I.filter fun x => QI (analogyClass I x)).image (mu I) =
      (Finset.univ.filter fun i => QI (analogyClass I (a i))).image (fun i => mu I (a i)) := by
    rw [hfI, Finset.image_image]; rfl
  have key : ∀ (s t : Finset (List ℝ)) (hs : s.Nonempty) (ht : t.Nonempty), s = t →
      s.min' hs = t.min' ht := by
    rintro s t hs ht rfl; rfl
  unfold pickClass at h ⊢
  by_cases hTn : (Finset.univ.filter fun i => QI (analogyClass I (a i))).Nonempty
  · have hSn : (S.filter fun x => QS (analogyClass S x)).Nonempty := by
      rw [hfS]; exact hTn.image b
    have hIn : (I.filter fun x => QI (analogyClass I x)).Nonempty := by
      rw [hfI]; exact hTn.image a
    rw [dif_pos hIn, key _ _ _ (hTn.image _) hmI] at h
    rw [dif_pos hSn, key _ _ _ (hTn.image _) hmS]
    generalize ((Finset.univ.filter fun i => QI (analogyClass I (a i))).image
      (fun i => mu I (a i))).min' (hTn.image _) = m at h ⊢
    have hM' : ∀ j, j ∈ M ↔ mu I (a j) = m := by
      intro j
      constructor
      · intro hj
        have := Finset.mem_image_of_mem a hj
        rw [← h] at this
        exact (Finset.mem_filter.1 this).2
      · intro hj
        have : a j ∈ M.image a := by
          rw [← h]; exact Finset.mem_filter.2 ⟨hamem j, hj⟩
        obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 this
        rwa [← hai hkj]
    ext x
    constructor
    · intro hx
      obtain ⟨hxS, hxm⟩ := Finset.mem_filter.1 hx
      rw [hS] at hxS
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxS
      rw [hμ] at hxm
      exact Finset.mem_image_of_mem b ((hM' j).2 hxm)
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨hbmem j, by rw [hμ]; exact (hM' j).1 hj⟩
  · exfalso
    have hIn : ¬ (I.filter fun x => QI (analogyClass I x)).Nonempty := by
      rw [hfI]
      rintro ⟨x, hx⟩
      obtain ⟨i, hi, -⟩ := Finset.mem_image.1 hx
      exact hTn ⟨i, hi⟩
    rw [dif_neg hIn] at h
    obtain ⟨j, hj⟩ := hM
    have : a j ∈ M.image a := Finset.mem_image_of_mem a hj
    rw [← h] at this
    simp at this

open Classical in
/-- The class of Move All to SEC lies in one analogy class. -/
theorem cj_selectC_mu (S : Finset P) : ∀ x ∈ selectC S, ∀ y ∈ selectC S, mu S x = mu S y := by
  have hst : ∀ C, (if IsBiangular S then extClass (strongClass S) S else none) = some C →
      ∀ x ∈ C, ∀ y ∈ C, mu S x = mu S y := by
    intro C h x hx y hy
    by_cases hb : IsBiangular S
    · rw [if_pos hb] at h
      obtain ⟨⟨e, -, rfl⟩, -, -⟩ := cj_extClass_spec h
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      unfold mu betaSeq
      rw [hx', hy']
    · rw [if_neg hb] at h; cases h
  have han : ∀ C, (if IsDoubleBiangular S then extClass (analogyClass S) S else none) = some C →
      ∀ x ∈ C, ∀ y ∈ C, mu S x = mu S y := by
    intro C h x hx y hy
    by_cases hb : IsDoubleBiangular S
    · rw [if_pos hb] at h
      obtain ⟨⟨e, -, rfl⟩, -, -⟩ := cj_extClass_spec h
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
    · rw [if_neg hb] at h; cases h
  have hpk : ∀ Q : Finset P → Prop, ∀ x ∈ pickClass S Q, ∀ y ∈ pickClass S Q,
      mu S x = mu S y := by
    intro Q x hx y hy
    unfold pickClass at hx hy
    split_ifs at hx hy with h0
    · rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
    · simp at hx
  unfold selectC
  generalize (if IsBiangular S then extClass (strongClass S) S else none) = o1 at hst ⊢
  generalize (if IsDoubleBiangular S then extClass (analogyClass S) S else none) = o2 at han ⊢
  rcases o1 with _ | C
  · rcases o2 with _ | C
    · exact hpk _
    · exact han C rfl
  · exact hst C rfl

/-- Before the selected movers reach their endpoints, a successor that is the entry set or not
Ready, and not Pre-regular, keeps the same cautious job. -/
theorem cautious_radial_job {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) (a b : Fin n → P) (dir : Bool) (movers : Finset (Fin n))
    (hai : Function.Injective a)
    (hjob : cautiousJob W Fs (Finset.univ.image a) = some (dir, movers.image a))
    (htrack : ∀ i, b i ∈ cautiousTrack (Finset.univ.image a) a dir movers i) :
    let I := Finset.univ.image a
    let S := Finset.univ.image b
    (S = I ∨ ¬ IsReady S) → ¬ IsPreRegular S →
      (∃ i ∈ movers, b i ≠ cautiousEndpoint I dir (a i)) →
      cautiousJob W Fs S = some (dir, movers.image b) := by
  classical
  dsimp only
  intro hSI hPR hunf
  by_cases hba : b = a
  · subst hba; exact hjob
  have hcardI : (Finset.univ.image a).card = n := by
    rw [Finset.card_image_of_injective _ hai, Finset.card_univ, Fintype.card_fin]
  have hD := cautious_radial_disk hn hR a b dir movers hai hjob htrack
  dsimp only at hD
  obtain ⟨hc, hrS, hft, hfix, hCenS, hHDS, hCRS, -, hbinj, hrad, hdist⟩ := hD
  have hcardS : (Finset.univ.image b).card = n := by
    rw [Finset.card_image_of_injective _ hbinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨-, -, hCenI, -, hCRI, hnoI, hcase⟩ := cautious_job_cases hn hR hcardI hjob
  set I := Finset.univ.image a with hI
  set S := Finset.univ.image b with hS
  have haI : ∀ i, a i ∈ I := fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hbS : ∀ i, b i ∈ S := fun i => Finset.mem_image_of_mem b (Finset.mem_univ i)
  have hIn : I.Nonempty := ⟨a ⟨0, by omega⟩, haI _⟩
  have hr : 0 < radius I :=
    radius_pos (haI ⟨0, by omega⟩) (haI ⟨1, by omega⟩) (fun h => by
      have := hai h
      simp at this)
  have hnec : ∀ x ∈ I, x ≠ center I := fun x hx h =>
    hCenI (by unfold IsCentral; rw [← h]; exact hx)
  have hd0 : ∀ i, 0 < dist (a i) (center I) := fun i => dist_pos.2 (hnec _ (haI i))
  have hdI : ∀ i, dist (a i) (center I) ≤ radius I := fun i =>
    (isSED_center hIn).1 (a i) (haI i)
  have hsec : ∀ x, OnSEC S x ↔ OnSEC I x := by
    intro x; unfold OnSEC; rw [hc, hrS]
  have hfootself : ∀ x, OnSEC I x → foot I x = x := by
    intro x h
    unfold foot
    rw [show dist x (center I) = radius I from h, div_self hr.ne', one_smul]
    abel
  have hfoot : ∀ i, OnSEC S (b i) → b i = foot I (a i) := by
    intro i h
    rw [hsec] at h
    have h' : dist (b i) (center I) = radius I := h
    obtain ⟨t, ht, hbt⟩ := hrad i
    rw [dist_eq_norm, hbt, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm] at h'
    have htt : t = radius I / dist (a i) (center I) := by
      rw [← h', mul_div_cancel_right₀ _ (hd0 i).ne']
    unfold foot
    rw [← htt, ← hbt]
    abel
  have hfoot_eq : ∀ i, foot S (b i) = foot I (a i) := by
    intro i
    by_cases hm : i ∈ movers
    · exact (hft i hm).1
    · rw [hfix i hm]; unfold foot; rw [hc, hrS]
  have hFS : footSet S = footSet I := by
    ext x
    simp only [footSet, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨a i, haI i, (hfoot_eq i).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨b i, hbS i, hfoot_eq i⟩
  have hnS : ¬ IsReady S := by
    rcases hSI with h | h
    · exfalso
      apply hba
      funext i
      have hbi : b i ∈ I := by rw [← h]; exact hbS i
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hbi
      obtain ⟨t, ht, hbt⟩ := hrad i
      by_contra hne
      have hij : i ≠ j := fun e => hne (by rw [← hj, e])
      refine hCRI ⟨a i, haI i, a j, haI j, fun e => hij (hai e), ?_⟩
      rw [hj, hbt]
      exact SameRay.sameRay_pos_smul_right _ ht
    · exact h
  have hnoS : ∀ x ∈ S, ¬ InInt3 S x := by
    intro x hx h3
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have h3' : dist (b i) (center S) < radius S / 3 := h3
    rw [hc, hrS] at h3'
    linarith [(hdist i).1]
  have hno3 : ¬ ∃ x ∈ S, InInt3 S x := fun ⟨x, hx, h3⟩ => hnoS x hx h3
  -- some point is strictly inside SEC, so `S` is not Regular
  have hnotall : ∃ i, ¬ OnSEC S (b i) := by
    rcases id hcase with ⟨hdir, -⟩ | ⟨hdir, -⟩
    · subst hdir
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
        by_contra h
        push_neg at h
        exact hba (funext h)
      have hm : i ∈ movers := by
        by_contra hm
        exact hi (hfix i hm)
      refine ⟨i, fun h => hi ?_⟩
      have ht := htrack i
      simp only [cautiousTrack, cautiousEndpoint, antiFoot, hm, ↓reduceIte,
        Bool.false_eq_true] at ht
      obtain ⟨p, q, hp, hq, hpq, hbi⟩ := ht
      obtain rfl : p = 1 - q := by linarith
      have hk : b i - center I =
          (1 - q + q * (radius I / 3 / dist (a i) (center I))) • (a i - center I) := by
        rw [← hbi]; module
      rw [hsec] at h
      have h' : dist (b i) (center I) = radius I := h
      have hk0 : 0 ≤ radius I / 3 / dist (a i) (center I) :=
        div_nonneg (div_nonneg hr.le (by norm_num)) dist_nonneg
      have hnn : 0 ≤ 1 - q + q * (radius I / 3 / dist (a i) (center I)) :=
        add_nonneg hp (mul_nonneg hq hk0)
      rw [dist_eq_norm, hk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, ← dist_eq_norm,
        add_mul, mul_assoc, div_mul_cancel₀ _ (hd0 i).ne'] at h'
      have h1 : q * radius I ≤ 0 := by nlinarith [mul_nonneg hp (sub_nonneg.2 (hdI i))]
      have hq0 : q = 0 := by
        rcases eq_or_lt_of_le hq with h2 | h2
        · exact h2.symm
        · exact absurd h1 (not_le.2 (mul_pos h2 hr))
      subst hq0
      simpa using hbi.symm
    · subst hdir
      obtain ⟨i, -, hne⟩ := hunf
      exact ⟨i, fun h => hne (by rw [hfoot i h]; simp [cautiousEndpoint])⟩
  have hnReg : ¬ IsRegular S := fun h => by
    obtain ⟨i, hi⟩ := hnotall
    exact hi (coRadial_regular_onSEC (by rw [hcardS]; omega) h _ (hbS i))
  -- angle sequences along the rays
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨f, hfa⟩ : ∃ f : P → P, ∀ i, f (a i) = b i :=
    ⟨fun x => b (Function.invFun a x), fun i => by
      simp only [Function.leftInverse_invFun hai i]⟩
  have himg : I.image f = S := by
    rw [hI, hS, Finset.image_image]
    congr 1
    funext i
    exact hfa i
  have hinj : Set.InjOn f (I : Set P) := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [hfa, hfa] at hxy
    rw [hbinj hxy]
  have hα := radial_alphaSeq hc hCRI hCRS (by omega) himg hinj (fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hfa]
    exact hrad i)
  have hα' : ∀ i, alphaSeq S (b i) = alphaSeq I (a i) := fun i => by
    rw [← hfa]; exact hα _ (haI i)
  have hμ : ∀ i, mu S (b i) = mu I (a i) := fun i => by
    unfold mu betaSeq; rw [hα' i]
  have hβ : ∀ i, betaSeq S (b i) = betaSeq I (a i) := fun i => by
    unfold betaSeq; rw [hα' i]
  -- walkers of a Valid Waiting entry set form one `μ`-class
  have hfinj : Set.InjOn (foot I) (I : Set P) := by
    intro x hx y hy hxy
    by_contra hne
    apply hCRI
    refine ⟨x, hx, y, hy, hne, ?_⟩
    have e1 : foot I x - center I = foot I y - center I := by rw [hxy]
    rw [ft_foot_sub, ft_foot_sub] at e1
    exact Or.inr (Or.inr ⟨_, _, div_pos hr (dist_pos.2 (hnec x hx)),
      div_pos hr (dist_pos.2 (hnec y hy)), e1⟩)
  have hbij : Set.BijOn (foot I) (I : Set P) (footSet I : Set P) := by
    refine ⟨fun z hz => ?_, hfinj, fun w hw => ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hz))
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
      exact ⟨z, Finset.mem_coe.2 hz, rfl⟩
  have hWF : IsValid I → IsWaiting I → ∀ x ∈ W I, ∀ y ∈ I, (y ∈ W I ↔ mu I y = mu I x) := by
    intro hV hWt x hx y hy
    have hwf := hR.walker_foot I hcardI hV hWt
    have hFv := std_footSet_valid hV
    have hon : ∀ t ∈ footSet I, OnSEC I t := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
      exact ft_foot_onSEC hr.le (hnec z hz)
    have hEF : extPts I ⊆ footSet I := by
      intro e he
      obtain ⟨heI, heo⟩ := Finset.mem_filter.1 he
      exact Finset.mem_image.2 ⟨e, heI, hfootself e heo⟩
    have hcrF := ft_center_radius hIn hEF hon
    have hFW : IsWaiting (footSet I) := ft_waiting hr hon hcrF
    have hcardF : (footSet I).card = n := by
      rw [footSet, Finset.card_image_of_injOn hfinj, hcardI]
    have hmuF : ∀ z ∈ I, mu (footSet I) (foot I z) = mu I z :=
      ce_mu_eq hbij hcrF.1 hCRI hFv.1.2.1 (by omega)
        (fun z hz => ⟨_, div_pos hr (dist_pos.2 (hnec z hz)), ft_foot_sub z⟩)
    rw [hwf] at hx ⊢
    obtain ⟨hxI, hxF⟩ := Finset.mem_filter.1 hx
    have hnum : numClasses (footSet I) ≠ 1 := by
      intro h1
      rw [hR.walker_none (footSet I) hcardF hFv.1 hFW h1] at hxF
      simp at hxF
    have hpos : 0 < numClasses (footSet I) :=
      Finset.card_pos.2 (Finset.Nonempty.image (hIn.image (foot I)) _)
    obtain ⟨⟨x0, -, hC⟩, -⟩ := hR.walker_movable (footSet I) hcardF hFv.1 hFW hFv.2 (by omega)
    rw [hC] at hxF
    rw [Finset.mem_filter, hC]
    have hxF' := (Finset.mem_filter.1 hxF).2
    rw [hmuF x hxI] at hxF'
    constructor
    · rintro ⟨-, hyF⟩
      have := (Finset.mem_filter.1 hyF).2
      rw [hmuF y hy] at this
      rw [this, hxF']
    · intro hyx
      refine ⟨hy, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hy, ?_⟩⟩
      rw [hmuF y hy, hyx, hxF']
  -- the branch of `cautiousJob` on `S`
  unfold cautiousJob
  simp only [hnReg, hPR, hCenS, hHDS, hCRS, hnS, hno3, and_false, ↓reduceIte]
  rcases hcase with ⟨rfl, hM, hV, hWt, hsubW⟩ | ⟨rfl, hM, hcase2⟩
  · -- inward: Move Walkers to SEC/3
    have hmovI : ∀ i, i ∈ movers ↔ a i ∈ W I := fun i =>
      ⟨fun h => by rw [← hM]; exact Finset.mem_image_of_mem a h,
       fun h => by
        rw [← hM] at h
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
        rwa [← hai hji]⟩
    have hwfI := hR.walker_foot I hcardI hV hWt
    have hintmov : ∀ i, ¬ OnSEC S (b i) → i ∈ movers := by
      intro i h
      by_contra hm
      apply hm
      rw [hmovI]
      apply hsubW
      refine Finset.mem_filter.2 ⟨haI i, fun h' => h ?_⟩
      rw [hfix i hm, hsec]
      exact h'
    have hmmu : ∀ i ∈ movers, ∀ j ∈ movers, mu I (a i) = mu I (a j) := by
      intro i hi j hj
      exact ((hWF hV hWt (a i) ((hmovI i).1 hi) (a j) (haI j)).1 ((hmovI j).1 hj)).symm
    have hWS : IsWaiting S := by
      refine ⟨hnoS, fun x hx y hy => ?_⟩
      obtain ⟨hxS, hxo⟩ := Finset.mem_filter.1 hx
      obtain ⟨hyS, hyo⟩ := Finset.mem_filter.1 hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxS
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hyS
      rw [hμ, hμ]
      exact hmmu i (hintmov i hxo) j (hintmov j hyo)
    have hVS : IsValid S := ⟨by rw [hcardS]; omega, hCRS, hHDS, Or.inr hWS⟩
    have hwfS := hR.walker_foot S hcardS hVS hWS
    have hWSeq : W S = movers.image b := by
      rw [hwfS, hFS]
      ext x
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hfx⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        rw [hfoot_eq] at hfx
        exact Finset.mem_image_of_mem b
          ((hmovI i).2 (by rw [hwfI]; exact Finset.mem_filter.2 ⟨haI i, hfx⟩))
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨hbS i, ?_⟩
        rw [hfoot_eq]
        have := (hmovI i).1 hi
        rw [hwfI] at this
        exact (Finset.mem_filter.1 this).2
    have hsubS : intPts S ⊆ W S := by
      intro x hx
      obtain ⟨hxS, hxo⟩ := Finset.mem_filter.1 hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxS
      rw [hWSeq]
      exact Finset.mem_image_of_mem b (hintmov i hxo)
    rw [if_pos (And.intro hVS hWS), if_pos hsubS, hWSeq]
  · -- outward: Move All to SEC
    obtain ⟨i0, hi0, hne0⟩ := hunf
    have hint0 : ¬ OnSEC S (b i0) := fun h =>
      hne0 (by rw [hfoot i0 h]; simp [cautiousEndpoint])
    have hstay : ∀ i, OnSEC I (a i) → b i = a i := by
      intro i h
      by_cases hm : i ∈ movers
      · have ht := htrack i
        simp [cautiousTrack, cautiousEndpoint, hm, hfootself _ h] at ht
        exact ht
      · exact hfix i hm
    have hext : ∀ i, OnSEC I (a i) → OnSEC S (b i) := fun i h => by
      rw [hstay i h, hsec]; exact h
    have hkeep : ∀ i ∉ movers, OnSEC S (b i) → OnSEC I (a i) := fun i hm h => by
      rw [hfix i hm, hsec] at h; exact h
    have hmmu : ∀ i ∈ movers, ∀ j ∈ movers, mu I (a i) = mu I (a j) := fun i hi j hj =>
      cj_selectC_mu I _ (by rw [← hM]; exact Finset.mem_image_of_mem a hi) _
        (by rw [← hM]; exact Finset.mem_image_of_mem a hj)
    have hai0 : ¬ OnSEC I (a i0) := fun h => hint0 (hext i0 h)
    have hb0 : b i0 ∈ intPts S := Finset.mem_filter.2 ⟨hbS i0, hint0⟩
    -- the class `selectC` is transported
    have hEn : (extPts I).Nonempty := cj_ext_nonempty hIn
    have hstI := cj_cls_image hI (strongClass I) (alphaSeq I) (fun j => alphaSeq I (a j))
      (fun x y => by unfold strongClass; exact Finset.mem_filter) (fun _ => rfl)
    have hstS := cj_cls_image hS (strongClass S) (alphaSeq S) (fun j => alphaSeq I (a j))
      (fun x y => by unfold strongClass; exact Finset.mem_filter) hα'
    have hanI := cj_cls_image hI (analogyClass I) (mu I) (fun j => mu I (a j))
      (fun x y => by unfold analogyClass; exact Finset.mem_filter) (fun _ => rfl)
    have hanS := cj_cls_image hS (analogyClass S) (mu S) (fun j => mu I (a j))
      (fun x y => by unfold analogyClass; exact Finset.mem_filter) hμ
    have himg_gen : ∀ κS κI : P → List ℝ, (∀ i, κS (b i) = κI (a i)) →
        S.image κS = I.image κI := by
      intro κS κI h
      ext l
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨a i, haI i, (h i).symm⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨b i, hbS i, h i⟩
    have hminEq : ∀ (s t : Finset (List ℝ)) (hs : s.Nonempty) (ht : t.Nonempty), s = t →
        s.min' hs = t.min' ht := by
      rintro s t hs ht rfl; rfl
    have hSn : S.Nonempty := ⟨b ⟨0, by omega⟩, hbS _⟩
    have hαmin : alphaMin S = alphaMin I := by
      unfold alphaMin
      rw [dif_pos hSn, dif_pos hIn]
      exact hminEq _ _ _ _ (himg_gen (alphaSeq S) (alphaSeq I) hα')
    have hβmin : betaMin S = betaMin I := by
      unfold betaMin
      rw [dif_pos hSn, dif_pos hIn]
      exact hminEq _ _ _ _ (himg_gen (betaSeq S) (betaSeq I) hβ)
    have hBi : IsBiangular S ↔ IsBiangular I := by
      unfold IsBiangular period
      rw [himg_gen (alphaSeq S) (alphaSeq I) hα']
    have hDB : IsDoubleBiangular S ↔ IsDoubleBiangular I := by
      unfold IsDoubleBiangular IsBiPeriodic IsPeriodic period numClasses
      rw [himg_gen (alphaSeq S) (alphaSeq I) hα', himg_gen (mu S) (mu I) hμ, hαmin, hβmin,
        hcardS, hcardI]
    have h1n : (if IsBiangular I then extClass (strongClass I) I else none) = none →
        (if IsBiangular S then extClass (strongClass S) S else none) = none := by
      intro h
      by_cases hb : IsBiangular I
      · rw [if_pos hb] at h
        rw [if_pos (hBi.2 hb)]
        exact cj_ext_none hI hS hai hbinj hext hEn _ hstI hstS h
      · rw [if_neg (fun h' => hb (hBi.1 h'))]
    have h1s : (if IsBiangular I then extClass (strongClass I) I else none) =
        some (movers.image a) →
        (if IsBiangular S then extClass (strongClass S) S else none) =
          some (movers.image b) := by
      intro h
      by_cases hb : IsBiangular I
      · rw [if_pos hb] at h
        rw [if_pos (hBi.2 hb)]
        exact cj_ext_some hI hS hai hbinj hext _ hstI hstS movers i0 hi0 hint0 hkeep h
      · rw [if_neg hb] at h; cases h
    have h2n : (if IsDoubleBiangular I then extClass (analogyClass I) I else none) = none →
        (if IsDoubleBiangular S then extClass (analogyClass S) S else none) = none := by
      intro h
      by_cases hb : IsDoubleBiangular I
      · rw [if_pos hb] at h
        rw [if_pos (hDB.2 hb)]
        exact cj_ext_none hI hS hai hbinj hext hEn _ hanI hanS h
      · rw [if_neg (fun h' => hb (hDB.1 h'))]
    have h2s : (if IsDoubleBiangular I then extClass (analogyClass I) I else none) =
        some (movers.image a) →
        (if IsDoubleBiangular S then extClass (analogyClass S) S else none) =
          some (movers.image b) := by
      intro h
      by_cases hb : IsDoubleBiangular I
      · rw [if_pos hb] at h
        rw [if_pos (hDB.2 hb)]
        exact cj_ext_some hI hS hai hbinj hext _ hanI hanS movers i0 hi0 hint0 hkeep h
      · rw [if_neg hb] at h; cases h
    have hpk : pickClass I (fun C => (∃ y ∈ C, ¬ OnSEC I y) ∧ ∀ z ∈ I,
          (∃ y ∈ analogyClass I z, ¬ OnSEC I y) → C.card ≤ (analogyClass I z).card) =
        movers.image a →
        pickClass S (fun C => (∃ y ∈ C, ¬ OnSEC S y) ∧ ∀ z ∈ S,
          (∃ y ∈ analogyClass S z, ¬ OnSEC S y) → C.card ≤ (analogyClass S z).card) =
        movers.image b := by
      have hcard : ∀ j, (analogyClass S (b j)).card = (analogyClass I (a j)).card := fun j => by
        rw [hanS, hanI, Finset.card_image_of_injective _ hbinj,
          Finset.card_image_of_injective _ hai]
      have hint : ∀ j, (∃ y ∈ analogyClass S (b j), ¬ OnSEC S y) ↔
          (∃ y ∈ analogyClass I (a j), ¬ OnSEC I y) := by
        intro j
        rw [hanS, hanI]
        constructor
        · rintro ⟨y, hy, hyo⟩
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
          exact ⟨a k, Finset.mem_image_of_mem a hk, fun h => hyo (hext k h)⟩
        · rintro ⟨y, hy, hyo⟩
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
          by_cases hkm : k ∈ movers
          · refine ⟨b i0, Finset.mem_image_of_mem b
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hint0⟩
            exact (hmmu i0 hi0 k hkm).trans (Finset.mem_filter.1 hk).2
          · exact ⟨b k, Finset.mem_image_of_mem b hk, fun h => hyo (hkeep k hkm h)⟩
      apply cj_pick hI hS hai hμ _ movers ⟨i0, hi0⟩
      intro i
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(hint i).1 h1, fun z hz hz' => ?_⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        rw [← hcard, ← hcard]
        exact h2 (b j) (hbS j) ((hint j).2 hz')
      · rintro ⟨h1, h2⟩
        refine ⟨(hint i).2 h1, fun z hz hz' => ?_⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        rw [hcard, hcard]
        exact h2 (a j) (haI j) ((hint j).1 hz')
    have hsel : selectC S = movers.image b := by
      unfold selectC at hM ⊢
      generalize (if IsBiangular I then extClass (strongClass I) I else none) = o1
        at hM h1n h1s
      generalize (if IsDoubleBiangular I then extClass (analogyClass I) I else none) = o2
        at hM h2n h2s
      generalize (if IsBiangular S then extClass (strongClass S) S else none) = o1'
        at h1n h1s ⊢
      generalize (if IsDoubleBiangular S then extClass (analogyClass S) S else none) = o2'
        at h2n h2s ⊢
      rcases o1 with _ | C
      · rcases o2 with _ | C
        · rw [h1n rfl, h2n rfl]
          exact hpk hM.symm
        · have hC : C = movers.image a := hM.symm
          subst hC
          rw [h1n rfl, h2s rfl]
      · have hC : C = movers.image a := hM.symm
        subst hC
        rw [h1s rfl]
    -- the Waiting branch is not taken with walkers holding the internal points
    have hnotW : IsValid S ∧ IsWaiting S → ¬ intPts S ⊆ W S := by
      rintro ⟨hVS, hWS⟩ hsub
      rcases hcase2 with ⟨hV, hWt, hnsub⟩ | ⟨-, hnWt⟩
      · have hb0W := hsub hb0
        rw [hR.walker_foot S hcardS hVS hWS, hFS] at hb0W
        have ha0W : a i0 ∈ W I := by
          rw [hR.walker_foot I hcardI hV hWt]
          refine Finset.mem_filter.2 ⟨haI i0, ?_⟩
          rw [← hfoot_eq]
          exact (Finset.mem_filter.1 hb0W).2
        obtain ⟨x, hxint, hxW⟩ := Finset.not_subset.1 hnsub
        apply hxW
        have hxI := (Finset.mem_filter.1 hxint).1
        exact (hWF hV hWt (a i0) ha0W x hxI).2
          (hWt.2 x hxint (a i0) (Finset.mem_filter.2 ⟨haI i0, hai0⟩))
      · apply hnWt
        refine ⟨hnoI, ?_⟩
        have hall : ∀ x ∈ intPts I, mu I x = mu I (a i0) := by
          intro x hx
          obtain ⟨hxI, hxo⟩ := Finset.mem_filter.1 hx
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxI
          by_cases hj : j ∈ movers
          · exact hmmu j hj i0 hi0
          · rw [← hμ, ← hμ]
            exact hWS.2 _ (Finset.mem_filter.2 ⟨hbS j, fun h => hxo (hkeep j hj h)⟩) _ hb0
        intro x hx y hy
        rw [hall x hx, hall y hy]
    by_cases hVW : IsValid S ∧ IsWaiting S
    · rw [if_pos hVW, if_neg (hnotW hVW), hsel]
    · rw [if_neg hVW, hsel]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
