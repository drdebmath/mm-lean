module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupCjClsImage
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CjExtSomeCommon

@[expose] public section

/-!
# Uniform circle formation in ASYNC: radial geometry of Move All to SEC

Source: [Flocchini2017Uniform], procedure Move All to SEC and Lemma 5.3.3, pp. 35, 58–59.

An Invalid configuration with nobody strictly inside `SED/3` (and not Regular, Pre-regular or
Central) runs Move All to SEC: `selectC` contains an internal point. While the selected class moves
outward along its rays, the points of `SEC` stay put, so `SED` is kept (`coRadial_sed_of_ext`), the
footprints and anti-footprints are kept, and the clockwise angle sequences are kept
(`igm_radial_alphaSeq`, the argument of `walkers_radial_mu`). Hence the classes, the period and
Double-biangularity are transported and `selectC` tracks the same robots while a selected mover is
short of `SEC` (`igm_selectC_transport`, the outward case of `cautious_radial_job`, with its own
`extClass`/`pickClass` lemmas to keep the import closure small (the shared `cls_image`
helper lives in `Shared/DupCjClsImage`). The successor is not Valid: an
open-annulus point excludes Ready, and Waiting would make the internal points of the entry set one
analogy class (the moved ones belong to `selectC`, the others are unchanged), so the entry set
would be Waiting, hence Valid. When every mover reaches `SEC` the internal points of the successor
are the unmoved internal points, strictly fewer.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.3, choice of class | `invalid_outward_entry` | PROVED |
| Lemma 5.3.3, preserved disk, rays, and choice | `invalid_outward_geometry` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-! ## Angle sequences along positive rays (argument of `walkers_radial_mu`) -/

/-- Moving points along positive rays from a common center keeps the clockwise angle sequences. Hypotheses: `S` and `T` have the same center, `T` is not co-radial, `S` has at least two points, `g` maps `S` onto `T` injectively, and each `g x - center S` is a positive multiple of `x - center S`. Result: for every `x ∈ S`, `alphaSeq T (g x) = alphaSeq S x`. The proof shows that the polar arguments, the clockwise order, the clockwise successor and the angles at the center are all preserved. -/
theorem igm_radial_alphaSeq {S T : Finset P} {g : P → P}
    (hc : center T = center S) (hT : ¬ IsCoRadial T)
    (h2 : 2 ≤ S.card) (himg : S.image g = T) (hinj : Set.InjOn g (S : Set P))
    (hray : ∀ x ∈ S, ∃ t : ℝ, 0 < t ∧ g x - center S = t • (x - center S)) :
    ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x := by
  have hcard : T.card = S.card := by
    rw [← himg]; exact Finset.card_image_of_injOn hinj
  have hgS : ∀ x ∈ S, g x ∈ T := fun x hx => by
    rw [← himg]; exact Finset.mem_image_of_mem _ hx
  have harg : ∀ x ∈ S, argAt (center S) (g x) = argAt (center S) x := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hray x hx
    have hz : (⟨(g x - center S).ofLp 0, (g x - center S).ofLp 1⟩ : ℂ) =
        (t : ℂ) * ⟨(x - center S).ofLp 0, (x - center S).ofLp 1⟩ := by
      rw [hxt]; apply Complex.ext <;> simp
    unfold argAt
    rw [hz, Complex.arg_real_mul _ ht]
  have hcwg : ∀ a ∈ S, ∀ b ∈ S, cw (center S) (g a) (g b) = cw (center S) a b := by
    intro a ha b hb
    unfold cw
    rw [harg a ha, harg b hb]
  have hnext : ∀ y ∈ S, cwNext T (g y) = g (cwNext S y) := by
    intro y hy
    have he : (S.erase y).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hy]; omega)
    obtain ⟨hm, hmin⟩ := wat_next_spec he
    have hmS := Finset.mem_of_mem_erase hm
    have hmy := Finset.ne_of_mem_erase hm
    apply wat_next_eq hT
    · exact Finset.mem_erase.2 ⟨fun h => hmy (hinj hmS hy h), hgS _ hmS⟩
    · intro z' hz'
      obtain ⟨hz'ne, hz'T⟩ := Finset.mem_erase.1 hz'
      rw [← himg] at hz'T
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'T
      have hzy : z ≠ y := fun h => hz'ne (by rw [h])
      rw [hc, hcwg y hy _ hmS, hcwg y hy z hz]
      exact hmin z (Finset.mem_erase.2 ⟨hzy, hz⟩)
  have htheta : ∀ a ∈ S, ∀ b ∈ S, theta T (g a) (g b) = theta S a b := by
    intro a ha b hb
    obtain ⟨s, hs, has⟩ := hray a ha
    obtain ⟨t, ht, hbt⟩ := hray b hb
    unfold theta EuclideanGeometry.angle
    rw [hc]
    simp only [vsub_eq_sub]
    rw [has, hbt, InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht]
  intro x hx
  have hseq : ∀ k, cwSeq T (g x) k = g (cwSeq S x k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [wat_seq_succ, wat_seq_succ, ih, hnext _ (wat_seq_mem hx k)]
  have halpha : alphaSeq T (g x) = alphaSeq S x := by
    apply List.ext_getElem
    · simp [alphaSeq, hcard]
    · intro i h1 h2
      simp only [alphaSeq, List.getElem_ofFn]
      rw [hseq, hseq, htheta _ (wat_seq_mem hx _) _ (wat_seq_mem hx _)]
  exact halpha

/-! ## Class selection lemmas (copied from `AsyncCircleCautiousJob`) -/

open Classical in
theorem igm_extClass_eq_none_iff (cls : P → Finset P) (S : Finset P) :
    extClass cls S = none ↔
      ¬ ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y := extClass_eq_none_iff_shared cls S

open Classical in
theorem igm_extClass_spec {cls : P → Finset P} {S C : Finset P} (h : extClass cls S = some C) :
    (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y := extClass_spec_shared h

open Classical in
theorem igm_extClass_eq_some {cls : P → Finset P} {S C : Finset P}
    (hC : (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y)
    (huniq : ∀ C', ((∃ e ∈ extPts S, C' = cls e) ∧ extPts S ⊆ C' ∧ ∃ y ∈ C', ¬ OnSEC S y) →
      C' = C) :
    extClass cls S = some C := extClass_eq_some_shared hC huniq

open Classical in
/-- A class given by a key, on an indexed set, is the image of the index class. -/
theorem igm_cls_image {n : ℕ} {S : Finset P} {b : Fin n → P} (hS : S = Finset.univ.image b)
    (cls : P → Finset P) (κS : P → List ℝ) (κ : Fin n → List ℝ)
    (hcls : ∀ x y, y ∈ cls x ↔ y ∈ S ∧ κS y = κS x) (h : ∀ i, κS (b i) = κ i) (i : Fin n) :
    cls (b i) = (Finset.univ.filter fun j => κ j = κ i).image b :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.cls_image_shared hS cls κS κ hcls h i

open Classical in
theorem igm_ext_none {n : ℕ} {I S : Finset P} {a b : Fin n → P} (hI : I = Finset.univ.image a)
    (hS : S = Finset.univ.image b) (hai : Function.Injective a) (hbi : Function.Injective b)
    (hext : ∀ i, OnSEC I (a i) → OnSEC S (b i)) (hEn : (extPts I).Nonempty)
    {clsI clsS : P → Finset P} (κ : Fin n → List ℝ)
    (hcI : ∀ i, clsI (a i) = (Finset.univ.filter fun j => κ j = κ i).image a)
    (hcS : ∀ i, clsS (b i) = (Finset.univ.filter fun j => κ j = κ i).image b)
    (h : extClass clsI I = none) : extClass clsS S = none := ext_none_shared hI hS hai hbi hext hEn _ hcI hcS h

open Classical in
theorem igm_ext_some {n : ℕ} {I S : Finset P} {a b : Fin n → P} (hI : I = Finset.univ.image a)
    (hS : S = Finset.univ.image b) (hai : Function.Injective a) (hbi : Function.Injective b)
    (hext : ∀ i, OnSEC I (a i) → OnSEC S (b i))
    {clsI clsS : P → Finset P} (κ : Fin n → List ℝ)
    (hcI : ∀ i, clsI (a i) = (Finset.univ.filter fun j => κ j = κ i).image a)
    (hcS : ∀ i, clsS (b i) = (Finset.univ.filter fun j => κ j = κ i).image b)
    (M : Finset (Fin n)) (i0 : Fin n) (hi0 : i0 ∈ M) (hint0 : ¬ OnSEC S (b i0))
    (hkeep : ∀ i ∉ M, OnSEC S (b i) → OnSEC I (a i))
    (h : extClass clsI I = some (M.image a)) : extClass clsS S = some (M.image b) := ext_some_shared hI hS hai hbi hext _ hcI hcS M i0 hi0 hint0 hkeep h

open Classical in
theorem igm_pick {n : ℕ} {I S : Finset P} {a b : Fin n → P} (hI : I = Finset.univ.image a)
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
    rw [dite_eq_left hIn, key _ _ _ (hTn.image _) hmI] at h
    rw [dite_eq_left hSn, key _ _ _ (hTn.image _) hmS]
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
    rw [dite_eq_right hIn] at h
    obtain ⟨j, hj⟩ := hM
    have : a j ∈ M.image a := Finset.mem_image_of_mem a hj
    rw [← h] at this
    simp at this

open Classical in
/-- The class of Move All to SEC lies in one analogy class. -/
theorem igm_selectC_mu (S : Finset P) : ∀ x ∈ selectC S, ∀ y ∈ selectC S, mu S x = mu S y := by
  have hst : ∀ C, (if IsBiangular S then extClass (strongClass S) S else none) = some C →
      ∀ x ∈ C, ∀ y ∈ C, mu S x = mu S y := by
    intro C h x hx y hy
    by_cases hb : IsBiangular S
    · rw [ite_eq_left hb] at h
      obtain ⟨⟨e, -, rfl⟩, -, -⟩ := igm_extClass_spec h
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      unfold mu betaSeq
      rw [hx', hy']
    · rw [ite_eq_right hb] at h; cases h
  have han : ∀ C, (if IsDoubleBiangular S then extClass (analogyClass S) S else none) = some C →
      ∀ x ∈ C, ∀ y ∈ C, mu S x = mu S y := by
    intro C h x hx y hy
    by_cases hb : IsDoubleBiangular S
    · rw [ite_eq_left hb] at h
      obtain ⟨⟨e, -, rfl⟩, -, -⟩ := igm_extClass_spec h
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
    · rw [ite_eq_right hb] at h; cases h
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

/-- A nonempty set with positive radius has a point on `SEC`. -/
theorem igm_ext_nonempty {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S) :
    (extPts S).Nonempty := by
  by_contra hE
  obtain ⟨x, hx⟩ := hS
  have hsub : extPts S ⊆ {x} := fun y hy => absurd ⟨y, hy⟩ hE
  obtain ⟨-, hr1⟩ := coRadial_sed_of_ext ⟨x, hx⟩ (Finset.singleton_nonempty x)
    (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact (isSED_center ⟨x, hx⟩).1 x hx) hsub
  have h0 : IsSED {x} x 0 :=
    ⟨fun y hy => by rw [Finset.mem_singleton.1 hy, dist_self],
     fun c' ρ' h => le_trans dist_nonneg (h x (Finset.mem_singleton_self x))⟩
  have := (isSED_unique (isSED_center (Finset.singleton_nonempty x)) h0).2
  linarith

/-- `Finset.mem_filter` for any decidability instance. -/
theorem igm_mem_filter {s : Finset P} {p : P → Prop} {inst : DecidablePred p} {x : P} :
    x ∈ @Finset.filter _ p inst s ↔ x ∈ s ∧ p x := Finset.mem_filter

open Classical in
/-- With an internal point, the class of Move All to SEC contains an internal point. -/
theorem igm_selectC_int (S : Finset P) (hS : ∃ y ∈ S, ¬ OnSEC S y) :
    ∃ y ∈ selectC S, ¬ OnSEC S y := by
  have h1 : ∀ C, (if IsBiangular S then extClass (strongClass S) S else none) = some C →
      ∃ y ∈ C, ¬ OnSEC S y := by
    intro C h
    by_cases hb : IsBiangular S
    · rw [ite_eq_left hb] at h
      exact (igm_extClass_spec h).2.2
    · rw [ite_eq_right hb] at h; cases h
  have h2 : ∀ C, (if IsDoubleBiangular S then extClass (analogyClass S) S else none) = some C →
      ∃ y ∈ C, ¬ OnSEC S y := by
    intro C h
    by_cases hb : IsDoubleBiangular S
    · rw [ite_eq_left hb] at h
      exact (igm_extClass_spec h).2.2
    · rw [ite_eq_right hb] at h; cases h
  have hpk : ∃ y ∈ pickClass S (fun C => (∃ y ∈ C, ¬ OnSEC S y) ∧ ∀ z ∈ S,
      (∃ y ∈ analogyClass S z, ¬ OnSEC S y) → C.card ≤ (analogyClass S z).card),
      ¬ OnSEC S y := by
    obtain ⟨y, hy, hyo⟩ := hS
    set T := S.filter fun z => ∃ y ∈ analogyClass S z, ¬ OnSEC S y with hT
    have hTn : T.Nonempty :=
      ⟨y, Finset.mem_filter.2 ⟨hy, y, Finset.mem_filter.2 ⟨hy, rfl⟩, hyo⟩⟩
    obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image T (fun z => (analogyClass S z).card) hTn
    obtain ⟨hx0S, hx0i⟩ := Finset.mem_filter.1 hx0
    unfold pickClass
    dsimp only
    split_ifs with hne'
    swap
    · refine absurd ⟨x0, ?_⟩ hne'
      rw [igm_mem_filter]
      exact ⟨hx0S, hx0i, fun z hz hzi => hmin z (Finset.mem_filter.2 ⟨hz, hzi⟩)⟩
    obtain ⟨x1, hx1, hx1m⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hne'.image (mu S)))
    rw [igm_mem_filter] at hx1
    obtain ⟨-, ⟨w, hw, hwo⟩, -⟩ := hx1
    rw [analogyClass, igm_mem_filter] at hw
    refine ⟨w, ?_, hwo⟩
    rw [igm_mem_filter]
    exact ⟨hw.1, by rw [hw.2, hx1m]⟩
  unfold selectC
  generalize (if IsBiangular S then extClass (strongClass S) S else none) = o1 at h1 ⊢
  generalize (if IsDoubleBiangular S then extClass (analogyClass S) S else none) = o2 at h2 ⊢
  rcases o1 with _ | C
  · rcases o2 with _ | C
    · exact hpk
    · exact h2 C rfl
  · exact h1 C rfl

/-- The branch of Move All to SEC. -/
theorem igm_job_all {W : WalkerRule} {Fs : FinishRule} {S : Finset P} (hReg : ¬ IsRegular S)
    (hPR : ¬ IsPreRegular S) (hCen : ¬ IsCentral S) (hHD : ¬ IsHalfDisk S)
    (hCR : ¬ IsCoRadial S) (hV : ¬ IsValid S) (hno : ¬ ∃ x ∈ S, InInt3 S x) :
    cautiousJob W Fs S = some (true, selectC S) := by
  unfold cautiousJob
  simp only [hReg, hPR, hCen, hHD, hCR, hV, hno, false_and, ↓reduceIte]

/-- A Regular, Pre-regular or Central set gets no job: if `S` satisfies one of `IsRegular`, `IsPreRegular` or `IsCentral`, then `cautiousJob W Fs S = none`, for any walker rule `W` and finish rule `Fs`. -/
theorem igm_job_none {W : WalkerRule} {Fs : FinishRule} {S : Finset P}
    (h : IsRegular S ∨ IsPreRegular S ∨ IsCentral S) : cautiousJob W Fs S = none := by
  unfold cautiousJob
  rcases h with h | h | h <;> simp [h]

/-- The class `selectC` is transported along the rays (outward case of `cautious_radial_job`). -/
theorem igm_selectC_transport {n : ℕ} {I S : Finset P} {a b : Fin n → P}
    (hI : I = Finset.univ.image a) (hS : S = Finset.univ.image b)
    (hai : Function.Injective a) (hbinj : Function.Injective b)
    (hcardI : I.card = n) (hcardS : S.card = n)
    (hα' : ∀ i, alphaSeq S (b i) = alphaSeq I (a i))
    (hext : ∀ i, OnSEC I (a i) → OnSEC S (b i)) (hEn : (extPts I).Nonempty)
    (movers : Finset (Fin n)) (i0 : Fin n) (hi0 : i0 ∈ movers) (hint0 : ¬ OnSEC S (b i0))
    (hkeep : ∀ i ∉ movers, OnSEC S (b i) → OnSEC I (a i))
    (hM : movers.image a = selectC I) : selectC S = movers.image b := by
  classical
  have hI' := hI
  have hS' := hS
  subst hI' hS'
  set I := Finset.univ.image a with hI0
  set S := Finset.univ.image b with hS0
  have haI : ∀ i, a i ∈ I := fun i => by rw [hI]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hbS : ∀ i, b i ∈ S := fun i => by rw [hS]; exact Finset.mem_image_of_mem b (Finset.mem_univ i)
  have hIn : I.Nonempty := ⟨a i0, haI i0⟩
  have hSn : S.Nonempty := ⟨b i0, hbS i0⟩
  have hμ : ∀ i, mu S (b i) = mu I (a i) := fun i => by
    unfold mu betaSeq; rw [hα' i]
  have hβ : ∀ i, betaSeq S (b i) = betaSeq I (a i) := fun i => by
    unfold betaSeq; rw [hα' i]
  have hmmu : ∀ i ∈ movers, ∀ j ∈ movers, mu I (a i) = mu I (a j) := fun i hi j hj =>
    igm_selectC_mu I _ (by rw [← hM]; exact Finset.mem_image_of_mem a hi) _
      (by rw [← hM]; exact Finset.mem_image_of_mem a hj)
  have hstI := igm_cls_image hI (strongClass I) (alphaSeq I) (fun j => alphaSeq I (a j))
    (fun x y => by unfold strongClass; exact Finset.mem_filter) (fun _ => rfl)
  have hstS := igm_cls_image hS (strongClass S) (alphaSeq S) (fun j => alphaSeq I (a j))
    (fun x y => by unfold strongClass; exact Finset.mem_filter) hα'
  have hanI := igm_cls_image hI (analogyClass I) (mu I) (fun j => mu I (a j))
    (fun x y => by unfold analogyClass; exact Finset.mem_filter) (fun _ => rfl)
  have hanS := igm_cls_image hS (analogyClass S) (mu S) (fun j => mu I (a j))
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
  have hαmin : alphaMin S = alphaMin I := by
    unfold alphaMin
    rw [dite_eq_left hSn, dite_eq_left hIn]
    exact hminEq _ _ _ _ (himg_gen (alphaSeq S) (alphaSeq I) hα')
  have hβmin : betaMin S = betaMin I := by
    unfold betaMin
    rw [dite_eq_left hSn, dite_eq_left hIn]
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
    · rw [ite_eq_left hb] at h
      rw [ite_eq_left (hBi.2 hb)]
      exact igm_ext_none hI hS hai hbinj hext hEn _ hstI hstS h
    · rw [ite_eq_right (fun h' => hb (hBi.1 h'))]
  have h1s : (if IsBiangular I then extClass (strongClass I) I else none) =
      some (movers.image a) →
      (if IsBiangular S then extClass (strongClass S) S else none) =
        some (movers.image b) := by
    intro h
    by_cases hb : IsBiangular I
    · rw [ite_eq_left hb] at h
      rw [ite_eq_left (hBi.2 hb)]
      exact igm_ext_some hI hS hai hbinj hext _ hstI hstS movers i0 hi0 hint0 hkeep h
    · rw [ite_eq_right hb] at h; cases h
  have h2n : (if IsDoubleBiangular I then extClass (analogyClass I) I else none) = none →
      (if IsDoubleBiangular S then extClass (analogyClass S) S else none) = none := by
    intro h
    by_cases hb : IsDoubleBiangular I
    · rw [ite_eq_left hb] at h
      rw [ite_eq_left (hDB.2 hb)]
      exact igm_ext_none hI hS hai hbinj hext hEn _ hanI hanS h
    · rw [ite_eq_right (fun h' => hb (hDB.1 h'))]
  have h2s : (if IsDoubleBiangular I then extClass (analogyClass I) I else none) =
      some (movers.image a) →
      (if IsDoubleBiangular S then extClass (analogyClass S) S else none) =
        some (movers.image b) := by
    intro h
    by_cases hb : IsDoubleBiangular I
    · rw [ite_eq_left hb] at h
      rw [ite_eq_left (hDB.2 hb)]
      exact igm_ext_some hI hS hai hbinj hext _ hanI hanS movers i0 hi0 hint0 hkeep h
    · rw [ite_eq_right hb] at h; cases h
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
    apply igm_pick hI hS hai hμ _ movers ⟨i0, hi0⟩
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
  exact hsel

/-! ## The two statements -/

/-- An Invalid set with nobody strictly inside SED/3 selects an outward class with an
internal mover. -/
theorem invalid_outward_entry {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    (a : Fin n → P) :
    let I := Finset.univ.image a
    IsInvalid I → ¬ IsRegular I → ¬ IsPreRegular I → ¬ IsCentral I →
      (¬ ∃ x ∈ I, InInt3 I x) →
      ∃ movers : Finset (Fin n), cautiousJob W Fs I = some (true, movers.image a) ∧
        ∃ i ∈ movers, ¬ OnSEC I (a i) := by
  classical
  dsimp only
  intro hInv hReg hPR hCen hno
  set I := Finset.univ.image a with hI
  have hjob := igm_job_all (W := W) (Fs := Fs) hReg hPR hCen hInv.2.2.1 hInv.2.1 hInv.2.2.2 hno
  have hsub := selectC_subset I
  have himg : (Finset.univ.filter fun i => a i ∈ selectC I).image a = selectC I := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hi).2
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hsub hx)
      exact Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
  -- some point is internal: otherwise `I` is Waiting, hence Valid
  have hintI : ∃ y ∈ I, ¬ OnSEC I y := by
    by_contra hall
    push Not at hall
    apply hInv.2.2.2
    refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, Or.inr ⟨fun x hx h3 => hno ⟨x, hx, h3⟩, ?_⟩⟩
    intro x hx
    exact absurd (hall x (Finset.mem_filter.1 hx).1) (Finset.mem_filter.1 hx).2
  obtain ⟨y, hy, hyo⟩ := igm_selectC_int I hintI
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hsub hy)
  exact ⟨_, by rw [himg]; exact hjob, i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, hyo⟩

/-- The disk and rays stay fixed on the radial tracks. With a mover still short of SEC, the
outward job persists if the configuration is unchanged or has an open-annulus point,
unless it is Pre-regular. If all movers arrive, there are fewer internal points. -/
theorem invalid_outward_geometry {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    (a b : Fin n → P) (hai : Function.Injective a) (hbi : Function.Injective b)
    (movers : Finset (Fin n)) :
    let I := Finset.univ.image a
    let S := Finset.univ.image b
    IsInvalid I → (¬ ∃ x ∈ I, InInt3 I x) →
      cautiousJob W Fs I = some (true, movers.image a) →
      (∃ i ∈ movers, ¬ OnSEC I (a i)) →
      (∀ i, b i ∈ segment ℝ (a i) (if i ∈ movers then foot I (a i) else a i)) →
      (center S = center I ∧ radius S = radius I ∧
        (∀ i ∈ movers, foot S (b i) = foot I (a i) ∧ antiFoot S (b i) = antiFoot I (a i)) ∧
        (∀ i ∉ movers, b i = a i) ∧ ¬ IsCentral S) ∧
      ((∀ i ∈ movers, b i = foot I (a i)) →
        IsRegular S ∨ IsPreRegular S ∨ IsValid S ∨
          (IsInvalid S ∧ (¬ ∃ x ∈ S, InInt3 S x) ∧ (intPts S).card < (intPts I).card)) ∧
      (¬ IsPreRegular S →
        (b = a ∨ ∃ i, radius I / 3 < dist (b i) (center I) ∧
          dist (b i) (center I) < radius I) →
        ¬ (∀ i ∈ movers, b i = foot I (a i)) →
        cautiousJob W Fs S = some (true, movers.image b)) := by
  classical
  dsimp only
  intro hInv hno hjob hunf hseg
  set I := Finset.univ.image a with hI
  set S := Finset.univ.image b with hS
  have haI : ∀ i, a i ∈ I := fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hbS : ∀ i, b i ∈ S := fun i => Finset.mem_image_of_mem b (Finset.mem_univ i)
  have hcardI : I.card = n := by
    rw [hI, Finset.card_image_of_injective _ hai, Finset.card_univ, Fintype.card_fin]
  have hcardS : S.card = n := by
    rw [hS, Finset.card_image_of_injective _ hbi, Finset.card_univ, Fintype.card_fin]
  have hn5 : 5 ≤ n := hcardI ▸ hInv.1
  have hIn : I.Nonempty := ⟨a ⟨0, by omega⟩, haI _⟩
  have hSn : S.Nonempty := ⟨b ⟨0, by omega⟩, hbS _⟩
  have hr : 0 < radius I :=
    radius_pos (haI ⟨0, by omega⟩) (haI ⟨1, by omega⟩) (fun h => by
      have := hai h
      simp at this)
  have hRegI : ¬ IsRegular I := fun h => by
    rw [igm_job_none (Or.inl h)] at hjob; cases hjob
  have hPRI : ¬ IsPreRegular I := fun h => by
    rw [igm_job_none (Or.inr (Or.inl h))] at hjob; cases hjob
  have hCenI : ¬ IsCentral I := fun h => by
    rw [igm_job_none (Or.inr (Or.inr h))] at hjob; cases hjob
  have hsel : selectC I = movers.image a := by
    rw [igm_job_all hRegI hPRI hCenI hInv.2.2.1 hInv.2.1 hInv.2.2.2 hno] at hjob
    exact (Prod.mk.inj (Option.some.inj hjob)).2
  have hd0 : ∀ i, 0 < dist (a i) (center I) := fun i =>
    dist_pos.2 (fun h => hCenI (by unfold IsCentral; rw [← h]; exact haI i))
  have hdR : ∀ i, dist (a i) (center I) ≤ radius I := fun i =>
    (isSED_center hIn).1 _ (haI i)
  have hd3 : ∀ i, radius I / 3 ≤ dist (a i) (center I) := fun i =>
    not_lt.1 (fun h => hno ⟨a i, haI i, h⟩)
  have hfix : ∀ i ∉ movers, b i = a i := by
    intro i hm
    have h := hseg i
    rw [ite_eq_right hm, segment_same] at h
    exact h
  have hray : ∀ i, ∃ s : ℝ, 1 ≤ s ∧ s * dist (a i) (center I) ≤ radius I ∧
      b i - center I = s • (a i - center I) := by
    intro i
    by_cases hm : i ∈ movers
    · have h := hseg i
      rw [ite_eq_left hm] at h
      obtain ⟨p, q, hp, hq, hpq, hb⟩ := h
      have hk : 1 ≤ radius I / dist (a i) (center I) := by
        rw [le_div_iff₀ (hd0 i)]; linarith [hdR i]
      refine ⟨p + q * (radius I / dist (a i) (center I)), by nlinarith, ?_, ?_⟩
      · rw [add_mul, mul_assoc, div_mul_cancel₀ _ (hd0 i).ne']
        nlinarith [hdR i]
      · rw [← hb]
        unfold foot
        obtain rfl : p = 1 - q := by linarith
        module
    · exact ⟨1, le_rfl, by rw [one_mul]; exact hdR i, by rw [hfix i hm, one_smul]⟩
  choose s hs1 hsR hsb using hray
  have hspos : ∀ i, 0 < s i := fun i => by linarith [hs1 i]
  have hdb : ∀ i, dist (b i) (center I) = s i * dist (a i) (center I) := by
    intro i
    rw [dist_eq_norm, hsb i, norm_smul, Real.norm_eq_abs, abs_of_pos (hspos i), ← dist_eq_norm]
  have hstay : ∀ i, OnSEC I (a i) → b i = a i := by
    intro i h
    have h' : dist (a i) (center I) = radius I := h
    have hs : s i = 1 := by
      have h1 := hsR i
      rw [h'] at h1
      have : s i ≤ 1 := le_of_mul_le_mul_right (by linarith : s i * radius I ≤ 1 * radius I) hr
      linarith [hs1 i]
    have := hsb i
    rw [hs, one_smul] at this
    exact sub_left_inj.1 this
  have hcov : ∀ x ∈ S, dist x (center I) ≤ radius I := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hdb]; exact hsR i
  have hextI : extPts I ⊆ S := by
    intro x hx
    obtain ⟨hxI, hxo⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxI
    rw [← hstay i hxo]; exact hbS i
  obtain ⟨hcS, hrS⟩ := coRadial_sed_of_ext hIn hSn hcov hextI
  have hsecS : ∀ x, OnSEC S x ↔ OnSEC I x := by
    intro x; unfold OnSEC; rw [hcS, hrS]
  have hfootS : ∀ i, foot S (b i) = foot I (a i) := by
    intro i
    have h1 := (hspos i).ne'
    have h2 := (hd0 i).ne'
    unfold foot
    rw [hcS, hrS, hdb, hsb, smul_smul]
    congr 2
    field_simp
  have hantiS : ∀ i, antiFoot S (b i) = antiFoot I (a i) := by
    intro i
    have h1 := (hspos i).ne'
    have h2 := (hd0 i).ne'
    unfold antiFoot
    rw [hcS, hrS, hdb, hsb, smul_smul]
    congr 2
    field_simp
  have hCenS : ¬ IsCentral S := by
    intro h
    unfold IsCentral at h
    rw [hcS] at h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    have := hdb i
    rw [hi, dist_self] at this
    exact absurd this (ne_of_lt (mul_pos (hspos i) (hd0 i)))
  have hCRS : ¬ IsCoRadial S := by
    rintro ⟨x, hx, y, hy, hxy, hsr⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    apply hInv.2.1
    refine ⟨a i, haI i, a j, haI j, fun h => hxy (by rw [hai h]), ?_⟩
    rw [hcS, hsb, hsb] at hsr
    have e1 : a i - center I = (s i)⁻¹ • (s i • (a i - center I)) := by
      rw [smul_smul, inv_mul_cancel₀ (hspos i).ne', one_smul]
    have e2 : a j - center I = (s j)⁻¹ • (s j • (a j - center I)) := by
      rw [smul_smul, inv_mul_cancel₀ (hspos j).ne', one_smul]
    have := (hsr.pos_smul_left (inv_pos.2 (hspos i))).pos_smul_right (inv_pos.2 (hspos j))
    rw [← e1, ← e2] at this
    exact this
  have hHDS : ¬ IsHalfDisk S := by
    rintro ⟨v, hv0, hv⟩
    apply hInv.2.2.1
    refine ⟨v, hv0, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have h := hv (b i) (hbS i)
    rw [hcS, hsb, ucf_cross_smul_right] at h
    nlinarith [hspos i]
  have hno3S : ¬ ∃ x ∈ S, InInt3 S x := by
    rintro ⟨x, hx, h3⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have h3' : dist (b i) (center S) < radius S / 3 := h3
    rw [hcS, hrS, hdb] at h3'
    nlinarith [hs1 i, hd3 i, hd0 i]
  have hfootOn : ∀ i, OnSEC S (foot I (a i)) := by
    intro i
    rw [hsecS]
    unfold OnSEC foot
    exact pc_radial_dist (hd0 i) hr.le
  refine ⟨⟨hcS, hrS, fun i _ => ⟨hfootS i, hantiS i⟩, hfix, hCenS⟩, ?_, ?_⟩
  · intro hall
    right; right
    by_cases hVS : IsValid S
    · left; exact hVS
    · right
      refine ⟨⟨hcardS ▸ hn5, hCRS, hHDS, hVS⟩, hno3S, ?_⟩
      obtain ⟨i0, hi0, hint0⟩ := hunf
      have hsubS : intPts S ⊆
          (Finset.univ.filter fun i => ¬ OnSEC I (a i) ∧ i ∉ movers).image b := by
        intro x hx
        obtain ⟨hxS, hxo⟩ := Finset.mem_filter.1 hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxS
        refine Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)
        · intro h; exact hxo (by rw [hstay i h, hsecS]; exact h)
        · intro hm; exact hxo (by rw [hall i hm]; exact hfootOn i)
      have hI' : intPts I = (Finset.univ.filter fun i => ¬ OnSEC I (a i)).image a := by
        ext x
        constructor
        · intro hx
          obtain ⟨hxI, hxo⟩ := Finset.mem_filter.1 hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxI
          exact Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxo⟩)
        · intro hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_filter.2 ⟨haI i, (Finset.mem_filter.1 hi).2⟩
      calc (intPts S).card
          ≤ ((Finset.univ.filter fun i => ¬ OnSEC I (a i) ∧ i ∉ movers).image b).card :=
            Finset.card_le_card hsubS
        _ ≤ (Finset.univ.filter fun i => ¬ OnSEC I (a i) ∧ i ∉ movers).card :=
            Finset.card_image_le
        _ < (Finset.univ.filter fun i => ¬ OnSEC I (a i)).card := by
            apply Finset.card_lt_card
            refine (Finset.ssubset_iff_of_subset (fun i hi => ?_)).2 ⟨i0, ?_, ?_⟩
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hint0⟩
            · intro h; exact (Finset.mem_filter.1 h).2.2 hi0
        _ = (intPts I).card := by rw [hI', Finset.card_image_of_injective _ hai]
  · intro hPRS hba hnall
    rcases hba with hba | ⟨k, hk1, hk2⟩
    · have hSI : S = I := by rw [hS, hI, hba]
      rw [hSI, hba]
      exact hjob
    push Not at hnall
    obtain ⟨i0, hi0, hne0⟩ := hnall
    have hint0 : ¬ OnSEC S (b i0) := by
      intro h
      apply hne0
      have h' : dist (b i0) (center I) = radius I := by
        have h'' : dist (b i0) (center S) = radius S := h
        rw [hcS, hrS] at h''; exact h''
      rw [hdb] at h'
      have hs : s i0 = radius I / dist (a i0) (center I) := by
        rw [← h', mul_div_cancel_right₀ _ (hd0 i0).ne']
      have := hsb i0
      unfold foot
      rw [← hs, ← this]
      abel
    have hnR : ¬ IsReady S := by
      rintro ⟨hR, -⟩
      rcases hR (b k) (hbS k) with h | h
      · have h' : dist (b k) (center S) = radius S := h
        rw [hcS, hrS] at h'; linarith
      · have h' : dist (b k) (center S) ≤ radius S / 3 := h
        rw [hcS, hrS] at h'; linarith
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
      rw [hbi hxy]
    have hα := igm_radial_alphaSeq hcS hCRS (by rw [hcardI]; omega) himg hinj (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨s i, hspos i, by rw [hfa]; exact hsb i⟩)
    have hα' : ∀ i, alphaSeq S (b i) = alphaSeq I (a i) := fun i => by
      rw [← hfa]; exact hα _ (haI i)
    have hμ : ∀ i, mu S (b i) = mu I (a i) := fun i => by
      unfold mu betaSeq; rw [hα' i]
    have hmmu : ∀ i ∈ movers, ∀ j ∈ movers, mu I (a i) = mu I (a j) := fun i hi j hj =>
      igm_selectC_mu I _ (by rw [hsel]; exact Finset.mem_image_of_mem a hi) _
        (by rw [hsel]; exact Finset.mem_image_of_mem a hj)
    have hnWS : ¬ IsWaiting S := by
      rintro ⟨-, hW⟩
      apply hInv.2.2.2
      refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, Or.inr ⟨fun x hx h3 => hno ⟨x, hx, h3⟩, ?_⟩⟩
      have hall : ∀ x ∈ intPts I, mu I x = mu I (a i0) := by
        intro x hx
        obtain ⟨hxI, hxo⟩ := Finset.mem_filter.1 hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxI
        by_cases hj : j ∈ movers
        · exact hmmu j hj i0 hi0
        · rw [← hμ, ← hμ]
          refine hW _ (Finset.mem_filter.2 ⟨hbS j, fun h => hxo ?_⟩) _
            (Finset.mem_filter.2 ⟨hbS i0, hint0⟩)
          rw [hfix j hj, hsecS] at h
          exact h
      intro x hx y hy
      rw [hall x hx, hall y hy]
    have hnVS : ¬ IsValid S := fun h => h.2.2.2.elim hnR hnWS
    have hnRegS : ¬ IsRegular S := fun h =>
      hint0 (coRadial_regular_onSEC (by rw [hcardS]; omega) h _ (hbS i0))
    have hselS : selectC S = movers.image b :=
      igm_selectC_transport hI hS hai hbi hcardI hcardS hα'
        (fun i h => by rw [hstay i h, hsecS]; exact h) (igm_ext_nonempty hIn hr) movers i0 hi0
        hint0 (fun i hm h => by rw [hfix i hm, hsecS] at h; exact h) hsel.symm
    rw [igm_job_all hnRegS hPRS hCenS hHDS hCRS hnVS hno3S, hselS]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
