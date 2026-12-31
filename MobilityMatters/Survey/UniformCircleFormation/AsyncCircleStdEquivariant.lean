module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdRadPos
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdClassSubset
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdFootsetFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02Finish
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdNextReflIff
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdConsecutiveFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdAntipodalFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdImprovableFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdUnlockingFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdLockedFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdReachableFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdMovableFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdSatisfiedFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdUniaperiodicFrame

@[expose] public section

/-!
# Uniform circle formation in ASYNC: similarity invariance of the standard rules

Source: [Flocchini2017Uniform] (arXiv version), §4.1 pp. 19-31 (uniqueness of `SED`, Prop. 4.1.6
principal relocation, Prop. 4.1.12 and Remark 4.1.13 point-target correspondence). Subtask of #749. Restubbed after the #732 vocabulary correction (23 Nov 2026): `stdFinish S x = x`
off the internal points and the finish-set choices are guarded by `∃!`; statements unchanged.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 p. 29, standard walkers | `walkerEquivariant_stdWalker` | PROVED (uses the frame-target and relocation lemmas of #967) |
| Flocchini2017Uniform §4.1 pp. 29–31, finish lines | `finishEquivariant_stdFinish` | PROVED (uses the frame-target and relocation lemmas of #967) |

Reflection reverses each clockwise successor edge in both sets of an order correspondence.
For each uniquely guarded choice, the proof transports the predicate and its witness as well as
the fallback. This also covers finish-rule inputs at external points.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The point equivalence induced by `F`: `F.toLocal` in the forward direction and `F.toGlobal` backwards, with the two round-trips given by `Frame.toGlobal_toLocal` and `Frame.toLocal_toGlobal`. -/
noncomputable def std_frameEquiv (F : Frame) : P ≃ P where
  toFun := F.toLocal
  invFun := F.toGlobal
  left_inv := F.toGlobal_toLocal
  right_inv := F.toLocal_toGlobal

/-- The equivalence on `Finset P` induced by `std_frameEquiv F`, transporting a finite set through the frame `F` by applying `F.toLocal` to its points. -/
noncomputable def std_sets (F : Frame) : Finset P ≃ Finset P :=
  (std_frameEquiv F).finsetCongr

/-- Applying `std_sets F` to `S` is the image of `S` under `F.toLocal`. -/
private theorem std_sets_apply (F : Frame) (S : Finset P) :
    std_sets F S = S.image F.toLocal := by
  classical
  ext x
  simp [std_sets, std_frameEquiv, Equiv.finsetCongr, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨F.toGlobal x, hx, F.toLocal_toGlobal x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [F.toGlobal_toLocal] using hy

/-- The equivalence on point maps `P → P` induced by conjugating with `std_frameEquiv F` on both the domain and the codomain. -/
noncomputable def std_maps (F : Frame) : (P → P) ≃ (P → P) :=
  Equiv.arrowCongr (std_frameEquiv F) (std_frameEquiv F)

/-- Conjugating `g` by `std_maps F` sends `F.toLocal x` to `F.toLocal (g x)`; i.e. `std_maps F g` is `g` read in the frame `F`. -/
private theorem std_maps_apply (F : Frame) (g : P → P) (x : P) :
    std_maps F g (F.toLocal x) = F.toLocal (g x) := by
  change F.toLocal (g (F.toGlobal (F.toLocal x))) = _
  rw [F.toGlobal_toLocal]

/-- For a `Valid` set `S` (`IsValid S`), the radius of its smallest enclosing disc is positive: validity supplies two distinct points of `S`, so `radius S > 0`. -/
private theorem std_rad_pos {S : Finset P} (h : IsValid S) : 0 < radius S :=
  ucf_rad_pos h

/-- Thin application of the shared `ucf_footSet_frame` (`Shared/StdFootsetFrame.lean`). -/
private theorem std_footSet_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    footSet (S.image F.toLocal) = (footSet S).image F.toLocal :=
  ucf_footSet_frame F hS

/-- Movability of an analogy class is frame-invariant: under the hypotheses that `S` is nonempty and not co-radial (`¬ IsCoRadial S`), `C` is movable in `S.image F.toLocal` exactly when it is movable in `S`. This is a thin application of the shared `ucf_movable_frame`. -/
private theorem std_movable_frame (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (hc : ¬ IsCoRadial S) (C : Finset P) :
    IsMovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsMovable S C :=
  ucf_movable_frame F hS hc C

/-- Reachability of the target is frame-invariant: for a `Valid` set `S` (`IsValid S`) all of whose points lie on `SEC S` (`OnSEC S y` for every `y ∈ S`), and `x ∈ S`, the point `F.toLocal x` can reach `target (S.image F.toLocal) (F.toLocal x)` in the image set exactly when `x` can reach `target S x` in `S`. This is a thin application of the shared `ucf_reachable_frame`. -/
private theorem std_reachable_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) {x : P} (hx : x ∈ S) :
    Reachable (S.image F.toLocal) (F.toLocal x) (target (S.image F.toLocal) (F.toLocal x)) ↔
      Reachable S x (target S x) :=
  ucf_reachable_frame F hS hSEC hx

/-- Thin application of the shared `ucf_satisfied_frame` (`Shared/StdSatisfiedFrame.lean`). -/
private theorem std_satisfied_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    {x : P} (hx : x ∈ S) :
    Satisfied (S.image F.toLocal) (F.toLocal x) ↔ Satisfied S x :=
  ucf_satisfied_frame F hS hx

/-- An analogy class `C` of `S` (`IsAnalogyClass S C`) is a subset of `S`, since it is `analogyClass S x` for some `x ∈ S`, which is defined by filtering `S`. -/
private theorem std_class_subset {S C : Finset P} (h : IsAnalogyClass S C) : C ⊆ S :=
  ucf_class_subset h

/-- Improvability of an analogy class is frame-invariant: for a `Valid` set `S` (`IsValid S`) all of whose points lie on `SEC S`, `C` is improvable in `S.image F.toLocal` exactly when it is improvable in `S`, combining the frame-invariance of movability, satisfaction and reachability. -/
private theorem std_improvable_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) (C : Finset P) :
    IsImprovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsImprovable S C := by
  exact ucf_improvable_frame F C (std_movable_frame F (isValid_nonempty hS) hS.2.1 C)
    (fun x hx => std_satisfied_frame F hS hx) (fun x hx => std_reachable_frame F hS hSEC hx)

/-- Lockedness is frame-invariant: for a `Valid` set `S` (`IsValid S`) all of whose points lie on `SEC S`, `S.image F.toLocal` is locked exactly when `S` is locked, using frame-invariance of improvability. -/
private theorem std_locked_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) :
    IsLocked (S.image F.toLocal) ↔ IsLocked S :=
  ucf_locked_frame F (isValid_nonempty hS) hS.2.1 (std_improvable_frame F hS hSEC)

/-- Thin application of the shared `ucf_cwNext_refl_iff` (`Shared/StdNextReflIff.lean`). -/
private theorem std_next_refl_iff (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S)
    (hd : ¬ 0 < F.R.det) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    cwNext (S.image F.toLocal) (F.toLocal y) = F.toLocal x ↔ cwNext S x = y :=
  ucf_cwNext_refl_iff F hC hd hx hy

/-- Thin application of the shared `ucf_consecutive_frame` (`Shared/StdConsecutiveFrame.lean`). -/
private theorem std_consecutive_frame (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    Consecutive (S.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ Consecutive S x y :=
  ucf_consecutive_frame F hC hx hy

/-- Thin application of the shared `ucf_unlocking_frame` (`Shared/StdUnlockingFrame.lean`). -/
private theorem std_unlocking_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) (C : Finset P) :
    IsUnlocking (S.image F.toLocal) (C.image F.toLocal) ↔ IsUnlocking S C :=
  ucf_unlocking_frame F (isValid_nonempty hS) hS.2.1 (std_locked_frame F hS hSEC)
    (std_movable_frame F (isValid_nonempty hS) hS.2.1) C

/-- The walker set on the `SEC` is frame-equivariant: for a `Valid` set `S` (`IsValid S`) all of whose points lie on `SEC S`, `walkersOnSEC (S.image F.toLocal)` is the image of `walkersOnSEC S` under `F.toLocal`, transporting the class-count, locked, and class-picking cases through `F`. -/
theorem std_walkersOnSEC_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) :
    walkersOnSEC (S.image F.toLocal) = (walkersOnSEC S).image F.toLocal := by
  classical
  have hn := isValid_nonempty hS
  unfold walkersOnSEC
  rw [numClasses_frame F hn hS.2.1, std_locked_frame F hS hSEC,
    Finset.card_image_of_injective _ (frame_injective F)]
  by_cases h₁ : numClasses S ≤ 1
  · simp [h₁]
  rw [ite_eq_right h₁, ite_eq_right h₁]
  by_cases h₂ : ¬ IsLocked S
  · rw [ite_eq_left h₂, ite_eq_left h₂]
    exact pickClass_frame F hn hS.2.1 _ _ (fun x _ =>
      std_improvable_frame F hS hSEC (analogyClass S x))
  rw [ite_eq_right h₂, ite_eq_right h₂]
  by_cases h₃ : 5 < S.card
  · rw [ite_eq_left h₃, ite_eq_left h₃]
    apply pickClass_frame F hn hS.2.1
    intro x _
    rw [std_unlocking_frame F hS hSEC]
    apply and_congr_right
    intro hu
    have hc := std_class_subset hu.2.1.1
    simp only [Finset.exists_mem_image]
    exact exists_congr fun y => and_congr_right fun hy =>
      not_congr (std_satisfied_frame F hS (hc hy))
  · rw [ite_eq_right h₃, ite_eq_right h₃]
    exact pickClass_frame F hn hS.2.1 _ _ (fun x _ =>
      std_unlocking_frame F hS hSEC (analogyClass S x))

/-- The standard walkers commute with similarities (possibly reflected) on Valid sets. -/
theorem walkerEquivariant_stdWalker : WalkerEquivariant stdWalker := by
  classical
  intro F S hS
  have ⟨hv, hr⟩ := std_footSet_valid hS
  unfold stdWalker
  rw [std_footSet_frame F (isValid_nonempty hS), std_walkersOnSEC_frame F hv hr]
  ext z
  obtain ⟨x, rfl⟩ := (std_frameEquiv F).surjective z
  have hf := frame_injective F
  simp [std_frameEquiv, Finset.mem_filter, Finset.mem_image, hf.eq_iff,
    foot_frame F (isValid_nonempty hS)]

private theorem std_mem_image (F : Frame) {S : Finset P} {x : P} :
    F.toLocal x ∈ S.image F.toLocal ↔ x ∈ S :=
by
  classical
  simp [Finset.mem_image, (frame_injective F).eq_iff]

private theorem std_image_maps (F : Frame) (S : Finset P) (g : P → P) :
    (S.image F.toLocal).image (std_maps F g) = (S.image g).image F.toLocal := by
  classical
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext x
  exact std_maps_apply F g x

theorem std_reloc_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (R : Finset P) :
    IsRelocation (S.image F.toLocal) (R.image F.toLocal) ↔ IsRelocation S R := by
  classical
  have hn := isValid_nonempty hS
  unfold IsRelocation
  constructor
  · rintro ⟨g', hg, he⟩
    obtain ⟨g, rfl⟩ := (std_maps F).surjective g'
    rw [intPts_frame F hn, std_image_maps] at he
    exact ⟨g, (fc_reloc_iff F hn hS.2.1 g).1 hg, Finset.image_injective (frame_injective F) he⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨std_maps F g, (fc_reloc_iff F hn hS.2.1 g).2 hg, ?_⟩
    rw [intPts_frame F hn, std_image_maps]

private theorem std_target_image (F : Frame) {S : Finset P} (hS : IsValid S) :
    (intPts (S.image F.toLocal)).image (target (S.image F.toLocal)) =
      ((intPts S).image (target S)).image F.toLocal := by
  classical
  rw [intPts_frame F (isValid_nonempty hS), Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact std_target_frame F hS (fc_int_mem hx).1

theorem std_tentative_frame (F : Frame) {S : Finset P} (hS : IsValid S) :
    tentativeFinish (S.image F.toLocal) = (tentativeFinish S).image F.toLocal := by
  classical
  have hn := isValid_nonempty hS
  let R := principalReloc S
  have hv := (std_relocation_valid hS (std_principalReloc_spec hS).1).1
  have hi := frame_injective F
  have hpc : (∃ C, IsAnalogyClass ((extPts S ∪ R).image F.toLocal) C ∧
        R.image F.toLocal ⊂ C) ↔ ∃ C, IsAnalogyClass (extPts S ∪ R) C ∧ R ⊂ C := by
    have hsub (C : Finset P) : R.image F.toLocal ⊂ C.image F.toLocal ↔ R ⊂ C := by
      simp [Finset.ssubset_iff_subset_ne, Finset.image_subset_image_iff hi, (Finset.image_injective hi).eq_iff]
    constructor
    · rintro ⟨C, hC, hR⟩
      obtain ⟨D, rfl⟩ := (std_sets F).surjective C
      rw [std_sets_apply] at hC hR
      exact ⟨D, (fc_isAnalogyClass_frame F hv.2.1).1 hC, (hsub D).1 hR⟩
    · rintro ⟨C, hC, hR⟩
      exact ⟨_, (fc_isAnalogyClass_frame F hv.2.1).2 hC, (hsub C).2 hR⟩
  unfold tentativeFinish
  rw [std_principalReloc_frame F hS, extPts_frame F hn, ← Finset.image_union,
    hpc, std_target_image F hS, std_reloc_frame F hS]
  split_ifs <;> rfl

/-- Thin application of the shared `ucf_antipodal_frame` (`Shared/StdAntipodalFrame.lean`). -/
private theorem std_antipodal_frame (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (x y : P) :
    Antipodal (S.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ Antipodal S x y :=
  ucf_antipodal_frame F hS x y

/-- Thin application of the shared `ucf_uniAperiodic_frame` (`Shared/StdUniaperiodicFrame.lean`). -/
private theorem std_uniAperiodic_frame (F : Frame) {T : Finset P} (hT : IsValid T) :
    IsUniAperiodic (T.image F.toLocal) ↔ IsUniAperiodic T :=
  ucf_uniAperiodic_frame F hT

theorem std_uniFinish_frame (F : Frame) {S T R : Finset P} (hS : S.Nonempty)
    (hT : IsValid T) (hR : R ⊆ T) (q : P) :
    UniFinishPt (S.image F.toLocal) (T.image F.toLocal) (R.image F.toLocal) (F.toLocal q) ↔
      UniFinishPt S T R q := by
  classical
  unfold UniFinishPt
  have hn := isValid_nonempty hT
  simp only [Finset.exists_mem_image]
  constructor
  · rintro ⟨r, hr, u, hu, v, hv, h₁, h₂, h₃, h₄, h₅⟩
    rw [analogyClass_frame F hn hT.2.1 hu, std_movable_frame F hn hT.2.1] at h₂
    rw [antipode_frame F hS, (frame_injective F).eq_iff] at h₅
    exact ⟨r, hr, u, hu, v, hv, (std_consecutive_frame F hT.2.1 (hR hr) hu).1 h₁, h₂,
      (std_consecutive_frame F hT.2.1 hu hv).1 h₃, fun e => h₄ (congrArg F.toLocal e), h₅⟩
  · rintro ⟨r, hr, u, hu, v, hv, h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨r, hr, u, hu, v, hv, (std_consecutive_frame F hT.2.1 (hR hr) hu).2 h₁, ?_,
      (std_consecutive_frame F hT.2.1 hu hv).2 h₃, fun e => h₄ (frame_injective F e), ?_⟩
    · rwa [analogyClass_frame F hn hT.2.1 hu, std_movable_frame F hn hT.2.1]
    · rw [antipode_frame F hS, h₅]

theorem std_pairFinish_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (R : Finset P) :
    (IsRelocation (S.image F.toLocal) (R.image F.toLocal) ∧
      (R.image F.toLocal).card = 2 ∧
      (∀ x ∈ R.image F.toLocal, ∀ y ∈ R.image F.toLocal, x ≠ y →
        Antipodal (S.image F.toLocal) x y) ∧
      IsAnalogyClass (extPts (S.image F.toLocal) ∪ R.image F.toLocal) (R.image F.toLocal)) ↔
    (IsRelocation S R ∧ R.card = 2 ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Antipodal S x y) ∧
      IsAnalogyClass (extPts S ∪ R) R) := by
  classical
  rw [std_reloc_frame F hS]
  apply and_congr_right
  intro hr
  have hn := isValid_nonempty hS
  have hv := (std_relocation_valid hS hr).1
  rw [Finset.card_image_of_injective _ (frame_injective F), extPts_frame F hn,
    ← Finset.image_union, fc_isAnalogyClass_frame F hv.2.1]
  simp only [Finset.forall_mem_image, (frame_injective F).ne_iff, std_antipodal_frame F hn]

private theorem std_eq_choose {α : Type*} {p : α → Prop} (h : ∃! x, p x)
    {x : α} (hx : p x) : Classical.choose h.exists = x := by
  have hc := Classical.choose_spec h.exists
  obtain ⟨y, _, hu⟩ := h
  exact (hu _ hc).trans (hu _ hx).symm

open Classical in
theorem std_guard_frame {α β γ δ : Type*} (e : α ≃ β) {p : α → Prop}
    {q : β → Prop} (h : ∀ x, q (e x) ↔ p x)
    (a : α → γ) (b : β → δ) (m : γ → δ) (hm : ∀ x, b (e x) = m (a x)) (d : γ) :
    (if k : ∃! y, q y then b (Classical.choose k.exists) else m d) =
      m (if k : ∃! x, p x then a (Classical.choose k.exists) else d) := by
  have he : (∃! y, q y) ↔ ∃! x, p x := by
    constructor
    · rintro ⟨y, hy, hu⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, (h x).1 hy, fun z hz => e.injective (hu _ ((h z).2 hz))⟩
    · rintro ⟨x, hx, hu⟩
      refine ⟨e x, (h x).2 hx, ?_⟩
      intro y hy
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [hu z ((h z).1 hy)]
  by_cases hp : ∃! x, p x
  · have hq := he.2 hp
    rw [dite_eq_left hp, dite_eq_left hq,
      std_eq_choose hq ((h _).2 (Classical.choose_spec hp.exists)), hm]
  · rw [dite_eq_right hp, dite_eq_right (fun hq => hp (he.1 hq))]

theorem std_finishSet_frame (F : Frame) {S : Finset P} (hS : IsValid S) :
    finishSet (S.image F.toLocal) = (finishSet S).image F.toLocal := by
  classical
  let R := tentativeFinish S
  let T := extPts S ∪ R
  have hS' := isValid_nonempty hS
  have ⟨hv, hsec⟩ := std_relocation_valid hS (tentativeFinish_isRelocation hS)
  have hR : R ⊆ T := Finset.subset_union_right
  unfold finishSet
  dsimp only
  have hg : FinishOverride (S.image F.toLocal) (R.image F.toLocal) ↔ FinishOverride S R := by
    unfold FinishOverride
    rw [Finset.card_image_of_injective _ (frame_injective F), std_target_image F hS,
      (Finset.image_injective (frame_injective F)).ne_iff, extPts_frame F hS',
      ← Finset.image_union]
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    simp only [Finset.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun x => and_congr_right fun hx =>
      not_congr (std_satisfied_frame F hv (hR hx))
  simp only [std_tentative_frame F hS, extPts_frame F hS', ← Finset.image_union]
  change (if IsLocked (T.image F.toLocal) ∧ IsUnlocking (T.image F.toLocal) (R.image F.toLocal) ∧
      FinishOverride (S.image F.toLocal) (R.image F.toLocal)
      then _ else _) = Finset.image F.toLocal
        (if IsLocked T ∧ IsUnlocking T R ∧ FinishOverride S R then _ else _)
  rw [std_locked_frame F hv hsec, std_unlocking_frame F hv hsec, hg, std_uniAperiodic_frame F hv]
  by_cases hl : IsLocked T ∧ IsUnlocking T R ∧ FinishOverride S R
  · rw [ite_eq_left hl, ite_eq_left hl]
    by_cases hu : IsUniAperiodic T
    · rw [ite_eq_left hu, ite_eq_left hu]
      exact std_guard_frame (std_frameEquiv F) (std_uniFinish_frame F hS' hv hR)
        (fun q => {q}) (fun q => {q}) (fun Q => Q.image F.toLocal)
        (fun q => (Finset.image_singleton _ _).symm) R
    · rw [ite_eq_right hu, ite_eq_right hu]
      simpa only [std_sets_apply, id_eq, extPts_frame F hS', ← Finset.image_union] using
        std_guard_frame (std_sets F) (fun Q => by
          simpa only [std_sets_apply, extPts_frame F hS'] using std_pairFinish_frame F hS Q)
          id id (fun Q => Q.image F.toLocal) (std_sets_apply F) R
  · rw [ite_eq_right hl, ite_eq_right hl]

theorem std_bij_frame (F : Frame) (A B : Finset P) (g : P → P) :
    Set.BijOn (std_maps F g) (↑(A.image F.toLocal) : Set P) (↑(B.image F.toLocal) : Set P) ↔
      Set.BijOn g (A : Set P) (B : Set P) := by
  classical
  constructor
  · rintro ⟨hm, hi, hs⟩
    refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · have := hm (std_mem_image F |>.2 hx)
      simpa only [Finset.mem_coe, std_maps_apply, std_mem_image] using this
    · have := hi (std_mem_image F |>.2 hx) (std_mem_image F |>.2 hy)
        (by rw [std_maps_apply, std_maps_apply, e])
      exact frame_injective F this
    · obtain ⟨z, hz, he⟩ := hs (std_mem_image F |>.2 hy)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rw [std_maps_apply] at he
      exact ⟨x, hx, frame_injective F he⟩
  · rintro ⟨hm, hi, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_coe, std_maps_apply]
      exact (std_mem_image F).2 (hm ha)
    · intro x hx y hy e
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      rw [std_maps_apply, std_maps_apply] at e
      rw [hi ha hb (frame_injective F e)]
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨a, ha, e⟩ := hs hb
      exact ⟨F.toLocal a, (std_mem_image F).2 ha, by rw [std_maps_apply, e]⟩

theorem std_order_frame (F : Frame) {A B : Finset P}
    (ha : ¬ IsCoRadial A) (hb : ¬ IsCoRadial B) (g : P → P) :
    IsOrderIso (A.image F.toLocal) (B.image F.toLocal) (std_maps F g) ↔ IsOrderIso A B g := by
  unfold IsOrderIso
  rw [std_bij_frame]
  apply and_congr_right
  intro hbij
  have hmem : ∀ x ∈ A, g x ∈ B := fun x hx => hbij.1 hx
  by_cases hd : 0 < F.R.det
  · constructor
    · intro h x hx
      have hn := h (F.toLocal x) ((std_mem_image F).2 hx)
      rw [fc_next_rot F ⟨x, hx⟩ ha hd hx, std_maps_apply, std_maps_apply,
        fc_next_rot F ⟨g x, hmem x hx⟩ hb hd (hmem x hx)] at hn
      exact frame_injective F hn
    · intro h x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      rw [fc_next_rot F ⟨z, hz⟩ ha hd hz, std_maps_apply, std_maps_apply,
        fc_next_rot F ⟨g z, hmem z hz⟩ hb hd (hmem z hz), h z hz]
  · have hpred : ∀ x ∈ A, ∃ z ∈ A, cwNext A z = x := by
      intro x hx
      refine ⟨cwSeq A x (A.card - 1), fc_seq_mem hx _, ?_⟩
      rw [← fc_seq_succ]
      have hp := Finset.card_pos.2 ⟨x, hx⟩
      rw [show A.card - 1 + 1 = A.card by omega, fc_seq_card ha hx]
    constructor
    · intro h x hx
      have hx' := fc_next_mem hx
      have hnext := h (F.toLocal (cwNext A x)) ((std_mem_image F).2 hx')
      rw [fc_next_refl F ⟨x, hx⟩ ha hd hx, std_maps_apply, std_maps_apply] at hnext
      exact ((std_next_refl_iff F hb hd (hmem x hx) (hmem _ hx')).1 hnext.symm).symm
    · intro h x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy, hyz⟩ := hpred z hz
      have e : cwNext (A.image F.toLocal) (F.toLocal z) = F.toLocal y :=
        (std_next_refl_iff F ha hd hy hz).2 hyz
      rw [e, std_maps_apply, std_maps_apply]
      exact ((std_next_refl_iff F hb hd (hmem y hy) (hmem z hz)).2 (by rw [← h y hy, hyz])).symm

open Classical in
theorem std_finish_adjust_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (g : P → P) :
    (fun x => if x ∈ extPts (S.image F.toLocal) then x else std_maps F g x) =
      std_maps F (fun x => if x ∈ extPts S then x else g x) := by
  funext x
  obtain ⟨y, rfl⟩ := (std_frameEquiv F).surjective x
  change (if F.toLocal y ∈ extPts (S.image F.toLocal) then F.toLocal y
      else std_maps F g (F.toLocal y)) =
    std_maps F (fun z => if z ∈ extPts S then z else g z) (F.toLocal y)
  rw [extPts_frame F hS, std_maps_apply, std_maps_apply]
  simp only [std_mem_image]
  split_ifs <;> rfl

theorem std_finishCorr_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (g : P → P) (A : Finset P) (hA : ∀ x ∈ A, OnSEC S x) :
    IsFinishCorr (S.image F.toLocal) (std_maps F g) (A.image F.toLocal) ↔
      IsFinishCorr S g A := by
  classical
  have hn := isValid_nonempty hS
  have hr := std_rad_pos hS
  have hU : ∀ t ∈ extPts S ∪ A, OnSEC S t := by
    intro t ht
    rcases Finset.mem_union.1 ht with hx | hx
    · exact (fc_ext_mem hx).2
    · exact hA t hx
  unfold IsFinishCorr
  rw [std_finish_adjust_frame F hn, extPts_frame F hn, ← Finset.image_union,
    std_order_frame F hS.2.1 (fc_noCoRad_onSEC hU)]
  apply and_congr_right
  intro ho
  rw [intPts_frame F hn, center_frame F hn]
  simp only [Finset.forall_mem_image, std_maps_apply]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  have hne : x ∉ extPts S := fun he => (fc_int_mem hx).2 (fc_ext_mem he).2
  have ht : g x ∈ extPts S ∪ A := by
    simpa only [Finset.mem_coe, ite_eq_right hne] using ho.1.1 (fc_int_mem hx).1
  exact sameSector_frame F _ _ _ _ (fc_int_ne hn hS.2.1 hx)
    (fc_sec_ne hr (hU _ ht)) (fun e he => fc_sec_ne hr (fc_ext_mem he).2)

theorem std_finish_outputs_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (x y : P) :
    (∃ g, IsFinishCorr (S.image F.toLocal) g (finishSet (S.image F.toLocal)) ∧
      g (F.toLocal x) = F.toLocal y) ↔ ∃ g, IsFinishCorr S g (finishSet S) ∧ g x = y := by
  rw [std_finishSet_frame F hS]
  constructor
  · rintro ⟨g', h, he⟩
    obtain ⟨g, rfl⟩ := (std_maps F).surjective g'
    rw [std_maps_apply] at he
    exact ⟨g, (std_finishCorr_frame F hS g _ (finishSet_onSEC hS)).1 h, frame_injective F he⟩
  · rintro ⟨g, h, rfl⟩
    exact ⟨std_maps F g, (std_finishCorr_frame F hS g _ (finishSet_onSEC hS)).2 h,
      std_maps_apply F g x⟩

/-- The standard finish rule commutes with similarities on Valid and Ready sets. -/
theorem finishEquivariant_stdFinish : FinishEquivariant stdFinish := by
  classical
  intro F S x hS _ _
  unfold stdFinish
  exact std_guard_frame (std_frameEquiv F) (std_finish_outputs_frame F hS x)
    id id F.toLocal (fun _ => rfl) x

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
