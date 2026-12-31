module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdRadPos
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdClassSubset
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdEquivariant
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
# Uniform circle formation in ASYNC, five robots: the finish rule commutes with similarities

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75). Subtask of #731.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-!
## Status

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.4.3, finish set for `n = 5` (p. 74), similarity invariance | `finishEquivariant_fiveFinish` | PROVED |
| helper: `FiveUniCand`, `FiveUniFinishPt`, `FiveBiFinishCase` frame invariance | `ffe_cand_frame`, `ffe_uniPt_frame`, `ffe_biCase_frame` | PROVED |
| helper: `finishSet5` frame invariance | `ffe_finishSet5_frame` | PROVED |

Proof as `finishEquivariant_stdFinish` (AsyncCircleStdEquivariant.lean): every new choice of
`finishSet5` is guarded by `∃!`, so it suffices that each guard predicate is frame-invariant
(`principalReloc`, `FiveUniCand`, `FiveUniFinishPt` (with `mu_frame`), `FiveBiFinishCase`,
`IsRelocation`, `IsAnalogyClass`); the fallback `finishSet` is handled as in the `n > 5` file.
Of the `ffe_*` helpers, eleven apply the public `std_*` theorem of AsyncCircleStdEquivariant.lean
(#6743, #6771): `ffe_reloc_frame`, `ffe_tentative_frame`, `ffe_uniFinish_frame`,
`ffe_pairFinish_frame`, `ffe_guard_frame`, `ffe_finishSet_frame`, `ffe_finish_adjust_frame`,
`ffe_bij_frame`, `ffe_order_frame`, `ffe_finishCorr_frame` and `ffe_finish_outputs_frame`. Some
apply a lemma of `Shared/` (such as `ffe_class_subset`). The other helpers up to
`ffe_finishCorr_frame` are copies of helpers that are `private` there.
-/

/-- The point equivalence induced by a frame `F`: forward map `F.toLocal` and inverse `F.toGlobal`, with the two inverse laws given by `F.toGlobal_toLocal` and `F.toLocal_toGlobal`. -/
noncomputable def ffe_frameEquiv (F : Frame) : P ≃ P where
  toFun := F.toLocal
  invFun := F.toGlobal
  left_inv := F.toGlobal_toLocal
  right_inv := F.toLocal_toGlobal

/-- The `Finset P` equivalence induced by `ffe_frameEquiv F`, sending a finset to its image under `F.toLocal`. -/
noncomputable def ffe_sets (F : Frame) : Finset P ≃ Finset P :=
  (ffe_frameEquiv F).finsetCongr

/-- For a frame `F` and a finset `S`, applying `ffe_sets F` to `S` gives the image of `S` under `F.toLocal`. -/
theorem ffe_sets_apply (F : Frame) (S : Finset P) :
    ffe_sets F S = S.image F.toLocal := by
  classical
  ext x
  simp [ffe_sets, ffe_frameEquiv, Equiv.finsetCongr, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨F.toGlobal x, hx, F.toLocal_toGlobal x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [F.toGlobal_toLocal] using hy

/-- The `(P → P)` equivalence induced by `ffe_frameEquiv F` on both the domain and the codomain, conjugating each function by the frame. -/
noncomputable def ffe_maps (F : Frame) : (P → P) ≃ (P → P) :=
  Equiv.arrowCongr (ffe_frameEquiv F) (ffe_frameEquiv F)

/-- For a frame `F`, a function `g : P → P` and a point `x`, the conjugated function `ffe_maps F g` at `F.toLocal x` equals `F.toLocal (g x)`. -/
theorem ffe_maps_apply (F : Frame) (g : P → P) (x : P) :
    ffe_maps F g (F.toLocal x) = F.toLocal (g x) := by
  change F.toLocal (g (F.toGlobal (F.toLocal x))) = _
  rw [F.toGlobal_toLocal]

/-- If `S` is valid, namely `h : IsValid S`, then its radius is positive: `0 < radius S`. -/
theorem ffe_rad_pos {S : Finset P} (h : IsValid S) : 0 < radius S :=
  ucf_rad_pos h

/-- If `S` is nonempty (`hS`) and not co-radial (`hc : ¬ IsCoRadial S`), then `IsMovable` is preserved when both `S` and `C` are replaced by their images under `F.toLocal`. -/
theorem ffe_movable_frame (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (hc : ¬ IsCoRadial S) (C : Finset P) :
    IsMovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsMovable S C :=
  ucf_movable_frame F hS hc C

/-- If `S` is valid (`hS`), every `y ∈ S` lies on the SEC (`hSEC : ∀ y ∈ S, OnSEC S y`), and `x ∈ S` (`hx`), then reachability to the target is preserved under `F.toLocal`: `Reachable` for `S.image F.toLocal` at `F.toLocal x` and its target holds iff `Reachable` for `S` at `x` and `target S x` holds. -/
theorem ffe_reachable_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) {x : P} (hx : x ∈ S) :
    Reachable (S.image F.toLocal) (F.toLocal x) (target (S.image F.toLocal) (F.toLocal x)) ↔
      Reachable S x (target S x) :=
  ucf_reachable_frame F hS hSEC hx

/-- Thin application of the shared `ucf_satisfied_frame` (`Shared/StdSatisfiedFrame.lean`). -/
theorem ffe_satisfied_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    {x : P} (hx : x ∈ S) :
    Satisfied (S.image F.toLocal) (F.toLocal x) ↔ Satisfied S x :=
  ucf_satisfied_frame F hS hx

/-- If `h : IsAnalogyClass S C`, then the analogy class `C` is a subset of `S`. -/
theorem ffe_class_subset {S C : Finset P} (h : IsAnalogyClass S C) : C ⊆ S :=
  ucf_class_subset h

/-- If `S` is valid (`hS`) and every `y ∈ S` lies on the SEC (`hSEC`), then `IsImprovable` is preserved when both `S` and `C` are replaced by their images under `F.toLocal`. -/
theorem ffe_improvable_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) (C : Finset P) :
    IsImprovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsImprovable S C := by
  exact ucf_improvable_frame F C (ffe_movable_frame F (isValid_nonempty hS) hS.2.1 C)
    (fun x hx => ffe_satisfied_frame F hS hx) (fun x hx => ffe_reachable_frame F hS hSEC hx)

/-- If `S` is valid (`hS`) and every `y ∈ S` lies on the SEC (`hSEC`), then `IsLocked` is preserved when `S` is replaced by its image under `F.toLocal`. -/
theorem ffe_locked_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) :
    IsLocked (S.image F.toLocal) ↔ IsLocked S :=
  ucf_locked_frame F (isValid_nonempty hS) hS.2.1 (ffe_improvable_frame F hS hSEC)

/-- Thin application of the shared `ucf_cwSeq_cwNext` (`Shared/StdNextReflIff.lean`). -/
theorem ffe_next_iter {S : Finset P} (x : P) (n : ℕ) :
    cwSeq S (cwNext S x) n = cwSeq S x (n + 1) :=
  ucf_cwSeq_cwNext x n

/-- Thin application of the shared `ucf_cwNext_injOn` (`Shared/StdNextReflIff.lean`). -/
theorem ffe_next_inj {S : Finset P} (hC : ¬ IsCoRadial S) :
    Set.InjOn (cwNext S) (S : Set P) :=
  ucf_cwNext_injOn hC

/-- Thin application of the shared `ucf_cwNext_refl_iff` (`Shared/StdNextReflIff.lean`). -/
theorem ffe_next_refl_iff (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S)
    (hd : ¬ 0 < F.R.det) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    cwNext (S.image F.toLocal) (F.toLocal y) = F.toLocal x ↔ cwNext S x = y :=
  ucf_cwNext_refl_iff F hC hd hx hy

/-- Thin application of the shared `ucf_consecutive_frame` (`Shared/StdConsecutiveFrame.lean`). -/
theorem ffe_consecutive_frame (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    Consecutive (S.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ Consecutive S x y :=
  ucf_consecutive_frame F hC hx hy

/-- Thin application of the shared `ucf_unlocking_frame` (`Shared/StdUnlockingFrame.lean`). -/
theorem ffe_unlocking_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) (C : Finset P) :
    IsUnlocking (S.image F.toLocal) (C.image F.toLocal) ↔ IsUnlocking S C :=
  ucf_unlocking_frame F (isValid_nonempty hS) hS.2.1 (ffe_locked_frame F hS hSEC)
    (ffe_movable_frame F (isValid_nonempty hS) hS.2.1) C

/-- For a frame `F`, a finset `S` and a point `x`, `F.toLocal x` belongs to `S.image F.toLocal` iff `x ∈ S`. -/
theorem ffe_mem_image (F : Frame) {S : Finset P} {x : P} :
    F.toLocal x ∈ S.image F.toLocal ↔ x ∈ S :=
by
  classical
  simp [Finset.mem_image, (frame_injective F).eq_iff]

/-- For a frame `F`, a finset `S` and a function `g : P → P`, mapping the image of `S` under `F.toLocal` by the conjugated function `ffe_maps F g` gives the image under `F.toLocal` of the image of `S` under `g`: `(S.image F.toLocal).image (ffe_maps F g) = (S.image g).image F.toLocal`. -/
theorem ffe_image_maps (F : Frame) (S : Finset P) (g : P → P) :
    (S.image F.toLocal).image (ffe_maps F g) = (S.image g).image F.toLocal := by
  classical
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext x
  exact ffe_maps_apply F g x

/-- If `S` is valid (`hS : IsValid S`), then `IsRelocation` is preserved under the frame `F` on both arguments: `IsRelocation (S.image F.toLocal) (R.image F.toLocal)` holds iff `IsRelocation S R` holds. -/
theorem ffe_reloc_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (R : Finset P) :
    IsRelocation (S.image F.toLocal) (R.image F.toLocal) ↔ IsRelocation S R := by
  exact std_reloc_frame F hS R

/-- If `S` is valid (`hS : IsValid S`), then applying `target` to the interior points of the image of `S` under `F.toLocal` gives the image under `F.toLocal` of the `target` image of the interior points of `S`. -/
theorem ffe_target_image (F : Frame) {S : Finset P} (hS : IsValid S) :
    (intPts (S.image F.toLocal)).image (target (S.image F.toLocal)) =
      ((intPts S).image (target S)).image F.toLocal := by
  classical
  rw [intPts_frame F (isValid_nonempty hS), Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact std_target_frame F hS (fc_int_mem hx).1

/-- If `S` is valid (`hS : IsValid S`), then `tentativeFinish` commutes with the frame `F`: `tentativeFinish (S.image F.toLocal) = (tentativeFinish S).image F.toLocal`. -/
theorem ffe_tentative_frame (F : Frame) {S : Finset P} (hS : IsValid S) :
    tentativeFinish (S.image F.toLocal) = (tentativeFinish S).image F.toLocal := by
  exact std_tentative_frame F hS

/-- Thin application of the shared `ucf_antipodal_frame` (`Shared/StdAntipodalFrame.lean`). -/
theorem ffe_antipodal_frame (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (x y : P) :
    Antipodal (S.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ Antipodal S x y :=
  ucf_antipodal_frame F hS x y

/-- Thin application of the shared `ucf_uniAperiodic_frame` (`Shared/StdUniaperiodicFrame.lean`). -/
theorem ffe_uniAperiodic_frame (F : Frame) {T : Finset P} (hT : IsValid T) :
    IsUniAperiodic (T.image F.toLocal) ↔ IsUniAperiodic T :=
  ucf_uniAperiodic_frame F hT

/-- If `S` is nonempty (`hS`), `T` is valid (`hT : IsValid T`) and `R ⊆ T` (`hR`), then the `UniFinishPt` predicate is preserved under the frame `F` on all three finsets and on the point `q`: `UniFinishPt (S.image F.toLocal) (T.image F.toLocal) (R.image F.toLocal) (F.toLocal q)` holds iff `UniFinishPt S T R q` holds. -/
theorem ffe_uniFinish_frame (F : Frame) {S T R : Finset P} (hS : S.Nonempty)
    (hT : IsValid T) (hR : R ⊆ T) (q : P) :
    UniFinishPt (S.image F.toLocal) (T.image F.toLocal) (R.image F.toLocal) (F.toLocal q) ↔
      UniFinishPt S T R q := by
  exact std_uniFinish_frame F hS hT hR q

/-- If `S` is valid (`hS : IsValid S`), then the two-point finish condition for `R` — `IsRelocation`, cardinality `2`, pairwise antipodality and the analogy-class condition on `extPts S ∪ R` — is preserved under the frame `F` on `S` and `R`. -/
theorem ffe_pairFinish_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (R : Finset P) :
    (IsRelocation (S.image F.toLocal) (R.image F.toLocal) ∧
      (R.image F.toLocal).card = 2 ∧
      (∀ x ∈ R.image F.toLocal, ∀ y ∈ R.image F.toLocal, x ≠ y →
        Antipodal (S.image F.toLocal) x y) ∧
      IsAnalogyClass (extPts (S.image F.toLocal) ∪ R.image F.toLocal) (R.image F.toLocal)) ↔
    (IsRelocation S R ∧ R.card = 2 ∧ (∀ x ∈ R, ∀ y ∈ R, x ≠ y → Antipodal S x y) ∧
      IsAnalogyClass (extPts S ∪ R) R) := by
  exact std_pairFinish_frame F hS R

/-- If `h : ∃! x, p x` and `x` satisfies `p` (`hx : p x`), then the chosen witness `Classical.choose h.exists` equals `x`, by uniqueness. -/
theorem ffe_eq_choose {α : Type*} {p : α → Prop} (h : ∃! x, p x)
    {x : α} (hx : p x) : Classical.choose h.exists = x := by
  have hc := Classical.choose_spec h.exists
  obtain ⟨y, _, hu⟩ := h
  exact (hu _ hc).trans (hu _ hx).symm

open Classical in
/-- Transporting a unique-existence guard along an equivalence `e : α ≃ β`: if `q (e x) ↔ p x` for all `x` and `b (e x) = m (a x)` for all `x`, then choosing the unique `y` with `q y` and applying `b`, or the fallback `m d`, equals applying `m` to choosing the unique `x` with `p x` and applying `a`, or the fallback `d`. -/
theorem ffe_guard_frame {α β γ δ : Type*} (e : α ≃ β) {p : α → Prop}
    {q : β → Prop} (h : ∀ x, q (e x) ↔ p x)
    (a : α → γ) (b : β → δ) (m : γ → δ) (hm : ∀ x, b (e x) = m (a x)) (d : γ) :
    (if k : ∃! y, q y then b (Classical.choose k.exists) else m d) =
      m (if k : ∃! x, p x then a (Classical.choose k.exists) else d) := by
  exact std_guard_frame e h a b m hm d

/-- If `S` is valid (`hS : IsValid S`), then `finishSet` commutes with the frame `F`: `finishSet (S.image F.toLocal) = (finishSet S).image F.toLocal`. -/
theorem ffe_finishSet_frame (F : Frame) {S : Finset P} (hS : IsValid S) :
    finishSet (S.image F.toLocal) = (finishSet S).image F.toLocal := by
  exact std_finishSet_frame F hS

/-- For a frame `F` and finsets `A` and `B`, `ffe_maps F g` is a bijection between the images of `A` and `B` under `F.toLocal` iff `g` is a bijection between `A` and `B`. -/
theorem ffe_bij_frame (F : Frame) (A B : Finset P) (g : P → P) :
    Set.BijOn (ffe_maps F g) (↑(A.image F.toLocal) : Set P) (↑(B.image F.toLocal) : Set P) ↔
      Set.BijOn g (A : Set P) (B : Set P) := by
  exact std_bij_frame F A B g

/-- If `A` and `B` are not co-radial (`ha`, `hb`), then `ffe_maps F g` is an order isomorphism from the image of `A` under `F.toLocal` to the image of `B` under `F.toLocal` iff `g` is an order isomorphism from `A` to `B`. -/
theorem ffe_order_frame (F : Frame) {A B : Finset P}
    (ha : ¬ IsCoRadial A) (hb : ¬ IsCoRadial B) (g : P → P) :
    IsOrderIso (A.image F.toLocal) (B.image F.toLocal) (ffe_maps F g) ↔ IsOrderIso A B g := by
  exact std_order_frame F ha hb g

open Classical in
/-- If `S` is nonempty (`hS`), then fixing the points of `extPts (S.image F.toLocal)` and applying `ffe_maps F g` elsewhere equals conjugating by `ffe_maps F` the function that fixes the points of `extPts S` and applies `g` elsewhere. -/
theorem ffe_finish_adjust_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (g : P → P) :
    (fun x => if x ∈ extPts (S.image F.toLocal) then x else ffe_maps F g x) =
      ffe_maps F (fun x => if x ∈ extPts S then x else g x) := by
  exact std_finish_adjust_frame F hS g

theorem ffe_finishCorr_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (g : P → P) (A : Finset P) (hA : ∀ x ∈ A, OnSEC S x) :
    IsFinishCorr (S.image F.toLocal) (ffe_maps F g) (A.image F.toLocal) ↔
      IsFinishCorr S g A := by
  exact std_finishCorr_frame F hS g A hA

theorem ffe_finish_outputs_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (x y : P) :
    (∃ g, IsFinishCorr (S.image F.toLocal) g (finishSet (S.image F.toLocal)) ∧
      g (F.toLocal x) = F.toLocal y) ↔ ∃ g, IsFinishCorr S g (finishSet S) ∧ g x = y := by
  exact std_finish_outputs_frame F hS x y

/-- Bi-aperiodicity is invariant under similarity frames on Valid sets. -/
theorem ffe_biAperiodic_frame (F : Frame) {T : Finset P} (hT : IsValid T) :
    IsBiAperiodic (T.image F.toLocal) ↔ IsBiAperiodic T := by
  have hn := isValid_nonempty hT
  unfold IsBiAperiodic IsAperiodic
  rw [period_frame F hn hT.2.1, Finset.card_image_of_injective _ (frame_injective F),
    fc_alphaMin F hn hT.2.1, fc_betaMin F hn hT.2.1]
  by_cases hd : 0 < F.R.det <;> simp [hd, eq_comm]

theorem ffe_reach_frame (F : Frame) {T : Finset P} (hT : IsValid T) {p z : P} (hp : p ∈ T)
    (hz : z ≠ center T) :
    Reachable (T.image F.toLocal) (F.toLocal p) (F.toLocal z) ↔ Reachable T p z := by
  classical
  unfold Reachable
  rw [center_frame F (isValid_nonempty hT), ← Finset.image_erase (frame_injective F)]
  exact sameSector_frame F _ _ _ _ (ft_ne_center hT hp) hz
    (fun e he => ft_ne_center hT (Finset.mem_of_mem_erase he))

theorem ffe_cand_frame (F : Frame) {S T Pr : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    (hT : IsValid T) (hPr : Pr ⊆ T) (hsec : ∀ t ∈ T, OnSEC S t) (hc : center T = center S)
    (q : P) :
    FiveUniCand (S.image F.toLocal) (T.image F.toLocal) (Pr.image F.toLocal) (F.toLocal q) ↔
      FiveUniCand S T Pr q := by
  classical
  unfold FiveUniCand
  simp only [ffe_mem_image F, Finset.forall_mem_image, (frame_injective F).ne_iff,
    antipode_frame F hS]
  apply and_congr_right
  intro hq
  have hz : antipode S q ≠ center T := by
    rw [hc]
    exact fc_sec_ne hr (antipode_onSEC (hsec q hq))
  exact forall₂_congr fun p hp => and_congr_right fun _ => ffe_reach_frame F hT (hPr hp) hz

theorem ffe_uniPt_frame (F : Frame) {S T Pr : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    (hT : IsValid T) (hPr : Pr ⊆ T) (hsec : ∀ t ∈ T, OnSEC S t) (hc : center T = center S)
    (z : P) :
    FiveUniFinishPt (S.image F.toLocal) (T.image F.toLocal) (Pr.image F.toLocal) (F.toLocal z) ↔
      FiveUniFinishPt S T Pr z := by
  have hcand := ffe_cand_frame F hS hr hT hPr hsec hc
  have hn := isValid_nonempty hT
  unfold FiveUniFinishPt
  constructor
  · rintro ⟨q', hq, he, hmin⟩
    obtain ⟨q, rfl⟩ : ∃ q, F.toLocal q = q' := ⟨F.toGlobal q', F.toLocal_toGlobal q'⟩
    have hq0 := (hcand q).1 hq
    refine ⟨q, hq0, frame_injective F (he.trans (antipode_frame F hS q)), fun q₁ hq₁ => ?_⟩
    have h := hmin (F.toLocal q₁) ((hcand q₁).2 hq₁)
    rwa [mu_frame F hn hT.2.1 hq0.1, mu_frame F hn hT.2.1 hq₁.1] at h
  · rintro ⟨q, hq, hz, hmin⟩
    refine ⟨F.toLocal q, (hcand q).2 hq, by rw [hz, antipode_frame F hS], fun q₂ hq₂ => ?_⟩
    obtain ⟨q₁, rfl⟩ : ∃ q₁, F.toLocal q₁ = q₂ := ⟨F.toGlobal q₂, F.toLocal_toGlobal q₂⟩
    have hq₁ := (hcand q₁).1 hq₂
    rw [mu_frame F hn hT.2.1 hq.1, mu_frame F hn hT.2.1 hq₁.1]
    exact hmin q₁ hq₁

theorem ffe_biCase_frame (F : Frame) {T Pr : Finset P} (hT : IsValid T) (hPr : Pr ⊆ T) :
    FiveBiFinishCase (T.image F.toLocal) (Pr.image F.toLocal) ↔ FiveBiFinishCase T Pr := by
  classical
  have hn := isValid_nonempty hT
  have hC := hT.2.1
  unfold FiveBiFinishCase
  rw [ffe_biAperiodic_frame F hT, Finset.card_image_of_injective _ (frame_injective F)]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr
  · simp only [Finset.forall_mem_image]
    exact forall₂_congr fun x hx => forall₂_congr fun y hy =>
      not_congr (ffe_consecutive_frame F hC (hPr hx) (hPr hy))
  · simp only [Finset.forall_mem_image]
    exact forall₂_congr fun x hx => forall₂_congr fun y hy => by
      rw [ffe_consecutive_frame F hC hx hy, mu_frame F hn hC hx, mu_frame F hn hC hy,
        ffe_satisfied_frame F hT hx, ffe_satisfied_frame F hT hy]

theorem ffe_finishSet5_frame (F : Frame) {S : Finset P} (hS : IsValid S) :
    finishSet5 (S.image F.toLocal) = (finishSet5 S).image F.toLocal := by
  classical
  have hS' := isValid_nonempty hS
  have hr := ffe_rad_pos hS
  have hrel := (std_principalReloc_spec hS).1
  have hv : IsValid (extPts S ∪ principalReloc S) := (std_relocation_valid hS hrel).1
  have hPr : principalReloc S ⊆ extPts S ∪ principalReloc S := Finset.subset_union_right
  have hsec : ∀ t ∈ extPts S ∪ principalReloc S, OnSEC S t := isRelocation_onSEC hrel
  have hc : center (extPts S ∪ principalReloc S) = center S :=
    (ft_center_radius hS' Finset.subset_union_left hsec).1
  have hcand := ffe_cand_frame F hS' hr hv hPr hsec hc
  have hex : (∃ q, FiveUniCand (S.image F.toLocal) ((extPts S ∪ principalReloc S).image F.toLocal)
      ((principalReloc S).image F.toLocal) q) ↔
      ∃ q, FiveUniCand S (extPts S ∪ principalReloc S) (principalReloc S) q := by
    constructor
    · rintro ⟨q', hq⟩
      obtain ⟨q, rfl⟩ : ∃ q, F.toLocal q = q' := ⟨F.toGlobal q', F.toLocal_toGlobal q'⟩
      exact ⟨q, (hcand q).1 hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨_, (hcand q).2 hq⟩
  unfold finishSet5
  dsimp only
  simp only [std_principalReloc_frame F hS, extPts_frame F hS', ← Finset.image_union]
  simp only [Finset.card_image_of_injective _ (frame_injective F), ffe_uniAperiodic_frame F hv,
    hex, ffe_biCase_frame F hv hPr, ffe_finishSet_frame F hS]
  by_cases h1 : S.card = 5 ∧ IsUniAperiodic (extPts S ∪ principalReloc S) ∧
      (principalReloc S).card = 1 ∧
      ∃ q, FiveUniCand S (extPts S ∪ principalReloc S) (principalReloc S) q
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact ffe_guard_frame (ffe_frameEquiv F) (ffe_uniPt_frame F hS' hr hv hPr hsec hc)
      (fun q => {q}) (fun q => {q}) (fun Q => Q.image F.toLocal)
      (fun q => (Finset.image_singleton _ _).symm) (finishSet S)
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : S.card = 5 ∧ FiveBiFinishCase (extPts S ∪ principalReloc S) (principalReloc S)
    · rw [ite_eq_left h2, ite_eq_left h2]
      simpa only [ffe_sets_apply, id_eq, extPts_frame F hS', ← Finset.image_union] using
        ffe_guard_frame (ffe_sets F) (fun Q => by
          simpa only [ffe_sets_apply, extPts_frame F hS'] using ffe_pairFinish_frame F hS Q)
          id id (fun Q => Q.image F.toLocal) (ffe_sets_apply F) (finishSet S)
    · rw [ite_eq_right h2, ite_eq_right h2]

theorem ffe_finishSet5_sec {S : Finset P} (hS : IsValid S) :
    ∀ x ∈ finishSet5 S, OnSEC S x := by
  classical
  have hs := isRelocation_onSEC (std_principalReloc_spec hS).1
  intro x hx
  unfold finishSet5 at hx
  dsimp only at hx
  split_ifs at hx with h1 hu h2 hp
  · obtain rfl := Finset.mem_singleton.1 hx
    obtain ⟨q, hq, hz, -⟩ := Classical.choose_spec hu.exists
    rw [hz]
    exact antipode_onSEC (hs q hq.1)
  · exact finishSet_onSEC hS x hx
  · exact isRelocation_onSEC (Classical.choose_spec hp.exists).1 x (Finset.mem_union_right _ hx)
  · exact finishSet_onSEC hS x hx
  · exact finishSet_onSEC hS x hx

theorem ffe_outputs5_frame (F : Frame) {S : Finset P} (hS : IsValid S) (x y : P) :
    (∃ g, IsFinishCorr (S.image F.toLocal) g (finishSet5 (S.image F.toLocal)) ∧
      g (F.toLocal x) = F.toLocal y) ↔ ∃ g, IsFinishCorr S g (finishSet5 S) ∧ g x = y := by
  rw [ffe_finishSet5_frame F hS]
  constructor
  · rintro ⟨g', h, he⟩
    obtain ⟨g, rfl⟩ := (ffe_maps F).surjective g'
    rw [ffe_maps_apply] at he
    exact ⟨g, (ffe_finishCorr_frame F hS g _ (ffe_finishSet5_sec hS)).1 h, frame_injective F he⟩
  · rintro ⟨g, h, rfl⟩
    exact ⟨ffe_maps F g, (ffe_finishCorr_frame F hS g _ (ffe_finishSet5_sec hS)).2 h,
      ffe_maps_apply F g x⟩

/-- The finish rule for `n = 5` commutes with similarities on Valid and Ready sets. -/
theorem finishEquivariant_fiveFinish : FinishEquivariant fiveFinish := by
  intro F S x hS _ _
  unfold fiveFinish
  exact ffe_guard_frame (ffe_frameEquiv F) (ffe_outputs5_frame F hS x)
    id id F.toLocal (fun _ => rfl) x

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
