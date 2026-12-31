module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdRadPos
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdClassSubset
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdFootsetFrame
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
# Uniform circle formation in ASYNC, five robots: the walkers commute with similarities

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75). Subtask of #731.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform Thm 5.4.3 p. 73, walkers for `n = 5` (`fiveWalker`) commute with similarities | `walkerEquivariant_fiveWalker` | PROVED |

The proof follows `walkerEquivariant_stdWalker`: footprints, `mu`, analogy classes, `pickClass`,
`Satisfied`, `Antipodal`, `Reachable` (also at antipodes), `Consecutive`, Uni- and Bi-aperiodicity and
the set `antipodalPts` are similarity invariant, so each of the four new cases of
`walkersOnSEC5` and the `walkersOnSEC` fallback commute with the frame. The invariance lemmas needed
are the private `fiveq_*` helpers; `fiveq_walkersOnSEC_frame` applies `std_walkersOnSEC_frame` of
`AsyncCircleStdEquivariant.lean`, and several others apply shared `ucf_*` lemmas.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The equivalence on points induced by a frame `F`: forward by `F.toLocal` and backward by `F.toGlobal`, with the two round trips supplied by `Frame.toGlobal_toLocal` and `Frame.toLocal_toGlobal`. -/
noncomputable def fiveq_frameEquiv (F : Frame) : P ≃ P where
  toFun := F.toLocal
  invFun := F.toGlobal
  left_inv := F.toGlobal_toLocal
  right_inv := F.toLocal_toGlobal

/-- The equivalence on finite sets of points induced by `F`, obtained from `fiveq_frameEquiv F` by `Equiv.finsetCongr`. -/
noncomputable def fiveq_sets (F : Frame) : Finset P ≃ Finset P :=
  (fiveq_frameEquiv F).finsetCongr

/-- Applying `fiveq_sets F` to a finite set `S` is the image of `S` under `F.toLocal`. -/
private theorem fiveq_sets_apply (F : Frame) (S : Finset P) :
    fiveq_sets F S = S.image F.toLocal := by
  classical
  ext x
  simp [fiveq_sets, fiveq_frameEquiv, Equiv.finsetCongr, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨F.toGlobal x, hx, F.toLocal_toGlobal x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [F.toGlobal_toLocal] using hy

/-- The equivalence on maps `P → P` induced by `F`, obtained by applying `Equiv.arrowCongr` to `fiveq_frameEquiv F` in both the domain and the codomain. -/
noncomputable def fiveq_maps (F : Frame) : (P → P) ≃ (P → P) :=
  Equiv.arrowCongr (fiveq_frameEquiv F) (fiveq_frameEquiv F)

/-- Conjugating a map `g` by the frame commutes with `F.toLocal`: evaluating the conjugated map at `F.toLocal x` gives `F.toLocal (g x)`. -/
private theorem fiveq_maps_apply (F : Frame) (g : P → P) (x : P) :
    fiveq_maps F g (F.toLocal x) = F.toLocal (g x) := by
  change F.toLocal (g (F.toGlobal (F.toLocal x))) = _
  rw [F.toGlobal_toLocal]

/-- A valid finite set `S` has positive radius: validity supplies a point of `S` and a second point of `S` distinct from it, to which `radius_pos` applies. -/
private theorem fiveq_rad_pos {S : Finset P} (h : IsValid S) : 0 < radius S :=
  ucf_rad_pos h

/-- Thin application of the shared `ucf_footSet_frame` (`Shared/StdFootsetFrame.lean`). -/
private theorem fiveq_footSet_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    footSet (S.image F.toLocal) = (footSet S).image F.toLocal :=
  ucf_footSet_frame F hS

/-- Movability of `C` relative to a nonempty, non-co-radial set `S` is preserved under the frame `F`: `IsMovable` holds for the `F.toLocal`-images of `S` and `C` if and only if it holds for `S` and `C` themselves. -/
private theorem fiveq_movable_frame (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (hc : ¬ IsCoRadial S) (C : Finset P) :
    IsMovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsMovable S C :=
  ucf_movable_frame F hS hc C

/-- Reachability of the target of a point `x ∈ S` is preserved under the frame `F`, when `S` is valid and every point of `S` lies on its smallest enclosing circle (`hSEC`): `Reachable` holds for the images of `S`, `x` and the target if and only if it holds for `S`, `x` and the target themselves. -/
private theorem fiveq_reachable_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) {x : P} (hx : x ∈ S) :
    Reachable (S.image F.toLocal) (F.toLocal x) (target (S.image F.toLocal) (F.toLocal x)) ↔
      Reachable S x (target S x) :=
  ucf_reachable_frame F hS hSEC hx

/-- Thin application of the shared `ucf_satisfied_frame` (`Shared/StdSatisfiedFrame.lean`). -/
private theorem fiveq_satisfied_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    {x : P} (hx : x ∈ S) :
    Satisfied (S.image F.toLocal) (F.toLocal x) ↔ Satisfied S x :=
  ucf_satisfied_frame F hS hx

/-- Improvability of a class `C` relative to a valid set `S` whose points all lie on the smallest enclosing circle (`hSEC`) is preserved under the frame `F`, via the frame-invariance of movability, satisfaction and reachability. -/
private theorem fiveq_improvable_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) (C : Finset P) :
    IsImprovable (S.image F.toLocal) (C.image F.toLocal) ↔ IsImprovable S C := by
  exact ucf_improvable_frame F C (fiveq_movable_frame F (isValid_nonempty hS) hS.2.1 C)
    (fun x hx => fiveq_satisfied_frame F hS hx) (fun x hx => fiveq_reachable_frame F hS hSEC hx)

/-- Lockedness of a valid set `S` whose points all lie on the smallest enclosing circle (`hSEC`) is preserved under the frame `F`, via the frame-invariance of improvability. -/
private theorem fiveq_locked_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) :
    IsLocked (S.image F.toLocal) ↔ IsLocked S :=
  ucf_locked_frame F (isValid_nonempty hS) hS.2.1 (fiveq_improvable_frame F hS hSEC)

/-- Thin application of the shared `ucf_cwNext_refl_iff` (`Shared/StdNextReflIff.lean`). -/
private theorem fiveq_next_refl_iff (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S)
    (hd : ¬ 0 < F.R.det) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    cwNext (S.image F.toLocal) (F.toLocal y) = F.toLocal x ↔ cwNext S x = y :=
  ucf_cwNext_refl_iff F hC hd hx hy

/-- Thin application of the shared `ucf_consecutive_frame` (`Shared/StdConsecutiveFrame.lean`). -/
private theorem fiveq_consecutive_frame (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    Consecutive (S.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ Consecutive S x y :=
  ucf_consecutive_frame F hC hx hy

/-- Thin application of the shared `std_walkersOnSEC_frame` (`AsyncCircleStdEquivariant.lean`). -/
private theorem fiveq_walkersOnSEC_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ y ∈ S, OnSEC S y) :
    walkersOnSEC (S.image F.toLocal) = (walkersOnSEC S).image F.toLocal :=
  std_walkersOnSEC_frame F hS hSEC

private theorem fiveq_mem_image (F : Frame) {S : Finset P} {x : P} :
    F.toLocal x ∈ S.image F.toLocal ↔ x ∈ S :=
by
  classical
  simp [Finset.mem_image, (frame_injective F).eq_iff]

/-- Thin application of the shared `ucf_antipodal_frame` (`Shared/StdAntipodalFrame.lean`). -/
private theorem fiveq_antipodal_frame (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (x y : P) :
    Antipodal (S.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ Antipodal S x y :=
  ucf_antipodal_frame F hS x y

/-- Thin application of the shared `ucf_uniAperiodic_frame` (`Shared/StdUniaperiodicFrame.lean`). -/
private theorem fiveq_uniAperiodic_frame (F : Frame) {T : Finset P} (hT : IsValid T) :
    IsUniAperiodic (T.image F.toLocal) ↔ IsUniAperiodic T :=
  ucf_uniAperiodic_frame F hT

private theorem fiveq_filter_image (F : Frame) (T : Finset P) (p q : P → Prop)
    {ip : DecidablePred p} {iq : DecidablePred q}
    (h : ∀ x ∈ T, q (F.toLocal x) ↔ p x) :
    (T.image F.toLocal).filter q = (T.filter p).image F.toLocal := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hq⟩
    exact ⟨x, ⟨hx, (h x hx).1 hq⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (h x hx).2 hp⟩

private theorem fiveq_biAperiodic_frame (F : Frame) {T : Finset P} (hT : IsValid T) :
    IsBiAperiodic (T.image F.toLocal) ↔ IsBiAperiodic T := by
  have hn := isValid_nonempty hT
  unfold IsBiAperiodic IsAperiodic
  rw [period_frame F hn hT.2.1, Finset.card_image_of_injective _ (frame_injective F),
    fc_alphaMin F hn hT.2.1, fc_betaMin F hn hT.2.1]
  by_cases hd : 0 < F.R.det <;> simp [hd, eq_comm]

private theorem fiveq_reach_antipode_frame (F : Frame) {T : Finset P} (hT : IsValid T)
    (hsec : ∀ y ∈ T, OnSEC T y) {x y : P} (hx : x ∈ T) (hy : y ∈ T) :
    Reachable (T.image F.toLocal) (F.toLocal x) (antipode (T.image F.toLocal) (F.toLocal y)) ↔
      Reachable T x (antipode T y) := by
  have hr := ft_radius_pos hT
  have hn : T.Nonempty := ⟨x, hx⟩
  unfold Reachable
  rw [antipode_frame F hn, center_frame F hn, ← Finset.image_erase (frame_injective F)]
  exact sameSector_frame F _ _ _ _ (fc_sec_ne hr (hsec x hx))
    (fc_sec_ne hr (antipode_onSEC (hsec y hy)))
    (fun e he => fc_sec_ne hr (hsec e (Finset.mem_of_mem_erase he)))

private theorem fiveq_antipodalPts_frame (F : Frame) {T : Finset P} (hn : T.Nonempty) :
    antipodalPts (T.image F.toLocal) = (antipodalPts T).image F.toLocal := by
  unfold antipodalPts
  refine fiveq_filter_image F T _ _ (fun x _ => ?_)
  rw [Finset.exists_mem_image]
  exact exists_congr fun y => and_congr_right fun _ => fiveq_antipodal_frame F hn x y

private theorem fiveq_walkersOnSEC5_frame (F : Frame) {T : Finset P} (hT : IsValid T)
    (hsec : ∀ y ∈ T, OnSEC T y) :
    walkersOnSEC5 (T.image F.toLocal) = (walkersOnSEC5 T).image F.toLocal := by
  have hn := isValid_nonempty hT
  have hC := hT.2.1
  have hi := frame_injective F
  have hA := fiveq_antipodalPts_frame F hn
  have hAT : antipodalPts T ⊆ T := Finset.filter_subset _ _
  have hcard : (T.image F.toLocal).card = T.card := Finset.card_image_of_injective _ hi
  have hAc : (antipodalPts (T.image F.toLocal)).card = (antipodalPts T).card := by
    rw [hA, Finset.card_image_of_injective _ hi]
  have hbi : FiveBiWalkerCase (T.image F.toLocal) ↔ FiveBiWalkerCase T := by
    unfold FiveBiWalkerCase
    rw [fiveq_biAperiodic_frame F hT,
      fiveq_filter_image F T (Satisfied T) (Satisfied (T.image F.toLocal))
        (fun x hx => fiveq_satisfied_frame F hT hx),
      Finset.card_image_of_injective _ hi]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    rw [Finset.exists_mem_image]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    rw [Finset.exists_mem_image]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [hi.ne_iff, mu_frame F hn hC hx, mu_frame F hn hC hy, fiveq_antipodal_frame F hn]
  unfold walkersOnSEC5
  rw [hcard, fiveq_uniAperiodic_frame F hT, hAc, hbi, fiveq_walkersOnSEC_frame F hT hsec, hA]
  by_cases h1 : T.card = 5 ∧ IsUniAperiodic T
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : antipodalPts T = ∅
    · rw [ite_eq_left (Finset.image_eq_empty.2 h2), ite_eq_left h2]
      refine pickClass_frame F hn hC _ _ (fun x0 _ => ?_)
      have hc : analogyClass T x0 ⊆ T := by unfold analogyClass; exact Finset.filter_subset _ _
      rw [fiveq_movable_frame F hn hC]
      apply and_congr_right
      intro _
      rw [Finset.exists_mem_image]
      refine exists_congr fun x => and_congr_right fun hx => ?_
      rw [Finset.exists_mem_image]
      refine exists_congr fun y => and_congr_right fun hy => ?_
      rw [hi.ne_iff, fiveq_reach_antipode_frame F hT hsec (hc hx) hy]
    rw [ite_eq_right (mt Finset.image_eq_empty.1 h2), ite_eq_right h2]
    by_cases h3 : (antipodalPts T).card = 2
    · rw [ite_eq_left h3, ite_eq_left h3]
      refine fiveq_filter_image F T _ _ (fun x hx => ?_)
      rw [fiveq_mem_image]
      apply and_congr_right
      intro _
      rw [Finset.forall_mem_image]
      exact forall₂_congr fun y hy => fiveq_consecutive_frame F hC hx (hAT hy)
    rw [ite_eq_right h3, ite_eq_right h3]
    by_cases h4 : (antipodalPts T).card = 4
    · rw [ite_eq_left h4, ite_eq_left h4]
      exact (Finset.image_sdiff T (antipodalPts T) hi).symm
    rw [ite_eq_right h4, ite_eq_right h4]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h5 : T.card = 5 ∧ FiveBiWalkerCase T
  · rw [ite_eq_left h5, ite_eq_left h5]
    refine fiveq_filter_image F T _ _ (fun x hx => ?_)
    rw [fiveq_mem_image]
    apply and_congr_right
    intro _
    rw [Finset.exists_mem_image]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [hi.ne_iff, mu_frame F hn hC hy, mu_frame F hn hC hx]
  rw [ite_eq_right h5, ite_eq_right h5]

/-- The walkers for `n = 5` commute with similarities on Valid sets. -/
theorem walkerEquivariant_fiveWalker : WalkerEquivariant fiveWalker := by
  intro F S hS
  have ⟨hv, hr⟩ := std_footSet_valid hS
  have hn := isValid_nonempty hS
  unfold fiveWalker
  rw [fiveq_footSet_frame F hn, fiveq_walkersOnSEC5_frame F hv hr]
  refine fiveq_filter_image F S _ _ (fun x _ => ?_)
  rw [foot_frame F hn, fiveq_mem_image]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
