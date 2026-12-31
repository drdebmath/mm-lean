module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssThetaEqCw
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupTssEqOfCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssGapLtPi
public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssPtExt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SecFrame

@[expose] public section

/-!
# Symmetries of all-SEC sets and of relocations

Source: [Flocchini2017Uniform] (arXiv version), §4.1, Proposition 4.1.4 (analogous points of a set
on SEC are related by a rotation or a reflection of the set) and the relocation definitions
(pp. 22-23, 29). Subtask of #1100 (Prop. 4.1.22).

| Source | Lean name | Status |
| --- | --- | --- |
| Prop. 4.1.4, rotations | `tss_symm_of_alpha` | PROVED |
| Prop. 4.1.4, reflections | `tss_symm_of_beta` | PROVED |
| Prop. 4.1.4, analogous points | `tss_symm_of_mu` | PROVED |
| a symmetry fixing `E(S)` that maps one relocation to a relocation maps all relocations to relocations | `tss_reloc_image` | PROVED |
| ... and fixes the principal relocation | `tss_principal_image` | PROVED |

Proof notes. Part (1) follows the circle-isometry argument of `AsyncManyLinkGeometry` /
`AsyncManyLinkLockedOrbit`, with the frames and the same-`α` theorem shared in `Shared/SecFrame`
(`ucf_same_alpha`), and private `tss_` helpers: the rotation (reflection) about the centre
carrying `x` to `y` maps `A` to a set on the same circle with the same `α`-sequence at `y`, and the
clockwise gaps (all below `π`, `A` is not a Half-disk) rebuild the set. For `μ`, `β = α.reverse`.
Part (2): `F` fixes `E(S)`, hence (same SED) the centre and has scale `1`; it preserves main
sectors (`sameSector_frame`). "Same main sector" is an equivalence on points off the rays of
`E(S)` (`tss_trans`, via sector starts `fr_sameSector_start`, `fr_sameSector_of`). The map
`z ↦ F(f_{R'}(f_R⁻¹(F⁻¹(f_{F(R)} z))))` is a relocation map with image `F(R')`.
Part (3): `F(P)` is a relocation by (2); its points are midpoints in `F(E ∪ P)` (`alphaSeq_frame`,
`betaSeq_frame`), so it is principal and `fr_principalReloc_unique` gives `F(P) = P`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Part (1): circle isometries (copied from `AsyncManyLinkGeometry`, `AsyncManyLinkLockedOrbit`) -/


/-- If `A'` and `A` have the same centre, are both non-co-radial and not half-disks, all their points lie at distance `ρ` from `center A`, have the same cardinality, at least two points, share the base point `y` (`y ∈ A` and `y ∈ A'`), and `alphaSeq A' y = alphaSeq A y`, then `A' = A`. Thin application of `ucf_same_alpha` (`Shared/SecFrame`). -/
private theorem tss_same_alpha {A A' : Finset P} {y : P} {ρ : ℝ} (hc : center A' = center A)
    (hCA : ¬ IsCoRadial A) (hCA' : ¬ IsCoRadial A') (hHA : ¬ IsHalfDisk A)
    (hHA' : ¬ IsHalfDisk A') (hrA : ∀ z ∈ A, ‖z - center A‖ = ρ)
    (hrA' : ∀ z ∈ A', ‖z - center A‖ = ρ) (hcard : A'.card = A.card) (h2 : 2 ≤ A.card)
    (hy : y ∈ A) (hy' : y ∈ A') (hal : alphaSeq A' y = alphaSeq A y) : A' = A :=
  ucf_same_alpha hc hCA hCA' hHA hHA' hrA hrA' hcard h2 hy hy' hal

/-- The frame `z ↦ c + R (z - c)` of an orthogonal matrix `R`, with unit scale. -/
noncomputable abbrev tssFrame (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : R.transpose * R = 1) : Frame :=
  secFrame c R hR

/-- The local coordinates of `z` under the frame `tssFrame c R hR`, where `hR : R.transpose * R = 1` says `R` is orthogonal, are `c + WithLp.toLp 2 (R.mulVec (z - c).ofLp)`: `R` rotates the coordinate vector of `z - c`, with no scaling. -/
private theorem tssFrame_apply (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1)
    (z : P) : (tssFrame c R hR).toLocal z = c + WithLp.toLp 2 (R.mulVec (z - c).ofLp) := by
  have hRR : R * R.transpose = 1 := mul_eq_one_comm.mp hR
  rw [toLocal_eq_linF]
  apply WithLp.ofLp_injective
  simp only [linF, tssFrame, secFrame, LinearMap.coe_mk, AddHom.coe_mk, one_smul, WithLp.ofLp_sub,
    WithLp.ofLp_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hRR,
    Matrix.one_mulVec]
  abel

/-- The first coordinate of `(tssFrame c R hR).toLocal z` is `c.ofLp 0` plus the first row of `R` applied to the coordinate differences `(z.ofLp 0 - c.ofLp 0, z.ofLp 1 - c.ofLp 1)`. Here `hR : R.transpose * R = 1` says `R` is orthogonal. -/
private theorem tssFrame_apply0 (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1)
    (z : P) : ((tssFrame c R hR).toLocal z).ofLp 0 =
      c.ofLp 0 + (R 0 0 * (z.ofLp 0 - c.ofLp 0) + R 0 1 * (z.ofLp 1 - c.ofLp 1)) := by
  rw [tssFrame_apply]
  simp

/-- The second coordinate of `(tssFrame c R hR).toLocal z` is `c.ofLp 1` plus the second row of `R` applied to the coordinate differences `(z.ofLp 0 - c.ofLp 0, z.ofLp 1 - c.ofLp 1)`. Here `hR : R.transpose * R = 1` says `R` is orthogonal. -/
private theorem tssFrame_apply1 (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1)
    (z : P) : ((tssFrame c R hR).toLocal z).ofLp 1 =
      c.ofLp 1 + (R 1 0 * (z.ofLp 0 - c.ofLp 0) + R 1 1 * (z.ofLp 1 - c.ofLp 1)) := by
  rw [tssFrame_apply]
  simp

/-- The frame `tssFrame c R hR` fixes its centre `c`: `(tssFrame c R hR).toLocal c = c`, for any orthogonal `R` (`hR : R.transpose * R = 1`). -/
private theorem tssFrame_center (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : R.transpose * R = 1) : (tssFrame c R hR).toLocal c = c := by
  rw [tssFrame_apply, sub_self]
  simp

/-- Two points `a` and `b` of `P` with equal first coordinates (`a.ofLp 0 = b.ofLp 0`) and equal second coordinates (`a.ofLp 1 = b.ofLp 1`) are equal. -/
private theorem tss_pt_ext {a b : P} (h0 : a.ofLp 0 = b.ofLp 0) (h1 : a.ofLp 1 = b.ofLp 1) :
    a = b :=
  ucf_pt_ext h0 h1

/-- The rotation carrying `u` to `w` (`|u| = |w| ≠ 0`). -/
noncomputable abbrev tssRot (u w : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  secRot u w

/-- The reflection carrying `u` to `w` (`|u| = |w| ≠ 0`). -/
noncomputable abbrev tssRef (u w : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  secRef u w

/-- The rotation matrix `tssRot u w` is orthogonal, `(tssRot u w).transpose * tssRot u w = 1`, provided `dot u u ≠ 0` (so the division by `dot u u` in `tssRot` is legitimate) and `dot w w = dot u u` (so `u` and `w` have the same length). -/
private theorem tssRot_orth {u w : P} (hs : dot u u ≠ 0) (hw : dot w w = dot u u) :
    (tssRot u w).transpose * tssRot u w = 1 := by
  have key : dot u w ^ 2 + cross u w ^ 2 = dot u u * dot u u := by
    have h : dot u w ^ 2 + cross u w ^ 2 = dot u u * dot w w := by simp only [dot, cross]; ring
    rw [h, hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tssRot, secRot, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith

/-- The reflection matrix `tssRef u w` is orthogonal, `(tssRef u w).transpose * tssRef u w = 1`, provided `dot u u ≠ 0` (so the division by `dot u u` in `tssRef` is legitimate) and `dot w w = dot u u` (so `u` and `w` have the same length). -/
private theorem tssRef_orth {u w : P} (hs : dot u u ≠ 0) (hw : dot w w = dot u u) :
    (tssRef u w).transpose * tssRef u w = 1 := by
  have key : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) ^ 2 +
      (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) ^ 2 = dot u u * dot u u := by
    have h : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) ^ 2 +
        (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) ^ 2 = dot u u * dot w w := by
      simp only [dot]; ring
    rw [h, hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tssRef, secRef, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith

private theorem tssRot_det {u w : P} (hs : dot u u ≠ 0) (hw : dot w w = dot u u) :
    0 < (tssRot u w).det := by
  have key : dot u w ^ 2 + cross u w ^ 2 = dot u u * dot u u := by
    have h : dot u w ^ 2 + cross u w ^ 2 = dot u u * dot w w := by simp only [dot, cross]; ring
    rw [h, hw]
  rw [tssRot, secRot, Matrix.det_fin_two_of]
  have : dot u w / dot u u * (dot u w / dot u u) - -(cross u w / dot u u) * (cross u w / dot u u)
      = 1 := by field_simp; linarith
  rw [this]; norm_num

private theorem tssRef_det {u w : P} (hs : dot u u ≠ 0) (hw : dot w w = dot u u) :
    ¬ 0 < (tssRef u w).det := by
  have key : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) ^ 2 +
      (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) ^ 2 = dot u u * dot u u := by
    have h : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) ^ 2 +
        (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) ^ 2 = dot u u * dot w w := by
      simp only [dot]; ring
    rw [h, hw]
  rw [tssRef, secRef, Matrix.det_fin_two_of]
  have : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) / dot u u *
      -((u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) / dot u u) -
      (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) / dot u u *
      ((u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) / dot u u) = -1 := by
    field_simp; linarith
  rw [this]; norm_num

private theorem tssRot_apply {c x y : P} (hs : dot (x - c) (x - c) ≠ 0)
    (hw : dot (y - c) (y - c) = dot (x - c) (x - c)) :
    (tssFrame c (tssRot (x - c) (y - c)) (tssRot_orth hs hw)).toLocal x = y := by
  apply tss_pt_ext
  · rw [tssFrame_apply0]
    simp only [tssRot, secRot, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    simp only [dot, cross, PiLp.sub_apply]
    ring
  · rw [tssFrame_apply1]
    simp only [tssRot, secRot, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    simp only [dot, cross, PiLp.sub_apply]
    ring

private theorem tssRef_apply {c x y : P} (hs : dot (x - c) (x - c) ≠ 0)
    (hw : dot (y - c) (y - c) = dot (x - c) (x - c)) :
    (tssFrame c (tssRef (x - c) (y - c)) (tssRef_orth hs hw)).toLocal x = y := by
  apply tss_pt_ext
  · rw [tssFrame_apply0]
    simp only [tssRef, secRef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    simp only [dot, PiLp.sub_apply]
    ring
  · rw [tssFrame_apply1]
    simp only [tssRef, secRef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    simp only [dot, PiLp.sub_apply]
    ring

/-- On SEC, a frame fixing the centre and carrying `x` to `y` with the right `α`-sequence at
`y` maps the set onto itself. -/
private theorem tss_close {A : Finset P} (hA : IsValid A) (hsec : ∀ z ∈ A, OnSEC A z) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1)
    (hFx : (tssFrame (center A) R hR).toLocal x = y)
    (hal : alphaSeq (A.image (tssFrame (center A) R hR).toLocal) y = alphaSeq A y) :
    A.image (tssFrame (center A) R hR).toLocal = A := by
  have hne : A.Nonempty := ⟨x, hx⟩
  have hC := hA.2.1
  have hH := hA.2.2.1
  set F := tssFrame (center A) R hR with hF
  have hcc : F.toLocal (center A) = center A := tssFrame_center _ _ _
  have hcF : center (A.image F.toLocal) = center A := by rw [center_frame F hne, hcc]
  have hd : ∀ z, ‖F.toLocal z - center A‖ = ‖z - center A‖ := by
    intro z
    calc ‖F.toLocal z - center A‖ = dist (F.toLocal z) (F.toLocal (center A)) := by
          rw [hcc, dist_eq_norm]
      _ = ‖z - center A‖ := by
          rw [frame_dist, dist_eq_norm, show F.scale = 1 from rfl, one_mul]
  exact tss_same_alpha (ρ := radius A) hcF hC ((isCoRadial_frame F hne).not.2 hC) hH
    ((isHalfDisk_frame F hne).not.2 hH)
    (fun z hz => by rw [← dist_eq_norm]; exact hsec z hz)
    (fun z hz => by
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
      rw [hd, ← dist_eq_norm]; exact hsec z' hz')
    (Finset.card_image_of_injective _ (frame_injective F)) (by have := hA.1; omega) hy
    (by rw [← hFx]; exact Finset.mem_image_of_mem _ hx) hal

/-- The squared-norm facts for two points of a Valid set on SEC. -/
private theorem tss_norms {A : Finset P} (hA : IsValid A) (hsec : ∀ z ∈ A, OnSEC A z) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) :
    dot (x - center A) (x - center A) ≠ 0 ∧
      dot (y - center A) (y - center A) = dot (x - center A) (x - center A) := by
  have hr := ft_radius_pos hA
  have hxc : x ≠ center A := fc_sec_ne hr (hsec x hx)
  have hnx : ‖x - center A‖ = radius A := by rw [← dist_eq_norm]; exact hsec x hx
  have hny : ‖y - center A‖ = radius A := by rw [← dist_eq_norm]; exact hsec y hy
  refine ⟨?_, ?_⟩
  · rw [← ucf_norm_sq, hnx]; positivity
  · rw [← ucf_norm_sq, ← ucf_norm_sq, hnx, hny]

/-- Equal clockwise angle sequences on SEC give an orientation-preserving symmetry. -/
theorem tss_symm_of_alpha {A : Finset P} (hA : IsValid A) (hsec : ∀ z ∈ A, OnSEC A z) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) (h : alphaSeq A x = alphaSeq A y) :
    ∃ F : Frame, 0 < F.R.det ∧ A.image F.toLocal = A ∧ F.toLocal x = y := by
  obtain ⟨hs, hw⟩ := tss_norms hA hsec hx hy
  have hne : A.Nonempty := ⟨x, hx⟩
  have hFx := tssRot_apply hs hw
  refine ⟨tssFrame (center A) (tssRot (x - center A) (y - center A)) (tssRot_orth hs hw),
    tssRot_det hs hw, ?_, hFx⟩
  refine tss_close hA hsec hx hy _ _ hFx ?_
  have := alphaSeq_frame (tssFrame (center A) (tssRot (x - center A) (y - center A))
    (tssRot_orth hs hw)) hne hA.2.1 hx
  rw [ite_eq_left (show 0 < (tssFrame (center A) _ (tssRot_orth hs hw)).R.det from
    tssRot_det hs hw), hFx] at this
  rw [this, h]

/-- `β^(x) = α^(y)` on SEC gives an orientation-reversing symmetry. -/
theorem tss_symm_of_beta {A : Finset P} (hA : IsValid A) (hsec : ∀ z ∈ A, OnSEC A z) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) (h : betaSeq A x = alphaSeq A y) :
    ∃ F : Frame, ¬ 0 < F.R.det ∧ A.image F.toLocal = A ∧ F.toLocal x = y := by
  obtain ⟨hs, hw⟩ := tss_norms hA hsec hx hy
  have hne : A.Nonempty := ⟨x, hx⟩
  have hFx := tssRef_apply hs hw
  refine ⟨tssFrame (center A) (tssRef (x - center A) (y - center A)) (tssRef_orth hs hw),
    tssRef_det hs hw, ?_, hFx⟩
  refine tss_close hA hsec hx hy _ _ hFx ?_
  have := alphaSeq_frame (tssFrame (center A) (tssRef (x - center A) (y - center A))
    (tssRef_orth hs hw)) hne hA.2.1 hx
  rw [ite_eq_right (show ¬ 0 < (tssFrame (center A) _ (tssRef_orth hs hw)).R.det from
    tssRef_det hs hw), hFx] at this
  rw [this, h]

/-- Prop. 4.1.4: analogous points of a Valid set on SEC are related by a symmetry of the set. -/
theorem tss_symm_of_mu {A : Finset P} (hA : IsValid A) (hsec : ∀ z ∈ A, OnSEC A z) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) (h : mu A x = mu A y) :
    ∃ F : Frame, A.image F.toLocal = A ∧ F.toLocal x = y := by
  have hrot : alphaSeq A x = alphaSeq A y → ∃ F : Frame, A.image F.toLocal = A ∧ F.toLocal x = y :=
    fun h' => by
      obtain ⟨F, -, hF⟩ := tss_symm_of_alpha hA hsec hx hy h'
      exact ⟨F, hF⟩
  have href : betaSeq A x = alphaSeq A y → ∃ F : Frame, A.image F.toLocal = A ∧ F.toLocal x = y :=
    fun h' => by
      obtain ⟨F, -, hF⟩ := tss_symm_of_beta hA hsec hx hy h'
      exact ⟨F, hF⟩
  unfold mu at h
  rcases min_choice (alphaSeq A x) (betaSeq A x) with hmx | hmx <;>
    rcases min_choice (alphaSeq A y) (betaSeq A y) with hmy | hmy <;>
    rw [hmx, hmy] at h
  · exact hrot h
  · apply href
    unfold betaSeq at h ⊢
    rw [h, List.reverse_reverse]
  · exact href h
  · exact hrot (List.reverse_injective h)

/-! ## Part (2): sectors and relocations -/

/-- "Same main sector of `E(S)`" is transitive on points off the rays of `E(S)`. -/
private theorem tss_trans {S : Finset P} (hS : IsValid S) {x y z : P}
    (hx : ∀ e ∈ extPts S, argAt (center S) e ≠ argAt (center S) x)
    (hy : ∀ e ∈ extPts S, argAt (center S) e ≠ argAt (center S) y)
    (hz : ∀ e ∈ extPts S, argAt (center S) e ≠ argAt (center S) z)
    (hxy : SameSector (center S) (extPts S) x y) (hyz : SameSector (center S) (extPts S) y z) :
    SameSector (center S) (extPts S) x z := by
  have hE : ∀ e ∈ extPts S, dist e (center S) = radius S := fun e he => (fc_ext_mem he).2
  have h2 := fr_ext_two hS
  obtain ⟨a, ha⟩ := fr_start_exists (c := center S) (fr_ext_ne (fr_valid_ne hS)) x
  have hay := (fr_sameSector_start hE h2 hx hy hxy a).1 ha
  have haz := (fr_sameSector_start hE h2 hy hz hyz a).1 hay
  have haE : a ∈ extPts S := ha.1
  have hxg := (fr_isStart_iff hE haE (h2 a haE) x).1 ha
  have hzg := (fr_isStart_iff hE haE (h2 a haE) z).1 haz
  rcases le_total (cw (center S) a x) (cw (center S) a z) with h | h
  · exact Or.inl (fr_sameSector_of hE haE (h2 a haE) (hx a haE) h hzg)
  · exact Or.inr (fr_sameSector_of hE haE (h2 a haE) (hz a haE) h hxg)

/-- A frame fixing `E(S)` setwise fixes the centre of `S` and has scale `1`. -/
private theorem tss_fix {S : Finset P} (hS : IsValid S) (F : Frame)
    (hE : (extPts S).image F.toLocal = extPts S) :
    F.toLocal (center S) = center S ∧ F.scale = 1 := by
  have hSn := fr_valid_ne hS
  have hEn : (extPts S).Nonempty := fr_ext_ne hSn
  obtain ⟨hcE, hrE⟩ := ft_center_radius hSn (Finset.Subset.refl (extPts S))
    (fun t ht => (fc_ext_mem ht).2)
  have hc := center_frame F hEn
  rw [hE, hcE] at hc
  have hr := radius_frame F hEn
  rw [hE, hrE] at hr
  have hpos := ft_radius_pos hS
  refine ⟨hc.symm, ?_⟩
  exact mul_right_cancel₀ hpos.ne' (by rw [one_mul]; exact hr.symm)

/-- Such a frame keeps points on `SEC(S)`. -/
private theorem tss_onSEC {S : Finset P} (hS : IsValid S) (F : Frame)
    (hE : (extPts S).image F.toLocal = extPts S) {p : P} (hp : OnSEC S p) :
    OnSEC S (F.toLocal p) := by
  obtain ⟨hc, hsc⟩ := tss_fix hS F hE
  show dist (F.toLocal p) (center S) = radius S
  rw [← hc, frame_dist, hsc, one_mul]; exact hp

/-- Points of `SEC(S)` outside `E(S)` that share a main sector with a point. -/
private theorem tss_gen {S : Finset P} {z p : P} (hp : OnSEC S p)
    (h : SameSector (center S) (extPts S) z p) :
    ∀ e ∈ extPts S, argAt (center S) e ≠ argAt (center S) p :=
  fr_gen_circ hp (fr_sameSector_ne h)

/-- A similarity fixing `E(S)` that maps one relocation of `I(S)` to a relocation maps every
relocation of `I(S)` to a relocation. -/
theorem tss_reloc_image {S : Finset P} (hS : IsValid S) (F : Frame)
    (hE : (extPts S).image F.toLocal = extPts S) {R : Finset P} (hR : IsRelocation S R)
    (hFR : IsRelocation S (R.image F.toLocal)) {R' : Finset P} (hR' : IsRelocation S R') :
    IsRelocation S (R'.image F.toLocal) := by
  obtain ⟨fR, hfR, rfl⟩ := hR
  obtain ⟨fF, hfF, hFeq⟩ := hFR
  obtain ⟨fR', hfR', rfl⟩ := hR'
  set c := center S
  set I := intPts S
  have hr := ft_radius_pos hS
  obtain ⟨hc, -⟩ := tss_fix hS F hE
  have hEc : ∀ e ∈ extPts S, e ≠ c := fun e he => fc_sec_ne hr (fc_ext_mem he).2
  -- transport of sectors by `F`
  have htr : ∀ {p q : P}, OnSEC S p → OnSEC S q → SameSector c (extPts S) p q →
      SameSector c (extPts S) (F.toLocal p) (F.toLocal q) := by
    intro p q hp hq h
    have := (sameSector_frame F c (extPts S) p q (fc_sec_ne hr hp) (fc_sec_ne hr hq) hEc).2 h
    rwa [hc, hE] at this
  -- `F` keeps `SEC(S) \ E(S)`
  have hnotE : ∀ {p : P}, p ∉ extPts S → F.toLocal p ∉ extPts S := by
    intro p hp hFp
    rw [← hE] at hFp
    obtain ⟨e, he, hfe⟩ := Finset.mem_image.1 hFp
    rw [frame_injective F hfe] at he
    exact hp he
  let inv : P → P := Function.invFunOn fR (I : Set P)
  let g : P → P := fun z => F.toLocal (fR' (inv (F.toGlobal (fF z))))
  -- the pieces of the chain
  have hq : ∀ z ∈ I, ∃ w ∈ I, fR w = F.toGlobal (fF z) := by
    intro z hz
    have hm : fF z ∈ (I.image fR).image F.toLocal := by
      rw [hFeq]; exact Finset.mem_image_of_mem _ hz
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 hm
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 hq
    refine ⟨w, hw, ?_⟩
    rw [← hqe, Frame.toGlobal_toLocal, hwe]
  have hinv : ∀ z ∈ I, inv (F.toGlobal (fF z)) ∈ I ∧
      fR (inv (F.toGlobal (fF z))) = F.toGlobal (fF z) := by
    intro z hz
    obtain ⟨w, hw, hwe⟩ := hq z hz
    exact Function.invFunOn_pos ⟨w, Finset.mem_coe.2 hw, hwe⟩
  have hg : IsRelocationMap S g := by
    refine ⟨?_, fun z hz => ?_⟩
    · intro z₁ hz₁ z₂ hz₂ h12
      have hz₁' : z₁ ∈ I := Finset.mem_coe.1 hz₁
      have hz₂' : z₂ ∈ I := Finset.mem_coe.1 hz₂
      obtain ⟨hw₁, he₁⟩ := hinv z₁ hz₁'
      obtain ⟨hw₂, he₂⟩ := hinv z₂ hz₂'
      have h1 := frame_injective F h12
      have h2 := hfR'.1 (Finset.mem_coe.2 hw₁) (Finset.mem_coe.2 hw₂) h1
      have h3 : F.toGlobal (fF z₁) = F.toGlobal (fF z₂) := by rw [← he₁, ← he₂, h2]
      have h4 : fF z₁ = fF z₂ := by
        rw [← F.toLocal_toGlobal (fF z₁), h3, F.toLocal_toGlobal]
      exact hfF.1 hz₁ hz₂ h4
    · obtain ⟨hw, hwe⟩ := hinv z hz
      set w := inv (F.toGlobal (fF z))
      set q := F.toGlobal (fF z)
      obtain ⟨hp1, hzp1⟩ := hfF.2 z hz
      have hFq : F.toLocal q = fF z := F.toLocal_toGlobal _
      obtain ⟨hq1, hwq⟩ := hfR.2 w hw
      rw [hwe] at hq1 hwq
      obtain ⟨ht1, hwt⟩ := hfR'.2 w hw
      have hFt := tss_onSEC hS F hE ht1
      refine ⟨hFt, ?_⟩
      have gz := fr_gen_int hS hz
      have gw := fr_gen_int hS hw
      have gq := tss_gen hq1 hwq
      have gt := tss_gen ht1 hwt
      have gp1 := tss_gen hp1 hzp1
      have gFt : ∀ e ∈ extPts S, argAt c e ≠ argAt c (F.toLocal (fR' w)) :=
        fr_gen_circ hFt (hnotE (fr_sameSector_ne hwt))
      have hqt : SameSector c (extPts S) q (fR' w) := tss_trans hS gq gw gt hwq.symm hwt
      have hFqt := htr hq1 ht1 hqt
      rw [hFq] at hFqt
      exact tss_trans hS gz gp1 gFt hzp1 hFqt
  refine ⟨g, hg, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (hinv z hz).1)
  · rw [Finset.card_image_of_injOn hg.1]
    exact Finset.card_image_le.trans Finset.card_image_le

/-- Such a similarity fixes the principal relocation. -/
theorem tss_principal_image {S : Finset P} (hS : IsValid S) (F : Frame)
    (hE : (extPts S).image F.toLocal = extPts S) {R : Finset P} (hR : IsRelocation S R)
    (hFR : IsRelocation S (R.image F.toLocal)) :
    (principalReloc S).image F.toLocal = principalReloc S := by
  have hP := std_principalReloc_spec hS
  have hFP := tss_reloc_image hS F hE hR hFR hP.1
  have hU := (std_relocation_valid hS hP.1).1
  have hUC : ¬ IsCoRadial (extPts S ∪ principalReloc S) := hU.2.1
  refine fr_principalReloc_unique hS ⟨hFP, fun x hx => ?_⟩ hP
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  have hpU : p ∈ extPts S ∪ principalReloc S := Finset.mem_union_right _ hp
  have hUn : (extPts S ∪ principalReloc S).Nonempty := ⟨p, hpU⟩
  have hmid := hP.2 p hp
  have hT : extPts S ∪ (principalReloc S).image F.toLocal =
      (extPts S ∪ principalReloc S).image F.toLocal := by
    rw [Finset.image_union, hE]
  unfold IsMidpointIn at hmid ⊢
  rw [hT, alphaSeq_frame F hUn hUC hpU, betaSeq_frame F hUn hUC hpU]
  split_ifs
  · exact hmid
  · exact hmid.symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

