module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssThetaEqCw
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkRadial
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupTssEqOfCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssGapLtPi
public import MobilityMatters.Survey.UniformCircleFormation.Shared.WgArgatSmul
public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssPtExt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SecFrame

@[expose] public section

/-!
# Transport order, analogy, concordance and axes across a finish

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.11 pp. 66–67, Observation 4.1.15
p. 26, with §4.1 pp. 22–32. Subtask #982 of #961.

`B = nextS stdWalker stdFinish A` is the image of the Valid set `A` (all on `SEC`) under
`manyLinkMap A`: walkers go radially to their anti-footprints (`mlgRad`, an order isomorphism
onto `manyLinkMiddle A` because it keeps every argument) and then to their finish points (the
supplied finish correspondence of #758 at the intermediate set). Equal `μ` in `A` is reduced to an
actual isometry of the circle mapping `A` onto itself and `x` to `y` (`mlg_iso`): equal `α` gives
a rotation, `α` equal to the reverse a reflection. The proof recovers the clockwise gaps from
`θ` (`mlg_theta_eq_cw`), since no gap reaches `π` in a set that is not a Half-disk
(`mlg_gap_lt_pi`), and rebuilds the set from its clockwise sequence (`fc_seq_rank`,
`mlg_same_alpha`). The isometry commutes with the walkers (an analogy class), the anti-footprint
and the finish rule (`FinishEquivariant`), so it maps `B` onto itself (`mlg_transport`). This
gives analogy transport, preservation of each axis (the axis reflection is a frame,
`mlgRef_reflect`) and, with target equivariance, that every walker is unsatisfied. Concordance
between fixed points is transported by counting clockwise arcs through the order isomorphism
(`mlg_concordant`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 66–67, Observation 4.1.15 p. 26 | `many_link_relocation` | PROVED (CONDITIONAL: the finish correspondence and analogous landing of #758 at `manyLinkMiddle A`, finish and target frame equivariance of #757/#967, `ManyLinkRadialFacts` of #981, all as hypotheses) |
| §4.1 equal `μ` on a Valid set on `SEC` is a circle isometry | `mlg_iso` | PROVED |
| §4.1 transport through radial and finish maps | `mlg_transport`, `mlg_rad_facts`, `mlg_concordant` | PROVED |

The hypothesis `hAnalog` of the fixed stub is not needed by this proof.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The squared norm of the complex number formed from the two coordinates of `v` is `dot v v`. -/
theorem mlg_cplx_normsq (v : P) :
    ‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ ^ 2 = dot v v := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp only [dot]

/-- Alias of `ucf_norm_sq`, kept for the files that still use this name. -/
alias mlg_norm_sq := ucf_norm_sq

/-- Alias of `ucf_cplx_norm`, kept for the files that still use this name. -/
alias mlg_cplx_norm := ucf_cplx_norm

/-- For `e` and `p` both different from `c`, the cosine of the clockwise angle `cw c e p` times the product of the complex norms of `e - c` and `p - c` equals `dot (e - c) (p - c)`. -/
theorem mlg_cos_cw {c e p : P} (he : e ≠ c) (hp : p ≠ c) :
    Real.cos (cw c e p) * (‖(⟨(e - c).ofLp 0, (e - c).ofLp 1⟩ : ℂ)‖ *
      ‖(⟨(p - c).ofLp 0, (p - c).ofLp 1⟩ : ℂ)‖) = dot (e - c) (p - c) := by
  exact ucf_cos_cw_mul he hp

/-- The angular distance equals the clockwise angle when the latter is at most `π`. Thin application of `ucf_theta_eq_cw` (`Shared/TssThetaEqCw`). -/
theorem mlg_theta_eq_cw (S : Finset P) {p q : P} (hp : p ≠ center S) (hq : q ≠ center S)
    (hle : cw (center S) p q ≤ Real.pi) : theta S p q = cw (center S) p q :=
  ucf_theta_eq_cw S hp hq hle

/-- If `S` is neither co-radial (`hC`) nor a half-disk (`hH`), and `p ∈ S` has a successor in `S`, then the clockwise gap from `p` to its clockwise successor `cwNext S p`, measured at `center S`, is strictly less than `Real.pi`. -/
theorem mlg_gap_lt_pi {S : Finset P} (hC : ¬ IsCoRadial S) (hH : ¬ IsHalfDisk S) {p : P}
    (hp : p ∈ S) (he : (S.erase p).Nonempty) :
    cw (center S) p (cwNext S p) < Real.pi := by
  exact ucf_gap_lt_pi hC hH hp he

/-- If `q` and `q'` lie at the same distance from `c` (`hd`) and make the same clockwise angle from `p` (`h`), then `q = q'`. -/
theorem mlg_eq_of_cw {c p q q' : P} (hd : ‖q - c‖ = ‖q' - c‖) (h : cw c p q = cw c p q') :
    q = q' :=
  ucf_eq_of_cw hd h

/-- Alias of `ucf_seq_surj`, kept for the files that still use this name. -/
alias mlg_seq_surj := ucf_seq_surj

/-- Two sets on one circle, not in a half-disk, with the same clockwise angle sequence from a
common point, are equal (the signed gaps are recovered from `θ`). -/
theorem mlg_same_alpha {A A' : Finset P} {y : P} {ρ : ℝ} (hc : center A' = center A)
    (hCA : ¬ IsCoRadial A) (hCA' : ¬ IsCoRadial A') (hHA : ¬ IsHalfDisk A)
    (hHA' : ¬ IsHalfDisk A') (hrA : ∀ z ∈ A, ‖z - center A‖ = ρ)
    (hrA' : ∀ z ∈ A', ‖z - center A‖ = ρ) (hcard : A'.card = A.card) (h2 : 2 ≤ A.card)
    (hy : y ∈ A) (hy' : y ∈ A') (hal : alphaSeq A' y = alphaSeq A y) : A' = A :=
  ucf_same_alpha hc hCA hCA' hHA hHA' hrA hrA' hcard h2 hy hy' hal

/-! ## Isometries of the circle as frames -/

/-- The frame `z ↦ c + R (z - c)` of an orthogonal matrix `R`, with unit scale. -/
noncomputable abbrev mlgFrame (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : R.transpose * R = 1) : Frame :=
  secFrame c R hR

/-- For an orthogonal matrix `R` (`hR : R.transpose * R = 1`), the local coordinates of `z` in the frame `mlgFrame c R hR` are `c + WithLp.toLp 2 (R.mulVec (z - c).ofLp)`. -/
theorem mlgFrame_apply (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1)
    (z : P) : (mlgFrame c R hR).toLocal z = c + WithLp.toLp 2 (R.mulVec (z - c).ofLp) := by
  have hRR : R * R.transpose = 1 := mul_eq_one_comm.mp hR
  rw [toLocal_eq_linF]
  apply WithLp.ofLp_injective
  simp only [linF, mlgFrame, secFrame, LinearMap.coe_mk, AddHom.coe_mk, one_smul, WithLp.ofLp_sub,
    WithLp.ofLp_add, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, hRR,
    Matrix.one_mulVec]
  abel

/-- The first coordinate of the local coordinates of `z` in the frame `mlgFrame c R hR` is `c.ofLp 0` plus the first row of `R` applied to `(z.ofLp 0 - c.ofLp 0, z.ofLp 1 - c.ofLp 1)`. -/
theorem mlgFrame_apply0 (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1)
    (z : P) : ((mlgFrame c R hR).toLocal z).ofLp 0 =
      c.ofLp 0 + (R 0 0 * (z.ofLp 0 - c.ofLp 0) + R 0 1 * (z.ofLp 1 - c.ofLp 1)) := by
  rw [mlgFrame_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The second coordinate of the local coordinates of `z` in the frame `mlgFrame c R hR` is `c.ofLp 1` plus the second row of `R` applied to `(z.ofLp 0 - c.ofLp 0, z.ofLp 1 - c.ofLp 1)`. -/
theorem mlgFrame_apply1 (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1)
    (z : P) : ((mlgFrame c R hR).toLocal z).ofLp 1 =
      c.ofLp 1 + (R 1 0 * (z.ofLp 0 - c.ofLp 0) + R 1 1 * (z.ofLp 1 - c.ofLp 1)) := by
  rw [mlgFrame_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The frame `mlgFrame c R hR` fixes its centre `c`: `(mlgFrame c R hR).toLocal c = c`. -/
theorem mlgFrame_center (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1) :
    (mlgFrame c R hR).toLocal c = c := by
  rw [mlgFrame_apply, sub_self]
  simp

/-- Two points of `P` with equal `ofLp 0` and equal `ofLp 1` coordinates are equal. -/
theorem mlg_pt_ext {a b : P} (h0 : a.ofLp 0 = b.ofLp 0) (h1 : a.ofLp 1 = b.ofLp 1) : a = b :=
  ucf_pt_ext h0 h1

/-- The rotation carrying `u` to `w` (`|u| = |w| ≠ 0`). -/
noncomputable abbrev mlgRot (u w : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  secRot u w

/-- The reflection carrying `u` to `w` (`|u| = |w| ≠ 0`). -/
noncomputable abbrev mlgRef (u w : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  secRef u w

/-- If `dot u u ≠ 0` (`hs`) and `w` has the same squared length as `u` (`hw : dot w w = dot u u`), then `mlgRot u w` is orthogonal: its transpose times itself is `1`. -/
theorem mlgRot_orth {u w : P} (hs : dot u u ≠ 0) (hw : dot w w = dot u u) :
    (mlgRot u w).transpose * mlgRot u w = 1 := by
  have key : dot u w ^ 2 + cross u w ^ 2 = dot u u * dot u u := by
    have h : dot u w ^ 2 + cross u w ^ 2 = dot u u * dot w w := by simp only [dot, cross]; ring
    rw [h, hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mlgRot, secRot, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith

/-- If `dot u u ≠ 0` (`hs`) and `w` has the same squared length as `u` (`hw : dot w w = dot u u`), then `mlgRef u w` is orthogonal: its transpose times itself is `1`. -/
theorem mlgRef_orth {u w : P} (hs : dot u u ≠ 0) (hw : dot w w = dot u u) :
    (mlgRef u w).transpose * mlgRef u w = 1 := by
  have key : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) ^ 2 +
      (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) ^ 2 = dot u u * dot u u := by
    have h : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) ^ 2 +
        (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) ^ 2 = dot u u * dot w w := by
      simp only [dot]; ring
    rw [h, hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mlgRef, secRef, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith

/-- If `dot u u ≠ 0` (`hs`) and `w` has the same squared length as `u` (`hw : dot w w = dot u u`), then the determinant of `mlgRot u w` is positive. -/
theorem mlgRot_det {u w : P} (hs : dot u u ≠ 0) (hw : dot w w = dot u u) :
    0 < (mlgRot u w).det := by
  have key : dot u w ^ 2 + cross u w ^ 2 = dot u u * dot u u := by
    have h : dot u w ^ 2 + cross u w ^ 2 = dot u u * dot w w := by simp only [dot, cross]; ring
    rw [h, hw]
  rw [mlgRot, secRot, Matrix.det_fin_two_of]
  have : dot u w / dot u u * (dot u w / dot u u) - -(cross u w / dot u u) * (cross u w / dot u u)
      = 1 := by field_simp; linarith
  rw [this]; norm_num

theorem mlgRef_det {u w : P} (hs : dot u u ≠ 0) (hw : dot w w = dot u u) :
    ¬ 0 < (mlgRef u w).det := by
  have key : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) ^ 2 +
      (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) ^ 2 = dot u u * dot u u := by
    have h : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) ^ 2 +
        (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) ^ 2 = dot u u * dot w w := by
      simp only [dot]; ring
    rw [h, hw]
  rw [mlgRef, secRef, Matrix.det_fin_two_of]
  have : (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) / dot u u *
      -((u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) / dot u u) -
      (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) / dot u u *
      ((u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) / dot u u) = -1 := by
    field_simp; linarith
  rw [this]; norm_num

theorem mlgRot_apply {c x y : P} (hs : dot (x - c) (x - c) ≠ 0)
    (hw : dot (y - c) (y - c) = dot (x - c) (x - c)) :
    (mlgFrame c (mlgRot (x - c) (y - c)) (mlgRot_orth hs hw)).toLocal x = y := by
  apply mlg_pt_ext
  · rw [mlgFrame_apply0]
    simp only [mlgRot, secRot, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const]
    field_simp
    simp only [dot, cross, PiLp.sub_apply]
    ring
  · rw [mlgFrame_apply1]
    simp only [mlgRot, secRot, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const]
    field_simp
    simp only [dot, cross, PiLp.sub_apply]
    ring

theorem mlgRef_apply {c x y : P} (hs : dot (x - c) (x - c) ≠ 0)
    (hw : dot (y - c) (y - c) = dot (x - c) (x - c)) :
    (mlgFrame c (mlgRef (x - c) (y - c)) (mlgRef_orth hs hw)).toLocal x = y := by
  apply mlg_pt_ext
  · rw [mlgFrame_apply0]
    simp only [mlgRef, secRef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const]
    field_simp
    simp only [dot, cross, PiLp.sub_apply]
    ring
  · rw [mlgFrame_apply1]
    simp only [mlgRef, secRef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const]
    field_simp
    simp only [dot, cross, PiLp.sub_apply]
    ring

/-- The reflection in the line through `c` with direction `v` is a frame. -/
theorem mlgRef_reflect {c v : P} (hs : dot v v ≠ 0) (z : P) :
    (mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)).toLocal z = reflect c v z := by
  apply mlg_pt_ext
  · rw [mlgFrame_apply0]
    simp only [mlgRef, secRef, reflect, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    simp only [dot, PiLp.sub_apply]
    ring
  · rw [mlgFrame_apply1]
    simp only [mlgRef, secRef, reflect, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    simp only [dot, PiLp.sub_apply]
    ring

/-! ## Equal `μ` gives a circle isometry -/

/-- On a Valid set on its circle, equal `μ` gives a rotation (equal `α`) or a reflection
(`α` equal to the reverse) of the set onto itself carrying `x` to `y`. -/
theorem mlg_iso {A : Finset P} (hA : IsValid A) (hsec : ∀ z ∈ A, OnSEC A z) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) (hmu : mu A x = mu A y) :
    ∃ F : Frame, A.image F.toLocal = A ∧ F.toLocal x = y := by
  have hne : A.Nonempty := ⟨x, hx⟩
  have hC := hA.2.1
  have hH := hA.2.2.1
  have hr := ft_radius_pos hA
  have hdx : ‖x - center A‖ = radius A := by rw [← dist_eq_norm]; exact hsec x hx
  have hdy : ‖y - center A‖ = radius A := by rw [← dist_eq_norm]; exact hsec y hy
  have hs : dot (x - center A) (x - center A) ≠ 0 := by
    rw [← ucf_norm_sq, hdx]; positivity
  have hw : dot (y - center A) (y - center A) = dot (x - center A) (x - center A) := by
    rw [← ucf_norm_sq, ← ucf_norm_sq, hdx, hdy]
  have hclose : ∀ (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1),
      (mlgFrame (center A) R hR).toLocal x = y →
      alphaSeq (A.image (mlgFrame (center A) R hR).toLocal) y = alphaSeq A y →
      A.image (mlgFrame (center A) R hR).toLocal = A := by
    intro R hR hFx hal
    set F := mlgFrame (center A) R hR with hF
    have hcc : F.toLocal (center A) = center A := mlgFrame_center _ _ _
    have hcF : center (A.image F.toLocal) = center A := by rw [center_frame F hne, hcc]
    have hd : ∀ z, ‖F.toLocal z - center A‖ = ‖z - center A‖ := by
      intro z
      calc ‖F.toLocal z - center A‖ = dist (F.toLocal z) (F.toLocal (center A)) := by
            rw [hcc, dist_eq_norm]
        _ = ‖z - center A‖ := by
            rw [frame_dist, dist_eq_norm, show F.scale = 1 from rfl, one_mul]
    exact mlg_same_alpha (ρ := radius A) hcF hC ((isCoRadial_frame F hne).not.2 hC) hH
      ((isHalfDisk_frame F hne).not.2 hH)
      (fun z hz => by rw [← dist_eq_norm]; exact hsec z hz)
      (fun z hz => by
        obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
        rw [hd, ← dist_eq_norm]; exact hsec z' hz')
      (Finset.card_image_of_injective _ (frame_injective F)) (by have := hA.1; omega) hy
      (by rw [← hFx]; exact Finset.mem_image_of_mem _ hx) hal
  have hmin : ∀ z, mu A z = alphaSeq A z ∨ mu A z = betaSeq A z := by
    intro z; unfold mu
    rcases le_total (alphaSeq A z) (betaSeq A z) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  have hrot : alphaSeq A x = alphaSeq A y →
      ∃ F : Frame, A.image F.toLocal = A ∧ F.toLocal x = y := by
    intro he
    have hFx := mlgRot_apply hs hw
    refine ⟨_, hclose _ _ hFx ?_, hFx⟩
    have := alphaSeq_frame (mlgFrame (center A) (mlgRot (x - center A) (y - center A))
      (mlgRot_orth hs hw)) hne hC hx
    rw [if_pos (show 0 < (mlgFrame (center A) _ (mlgRot_orth hs hw)).R.det from
      mlgRot_det hs hw), hFx] at this
    rw [this, he]
  have href : betaSeq A x = alphaSeq A y →
      ∃ F : Frame, A.image F.toLocal = A ∧ F.toLocal x = y := by
    intro he
    have hFx := mlgRef_apply hs hw
    refine ⟨_, hclose _ _ hFx ?_, hFx⟩
    have := alphaSeq_frame (mlgFrame (center A) (mlgRef (x - center A) (y - center A))
      (mlgRef_orth hs hw)) hne hC hx
    rw [if_neg (show ¬ 0 < (mlgFrame (center A) _ (mlgRef_orth hs hw)).R.det from
      mlgRef_det hs hw), hFx] at this
    rw [this, he]
  rcases hmin x with h1 | h1 <;> rcases hmin y with h2 | h2
  · exact hrot (by rw [← h1, ← h2]; exact hmu)
  · apply href
    have e : alphaSeq A x = betaSeq A y := by rw [← h1, ← h2]; exact hmu
    unfold betaSeq at e ⊢
    rw [e, List.reverse_reverse]
  · exact href (by rw [← h1, ← h2]; exact hmu)
  · apply hrot
    have e : betaSeq A x = betaSeq A y := by rw [← h1, ← h2]; exact hmu
    unfold betaSeq at e
    exact List.reverse_injective e

/-! ## Transport through the radial and finish maps -/

/-- An isometry of `A` onto itself preserves the finish image and commutes with the
correspondence `manyLinkMap A`. -/
theorem mlg_transport {A : Finset P} (hAv : IsValid A) (hm : ManyLinkRadialFacts A)
    (hFin : FinishEquivariant stdFinish) (F : Frame) (hF : A.image F.toLocal = A) :
    (extPts (manyLinkMiddle A) ∪ manyLinkLanding A).image F.toLocal =
        extPts (manyLinkMiddle A) ∪ manyLinkLanding A ∧
      ∀ z ∈ A, manyLinkMap A (F.toLocal z) = F.toLocal (manyLinkMap A z) := by
  have hne : A.Nonempty := Finset.card_pos.1 (by have := hAv.1; omega)
  have hC := hAv.2.1
  have hinj := frame_injective F
  obtain ⟨w, hw, hWw⟩ := hm.movable.1
  have hmuF : ∀ z ∈ A, mu A (F.toLocal z) = mu A z := by
    intro z hz; have := mu_frame F hne hC hz; rwa [hF] at this
  have hW : (stdWalker A).image F.toLocal = stdWalker A := by
    have h1 := analogyClass_frame F hne hC hw
    rw [hF] at h1
    have h2 : analogyClass A (F.toLocal w) = analogyClass A w := by
      unfold analogyClass; rw [hmuF w hw]
    rw [hWw, ← h1, h2]
  have hWmem : ∀ z, F.toLocal z ∈ stdWalker A ↔ z ∈ stdWalker A := by
    intro z
    conv_lhs => rw [← hW]
    exact hinj.mem_finset_image
  have hanti : ∀ z, antiFoot A (F.toLocal z) = F.toLocal (antiFoot A z) := by
    intro z; have := antiFoot_frame F hne z; rwa [hF] at this
  have hM : (manyLinkMiddle A).image F.toLocal = manyLinkMiddle A := by
    have hA2 : ((stdWalker A).image (antiFoot A)).image F.toLocal =
        ((stdWalker A).image F.toLocal).image (antiFoot A) := by
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro z _
      simp only [Function.comp, hanti]
    unfold manyLinkMiddle
    rw [Finset.image_union, hA2, hW]
    congr 1
    rw [Finset.image_sdiff _ _ hinj, hF, hW]
  have hMne : (manyLinkMiddle A).Nonempty :=
    Finset.card_pos.1 (by rw [hm.card_eq]; have := hAv.1; omega)
  have hI : (intPts (manyLinkMiddle A)).image F.toLocal = intPts (manyLinkMiddle A) := by
    have := intPts_frame F hMne; rw [hM] at this; exact this.symm
  have hE : (extPts (manyLinkMiddle A)).image F.toLocal = extPts (manyLinkMiddle A) := by
    have := extPts_frame F hMne; rw [hM] at this; exact this.symm
  have hfin : ∀ z ∈ manyLinkMiddle A, stdFinish (manyLinkMiddle A) (F.toLocal z) =
      F.toLocal (stdFinish (manyLinkMiddle A) z) := by
    intro z hz
    have := hFin F (manyLinkMiddle A) z hm.valid hm.ready hz
    rwa [hM] at this
  have hL : (manyLinkLanding A).image F.toLocal = manyLinkLanding A := by
    unfold manyLinkLanding
    rw [Finset.image_image]
    conv_rhs => rw [← hI]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z hz
    exact (hfin z (Finset.filter_subset _ _ (Finset.mem_coe.1 hz))).symm
  refine ⟨by rw [Finset.image_union, hE, hL], fun z _ => ?_⟩
  unfold manyLinkMap
  by_cases hzW : z ∈ stdWalker A
  · rw [if_pos ((hWmem z).2 hzW), if_pos hzW, hanti]
    apply hfin
    unfold manyLinkMiddle
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hzW)
  · rw [if_neg (fun h => hzW ((hWmem z).1 h)), if_neg hzW]

/-! ## Order isomorphisms and clockwise counts -/

theorem mlg_iso_comp {A M B : Finset P} {f h : P → P} (hf : IsOrderIso A M f)
    (hh : IsOrderIso M B h) : IsOrderIso A B (fun x => h (f x)) :=
  ⟨hh.1.comp hf.1, fun x hx => by
    show h (f (cwNext A x)) = cwNext B (h (f x))
    rw [hf.2 x hx, hh.2 (f x) (hf.1.mapsTo hx)]⟩

theorem mlg_iso_congr {A B : Finset P} {f g : P → P} (hf : IsOrderIso A B f)
    (he : ∀ x ∈ A, f x = g x) : IsOrderIso A B g :=
  ⟨hf.1.congr (fun x hx => he x hx), fun x hx => by
    rw [← he _ (fc_next_mem hx), ← he x hx]; exact hf.2 x hx⟩

theorem mlg_radial_iso {A M : Finset P} (f : P → P) (hcM : center M = center A)
    (hCA : ¬ IsCoRadial A) (hCM : ¬ IsCoRadial M) (hcard : 2 ≤ A.card)
    (himg : A.image f = M) (hinj : Set.InjOn f (A : Set P))
    (harg : ∀ x ∈ A, argAt (center A) (f x) = argAt (center A) x) : IsOrderIso A M f := by
  have hcw : ∀ a ∈ A, ∀ b ∈ A, cw (center M) (f a) (f b) = cw (center A) a b := by
    intro a ha b hb; unfold cw; rw [hcM, harg a ha, harg b hb]
  refine ⟨⟨fun x hx => by rw [← himg]; exact Finset.mem_image_of_mem f hx, hinj, ?_⟩, ?_⟩
  · intro z hz
    rw [Finset.mem_coe, ← himg] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨x, hx, rfl⟩
  · intro x hx
    have he : (A.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
    obtain ⟨hm, hmin⟩ := fc_next_spec he
    have hnA := Finset.mem_of_mem_erase hm
    have hnx := Finset.ne_of_mem_erase hm
    symm
    apply fc_next_eq hCM
    · refine Finset.mem_erase.2 ⟨fun h => hnx (hinj hnA hx h), ?_⟩
      rw [← himg]; exact Finset.mem_image_of_mem f hnA
    · intro z' hz'
      obtain ⟨hz'ne, hz'M⟩ := Finset.mem_erase.1 hz'
      rw [← himg] at hz'M
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'M
      rw [hcw x hx _ hnA, hcw x hx z hz]
      exact hmin z (Finset.mem_erase.2 ⟨fun h => hz'ne (by rw [h]), hz⟩)

theorem mlg_seq_iso {A B : Finset P} {g : P → P} (hg : IsOrderIso A B g) {x : P} (hx : x ∈ A) :
    ∀ i, g (cwSeq A x i) = cwSeq B (g x) i
  | 0 => rfl
  | i + 1 => by
    rw [fc_seq_succ, fc_seq_succ, hg.2 _ (fc_seq_mem hx i), mlg_seq_iso hg hx i]

theorem mlg_le_count {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) {k : ℕ}
    (hk : k < S.card) :
    (S.filter fun z => cw (center S) x z ≤ cw (center S) x (cwSeq S x k)).card = k + 1 := by
  have hy := fc_seq_mem hx k
  have heq : (S.filter fun z => cw (center S) x z ≤ cw (center S) x (cwSeq S x k)) =
      insert (cwSeq S x k)
        (S.filter fun z => cw (center S) x z < cw (center S) x (cwSeq S x k)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hz, h⟩
      rcases h.lt_or_eq with h' | h'
      · exact Or.inr ⟨hz, h'⟩
      · exact Or.inl (fc_theta_inj hC hz hy h')
    · rintro (rfl | ⟨hz, h⟩)
      · exact ⟨hy, le_rfl⟩
      · exact ⟨hz, h.le⟩
  rw [heq, Finset.card_insert_of_notMem (by simp), fc_seq_rank hC hx k hk]

theorem mlg_count_eq {A B : Finset P} {g : P → P} (hg : IsOrderIso A B g)
    (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B) (hcard : B.card = A.card) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) (hgx : g x = x) (hgy : g y = y) :
    (B.filter fun z => cw (center B) x z ≤ cw (center B) x y).card =
      (A.filter fun z => cw (center A) x z ≤ cw (center A) x y).card := by
  obtain ⟨k, hk, rfl⟩ := ucf_seq_surj hCA hx hy
  have hxB : x ∈ B := by rw [← hgx]; exact hg.1.mapsTo hx
  have hyB : cwSeq B x k = cwSeq A x k := by
    have := mlg_seq_iso hg hx k
    rw [hgx, hgy] at this
    exact this.symm
  rw [← hyB, mlg_le_count hCB hxB (by omega), hyB, mlg_le_count hCA hx hk]

theorem mlg_concordant {A B : Finset P} {g : P → P} (hg : IsOrderIso A B g)
    (hc : center B = center A) (hCA : ¬ IsCoRadial A) (hCB : ¬ IsCoRadial B)
    (hcard : B.card = A.card) {x y : P} (hx : x ∈ A) (hy : y ∈ A) (hgx : g x = x)
    (hgy : g y = y) : Concordant B x y ↔ Concordant A x y := by
  unfold Concordant
  rw [mlg_count_eq hg hCA hCB hcard hx hy hgx hgy, mlg_count_eq hg hCA hCB hcard hy hx hgy hgx,
    hc, hcard]

/-! ## The radial map -/

/-- The radial step of Lemma 5.3.11: walkers to their anti-footprints, others fixed. -/
noncomputable def mlgRad (A : Finset P) (x : P) : P :=
  if x ∈ stdWalker A then antiFoot A x else x

theorem mlg_anti_sub {A : Finset P} {x : P} (hr : 0 < radius A) (hx : OnSEC A x) :
    antiFoot A x - center A = (1 / 3 : ℝ) • (x - center A) := by
  have hd : dist x (center A) = radius A := hx
  have hq : radius A / 3 / radius A = (1 / 3 : ℝ) := by
    field_simp
  unfold antiFoot
  rw [add_sub_cancel_left, hd, hq]

/-- A positive radial scaling about `c` keeps the argument.
Thin application of `ucf_argAt_smul` (`Shared/WgArgatSmul`). -/
theorem mlg_arg {c x y : P} {t : ℝ} (ht : 0 < t) (h : y - c = t • (x - c)) :
    argAt c y = argAt c x :=
  ucf_argAt_smul ht h

theorem mlg_foot_self {A : Finset P} (hr : 0 < radius A) {x : P} (hx : OnSEC A x) :
    foot A x = x := by
  have hd : dist x (center A) = radius A := hx
  unfold foot
  rw [hd, div_self hr.ne', one_smul]
  abel

theorem mlg_rad_facts {A : Finset P} (hAv : IsValid A) (hsec : ∀ x ∈ A, OnSEC A x)
    (hm : ManyLinkRadialFacts A) :
    IsOrderIso A (manyLinkMiddle A) (mlgRad A) := by
  have hr := ft_radius_pos hAv
  have hC := hAv.2.1
  have hWsub : ∀ x ∈ stdWalker A, x ∈ A := fun x hx => (Finset.mem_filter.1 hx).1
  have hsub : ∀ x ∈ A, mlgRad A x - center A =
      (if x ∈ stdWalker A then (1 / 3 : ℝ) else 1) • (x - center A) := by
    intro x hx
    unfold mlgRad
    by_cases hw : x ∈ stdWalker A
    · rw [if_pos hw, if_pos hw]; exact mlg_anti_sub hr (hsec x hx)
    · rw [if_neg hw, if_neg hw, one_smul]
  have harg : ∀ x ∈ A, argAt (center A) (mlgRad A x) = argAt (center A) x := by
    intro x hx
    refine mlg_arg ?_ (hsub x hx)
    split <;> norm_num
  have hinj : Set.InjOn (mlgRad A) (A : Set P) := by
    intro x hx y hy he
    have ha : argAt (center A) x = argAt (center A) y := by
      rw [← harg x hx, ← harg y hy, he]
    apply fc_inj hC hx hy
    unfold cw
    rw [ha, sub_self, fc_tm_zero]
  have himg : A.image (mlgRad A) = manyLinkMiddle A := by
    unfold manyLinkMiddle
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      unfold mlgRad
      by_cases hw : x ∈ stdWalker A
      · rw [if_pos hw]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
      · rw [if_neg hw]; exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hw⟩)
    · intro hz
      rcases Finset.mem_union.1 hz with he | hi
      · obtain ⟨hx, hw⟩ := Finset.mem_sdiff.1 he
        exact Finset.mem_image.2 ⟨z, hx, by unfold mlgRad; rw [if_neg hw]⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_image.2 ⟨x, hWsub x hx, by unfold mlgRad; rw [if_pos hx]⟩
  exact mlg_radial_iso (mlgRad A) hm.center_eq hC hm.valid.2.1 (by have := hAv.1; omega)
    himg hinj harg

structure ManyLinkRelocationFacts (A B : Finset P) : Prop where
  valid : IsValid B
  onSEC : ∀ x ∈ B, OnSEC B x
  center_eq : center B = center A
  radius_eq : radius B = radius A
  order : IsOrderIso A B (manyLinkMap A)
  landing_image : (stdWalker A).image (manyLinkMap A) = manyLinkLanding A
  landing_disjoint : Disjoint (manyLinkLanding A) (A \ stdWalker A)
  classes : ∀ x ∈ A, ∀ y ∈ A, mu A x = mu A y →
    mu B (manyLinkMap A x) = mu B (manyLinkMap A y)
  axes : ∀ v, IsAxis A v → IsAxis B v
  concordant : ∀ x ∈ A \ stdWalker A, ∀ y ∈ A \ stdWalker A,
    Concordant A x y ↔ Concordant B x y
  walkers_unsatisfied : ∀ x ∈ stdWalker A, ¬ Satisfied A x

theorem many_link_relocation {n : ℕ} {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) (hm : ManyLinkRadialFacts A)
    (hCorr : IsFinishCorr (manyLinkMiddle A) (stdFinish (manyLinkMiddle A)) (manyLinkLanding A) ∧
      ∀ x ∈ intPts (manyLinkMiddle A), OnSEC (manyLinkMiddle A) (stdFinish (manyLinkMiddle A) x))
    (hAnalog : ∀ x ∈ manyLinkLanding A, ∀ y ∈ manyLinkLanding A, mu B x = mu B y)
    (hFinish : FinishEquivariant stdFinish)
    (hTarget : ∀ (F : Frame) {S : Finset P}, IsValid S → ∀ x ∈ S,
      target (S.image F.toLocal) (F.toLocal x) = F.toLocal (target S x)) :
    ManyLinkRelocationFacts A B := by
  classical
  obtain ⟨-, hAv, hsec, -, hB0⟩ := h
  have hB : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A := hB0
  have hr := ft_radius_pos hAv
  have hC := hAv.2.1
  have hMv := hm.valid
  have hMne : (manyLinkMiddle A).Nonempty :=
    Finset.card_pos.1 (by rw [hm.card_eq]; have := hAv.1; omega)
  have hWsub : ∀ x ∈ stdWalker A, x ∈ A := fun x hx => (Finset.mem_filter.1 hx).1
  obtain ⟨⟨hIso, hSec⟩, hOn⟩ := hCorr
  have hEI : ∀ z, z ∈ intPts (manyLinkMiddle A) → z ∉ extPts (manyLinkMiddle A) := by
    intro z hz he; exact (fc_int_mem hz).2 (fc_ext_mem he).2
  have hinjI : Set.InjOn (stdFinish (manyLinkMiddle A)) (intPts (manyLinkMiddle A) : Set P) := by
    intro a ha b hb hab
    apply hIso.1.injOn (fc_int_mem ha).1 (fc_int_mem hb).1
    simp only [if_neg (hEI a ha), if_neg (hEI b hb)]
    exact hab
  have hReloc : IsRelocation (manyLinkMiddle A) (manyLinkLanding A) :=
    ⟨stdFinish (manyLinkMiddle A), ⟨hinjI, fun x hx => ⟨hOn x hx, hSec x hx⟩⟩, rfl⟩
  obtain ⟨hBv, hBon⟩ := std_relocation_valid hMv hReloc
  rw [← hB] at hBv hBon
  have hCB := hBv.2.1
  have hBne : B.Nonempty := Finset.card_pos.1 (by have := hBv.1; omega)
  have hsubE : extPts (manyLinkMiddle A) ⊆ B := by rw [hB]; exact Finset.subset_union_left
  have hBonM : ∀ t ∈ B, OnSEC (manyLinkMiddle A) t := by
    intro t ht
    rw [hB] at ht
    rcases Finset.mem_union.1 ht with he | hl
    · exact (fc_ext_mem he).2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hl
      exact hOn z hz
  obtain ⟨hcB, hrB⟩ := ft_center_radius hMne hsubE hBonM
  rw [hm.center_eq] at hcB
  rw [hm.radius_eq] at hrB
  -- the order isomorphism `A → B`
  have hIsoB : IsOrderIso (manyLinkMiddle A) B (fun x => if x ∈ extPts (manyLinkMiddle A) then x
      else stdFinish (manyLinkMiddle A) x) := by
    rw [hB]; exact hIso
  have hord : IsOrderIso A B (manyLinkMap A) := by
    refine mlg_iso_congr (mlg_iso_comp (mlg_rad_facts hAv hsec hm) hIsoB) ?_
    intro x hx
    unfold mlgRad manyLinkMap
    by_cases hw : x ∈ stdWalker A
    · have hi : antiFoot A x ∈ intPts (manyLinkMiddle A) := by
        rw [hm.internal]; exact Finset.mem_image_of_mem _ hw
      simp only [if_pos hw, if_neg (hEI _ hi)]
    · have he : x ∈ extPts (manyLinkMiddle A) := by
        rw [hm.external]; exact Finset.mem_sdiff.2 ⟨hx, hw⟩
      simp only [if_neg hw, if_pos he]
  have hcardB : B.card = A.card :=
    (Finset.card_nbij (manyLinkMap A) (fun a ha => hord.1.mapsTo ha) hord.1.injOn
      hord.1.surjOn).symm
  refine ⟨hBv, hBon, hcB, hrB, hord, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- landing image
    unfold manyLinkLanding
    rw [hm.internal, Finset.image_image]
    apply Finset.image_congr
    intro x hx
    simp only [manyLinkMap, Function.comp, if_pos (Finset.mem_coe.1 hx)]
  · -- landing points are not fixed points
    rw [← hm.external]
    refine Finset.disjoint_left.2 fun p hpL hpE => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hpL
    have hqp := hIso.1.injOn (fc_int_mem hq).1 (fc_ext_mem hpE).1
      (by simp only [if_neg (hEI q hq), if_pos hpE])
    exact hEI q hq (hqp ▸ hpE)
  · -- analogous points stay analogous
    intro x hx y hy hxy
    obtain ⟨F, hFA, hFx⟩ := mlg_iso hAv hsec hx hy hxy
    obtain ⟨hFB, hmap⟩ := mlg_transport hAv hm hFinish F hFA
    rw [← hB] at hFB
    have hgx : manyLinkMap A x ∈ B := hord.1.mapsTo hx
    have := mu_frame F hBne hCB hgx
    rw [hFB, ← hmap x hx, hFx] at this
    exact this.symm
  · -- axes
    rintro v ⟨hv, hAx⟩
    have hs : dot v v ≠ 0 := by rw [← inner_eq_dot]; exact inner_self_ne_zero.2 hv
    have hFe : (mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal =
        reflect (center A) v := funext (mlgRef_reflect hs)
    have hFA : A.image (mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal = A := by
      rw [hFe]; exact hAx
    obtain ⟨hFB, -⟩ := mlg_transport hAv hm hFinish _ hFA
    rw [← hB, hFe] at hFB
    exact ⟨hv, by rw [hcB]; exact hFB⟩
  · -- concordance between fixed points
    intro x hx y hy
    have hfix : ∀ z ∈ A \ stdWalker A, manyLinkMap A z = z := by
      intro z hz; unfold manyLinkMap; rw [if_neg (Finset.mem_sdiff.1 hz).2]
    exact (mlg_concordant hord hcB hC hCB hcardB (Finset.sdiff_subset hx)
      (Finset.sdiff_subset hy) (hfix x hx) (hfix y hy)).symm
  · -- every walker is unsatisfied
    intro x hxW hsat
    obtain ⟨x0, hx0W, hns⟩ := hm.some_unsatisfied
    obtain ⟨w, -, hWw⟩ := hm.movable.1
    have hxA := hWsub x hxW
    have hx0A := hWsub x0 hx0W
    have hmu : mu A x0 = mu A x := by
      rw [hWw] at hx0W hxW
      unfold analogyClass at hx0W hxW
      rw [(Finset.mem_filter.1 hx0W).2, (Finset.mem_filter.1 hxW).2]
    obtain ⟨F, hFA, hFx⟩ := mlg_iso hAv hsec hx0A hxA hmu
    have ht := hTarget F hAv x0 hx0A
    rw [hFA, hFx] at ht
    apply hns
    unfold Satisfied at hsat ⊢
    rw [mlg_foot_self hr (hsec x0 hx0A)]
    rw [mlg_foot_self hr (hsec x hxA), ht, ← hFx] at hsat
    exact frame_injective F hsat

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
