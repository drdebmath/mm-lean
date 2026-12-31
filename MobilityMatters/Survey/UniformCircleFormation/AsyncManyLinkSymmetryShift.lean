module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance

@[expose] public section

/-!
# Rotation shifts and concordance of axis points

Flocchini2017Uniform (arXiv), §4.1, printed pp. 25–27. Subtask of #1039 (parent #1032).
Symmetries of a Valid set on its SEC: a rotation symmetry shifts clockwise ranks by a
constant `k` and turns by `2kπ/n`; any two points lying on axes of symmetry are concordant.

Proof route: the clockwise rank residue `accRes` (AsyncManyLinkConcordance) changes base by a
constant (`lss_base`), and a symmetry frame permutes `S`, so it preserves `∑ z ∈ S, accRes S b z`
(`lss_sum`). A rotation shifts every residue by `n·t − 2πk` (rank shift `k`, constant angle `t`
by `frame_cw`), so `n·t = 2πk`. A reflection fixing `x` maps `accRes S x z` to
`−accRes S x z − 4π` (`lss_refl_res`, by `fc_seq_refl`); comparing the sums for the reflections
in the axes through `x` and through `y` gives `accRes S x y = accRes S x x`, which is concordance
(`acc_concordant_iff`). This resolves the ambiguity modulo `π` without a case split.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, pp. 25–26, rotations of a symmetric set | `lss_rot_shift` | PROVED |
| §4.1, pp. 25–26, occupied axes | `lss_axis_concordant` | PROVED |
| helpers (residue base change, reflection residue, axis reflection frame) | `lss_base`, `lss_refl_res`, `lss_axis_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Change of base point for the clockwise rank residue. -/
theorem lss_base {S : Finset P} (hC : ¬ IsCoRadial S) (b : P) {x y : P} (hx : x ∈ S)
    (hy : y ∈ S) : accRes S b y = accRes S b x + accRes S x y + 2 * Real.pi := by
  unfold accRes
  rcases acc_count hC b hx hy with ⟨he, hc⟩ | ⟨he, hc⟩
  · have hcR := congrArg (fun m : ℕ => (m : ℝ)) hc
    push_cast at hcR
    linear_combination (-(S.card : ℝ)) * he + 2 * Real.pi * hcR
  · have hcR := congrArg (fun m : ℕ => (m : ℝ)) hc
    push_cast at hcR
    linear_combination (-(S.card : ℝ)) * he + 2 * Real.pi * hcR

/-- For a point `x` of `S` (not co-radial), the clockwise rank residue based at `x` evaluated at `x` itself is `-2π`. -/
theorem lss_res_self {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    accRes S x x = -2 * Real.pi := by
  have h1 := mlg_le_count hC hx (k := 0) (Finset.card_pos.2 ⟨x, hx⟩)
  have h1' : (S.filter fun w => cw (center S) x w ≤ cw (center S) x x).card = 1 := h1
  unfold accRes
  rw [h1', fc_cw_self]
  push_cast
  ring

/-- A permutation of `S` given by a frame preserves sums over `S`. -/
theorem lss_sum (F : Frame) {S : Finset P} (hF : S.image F.toLocal = S) (f : P → ℝ) :
    ∑ z ∈ S, f (F.toLocal z) = ∑ z ∈ S, f z :=
  (Finset.sum_image (fun a _ b _ h => frame_injective F h)).symm.trans (by rw [hF])

/-- A frame that permutes `S` maps each point of `S` to a point of `S`. -/
theorem lss_mem (F : Frame) {S : Finset P} (hF : S.image F.toLocal = S) {x : P} (hx : x ∈ S) :
    F.toLocal x ∈ S := by
  rw [← hF]
  exact Finset.mem_image_of_mem _ hx

/-- In a Valid set, no point of `S` is the center of `S`. -/
theorem lss_ne_center {S : Finset P} (hv : IsValid S) {z : P} (hz : z ∈ S) : z ≠ center S := by
  obtain ⟨w, hw, hwz⟩ := Finset.exists_mem_ne (s := S) (by have := hv.1; omega) z
  exact fc_ne_center hv.2.1 hz hw (Ne.symm hwz)

/-- A frame that permutes a nonempty `S` fixes the center of `S`. -/
theorem lss_center_fix (F : Frame) {S : Finset P} (hne : S.Nonempty)
    (hF : S.image F.toLocal = S) : F.toLocal (center S) = center S := by
  have h := center_frame F hne
  rw [hF] at h
  exact h.symm

/-- A reflection symmetry fixing `x` negates the residue based at `x` (up to `-4π`). -/
theorem lss_refl_res {S : Finset P} (hv : IsValid S) (F : Frame) (hF : S.image F.toLocal = S)
    (hd : ¬ 0 < F.R.det) {x : P} (hx : x ∈ S) (hFx : F.toLocal x = x) :
    ∀ z ∈ S, accRes S x (F.toLocal z) = -accRes S x z - 4 * Real.pi := by
  intro z hz
  have hC := hv.2.1
  have hne : S.Nonempty := ⟨x, hx⟩
  by_cases hzx : z = x
  · rw [hzx, hFx, lss_res_self hC hx]
    ring
  obtain ⟨j, hj, rfl⟩ := mlg_seq_surj hC hx hz
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hzx rfl
  have hr := fc_seq_refl F hne hC hd hx (S.card - j) (by omega)
  rw [hF, hFx, show S.card - (S.card - j) = j by omega] at hr
  have hcw := frame_cw F (center S) x (cwSeq S x j) (lss_ne_center hv hx)
    (lss_ne_center hv hz)
  rw [lss_center_fix F hne hF, hFx, ite_eq_right hd, ← hr] at hcw
  have hpos : cw (center S) x (cwSeq S x j) ≠ 0 := fun h => hzx (fc_inj hC hx hz h).symm
  obtain ⟨h0, h2⟩ := fc_cw_mem (center S) x (cwSeq S x j)
  have hback : cw (center S) (cwSeq S x j) x = 2 * Real.pi - cw (center S) x (cwSeq S x j) := by
    rw [fc_cw_trans (center S) x (cwSeq S x j) x, fc_cw_self,
      fc_tm_neg (by linarith) (by have := lt_of_le_of_ne h0 (Ne.symm hpos); linarith)]
    ring
  have c1 := mlg_le_count hC hx (k := S.card - j) (by omega)
  have c2 := mlg_le_count hC hx hj
  rw [← hr]
  unfold accRes
  rw [c1, c2, hcw, hback]
  push_cast [Nat.cast_sub hj.le]
  ring

/-- If `x` lies on the line through `c` with nonzero direction `v` (cross product `cross v (x - c) = 0`), then reflection in that line fixes `x`. -/
theorem lss_reflect_fix {c v x : P} (hs : dot v v ≠ 0) (h : cross v (x - c) = 0) :
    reflect c v x = x := by
  unfold cross at h
  simp only [PiLp.sub_apply] at h
  apply mlg_pt_ext
  · simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have e0 : 2 * dot (x - c) v / dot v v * v.ofLp 0 = 2 * (x.ofLp 0 - c.ofLp 0) := by
      rw [div_mul_eq_mul_div, div_eq_iff hs]
      simp only [dot, PiLp.sub_apply]
      linear_combination (2 * v.ofLp 1) * h
    rw [e0]
    ring
  · simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have e1 : 2 * dot (x - c) v / dot v v * v.ofLp 1 = 2 * (x.ofLp 1 - c.ofLp 1) := by
      rw [div_mul_eq_mul_div, div_eq_iff hs]
      simp only [dot, PiLp.sub_apply]
      linear_combination (-2 * v.ofLp 0) * h
    rw [e1]
    ring

/-- A point on an axis of symmetry is fixed by a reflection symmetry frame. -/
theorem lss_axis_frame {S : Finset P} {v x : P} (hav : IsAxis S v)
    (hl : OnLine (center S) v x) :
    ∃ F : Frame, S.image F.toLocal = S ∧ ¬ 0 < F.R.det ∧ F.toLocal x = x := by
  have hs : dot v v ≠ 0 := by
    rw [← mlg_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hav.1)
  have he : (mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal =
      reflect (center S) v := funext (mlgRef_reflect hs)
  refine ⟨mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl), ?_, mlgRef_det hs rfl, ?_⟩
  · rw [he]
    exact hav.2
  · rw [he]
    exact lss_reflect_fix hs hl

/-- A rotation frame (positive determinant) fixing `c` turns every point `a ≠ c` clockwise about `c` by the same angle. -/
theorem lss_cw_const (F : Frame) {c a b : P} (hc : F.toLocal c = c) (hd : 0 < F.R.det)
    (ha : a ≠ c) (hb : b ≠ c) : cw c a (F.toLocal a) = cw c b (F.toLocal b) := by
  have h := frame_cw F c a b ha hb
  rw [hc, ite_eq_left hd] at h
  unfold cw at h ⊢
  rw [toIcoMod_eq_toIcoMod] at h ⊢
  obtain ⟨m, hm⟩ := h
  refine ⟨-m, ?_⟩
  rw [zsmul_eq_mul] at hm ⊢
  push_cast
  linear_combination -hm

/-- A rotation symmetry of a Valid set on its SEC shifts every clockwise rank by the same `k`
and turns every point clockwise by `2kπ/n`. -/
theorem lss_rot_shift {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (F : Frame) (hF : S.image F.toLocal = S) (hd : 0 < F.R.det) :
    ∃ k < S.card, ∀ x ∈ S, F.toLocal x = cwSeq S x k ∧
      cw (center S) x (F.toLocal x) = 2 * k * Real.pi / S.card := by
  have hC := fc_noCoRad_onSEC hsec
  have hn5 := hv.1
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hne
  have hcF := lss_center_fix F ⟨x0, hx0⟩ hF
  obtain ⟨k, hk, hkx⟩ := mlg_seq_surj hC hx0 (lss_mem F hF hx0)
  have hseq : ∀ i, cwSeq S (F.toLocal x0) i = F.toLocal (cwSeq S x0 i) := by
    intro i
    have h := fc_seq_rot F ⟨x0, hx0⟩ hC hd hx0 i
    rw [hF] at h
    exact h
  have hshift : ∀ x ∈ S, F.toLocal x = cwSeq S x k := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mlg_seq_surj hC hx0 hx
    rw [← hseq, ← hkx]
    show (cwNext S)^[j] ((cwNext S)^[k] x0) = (cwNext S)^[k] ((cwNext S)^[j] x0)
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  set t := cw (center S) x0 (F.toLocal x0) with ht
  have hconst : ∀ x ∈ S, cw (center S) x (F.toLocal x) = t := fun x hx =>
    lss_cw_const F hcF hd (lss_ne_center hv hx) (lss_ne_center hv hx0)
  have hres : ∀ z ∈ S, accRes S x0 (F.toLocal z) =
      accRes S x0 z + S.card * t - 2 * Real.pi * k := by
    intro z hz
    have hcnt := mlg_le_count hC hz hk
    rw [← hshift z hz] at hcnt
    have hz' : accRes S z (F.toLocal z) = S.card * t - 2 * Real.pi * (k + 1) := by
      unfold accRes
      rw [hcnt, hconst z hz]
      push_cast
      ring
    rw [lss_base hC x0 hz (lss_mem F hF hz), hz']
    ring
  have hsum := lss_sum F hF (accRes S x0)
  rw [Finset.sum_congr rfl hres] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul] at hsum
  have hprod : (S.card : ℝ) * (S.card * t - 2 * Real.pi * k) = 0 := by
    linear_combination hsum
  have hnR : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have ht' : (S.card : ℝ) * t - 2 * Real.pi * k = 0 := by
    rcases mul_eq_zero.1 hprod with h | h
    · exact absurd h hnR.ne'
    · exact h
  refine ⟨k, hk, fun x hx => ⟨hshift x hx, ?_⟩⟩
  rw [hconst x hx, eq_div_iff hnR.ne']
  linear_combination ht'

/-- Two points of a Valid set on its SEC that lie on axes of symmetry are concordant. -/
theorem lss_axis_concordant {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (hax : OnSomeAxis S x) (hay : OnSomeAxis S y) :
    Concordant S x y := by
  have hC := fc_noCoRad_onSEC hsec
  have hnR : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  obtain ⟨v, hav, hlx⟩ := hax
  obtain ⟨w, haw, hly⟩ := hay
  obtain ⟨Fv, hFv, hdv, hFvx⟩ := lss_axis_frame hav hlx
  obtain ⟨Fw, hFw, hdw, hFwy⟩ := lss_axis_frame haw hly
  have hrv := lss_refl_res hv Fv hFv hdv hx hFvx
  have hrw := lss_refl_res hv Fw hFw hdw hy hFwy
  have key : ∀ z ∈ S, accRes S x (Fw.toLocal z) =
      2 * (accRes S x y + 2 * Real.pi) - accRes S x z - 4 * Real.pi := by
    intro z hz
    rw [lss_base hC x hy (lss_mem Fw hFw hz), hrw z hz, lss_base hC x hy hz]
    ring
  have s1 := lss_sum Fv hFv (accRes S x)
  have s2 := lss_sum Fw hFw (accRes S x)
  rw [Finset.sum_congr rfl hrv] at s1
  rw [Finset.sum_congr rfl key] at s2
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    nsmul_eq_mul] at s1 s2
  have hprod : (S.card : ℝ) * (accRes S x y + 2 * Real.pi) = 0 := by
    linear_combination (s2 - s1) / 2
  have hxy : accRes S x y = -2 * Real.pi := by
    rcases mul_eq_zero.1 hprod with h | h
    · exact absurd h hnR.ne'
    · linarith
  exact (acc_concordant_iff hC x hx hy).2 (by rw [hxy, lss_res_self hC hx])

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
