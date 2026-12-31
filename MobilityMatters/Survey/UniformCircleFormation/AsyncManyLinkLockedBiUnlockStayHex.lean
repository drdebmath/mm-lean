module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChxDotPos
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTargetAlignment
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiUnlockStayHexReach
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiUnlockStayHexTarget

@[expose] public section

/-!
# Six points with three reflection pairs: the walker next to the non-movable pair reaches its target

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 69 (the n = 6 alternative of the
Bi-aperiodic locked case), with the target definition §4.1 pp. 25–26 (fourth branch: axis, no
point on an axis, regular hexagon symmetric about the axis). Subtask of #1053.

Route. Every axis `w` of `S` is parallel to `v` (`mllbs_parallel`): some point `y` is off the line
of `w` (else `S` is a Half-disk), the reflection in `w` preserves `μ` (`mu_frame`), so it sends `y`
into its class `{y, r y}`, hence to `r y`, and two reflections agreeing off the centre have
parallel lines. So no point lies on an axis (`hoff`), branches 1–3 of `IsTargetMap` are
impossible, `primeSet S = S` and `σ` is the identity; in branch 4 the hexagon target of `a` lies
on `ℓ'` on `a`'s side (`mllbs_hex_target`, subtask #1097) and that point is in `a`'s sector
(`mllbs_perp_reachable`, subtask #1096). The argument holds for every `IsTargetMap` witness, in
particular for the chosen one.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69 (the walker's target lies on `ℓ'` and is reachable) | `mllbs_hex_reachable` | PROVED (through subtasks #1096 `mllbs_perp_reachable`, #1097 `mllbs_hex_target`, both sorry-free; standard axioms only) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- First coordinate of the reflection of `x` in the line through `c` with direction `v`: the centre's coordinate, plus twice the projection coefficient `dot (x - c) v / dot v v` times `v`'s first coordinate, minus the first coordinate of `x - c`. -/
private theorem mllbs_refl0 (c v x : P) : (reflect c v x).ofLp 0 =
    c.ofLp 0 + 2 * (dot (x - c) v / dot v v) * v.ofLp 0 - (x.ofLp 0 - c.ofLp 0) := by
  simp [reflect, mul_div_assoc]

/-- Second coordinate of the reflection of `x` in the line through `c` with direction `v`: the centre's coordinate, plus twice the projection coefficient `dot (x - c) v / dot v v` times `v`'s second coordinate, minus the second coordinate of `x - c`. -/
private theorem mllbs_refl1 (c v x : P) : (reflect c v x).ofLp 1 =
    c.ofLp 1 + 2 * (dot (x - c) v / dot v v) * v.ofLp 1 - (x.ofLp 1 - c.ofLp 1) := by
  simp [reflect, mul_div_assoc]

/-- The squared norm of a nonzero point `v` is positive: `0 < dot v v` under `hv : v ≠ 0`. -/
private theorem mllbs_dot_pos {v : P} (hv : v ≠ 0) : 0 < dot v v :=
  ucf_dot_pos hv

/-- First coordinate of the difference `x - c` is the difference of the first coordinates. -/
private theorem mllbs_sub0 (x c : P) : (x - c).ofLp 0 = x.ofLp 0 - c.ofLp 0 := by simp
/-- Second coordinate of the difference `x - c` is the difference of the second coordinates. -/
private theorem mllbs_sub1 (x c : P) : (x - c).ofLp 1 = x.ofLp 1 - c.ofLp 1 := by simp

/-- A point fixed by the reflection in a line lies on the line. -/
private theorem mllbs_fix_online {c v x : P} (hv : v ≠ 0) (h : reflect c v x = x) :
    cross v (x - c) = 0 := by
  have hvv := mllbs_dot_pos hv
  have h0 := congrArg (fun z : P => z.ofLp 0) h
  have h1 := congrArg (fun z : P => z.ofLp 1) h
  simp only [mllbs_refl0, mllbs_refl1] at h0 h1
  set k := dot (x - c) v / dot v v
  have e0 : x.ofLp 0 - c.ofLp 0 = k * v.ofLp 0 := by linarith
  have e1 : x.ofLp 1 - c.ofLp 1 = k * v.ofLp 1 := by linarith
  unfold cross
  rw [mllbs_sub0, mllbs_sub1, e0, e1]
  ring

/-- A point on a line is fixed by the reflection in it. -/
private theorem mllbs_online_fix {c v x : P} (hv : v ≠ 0) (h : cross v (x - c) = 0) :
    reflect c v x = x := by
  have hvv := mllbs_dot_pos hv
  unfold cross at h
  rw [mllbs_sub0, mllbs_sub1] at h
  obtain ⟨k, hkd⟩ : ∃ k, dot (x - c) v / dot v v = k := ⟨_, rfl⟩
  have hk : k * dot v v = dot (x - c) v := by rw [← hkd]; exact div_mul_cancel₀ _ hvv.ne'
  unfold dot at hk hvv
  rw [mllbs_sub0, mllbs_sub1] at hk
  have e0 : (k * v.ofLp 0 - (x.ofLp 0 - c.ofLp 0)) * dot v v = 0 := by
    unfold dot; linear_combination v.ofLp 0 * hk + v.ofLp 1 * h
  have e1 : (k * v.ofLp 1 - (x.ofLp 1 - c.ofLp 1)) * dot v v = 0 := by
    unfold dot; linear_combination v.ofLp 1 * hk - v.ofLp 0 * h
  have hvv' : dot v v ≠ 0 := by unfold dot; exact hvv.ne'
  have f0 := (mul_eq_zero.1 e0).resolve_right hvv'
  have f1 := (mul_eq_zero.1 e1).resolve_right hvv'
  apply mlg_pt_ext
  · rw [mllbs_refl0, hkd]; linarith
  · rw [mllbs_refl1, hkd]; linarith

/-- Reflections in the lines of `w` and of a nonzero multiple of `w` agree. -/
private theorem mllbs_reflect_smul (c w : P) {μ : ℝ} (hμ : μ ≠ 0) (x : P) :
    reflect c (μ • w) x = reflect c w x := by
  unfold reflect
  have e : dot (x - c) (μ • w) = μ * dot (x - c) w := by
    unfold dot; simp; ring
  have e2 : dot (μ • w) (μ • w) = μ * μ * dot w w := by
    unfold dot; simp; ring
  rw [e, e2, smul_smul]
  by_cases hw : dot w w = 0
  · simp [hw]
  · congr 2
    field_simp

/-- Two reflections agreeing at a point other than the centre have parallel directions. -/
private theorem mllbs_parallel {c v w y : P} (hv : v ≠ 0) (hw : w ≠ 0) (hy : y ≠ c)
    (h : reflect c w y = reflect c v y) : ∃ μ : ℝ, μ ≠ 0 ∧ v = μ • w := by
  have hvv := mllbs_dot_pos hv
  have hww := mllbs_dot_pos hw
  have hyy : 0 < dot (y - c) (y - c) := mllbs_dot_pos (sub_ne_zero.2 hy)
  have h0 := congrArg (fun z : P => z.ofLp 0) h
  have h1 := congrArg (fun z : P => z.ofLp 1) h
  simp only [mllbs_refl0, mllbs_refl1] at h0 h1
  set k := dot (y - c) v / dot v v with hk
  set k' := dot (y - c) w / dot w w with hk'
  have e0 : k' * w.ofLp 0 = k * v.ofLp 0 := by linarith
  have e1 : k' * w.ofLp 1 = k * v.ofLp 1 := by linarith
  have hcr : cross v w = 0 := by
    unfold cross
    by_cases hk0 : k = 0
    · have hd : dot (y - c) v = 0 := by
        rw [hk, div_eq_zero_iff] at hk0
        exact hk0.resolve_right hvv.ne'
      have hk'0 : k' = 0 := by
        have : k' * dot w w = 0 := by
          unfold dot; rw [hk0] at e0 e1
          linear_combination w.ofLp 0 * e0 + w.ofLp 1 * e1
        exact (mul_eq_zero.1 this).resolve_right hww.ne'
      have hd' : dot (y - c) w = 0 := by
        rw [hk', div_eq_zero_iff] at hk'0
        exact hk'0.resolve_right hww.ne'
      unfold dot at hd hd' hyy
      have : (v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0) * dot (y - c) (y - c) = 0 := by
        unfold dot
        linear_combination ((y - c).ofLp 0 * w.ofLp 1 - (y - c).ofLp 1 * w.ofLp 0) * hd
          + ((y - c).ofLp 1 * v.ofLp 0 - (y - c).ofLp 0 * v.ofLp 1) * hd'
      exact (mul_eq_zero.1 this).resolve_right hyy.ne'
    · have f0 : v.ofLp 0 = k' / k * w.ofLp 0 := by
        rw [div_mul_eq_mul_div, eq_div_iff hk0]; linarith
      have f1 : v.ofLp 1 = k' / k * w.ofLp 1 := by
        rw [div_mul_eq_mul_div, eq_div_iff hk0]; linarith
      rw [f0, f1]; ring
  refine ⟨dot v w / dot w w, ?_, ?_⟩
  · intro h0'
    rw [div_eq_zero_iff] at h0'
    have hvw : dot v w = 0 := h0'.resolve_right hww.ne'
    unfold cross at hcr
    unfold dot at hvw hvv hww
    have : dot v v * dot w w = 0 := by
      unfold dot
      linear_combination (v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1) * hvw
        + (v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0) * hcr
    unfold dot at this
    nlinarith
  · obtain ⟨m, hmd⟩ : ∃ m, dot v w / dot w w = m := ⟨_, rfl⟩
    have hm : m * dot w w = dot v w := by rw [← hmd]; exact div_mul_cancel₀ _ hww.ne'
    rw [hmd]
    unfold cross at hcr
    unfold dot at hm hww
    have hww' : w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 ≠ 0 := hww.ne'
    apply mlg_pt_ext
    · simp only [PiLp.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hww'
      linear_combination (-w.ofLp 0) * hm + w.ofLp 1 * hcr
    · simp only [PiLp.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hww'
      linear_combination (-w.ofLp 1) * hm - w.ofLp 0 * hcr

/-- Lemma 5.3.12, `n = 6` alternative: `S` is a Valid Bi-aperiodic set of six points on its `SEC`
with axis `v` and no point on the axis; all points except `q` and its mirror image lie strictly on
one side of the perpendicular `ℓ'` to the axis at the centre, `q` on the other closed side. Then
the point `a` next to `q` (not the mirror of `q`) reaches its target (which lies on `ℓ'`). -/
theorem mllbs_hex_reachable {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hB : IsBiAperiodic S) (hcard : S.card = 6) {v : P} (hax : IsAxis S v)
    (hcl : ∀ x ∈ S, analogyClass S x = {x, reflect (center S) v x})
    (hoff : ∀ x ∈ S, reflect (center S) v x ≠ x) {t : ℝ} {q a : P} (hq : q ∈ S) (ha : a ∈ S)
    (hqa : Consecutive S q a) (hap : a ≠ reflect (center S) v q)
    (hpos : ∀ x ∈ S, x ≠ q → x ≠ reflect (center S) v q → 0 < t * dot v (x - center S))
    (hneg : t * dot v (q - center S) ≤ 0) :
    Reachable S a (target S a) := by
  have hr := ft_radius_pos hS
  have hne : S.Nonempty := ⟨q, hq⟩
  have hC : ¬ IsCoRadial S := hS.2.1
  have hP : primeSet S = S := acc_primeSet hr hsec
  have hE : extPts S = S := Finset.filter_true_of_mem hsec
  have hpar : ∀ w, IsAxis S w → ∃ μ : ℝ, μ ≠ 0 ∧ v = μ • w := by
    intro w hw
    have hs : dot w w ≠ 0 := (mllbs_dot_pos hw.1).ne'
    obtain ⟨y, hy, hyr⟩ : ∃ y ∈ S, reflect (center S) w y ≠ y := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      exact hS.2.2.1 ⟨w, hw.1, fun x hx => (mllbs_fix_online hw.1 (hall x hx)).le⟩
    have hFr : (mlgFrame (center S) (mlgRef w w) (mlgRef_orth hs rfl)).toLocal =
        reflect (center S) w := funext (mlgRef_reflect hs)
    have hmu := mu_frame (mlgFrame (center S) (mlgRef w w) (mlgRef_orth hs rfl)) hne hC hy
    rw [hFr, hw.2] at hmu
    have hmem : reflect (center S) w y ∈ S := by
      have h' := Finset.mem_image_of_mem (reflect (center S) w) hy
      rwa [hw.2] at h'
    have hin : reflect (center S) w y ∈ analogyClass S y := Finset.mem_filter.2 ⟨hmem, hmu⟩
    rw [hcl y hy, Finset.mem_insert, Finset.mem_singleton] at hin
    have hyc : y ≠ center S := by
      intro h
      have h' := hsec y hy
      unfold OnSEC at h'
      rw [h, dist_self] at h'
      linarith
    exact mllbs_parallel hax.1 hw.1 hyc (hin.resolve_left hyr)
  have hnoax : ¬ ∃ x ∈ S, OnSomeAxis S x := by
    rintro ⟨x, hx, w, hw, hon⟩
    obtain ⟨μ, hμ, hvw⟩ := hpar w hw
    apply hoff x hx
    rw [hvw, mllbs_reflect_smul _ _ hμ]
    exact mllbs_online_fix hw.1 hon
  have key : ∀ τ, IsTargetMap S τ → Reachable S a (τ a) := by
    intro τ hτ
    obtain ⟨σ, φ, τ', hbody⟩ := hτ
    dsimp only at hbody
    rw [hP] at hbody
    obtain ⟨-, hσfix, hiso, hτeq, hbr⟩ := hbody
    have hσa : σ a = a := hσfix a (by rw [hE]; exact ha)
    rw [hτeq a ha, hσa]
    rcases hbr with ⟨hna, -⟩ | ⟨hna, -⟩ | ⟨-, hocc, -⟩ | ⟨-, -, w, hw, hsym, hnon, hnear⟩
    · exact absurd ⟨v, hax⟩ hna
    · exact absurd ⟨v, hax⟩ hna
    · exact absurd hocc hnoax
    · obtain ⟨μ, hμ, hvw⟩ := hpar w hw
      have hrefl : ∀ x, reflect (center S) v x = reflect (center S) w x := by
        intro x
        rw [hvw]
        exact mllbs_reflect_smul _ _ hμ x
      have hdot : ∀ x, dot v x = μ * dot w x := by
        intro x
        rw [hvw]
        unfold dot
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      have hoff' : ∀ x ∈ S, reflect (center S) w x ≠ x := fun x hx => by
        rw [← hrefl]; exact hoff x hx
      have hap' : a ≠ reflect (center S) w q := by rw [← hrefl]; exact hap
      have hpos' : ∀ x ∈ S, x ≠ q → x ≠ reflect (center S) w q →
          0 < (t * μ) * dot w (x - center S) := by
        intro x hx h1 h2
        have h3 := hpos x hx h1 (by rw [hrefl]; exact h2)
        rwa [hdot, ← mul_assoc] at h3
      have hneg' : (t * μ) * dot w (q - center S) ≤ 0 := by
        have h3 := hneg
        rwa [hdot, ← mul_assoc] at h3
      obtain ⟨h0, hs⟩ := mllbs_hex_target hS hsec hcard hw hoff' hq ha hqa hap' hpos' hneg'
        hiso hsym hnon hnear
      have hTd : dist (τ' a) (center S) = radius S := by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hiso.1.mapsTo ha))
        rw [dist_eq_norm, ← hj]
        exact acc_poly_norm _ hr.le _ _ _
      exact mllbs_perp_reachable hS hsec hw hoff' hq ha hqa hap' hpos' hneg' hTd h0 hs
  have hex : ∃ τ, IsTargetMap S τ := lct_axis_exists_target hS hsec ⟨v, hax⟩
  unfold target
  split_ifs
  exact key _ (Classical.choose_spec hex)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
