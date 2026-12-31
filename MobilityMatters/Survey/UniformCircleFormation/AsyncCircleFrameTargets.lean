module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSub
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrCplxNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSuper
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrMove
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrDistSq
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FtZeroOf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFramePoly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameReloc
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetFrame
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetAsymUnique

@[expose] public section

/-!
# Uniform circle formation in ASYNC: footprints, principal relocations and targets

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 pp. 22–24, footprints and relocations | `std_footSet_valid`, `std_relocation_valid` | PROVED |
| Flocchini2017Uniform §4.1 p. 23, principal relocation | `std_principalReloc_spec`, `std_principalReloc_frame` | PROVED (via subtask #1060, `AsyncCircleFrameReloc`: existence, uniqueness and frame transport) |
| Flocchini2017Uniform Prop. 4.1.12 and Remark 4.1.13, targets | `std_target_frame` | PROVED (via subtasks #1060, #1061 `AsyncCircleTargetFrame`, #1062 `AsyncCircleTargetAsymUnique`, and the symmetric uniqueness `target_eq_of_isTargetMap_axis` of #997/#1026) |
| Flocchini2017Uniform §4.1 p. 26, targets of all-SEC sets | `std_target_onSEC` | PROVED |

Proof notes. `E(S)` determines `SED(S)` (`ft_sed_sub`, `ft_sed_super`): moving the centre a
little towards every point on the circle would strictly cover all points (`ft_move`). A closed
half-plane through the centre containing `E(S)` has points of `E(S)` at both ends of its boundary
line (`ft_antipodal`); the sign of `sin (cw c e p)` is that of `-cross (e - c) (p - c)`
(`ft_sin_cw`), so a relocation inside a main sector keeps the open side of that line. Targets of
all-SEC sets are polygon vertices or the identity fallback. The principal relocation is the unique
one, so `principalReloc` commutes with frames. A frame conjugates a point-target correspondence
into one of the transformed set (and `invFrame` back), so existence transports; uniqueness on `S`
(axis and axis-free cases) identifies `target` with any correspondence.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Squared distance from `x` to the point obtained by moving `c` by `t • d`: the distance
squared to `c`, minus `2 * t * dot d (x - c)`, plus `t ^ 2 * dot d d`. -/
theorem ft_dist_sq (x c d : P) (t : ℝ) :
    dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d := by
  exact ucf_dist_sq_add_smul x c d t

/-- `dot d d` is non-negative: it is the sum of the squares of the coordinates of `d`. -/
theorem ft_dot_self_nonneg (d : P) : 0 ≤ dot d d :=
  fr_dot_self_nonneg d

/-- Moving the centre of a smallest enclosing disk towards every point on its circle is
impossible. -/
theorem ft_move {S : Finset P} {c d : P} {r : ℝ} (h : IsSED S c r)
    (hd : ∀ e ∈ S, dist e c = r → 0 < dot d (e - c)) : False := by
  exact ucf_move h hd

/-- A smallest enclosing disk is already the smallest enclosing disk of the points on its circle. -/
theorem ft_sed_sub {S E : Finset P} {c : P} {r : ℝ} (h : IsSED S c r) (hE : E ⊆ S)
    (hEall : ∀ x ∈ S, dist x c = r → x ∈ E) : IsSED E c r :=
  ucf_sed_sub h hE hEall

/-- `E(S)` determines `SED(S)`: any set between `E(S)` and `SED(S)` has the same disk. -/
theorem ft_sed_super {S T : Finset P} (hS : S.Nonempty) (hE : extPts S ⊆ T)
    (hT : ∀ t ∈ T, dist t (center S) ≤ radius S) : IsSED T (center S) (radius S) :=
  ucf_sed_super (isSED_center hS) hE hT

/-- If `S` is nonempty, `T` contains every external point `extPts S` of `S`, and every point
of `T` lies on `SEC S` (`OnSEC S t`), then `T` has the same smallest enclosing disk as `S`:
`center T = center S` and `radius T = radius S`. -/
theorem ft_center_radius {S T : Finset P} (hS : S.Nonempty) (hE : extPts S ⊆ T)
    (hT : ∀ t ∈ T, OnSEC S t) : center T = center S ∧ radius T = radius S :=
  fr_center_radius hS hE hT

/-- A `Valid` set `S` has positive `SED` radius: `IsValid S` gives at least five points, so
two distinct points of `S` force `radius S > 0`. -/
theorem ft_radius_pos {S : Finset P} (hS : IsValid S) : 0 < radius S :=
  fr_radius_pos hS

/-- A set on `SEC(S)` (positive radius) with the same disk is Waiting. -/
theorem ft_waiting {S T : Finset P} (hr : 0 < radius S) (hT : ∀ t ∈ T, OnSEC S t)
    (hcr : center T = center S ∧ radius T = radius S) : IsWaiting T := by
  classical
  refine ⟨fun x hx h3 => ?_, fun x hx => ?_⟩
  · have h1 : dist x (center S) = radius S := hT x hx
    have h2 : dist x (center T) < radius T / 3 := h3
    rw [hcr.1, hcr.2, h1] at h2
    linarith
  · exfalso
    obtain ⟨hxT, hxn⟩ := Finset.mem_filter.1 hx
    apply hxn
    show dist x (center T) = radius T
    rw [hcr.1, hcr.2]; exact hT x hxT

/-- The cross product is linear in its second argument: scaling `w` by `a` scales
`cross v w` by `a`. -/
theorem ft_cross_smul (v w : P) (a : ℝ) : cross v (a • w) = a * cross v w := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-- The footprint `foot S x` displaced from `center S` is `x - center S` rescaled by
`radius S / dist x (center S)`, i.e. moved radially onto `SEC S`. -/
theorem ft_foot_sub {S : Finset P} (x : P) :
    foot S x - center S = (radius S / dist x (center S)) • (x - center S) := by
  unfold foot; abel

/-- With `0 ≤ radius S` and `x ≠ center S` (so the rescaling in `foot S x` is defined),
the footprint `foot S x` lies on `SEC S`: `OnSEC S (foot S x)`. -/
theorem ft_foot_onSEC {S : Finset P} (hr : 0 ≤ radius S) {x : P} (hx : x ≠ center S) :
    OnSEC S (foot S x) := by
  have hd : 0 < dist x (center S) := dist_pos.2 hx
  show dist (foot S x) (center S) = radius S
  rw [dist_eq_norm, ft_foot_sub, norm_smul, ← dist_eq_norm, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  field_simp

/-- No point `x ∈ S` of a `Valid` set `S` is the `SED` centre `center S`. -/
theorem ft_ne_center {S : Finset P} (hS : IsValid S) {x : P} (hx : x ∈ S) : x ≠ center S := by
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ x := by
    by_contra hno
    push Not at hno
    have : S.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by rw [hno a ha, hno b hb]
    have := hS.1; omega
  exact fc_ne_center hS.2.1 hx hy (Ne.symm hyx)

/-- The footprint set `footSet S` (the image of `S` under `foot S`) of a `Valid` set `S`
is again `Valid`, and every point of `footSet S` lies on `SEC (footSet S)`. -/
theorem std_footSet_valid {S : Finset P} (hS : IsValid S) :
    IsValid (footSet S) ∧ ∀ x ∈ footSet S, OnSEC (footSet S) x := by
  classical
  have hr := ft_radius_pos hS
  have hSn : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  have hon : ∀ t ∈ footSet S, OnSEC S t := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    exact ft_foot_onSEC hr.le (ft_ne_center hS hx)
  have hE : extPts S ⊆ footSet S := by
    intro e he
    obtain ⟨heS, heo⟩ := fc_ext_mem he
    refine Finset.mem_image.2 ⟨e, heS, ?_⟩
    have h1 : dist e (center S) = radius S := heo
    unfold foot
    rw [h1, div_self hr.ne', one_smul]; abel
  have hcr := ft_center_radius hSn hE hon
  have honT : ∀ x ∈ footSet S, OnSEC (footSet S) x := by
    intro x hx
    show dist x (center (footSet S)) = radius (footSet S)
    rw [hcr.1, hcr.2]; exact hon x hx
  refine ⟨⟨?_, fc_noCoRad_onSEC hon, ?_, Or.inr (ft_waiting hr hon hcr)⟩, honT⟩
  · rw [footSet, Finset.card_image_of_injOn]
    · exact hS.1
    intro x hx y hy hxy
    by_contra hne
    apply hS.2.1
    refine ⟨x, hx, y, hy, hne, ?_⟩
    have hxc := ft_ne_center hS hx
    have hyc := ft_ne_center hS hy
    have e1 : foot S x - center S = foot S y - center S := by
      have : foot S x = foot S y := hxy
      rw [this]
    rw [ft_foot_sub, ft_foot_sub] at e1
    exact Or.inr (Or.inr ⟨_, _, div_pos hr (dist_pos.2 hxc), div_pos hr (dist_pos.2 hyc), e1⟩)
  · rintro ⟨v, hv0, hv⟩
    apply hS.2.2.1
    refine ⟨v, hv0, fun x hx => ?_⟩
    have h1 := hv (foot S x) (Finset.mem_image.2 ⟨x, hx, rfl⟩)
    rw [hcr.1, ft_foot_sub, ft_cross_smul] at h1
    have hpos : 0 < radius S / dist x (center S) := div_pos hr (dist_pos.2 (ft_ne_center hS hx))
    by_contra hc
    push Not at hc
    have := mul_pos hpos hc
    linarith

/-! ## Signs of clockwise angles -/

/-- Thin application of `ucf_cplx_ne` (`Shared/FrCplxNe`). -/
theorem ft_cplx_ne {c p : P} (hp : p ≠ c) : (⟨(p - c).ofLp 0, (p - c).ofLp 1⟩ : ℂ) ≠ 0 :=
  ucf_cplx_ne hp

/-- For `e ≠ c` and `p ≠ c`, the sine of the clockwise angle `cw c e p` from `e` to `p`
about `c`, times the norms of the complex vectors for `e - c` and `p - c`, equals
`-cross (e - c) (p - c)`: the sign of `sin (cw c e p)` is the sign of that negative cross
product. -/
theorem ft_sin_cw {c e p : P} (he : e ≠ c) (hp : p ≠ c) :
    Real.sin (cw c e p) * (‖(⟨(e - c).ofLp 0, (e - c).ofLp 1⟩ : ℂ)‖ *
      ‖(⟨(p - c).ofLp 0, (p - c).ofLp 1⟩ : ℂ)‖) = -cross (e - c) (p - c) := by
  set ze : ℂ := ⟨(e - c).ofLp 0, (e - c).ofLp 1⟩ with hze
  set zp : ℂ := ⟨(p - c).ofLp 0, (p - c).ofLp 1⟩ with hzp
  have hze0 : ze ≠ 0 := ft_cplx_ne he
  have hzp0 : zp ≠ 0 := ft_cplx_ne hp
  have hne : 0 < ‖ze‖ := norm_pos_iff.2 hze0
  have hnp : 0 < ‖zp‖ := norm_pos_iff.2 hzp0
  have hs : Real.sin (cw c e p) = Real.sin (argAt c e - argAt c p) := by
    unfold cw
    rw [toIcoMod, zsmul_eq_mul]
    exact Real.sin_sub_int_mul_two_pi _ _
  rw [hs, Real.sin_sub]
  unfold argAt
  rw [← hze, ← hzp, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hze0, Complex.cos_arg hzp0]
  field_simp
  simp only [hze, hzp, cross]
  ring

/-- A non-negative real `y` with `Real.sin y < 0` exceeds `Real.pi`: on `[0, Real.pi]`
the sine is non-negative. -/
theorem ft_pi_lt_of_sin_neg {y : ℝ} (h0 : 0 ≤ y) (h : Real.sin y < 0) : Real.pi < y := by
  by_contra hle
  push Not at hle
  have := Real.sin_nonneg_of_nonneg_of_le_pi h0 hle
  linarith

/-- Between `Real.pi` and `2 * Real.pi`, the sine is negative. -/
theorem ft_sin_neg_of {y : ℝ} (h1 : Real.pi < y) (h2 : y < 2 * Real.pi) : Real.sin y < 0 := by
  have := Real.sin_pos_of_pos_of_lt_pi (x := y - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

/-- The Lagrange identity for the plane. -/
theorem ft_lagrange (w u p : P) :
    dot w u * cross w p - cross w u * dot w p = dot w w * cross u p := by
  simp only [dot, cross]; ring

/-- Thin application of `ucf_zero_of` (`Shared/FtZeroOf`). -/
theorem ft_zero_of {w p : P} (hw : w ≠ 0) (hc : cross w p = 0) (hd : dot w p = 0) : p = 0 :=
  ucf_zero_of hw hc hd


/-- A closed half-plane through the centre containing `E(S)` has points of `E(S)` at both ends of
its boundary line (direction `s • w`). -/
theorem ft_antipodal {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S) {w : P} (hw : w ≠ 0)
    (hE : ∀ e ∈ extPts S, cross w (e - center S) ≤ 0) {s : ℝ} (hs : s ≠ 0) :
    ∃ e ∈ extPts S, cross w (e - center S) = 0 ∧ 0 < s * dot w (e - center S) := by
  classical
  by_contra hno
  push Not at hno
  set c := center S
  let d : ℝ → P := fun ε => !₂[w.ofLp 1, -w.ofLp 0] - (ε * s) • w
  have hdot : ∀ ε (e : P), dot (d ε) (e - c) = -cross w (e - c) - ε * (s * dot w (e - c)) := by
    intro ε e
    simp only [d, dot, cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    ring
  have hev : ∀ e ∈ extPts S, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < dot (d ε) (e - c) := by
    intro e he
    simp only [hdot]
    rcases lt_or_eq_of_le (hE e he) with hlt | heq
    · have hc : Continuous fun ε : ℝ => -cross w (e - c) - ε * (s * dot w (e - c)) := by fun_prop
      have h0 : (0 : ℝ) < (fun ε : ℝ => -cross w (e - c) - ε * (s * dot w (e - c))) 0 := by
        simp; linarith
      exact nhdsWithin_le_nhds (continuousAt_const.eventually_lt hc.continuousAt h0)
    · have hle := hno e he heq
      have hne : s * dot w (e - c) ≠ 0 := by
        intro h0
        have hd0 : dot w (e - c) = 0 := (mul_eq_zero.1 h0).resolve_left hs
        have := ft_zero_of hw heq hd0
        exact fc_sec_ne hr (fc_ext_mem he).2 (sub_eq_zero.1 this)
      have hlt : s * dot w (e - c) < 0 := lt_of_le_of_ne hle hne
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [heq]
      have : 0 < ε * -(s * dot w (e - c)) := mul_pos hε (by linarith)
      linarith
  have hall := (Filter.eventually_all_finset (extPts S)).2 hev
  obtain ⟨ε, hε⟩ := hall.exists
  exact ft_move (isSED_center hS) (d := d ε) fun e he hd =>
    hε e (Finset.mem_filter.2 ⟨he, hd⟩)

theorem std_relocation_valid {S R : Finset P} (hS : IsValid S) (hR : IsRelocation S R) :
    IsValid (extPts S ∪ R) ∧ ∀ x ∈ extPts S ∪ R, OnSEC (extPts S ∪ R) x := by
  classical
  obtain ⟨f, hf, rfl⟩ := hR
  have hr := ft_radius_pos hS
  have hSn : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  set T := extPts S ∪ (intPts S).image f with hTdef
  have hon : ∀ t ∈ T, OnSEC S t := fc_union_onSEC hf
  have hcr := ft_center_radius hSn Finset.subset_union_left hon
  have honT : ∀ x ∈ T, OnSEC T x := by
    intro x hx
    show dist x (center T) = radius T
    rw [hcr.1, hcr.2]; exact hon x hx
  refine ⟨⟨?_, fc_noCoRad_onSEC hon, ?_, Or.inr (ft_waiting hr hon hcr)⟩, honT⟩
  · have hdisj : Disjoint (extPts S) ((intPts S).image f) := by
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 he'
      rcases (hf.2 x hx).2 with h | h
      · have := h e he; rw [hfx] at this; exact lt_irrefl _ this
      · have := h e he; rw [hfx, fc_cw_self] at this
        linarith [(fc_cw_mem (center S) e x).1]
    rw [hTdef, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf.1, extPts,
      intPts, Finset.card_filter_add_card_filter_not]
    exact hS.1
  · rintro ⟨w, hw0, hw⟩
    rw [hcr.1] at hw
    set c := center S
    have hE : ∀ e ∈ extPts S, cross w (e - c) ≤ 0 := fun e he => hw e (Finset.mem_union_left _ he)
    obtain ⟨x, hxS, hx⟩ : ∃ x ∈ S, 0 < cross w (x - c) := by
      by_contra hno
      push Not at hno
      exact hS.2.2.1 ⟨w, hw0, hno⟩
    have hxI : x ∈ intPts S := by
      refine Finset.mem_filter.2 ⟨hxS, fun hxo => ?_⟩
      have := hE x (Finset.mem_filter.2 ⟨hxS, hxo⟩)
      linarith
    have hfx : cross w (f x - c) ≤ 0 :=
      hw (f x) (Finset.mem_union_right _ (Finset.mem_image_of_mem f hxI))
    have hxc : x ≠ c := fc_int_ne hSn hS.2.1 hxI
    have hfxc : f x ≠ c := fc_sec_ne hr (hf.2 x hxI).1
    obtain ⟨e1, he1, hc1, hd1⟩ := ft_antipodal hSn hr hw0 hE (s := 1) one_ne_zero
    obtain ⟨e2, he2, hc2, hd2⟩ := ft_antipodal hSn hr hw0 hE (s := -1) (by norm_num)
    have he1c : e1 ≠ c := fc_sec_ne hr (fc_ext_mem he1).2
    have he2c : e2 ≠ c := fc_sec_ne hr (fc_ext_mem he2).2
    have hww : 0 < dot w w := by
      rcases lt_or_eq_of_le (ft_dot_self_nonneg w) with h | h
      · exact h
      · exact absurd (ft_zero_of hw0 (by simp [cross]; ring) h.symm) hw0
    -- signs of the cross products with the two ends of the boundary line
    have l1 := ft_lagrange w (e1 - c) (x - c)
    have l1' := ft_lagrange w (e1 - c) (f x - c)
    have l2 := ft_lagrange w (e2 - c) (x - c)
    have l2' := ft_lagrange w (e2 - c) (f x - c)
    rw [hc1, zero_mul, sub_zero] at l1 l1'
    rw [hc2, zero_mul, sub_zero] at l2 l2'
    simp only [one_mul] at hd1
    have hd2' : dot w (e2 - c) < 0 := by linarith
    have s1 := ft_sin_cw he1c hxc
    have s1' := ft_sin_cw he1c hfxc
    have s2 := ft_sin_cw he2c hxc
    have s2' := ft_sin_cw he2c hfxc
    have n1 := norm_pos_iff.2 (ft_cplx_ne he1c)
    have n2 := norm_pos_iff.2 (ft_cplx_ne he2c)
    have nx := norm_pos_iff.2 (ft_cplx_ne hxc)
    have nf := norm_pos_iff.2 (ft_cplx_ne hfxc)
    -- the clockwise angles from `e1`
    have cA : 0 < cross (e1 - c) (x - c) := by
      have : 0 < dot w (e1 - c) * cross w (x - c) := mul_pos hd1 hx
      rw [l1] at this; exact pos_of_mul_pos_right this hww.le
    have cB : cross (e1 - c) (f x - c) ≤ 0 := by
      have : dot w (e1 - c) * cross w (f x - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd1.le hfx
      rw [l1'] at this
      by_contra hh; push Not at hh; have := mul_pos hww hh; linarith
    have cA2 : cross (e2 - c) (x - c) < 0 := by
      have : dot w (e2 - c) * cross w (x - c) < 0 := mul_neg_of_neg_of_pos hd2' hx
      rw [l2] at this
      by_contra hh; push Not at hh; have := mul_nonneg hww.le hh; linarith
    have cB2 : 0 ≤ cross (e2 - c) (f x - c) := by
      have : 0 ≤ dot w (e2 - c) * cross w (f x - c) := mul_nonneg_of_nonpos_of_nonpos hd2'.le hfx
      rw [l2'] at this
      by_contra hh; push Not at hh; have := mul_neg_of_pos_of_neg hww hh; linarith
    have sA : Real.sin (cw c e1 x) < 0 := by
      by_contra hh; push Not at hh; have := mul_nonneg hh (mul_pos n1 nx).le; linarith
    have sB : 0 ≤ Real.sin (cw c e1 (f x)) := by
      by_contra hh; push Not at hh; have := mul_neg_of_neg_of_pos hh (mul_pos n1 nf); linarith
    have sA2 : 0 < Real.sin (cw c e2 x) := by
      by_contra hh; push Not at hh
      have := mul_nonpos_of_nonpos_of_nonneg hh (mul_pos n2 nx).le; linarith
    have sB2 : Real.sin (cw c e2 (f x)) ≤ 0 := by
      by_contra hh; push Not at hh; have := mul_pos hh (mul_pos n2 nf); linarith
    obtain ⟨A0, A1⟩ := fc_cw_mem c e1 x
    obtain ⟨B0, B1⟩ := fc_cw_mem c e1 (f x)
    obtain ⟨A20, A21⟩ := fc_cw_mem c e2 x
    obtain ⟨B20, B21⟩ := fc_cw_mem c e2 (f x)
    have hA : Real.pi < cw c e1 x := ft_pi_lt_of_sin_neg A0 sA
    have hB : cw c e1 (f x) ≤ Real.pi := by
      by_contra hh; push Not at hh; have := ft_sin_neg_of hh B1; linarith
    have hA2 : 0 < cw c e2 x ∧ cw c e2 x < Real.pi := by
      refine ⟨lt_of_le_of_ne A20 fun h => by rw [← h, Real.sin_zero] at sA2; exact lt_irrefl _ sA2,
        lt_of_le_of_ne ?_ fun h => by rw [h, Real.sin_pi] at sA2; exact lt_irrefl _ sA2⟩
      by_contra hh; push Not at hh
      have := ft_sin_neg_of hh A21; linarith
    have hB2 : cw c e2 (f x) = 0 ∨ Real.pi ≤ cw c e2 (f x) := by
      by_contra hh; push Not at hh
      have := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne B20 (Ne.symm hh.1)) hh.2
      linarith
    rcases (hf.2 x hxI).2 with h | h
    · have h1 := h e1 he1
      rw [fc_cw_trans c e1 x (f x), fc_cw_trans c e1 x e1, fc_cw_self,
        fc_tm_neg (by linarith) (by linarith), fc_tm_neg (by linarith) (by linarith)] at h1
      linarith
    · have h2 := h e2 he2
      rw [fc_cw_trans c e2 (f x) x, fc_cw_trans c e2 (f x) e2, fc_cw_self] at h2
      rcases hB2 with hb | hb
      · rw [hb, sub_zero, sub_self, fc_tm_zero, fc_tm_nonneg A20 A21] at h2
        linarith
      · rw [fc_tm_neg (by linarith) (by linarith), fc_tm_neg (by linarith) (by linarith)] at h2
        linarith

theorem ft_valid_nonempty {S : Finset P} (hS : IsValid S) : S.Nonempty :=
  Finset.card_pos.1 (by have := hS.1; omega)

theorem std_principalReloc_spec {S : Finset P} (hS : IsValid S) :
    IsPrincipalRelocation S (principalReloc S) := by
  have h := fr_principalReloc_exists hS
  unfold principalReloc
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

theorem std_principalReloc_frame (F : Frame) {S : Finset P} (hS : IsValid S) :
    principalReloc (S.image F.toLocal) = (principalReloc S).image F.toLocal := by
  have hV : IsValid (S.image F.toLocal) := (isValid_frame F (ft_valid_nonempty hS)).2 hS
  exact fr_principalReloc_unique hV (std_principalReloc_spec hV)
    (fr_principalRelocation_frame F hS (std_principalReloc_spec hS))

/-- On a Valid set every point-target correspondence agrees with `target` (Remark 4.1.13). -/
theorem ft_target_eq {U : Finset P} (hU : IsValid U) {τ : P → P} (hτ : IsTargetMap U τ) :
    ∀ x ∈ U, target U x = τ x := by
  by_cases ha : HasAxis (primeSet U)
  · exact target_eq_of_isTargetMap_axis hU ha hτ
  · exact target_eq_of_isTargetMap_noAxis hU (std_principalReloc_spec hU) ha hτ

theorem std_target_frame (F : Frame) {S : Finset P} (hS : IsValid S) {x : P} (hx : x ∈ S) :
    target (S.image F.toLocal) (F.toLocal x) = F.toLocal (target S x) := by
  have hV : IsValid (S.image F.toLocal) := (isValid_frame F (ft_valid_nonempty hS)).2 hS
  have hFx : F.toLocal x ∈ S.image F.toLocal := Finset.mem_image_of_mem _ hx
  by_cases h : ∃ τ, IsTargetMap S τ
  · obtain ⟨τ, hτ⟩ := h
    have hτF := tf_isTargetMap_frame F hS (std_principalReloc_frame F hS) hτ
    rw [ft_target_eq hV hτF _ hFx, ft_target_eq hS hτ x hx]
    simp only [invFrame_toLocal]
  · have h' : ¬ ∃ τ, IsTargetMap (S.image F.toLocal) τ := by
      rintro ⟨τ, hτ⟩
      have hτG := tf_isTargetMap_frame (invFrame F) hV (std_principalReloc_frame (invFrame F) hV) hτ
      rw [image_invFrame] at hτG
      exact h ⟨_, hτG⟩
    unfold target
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h)]

theorem std_target_onSEC {S : Finset P} (hS : IsValid S)
    (hSEC : ∀ x ∈ S, OnSEC S x) {x : P} (hx : x ∈ S) : OnSEC S (target S x) := by
  unfold target
  split_ifs with h
  · obtain ⟨σ, φ, τ', hσ, -, hτ', heq, -⟩ := Classical.choose_spec h
    rw [heq x hx]
    have hm := hτ'.1.mapsTo (hσ.1.mapsTo hx)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hm)
    rw [← hi]
    have hr : 0 ≤ radius S := by
      have := (isSED_center (S := S) ⟨x, hx⟩).1 x hx
      exact le_trans dist_nonneg this
    show dist _ (center S) = radius S
    rw [polyVertex, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (radius S * Real.cos (φ + 2 * Real.pi * i / S.card)) ^ 2 +
        (radius S * Real.sin (φ + 2 * Real.pi * i / S.card)) ^ 2 = radius S ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq (φ + 2 * Real.pi * i / S.card)]]
    exact Real.sqrt_sq hr
  · exact hSEC x hx

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
