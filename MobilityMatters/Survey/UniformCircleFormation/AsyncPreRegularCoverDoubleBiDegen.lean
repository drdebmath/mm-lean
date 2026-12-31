module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SupuniquePartner

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.2.20, the degenerate case of two consecutive still points

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.20 pp. 46-47 (case `p0q0 = p1q1`).
Subtask of #1349.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.20, equal relative angles of consecutive still points impossible | `dbf_degenerate` | PROVED |

Proof. Angles are measured clockwise from `p` around `c = center S` (`dbd_nrm_polar`). Let `A₀`
be the angle of `p` against the normal of its edge, reduced to `(-π, π]`; `R cos A₀ = ρ cos(π/n)`
and `R ≤ ρ` (`dbd_edge_le`) give `|A₀| ≤ π/n`. The hypothesis `hdeg` at one phase gives
`cw(p, q) · n = 4π N` with an integer `N ≥ 1` (`q ≠ p`), so `cw(p, q) ≥ 4π/n`. The companion of a
still point on its marked edge is a mover `g y` on the ray of `y ∈ M`, at distance `≤ R` and with
the same support value, so its clockwise offset `s` satisfies `cos A₀ ≤ cos (A₀ - s)` (`dbd_cos_ge`),
hence `s ≤ 2A₀` if `A₀ ≥ 0`, and `s = 0` or `s ≥ 2π + 2A₀` if `A₀ < 0` (`dbd_arc`). For `A₀ ≥ 0`
the companion of `p` gives a point of `S` strictly between `p` and `cwNext S p`; for `A₀ < 0` the
companion of `q` does, or lies on the ray of `q` (`fc_theta_inj`). Both contradict `fc_next_spec`.
`h2`, `hH`, `hMS`, `hMc` are not needed. Imports unchanged. Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Squared Euclidean norm of a plane point `v` is the sum of the squares of its two coordinates. -/
theorem dbd_normsq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]


/-- Inner product of `u` with the unit vector `(cos θ, sin θ)` is `u 0 * cos θ + u 1 * sin θ`. -/
theorem dbd_inner (u : P) (θ : ℝ) :
    inner ℝ u (!₂[Real.cos θ, Real.sin θ] : P) =
      u.ofLp 0 * Real.cos θ + u.ofLp 1 * Real.sin θ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  try ring

/-- Polar coordinates of `x - c`. -/
theorem dbd_polar0 {x c : P} (h : x ≠ c) :
    (x - c).ofLp 0 = ‖x - c‖ * Real.cos (argAt c x) ∧
      (x - c).ofLp 1 = ‖x - c‖ * Real.sin (argAt c x) := by
  have hn := ucf_cplx_norm (x - c)
  set z : ℂ := ⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ with hzdef
  have hz : z ≠ 0 := by
    intro h0
    apply h
    have h1 : ‖x - c‖ = 0 := by rw [← hn, h0, norm_zero]
    exact sub_eq_zero.1 (norm_eq_zero.1 h1)
  have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have ha : argAt c x = Complex.arg z := rfl
  rw [ha, Complex.cos_arg hz, Complex.sin_arg, ← hn]
  have e0 : ‖z‖ * (z.re / ‖z‖) = z.re := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hn0, mul_one]
  have e1 : ‖z‖ * (z.im / ‖z‖) = z.im := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hn0, mul_one]
  exact ⟨e0.symm, e1.symm⟩

/-- The clockwise angle `cw c a b` equals `argAt c a - argAt c b` minus some integer multiple of `2π`. -/
theorem dbd_cw_eq (c a b : P) : ∃ k : ℤ,
    cw c a b = argAt c a - argAt c b - (k : ℝ) * (2 * Real.pi) :=
  ⟨toIcoDiv Real.two_pi_pos 0 (argAt c a - argAt c b), by unfold cw; rw [toIcoMod, zsmul_eq_mul]⟩

/-- Support value against an edge normal, in polar form measured clockwise from `p`. -/
theorem dbd_nrm_polar {c x : P} (hx : x ≠ c) (p : P) (ψ : ℝ) (n k : ℕ) :
    inner ℝ (x - c) (polyEdgesNormal ψ n k) =
      ‖x - c‖ * Real.cos ((argAt c p - (ψ + Real.pi * (2 * (k : ℝ) + 1) / n)) - cw c p x) := by
  obtain ⟨hx0, hx1⟩ := dbd_polar0 hx
  obtain ⟨m, hm⟩ := dbd_cw_eq c p x
  rw [hm, show argAt c p - (ψ + Real.pi * (2 * (k : ℝ) + 1) / n) -
      (argAt c p - argAt c x - (m : ℝ) * (2 * Real.pi)) =
      (argAt c x - (ψ + Real.pi * (2 * (k : ℝ) + 1) / n)) + (m : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_sub]
  rw [polyEdgesNormal, dbd_inner, hx0, hx1]
  ring

/-- For `ρ > 0`, the vector `(ρ cos θ, ρ sin θ)` has norm at most `ρ`. -/
theorem dbd_vec_le {ρ θ : ℝ} (hρ : 0 < ρ) :
    ‖(!₂[ρ * Real.cos θ, ρ * Real.sin θ] : P)‖ ≤ ρ := by
  have h := dbd_normsq (!₂[ρ * Real.cos θ, ρ * Real.sin θ] : P)
  have e0 : (!₂[ρ * Real.cos θ, ρ * Real.sin θ] : P).ofLp 0 = ρ * Real.cos θ := by
    rfl
  have e1 : (!₂[ρ * Real.cos θ, ρ * Real.sin θ] : P).ofLp 1 = ρ * Real.sin θ := by
    rfl
  rw [e0, e1] at h
  have hcs := Real.cos_sq_add_sin_sq θ
  have h2 : ‖(!₂[ρ * Real.cos θ, ρ * Real.sin θ] : P)‖ ^ 2 = ρ ^ 2 := by
    rw [h]; linear_combination ρ ^ 2 * hcs
  nlinarith [norm_nonneg (!₂[ρ * Real.cos θ, ρ * Real.sin θ] : P)]

/-- A point of an edge of the regular polygon `(o, ρ, φ)` is within `ρ` of `o`. -/
theorem dbd_edge_le {o x : P} {ρ φ : ℝ} {n k : ℕ} (hρ : 0 < ρ)
    (hx : x ∈ supEdge o ρ φ n k) : ‖x - o‖ ≤ ρ := by
  have hV : ∀ i, polyVertex o ρ φ n i ∈ Metric.closedBall o ρ := by
    intro i
    rw [Metric.mem_closedBall, dist_eq_norm, polyVertex, add_sub_cancel_left]
    exact dbd_vec_le hρ
  have hm := (convex_closedBall o ρ).segment_subset (hV k) (hV (k + 1)) hx
  rwa [Metric.mem_closedBall, dist_eq_norm] at hm

/-- In a finite set of two points, every member `x` has another member `y ≠ x`. -/
theorem dbd_two {s : Finset P} (hs : s.card = 2) {x : P} (hx : x ∈ s) : ∃ y ∈ s, y ≠ x :=
  ucf_two_partner hs hx

/-- If `|x| ≤ π` and `cos y ≤ cos x`, then `|x| ≤ |y|`. -/
theorem dbd_abs {x y : ℝ} (hx : |x| ≤ Real.pi) (h : Real.cos y ≤ Real.cos x) : |x| ≤ |y| := by
  by_contra hlt
  push Not at hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg y) hx hlt
  rw [Real.cos_abs, Real.cos_abs] at this
  linarith

/-- Where `cos (A₀ - s) ≥ cos A₀` for `s ∈ [0, 2π)` and `|A₀| ≤ π/2`. -/
theorem dbd_arc {A0 s : ℝ} (hA : |A0| ≤ Real.pi / 2) (hs0 : 0 ≤ s) (hs1 : s < 2 * Real.pi)
    (hc : Real.cos A0 ≤ Real.cos (A0 - s)) :
    (0 ≤ A0 → s ≤ 2 * A0) ∧ (A0 < 0 → s = 0 ∨ 2 * Real.pi + 2 * A0 ≤ s) := by
  have hpi := Real.pi_pos
  obtain ⟨hA1, hA2⟩ := abs_le.1 hA
  by_cases hu : -Real.pi ≤ A0 - s
  · have hb := dbd_abs (abs_le.2 ⟨hu, by linarith⟩) hc
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    refine ⟨fun h0 => ?_, fun h0 => Or.inl ?_⟩
    · rw [abs_of_nonneg h0] at hb1
      linarith
    · rw [abs_of_neg h0] at hb1
      exact le_antisymm (by linarith) hs0
  · push Not at hu
    have hb := dbd_abs (x := A0 - s + 2 * Real.pi) (y := A0)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [Real.cos_add_two_pi]; exact hc)
    obtain ⟨-, hb2⟩ := abs_le.1 hb
    refine ⟨fun h0 => ?_, fun h0 => Or.inr ?_⟩
    · rw [abs_of_nonneg h0] at hb2
      linarith
    · rw [abs_of_neg h0] at hb2
      linarith

/-- If `0 < r ≤ R`, `0 < c0` and `R * c0 = r * c1`, then `c0 ≤ c1`. -/
theorem dbd_cos_ge {r R c0 c1 h : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hc0 : 0 < c0)
    (h1 : h = R * c0) (h2 : h = r * c1) : c0 ≤ c1 := by
  by_contra hlt
  push Not at hlt
  have e1 := mul_lt_mul_of_pos_left hlt hr
  have e2 := mul_le_mul_of_nonneg_right hrR hc0.le
  linarith

/-- Two cw-consecutive still points on marked edges of a centred marked supporting polygon of a
non-companion completion cannot make the same angle with their edge normals. -/
theorem dbf_degenerate {S M T : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hH : ¬ IsHalfDisk S) (hMS : M ⊆ S)
    (hMc : ∃ z ∈ S, M = analogyClass S z) (hF : ∀ x ∈ S, x ∉ M → OnSEC S x)
    (hT : T ∈ pfsComp S M) (hcT : center T = center S) (hrT : radius T = radius S)
    {ρ φ : ℝ} {pm : ℕ} (hms : IsMarkedSupporting T (center S) ρ φ pm)
    (hst : ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
      p ∈ supEdge (center S) ρ φ T.card (2 * i + pm) →
        q ∈ supEdge (center S) ρ φ T.card (2 * i + pm) → p = q)
    {p : P} (hp : p ∈ S) (hpM : p ∉ M) (hqM : cwNext S p ∉ M) {a b : ℕ}
    (ha : p ∈ supEdge (center S) ρ φ T.card (2 * a + pm))
    (hb : cwNext S p ∈ supEdge (center S) ρ φ T.card (2 * b + pm))
    (hdeg : ∀ ψ : ℝ, inner ℝ (p - center S) (polyEdgesNormal ψ T.card (2 * a + pm)) =
      inner ℝ (cwNext S p - center S) (polyEdgesNormal ψ T.card (2 * b + pm))) : False := by
  have _u1 := h2
  have _u2 := hH
  have _u3 := hMS
  have _u4 := hMc
  have _u5 := hcT
  have _u6 := hrT
  have hTS : T.card = S.card := pfs_card hT
  obtain ⟨-, g, -, hTg, hfix, hray⟩ := hT
  have hρ : 0 < ρ := hms.1
  obtain ⟨m, hm⟩ := hms.2.1
  have hne : (S.erase p).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hp]; omega)
  obtain ⟨hqmem, hmin⟩ := fc_next_spec hne
  obtain ⟨q, hq⟩ : ∃ q, cwNext S p = q := ⟨_, rfl⟩
  rw [hq] at hqmem hmin hqM hb hdeg
  have hqp : q ≠ p := Finset.ne_of_mem_erase hqmem
  have hqS : q ∈ S := Finset.mem_of_mem_erase hqmem
  have hpR : ‖p - center S‖ = radius S := by rw [← dist_eq_norm]; exact hF p hp hpM
  have hqR : ‖q - center S‖ = radius S := by rw [← dist_eq_norm]; exact hF q hqS hqM
  have hR : 0 < radius S := by
    by_contra hle
    push Not at hle
    have h1 : p - center S = 0 :=
      norm_eq_zero.1 (le_antisymm (by rw [hpR]; exact hle) (norm_nonneg _))
    have h1' : q - center S = 0 :=
      norm_eq_zero.1 (le_antisymm (by rw [hqR]; exact hle) (norm_nonneg _))
    apply hqp
    rw [sub_eq_zero.1 h1', sub_eq_zero.1 h1]
  have hpc : p ≠ center S := by
    intro h; rw [h, sub_self, norm_zero] at hpR; linarith
  have hqc : q ≠ center S := by
    intro h; rw [h, sub_self, norm_zero] at hqR; linarith
  have hn6 : (6 : ℝ) ≤ T.card := by exact_mod_cast (show 6 ≤ T.card by omega)
  have hnpos : (0 : ℝ) < T.card := by linarith
  have hpi := Real.pi_pos
  have hπn : Real.pi / T.card < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hnpos two_pos]
    nlinarith
  have hcosn : 0 < Real.cos (Real.pi / T.card) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hnpos], hπn⟩
  -- the companion of a still point on its marked edge
  have hpart : ∀ (e : ℕ) (x : P), x ∈ S → x ∉ M →
      x ∈ supEdge (center S) ρ φ T.card (2 * e + pm) →
      ∃ y ∈ S, y ∈ M ∧ ∃ r : ℝ, 0 < r ∧ r ≤ radius S ∧
        ρ * Real.cos (Real.pi / T.card) = r * Real.cos ((argAt (center S) p -
          (φ + Real.pi * (2 * ((2 * e + pm : ℕ) : ℝ) + 1) / T.card)) - cw (center S) p y) := by
    intro e x hxS hxM hxE
    have hxT : x ∈ T := by
      rw [hTg, ← hfix x hxS hxM]; exact Finset.mem_image_of_mem g hxS
    have hE : (T.filter fun z => z ∈ segment ℝ (polyVertex (center S) ρ φ T.card (2 * e + pm))
        (polyVertex (center S) ρ φ T.card (2 * e + pm + 1))).card = 2 := (hms.2.2 e).1
    obtain ⟨x', hx'f, hx'ne⟩ := dbd_two hE (Finset.mem_filter.2 ⟨hxT, hxE⟩)
    obtain ⟨hx'T, hx'E⟩ := Finset.mem_filter.1 hx'f
    rw [hTg] at hx'T
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.1 hx'T
    have hyM : y ∈ M := by
      by_contra hyM
      rw [hfix y hyS hyM] at hx'ne hx'E
      exact hx'ne (hst e y x hyS hxS hyM hxM hx'E hxE)
    obtain ⟨k, hk, hgy, hlo, hhi⟩ := hray y hyM
    have hgc : g y ≠ center S := by
      intro h; rw [h, dist_self] at hlo; linarith
    refine ⟨y, hyS, hyM, dist (g y) (center S), by linarith, hhi, ?_⟩
    have hv := supUnique_sv_eq (center S) ρ φ T.card (2 * e + pm) hx'E
    rw [dbd_nrm_polar hgc p] at hv
    have hcw : cw (center S) p (g y) = cw (center S) p y := by
      unfold cw; rw [pcd_argAt hk hgy]
    rw [hcw, ← dist_eq_norm] at hv
    exact hv.symm
  -- the angle `A₀` of `p` against its edge normal
  have hRρ : radius S ≤ ρ := by rw [← hpR]; exact dbd_edge_le hρ ha
  have hpA := supUnique_sv_eq (center S) ρ φ T.card (2 * a + pm) ha
  rw [dbd_nrm_polar hpc p, fc_cw_self, hpR] at hpA
  obtain ⟨A0, j, hA0mem, hj⟩ : ∃ A0 : ℝ, ∃ j : ℤ,
      A0 ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) ∧
        A0 + (j : ℝ) * (2 * Real.pi) = argAt (center S) p -
          (φ + Real.pi * (2 * ((2 * a + pm : ℕ) : ℝ) + 1) / T.card) :=
    ⟨_, _, toIocMod_mem_Ioc Real.two_pi_pos _ _, by
      rw [← zsmul_eq_mul]; exact toIocMod_add_toIocDiv_zsmul Real.two_pi_pos _ _⟩
  have hGa : ∀ t, Real.cos (argAt (center S) p -
      (φ + Real.pi * (2 * ((2 * a + pm : ℕ) : ℝ) + 1) / T.card) - t) = Real.cos (A0 - t) := by
    intro t
    rw [show argAt (center S) p - (φ + Real.pi * (2 * ((2 * a + pm : ℕ) : ℝ) + 1) / T.card) - t =
      (A0 - t) + (j : ℝ) * (2 * Real.pi) by linear_combination -hj, Real.cos_add_int_mul_two_pi]
  rw [hGa, sub_zero] at hpA
  have hcosA0 : 0 < Real.cos A0 := by nlinarith [mul_pos hρ hcosn]
  have hcmp : Real.cos (Real.pi / T.card) ≤ Real.cos A0 := by
    by_contra hlt
    push Not at hlt
    have e1 := mul_lt_mul_of_pos_left hlt hR
    have e2 := mul_le_mul_of_nonneg_right hRρ hcosn.le
    linarith
  have hA0abs : |A0| ≤ Real.pi / T.card := by
    have hA0pi : |A0| ≤ Real.pi := abs_le.2 ⟨hA0mem.1.le, by linarith [hA0mem.2]⟩
    have := dbd_abs hA0pi hcmp
    rwa [abs_of_pos (div_pos Real.pi_pos hnpos)] at this
  have hA0n : |A0| * T.card ≤ Real.pi := (le_div_iff₀ hnpos).1 hA0abs
  have hA0half : |A0| ≤ Real.pi / 2 := le_trans hA0abs hπn.le
  -- the clockwise angle from `p` to `q` is a positive multiple of `4π/n`
  have htq0 := fc_cw_mem (center S) p q
  have htqpos : 0 < cw (center S) p q := by
    rcases htq0.1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hqp
      exact fc_theta_inj (x := p) hC hqS hp (by rw [fc_cw_self]; exact h.symm)
  have hd0 := hdeg (argAt (center S) p - Real.pi * (2 * ((2 * a + pm : ℕ) : ℝ) + 1) / T.card)
  rw [dbd_nrm_polar hpc p, dbd_nrm_polar hqc p, fc_cw_self, hpR, hqR] at hd0
  simp only [sub_add_cancel, sub_self, Real.cos_zero, mul_one] at hd0
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1
    (mul_left_cancel₀ hR.ne' (hd0.symm.trans (mul_one _).symm))
  have hkey : cw (center S) p q * T.card = 4 * Real.pi * ((a : ℝ) - b - k * m) := by
    have hnn : (T.card : ℝ) * (T.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnpos.ne'
    have hnr : (T.card : ℝ) = 2 * m := by rw [hm]; push_cast; ring
    have hk' := hk
    push_cast at hk'
    linear_combination (T.card : ℝ) * hk' + 4 * Real.pi * ((a : ℝ) - b) * hnn -
      2 * Real.pi * k * hnr
  have htq4 : 4 * Real.pi ≤ cw (center S) p q * T.card := by
    rw [hkey]
    have hpos : (0 : ℝ) < (a : ℝ) - b - k * m := by
      have := mul_pos htqpos hnpos
      rw [hkey] at this
      by_contra hle
      push Not at hle
      nlinarith
    have e : ((a : ℝ) - b - k * m) = (((a : ℤ) - b - k * m : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hpos
    have hz : (0 : ℤ) < (a : ℤ) - b - k * m := by exact_mod_cast hpos
    have h1 : (1 : ℝ) ≤ (((a : ℤ) - b - k * m : ℤ) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ (a : ℤ) - b - k * m by omega)
    rw [e]
    nlinarith
  rcases le_or_gt 0 A0 with hA0 | hA0
  · -- the companion of `p` lies clockwise strictly before `q`
    obtain ⟨y1, hy1S, hy1M, r1, hr1, hr1R, h1⟩ := hpart a p hp hpM ha
    rw [hGa] at h1
    have hc := dbd_cos_ge hr1 hr1R hcosA0 hpA.symm h1
    have hs := fc_cw_mem (center S) p y1
    have hL := (dbd_arc hA0half hs.1 hs.2 hc).1 hA0
    have hy1e : y1 ∈ S.erase p := Finset.mem_erase.2 ⟨fun h => hpM (h ▸ hy1M), hy1S⟩
    have hle := hmin y1 hy1e
    rw [abs_of_nonneg hA0] at hA0n
    have e1 := mul_le_mul_of_nonneg_right hle hnpos.le
    have e2 := mul_le_mul_of_nonneg_right hL hnpos.le
    nlinarith
  · -- the companion of `q` lies on the ray of `q` or clockwise strictly before it
    obtain ⟨y2, hy2S, hy2M, r2, hr2, hr2R, h2'⟩ := hpart b q hqS hqM hb
    have hGb : ∀ t, Real.cos (argAt (center S) p -
        (φ + Real.pi * (2 * ((2 * b + pm : ℕ) : ℝ) + 1) / T.card) - t) =
          Real.cos (A0 - (t - cw (center S) p q)) := by
      intro t
      rw [show argAt (center S) p - (φ + Real.pi * (2 * ((2 * b + pm : ℕ) : ℝ) + 1) / T.card) - t =
        (A0 - (t - cw (center S) p q)) + ((k + j : ℤ) : ℝ) * (2 * Real.pi) by
          rw [Int.cast_add]; linear_combination -hk - hj, Real.cos_add_int_mul_two_pi]
    rw [hGb] at h2'
    have hc := dbd_cos_ge hr2 hr2R hcosA0 hpA.symm h2'
    have hs := fc_cw_mem (center S) p y2
    have hy2e : y2 ∈ S.erase p := Finset.mem_erase.2 ⟨fun h => hpM (h ▸ hy2M), hy2S⟩
    have hle := hmin y2 hy2e
    have hs0 : 0 ≤ cw (center S) p y2 - cw (center S) p q := by linarith
    have hs1 : cw (center S) p y2 - cw (center S) p q < 2 * Real.pi := by linarith [htq0.1]
    rcases (dbd_arc hA0half hs0 hs1 hc).2 hA0 with h0 | h0
    · have := fc_theta_inj hC hy2S hqS (by linarith : cw (center S) p y2 = cw (center S) p q)
      exact hqM (this ▸ hy2M)
    · rw [abs_of_neg hA0] at hA0n
      have hlt : cw (center S) p q < -2 * A0 := by linarith [hs.2]
      have e1 := mul_lt_mul_of_pos_right hlt hnpos
      linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
