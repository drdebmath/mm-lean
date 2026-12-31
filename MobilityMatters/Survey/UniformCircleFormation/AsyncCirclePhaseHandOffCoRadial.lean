module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a Co-radial hand-off waits for its radial movers (Lemma 5.3.6)

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.3.5-5.3.6 pp. 59-63. Piece of hub #1296.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 63 (time t4, Co-radial case) | `handoff_coRadial_wait` | PROVED (Co-radial hand-off, assuming collision freedom) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- If `u` and `v` are nonzero and lie on the same ray (`SameRay ℝ u v`), then `u` is a positive real scalar multiple of `v`: the conclusion supplies such a scalar `k` with `0 < k` and `u = k • v`. -/
private theorem handoffWait_ray_scalar {u v : P} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : SameRay ℝ u v) : ∃ k : ℝ, 0 < k ∧ u = k • v := by
  obtain ⟨a, b, ha, hb, he⟩ := h.exists_pos hu hv
  refine ⟨b / a, div_pos hb ha, (smul_right_injective P ha.ne') ?_⟩
  change a • u = a • ((b / a) • v)
  rw [smul_smul, mul_comm a (b / a), div_mul_cancel₀ _ ha.ne']
  exact he

/-- Polar coordinates of `x` relative to `c`: the first coordinate of `x - c` is `‖zc (x - c)‖ * Real.cos (argAt c x)`, and the second coordinate is `‖zc (x - c)‖ * Real.sin (argAt c x)`, where `zc` is the complex representation and `argAt c x` is the argument of `x` seen from `c`. -/
private theorem handoffWait_polar (c x : P) :
    ‖zc (x - c)‖ * Real.cos (argAt c x) = (x - c).ofLp 0 ∧
    ‖zc (x - c)‖ * Real.sin (argAt c x) = (x - c).ofLp 1 := by
  constructor
  · change ‖zc (x - c)‖ * Real.cos (zc (x - c)).arg = (zc (x - c)).re
    exact Complex.norm_mul_cos_arg _
  · change ‖zc (x - c)‖ * Real.sin (zc (x - c)).arg = (zc (x - c)).im
    exact Complex.norm_mul_sin_arg _

/-- Trigonometric form of the cross and dot products of the vectors from `c` to `x` and `y` in terms of their norms and the clockwise angle `cw c x y`: `cross (x - c) (y - c) = -(‖zc (x - c)‖ * ‖zc (y - c)‖) * Real.sin (cw c x y)` and `dot (x - c) (y - c) = (‖zc (x - c)‖ * ‖zc (y - c)‖) * Real.cos (cw c x y)`. -/
private theorem handoffWait_cw_trig (c x y : P) :
    cross (x - c) (y - c) =
      -(‖zc (x - c)‖ * ‖zc (y - c)‖) * Real.sin (cw c x y) ∧
    dot (x - c) (y - c) =
      (‖zc (x - c)‖ * ‖zc (y - c)‖) * Real.cos (cw c x y) := by
  let a := argAt c x - argAt c y
  let m : ℤ := toIcoDiv Real.two_pi_pos 0 a
  have hm : cw c x y = a - (m : ℝ) * (2 * Real.pi) := by
    change toIcoMod Real.two_pi_pos 0 a = _
    simp [toIcoMod, m, zsmul_eq_mul, mul_comm]
  have hs : Real.sin (cw c x y) = Real.sin a := by
    rw [hm]
    exact Real.sin_sub_int_mul_two_pi a m
  have hc : Real.cos (cw c x y) = Real.cos a := by
    rw [hm]
    exact Real.cos_sub_int_mul_two_pi a m
  obtain ⟨hcx, hsx⟩ := handoffWait_polar c x
  obtain ⟨hcy, hsy⟩ := handoffWait_polar c y
  dsimp only [a] at hs hc
  constructor
  · rw [hs, Real.sin_sub]
    simp only [cross, ← hcx, ← hsx, ← hcy, ← hsy]
    ring
  · rw [hc, Real.cos_sub]
    simp only [dot, ← hcx, ← hsx, ← hcy, ← hsy]
    ring

/-- For a nonzero vector `u`, the dot product of `u` with itself is strictly positive. -/
private theorem handoffWait_dot_pos {u : P} (hu : u ≠ 0) : 0 < dot u u := by
  unfold dot
  by_cases h₀ : u.ofLp 0 = 0
  · have h₁ : u.ofLp 1 ≠ 0 := by
      intro h₁
      apply zc_ne hu
      apply Complex.ext
      · simpa [zc] using h₀
      · simpa [zc] using h₁
    nlinarith [sq_pos_of_ne_zero h₁, sq_nonneg (u.ofLp 0)]
  · nlinarith [sq_pos_of_ne_zero h₀, sq_nonneg (u.ofLp 1)]

/-- If `x ≠ c`, `k ≠ 0`, and `y - c = k • (x - c)` — so `y` is collinear with `x` about `c` — then the clockwise angle from `x` to `y` about `c` is `0` when `k > 0` (same direction from `c`) and `Real.pi` when `k < 0` (opposite directions from `c`). -/
private theorem handoffWait_cw_collinear {c x y : P} {k : ℝ} (hx : x ≠ c) (hk : k ≠ 0)
    (hy : y - c = k • (x - c)) :
    (0 < k → cw c x y = 0) ∧ (k < 0 → cw c x y = Real.pi) := by
  have hx₀ : x - c ≠ 0 := sub_ne_zero.mpr hx
  have hy₀ : y - c ≠ 0 := by
    rw [hy]
    intro h
    exact (smul_eq_zero.mp h).elim hk hx₀
  have hnorm : 0 < ‖zc (x - c)‖ * ‖zc (y - c)‖ :=
    mul_pos (norm_pos_iff.mpr (zc_ne hx₀)) (norm_pos_iff.mpr (zc_ne hy₀))
  have hcross : cross (x - c) (y - c) = 0 := by
    rw [hy, rif_cross_smul]
    simp [cross, mul_comm]
  have hdot : dot (x - c) (y - c) = k * dot (x - c) (x - c) := by
    rw [hy]
    simp only [dot, PiLp.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hs, hc⟩ := handoffWait_cw_trig c x y
  rw [hcross] at hs
  have hsin : Real.sin (cw c x y) = 0 :=
    (mul_eq_zero.mp hs.symm).resolve_left (neg_ne_zero.mpr hnorm.ne')
  obtain ⟨hlo, hhi⟩ := ucf_cw_mem c x y
  have hz : cw c x y = 0 ∨ cw c x y = Real.pi := by
    by_cases hzero : cw c x y = 0
    · exact Or.inl hzero
    rcases lt_trichotomy (cw c x y) Real.pi with hlt | heq | hgt
    · exact ((Real.sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne hlo (Ne.symm hzero)) hlt).ne' hsin).elim
    · exact Or.inr heq
    · have hp := Real.sin_pos_of_pos_of_lt_pi
        (show 0 < cw c x y - Real.pi by linarith)
        (show cw c x y - Real.pi < Real.pi by linarith)
      rw [Real.sin_sub, hsin, Real.cos_pi, Real.sin_pi] at hp
      linarith
  have hself := handoffWait_dot_pos hx₀
  constructor
  · intro hp
    rcases hz with h | h
    · exact h
    · rw [h, Real.cos_pi, mul_neg_one, hdot] at hc
      linarith [mul_pos hp hself]
  · intro hn
    rcases hz with h | h
    · rw [h, Real.cos_zero, mul_one, hdot] at hc
      linarith [mul_neg_of_neg_of_pos hn hself]
    · exact h

/-- If `a ≠ center S`, `a` and `x` are collinear about `center S` (`cross (a - center S) (x - center S) = 0`), and every other point `e` of `S` satisfies `Real.pi < cw (center S) a e`, then `S` is a Half-disk (`IsHalfDisk S`), witnessed by the principal direction `-(a - center S)`. -/
private theorem handoffWait_half_of_sector {S : Finset P} {a x : P}
    (ha : a ≠ center S) (hx : cross (a - center S) (x - center S) = 0)
    (hsector : ∀ e ∈ S.erase x, Real.pi < cw (center S) a e) : IsHalfDisk S := by
  classical
  refine ⟨-(a - center S), neg_ne_zero.mpr (sub_ne_zero.mpr ha), ?_⟩
  intro e he
  have hneg : -(a - center S) = (-1 : ℝ) • (a - center S) := by simp
  rw [hneg, cross_smul_left]
  by_cases hex : e = x
  · rw [hex, hx, mul_zero]
  have hlow := hsector e (Finset.mem_erase.mpr ⟨hex, he⟩)
  have hhigh := (ucf_cw_mem (center S) a e).2
  have hp := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < cw (center S) a e - Real.pi by linarith)
    (show cw (center S) a e - Real.pi < Real.pi by linarith)
  rw [Real.sin_sub, Real.cos_pi, Real.sin_pi] at hp
  have hsin : Real.sin (cw (center S) a e) ≤ 0 := by linarith
  have hcross : 0 ≤ cross (a - center S) (e - center S) := by
    rw [(handoffWait_cw_trig (center S) a e).1]
    exact mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hsin
  linarith

/-- An outstanding radial leg in the hand-off must be outward and on an unshared ray. -/
private theorem handoffWait_initial_leg {S : Finset P} {x d : P} (hR : 0 < radius S)
    (hc : ¬ IsCentral S) (hh : ¬ IsHalfDisk S) (h : EarlyRadial S x d)
    (hray : SameRay ℝ (d - center S) (x - center S)) (hdx : d ≠ x) :
    ¬ IsCoRadialPt S x ∧ d ∈ segment ℝ x (antiFoot S x) := by
  classical
  obtain ⟨hx, -, q, hq, hd, hsector⟩ := h
  have hqdist : dist q (center S) = radius S / 3 := hq
  have hqc : q ≠ center S := by
    intro he
    rw [he, dist_self] at hqdist
    linarith
  obtain ⟨k, _, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ d - center S = k • (x - center S) := by
    by_cases hdc : d = center S
    · exact ⟨0, le_rfl, by rw [hdc, sub_self, zero_smul]⟩
    · obtain ⟨k, hk, he⟩ := handoffWait_ray_scalar
        (sub_ne_zero.mpr hdc) (sub_ne_zero.mpr hx) hray
      exact ⟨k, hk.le, he⟩
  have hseg := hd
  obtain ⟨a, b, _, hb, hab, he⟩ := hd
  obtain rfl : a = 1 - b := by linarith
  have hbpos : 0 < b := by
    apply lt_of_le_of_ne hb
    intro hbzero
    apply hdx
    simpa [← hbzero] using he.symm
  have hcomb : d - center S =
      (1 - b) • (x - center S) + b • (q - center S) := by
    rw [← he]
    module
  let s := (k - (1 - b)) / b
  have hqscale : q - center S = s • (x - center S) := by
    apply (smul_right_injective P hbpos.ne')
    have hbs : b * s = k - (1 - b) := by
      dsimp only [s]
      rw [mul_comm b, div_mul_cancel₀ _ hbpos.ne']
    change b • (q - center S) = b • (s • (x - center S))
    rw [smul_smul, hbs, sub_smul, ← hk, hcomb]
    abel
  have hsne : s ≠ 0 := by
    intro hs
    rw [hs, zero_smul] at hqscale
    exact hqc (sub_eq_zero.mp hqscale)
  have hrev : x - center S = s⁻¹ • (q - center S) := by
    rw [hqscale, smul_smul, inv_mul_cancel₀ hsne, one_smul]
  have hs : 0 < s := by
    by_contra hn
    have hneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hn) hsne
    apply hh
    rcases hsector with hforward | hbackward
    · have hπ := (handoffWait_cw_collinear hx hsne hqscale).2 hneg
      apply handoffWait_half_of_sector hx (by simp [cross, mul_comm]) (x := x)
      simpa only [hπ] using hforward
    · have hneg' : s⁻¹ < 0 := by
        rw [← one_div]
        exact div_neg_of_pos_of_neg one_pos hneg
      have hπ := (handoffWait_cw_collinear hqc hneg'.ne hrev).2 hneg'
      have hcross : cross (q - center S) (x - center S) = 0 := by
        rw [hrev, rif_cross_smul]
        simp [cross, mul_comm]
      apply handoffWait_half_of_sector hqc hcross
      simpa only [hπ] using hbackward
  have hqx : q = antiFoot S x := by
    have hdist : dist q (center S) = s * dist x (center S) := by
      simp only [dist_eq_norm, hqscale, norm_smul, Real.norm_of_nonneg hs.le]
    have hs' : s = (radius S / 3) / dist x (center S) :=
      (eq_div_iff (dist_pos.mpr hx).ne').mpr (hdist.symm.trans hqdist)
    unfold antiFoot
    rw [← hs', ← hqscale]
    abel
  refine ⟨?_, hqx ▸ hseg⟩
  rintro ⟨e, heS, hxe, heRay⟩
  have hec : e ≠ center S := by
    intro he
    apply hc
    show center S ∈ S
    simpa only [← he] using heS
  obtain ⟨l, hl, hescale⟩ := handoffWait_ray_scalar
    (sub_ne_zero.mpr hec) (sub_ne_zero.mpr hx) heRay.symm
  have hes : e ∈ S.erase x := Finset.mem_erase.mpr ⟨hxe.symm, heS⟩
  rcases hsector with hforward | hbackward
  · have h₁ := (handoffWait_cw_collinear hx hs.ne' hqscale).1 hs
    have h₂ := (handoffWait_cw_collinear hx hl.ne' hescale).1 hl
    have hlt := hforward e hes
    rw [h₁, h₂] at hlt
    exact (lt_irrefl _ hlt)
  · have hi := inv_pos.mpr hs
    have heq : e - center S = (l * s⁻¹) • (q - center S) := by
      rw [← smul_smul, ← hrev, hescale]
    have hp := mul_pos hl hi
    have h₁ := (handoffWait_cw_collinear hqc hi.ne' hrev).1 hi
    have h₂ := (handoffWait_cw_collinear hqc hp.ne' heq).1 hp
    have hlt := hbackward e hes
    rw [h₁, h₂] at hlt
    exact (lt_irrefl _ hlt)

/-- Positive rescaling preserves `SameRay`: when `0 < k`, `0 < l`, `u = k • a` and `v = l • b`, then `u` and `v` are on the same ray if and only if `a` and `b` are on the same ray. -/
private theorem handoffWait_sameRay_iff {a b u v : P} {k l : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hu : u = k • a) (hv : v = l • b) :
    SameRay ℝ u v ↔ SameRay ℝ a b := by
  rw [hu, hv]
  constructor
  · intro h
    have h' := (h.pos_smul_left (inv_pos.mpr hk)).pos_smul_right (inv_pos.mpr hl)
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ hk.ne', inv_mul_cancel₀ hl.ne',
      one_smul, one_smul] at h'
  · intro h
    exact (h.pos_smul_left hk).pos_smul_right hl

/-- The anti-footprint is unchanged under a positive rescaling about the centre: if `T` and `S` have the same centre and radius, `x ≠ center S`, `0 < k`, and `y - center S = k • (x - center S)`, then `antiFoot T y = antiFoot S x`. -/
private theorem handoffWait_end_eq {S T : Finset P} {x y : P} {k : ℝ}
    (hc : center T = center S) (hR : radius T = radius S) (hx : x ≠ center S)
    (hk : 0 < k) (hy : y - center S = k • (x - center S)) :
    antiFoot T y = antiFoot S x := by
  have hd : dist y (center S) = k * dist x (center S) := by
    simp only [dist_eq_norm, hy, norm_smul, Real.norm_of_nonneg hk.le]
  have hd₀ := (dist_pos.mpr hx).ne'
  have he : radius S / 3 / (k * dist x (center S)) * k =
      radius S / 3 / dist x (center S) := by
    field_simp [hk.ne', hd₀]
  unfold antiFoot
  rw [hc, hR, hd, hy, smul_smul, he]

/-- In the Co-radial hand-off case — `5 ≤ S.card`, `S` is neither Central nor a Half-disk, `S` is Co-radial, and some `y ∈ S` is not a Co-radial point and lies in `InInt3 S y` — every destination `D ∈ genDest W Fs Cr S x` is determined by `x`: it is `antiFoot S x` when `x` is not a Co-radial point and lies in `InInt3 S x`, and it is `x` itself otherwise. -/
private theorem handoffWait_dest {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {S : Finset P} {x D : P} (hn : 5 ≤ S.card) (hc : ¬ IsCentral S)
    (hh : ¬ IsHalfDisk S) (hco : IsCoRadial S)
    (hex : ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y)
    (hD : D ∈ genDest W Fs Cr S x) :
    (¬ IsCoRadialPt S x ∧ InInt3 S x → D = antiFoot S x) ∧
      (¬ (¬ IsCoRadialPt S x ∧ InInt3 S x) → D = x) := by
  have hnreg : ¬ IsRegular S := by
    intro hreg
    obtain ⟨y, hy, -, hi⟩ := hex
    have hon : dist y (center S) = radius S := coRadial_regular_onSEC hn hreg y hy
    change dist y (center S) < radius S / 3 at hi
    linarith [dist_nonneg (x := y) (y := center S)]
  have hnpre : ¬ IsPreRegular S := fun hpre =>
    coRadial_preRegular_not_coRadial hn hc hh hpre hco
  rw [genDest, genStep, ite_eq_right hnreg, ite_eq_right hnpre, ite_eq_right hc,
    ite_eq_right hh, ite_eq_left hco, coRadialDest, ite_eq_left hex] at hD
  constructor
  · intro hx
    rw [ite_eq_left hx] at hD
    simpa [orStay] using hD
  · intro hx
    rw [ite_eq_right hx] at hD
    simpa [orStay] using hD

abbrev handoffWaitTrack {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (start : ℕ) (E : Fin n → P) (t : ℕ) : Prop :=
  ∀ i, r.posAt t i ∈ segment ℝ (r.posAt start i) (E i) ∧
    pcPend r t i ∈ segment ℝ (r.posAt t i) (E i)

/-- Fixed radial endpoints are reached in finitely many events when every new Look
commands the corresponding endpoint while any robot still has one to reach. -/
private theorem handoffWait_finish {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (hF : r.Fair)
    {start : ℕ} {E : Fin n → P} (hinit : handoffWaitTrack r start E start)
    (hcmd : ∀ t, handoffWaitTrack r start E t → (∃ i, r.posAt t i ≠ E i) →
      ∀ i D, D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i) → D = E i) :
    ∃ t, start ≤ t ∧ handoffWaitTrack r start E t ∧ ∀ i, r.posAt t i = E i := by
  classical
  by_contra hno
  have hactive : ∀ t, start ≤ t → handoffWaitTrack r start E t →
      ∃ i, r.posAt t i ≠ E i := by
    intro t ht htr
    by_contra h
    push Not at h
    exact hno ⟨t, ht, htr, h⟩
  have hstep : ∀ t, start ≤ t → handoffWaitTrack r start E t → ∀ i,
      r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (E i) ∧
      pcPend r (t + 1) i ∈ segment ℝ (r.posAt (t + 1) i) (E i) := by
    intro t ht htr i
    by_cases hL : r.ev t = .look i ∧ (r.state t).phase i = .idle
    · obtain ⟨hp, -, D, hD, τ, hpe⟩ := pc_look hT r t i hL.2 hL.1
      rw [hp, hpe, hcmd t htr (hactive t ht htr) i D hD]
      exact ⟨left_mem_segment ℝ _ _, stopPoint_mem_segment _ _ _ _⟩
    · obtain ⟨hpe, hp⟩ := pc_other r t i hL
      have hd := (htr i).2
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hd hp, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp hd).trans_left_right (mem_segment_iff_wbtw.mp hp))
  have htrack : ∀ t, start ≤ t → handoffWaitTrack r start E t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hinit
    | succ t ht ih =>
      intro i
      obtain ⟨hp, hd⟩ := hstep t ht ih i
      exact ⟨(convex_segment _ _).segment_subset (ih i).1 (right_mem_segment ℝ _ _) hp, hd⟩
  have hmono : ∀ i, Antitone (fun k => dist (r.posAt (start + k) i) (E i)) := by
    intro i
    apply antitone_nat_of_succ_le
    intro k
    have hk : start ≤ start + k := Nat.le_add_right _ _
    have h := dist_add_dist_of_mem_segment ((hstep _ hk (htrack _ hk) i).1)
    change dist (r.posAt (start + k + 1) i) (E i) ≤ dist (r.posAt (start + k) i) (E i)
    linarith [dist_nonneg (x := r.posAt (start + k) i) (y := r.posAt (start + k + 1) i)]
  obtain ⟨k, hk⟩ := cautious_reaches_endpoints (fun _ => ({0} : Finset ℝ))
    (fun k i => dist (r.posAt (start + k) i) (E i)) (fun _ _ => dist_nonneg) hmono (by
      intro k ⟨i, hi⟩
      obtain ⟨L, hL, hev, hid⟩ := pc_look_after r hF i (start + k)
      obtain ⟨-, hph, D, hD, τ, hpe⟩ := pc_look hT r L i hid hev
      have hsL : start ≤ L := by omega
      have htr := htrack L hsL
      have hDE := hcmd L htr (hactive L hsL htr) i D hD
      obtain ⟨u, hu, hup⟩ := pc_arrives r hF L i hph
      have hm := hmono i (show k ≤ L - start by omega)
      change dist (r.posAt (start + (L - start)) i) (E i) ≤
        dist (r.posAt (start + k) i) (E i) at hm
      rw [show start + (L - start) = L by omega] at hm
      refine ⟨u + 1 - start, by omega, i, ?_⟩
      rw [show start + (u + 1 - start) = u + 1 by omega, hup, hpe, hDE]
      rcases stopPoint_reaches_or_far (r.posAt L i) (E i) τ 1 with hreach | hfar
      · rw [hreach, dist_self]
        exact ⟨hi, Or.inr (Finset.mem_singleton_self 0)⟩
      · have hadd := dist_add_dist_of_mem_segment
          (stopPoint_mem_segment (r.posAt L i) (E i) τ 1)
        exact ⟨by linarith, Or.inl (by linarith)⟩)
  have ht : start ≤ start + k := Nat.le_add_right _ _
  exact hno ⟨start + k, ht, htrack _ ht, fun i => dist_eq_zero.mp (hk i)⟩

/-- A Co-radial configuration that is not Central or Half-disk, whose robots are frozen or on
radial `EarlyRadial` legs, becomes frozen while still Co-radial, not Central and not Half-disk
(procedure Co-radial, first branch: only the non-co-radial robots inside `SED/3` move, to their
anti-feet). -/
theorem handoff_coRadial_wait {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t1 : ℕ}
    (hc : ¬ IsCentral (cfgAt r t1)) (hh : ¬ IsHalfDisk (cfgAt r t1))
    (hco : IsCoRadial (cfgAt r t1))
    (htraj : ∀ i, pcPend r t1 i = r.posAt t1 i ∨
      (EarlyRadial (cfgAt r t1) (r.posAt t1 i) (pcPend r t1 i) ∧
        SameRay ℝ (pcPend r t1 i - center (cfgAt r t1)) (r.posAt t1 i - center (cfgAt r t1)))) :
    ∃ t, t1 ≤ t ∧ FrozenAt r t ∧ ¬ IsCentral (cfgAt r t) ∧ ¬ IsHalfDisk (cfgAt r t) ∧
      IsCoRadial (cfgAt r t) := by
  classical
  let S := cfgAt r t1
  let c := center S
  let R := radius S
  let x₀ := r.posAt t1
  -- The endpoints stay fixed while the first branch of procedure Co-radial is active.
  let eligible (i : Fin n) : Prop := ¬ IsCoRadialPt S (x₀ i) ∧ dist (x₀ i) c < R / 3
  let E (i : Fin n) : P := if eligible i then antiFoot S (x₀ i) else x₀ i
  have hne : S.Nonempty := ⟨_, rif_mem r t1 ⟨0, by omega⟩⟩
  have hR : 0 < R := radius_pos (rif_mem r t1 ⟨0, by omega⟩)
    (rif_mem r t1 ⟨1, by omega⟩)
    (fun he => absurd (hI t1 he) (Fin.ne_of_val_ne (by norm_num)))
  have hbase : ∀ i, x₀ i ≠ c := fun i he =>
    hc (show c ∈ S from he ▸ rif_mem r t1 i)
  have hE : ∀ i, eligible i → E i = antiFoot S (x₀ i) := fun _ hi => ite_eq_left hi
  have hE' : ∀ i, eligible i →
      E i = c + (R / 3 / dist (x₀ i) c) • (x₀ i - c) := by
    intro i hi
    rw [hE i hi]
    rfl
  have hEn : ∀ i, ¬ eligible i → E i = x₀ i := fun _ hi => ite_eq_right hi
  have hErad : ∀ i, eligible i → dist (E i) c = R / 3 := by
    intro i hi
    rw [hE' i hi]
    exact pc_radial_dist (dist_pos.mpr (hbase i)) (by linarith)
  have hstay : ∀ t, handoffWaitTrack r t1 E t → ∀ i, ¬ eligible i →
      r.posAt t i = x₀ i := by
    intro t ht i hi
    have hp := (ht i).1
    rw [hEn i hi] at hp
    exact rif_seg_self hp
  have hscale : ∀ t, handoffWaitTrack r t1 E t → ∀ i,
      ∃ k : ℝ, 0 < k ∧ r.posAt t i - c = k • (x₀ i - c) := by
    intro t ht i
    by_cases hi : eligible i
    · have hp := (ht i).1
      rw [hE' i hi] at hp
      obtain ⟨a, b, ha, hb, hab, he⟩ := rif_seg_ray hp
      have hk : 0 < R / 3 / dist (x₀ i) c :=
        div_pos (by linarith) (dist_pos.mpr (hbase i))
      exact ⟨_, rif_pos_comb ha hb hab hk, he⟩
    · exact ⟨1, one_pos, by rw [hstay t ht i hi, one_smul]⟩
  -- Movements inside SED/3 preserve the old outer boundary points and every robot's ray.
  have hdisk : ∀ t, handoffWaitTrack r t1 E t →
      center (cfgAt r t) = c ∧ radius (cfgAt r t) = R := by
    intro t ht
    apply rif_sed_keep hne
    · intro y hy
      obtain ⟨i, rfl⟩ := rif_cfg r t hy
      have hx := (isSED_center hne).1 _ (rif_mem r t1 i)
      by_cases hi : eligible i
      · exact rif_seg_le hx (by rw [hErad i hi]; linarith) (ht i).1
      · rw [hstay t ht i hi]
        exact hx
    · intro y hy hon
      obtain ⟨i, rfl⟩ := rif_cfg r t1 hy
      have hi : ¬ eligible i := by
        intro hi
        have hlt := hi.2
        have he : dist (x₀ i) c = R := hon
        linarith
      change x₀ i ∈ cfgAt r t
      rw [← hstay t ht i hi]
      exact rif_mem r t i
  have hpair : ∀ t, handoffWaitTrack r t1 E t → ∀ i j,
      CoRadialWith (cfgAt r t) (r.posAt t i) (r.posAt t j) ↔
        CoRadialWith S (x₀ i) (x₀ j) := by
    intro t ht i j
    obtain ⟨k, hk, hi⟩ := hscale t ht i
    obtain ⟨l, hl, hj⟩ := hscale t ht j
    unfold CoRadialWith
    rw [(hdisk t ht).1, handoffWait_sameRay_iff hk hl hi hj]
    exact ⟨fun ⟨hne, hr⟩ => ⟨fun he => hne (congrArg (r.posAt t) (hI t1 he)), hr⟩,
      fun ⟨hne, hr⟩ => ⟨fun he => hne (congrArg x₀ (hI t he)), hr⟩⟩
  have hpoint : ∀ t, handoffWaitTrack r t1 E t → ∀ i,
      IsCoRadialPt (cfgAt r t) (r.posAt t i) ↔ IsCoRadialPt S (x₀ i) := by
    intro t ht i
    constructor
    · rintro ⟨y, hy, hyc⟩
      obtain ⟨j, rfl⟩ := rif_cfg r t hy
      exact ⟨_, rif_mem r t1 j, (hpair t ht i j).1 hyc⟩
    · rintro ⟨y, hy, hyc⟩
      obtain ⟨j, rfl⟩ := rif_cfg r t1 hy
      exact ⟨_, rif_mem r t j, (hpair t ht i j).2 hyc⟩
  have hclass : ∀ t, handoffWaitTrack r t1 E t →
      ¬ IsCentral (cfgAt r t) ∧ ¬ IsHalfDisk (cfgAt r t) ∧ IsCoRadial (cfgAt r t) := by
    intro t ht
    have hcenter := (hdisk t ht).1
    refine ⟨?_, ?_, ?_⟩
    · intro hhcen
      obtain ⟨i, hi⟩ := rif_cfg r t (show center (cfgAt r t) ∈ cfgAt r t from hhcen)
      obtain ⟨k, hk, he⟩ := hscale t ht i
      rw [hi, hcenter, sub_self] at he
      exact (smul_eq_zero.mp he.symm).elim hk.ne' (sub_ne_zero.mpr (hbase i))
    · rintro ⟨v, hv, hall⟩
      apply hh
      refine ⟨v, hv, ?_⟩
      intro y hy
      obtain ⟨i, rfl⟩ := rif_cfg r t1 hy
      obtain ⟨k, hk, he⟩ := hscale t ht i
      have hle := hall (r.posAt t i) (rif_mem r t i)
      rw [hcenter, he, rif_cross_smul] at hle
      exact le_of_mul_le_mul_left (by simpa only [mul_zero] using hle) hk
    · obtain ⟨x, hx, y, hy, hxy, hr⟩ := hco
      obtain ⟨i, rfl⟩ := rif_cfg r t1 hx
      obtain ⟨j, rfl⟩ := rif_cfg r t1 hy
      obtain ⟨hne, hr'⟩ := (hpair t ht i j).2 ⟨hxy, hr⟩
      exact ⟨_, rif_mem r t i, _, rif_mem r t j, hne, hr'⟩
  have hactive : ∀ t, handoffWaitTrack r t1 E t → ∀ i,
      (¬ IsCoRadialPt (cfgAt r t) (r.posAt t i) ∧ InInt3 (cfgAt r t) (r.posAt t i)) ↔
        r.posAt t i ≠ E i := by
    intro t ht i
    obtain ⟨hc', hr'⟩ := hdisk t ht
    unfold InInt3
    rw [hpoint t ht i, hc', hr']
    by_cases hi : eligible i
    · constructor
      · rintro ⟨-, hlt⟩ he
        rw [he, hErad i hi] at hlt
        exact lt_irrefl _ hlt
      · intro he
        exact ⟨hi.1, rif_seg_lt hi.2 (hErad i hi).le (ht i).1 he⟩
    · rw [hstay t ht i hi, hEn i hi]
      exact ⟨fun h => (hi h).elim, fun h => (h rfl).elim⟩
  have hinit : handoffWaitTrack r t1 E t1 := by
    intro i
    refine ⟨left_mem_segment ℝ _ _, ?_⟩
    by_cases hi : pcPend r t1 i = x₀ i
    · rw [hi]
      exact left_mem_segment ℝ _ _
    · rcases htraj i with he | ⟨hleg, hray⟩
      · exact (hi he).elim
      · obtain ⟨hnco, hseg⟩ := handoffWait_initial_leg hR hc hh hleg hray hi
        rw [hE i ⟨hnco, hleg.2.1⟩]
        exact hseg
  have hcmd : ∀ t, handoffWaitTrack r t1 E t → (∃ i, r.posAt t i ≠ E i) →
      ∀ i D, D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i) → D = E i := by
    intro t ht ⟨j, hj⟩ i D hD
    obtain ⟨hcen, hhalf, hcor⟩ := hclass t ht
    have hcard : 5 ≤ (cfgAt r t).card := by rw [rif_card r (hI t)]; exact hn
    obtain ⟨hm, hs⟩ := handoffWait_dest hcard hcen hhalf hcor
      ⟨_, rif_mem r t j, (hactive t ht j).2 hj⟩ hD
    by_cases hi : r.posAt t i = E i
    · exact (hs (fun ha => (hactive t ht i).1 ha hi)).trans hi
    · have hei : eligible i := by
        by_contra hne
        exact hi ((hstay t ht i hne).trans (hEn i hne).symm)
      obtain ⟨hc', hr'⟩ := hdisk t ht
      obtain ⟨k, hk, he⟩ := hscale t ht i
      rw [hm ((hactive t ht i).2 hi), hE i hei]
      exact handoffWait_end_eq hc' hr' (hbase i) hk he
  obtain ⟨t, ht, htr, hend⟩ := handoffWait_finish hT r hF hinit hcmd
  refine ⟨t, ht, (pc_frozen_iff r t).2 ?_, hclass t htr⟩
  intro i
  have hp := (htr i).2
  rw [← hend i] at hp
  exact rif_seg_self hp

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
