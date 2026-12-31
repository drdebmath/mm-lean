module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The mean-angle phase of `x` in `S`: the argument of `x` about the centre of `S`, minus the
excess of the average over `S` of the clockwise angles from `x` over `π (|S| - 1) / |S|` (the
value of that average when the points of `S` are equally spaced, where the angles sum to
`π (|S| - 1)`). -/
noncomputable def symMeanPhase (S : Finset P) (x : P) : ℝ :=
  argAt (center S) x - ((∑ z ∈ S, cw (center S) x z) -
    Real.pi * ((S.card : ℝ) - 1)) / S.card

/-- The mean-angle target of `x`: vertex `0` of the regular `|S|`-gon inscribed in the smallest
enclosing circle of `S` whose vertex `0` has argument `symMeanPhase S x`. -/
noncomputable def symMeanTarget (S : Finset P) (x : P) : P :=
  polyVertex (center S) (radius S) (symMeanPhase S x) S.card 0

/-!
Supporting geometry for Flocchini et al., *Uniform Circle Formation* (2017).
Here all points of the Valid set lie on its smallest enclosing circle.

| Source | Lean result | Status |
| --- | --- | --- |
| pp. 25–26, cyclic point-target correspondence | `symMeanTarget_order` | PROVED for the mean-angle construction |
| p. 26, reflection symmetry of the target correspondence | `symMeanTarget_reflects` | PROVED for the mean-angle construction |
| p. 26, points on an axis coincide with their targets | `symMeanTarget_onAxis` | PROVED for the mean-angle construction |
-/

/-- Reduction modulo `2 * Real.pi` into `[0, 2 * Real.pi)`: `meanOrderMod t` is the unique
representative of `t` modulo `2 * Real.pi` lying in that interval, obtained from
`toIcoMod Real.two_pi_pos 0`. -/
noncomputable abbrev meanOrderMod : ℝ → ℝ :=
  toIcoMod Real.two_pi_pos 0

/-- If `0 ≤ t` and `t < 2 * Real.pi`, then `t` already lies in the interval `[0, 2 * Real.pi)`
used by `meanOrderMod`, so `meanOrderMod t = t`. -/
private theorem meanOrderMod_self {t : ℝ} (h : 0 ≤ t ∧ t < 2 * Real.pi) :
    meanOrderMod t = t := by
  apply (toIcoMod_eq_self Real.two_pi_pos).2
  exact ⟨h.1, by simpa only [zero_add] using h.2⟩

/-- Shifting an angle by `2 * Real.pi` does not change its reduction modulo `2 * Real.pi`:
`meanOrderMod (t + 2 * Real.pi) = meanOrderMod t` for every `t`. -/
private theorem meanOrderMod_add (t : ℝ) :
    meanOrderMod (t + 2 * Real.pi) = meanOrderMod t := by
  simpa only [one_zsmul] using toIcoMod_add_zsmul Real.two_pi_pos 0 t 1

/-- In the half-open interval `0 ≤ t < 2 * Real.pi`, the only angle with `Real.cos t = 1` is `t = 0`. -/
private theorem meanOrder_cos_one {t : ℝ}
    (h₀ : 0 ≤ t) (h₂ : t < 2 * Real.pi) (hc : Real.cos t = 1) : t = 0 := by
  have hz : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  by_cases hπ : t ≤ Real.pi
  · exact Real.injOn_cos ⟨h₀, hπ⟩ hz (hc.trans Real.cos_zero.symm)
  · have he : Real.cos (2 * Real.pi - t) = Real.cos 0 := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, hc, Real.cos_zero]
      ring
    have ht : 2 * Real.pi - t = 0 :=
      Real.injOn_cos ⟨by linarith, by linarith⟩ hz he
    linarith

/-- If `a` and `b` have the same cosine and the same sine, then they differ by an integer multiple
of `2 * Real.pi`, so their reductions modulo `2 * Real.pi` agree: `meanOrderMod a = meanOrderMod b`. -/
private theorem meanOrder_mod_of_trig {a b : ℝ}
    (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) :
    meanOrderMod a = meanOrderMod b := by
  have hm : meanOrderMod (a - b) ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    exact toIcoMod_mem_Ico Real.two_pi_pos 0 (a - b)
  rw [zero_add] at hm
  have he : Real.cos (meanOrderMod (a - b)) = 1 := by
    unfold meanOrderMod
    rw [toIcoMod, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi, Real.cos_sub, hc, hs]
    nlinarith only [Real.sin_sq_add_cos_sq b]
  have hz := meanOrder_cos_one hm.1 hm.2 he
  let k := toIcoDiv Real.two_pi_pos 0 (a - b)
  have hk : a = b + k • (2 * Real.pi) := by
    change a - b - k • (2 * Real.pi) = 0 at hz
    rw [zsmul_eq_mul] at hz ⊢
    linarith only [hz]
  calc
    meanOrderMod a = meanOrderMod (b + k • (2 * Real.pi)) := congrArg meanOrderMod hk
    _ = meanOrderMod b := toIcoMod_add_zsmul Real.two_pi_pos 0 b k

/-- The point obtained from the centre `c` by moving distance `r` in direction `t`: `c` plus the
polar vector `[r * Real.cos t, r * Real.sin t]`. -/
noncomputable def meanOrderPolar (c : P) (r t : ℝ) : P :=
  c + !₂[r * Real.cos t, r * Real.sin t]

/-- Vertex `i` of the `n`-gon with centre `c`, radius `r` and initial angle `t` is the polar point
at angle `t + 2 * Real.pi * i / n`: `polyVertex c r t n i = meanOrderPolar c r (t + 2 * Real.pi * i / n)`. -/
private theorem meanOrder_vertex (c : P) (r t : ℝ) (n i : ℕ) :
    polyVertex c r t n i = meanOrderPolar c r (t + 2 * Real.pi * i / n) := rfl

/-- The first coordinate of `meanOrderPolar c r t` is `c.ofLp 0 + r * Real.cos t`. -/
private theorem meanOrder_polar_x (c : P) (r t : ℝ) :
    (meanOrderPolar c r t).ofLp 0 = c.ofLp 0 + r * Real.cos t := by
  rw [meanOrderPolar, PiLp.add_apply]
  rfl

/-- The second coordinate of `meanOrderPolar c r t` is `c.ofLp 1 + r * Real.sin t`. -/
private theorem meanOrder_polar_y (c : P) (r t : ℝ) :
    (meanOrderPolar c r t).ofLp 1 = c.ofLp 1 + r * Real.sin t := by
  rw [meanOrderPolar, PiLp.add_apply]
  rfl

/-- The polar point is periodic in its angle with period `2 * Real.pi`: shifting `t` by
`-(k : ℝ) * (2 * Real.pi)` for any integer `k` leaves `meanOrderPolar c r t` unchanged. -/
private theorem meanOrder_polar_period (c : P) (r t : ℝ) (k : ℤ) :
    meanOrderPolar c r (t - (k : ℝ) * (2 * Real.pi)) = meanOrderPolar c r t := by
  rw [meanOrderPolar, meanOrderPolar, Real.cos_sub_int_mul_two_pi,
    Real.sin_sub_int_mul_two_pi]

/-- If `0 < r`, then `meanOrderPolar c r t` lies at distance exactly `r` from the centre `c`,
for every angle `t`: `‖meanOrderPolar c r t - c‖ = r`. -/
private theorem meanOrder_polar_norm (c : P) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖meanOrderPolar c r t - c‖ = r := by
  have hx : (meanOrderPolar c r t - c).ofLp 0 = r * Real.cos t := by
    rw [PiLp.sub_apply, meanOrder_polar_x, add_sub_cancel_left]
  have hy : (meanOrderPolar c r t - c).ofLp 1 = r * Real.sin t := by
    rw [PiLp.sub_apply, meanOrder_polar_y, add_sub_cancel_left]
  have he : ‖meanOrderPolar c r t - c‖ ^ 2 = r ^ 2 := by
    rw [mlg_norm_sq, dot, hx, hy]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  have hp : (‖meanOrderPolar c r t - c‖ - r) * (‖meanOrderPolar c r t - c‖ + r) = 0 := by
    linear_combination he
  rcases mul_eq_zero.mp hp with h | h
  · exact sub_eq_zero.mp h
  · linarith only [h, hr, norm_nonneg (meanOrderPolar c r t - c)]

/-- If `0 < r` and `z` lies at distance `r` from `c` (`‖z - c‖ = r`), then `z` is the polar point
at its own argument about `c`: `meanOrderPolar c r (argAt c z) = z`. -/
private theorem meanOrder_polar_arg {c z : P} {r : ℝ}
    (hr : 0 < r) (hz : ‖z - c‖ = r) :
    meanOrderPolar c r (argAt c z) = z := by
  let w : ℂ := ⟨(z - c).ofLp 0, (z - c).ofLp 1⟩
  have hw : ‖w‖ = r := (mlg_cplx_norm _).trans hz
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact hr)
  have hc : Real.cos (argAt c z) = (z - c).ofLp 0 / ‖w‖ := Complex.cos_arg hw₀
  have hs : Real.sin (argAt c z) = (z - c).ofLp 1 / ‖w‖ := by
    change Real.sin (Complex.arg w) = w.im / ‖w‖
    rw [Complex.sin_arg]
  rw [hw, PiLp.sub_apply] at hc hs
  apply mlg_pt_ext
  · rw [meanOrder_polar_x, mul_comm r]
    linarith only [(eq_div_iff hr.ne').mp hc]
  · rw [meanOrder_polar_y, mul_comm r]
    linarith only [(eq_div_iff hr.ne').mp hs]

private theorem meanOrder_polar_mod (c : P) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    meanOrderMod (argAt c (meanOrderPolar c r t)) = meanOrderMod t := by
  let z := meanOrderPolar c r t
  let w : ℂ := ⟨(z - c).ofLp 0, (z - c).ofLp 1⟩
  have hw : ‖w‖ = r := (mlg_cplx_norm _).trans (meanOrder_polar_norm c hr t)
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact hr)
  have hc : Real.cos (argAt c z) = (z - c).ofLp 0 / ‖w‖ := Complex.cos_arg hw₀
  have hs : Real.sin (argAt c z) = (z - c).ofLp 1 / ‖w‖ := by
    change Real.sin (Complex.arg w) = w.im / ‖w‖
    rw [Complex.sin_arg]
  have hx : (z - c).ofLp 0 = r * Real.cos t := by
    rw [PiLp.sub_apply, meanOrder_polar_x, add_sub_cancel_left]
  have hy : (z - c).ofLp 1 = r * Real.sin t := by
    rw [PiLp.sub_apply, meanOrder_polar_y, add_sub_cancel_left]
  rw [hw, hx] at hc
  rw [hw, hy] at hs
  apply meanOrder_mod_of_trig
  · apply mul_right_cancel₀ hr.ne'
    simpa only [mul_comm r (Real.cos t)] using (eq_div_iff hr.ne').mp hc
  · apply mul_right_cancel₀ hr.ne'
    simpa only [mul_comm r (Real.sin t)] using (eq_div_iff hr.ne').mp hs

private theorem meanOrder_polar_cw (c : P) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    cw c (meanOrderPolar c r a) (meanOrderPolar c r b) = meanOrderMod (a - b) := by
  unfold cw
  rw [← fc_tm_sub (argAt c (meanOrderPolar c r a)) (argAt c (meanOrderPolar c r b))]
  simp only [meanOrder_polar_mod c hr, fc_tm_sub]

noncomputable def meanOrderRot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

theorem meanOrder_rot_orth (t : ℝ) :
    (meanOrderRot t).transpose * meanOrderRot t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [meanOrderRot, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith only [Real.sin_sq_add_cos_sq t]

noncomputable def meanOrderTurn (c : P) (t : ℝ) : P → P :=
  (mlgFrame c (meanOrderRot t) (meanOrder_rot_orth t)).toLocal

private theorem meanOrder_turn_x (c : P) (t : ℝ) (z : P) :
    (meanOrderTurn c t z).ofLp 0 = c.ofLp 0 +
      (Real.cos t * (z.ofLp 0 - c.ofLp 0) - Real.sin t * (z.ofLp 1 - c.ofLp 1)) := by
  unfold meanOrderTurn
  rw [mlgFrame_apply0]
  simp [meanOrderRot]
  ring

private theorem meanOrder_turn_y (c : P) (t : ℝ) (z : P) :
    (meanOrderTurn c t z).ofLp 1 = c.ofLp 1 +
      (Real.sin t * (z.ofLp 0 - c.ofLp 0) + Real.cos t * (z.ofLp 1 - c.ofLp 1)) := by
  unfold meanOrderTurn
  rw [mlgFrame_apply1]
  simp [meanOrderRot]

private theorem meanOrder_turn_polar (c : P) (r a t : ℝ) :
    meanOrderTurn c t (meanOrderPolar c r a) = meanOrderPolar c r (a + t) := by
  apply mlg_pt_ext
  · simp only [meanOrder_turn_x, meanOrder_polar_x, meanOrder_polar_y, Real.cos_add]
    ring
  · simp only [meanOrder_turn_y, meanOrder_polar_x, meanOrder_polar_y, Real.sin_add]
    ring

private theorem meanOrder_turn_fixed {c z : P} {t : ℝ}
    (ht : Real.cos t ≠ 1) (h : meanOrderTurn c t z = z) : z = c := by
  let X := z.ofLp 0 - c.ofLp 0
  let Y := z.ofLp 1 - c.ofLp 1
  have hx : c.ofLp 0 + (Real.cos t * X - Real.sin t * Y) = z.ofLp 0 :=
    (meanOrder_turn_x c t z).symm.trans (congrArg (fun p : P => p.ofLp 0) h)
  have hy : c.ofLp 1 + (Real.sin t * X + Real.cos t * Y) = z.ofLp 1 :=
    (meanOrder_turn_y c t z).symm.trans (congrArg (fun p : P => p.ofLp 1) h)
  have ex : Real.cos t * X - Real.sin t * Y = X := by
    change _ = z.ofLp 0 - c.ofLp 0
    linarith only [hx]
  have ey : Real.sin t * X + Real.cos t * Y = Y := by
    change _ = z.ofLp 1 - c.ofLp 1
    linarith only [hy]
  have hp : (Real.cos t - 1) * (X ^ 2 + Y ^ 2) = 0 := by
    linear_combination X * ex + Y * ey
  have hz := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr ht)
  apply mlg_pt_ext
  · have hX : X = 0 := by nlinarith only [hz, sq_nonneg Y]
    exact sub_eq_zero.mp hX
  · have hY : Y = 0 := by nlinarith only [hz, sq_nonneg X]
    exact sub_eq_zero.mp hY

private theorem meanOrder_cw_pos {S : Finset P} (hC : ¬ IsCoRadial S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    0 < cw (center S) x y :=
  lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun he => hxy (fc_inj hC hx hy he.symm))

private theorem meanOrder_cw_reverse {c x y : P} (h : 0 < cw c x y) :
    cw c y x = 2 * Real.pi - cw c x y := by
  rw [fc_cw_trans, fc_cw_self, zero_sub]
  change meanOrderMod (-cw c x y) = _
  rw [← meanOrderMod_add (-cw c x y), add_comm (-cw c x y)]
  exact meanOrderMod_self ⟨by linarith [(fc_cw_mem c x y).2], by linarith⟩

private theorem meanOrder_sum_erase {S : Finset P} {x : P} (hx : x ∈ S)
    (f : P → ℝ) (hf : f x = 0) :
    (∑ z ∈ S.erase x, f z) = ∑ z ∈ S, f z := by
  simpa only [hf, add_zero] using Finset.sum_erase_add S f hx

private theorem meanOrder_advance {S : Finset P} (hS : IsValid S) {x : P} (hx : x ∈ S) :
    ∃ k : ℤ, symMeanPhase S (cwNext S x) =
      symMeanPhase S x - 2 * Real.pi / S.card - (k : ℝ) * (2 * Real.pi) := by
  classical
  let c := center S
  let y := cwNext S x
  let g := cw c x y
  have he : (S.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
    have := hS.1
    omega
  obtain ⟨hy, hmin⟩ := fc_next_spec he
  have hg : 0 < g := meanOrder_cw_pos hS.2.1 hx (Finset.mem_of_mem_erase hy)
    (Finset.ne_of_mem_erase hy).symm
  have ht : ∀ z ∈ S.erase x, cw c y z = cw c x z - g := by
    intro z hz
    rw [fc_cw_trans]
    exact meanOrderMod_self ⟨sub_nonneg.mpr (hmin z hz),
      by linarith [(fc_cw_mem c x z).2]⟩
  -- Only the angle back to the old anchor wraps when the base point advances.
  have hsum : (∑ z ∈ S, cw c y z) =
      (∑ z ∈ S, cw c x z) - (S.card : ℝ) * g + 2 * Real.pi := by
    calc
      _ = (∑ z ∈ S.erase x, cw c y z) + cw c y x :=
        (Finset.sum_erase_add S (cw c y) hx).symm
      _ = (∑ z ∈ S.erase x, (cw c x z - g)) + (2 * Real.pi - g) := by
        rw [Finset.sum_congr rfl ht, meanOrder_cw_reverse hg]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.2 ⟨x, hx⟩), Nat.cast_one,
          meanOrder_sum_erase hx (cw c x) (by rw [fc_cw_self])]
        ring
  let k := toIcoDiv Real.two_pi_pos 0 (argAt c x - argAt c y)
  have hk : g = argAt c x - argAt c y - (k : ℝ) * (2 * Real.pi) := by
    change toIcoMod Real.two_pi_pos 0 (argAt c x - argAt c y) = _
    rw [toIcoMod, zsmul_eq_mul]
  have ha : argAt c y = argAt c x - g - (k : ℝ) * (2 * Real.pi) := by
    linarith only [hk]
  have hn : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨x, hx⟩).ne'
  refine ⟨k, ?_⟩
  change symMeanPhase S y = _
  unfold symMeanPhase
  rw [hsum, ha]
  field_simp [hn]
  ring

/-- For a Valid set `S` all of whose points lie on its smallest enclosing circle, and any `x ∈ S`,
`symMeanTarget S` is an order isomorphism (clockwise successors to clockwise successors) from
`S` onto the regular `|S|`-gon on that circle with vertex `0` at phase `symMeanPhase S x`.
In particular all points of `S` share one such polygon. Used for the symmetric target cases
(`AsyncManyLinkSymMeanCases`, `AsyncManyLinkSymTransport`, `AsyncManyLinkSymFixedTargetTransport`,
`AsyncFiveSymTransport`, `AsyncFiveSymUnlockedOrdSatisfied`). -/
theorem symMeanTarget_order {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) {x : P} (hx : x ∈ S) :
    IsOrderIso S
      ((Finset.range S.card).image (polyVertex (center S) (radius S) (symMeanPhase S x) S.card))
      (symMeanTarget S) := by
  classical
  let n := S.card
  let c := center S
  let r := radius S
  let a := symMeanPhase S x
  let d := 2 * Real.pi / (n : ℝ)
  let V : ℕ → P := fun i => meanOrderPolar c r (a - d * i)
  let B := (Finset.range n).image V
  have hr : 0 < r := by
    change 0 < radius S
    have hdist : dist x (center S) = radius S := hsec x hx
    rw [← hdist]
    exact dist_pos.mpr (ft_ne_center hS hx)
  have hn : 1 < n := by
    change 1 < S.card
    have := hS.1
    omega
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := div_pos Real.two_pi_pos hn₀
  have hdN : d * (n : ℝ) = 2 * Real.pi := by
    dsimp only [d]
    field_simp [hn₀.ne']
  have hdlt : d < 2 * Real.pi := by
    have h := mul_lt_mul_of_pos_left (show (1 : ℝ) < n by exact_mod_cast hn) hd
    rwa [mul_one, hdN] at h
  have hphase : ∀ i : ℕ, ∃ k : ℤ,
      symMeanPhase S (cwSeq S x i) = a - d * i - (k : ℝ) * (2 * Real.pi) := by
    intro i
    induction i with
    | zero =>
      refine ⟨0, ?_⟩
      change a = a - d * ((0 : ℕ) : ℝ) - ((0 : ℤ) : ℝ) * (2 * Real.pi)
      simp
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨l, hl⟩ := meanOrder_advance hS (fc_seq_mem hx i)
      refine ⟨k + l, ?_⟩
      rw [fc_seq_succ, hl, hk]
      change a - d * (i : ℝ) - (k : ℝ) * (2 * Real.pi) - d -
        (l : ℝ) * (2 * Real.pi) =
        a - d * ((i + 1 : ℕ) : ℝ) - ((k + l : ℤ) : ℝ) * (2 * Real.pi)
      push_cast
      ring
  have htarget (i : ℕ) : symMeanTarget S (cwSeq S x i) = V i := by
    obtain ⟨k, hk⟩ := hphase i
    simpa only [symMeanTarget, meanOrder_vertex, Nat.cast_zero, mul_zero, zero_div, add_zero,
      hk, V] using meanOrder_polar_period c r (a - d * i) k
  have hVn : V n = V 0 := by
    rw [← htarget n, ← htarget 0]
    rw [show cwSeq S x n = x from fc_seq_card hS.2.1 hx]
    rfl
  have hsucc {i : ℕ} (hi : i < n) : V (i + 1) ∈ B := by
    by_cases he : i + 1 = n
    · rw [he, hVn]
      exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩
    · exact Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 (by omega), rfl⟩
  -- The vertex set is invariant under a one-step rotation, which fixes its enclosing centre.
  let F := mlgFrame c (meanOrderRot (-d)) (meanOrder_rot_orth (-d))
  have hF (i : ℕ) : F.toLocal (V i) = V (i + 1) := by
    change meanOrderTurn c (-d) (meanOrderPolar c r (a - d * (i : ℝ))) =
      meanOrderPolar c r (a - d * ((i + 1 : ℕ) : ℝ))
    rw [meanOrder_turn_polar]
    congr 1
    push_cast
    ring
  have hFB : B.image F.toLocal = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      rw [hF]
      exact hsucc (Finset.mem_range.1 hi)
    · rw [Finset.card_image_of_injective _ (frame_injective F)]
  have hBne : B.Nonempty := ⟨V 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
  have hc : center B = c := by
    have h := center_frame F hBne
    rw [hFB] at h
    change center B = meanOrderTurn c (-d) (center B) at h
    apply meanOrder_turn_fixed _ h.symm
    rw [Real.cos_neg]
    intro he
    exact hd.ne' (meanOrder_cos_one hd.le hdlt he)
  have hcw (i j : ℕ) : cw (center B) (V i) (V j) =
      meanOrderMod (d * ((j : ℝ) - i)) := by
    rw [hc]
    change cw c (meanOrderPolar c r (a - d * (i : ℝ)))
      (meanOrderPolar c r (a - d * (j : ℝ))) = _
    rw [meanOrder_polar_cw c hr]
    congr 1
    ring
  have hgap {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
      d ≤ cw (center B) (V i) (V j) := by
    rw [hcw]
    have hb (k : ℝ) (h₁ : 1 ≤ k) (h₂ : k < n) : d ≤ meanOrderMod (d * k) := by
      have hl := mul_le_mul_of_nonneg_left h₁ hd.le
      have hu := mul_lt_mul_of_pos_left h₂ hd
      rw [mul_one] at hl
      rw [hdN] at hu
      rw [meanOrderMod_self ⟨hd.le.trans hl, hu⟩]
      exact hl
    by_cases h : i < j
    · apply hb
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
        linarith only [h']
      · have h' : (j : ℝ) < n := by exact_mod_cast hj
        linarith only [h', Nat.cast_nonneg (α := ℝ) i]
    · have he : d * ((j : ℝ) - i) + 2 * Real.pi = d * ((j : ℝ) + n - i) := by
        linear_combination -hdN
      rw [← meanOrderMod_add (d * ((j : ℝ) - i)), he]
      apply hb
      · have h' : (i : ℝ) + 1 ≤ n := by exact_mod_cast (show i + 1 ≤ n by omega)
        linarith only [h', Nat.cast_nonneg (α := ℝ) j]
      · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
        linarith only [h']
  have hnorm (z : P) (hz : z ∈ B) : ‖z - center B‖ = r := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
    rw [hc]
    exact meanOrder_polar_norm c hr _
  have hnext {i : ℕ} (hi : i < n) : cwNext B (V i) = V (i + 1) := by
    have hh : cw (center B) (V i) (V (i + 1)) = d := by
      rw [hcw, show d * (((i + 1 : ℕ) : ℝ) - i) = d by push_cast; ring]
      exact meanOrderMod_self ⟨hd.le, hdlt⟩
    have hm : V (i + 1) ∈ B.erase (V i) := by
      refine Finset.mem_erase.2 ⟨?_, hsucc hi⟩
      intro he
      rw [he, fc_cw_self] at hh
      linarith only [hd, hh]
    obtain ⟨hq, hmin⟩ := fc_next_spec ⟨_, hm⟩
    have hqB := Finset.mem_of_mem_erase hq
    apply mlg_eq_of_cw (p := V i)
    · exact (hnorm _ hqB).trans (hnorm _ (hsucc hi)).symm
    · apply le_antisymm (hmin _ hm)
      rw [hh]
      obtain ⟨j, hj, hjq⟩ := Finset.mem_image.1 hqB
      rw [← hjq]
      exact hgap hi (Finset.mem_range.1 hj)
        (fun he => Finset.ne_of_mem_erase hq (hjq.symm.trans (congrArg V he.symm)))
  have hflip {i : ℕ} (hi : i ≤ n) : polyVertex c r a n i = V (n - i) := by
    rw [meanOrder_vertex]
    change meanOrderPolar c r (a + 2 * Real.pi * (i : ℝ) / n) =
      meanOrderPolar c r (a - d * ((n - i : ℕ) : ℝ))
    have he : a - d * ((n - i : ℕ) : ℝ) =
        a + 2 * Real.pi * (i : ℝ) / n - ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [Nat.cast_sub hi, Int.cast_one]
      have hdi : d * (i : ℝ) = 2 * Real.pi * (i : ℝ) / n := by
        dsimp only [d]
        ring
      linear_combination -hdN + hdi
    rw [he, meanOrder_polar_period]
  have hzero : polyVertex c r a n 0 = V 0 := by
    simp only [meanOrder_vertex, V, Nat.cast_zero, mul_zero, zero_div, add_zero, sub_zero]
  have hB : B = (Finset.range n).image (polyVertex c r a n) := by
    ext p
    simp only [B, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases he : i = 0
      · exact ⟨0, by omega, by simpa only [he] using hzero⟩
      · have h := hflip (i := n - i) (by omega)
        rw [show n - (n - i) = i by omega] at h
        exact ⟨n - i, by omega, h⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases he : i = 0
      · exact ⟨0, by omega, by simpa only [he] using hzero.symm⟩
      · exact ⟨n - i, by omega, (hflip hi.le).symm⟩
  change IsOrderIso S ((Finset.range n).image (polyVertex c r a n)) (symMeanTarget S)
  rw [← hB]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hS.2.1 hx hz
    rw [htarget]
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
  · intro z hz w hw he
    obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hS.2.1 hx hz
    obtain ⟨j, hj, rfl⟩ := mlg_seq_surj hS.2.1 hx hw
    rw [htarget, htarget] at he
    have hij : i = j := by
      by_contra h
      have hh := hgap hi hj h
      rw [he, fc_cw_self] at hh
      linarith only [hd, hh]
    rw [hij]
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨cwSeq S x i, fc_seq_mem hx i, htarget i⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hS.2.1 hx hz
    rw [← fc_seq_succ, htarget, htarget, hnext hi]

noncomputable def meanOrderCorrection (S : Finset P) (z : P) : ℝ :=
  ((∑ w ∈ S, cw (center S) z w) - Real.pi * ((S.card : ℝ) - 1)) / S.card

private theorem meanOrder_target_polar (S : Finset P) (z : P) :
    symMeanTarget S z = meanOrderPolar (center S) (radius S)
      (argAt (center S) z - meanOrderCorrection S z) := by
  simp only [symMeanTarget, meanOrder_vertex, Nat.cast_zero, mul_zero, zero_div, add_zero,
    symMeanPhase, meanOrderCorrection]

private theorem meanOrder_target_turn {S : Finset P} {z : P}
    (hr : 0 < radius S) (hz : OnSEC S z) :
    symMeanTarget S z = meanOrderTurn (center S) (-meanOrderCorrection S z) z := by
  have hn : ‖z - center S‖ = radius S := by rw [← dist_eq_norm]; exact hz
  rw [meanOrder_target_polar]
  calc
    _ = meanOrderTurn (center S) (-meanOrderCorrection S z)
        (meanOrderPolar (center S) (radius S) (argAt (center S) z)) := by
      rw [meanOrder_turn_polar, sub_eq_add_neg]
    _ = _ := congrArg (meanOrderTurn (center S) _) (meanOrder_polar_arg hr hn)

private theorem meanOrder_reflect_sum {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) {v x : P} (hv : IsAxis S v) (hx : x ∈ S) :
    (∑ z ∈ S, cw (center S) (reflect (center S) v x) z) +
      (∑ z ∈ S, cw (center S) x z) = 2 * (Real.pi * ((S.card : ℝ) - 1)) := by
  classical
  let c := center S
  let R := reflect c v
  have hs : dot v v ≠ 0 := by rw [← inner_eq_dot]; exact inner_self_ne_zero.2 hv.1
  let F := mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)
  have hF (z : P) : F.toLocal z = R z := mlgRef_reflect hs z
  have hc : F.toLocal c = c := mlgFrame_center _ _ _
  have hdet : ¬ 0 < F.R.det := mlgRef_det hs rfl
  have hinj : Function.Injective R := by
    intro a b h
    apply frame_injective F
    simpa only [hF] using h
  have hne (z : P) (hz : z ∈ S) : z ≠ c := by
    intro he
    have hh : dist z c = radius S := hsec z hz
    rw [he, dist_self] at hh
    exact (ft_radius_pos hS).ne' hh.symm
  have hcw (z : P) (hz : z ∈ S) : cw c (R x) (R z) = cw c z x := by
    have h := frame_cw F c x z (hne x hx) (hne z hz)
    rw [ite_eq_right hdet, hc] at h
    simpa only [hF] using h
  have himg : S.image R = S := hv.2
  have hreindex : (∑ z ∈ S, cw c (R x) z) = ∑ z ∈ S, cw c z x := by
    calc
      _ = ∑ z ∈ S.image R, cw c (R x) z := by rw [himg]
      _ = ∑ z ∈ S, cw c (R x) (R z) := by
        rw [Finset.sum_image hinj.injOn]
      _ = _ := Finset.sum_congr rfl hcw
  -- Reflection reverses the off-diagonal angles; each such pair sums to one full turn.
  have hpair : (∑ z ∈ S.erase x, (cw c z x + cw c x z)) =
      ∑ _z ∈ S.erase x, 2 * Real.pi := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [meanOrder_cw_reverse
      (meanOrder_cw_pos hS.2.1 hx (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz).symm)]
    ring
  rw [Finset.sum_add_distrib,
    meanOrder_sum_erase hx (fun z => cw c z x) (by rw [fc_cw_self]),
    meanOrder_sum_erase hx (cw c x) (by rw [fc_cw_self]),
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx,
    Nat.cast_sub (Finset.card_pos.2 ⟨x, hx⟩), Nat.cast_one] at hpair
  change (∑ z ∈ S, cw c (R x) z) + (∑ z ∈ S, cw c x z) = _
  rw [hreindex]
  linarith only [hpair]

private theorem meanOrder_turn_reflect {c v : P} (hs : dot v v ≠ 0) (z : P) (t : ℝ) :
    meanOrderTurn c (-t) (reflect c v z) = reflect c v (meanOrderTurn c t z) := by
  simp only [← mlgRef_reflect hs]
  apply mlg_pt_ext <;>
    simp only [meanOrder_turn_x, meanOrder_turn_y, mlgFrame_apply0, mlgFrame_apply1,
      Real.cos_neg, Real.sin_neg, mlgRef, secRef, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] <;> ring

private theorem meanOrder_reflect_fixed {c v z : P} (hs : dot v v ≠ 0)
    (hz : OnLine c v z) : reflect c v z = z := by
  change cross v (z - c) = 0 at hz
  have hx : dot (z - c) v * v.ofLp 0 = dot v v * (z - c).ofLp 0 := by
    simp only [dot]
    simp only [cross] at hz
    linear_combination v.ofLp 1 * hz
  have hy : dot (z - c) v * v.ofLp 1 = dot v v * (z - c).ofLp 1 := by
    simp only [dot]
    simp only [cross] at hz
    linear_combination -v.ofLp 0 * hz
  have ex : (2 * dot (z - c) v / dot v v) * v.ofLp 0 = 2 * (z - c).ofLp 0 := by
    rw [div_mul_eq_mul_div, div_eq_iff hs]
    linear_combination 2 * hx
  have ey : (2 * dot (z - c) v / dot v v) * v.ofLp 1 = 2 * (z - c).ofLp 1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hs]
    linear_combination 2 * hy
  apply mlg_pt_ext
  · change c.ofLp 0 + (2 * dot (z - c) v / dot v v) * v.ofLp 0 -
      (z - c).ofLp 0 = z.ofLp 0
    rw [ex, PiLp.sub_apply]
    ring
  · change c.ofLp 1 + (2 * dot (z - c) v / dot v v) * v.ofLp 1 -
      (z - c).ofLp 1 = z.ofLp 1
    rw [ey, PiLp.sub_apply]
    ring

/-- For a Valid set `S` on its smallest enclosing circle and an axis `v` of `S`, the mean-angle
target commutes with the reflection in the axis line through the centre of `S`, on points of
`S`. -/
theorem symMeanTarget_reflects {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) {v : P} (hv : IsAxis S v) {x : P} (hx : x ∈ S) :
    symMeanTarget S (reflect (center S) v x) = reflect (center S) v (symMeanTarget S x) := by
  have hx' : reflect (center S) v x ∈ S := by
    have hmem := Finset.mem_image_of_mem (reflect (center S) v) hx
    rwa [hv.2] at hmem
  have hs : dot v v ≠ 0 := by rw [← inner_eq_dot]; exact inner_self_ne_zero.2 hv.1
  have hsum := meanOrder_reflect_sum hS hsec hv hx
  have he : meanOrderCorrection S (reflect (center S) v x) = -meanOrderCorrection S x := by
    unfold meanOrderCorrection
    rw [← neg_div]
    congr 1
    linarith only [hsum]
  rw [meanOrder_target_turn (ft_radius_pos hS) (hsec _ hx'),
    meanOrder_target_turn (ft_radius_pos hS) (hsec _ hx), he]
  exact meanOrder_turn_reflect hs x (-meanOrderCorrection S x)

/-- For a Valid set `S` on its smallest enclosing circle, a point of `S` lying on some axis of
`S` is its own mean-angle target. -/
theorem symMeanTarget_onAxis {S : Finset P} (hS : IsValid S)
    (hsec : ∀ z ∈ S, OnSEC S z) {x : P} (hx : x ∈ S) (ha : OnSomeAxis S x) :
    symMeanTarget S x = x := by
  obtain ⟨v, hv, hline⟩ := ha
  have hs : dot v v ≠ 0 := by rw [← inner_eq_dot]; exact inner_self_ne_zero.2 hv.1
  have hsum := meanOrder_reflect_sum hS hsec hv hx
  rw [meanOrder_reflect_fixed hs hline] at hsum
  have hzero : meanOrderCorrection S x = 0 := by
    unfold meanOrderCorrection
    have he : (∑ z ∈ S, cw (center S) x z) = Real.pi * ((S.card : ℝ) - 1) := by
      linarith only [hsum]
    rw [he, sub_self, zero_div]
  rw [meanOrder_target_polar, hzero, sub_zero]
  exact meanOrder_polar_arg (ft_radius_pos hS) (by rw [← dist_eq_norm]; exact hsec x hx)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
