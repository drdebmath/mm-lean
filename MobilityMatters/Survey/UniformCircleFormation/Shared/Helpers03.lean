module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# Shared helpers 03 for uniform circle formation in ASYNC

Small facts used by many files of `Survey/UniformCircleFormation`: reduction of angle differences
modulo `2π` into `[0, 2π)`, the clockwise angle `cw`, and the snapshot of a robot with unlimited
visibility. Each statement was previously proved in several files under different names
(cleanup task #4623).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (angles) | `ucf_tm_nonneg`, `ucf_tm_neg`, `ucf_tm_zero`, `ucf_tm_sub` | PROVED |
| helper (`cw`) | `ucf_cw_mem`, `ucf_cw_trans`, `ucf_cw_eq_zero`, `ucf_sameRay_of_arg`, `ucf_cw_ge`, `ucf_cw_lt` | PROVED |
| helper (snapshot) | `ucf_visible_all` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- For `0 ≤ d < 2π`, reducing `d` into `[0, 2π)` leaves it unchanged. -/
theorem ucf_tm_nonneg {d : ℝ} (h0 : 0 ≤ d) (h1 : d < 2 * Real.pi) :
    toIcoMod Real.two_pi_pos 0 d = d := by
  rw [toIcoMod_eq_self, Set.mem_Ico]; constructor <;> linarith

/-- For `-2π ≤ d < 0`, reducing `d` into `[0, 2π)` gives `d + 2π`. -/
theorem ucf_tm_neg {d : ℝ} (h0 : -(2 * Real.pi) ≤ d) (h1 : d < 0) :
    toIcoMod Real.two_pi_pos 0 d = d + 2 * Real.pi := by
  rw [← toIcoMod_add_zsmul Real.two_pi_pos 0 d 1, one_zsmul, toIcoMod_eq_self, Set.mem_Ico]
  constructor <;> linarith

/-- Reducing `0` into `[0, 2π)` gives `0`. -/
theorem ucf_tm_zero : toIcoMod Real.two_pi_pos 0 0 = 0 :=
  ucf_tm_nonneg le_rfl Real.two_pi_pos

/-- Reducing a difference of reductions is reducing the difference. -/
theorem ucf_tm_sub (s t : ℝ) :
    toIcoMod Real.two_pi_pos 0 (toIcoMod Real.two_pi_pos 0 s - toIcoMod Real.two_pi_pos 0 t) =
      toIcoMod Real.two_pi_pos 0 (s - t) := by
  rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 s, ← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 t]
  have : s - toIcoDiv Real.two_pi_pos 0 s • (2 * Real.pi) -
      (t - toIcoDiv Real.two_pi_pos 0 t • (2 * Real.pi)) =
      (s - t) + (toIcoDiv Real.two_pi_pos 0 t - toIcoDiv Real.two_pi_pos 0 s) • (2 * Real.pi) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [this, toIcoMod_add_zsmul]

/-- The clockwise angle lies in `[0, 2π)`. -/
theorem ucf_cw_mem (c a b : P) : 0 ≤ cw c a b ∧ cw c a b < 2 * Real.pi := by
  have := toIcoMod_mem_Ico Real.two_pi_pos 0 (argAt c a - argAt c b)
  rw [Set.mem_Ico, zero_add] at this
  exact this

/-- Clockwise angles from `x` to `b` and from `y` to `b` differ by the angle from `x` to `y`. -/
theorem ucf_cw_trans (c x y b : P) :
    cw c y b = toIcoMod Real.two_pi_pos 0 (cw c x b - cw c x y) := by
  unfold cw; rw [ucf_tm_sub]; congr 1; ring

/-- A zero clockwise angle means equal arguments about `c`. -/
theorem ucf_cw_eq_zero {c a b : P} (h : cw c a b = 0) : argAt c a = argAt c b := by
  have ha : -Real.pi < argAt c a := Complex.neg_pi_lt_arg _
  have ha' : argAt c a ≤ Real.pi := Complex.arg_le_pi _
  have hb : -Real.pi < argAt c b := Complex.neg_pi_lt_arg _
  have hb' : argAt c b ≤ Real.pi := Complex.arg_le_pi _
  unfold cw at h
  by_cases hd : 0 ≤ argAt c a - argAt c b
  · rw [ucf_tm_nonneg hd (by linarith [Real.pi_pos])] at h; linarith
  · rw [ucf_tm_neg (by linarith) (by linarith)] at h; linarith

/-- Equal arguments about `c` put `a - c` and `b - c` on the same ray (zero vectors included). -/
theorem ucf_sameRay_of_arg {c a b : P} (h : argAt c a = argAt c b) :
    SameRay ℝ (a - c) (b - c) := by
  unfold argAt at h
  by_cases ha : (⟨(a - c).ofLp 0, (a - c).ofLp 1⟩ : ℂ) = 0
  · have h0 := congrArg Complex.re ha
    have h1 := congrArg Complex.im ha
    simp only [Complex.zero_re, Complex.zero_im] at h0 h1
    have : a - c = 0 := by
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1
    rw [this]; exact SameRay.zero_left _
  by_cases hb : (⟨(b - c).ofLp 0, (b - c).ofLp 1⟩ : ℂ) = 0
  · have h0 := congrArg Complex.re hb
    have h1 := congrArg Complex.im hb
    simp only [Complex.zero_re, Complex.zero_im] at h0 h1
    have : b - c = 0 := by
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1
    rw [this]; exact SameRay.zero_right _
  have h2 := (Complex.arg_eq_arg_iff ha hb).1 h
  set za : ℂ := ⟨(a - c).ofLp 0, (a - c).ofLp 1⟩ with hza
  set zb : ℂ := ⟨(b - c).ofLp 0, (b - c).ofLp 1⟩ with hzb
  set r : ℝ := ‖zb‖ / ‖za‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have h3 : (r : ℂ) * za = zb := by rw [← h2, hr]; push_cast; ring
  have h4 := congrArg Complex.re h3
  have h5 := congrArg Complex.im h3
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hza, hzb] at h4 h5
  have hv : b - c = r • (a - c) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]; simpa using h4.symm
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]; simpa using h5.symm
  rw [hv]; exact SameRay.sameRay_nonneg_smul_right _ hr0

/-- If `cw c e p ≤ cw c e q`, the angle from `p` to `q` is the difference of the angles from `e`. -/
theorem ucf_cw_ge {c e p q : P} (h : cw c e p ≤ cw c e q) :
    cw c p q = cw c e q - cw c e p := by
  obtain ⟨-, h1⟩ := ucf_cw_mem c e q
  obtain ⟨h2, -⟩ := ucf_cw_mem c e p
  rw [ucf_cw_trans c e p q]
  exact ucf_tm_nonneg (by linarith) (by linarith)

/-- If `cw c e q < cw c e p`, the angle from `p` to `q` is the difference of the angles from `e`
plus a full turn. -/
theorem ucf_cw_lt {c e p q : P} (h : cw c e q < cw c e p) :
    cw c p q = cw c e q - cw c e p + 2 * Real.pi := by
  obtain ⟨h1, -⟩ := ucf_cw_mem c e q
  obtain ⟨-, h2⟩ := ucf_cw_mem c e p
  rw [ucf_cw_trans c e p q]
  exact ucf_tm_neg (by linarith) (by linarith)

/-- With unlimited visibility a snapshot shows the whole configuration. -/
theorem ucf_visible_all (F : Frame) {n : ℕ} (c : Fin n → P) (m : Fin n) :
    (visiblePositions .unlimited F c m).toFinset = (Finset.univ.image c).image F.toLocal := by
  ext x
  simp only [visiblePositions, visibleRobots, Multiset.mem_toFinset, Multiset.mem_cons,
    Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
    Visibility.Sees, SeesUnlimited, and_true, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, -, rfl⟩)
    · exact ⟨c m, ⟨m, rfl⟩, h.symm⟩
    · exact ⟨c a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    by_cases ha : a = m
    · exact Or.inl (by rw [ha])
    · exact Or.inr ⟨a, ha, rfl⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
