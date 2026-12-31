module

public import MobilityMatters.Formalization.Bound.SegmentSearch.TwoUnknown
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Two robots, unknown distance: upper bound by two antipodal logarithmic spirals (task #6823)

The survey row `Claims.segment_search.obligation_Kranakis2026Segment_two_unknown_0_at_model`
(bound in `Formalization/Bound/SegmentSearch/TwoUnknown.lean`) asks for a team of two robots with
competitive ratio at most `e^(π l) √(1 + l²) / l` at a positive root `l` of `π l (1 + l²) = 1`.
The model is `Assemble/SegmentSearch/Model.lean`: 1-Lipschitz trajectories from the origin, detection
when the target is on the segment of two linked robots, cost = first detection time over distance.

Robot `A` follows `spiralPos`, equations (8)–(9) with `t∗ = 1`, `θ∗ = 0`; robot `B` is its negative.
The spiral makes infinitely many turns as `t → 0`, so the speed bound is proved for all pairs of
times (`dist_spiralPos_le`), without derivatives. A nonzero target at distance `d` is on the diameter
at some time below `e^(π l) d / v`, where `v = l / √(1 + l²)` (`exists_detection`).

## Table (source → Lean name → status)

Source: [Kranakis2026Segment], Section 3.

| Source | Lean name | Status |
|---|---|---|
| (8)–(9) (p. 7), Algorithm 2 (p. 8) | `spiralPos`, `spiralTeam` | DEFINED |
| Theorem 3.1 (p. 8), admissible: starts at the origin, speed at most one | `lipschitz_spiralPos`, `spiralTraj`, `antiTraj` | PROVED |
| Theorem 3.1 (p. 8), ratio at most `f(l)` of (10), for every `l > 0` | `spiral_upper` | PROVED |
| Theorem 3.1 (p. 8), `π l (1 + l²) = 1` has a positive root | `exists_root` | PROVED |
| Row `two_unknown_0`: ratio at most `f(l)` at such a root | `obligation_Kranakis2026Segment_two_unknown_0_discharged` | PROVED |
| Theorem 3.1, exactness (the supremum over targets equals `f(l)`) | — | NOT STATED |
| Theorem 3.1, uniqueness of the positive root | — | NOT STATED |
| Theorem 3.1, the root minimises `f` over the family | — | NOT STATED |

The lower row `obligation_lb_Kranakis2026Segment_two_unknown_0` is not treated here.

Remark on the source text (harmless): the proof of Theorem 3.1 (pp. 8–9) carries an initial radius
`r0` and drops it by "taking `r0 → 0`", while Algorithm 2 has no initial radius (p. 7). With (8)–(9)
the detection time is exactly the radius over `v`, so no term is dropped here.
-/

namespace MobilityMatters.Survey.SegmentSearch.Rows.TwoUnknownUpper

open MobilityMatters.Formalization MobilityMatters.Assemble.SegmentSearch Set

noncomputable section

/-- Radial speed `v = l / √(1 + l²)` of (8). -/
def radialSpeed (l : ℝ) : ℝ := l / √(1 + l ^ 2)

/-- Path `a` of (8)–(9) with `t∗ = 1`, `θ∗ = 0`; it waits at the origin for `t ≤ 0`. -/
def spiralPos (l t : ℝ) : P :=
  if t ≤ 0 then 0 else
    (radialSpeed l * t) • !₂[Real.cos (Real.log t / l), Real.sin (Real.log t / l)]

/-- The radial speed is positive. -/
theorem radialSpeed_pos {l : ℝ} (hl : 0 < l) : 0 < radialSpeed l := by
  unfold radialSpeed; positivity

/-- The defining identity `v² (1 + l²) = l²`. -/
theorem radialSpeed_sq (l : ℝ) : radialSpeed l ^ 2 * (1 + l ^ 2) = l ^ 2 := by
  have h : (0 : ℝ) < 1 + l ^ 2 := by positivity
  rw [radialSpeed, div_pow, Real.sq_sqrt h.le]
  field_simp

/-- The radial speed is at most one. -/
theorem radialSpeed_le_one (l : ℝ) : radialSpeed l ≤ 1 := by
  have h : (0 : ℝ) < √(1 + l ^ 2) := by positivity
  exact (div_le_one h).2 (Real.le_sqrt_of_sq_le (by linarith))

/-- `log (t / s) ≤ (t - s) / √(s t)`, squared: from `u ≤ sinh u`. -/
theorem mul_log_sq_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s * t * (Real.log t - Real.log s) ^ 2 ≤ (t - s) ^ 2 := by
  have ht := hs.trans_le hst
  set p := Real.exp (Real.log s / 2) with hp
  set q := Real.exp (Real.log t / 2) with hq
  have hp0 : 0 < p := Real.exp_pos _
  have hq0 : 0 < q := Real.exp_pos _
  have hps : p ^ 2 = s := by
    rw [hp, ← Real.exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hs]
  have hqt : q ^ 2 = t := by
    rw [hq, ← Real.exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log ht]
  set u := Real.log t - Real.log s with hu
  have hu0 : 0 ≤ u := sub_nonneg.2 (Real.log_le_log hs hst)
  have h1 : u / 2 ≤ Real.sinh (u / 2) := Real.self_le_sinh_iff.2 (by positivity)
  have h2 : Real.exp (u / 2) = q / p := by
    rw [hp, hq, ← Real.exp_sub]; congr 1; rw [hu]; ring
  rw [Real.sinh_eq, Real.exp_neg, h2, inv_div] at h1
  have h3 : u * (p * q) ≤ q ^ 2 - p ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (p * q))
    have e : (q / p - p / q) / 2 * (2 * (p * q)) = q ^ 2 - p ^ 2 := by field_simp
    linarith
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  rw [← hps, ← hqt]
  nlinarith [h4]

/-- The radius at time `t > 0` is `v t`, as in (8). -/
theorem norm_spiralPos {l : ℝ} (hl : 0 < l) {t : ℝ} (ht : 0 < t) :
    ‖spiralPos l t‖ = radialSpeed l * t := by
  have hv := radialSpeed_pos hl
  rw [spiralPos, ite_eq_right ht.not_ge, norm_smul, Real.norm_of_nonneg (by positivity),
    EuclideanSpace.norm_eq]
  simp

/-- Speed at most one between any two times, also across the turns at `t → 0`. -/
theorem dist_spiralPos_le {l : ℝ} (hl : 0 < l) {s t : ℝ} (hst : s ≤ t) :
    dist (spiralPos l t) (spiralPos l s) ≤ t - s := by
  have hv := radialSpeed_pos hl
  rcases le_or_gt t 0 with ht | ht
  · simp [spiralPos, ht, hst.trans ht, hst]
  rcases le_or_gt s 0 with hs | hs
  · have h0 : spiralPos l s = 0 := ite_eq_left hs
    rw [h0, dist_zero_right, norm_spiralPos hl ht]
    nlinarith [radialSpeed_le_one l]
  · rw [EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.2 ⟨sub_nonneg.2 hst, ?_⟩
    simp only [spiralPos, ite_eq_right ht.not_ge, ite_eq_right hs.not_ge, Fin.sum_univ_two, Real.dist_eq,
      sq_abs, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    set A := Real.log t / l with hA
    set B := Real.log s / l with hB
    have hAB : (A - B) * l = Real.log t - Real.log s := by rw [hA, hB]; field_simp
    have hcos := Real.one_sub_sq_div_two_le_cos (x := A - B)
    rw [Real.cos_sub] at hcos
    have hlog := mul_log_sq_le hs hst
    rw [← hAB] at hlog
    have hsq := radialSpeed_sq l
    set v := radialSpeed l
    have hst' : 0 < s * t := mul_pos hs ht
    have e1 : (v * t * Real.cos A - v * s * Real.cos B) ^ 2 +
        (v * t * Real.sin A - v * s * Real.sin B) ^ 2 =
        v ^ 2 * ((t - s) ^ 2 + 2 * (s * t) *
          (1 - (Real.cos A * Real.cos B + Real.sin A * Real.sin B))) := by
      linear_combination (v ^ 2 * t ^ 2) * Real.sin_sq_add_cos_sq A +
        (v ^ 2 * s ^ 2) * Real.sin_sq_add_cos_sq B
    rw [e1]
    have h5 : 2 * (s * t) * (1 - (Real.cos A * Real.cos B + Real.sin A * Real.sin B)) ≤
        s * t * (A - B) ^ 2 := by nlinarith
    have h6 : v ^ 2 * (s * t * (A - B) ^ 2) * l ^ 2 ≤ v ^ 2 * (t - s) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg v)]
    have h7 : v ^ 2 * ((t - s) ^ 2 + s * t * (A - B) ^ 2) * l ^ 2 ≤ (t - s) ^ 2 * l ^ 2 := by
      have : (t - s) ^ 2 * l ^ 2 = v ^ 2 * (t - s) ^ 2 * l ^ 2 + v ^ 2 * (t - s) ^ 2 := by
        linear_combination (-(t - s) ^ 2) * hsq
      linarith
    have h8 := le_of_mul_le_mul_right h7 (by positivity : 0 < l ^ 2)
    exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg v)).trans h8

/-- The spiral is 1-Lipschitz on the whole time line. -/
theorem lipschitz_spiralPos {l : ℝ} (hl : 0 < l) : LipschitzWith 1 (spiralPos l) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total s t with h | h
  · rw [dist_comm, abs_sub_comm]
    exact (dist_spiralPos_le hl h).trans (le_abs_self _)
  · exact (dist_spiralPos_le hl h).trans (le_abs_self _)

/-- Robot `A` of Algorithm 2. -/
def spiralTraj (l : ℝ) (hl : 0 < l) : Traj where
  pos := spiralPos l
  start := ite_eq_left le_rfl
  lip := lipschitz_spiralPos hl

/-- Robot `B` of Algorithm 2: the antipodal path. -/
def antiTraj (l : ℝ) (hl : 0 < l) : Traj where
  pos t := -spiralPos l t
  start := by simp [spiralPos]
  lip := (lipschitz_spiralPos hl).neg

/-- Algorithm 2. -/
def spiralTeam (l : ℝ) (hl : 0 < l) : Team 2 := ![spiralTraj l hl, antiTraj l hl]

/-- Polar coordinates of a point of the plane. -/
theorem exists_polar (x : P) : ∃ φ : ℝ, x = ‖x‖ • !₂[Real.cos φ, Real.sin φ] := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_mk]
    simp [Fin.sum_univ_two, sq]
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · simpa [hz] using (Complex.norm_mul_cos_arg z).symm
  · simpa [hz] using (Complex.norm_mul_sin_arg z).symm

/-- Every nonzero target is on the diameter at a time less than `e^(π l) ‖x‖ / v`. -/
theorem exists_detection {l : ℝ} (hl : 0 < l) {x : P} (hx : x ≠ 0) :
    ∃ t ∈ detectionTimes .all (spiralTeam l hl) x,
      t < Real.exp (Real.pi * l) * (‖x‖ / radialSpeed l) := by
  obtain ⟨φ, hφ⟩ := exists_polar x
  have hv := radialSpeed_pos hl
  have hd : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hπ := Real.pi_pos
  set v := radialSpeed l with hvdef
  set D := ‖x‖ / v with hD
  have hD0 : 0 < D := by positivity
  set k : ℤ := ⌈(Real.log D / l - φ) / Real.pi⌉ with hk
  have hk1 : Real.log D ≤ (φ + k * Real.pi) * l := by
    have h := Int.le_ceil ((Real.log D / l - φ) / Real.pi)
    rw [← hk, div_le_iff₀ hπ, sub_le_iff_le_add, div_le_iff₀ hl] at h
    linarith
  have hk2 : (φ + k * Real.pi) * l < Real.log D + Real.pi * l := by
    have h := Int.ceil_lt_add_one ((Real.log D / l - φ) / Real.pi)
    rw [← hk, ← sub_lt_iff_lt_add, lt_div_iff₀ hπ, lt_sub_iff_add_lt, lt_div_iff₀ hl] at h
    linarith
  set t := Real.exp ((φ + k * Real.pi) * l) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have htD : D ≤ t := by rw [← Real.exp_log hD0]; exact Real.exp_le_exp.2 hk1
  have hlt : t < Real.exp (Real.pi * l) * D := by
    calc t < Real.exp (Real.log D + Real.pi * l) := Real.exp_lt_exp.2 hk2
      _ = _ := by rw [Real.exp_add, Real.exp_log hD0, mul_comm]
  refine ⟨t, ⟨ht0.le, 0, 1, by simp [linked], ?_⟩, hlt⟩
  have hr : 0 < v * t := by positivity
  have hdr : ‖x‖ ≤ v * t := by
    rw [hD, div_le_iff₀ hv] at htD; linarith
  set c := ‖x‖ / (v * t) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := (div_le_one hr).2 hdr
  have hcr : c * (v * t) = ‖x‖ := div_mul_cancel₀ _ hr.ne'
  have hang : Real.log t / l = φ + k * Real.pi := by
    rw [ht, Real.log_exp, mul_div_cancel_right₀ _ hl.ne']
  -- the sign of the end of the diameter in the target's direction
  obtain ⟨σ, hσ, hcs, hsn⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Real.cos (φ + k * Real.pi) = σ * Real.cos φ ∧
      Real.sin (φ + k * Real.pi) = σ * Real.sin φ := by
    refine ⟨(-1) ^ k, ?_, Real.cos_add_int_mul_pi φ k, Real.sin_add_int_mul_pi φ k⟩
    rcases Int.even_or_odd k with h | h
    · exact .inl h.neg_one_zpow
    · exact .inr h.neg_one_zpow
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hpos : spiralPos l t = (v * t * σ) • !₂[Real.cos φ, Real.sin φ] := by
    rw [spiralPos, ite_eq_right ht0.not_ge, hang, hcs, hsn]
    ext i
    fin_cases i <;> simp [← hvdef] <;> ring
  refine ⟨(1 - σ * c) / 2, ?_, ?_⟩
  · rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith
  · change x = (1 - (1 - σ * c) / 2) • spiralPos l t + ((1 - σ * c) / 2) • (-spiralPos l t)
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, hpos, smul_smul]
    have e : (1 - (1 - σ * c) / 2 - (1 - σ * c) / 2) * (v * t * σ) = ‖x‖ := by
      linear_combination (c * (v * t)) * hσ2 + hcr
    rw [e]
    exact hφ

/-- Upper bound of Theorem 3.1 for every `l > 0`. -/
theorem spiral_upper {l : ℝ} (hl : 0 < l) (as : Assumptions) :
    RClaim (modelUnknown .all 2 as) (Bound.exact 2) Bound.finite Bound.finite
      (RBound.atMost (Real.exp (Real.pi * l) * Real.sqrt (1 + l ^ 2) / l)) := by
  refine ⟨spiralTeam l hl, fun _ => rfl, trivial, trivial, ?_, ⟨⟨axisPoint 1, ?_⟩, trivial⟩, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨t, ht, hlt⟩ := exists_detection hl hx
    have hd : 0 < ‖x‖ := norm_pos_iff.2 hx
    change detTime .all (spiralTeam l hl) x / ‖x‖ ≤ _
    rw [div_le_iff₀ hd]
    refine ((detTime_isLeast ⟨t, ht⟩).2 ht).trans (hlt.le.trans_eq ?_)
    have : 0 < √(1 + l ^ 2) := by positivity
    rw [radialSpeed]
    field_simp
  · intro h
    have := congrFun (congrArg (fun y : P => (y : Fin 2 → ℝ)) h) 0
    simp [axisPoint] at this
  · rintro ⟨x, hx⟩ _
    obtain ⟨t, ht, _⟩ := exists_detection hl hx
    exact ⟨t, ht⟩

/-- The equation of Theorem 3.1 has a positive root. -/
theorem exists_root : ∃ l : ℝ, 0 < l ∧ Real.pi * l * (1 + l ^ 2) = 1 := by
  have hc : ContinuousOn (fun l : ℝ => Real.pi * l * (1 + l ^ 2)) (Icc 0 1) := by fun_prop
  obtain ⟨l, hl, h⟩ := intermediate_value_Icc zero_le_one hc
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by norm_num, by nlinarith [Real.two_le_pi]⟩)
  refine ⟨l, lt_of_le_of_ne hl.1 ?_, h⟩
  rintro rfl
  norm_num at h

end

end MobilityMatters.Survey.SegmentSearch.Rows.TwoUnknownUpper

namespace Claims.segment_search

open MobilityMatters.Survey.SegmentSearch.Rows.TwoUnknownUpper

/-- [Kranakis2026Segment] Theorem 3.1 (p. 8), upper bound: two antipodal logarithmic spirals have
ratio at most `e^(π l) √(1 + l²) / l` at a positive root of `π l (1 + l²) = 1`. -/
theorem obligation_Kranakis2026Segment_two_unknown_0_discharged :
    obligation_Kranakis2026Segment_two_unknown_0_at_model := by
  obtain ⟨l, hl, h⟩ := exists_root
  exact ⟨l, hl, h, spiral_upper hl _⟩

end Claims.segment_search
