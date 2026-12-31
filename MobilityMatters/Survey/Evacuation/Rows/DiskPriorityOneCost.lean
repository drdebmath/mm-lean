module

public import MobilityMatters.Survey.EvacuationDisk
public import Mathlib.Analysis.Real.Pi.Bounds
public import MobilityMatters.Survey.Evacuation.Lemmas.Shared.Helpers20
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Priority evacuation, queen and one servant: the cost inequalities of `SEARCH1(α, β)`

Stub of a subtask of hub task 428 (`evacuation/disk_priority_one`).  Pure real geometry of
Algorithm `SEARCH1(α, β)` of [Czyzowicz2018GodSaveQueen] (arXiv 1804.06011, §3.1, Theorem 3.1
and its proof, pp. 9-12), with rational parameters `α = 1.14193`, `β = 0.925793` close to the
source's optimal `α₀ ≈ 1.1419307`, `β₀ = 2 f(α₀ - sin α₀) ≈ 0.9257929`.

The robots start at the centre and both walk to `C_π = circlePoint π` (time `1`).  Writing the
time as `1 + s`:
* the servant searches the circle clockwise, `circlePoint (π - s)`, for `0 ≤ s ≤ π + α - β`;
* the queen (`queenAfter s`) searches counter-clockwise `circlePoint (π + s)` until `C_{-α}`
  (`s = π - α`), walks the chord from `C_{-α}` to `C_{β-α}` (length `chordLen = 2 sin (β/2)`),
  then searches clockwise from `C_{β-α}` back towards `C_{-α}`.
The exit found by the servant at time `1 + s` costs `1 + s + dist (queenAfter s) (circlePoint (π - s))`
(the queen walks straight to it); the last point found by the queen costs
`1 + (π - α) + chordLen + β`.  Both are at most `4.81855` (the survey's `4.81854`, rounded up).
The source's worst cases are `E₀ = E₁ = E₂ ≈ 4.818538`; at the rational parameters the
three values are `4.8185390`, `4.8185382`, `4.8185357` (margin above `1.1·10⁻⁵`).
The chord phase needs the monotonicity argument of the source's Lemma 3.2 (Theorem 2.6:
`d/dx ‖Q - S‖ = cos φ + cos θ`), since its margin at the start is the margin of `E₁`.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriorityOne.Search1Cost

open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.Evacuation.TaylorTrig

/-- The parameter `α` of `SEARCH1` (the source's `α₀ ≈ 1.14193`). -/
noncomputable def α : ℝ := 114193 / 100000

/-- The parameter `β` of `SEARCH1` (the source's `β₀ ≈ 0.925793`). -/
noncomputable def β : ℝ := 925793 / 1000000

/-- The length of the queen's chord from `C_{-α}` to `C_{β-α}`. -/
noncomputable def chordLen : ℝ := 2 * Real.sin (β / 2)

/-- The deadline: the survey's `4.81854`, rounded up at the last digit. -/
noncomputable def bound : ℝ := 481855 / 100000

/-- The queen's position at the time `1 + s` (`s ≥ 0`) while no exit is reported. -/
noncomputable def queenAfter (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if s ≤ Real.pi - α then circlePoint (Real.pi + s)
  else if s ≤ Real.pi - α + chordLen then
    circlePoint (-α) + ((s - (Real.pi - α)) / chordLen) • (circlePoint (β - α) - circlePoint (-α))
  else circlePoint (β - α - (s - (Real.pi - α + chordLen)))

/-! ## Taylor bounds: shared, `MobilityMatters.Survey.Evacuation.TaylorTrig` (`Lemmas/Shared/Helpers20`) -/

/-! ## Helpers: the constants, the chord phase

Status ([Czyzowicz2018GodSaveQueen] §3.1, Algorithm `SEARCH1(α, β)`, proof of Theorem 3.1):

| source | Lean | status |
|---|---|---|
| chord `C_{-α} C_{β-α}` of length `2 sin (β/2)` | `chord_dist` | PROVED |
| `E₁` (servant phase 1, cost increasing) | `phase1_mono`, `E1_le` | PROVED |
| Lemma 3.2 (chord phase: cost non-increasing, Theorem 2.6) | `chord_antitone`, `chord_cost` | PROVED |
| `E₂` (servant phase 3, constant chord) | `servant_cost`, third case | PROVED |
| `E₀` (last point found by the queen) | `queen_cost` | PROVED |

Lemma 3.2 is proved through `Fc` (the squared distance) and `Pc = -Fc'/2`: on six pieces of
`[0, chordLen]` interval bounds give `Pc ≥ √Fc` (the source's `cos φ + cos θ ≥ 1`), so
`u + √(Fc u)` has a non-positive derivative.  Trigonometric values come from Taylor bounds
proved here by repeated integration (`TaylorTrig.sin_le_taylor9`, ...) and `π ∈ (3.141592, 3.141593)`. -/

/-- `π > 3.141592`, as a fraction. -/
theorem pi_gt : (3141592 / 1000000 : ℝ) < Real.pi := by
  have := Real.pi_gt_d6; norm_num at this ⊢; linarith

/-- `π < 3.141593`, as a fraction. -/
theorem pi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by
  have := Real.pi_lt_d6; norm_num at this ⊢; linarith

/-- `α` as a rational, for `norm_num`. -/
theorem α_eq : α = 114193 / 100000 := rfl

/-- `β` as a rational, for `norm_num`. -/
theorem β_eq : β = 925793 / 1000000 := rfl

/-- The deadline as a rational, for `norm_num`. -/
theorem bound_eq : bound = 481855 / 100000 := rfl

/-- `sin α` to seven digits. -/
theorem sin_α_bounds : 909428 / 1000000 ≤ Real.sin α ∧ Real.sin α ≤ 9094379 / 10000000 := by
  have h0 : (0:ℝ) ≤ α := by rw [α_eq]; norm_num
  have hl := sin_ge_taylor7 h0
  have hu := sin_le_taylor9 h0
  rw [α_eq] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- `sin (β/2)` to seven digits. -/
theorem sin_h_bounds : 4465416 / 10000000 ≤ Real.sin (β / 2) ∧
    Real.sin (β / 2) ≤ 4465426 / 10000000 := by
  have h0 : (0:ℝ) ≤ β / 2 := by rw [β_eq]; norm_num
  have hl := sin_ge_taylor7 h0
  have hu := sin_le_taylor5 h0
  rw [β_eq] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- `chordLen = 2 sin (β/2)` lies in `[0.8930832, 0.8930852]`, from the bounds on `sin (β/2)`. -/
theorem chordLen_bounds : 8930832 / 10000000 ≤ chordLen ∧ chordLen ≤ 8930852 / 10000000 := by
  have := sin_h_bounds
  unfold chordLen; constructor <;> linarith [this.1, this.2]

/-- `cos α` lies in `[0.41583, 0.41587]`: from the bounds on `sin α`, `sin² + cos² = 1` and `cos α ≥ 0` (as `α ≤ π/2`). -/
theorem cos_α_bounds : 41583 / 100000 ≤ Real.cos α ∧ Real.cos α ≤ 41587 / 100000 := by
  have hs := sin_α_bounds
  have hpy := Real.sin_sq_add_cos_sq α
  have hc : 0 ≤ Real.cos α := by
    apply Real.cos_nonneg_of_mem_Icc
    have := pi_gt
    constructor <;> (rw [α_eq]; linarith)
  constructor <;> nlinarith [hs.1, hs.2]

/-- `cos (β/2)` lies in `[0.89476, 0.89477]`: from the bounds on `sin (β/2)`, `sin² + cos² = 1` and `cos (β/2) ≥ 0`. -/
theorem cos_h_bounds : 89476 / 100000 ≤ Real.cos (β / 2) ∧ Real.cos (β / 2) ≤ 89477 / 100000 := by
  have hs := sin_h_bounds
  have hpy := Real.sin_sq_add_cos_sq (β / 2)
  have hc : 0 ≤ Real.cos (β / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    have := pi_gt
    constructor <;> (rw [β_eq]; linarith)
  constructor <;> nlinarith [hs.1, hs.2]

/-- `sin (2α)` lies in `[0.7563, 0.7565]`, by the double-angle formula and the bounds on `sin α`, `cos α`. -/
theorem sin_2α_bounds : 7563 / 10000 ≤ Real.sin (2 * α) ∧ Real.sin (2 * α) ≤ 7565 / 10000 := by
  have hs := sin_α_bounds
  have hc := cos_α_bounds
  rw [Real.sin_two_mul]
  constructor <;> nlinarith [mul_le_mul hs.1 hc.1 (by norm_num) (by linarith),
    mul_le_mul hs.2 hc.2 (by linarith) (by norm_num)]

/-- `cos (2α)` lies in `[-0.6542, -0.6541]`, by the double-angle formula `2 cos² α - 1` and the bounds on `sin α`. -/
theorem cos_2α_bounds : -6542 / 10000 ≤ Real.cos (2 * α) ∧ Real.cos (2 * α) ≤ -6541 / 10000 := by
  have hs := sin_α_bounds
  rw [Real.cos_two_mul, Real.cos_sq']
  constructor <;> nlinarith [hs.1, hs.2]

/-- `sin (2α - β/2)` lies in `[0.9685, 0.9692]`, by the subtraction formula and the bounds on `sin 2α`, `cos 2α`, `sin (β/2)`, `cos (β/2)`. -/
theorem sin_g_bounds : 9685 / 10000 ≤ Real.sin (2 * α - β / 2) ∧
    Real.sin (2 * α - β / 2) ≤ 9692 / 10000 := by
  have h1 := sin_2α_bounds
  have h2 := cos_2α_bounds
  have h3 := sin_h_bounds
  have h4 := cos_h_bounds
  rw [Real.sin_sub]
  constructor
  · nlinarith [mul_le_mul h1.1 h4.1 (by norm_num) (by linarith),
      mul_le_mul (show (6541/10000:ℝ) ≤ -Real.cos (2 * α) by linarith) h3.1 (by norm_num)
        (by linarith)]
  · nlinarith [mul_le_mul h1.2 h4.2 (by linarith) (by norm_num),
      mul_le_mul (show -Real.cos (2 * α) ≤ 6542/10000 by linarith) h3.2 (by linarith)
        (by norm_num)]

/-- `cos (2α - β/2)` lies in `[-0.2480, -0.2472]`, by the subtraction formula and the bounds on `sin 2α`, `cos 2α`, `sin (β/2)`, `cos (β/2)`. -/
theorem cos_g_bounds : -2480 / 10000 ≤ Real.cos (2 * α - β / 2) ∧
    Real.cos (2 * α - β / 2) ≤ -2472 / 10000 := by
  have h1 := sin_2α_bounds
  have h2 := cos_2α_bounds
  have h3 := sin_h_bounds
  have h4 := cos_h_bounds
  rw [Real.cos_sub]
  constructor
  · nlinarith [mul_le_mul (show -Real.cos (2 * α) ≤ 6542/10000 by linarith) h4.2 (by linarith)
        (by norm_num), mul_le_mul h1.1 h3.1 (by norm_num) (by linarith)]
  · nlinarith [mul_le_mul (show (6541/10000:ℝ) ≤ -Real.cos (2 * α) by linarith) h4.1
        (by norm_num) (by linarith), mul_le_mul h1.2 h3.2 (by linarith) (by norm_num)]

/-- The chord between two points of the circle, for an angle difference in `[0, 2π]`. -/
theorem dist_circlePoint_eq {a b : ℝ} (h0 : 0 ≤ a - b) (h1 : a - b ≤ 2 * Real.pi) :
    dist (circlePoint a) (circlePoint b) = 2 * Real.sin ((a - b) / 2) := by
  have hs : 0 ≤ Real.sin ((a - b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq := dist_circlePoint_sq a b
  have hc := Real.cos_two_mul ((a - b) / 2)
  rw [show 2 * ((a - b) / 2) = a - b by ring] at hc
  have hpy := Real.sin_sq_add_cos_sq ((a - b) / 2)
  have : dist (circlePoint a) (circlePoint b) ^ 2 = (2 * Real.sin ((a - b) / 2)) ^ 2 := by
    rw [hsq]; nlinarith
  exact (pow_left_inj₀ dist_nonneg (by linarith) (by norm_num)).1 this

/-! ### The chord phase -/

/-- The squared distance between the queen on her chord (`u` after `C_{-α}`) and the servant
at `C_{α-u}`. -/
noncomputable def Fc (u : ℝ) : ℝ :=
  2 - u * chordLen + u ^ 2 - 2 * Real.cos (2 * α - u) - 2 * u * Real.sin (2 * α - β / 2 - u)

/-- `-Fc'/2`: the distance times `cos φ + cos θ` (the source's Theorem 2.6). -/
noncomputable def Pc (u : ℝ) : ℝ :=
  Real.sin (2 * α - u) + Real.sin (2 * α - β / 2 - u) + chordLen / 2 - u -
    u * Real.cos (2 * α - β / 2 - u)

/-- `Fc` has derivative `-2 * Pc u` at every `u`, by the chain, product and power rules. -/
theorem hasDerivAt_Fc (u : ℝ) : HasDerivAt Fc (-2 * Pc u) u := by
  have hp : HasDerivAt (fun x : ℝ => 2 * α - x) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub (2 * α)
  have hq : HasDerivAt (fun x : ℝ => 2 * α - β / 2 - x) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub (2 * α - β / 2)
  have h := ((((hasDerivAt_const u (2:ℝ)).sub ((hasDerivAt_id' u).mul_const chordLen)).add
    (hasDerivAt_pow 2 u)).sub (hp.cos.const_mul 2)).sub
    (((hasDerivAt_id' u).const_mul 2).mul hq.sin)
  unfold Fc Pc
  convert h using 1
  push_cast; ring

/-- Pure algebra over atoms `sa, ca, sh, ch, su, cu` (sines and cosines of `α`, `β/2`, `u`, each pair on the unit circle) with `t` and `u` satisfying `2 sh t = u`: the squared distance of the chord point and the servant point, written with double-angle terms, equals the closed form of `Fc`. Used by `dist_Qc_sq`. -/
theorem identity_atoms (sa ca sh ch su cu t u : ℝ) (h1 : sa ^ 2 + ca ^ 2 = 1)
    (h2 : sh ^ 2 + ch ^ 2 = 1) (h3 : su ^ 2 + cu ^ 2 = 1) (h4 : 2 * sh * t = u) :
    (ca + t * (((2 * ch ^ 2 - 1) * ca + 2 * sh * ch * sa) - ca) - (ca * cu + sa * su)) ^ 2 +
      (-sa + t * ((2 * sh * ch * ca - (2 * ch ^ 2 - 1) * sa) + sa) - (sa * cu - ca * su)) ^ 2 =
    2 - u * (2 * sh) + u ^ 2 - 2 * ((2 * ca ^ 2 - 1) * cu + 2 * sa * ca * su) -
      2 * u * (((2 * sa * ca) * ch - (2 * ca ^ 2 - 1) * sh) * cu -
        ((2 * ca ^ 2 - 1) * ch + (2 * sa * ca) * sh) * su) := by
  linear_combination
    (4*ch^4*t^2 + 4*ch^2*cu*t + 4*ch^2*sh^2*t^2 - 8*ch^2*t^2 + 4*ch^2*t - 4*ch*sh*su*t + cu^2
      - 4*cu*t + 2*cu + su^2 + 4*t^2 - 4*t + 1) * h1 +
    (4*t*(-2*ca^2*cu - 2*ca*sa*su + ch^2*t + cu - t + 1)) * h2 + h3 +
    (4*ca^2*ch*su + 4*ca^2*cu*sh - 4*ca*ch*cu*sa + 4*ca*sa*sh*su - 2*ch*su - 2*cu*sh + 2*sh*t
      - 2*sh + u) * h4

/-- The queen's point on the chord, `u` after `C_{-α}`. -/
noncomputable def Qc (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circlePoint (-α) + (u / chordLen) • (circlePoint (β - α) - circlePoint (-α))

/-- The squared distance between the queen on her chord `Qc u` and the servant at `circlePoint (α - u)` equals `Fc u`, for every real `u`. -/
theorem dist_Qc_sq (u : ℝ) : dist (Qc u) (circlePoint (α - u)) ^ 2 = Fc u := by
  have hsh : 0 < Real.sin (β / 2) := by have := sin_h_bounds.1; linarith
  have h4 : 2 * Real.sin (β / 2) * (u / chordLen) = u := by
    unfold chordLen; field_simp
  have key := identity_atoms (Real.sin α) (Real.cos α) (Real.sin (β / 2)) (Real.cos (β / 2))
    (Real.sin u) (Real.cos u) (u / chordLen) u (Real.sin_sq_add_cos_sq _)
    (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _) h4
  have hcb : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (β / 2); rwa [show 2 * (β / 2) = β by ring] at this
  have hsb : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    have := Real.sin_two_mul (β / 2); rwa [show 2 * (β / 2) = β by ring] at this
  have hq : Real.sin (2 * α - β / 2 - u) = Real.sin (2 * α - β / 2) * Real.cos u -
      Real.cos (2 * α - β / 2) * Real.sin u := Real.sin_sub _ _
  have hp : Real.cos (2 * α - u) = Real.cos (2 * α) * Real.cos u +
      Real.sin (2 * α) * Real.sin u := Real.cos_sub _ _
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  simp only [sq_abs]
  unfold Qc Fc
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, circlePoint_zero,
    circlePoint_one]
  rw [hq, hp, Real.sin_sub (2 * α), Real.cos_sub (2 * α), Real.sin_two_mul, Real.cos_two_mul,
    Real.cos_neg, Real.sin_neg, Real.cos_sub β, Real.sin_sub β, hcb, hsb, Real.cos_sub α,
    Real.sin_sub α]
  unfold chordLen at key ⊢
  linear_combination key

/-- The algebraic core of the chord phase on one piece `[a, b]` of the parameter. -/
theorem piece_alg {u x y S2 C2 Sg Cg L a b xl xh yl yh : ℝ}
    (hS2 : 7560 / 10000 ≤ S2 ∧ S2 ≤ 7566 / 10000) (hC2 : -6545 / 10000 ≤ C2 ∧ C2 ≤ -6538 / 10000)
    (hSg : 9685 / 10000 ≤ Sg ∧ Sg ≤ 9692 / 10000) (hCg : -2480 / 10000 ≤ Cg ∧ Cg ≤ -2472 / 10000)
    (hL : 8930 / 10000 ≤ L ∧ L ≤ 8931 / 10000) (ha : 0 ≤ a) (hu : a ≤ u ∧ u ≤ b)
    (hx : xl ≤ x ∧ x ≤ xh) (hy : yl ≤ y ∧ y ≤ yh) (hxl : 0 ≤ xl) (hyl : 0 ≤ yl)
    (h1 : 0 ≤ (7560 / 10000 + 9685 / 10000) * xl + (6538 / 10000 + 2472 / 10000) * yl +
      8930 / 10000 / 2 - b + 2472 / 10000 * (a * xl) - 9692 / 10000 * (b * yh))
    (h2 : 2 - a * (8930 / 10000) + b ^ 2 + 2 * (6545 / 10000) * xh - 2 * (7560 / 10000) * yl -
      2 * (9685 / 10000) * (a * xl) - 2 * (2472 / 10000) * (a * yl) ≤
      ((7560 / 10000 + 9685 / 10000) * xl + (6538 / 10000 + 2472 / 10000) * yl +
      8930 / 10000 / 2 - b + 2472 / 10000 * (a * xl) - 9692 / 10000 * (b * yh)) ^ 2)
    (h3 : 0 < 2 - b * (8931 / 10000) + a ^ 2 + 2 * (6538 / 10000) * xl - 2 * (7566 / 10000) * yh -
      2 * (9692 / 10000) * (b * xh) - 2 * (2480 / 10000) * (b * yh)) :
    0 ≤ S2 * x - C2 * y + Sg * x - Cg * y + L / 2 - u - u * (Cg * x + Sg * y) ∧
    2 - u * L + u ^ 2 - 2 * (C2 * x + S2 * y) - 2 * u * (Sg * x - Cg * y) ≤
      (S2 * x - C2 * y + Sg * x - Cg * y + L / 2 - u - u * (Cg * x + Sg * y)) ^ 2 ∧
    0 < 2 - u * L + u ^ 2 - 2 * (C2 * x + S2 * y) - 2 * u * (Sg * x - Cg * y) := by
  have hx0 : 0 ≤ x := le_trans hxl hx.1
  have hy0 : 0 ≤ y := le_trans hyl hy.1
  have hu0 : 0 ≤ u := le_trans ha hu.1
  have p1 : a * xl ≤ u * x := mul_le_mul hu.1 hx.1 hxl hu0
  have p2 : u * x ≤ b * xh := mul_le_mul hu.2 hx.2 hx0 (le_trans hu0 hu.2)
  have p3 : a * yl ≤ u * y := mul_le_mul hu.1 hy.1 hyl hu0
  have p4 : u * y ≤ b * yh := mul_le_mul hu.2 hy.2 hy0 (le_trans hu0 hu.2)
  have q1 : (7560 / 10000 + 9685 / 10000) * xl ≤ (S2 + Sg) * x :=
    mul_le_mul (by linarith) hx.1 hxl (by linarith)
  have q2 : (6538 / 10000 + 2472 / 10000) * yl ≤ (-C2 - Cg) * y :=
    mul_le_mul (by linarith) hy.1 hyl (by linarith)
  have q3 : 2472 / 10000 * (a * xl) ≤ (-Cg) * (u * x) :=
    mul_le_mul (by linarith) p1 (by positivity) (by linarith)
  have q4 : Sg * (u * y) ≤ 9692 / 10000 * (b * yh) :=
    mul_le_mul hSg.2 p4 (by positivity) (by norm_num)
  have hP : (7560 / 10000 + 9685 / 10000) * xl + (6538 / 10000 + 2472 / 10000) * yl +
      8930 / 10000 / 2 - b + 2472 / 10000 * (a * xl) - 9692 / 10000 * (b * yh) ≤
      S2 * x - C2 * y + Sg * x - Cg * y + L / 2 - u - u * (Cg * x + Sg * y) := by
    have e : S2 * x - C2 * y + Sg * x - Cg * y + L / 2 - u - u * (Cg * x + Sg * y) =
        (S2 + Sg) * x + (-C2 - Cg) * y + L / 2 - u + (-Cg) * (u * x) - Sg * (u * y) := by ring
    linarith [hL.1, hu.2]
  have eF : 2 - u * L + u ^ 2 - 2 * (C2 * x + S2 * y) - 2 * u * (Sg * x - Cg * y) =
      2 - u * L + u ^ 2 - 2 * C2 * x - 2 * S2 * y - 2 * Sg * (u * x) - 2 * (-Cg) * (u * y) := by
    ring
  have r1 : -(2 * (6545 / 10000) * xh) ≤ 2 * C2 * x := by
    have := mul_le_mul (show -C2 ≤ 6545 / 10000 by linarith) hx.2 hx0 (by norm_num); linarith
  have r2 : 2 * (7560 / 10000) * yl ≤ 2 * S2 * y := by
    have := mul_le_mul hS2.1 hy.1 hyl (by linarith); linarith
  have r3 : 2 * (9685 / 10000) * (a * xl) ≤ 2 * Sg * (u * x) := by
    have := mul_le_mul hSg.1 p1 (by positivity) (by linarith); linarith
  have r4 : 2 * (2472 / 10000) * (a * yl) ≤ 2 * (-Cg) * (u * y) := by
    have := mul_le_mul (show 2472 / 10000 ≤ -Cg by linarith) p3 (by positivity) (by linarith)
    linarith
  have r5 : a * (8930 / 10000) ≤ u * L := mul_le_mul hu.1 hL.1 (by norm_num) hu0
  have r6 : u ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hu0 hu.2 2
  have hF : 2 - u * L + u ^ 2 - 2 * (C2 * x + S2 * y) - 2 * u * (Sg * x - Cg * y) ≤
      2 - a * (8930 / 10000) + b ^ 2 + 2 * (6545 / 10000) * xh - 2 * (7560 / 10000) * yl -
      2 * (9685 / 10000) * (a * xl) - 2 * (2472 / 10000) * (a * yl) := by
    linarith [eF]
  have s1 : 2 * C2 * x ≤ -(2 * (6538 / 10000) * xl) := by
    have := mul_le_mul (show 6538 / 10000 ≤ -C2 by linarith) hx.1 hxl (by linarith); linarith
  have s2 : 2 * S2 * y ≤ 2 * (7566 / 10000) * yh := by
    have := mul_le_mul hS2.2 hy.2 hy0 (by norm_num); linarith
  have s3 : 2 * Sg * (u * x) ≤ 2 * (9692 / 10000) * (b * xh) := by
    have := mul_le_mul hSg.2 p2 (by positivity) (by norm_num); linarith
  have s4 : 2 * (-Cg) * (u * y) ≤ 2 * (2480 / 10000) * (b * yh) := by
    have := mul_le_mul (show -Cg ≤ 2480 / 10000 by linarith) p4 (by positivity) (by norm_num)
    linarith
  have s5 : u * L ≤ b * (8931 / 10000) := mul_le_mul hu.2 hL.2 (by linarith) (by linarith)
  have s6 : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha hu.1 2
  have hFlo : 2 - b * (8931 / 10000) + a ^ 2 + 2 * (6538 / 10000) * xl - 2 * (7566 / 10000) * yh -
      2 * (9692 / 10000) * (b * xh) - 2 * (2480 / 10000) * (b * yh) ≤
      2 - u * L + u ^ 2 - 2 * (C2 * x + S2 * y) - 2 * u * (Sg * x - Cg * y) := by
    linarith [eF]
  exact ⟨le_trans h1 hP, le_trans hF (le_trans h2 (pow_le_pow_left₀ h1 hP 2)),
    lt_of_lt_of_le h3 hFlo⟩

/-- Bounds on `cos u` and `sin u` on a piece `[a, b] ⊆ [0, 1]`. -/
theorem cos_sin_piece {a b u : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hu : a ≤ u ∧ u ≤ b) :
    (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 ≤ Real.cos u ∧
      Real.cos u ≤ 1 - a ^ 2 / 2 + a ^ 4 / 24) ∧
    (a - a ^ 3 / 6 ≤ Real.sin u ∧ Real.sin u ≤ b - b ^ 3 / 6 + b ^ 5 / 120) ∧
    0 ≤ 1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 ∧ 0 ≤ a - a ^ 3 / 6 := by
  have hpi := pi_gt
  have hb0 : 0 ≤ b := le_trans ha (le_trans hu.1 hu.2)
  have hxl : 1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 ≤ Real.cos u :=
    le_trans (cos_ge_taylor6 hb0) (Real.cos_le_cos_of_nonneg_of_le_pi (le_trans ha hu.1)
      (by linarith) hu.2)
  have hxh : Real.cos u ≤ 1 - a ^ 2 / 2 + a ^ 4 / 24 :=
    le_trans (Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) hu.1) (cos_le_taylor4 ha)
  have hyl : a - a ^ 3 / 6 ≤ Real.sin u :=
    le_trans (Real.sin_ge_sub_cube ha) (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (by linarith) hu.1)
  have hyh : Real.sin u ≤ b - b ^ 3 / 6 + b ^ 5 / 120 :=
    le_trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hu.2)
      (sin_le_taylor5 hb0)
  have hxl0 : 0 ≤ 1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 := by
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg hb0 4, pow_le_pow_left₀ hb0 hb 6, pow_nonneg hb0 6]
  have hyl0 : 0 ≤ a - a ^ 3 / 6 := by
    have : a ≤ 1 := le_trans hu.1 (le_trans hu.2 hb)
    nlinarith [pow_le_pow_left₀ ha this 2]
  exact ⟨⟨hxl, hxh⟩, ⟨hyl, hyh⟩, hxl0, hyl0⟩

/-- One piece `[a, b] ⊆ [0, 1]` of the chord phase: if the three numeric inequalities `h1`, `h2`, `h3` hold for the Taylor interval bounds at `a` and `b`, then for every `u ∈ [a, b]` we have `0 ≤ Pc u`, `Fc u ≤ Pc u ^ 2` and `0 < Fc u`. Applies `cos_sin_piece` and `piece_alg`. -/
theorem piece {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (h1 : 0 ≤ (7560 / 10000 + 9685 / 10000) * (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720) +
      (6538 / 10000 + 2472 / 10000) * (a - a ^ 3 / 6) + 8930 / 10000 / 2 - b +
      2472 / 10000 * (a * (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720)) -
      9692 / 10000 * (b * (b - b ^ 3 / 6 + b ^ 5 / 120)))
    (h2 : 2 - a * (8930 / 10000) + b ^ 2 + 2 * (6545 / 10000) * (1 - a ^ 2 / 2 + a ^ 4 / 24) -
      2 * (7560 / 10000) * (a - a ^ 3 / 6) -
      2 * (9685 / 10000) * (a * (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720)) -
      2 * (2472 / 10000) * (a * (a - a ^ 3 / 6)) ≤
      ((7560 / 10000 + 9685 / 10000) * (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720) +
      (6538 / 10000 + 2472 / 10000) * (a - a ^ 3 / 6) + 8930 / 10000 / 2 - b +
      2472 / 10000 * (a * (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720)) -
      9692 / 10000 * (b * (b - b ^ 3 / 6 + b ^ 5 / 120))) ^ 2)
    (h3 : 0 < 2 - b * (8931 / 10000) + a ^ 2 +
      2 * (6538 / 10000) * (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720) -
      2 * (7566 / 10000) * (b - b ^ 3 / 6 + b ^ 5 / 120) -
      2 * (9692 / 10000) * (b * (1 - a ^ 2 / 2 + a ^ 4 / 24)) -
      2 * (2480 / 10000) * (b * (b - b ^ 3 / 6 + b ^ 5 / 120)))
    {u : ℝ} (hu : a ≤ u ∧ u ≤ b) : 0 ≤ Pc u ∧ Fc u ≤ Pc u ^ 2 ∧ 0 < Fc u := by
  obtain ⟨⟨hxl, hxh⟩, ⟨hyl, hyh⟩, hxl0, hyl0⟩ := cos_sin_piece ha hb hu
  have hL := chordLen_bounds
  have hs2 := sin_2α_bounds
  have hc2 := cos_2α_bounds
  have key := piece_alg (u := u) (x := Real.cos u) (y := Real.sin u) (S2 := Real.sin (2 * α))
    (C2 := Real.cos (2 * α)) (Sg := Real.sin (2 * α - β / 2)) (Cg := Real.cos (2 * α - β / 2))
    (by constructor <;> linarith only [hs2.1, hs2.2])
    (by constructor <;> linarith only [hc2.1, hc2.2]) sin_g_bounds cos_g_bounds (L := chordLen)
    (by constructor <;> linarith only [hL.1, hL.2]) ha hu ⟨hxl, hxh⟩ ⟨hyl, hyh⟩ hxl0 hyl0 h1 h2 h3
  have hPc : Pc u = Real.sin (2 * α) * Real.cos u - Real.cos (2 * α) * Real.sin u +
      Real.sin (2 * α - β / 2) * Real.cos u - Real.cos (2 * α - β / 2) * Real.sin u +
      chordLen / 2 - u - u * (Real.cos (2 * α - β / 2) * Real.cos u +
        Real.sin (2 * α - β / 2) * Real.sin u) := by
    unfold Pc; rw [Real.sin_sub (2 * α), Real.sin_sub (2 * α - β / 2),
      Real.cos_sub (2 * α - β / 2)]; ring
  have hFc : Fc u = 2 - u * chordLen + u ^ 2 - 2 * (Real.cos (2 * α) * Real.cos u +
      Real.sin (2 * α) * Real.sin u) - 2 * u * (Real.sin (2 * α - β / 2) * Real.cos u -
        Real.cos (2 * α - β / 2) * Real.sin u) := by
    unfold Fc; rw [Real.cos_sub (2 * α), Real.sin_sub (2 * α - β / 2)]
  rw [hPc, hFc]
  exact key

/-- For `u ∈ [0, chordLen]`: `0 ≤ Pc u`, `Fc u ≤ Pc u ^ 2` and `0 < Fc u` (the source's `cos φ + cos θ ≥ 1`). Proved by splitting `[0, chordLen]` into six pieces and applying `piece` to each. -/
theorem chord_ok {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ chordLen) :
    0 ≤ Pc u ∧ Fc u ≤ Pc u ^ 2 ∧ 0 < Fc u := by
  have hL := chordLen_bounds
  rcases le_total u (23 / 100) with ha | ha
  · exact piece (a := 0) (b := 23 / 100) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨h0, ha⟩
  rcases le_total u (46 / 100) with hb | hb
  · exact piece (a := 23 / 100) (b := 46 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨ha, hb⟩
  rcases le_total u (64 / 100) with hc | hc
  · exact piece (a := 46 / 100) (b := 64 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨hb, hc⟩
  rcases le_total u (76 / 100) with hd | hd
  · exact piece (a := 64 / 100) (b := 76 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨hc, hd⟩
  rcases le_total u (84 / 100) with he | he
  · exact piece (a := 76 / 100) (b := 84 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨hd, he⟩
  · exact piece (a := 84 / 100) (b := 8931 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨he, by linarith [hL.2]⟩

/-- **Lemma 3.2 of the source**: on the chord, the cost `u + ‖Q - S‖` does not increase. -/
theorem chord_antitone :
    AntitoneOn (fun u => u + Real.sqrt (Fc u)) (Set.Icc 0 chordLen) := by
  have hcont : Continuous Fc := continuous_iff_continuousAt.2 fun u => (hasDerivAt_Fc u).continuousAt
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 chordLen)
  · exact (continuous_id.add (Real.continuous_sqrt.comp hcont)).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    have hF := (chord_ok hu.1.le hu.2.le).2.2
    exact (((hasDerivAt_id' u).add ((hasDerivAt_Fc u).sqrt hF.ne')).differentiableAt
      ).differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    obtain ⟨hP, hFP, hF⟩ := chord_ok hu.1.le hu.2.le
    have hd : HasDerivAt (fun u => u + Real.sqrt (Fc u))
        (1 + -2 * Pc u / (2 * Real.sqrt (Fc u))) u :=
      (hasDerivAt_id' u).add ((hasDerivAt_Fc u).sqrt hF.ne')
    rw [hd.deriv]
    have hs : 0 < Real.sqrt (Fc u) := Real.sqrt_pos.2 hF
    have hle : Real.sqrt (Fc u) ≤ Pc u := by
      calc Real.sqrt (Fc u) ≤ Real.sqrt (Pc u ^ 2) := Real.sqrt_le_sqrt hFP
        _ = Pc u := Real.sqrt_sq hP
    rw [show (1:ℝ) + -2 * Pc u / (2 * Real.sqrt (Fc u)) = 1 - Pc u / Real.sqrt (Fc u) by
      field_simp; ring]
    have : 1 ≤ Pc u / Real.sqrt (Fc u) := by rw [le_div_iff₀ hs]; linarith
    linarith

/-- On the chord, `u + ‖Q - S‖ ≤ 2 sin α`, its value at `C_{-α}`. -/
theorem chord_cost {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ chordLen) :
    u + dist (Qc u) (circlePoint (α - u)) ≤ 2 * Real.sin α := by
  have hd : ∀ v, dist (Qc v) (circlePoint (α - v)) = Real.sqrt (Fc v) := fun v => by
    rw [← dist_Qc_sq, Real.sqrt_sq dist_nonneg]
  have hL0 : 0 ≤ chordLen := le_trans h0 h1
  have h := chord_antitone ⟨le_rfl, hL0⟩ ⟨h0, h1⟩ h0
  simp only at h
  rw [hd]
  refine le_trans h (le_of_eq ?_)
  rw [← hd, zero_add]
  have hpi := pi_gt
  have hq : Qc 0 = circlePoint (-α) := by simp [Qc]
  rw [hq, sub_zero, dist_comm, dist_circlePoint_eq (by rw [α_eq]; norm_num)
    (by rw [α_eq]; linarith)]
  congr 1; ring_nf

/-- The cost of the first phase is increasing. -/
theorem phase1_mono : MonotoneOn (fun s => s + 2 * Real.sin s) (Set.Icc 0 (Real.pi - α)) := by
  have hd : ∀ s, HasDerivAt (fun s => s + 2 * Real.sin s) (1 + 2 * Real.cos s) s := fun s =>
    (hasDerivAt_id' s).add ((Real.hasDerivAt_sin s).const_mul 2)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi - α))
  · exact fun s _ => (hd s).continuousAt.continuousWithinAt
  · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    have hα0 : 0 ≤ α := by rw [α_eq]; norm_num
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi hs.1.le (by linarith) hs.2.le
    rw [Real.cos_pi_sub] at hc
    have := cos_α_bounds
    linarith [this.2]

/-- The source's `E₁`: `1 + π - α + 2 sin α ≤ bound`. -/
theorem E1_le : 1 + (Real.pi - α) + 2 * Real.sin α ≤ bound := by
  have := sin_α_bounds.2
  have hpi := pi_lt
  rw [bound_eq]; rw [α_eq] at this ⊢; linarith

/-- The chord the queen walks has length `chordLen`. -/
theorem chord_dist : dist (circlePoint (-α)) (circlePoint (β - α)) = chordLen := by
  have hpi := pi_gt
  rw [dist_comm, dist_circlePoint_eq (by rw [β_eq, α_eq]; norm_num) (by rw [β_eq, α_eq]; linarith),
    show (β - α - -α) / 2 = β / 2 by ring]
  rfl

/-- The point of the circle the servant visits at `1 + s` costs at most `bound`
(the source's `E₁` and `E₂`, and the chord phase by Lemma 3.2). -/
theorem servant_cost (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ Real.pi + α - β) :
    1 + s + dist (queenAfter s) (circlePoint (Real.pi - s)) ≤ bound := by
  have hpi := pi_gt
  have hpi2 := pi_lt
  have hL := chordLen_bounds
  have hα : α = 114193 / 100000 := α_eq
  have hβ : β = 925793 / 1000000 := β_eq
  unfold queenAfter
  split_ifs with h1 h2
  · rw [dist_circlePoint_eq (by linarith) (by linarith),
      show (Real.pi + s - (Real.pi - s)) / 2 = s by ring]
    have hm := phase1_mono ⟨hs0, h1⟩ ⟨by linarith, le_rfl⟩ h1
    simp only at hm
    rw [Real.sin_pi_sub] at hm
    linarith [E1_le]
  · have hS : circlePoint (Real.pi - s) = circlePoint (α - (s - (Real.pi - α))) := by
      congr 1; ring
    have hq : circlePoint (-α) + ((s - (Real.pi - α)) / chordLen) •
        (circlePoint (β - α) - circlePoint (-α)) = Qc (s - (Real.pi - α)) := rfl
    rw [hS, hq]
    have := chord_cost (u := s - (Real.pi - α)) (by linarith) (by linarith)
    linarith [E1_le]
  · rw [not_le] at h1 h2
    rw [dist_comm, dist_circlePoint_eq (by linarith) (by linarith),
      show (Real.pi - s - (β - α - (s - (Real.pi - α + chordLen)))) / 2 =
        (2 * α - β - chordLen) / 2 by ring]
    have hm : (2 * α - β - chordLen) / 2 ≤ 2324919 / 10000000 := by linarith
    have hs1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hm
    have hs2 := sin_le_taylor5 (x := 2324919 / 10000000) (by norm_num)
    norm_num at hs2
    rw [bound_eq]
    linarith

/-- The last point the queen visits costs at most `bound` (the source's `E₀`). -/
theorem queen_cost : 1 + (Real.pi - α) + chordLen + β ≤ bound := by
  have h := sin_h_bounds.2
  have hpi := pi_lt
  unfold chordLen
  rw [bound_eq, α_eq]
  rw [β_eq] at h ⊢
  linarith

end MobilityMatters.Survey.Evacuation.RowsDiskPriorityOne.Search1Cost

