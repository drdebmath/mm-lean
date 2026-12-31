module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fPursuit
public import Mathlib.Analysis.Real.Pi.Bounds
public import MobilityMatters.Survey.Evacuation.Lemmas.Shared.Helpers20

@[expose] public section

/-!
# Two face-to-face robots on the disk: Czyzowicz2020

Czyzowicz2020FaceToFace, Algorithm C and Theorem 2.8, PDF pp. 11–14 → `c20_meeting_plan` → PROVED.

The `MeetingPlan` of parent task #434 (`Lemmas/DiskTwoF2fPursuit.lean`) for the baselines of
Algorithm `C(χ, φ, λ)` with the source's parameters taken as exact rationals,
`χ = 2.631865`, `φ = 0.44916`, `λ = 0.05762`, at the deadline `T = 5.629` (the source's
`5.628`, Theorem 2.8, rounded up at the last digit; EF2: the score is the absolute time).
The paper's numeric maxima are not assumed: every inequality is certified here.

| source | Lean | status |
|---|---|---|
| Algorithm `C(χ, φ, λ)`, p. 11: deployment `OA`, arc `AB` of length `χ`, triangular detour `BG` (length `λ`, angle `φ` with `BD`), `GC ⊥ AA'`, `CB`, arc `BA'`; the other robot is the reflection in `AA'` | `C20.path`, `C20.base` | DEFINED |
| unit speed of both baselines (arc ≤ chord, the three detour segments at unit speed) | `C20.base_speed` | PROVED |
| the baselines stay in the disk | `C20.base_inside` | PROVED |
| Lemma 2.6 (b): detour length `λ + sin χ - λ cos φ + √(sin² χ + λ² sin² φ)` | `C20.tau` (the path is built with these segment lengths), `C20.path_5`, `C20.path_6` | PROVED |
| every exit is visited by its finder at time `s ≤ T` (`s = 1 + y`, or `1 + y + τ` beyond `D`) | `C20.core` | PROVED |
| Lemma 2.7 / Theorem 2.8: cost `≤ 5.628 < T` in every phase, in the fixed-midpoint form `dist p (other m) ≤ (T - s)/2`, `m = (T + s)/2` | `C20.ph1` … `C20.ph6b`, `C20.core` | PROVED |
| the plan | `c20_meeting_plan` | PROVED |

Coordinates: `O = (0, 0)`, `A = (0, 1)`, `AA'` the `y`-axis; robot `0` explores clockwise,
`B = (sin χ, cos χ)`, `G = B + λ(-cos φ, sin φ)`, `C = (0, G_y)`; robot `1` is the reflection
`x ↦ -x`.  An exit at arc distance `y ∈ [0, π]` from `A` on the side of robot `1` is found by
robot `1` (the other side is symmetric).

Method (instead of the closed forms `h(y)`, `h'(y)`, `p(χ)` of Lemmas 2.4, 2.6 (a) and (3), which
compute the catch point): as the brief notes, a pickup and return by `T` is the same as the
fixed-midpoint inequality, so `C20.core` checks `dist² ≤ ((T - s)/2)²` directly, split by the
phase of robot `0` at time `m` (the phases of Lemma 2.7, read at `m`):
* `ph1` arc `AB` (`y ≤ 0.63473`), `ph5` arc `BA'` before the detour is reached by the finder,
  `ph6a` arc `BA'` and `ph6b` waiting at `A'` for exits beyond `D` (`s = 1 + y + τ`): the distance
  is a chord, `2 - 2 cos z ≤ (ρ₀ + ρ₁ z)²`, with `cos z ≥` its Taylor polynomial of degree 14;
* `ph2` (`BG`), `ph3` (`GC`), `ph4` (`CB`): the claim is
  `c₀ + c₁ y + (d₀ + d₁ y) sin y + (e₀ + e₁ y) cos y ≤ 0` with coefficients built from
  `sin χ, cos χ, sin φ, cos φ, sin (χ - φ)` (Taylor bounds of degree 16–19, rational enclosures of
  width `≤ 6·10⁻⁹`), `|CB|` and the unit vector of `CB`; `C20.seg_reduce` replaces `sin y`,
  `cos y` by their Taylor polynomials (degrees 13, 12) and the coefficients by rationals within
  `10⁻⁷`.
The resulting rational polynomials (degree 14) are bounded on their (rational, slightly enlarged)
intervals by exact Bernstein certificates checked by `linear_combination` (`C20.arc*_cert`,
`C20.seg*_cert*`; one piece each, three for `GC`).  Margins of these polynomials (squared form):
`4.1·10⁻³` (`AB`), `3.8·10⁻³` (`BG`), `3.1·10⁻³` (`GC`), `2.1·10⁻²` (`CB`), `2.1·10⁻²`
(`BA'`, early exits), `1.0·10⁻³` (`BA'`, late exits), `5.4·10⁻³` (`A'`); the smallest slack of
the distance inequality is `≈ 8.3·10⁻⁴`, at `y ≈ 0.8457` (robot `0` on `GC`), matching the source's
worst case `1 + 4.627972`.  Rational endpoints and coefficients were computed offline; nothing
is assumed from them, each one is checked in Lean.  SE-f2f-hop is immaterial (two robots, one
exit).

**Shared helpers.** The other three plan files import this file: `Czyzowicz2014` (C14),
`Brandt2017` (B17) and `Disser2019` (D19); `Rows/DiskTwoF2f.lean` uses `c20_meeting_plan`.
The public declarations, with the sibling files that use them:
* Taylor bounds: `C20.zero_le_of_deriv` (D19, which continues the ladder to degree 23),
  `C20.cos_le4` (C14), `C20.cos_le12`, `C20.sin_le13`, `C20.cos_ge14`, `C20.sin_ge15` (D19),
  `C20.cos_le16`, `C20.sin_le17`, `C20.cos_ge18`, `C20.sin_ge19` (B17, D19); the steps in
  between, `C20.cos_ge10`, `C20.sin_ge11`, are private; degrees 4–9 are the shared
  `TaylorTrig.*` of `Lemmas/Shared/Helpers20` (`C20.zero_le_of_deriv`, `C20.cos_le4` are aliases);
* Taylor polynomials and constants: `C20.Lc14`, `C20.Uc12`, `C20.Us13`, `C20.Us13_abs`,
  `C20.Uc12_abs` (B17, D19), `C20.pi_b` (C14, B17, D19);
* products and reduction: `C20.mul_le_of_abs` (D19), `C20.mul_mem` (B17), `C20.seg_reduce`
  (B17);
* points and chords: `C20.pt`, `C20.pt_dist_le`, `C20.pt_mem`, `C20.pt_zero`, `C20.sgn_sq`,
  `C20.arc_sq`, `C20.chord` (C14, B17, D19), `C20.pt_dist` (C14), `C20.arc_gen`, `C20.min_lip`
  (B17, D19), `C20.sphere_sq` (this file, in `pickup_of_core`);
* unit speed of a path: `PathLip`, `PathLipI` (B17, D19), `PathLip.glue`, `PathLip.glueI`;
* the mirrored baselines: `mirror_dist` (B17, D19);
* the common end of every plan: `pickup_of_core` (C14, B17, D19). A `core` inequality for every
  exit angle `y ∈ [0, π]` gives the pickup of every exit `p`, through `y = arccos (p 1)` and the
  sign of `p 0`;
* the plan `c20_meeting_plan`.
Every other declaration of the file is private.
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoF2f

/-! ### Taylor bounds for `sin` and `cos` (by repeated integration) -/

/-- Alias of `TaylorTrig.apply_zero_le_of_deriv_nonneg` (`Lemmas/Shared/Helpers20`), kept because
`DiskTwoF2fDisser2019Plan` (outside the dedup task's scope) uses this name. -/
theorem C20.zero_le_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x :=
  TaylorTrig.apply_zero_le_of_deriv_nonneg hf hd hx

/-- Alias of `TaylorTrig.cos_le_taylor4` (`Lemmas/Shared/Helpers20`), kept because
`DiskTwoF2fCzyzowicz2014Plan` (outside the dedup task's scope) uses this name. -/
theorem C20.cos_le4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 :=
  TaylorTrig.cos_le_taylor4 hx

/-- Lower bound for `Real.cos x` by its degree-10 Taylor polynomial, for `0 ≤ x`. The polynomial through `x ^ 10 / 3628800` with alternating signs does not exceed `Real.cos x`; proved by integrating the degree-9 upper bound for `Real.sin`. -/
private theorem C20.cos_ge10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := C20.zero_le_of_deriv (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
    (f' := fun x => -Real.sin x + (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)) (fun x => by
      have := (Real.hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := TaylorTrig.sin_le_taylor9 hx; linarith) hx
  simp at h; linarith

/-- Lower bound for `Real.sin x` by its degree-11 Taylor polynomial, for `0 ≤ x`. The polynomial through `x ^ 11 / 39916800` with alternating signs does not exceed `Real.sin x`; proved by integrating `C20.cos_ge10`. -/
private theorem C20.sin_ge11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x := by
  have h := C20.zero_le_of_deriv (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800)) (fun x => by
      have := (Real.hasDerivAt_sin x).sub ((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.cos_ge10 hx; linarith) hx
  simp at h; linarith

/-- Upper bound for `Real.cos x` by its degree-12 Taylor polynomial, for `0 ≤ x`. `Real.cos x` does not exceed the polynomial through `x ^ 12 / 479001600` with alternating signs; proved by integrating `C20.sin_ge11`. Used by the D19 phase bounds `C20.ph2`, `C20.ph3` and `C20.ph4` and by `C20.Uc12_abs`. -/
theorem C20.cos_le12 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
  have h := C20.zero_le_of_deriv (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - Real.cos x)
    (f' := fun x => -(x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800) + Real.sin x) (fun x => by
      have := (((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add ((hasDerivAt_pow 12 x).div_const 479001600)).sub (Real.hasDerivAt_cos x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.sin_ge11 hx; linarith) hx
  simp at h; linarith

/-- Upper bound for `Real.sin x` by its degree-13 Taylor polynomial, for `0 ≤ x`. `Real.sin x` does not exceed the polynomial through `x ^ 13 / 6227020800` with alternating signs; proved by integrating `C20.cos_le12`. -/
theorem C20.sin_le13 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 := by
  have h := C20.zero_le_of_deriv (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - Real.cos x) (fun x => by
      have := (((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add ((hasDerivAt_pow 13 x).div_const 6227020800)).sub (Real.hasDerivAt_sin x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.cos_le12 hx; linarith) hx
  simp at h; linarith

/-- Lower bound for `Real.cos x` by its degree-14 Taylor polynomial, for `0 ≤ x`. The polynomial through `x ^ 14 / 87178291200` with alternating signs does not exceed `Real.cos x`; proved by integrating `C20.sin_le13`. The degree-14 polynomial is the lower bound `C20.Lc14` used for the arc phases. -/
theorem C20.cos_ge14 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 ≤ Real.cos x := by
  have h := C20.zero_le_of_deriv (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200))
    (f' := fun x => -Real.sin x + (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800)) (fun x => by
      have := (Real.hasDerivAt_cos x).sub ((((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add ((hasDerivAt_pow 12 x).div_const 479001600)).sub ((hasDerivAt_pow 14 x).div_const 87178291200))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.sin_le13 hx; linarith) hx
  simp at h; linarith

/-- Lower bound for `Real.sin x` by its degree-15 Taylor polynomial, for `0 ≤ x`. The polynomial through `x ^ 15 / 1307674368000` with alternating signs does not exceed `Real.sin x`; proved by integrating `C20.cos_ge14`. -/
theorem C20.sin_ge15 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 ≤ Real.sin x := by
  have h := C20.zero_le_of_deriv (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200)) (fun x => by
      have := (Real.hasDerivAt_sin x).sub ((((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add ((hasDerivAt_pow 13 x).div_const 6227020800)).sub ((hasDerivAt_pow 15 x).div_const 1307674368000))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.cos_ge14 hx; linarith) hx
  simp at h; linarith

/-- Upper bound for `Real.cos x` by its degree-16 Taylor polynomial, for `0 ≤ x`. `Real.cos x` does not exceed the polynomial through `x ^ 16 / 20922789888000` with alternating signs; proved by integrating `C20.sin_ge15`. Used for the rational enclosures of `C20.cc` and `C20.cp`. -/
theorem C20.cos_le16 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 := by
  have h := C20.zero_le_of_deriv (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - Real.cos x)
    (f' := fun x => -(x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000) + Real.sin x) (fun x => by
      have := (((((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add ((hasDerivAt_pow 12 x).div_const 479001600)).sub ((hasDerivAt_pow 14 x).div_const 87178291200)).add ((hasDerivAt_pow 16 x).div_const 20922789888000)).sub (Real.hasDerivAt_cos x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.sin_ge15 hx; linarith) hx
  simp at h; linarith

/-- Upper bound for `Real.sin x` by its degree-17 Taylor polynomial, for `0 ≤ x`. `Real.sin x` does not exceed the polynomial through `x ^ 17 / 355687428096000` with alternating signs; proved by integrating `C20.cos_le16`. Used for the rational enclosures of `C20.sc`, `C20.sp` and `C20.k`. -/
theorem C20.sin_le17 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 := by
  have h := C20.zero_le_of_deriv (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - Real.cos x) (fun x => by
      have := (((((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add ((hasDerivAt_pow 13 x).div_const 6227020800)).sub ((hasDerivAt_pow 15 x).div_const 1307674368000)).add ((hasDerivAt_pow 17 x).div_const 355687428096000)).sub (Real.hasDerivAt_sin x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.cos_le16 hx; linarith) hx
  simp at h; linarith

/-- Lower bound for `Real.cos x` by its degree-18 Taylor polynomial, for `0 ≤ x`. The polynomial through `x ^ 18 / 6402373705728000` with alternating signs does not exceed `Real.cos x`; proved by integrating `C20.sin_le17`. Used for the rational enclosures of `C20.cc` and `C20.cp`. -/
theorem C20.cos_ge18 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000 ≤ Real.cos x := by
  have h := C20.zero_le_of_deriv (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000))
    (f' := fun x => -Real.sin x + (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000)) (fun x => by
      have := (Real.hasDerivAt_cos x).sub ((((((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add ((hasDerivAt_pow 12 x).div_const 479001600)).sub ((hasDerivAt_pow 14 x).div_const 87178291200)).add ((hasDerivAt_pow 16 x).div_const 20922789888000)).sub ((hasDerivAt_pow 18 x).div_const 6402373705728000))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.sin_le17 hx; linarith) hx
  simp at h; linarith

/-- Lower bound for `Real.sin x` by its degree-19 Taylor polynomial, for `0 ≤ x`. The polynomial through `x ^ 19 / 121645100408832000` with alternating signs does not exceed `Real.sin x`; proved by integrating `C20.cos_ge18`. Used for the rational enclosures of `C20.sc`, `C20.sp` and `C20.k`. -/
theorem C20.sin_ge19 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - x ^ 19 / 121645100408832000 ≤ Real.sin x := by
  have h := C20.zero_le_of_deriv (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - x ^ 19 / 121645100408832000))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000)) (fun x => by
      have := (Real.hasDerivAt_sin x).sub ((((((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add ((hasDerivAt_pow 13 x).div_const 6227020800)).sub ((hasDerivAt_pow 15 x).div_const 1307674368000)).add ((hasDerivAt_pow 17 x).div_const 355687428096000)).sub ((hasDerivAt_pow 19 x).div_const 121645100408832000))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.cos_ge18 hx; linarith) hx
  simp at h; linarith

/-! ### The parameters of Algorithm `C(χ, φ, λ)` and enclosures of its constants -/

/-- The deadline `T = 5.629` (the source's `5.628`, rounded up at the last digit). -/
noncomputable def C20.T : ℝ := 5629 / 1000
/-- The source's `χ₀ = 2.631865` (arc explored before the detour). -/
noncomputable def C20.chi : ℝ := 2631865 / 1000000
/-- The source's `φ₀ = 0.44916` (angle of the detour with the chord `BD`). -/
noncomputable def C20.phi : ℝ := 44916 / 100000
/-- The source's `λ₀ = 0.05762` (length of detour subphase 1). -/
noncomputable def C20.lam : ℝ := 5762 / 100000
/-- The `x`-coordinate of `B = (sin χ, cos χ)`, the end of arc `AB`: `Real.sin C20.chi`. Enclosed rationally by `C20.sc_b`. -/
noncomputable def C20.sc : ℝ := Real.sin C20.chi
/-- The `y`-coordinate of `B = (sin χ, cos χ)`, the end of arc `AB`: `Real.cos C20.chi`. Enclosed rationally by `C20.cc_b`. -/
noncomputable def C20.cc : ℝ := Real.cos C20.chi
/-- `sin φ`, where `φ = C20.phi`: the sine of the detour angle with the chord `BD`. Enclosed rationally by `C20.sp_b`. -/
noncomputable def C20.sp : ℝ := Real.sin C20.phi
/-- `cos φ`, where `φ = C20.phi`: the cosine of the detour angle with the chord `BD`. Enclosed rationally by `C20.cp_b`. -/
noncomputable def C20.cp : ℝ := Real.cos C20.phi
/-- `sin (χ - φ)`, the inner product of the chord direction with the detour direction. -/
noncomputable def C20.k : ℝ := Real.sin (C20.chi - C20.phi)
/-- `G = B + λ(-cos φ, sin φ)`, the end of detour subphase 1 (`B = (sin χ, cos χ)`). -/
noncomputable def C20.Gx : ℝ := C20.sc - C20.lam * C20.cp
/-- The `y`-coordinate of `G = B + λ(-cos φ, sin φ)`, the end of detour subphase 1: `C20.cc + C20.lam * C20.sp`, with `B = (C20.sc, C20.cc)`. Enclosed rationally by `C20.Gy_b`. -/
noncomputable def C20.Gy : ℝ := C20.cc + C20.lam * C20.sp
/-- `|CB| = √(sin² χ + λ² sin² φ)` (Lemma 2.6 (b)), `C = (0, G_y)` on the diameter `AA'`. -/
noncomputable def C20.l3 : ℝ := Real.sqrt (C20.sc ^ 2 + (C20.lam * C20.sp) ^ 2)
/-- The unit vector from `C` to `B`: `(e1, -e2)`. -/
noncomputable def C20.e1 : ℝ := C20.sc / C20.l3
/-- The `y`-component magnitude of the unit vector from `C` to `B`: `C20.lam * C20.sp / C20.l3`. The unit vector itself is `(C20.e1, -C20.e2)`, since `B - C = (C20.sc, -C20.lam * C20.sp)` and `C20.l3 = |CB|`. Enclosed rationally by `C20.e2_b`. -/
noncomputable def C20.e2 : ℝ := C20.lam * C20.sp / C20.l3
/-- The length of the whole detour `BG + GC + CB` (Lemma 2.6 (b)). -/
noncomputable def C20.tau : ℝ := C20.lam + C20.Gx + C20.l3

/-- Rational enclosure of `C20.sc = Real.sin C20.chi`: the two bounds stated in the conclusion. No hypotheses; proved from the Taylor bounds `C20.sin_ge19` and `C20.sin_le17` at `C20.chi`. -/
private theorem C20.sc_b : (3049622124591 / 6250000000000 : ℝ) ≤ C20.sc ∧ C20.sc ≤ (121984885182183 / 250000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ C20.chi := by norm_num [C20.chi]
  have hl := C20.sin_ge19 h0
  have hu := C20.sin_le17 h0
  simp only [C20.sc, C20.chi] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `C20.cc = Real.cos C20.chi`: the two bounds stated in the conclusion. No hypotheses; proved from the Taylor bounds `C20.cos_ge18` and `C20.cos_le16` at `C20.chi`. -/
private theorem C20.cc_b : (-872877428700951 / 1000000000000000 : ℝ) ≤ C20.cc ∧ C20.cc ≤ (-43643871148383 / 50000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ C20.chi := by norm_num [C20.chi]
  have hl := C20.cos_ge18 h0
  have hu := C20.cos_le16 h0
  simp only [C20.cc, C20.chi] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `C20.sp = Real.sin C20.phi`: the two bounds stated in the conclusion. No hypotheses; proved from the Taylor bounds `C20.sin_ge19` and `C20.sin_le17` at `C20.phi`. -/
private theorem C20.sp_b : (108552251294593 / 250000000000000 : ℝ) ≤ C20.sp ∧ C20.sp ≤ (434209005178373 / 1000000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ C20.phi := by norm_num [C20.phi]
  have hl := C20.sin_ge19 h0
  have hu := C20.sin_le17 h0
  simp only [C20.sp, C20.phi] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `C20.cp = Real.cos C20.phi`: the two bounds stated in the conclusion. No hypotheses; proved from the Taylor bounds `C20.cos_ge18` and `C20.cos_le16` at `C20.phi`. -/
private theorem C20.cp_b : (900812155680643 / 1000000000000000 : ℝ) ≤ C20.cp ∧ C20.cp ≤ (225203038920161 / 250000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ C20.phi := by norm_num [C20.phi]
  have hl := C20.cos_ge18 h0
  have hu := C20.cos_le16 h0
  simp only [C20.cp, C20.phi] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `C20.k = Real.sin (C20.chi - C20.phi)`: the two bounds stated in the conclusion. No hypotheses; proved from the Taylor bounds `C20.sin_ge19` and `C20.sin_le17` at `C20.chi - C20.phi`. -/
private theorem C20.k_b : (409276554367923 / 500000000000000 : ℝ) ≤ C20.k ∧ C20.k ≤ (102319138594817 / 125000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ (C20.chi - C20.phi) := by norm_num [C20.chi, C20.phi]
  have hl := C20.sin_ge19 h0
  have hu := C20.sin_le17 h0
  simp only [C20.k, C20.chi, C20.phi] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `C20.Gx = C20.sc - C20.lam * C20.cp`, the `x`-coordinate of `G`: the two bounds stated in the conclusion. No hypotheses; proved by `linarith` from the enclosures `C20.sc_b` and `C20.cp_b`. -/
private theorem C20.Gx_b : (5450434294053016159 / 12500000000000000000 : ℝ) ≤ C20.Gx ∧ C20.Gx ≤ (21801737215920667517 / 50000000000000000000 : ℝ) := by
  have := C20.sc_b; have := C20.cp_b
  simp only [C20.Gx, C20.lam]
  constructor <;> linarith

/-- Rational enclosure of `C20.Gy = C20.cc + C20.lam * C20.sp`, the `y`-coordinate of `G`: the two bounds stated in the conclusion. No hypotheses; proved by `linarith` from the enclosures `C20.cc_b` and `C20.sp_b`. -/
private theorem C20.Gy_b : (-10598228822782165067 / 12500000000000000000 : ℝ) ≤ C20.Gy ∧ C20.Gy ≤ (-42392915004464107387 / 50000000000000000000 : ℝ) := by
  have := C20.cc_b; have := C20.sp_b
  simp only [C20.Gy, C20.lam]
  constructor <;> linarith

/-- Rational enclosure of `C20.l3 = Real.sqrt (C20.sc ^ 2 + (C20.lam * C20.sp) ^ 2)`, the length `|CB|`: the two bounds stated in the conclusion. No hypotheses; proved from the enclosures `C20.sc_b` and `C20.sp_b` via `Real.le_sqrt` and `Real.sqrt_le_iff`. -/
private theorem C20.l3_b : (488580547239811 / 1000000000000000 : ℝ) ≤ C20.l3 ∧ C20.l3 ≤ (244290274016471 / 500000000000000 : ℝ) := by
  have hs := C20.sc_b; have hp := C20.sp_b
  constructor
  · rw [C20.l3, Real.le_sqrt (by norm_num) (by positivity)]
    simp only [C20.lam]; nlinarith
  · rw [C20.l3, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp only [C20.lam]; nlinarith

/-- Rational enclosure of `C20.e1 = C20.sc / C20.l3`, the `x`-component of the unit vector from `C` to `B` (`B - C = (C20.sc, -C20.lam * C20.sp)` and `C20.l3 = |CB|`): the two bounds stated in the conclusion. No hypotheses; proved from `C20.sc_b` and `C20.l3_b` and the positivity of `C20.l3` via `le_div_iff₀` and `div_le_iff₀`. -/
private theorem C20.e1_b : (7989504156873 / 8000000000000 : ℝ) ≤ C20.e1 ∧ C20.e1 ≤ (998688022855801 / 1000000000000000 : ℝ) := by
  have hs := C20.sc_b; have hl := C20.l3_b
  have hpos : 0 < C20.l3 := by linarith
  constructor
  · rw [C20.e1, le_div_iff₀ hpos]; nlinarith
  · rw [C20.e1, div_le_iff₀ hpos]; nlinarith

/-- Rational enclosure of `C20.e2 = C20.lam * C20.sp / C20.l3`, the `y`-component magnitude of the unit vector from `C` to `B` (the unit vector itself is `(C20.e1, -C20.e2)`): the two bounds stated in the conclusion. No hypotheses; proved from `C20.sp_b` and `C20.l3_b` and the positivity of `C20.l3` via `le_div_iff₀` and `div_le_iff₀`. -/
private theorem C20.e2_b : (1600242975487 / 31250000000000 : ℝ) ≤ C20.e2 ∧ C20.e2 ≤ (6400971912339 / 125000000000000 : ℝ) := by
  have hs := C20.sp_b; have hl := C20.l3_b
  have hpos : 0 < C20.l3 := by linarith
  constructor
  · rw [C20.e2, le_div_iff₀ hpos]; simp only [C20.lam]; nlinarith
  · rw [C20.e2, div_le_iff₀ hpos]; simp only [C20.lam]; nlinarith

/-- Rational enclosure of `C20.tau = C20.lam + C20.Gx + C20.l3`, the length of the whole detour `BG + GC + CB` (Lemma 2.6 (b)): the two bounds stated in the conclusion. No hypotheses; proved by `linarith` from `C20.Gx_b` and `C20.l3_b`. -/
private theorem C20.tau_b : (12277941134550653659 / 12500000000000000000 : ℝ) ≤ C20.tau ∧ C20.tau ≤ (49111764617567767517 / 50000000000000000000 : ℝ) := by
  have := C20.Gx_b; have := C20.l3_b
  simp only [C20.tau, C20.lam]
  constructor <;> linarith

/-- Rational enclosure of `Real.pi` between the two bounds stated in the conclusion, which differ by `1 / 10 ^ 20`. No hypotheses; proved from Mathlib's `Real.pi_gt_d20` and `Real.pi_lt_d20`. -/
theorem C20.pi_b : (314159265358979323846 / 100000000000000000000 : ℝ) ≤ Real.pi ∧
    Real.pi ≤ (314159265358979323847 / 100000000000000000000 : ℝ) := by
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-! ### Bernstein certificates of the polynomial bounds -/

/-- Taylor polynomial of `cos` of degree 14 (a lower bound for `x ≥ 0`). -/
noncomputable def C20.Lc14 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 -
    x ^ 14 / 87178291200
/-- Taylor polynomial of `cos` of degree 12 (an upper bound for `x ≥ 0`). -/
noncomputable def C20.Uc12 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600
/-- Taylor polynomial of `sin` of degree 13 (an upper bound for `x ≥ 0`). -/
noncomputable def C20.Us13 (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800

/-- Bernstein certificate for the arc `AB` (phase `C20.ph1`): if `h0` and `h1` hold, i.e. `4629 / 2000 ≤ z ≤ 653319 / 200000`, then the chord bound `2 - 2 * C20.Lc14 z - ((1543 / 500 : ℝ) + (-1 / 3 : ℝ) * z) ^ 2 ≤ 0` holds, where `C20.Lc14` is the degree-14 Taylor polynomial of `cos`. Proved by unfolding `C20.Lc14` and `linear_combination` of the nonnegative Bernstein terms `(z - 4629 / 2000) ^ i * (653319 / 200000 - z) ^ (14 - i)`. -/
private theorem C20.arcA1_cert {z : ℝ} (h0 : (4629 / 2000 : ℝ) ≤ z) (h1 : z ≤ (653319 / 200000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((1543 / 500 : ℝ) + (-1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (85161209351460046005382843535181202061296888779355733984375000000000000000000 / 21385148711967662564934720711232766470251816824109950128413911896721105861061 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (1375977296169903179522482917872872317454129203143158272039062500000000000000000 / 27495191201101280440630355200156414033180907345284221593675029581498564678507 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (1837592207570454439681258156820489617408603242218088073980195312500000000000000 / 6345044123331064717068543507728403238426363233527128060078852980345822618117 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (2161198942039118816777817158590291123414411508123405471350845312500000000000000 / 2115014707777021572356181169242801079475454411175709353359617660115274206039 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (157166836942859416392187475777413181629633797211335296173775457031250000000000 / 64091354781121865828975186946751547862892557914415434950291444245917400183 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (2437910198501954184757242262267279811107337396277165538270107967421875000000000 / 576822193030096792460776682520763930766033021229738914552622998213256601647 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (344917390962216822342568890211520627150315480999215629517223784715234375000000 / 64091354781121865828975186946751547862892557914415434950291444245917400183 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (2299512013083397089701892107922219579002329147625183638254660649224406250000000 / 448639483467853060802826308627260835040247905400908044652040109721421801281 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (702002128781790787408738986974492732319742484896736392134275472038350507812500 / 192274064343365597486925560840254643588677673743246304850874332737752200549 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (123130082023861239088780683898767949983797937011045600411448308123879192968750 / 64091354781121865828975186946751547862892557914415434950291444245917400183 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (558356801050026733220217002783585987607199637755335407051675241864683479859375 / 769096257373462389947702243361018574354710694972985219403497330951008802196 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (4738740518377981005451923128798912920323054759546508196137900427644584633914375 / 25380176493324258868274174030913612953705452934108512240315411921383290472468 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (3975248503611820809048967715431161863192831912285808203077656905824956261580775 / 135360941297729380630795594831539269086429082315245398615015530247377549186496 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (282034350728866910130836521933338026162052216896887709874044566933513557544783 / 130347573101517181348173535763704481342487264451717791258903843941919121438848 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (121611842675494486347804876274951975256815233443361157520332642816397916607130453 / 14781414789712048364882878955604088184238055788824797528759695903013628371165363200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- Bernstein certificate for the arc `BA'` before the detour (phase `C20.ph5`): if `h0` and `h1` hold, i.e. `1003123 / 1000000 ≤ z ≤ 26303 / 25000`, then the chord bound `2 - 2 * C20.Lc14 z - ((6641931 / 10000000 : ℝ) + (1 / 3 : ℝ) * z) ^ 2 ≤ 0` holds, where `C20.Lc14` is the degree-14 Taylor polynomial of `cos`. Proved by unfolding `C20.Lc14` and `linear_combination` of the nonnegative Bernstein terms `(z - 1003123 / 1000000) ^ i * (26303 / 25000 - z) ^ (14 - i)`. -/
private theorem C20.arcA5_cert {z : ℝ} (h0 : (1003123 / 1000000 : ℝ) ≤ z) (h1 : z ≤ (26303 / 25000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((6641931 / 10000000 : ℝ) + (1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (287214593661585404963237911787461655536337842338273652442489682859016659222014075340713556181 / 1821203716253196094435868091567500616010580798453001043850524345788325862400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (325072051381130777329003992706570684832392274237178354609716680109566932598477747690545221 / 154864261586156130479240483976828283674369115514710973116541185866354240 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (161788662456260992173660231498287455620712492689407065045643285276529778531762138702266701 / 12508267281958764384861731398128438296775967022342040136336018858436304 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (38221713104443993168074159937503825086118770695040838132782813002075256107074825439833610 / 781766705122422774053858212383027393548497938896377508521001178652269 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (32990288474536323267714464095263200212139525790308594766227643268008887316650229669727700 / 260588901707474258017952737461009131182832646298792502840333726217423 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (185626648232664715359672101087329767039752639981515182768217812178078090638734500914328000 / 781766705122422774053858212383027393548497938896377508521001178652269 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (86637243066374885482917057368084739189519837258953952735739773734336668050052672056160000 / 260588901707474258017952737461009131182832646298792502840333726217423 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (214514076410177930473302214997289682431815280352895901591659474699410477719555857254400000 / 608040770650773268708556387409021306093276174697182506627445361173987 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (10604298240632090233444102904322383472116733096416984348347182367452519705535168768000000 / 37226985958210608288278962494429875883261806614113214691476246602489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (135998654772461470202274379913952816486123647403083246408474570581497644513282682880000000 / 781766705122422774053858212383027393548497938896377508521001178652269 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (20583551802033348279873677554164719281370713654515744850837634337536602890320691200000000 / 260588901707474258017952737461009131182832646298792502840333726217423 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (20176083565922480790828577922653025918321943091916950713661932016276551908786176000000000 / 781766705122422774053858212383027393548497938896377508521001178652269 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (49200209060979911694430856557702934704130282619186421299947733928809534790696960000000000 / 8599433756346650514592440336213301329033477327860152593731012965174959 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (28599168035224769862967184474428932831479075905680303270346183606663950211481600000000000 / 37264212944168818896567241456924305759145068420727327906167722849091489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (36580018069509000234385684968052084006756946455443684700806420929549100384256000000000000 / 782548471827545196827912070595410420942046436835273886029522179830921269 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- Bernstein certificate for the arc `BA'` with the exit found after the detour (phase `C20.ph6a`): if `h0` and `h1` hold, i.e. `126293 / 250000 ≤ z ≤ 256003 / 500000`, then the chord bound `2 - 2 * C20.Lc14 z - ((3367813 / 10000000 : ℝ) + (1 / 3 : ℝ) * z) ^ 2 ≤ 0` holds, where `C20.Lc14` is the degree-14 Taylor polynomial of `cos`. Proved by unfolding `C20.Lc14` and `linear_combination` of the nonnegative Bernstein terms `(z - 126293 / 250000) ^ i * (256003 / 500000 - z) ^ (14 - i)`. -/
private theorem C20.arcA6a_cert {z : ℝ} (h0 : (126293 / 250000 : ℝ) ≤ z) (h1 : z ≤ (256003 / 500000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((3367813 / 10000000 : ℝ) + (1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (13981003006256998087637555384252643565421906239386603153509947289423895264672492712816 / 1259238817770051738749614675908286342243795664518715260725 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (26361131113696995810678054328361688718322578802789043866565929347313951546517306200336 / 179891259681435962678516382272612334606256523502673608675 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (12379109400925194351599188790492137246211057833785539783010631940909825802897298225564 / 13837789206264304821424337097893256508173578730974892975 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (601383631480334106861892774332969222084370240592572900281481916010444242525388968744 / 179711548133302660018497884388224110495760762739933675 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (10773142439984407536316889016200113456470833980278120764256611264275789030671374023831 / 1257980836933118620129485190717568773470325339179535725 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (2848180677492576614657788747817985444739221988517825831693583300700240679048383678343 / 179711548133302660018497884388224110495760762739933675 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (36652420273850803444224467525143697209450802284953873165583322858779945437505050300871 / 1677307782577491493505980254290091697960433785572714300 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (66852487206882226055077987875135119444707842352530168687971053124457060749415288394241 / 2935288619510610113635465445007660471430759124752250025 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (120784003807820822138704701433285820466711123821858753307905458247624456527862407851511 / 6709231130309965974023921017160366791841735142290857200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (215693550394636571110525969759885118523602894352270419263659859203183373421795985305681 / 20127693390929897922071763051481100375525205426872571600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (54224739719196248756134193312549612504172090849691605047049029070009722760719535271393 / 11501539080531370241183864600846343071728688815355755200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (59580776490597075311294363281276868887436241668533893616758557321317182538509716180611 / 40255386781859795844143526102962200751050410853745143200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (14324696235794538381356226965353470486353019887172567349284864663610243663308892101683 / 46006156322125480964735458403385372286914755261423020800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (162721161702567324822019941288914137474303001114458505326758962475622638268051671572851 / 4186560225313418767790926714708068878109242728789494892800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (249698732967178455455295091324999247197861740111796624107560703466946592176270611416821 / 117223686308775725498145948011825928587058796406105856998400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- Bernstein certificate for the robot `0` waiting at `A'` (phase `C20.ph6b`): if `h0` and `h1` hold, i.e. `0 ≤ z ≤ 505173 / 1000000`, then the chord bound `2 - 2 * C20.Lc14 z - ((126293 / 500000 : ℝ) + (1 / 2 : ℝ) * z) ^ 2 ≤ 0` holds, where `C20.Lc14` is the degree-14 Taylor polynomial of `cos`. Proved by unfolding `C20.Lc14` and `linear_combination` of the nonnegative Bernstein terms `z ^ i * (505173 / 1000000 - z) ^ (14 - i)`. -/
private theorem C20.arcA6b_cert {z : ℝ} (h0 : (0 : ℝ) ≤ z) (h1 : z ≤ (505173 / 1000000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((126293 / 500000 : ℝ) + (1 / 2 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (63799687396000000000000000000000000000000000000000000000000000000000000000000000000 / 70495570662418515466274753044591331061683558834572514736107546343131932692561609 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (1020795250922000000000000000000000000000000000000000000000000000000000000000000000000 / 70495570662418515466274753044591331061683558834572514736107546343131932692561609 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (7273166889003250000000000000000000000000000000000000000000000000000000000000000000000 / 70495570662418515466274753044591331061683558834572514736107546343131932692561609 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (30879059308267000000000000000000000000000000000000000000000000000000000000000000000000 / 70495570662418515466274753044591331061683558834572514736107546343131932692561609 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (87730019640140818269507086750000000000000000000000000000000000000000000000000000000000 / 70495570662418515466274753044591331061683558834572514736107546343131932692561609 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (176907019785000182695070867500000000000000000000000000000000000000000000000000000000000 / 70495570662418515466274753044591331061683558834572514736107546343131932692561609 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (87104150194944114132175633036002620257325000000000000000000000000000000000000000000000 / 23498523554139505155424917681530443687227852944857504912035848781043977564187203 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (95661243386311451496838124288020962058600000000000000000000000000000000000000000000000 / 23498523554139505155424917681530443687227852944857504912035848781043977564187203 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (547951639130900741426577518734164968249170713474533759375000000000000000000000000000000 / 164489664878976536087974423770713105810594970614002534384250941467307842949310421 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (992068828395169745369322868536806583256672842541607668750000000000000000000000000000000 / 493468994636929608263923271312139317431784911842007603152752824401923528847931263 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (430435615796713413439426820983697595893197139633986726513409804897187500000000000000000 / 493468994636929608263923271312139317431784911842007603152752824401923528847931263 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (18257307242646568086562228751470993642786134513127968721948459941250000000000000000000 / 70495570662418515466274753044591331061683558834572514736107546343131932692561609 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (259419989222046367314151140090484012432965053469396837144327842163368168456058359375000 / 5428158941006225690903155984433532491749634030262083634680281068421158817327243893 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (23800491303365810826466998517110933682202106470911441108592853374236336912116718750000 / 5428158941006225690903155984433532491749634030262083634680281068421158817327243893 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (965200019316886790043260242696655819903296749197534158872623959104065039569590494104145837 / 12645439068968103369527992181336357292779947436898550035351182776993931580845547373132800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- Bernstein certificate for the detour subphase `BG` (phase `C20.ph2`): if `h0` and `h1` hold, i.e. `63473 / 100000 ≤ y ≤ 74997 / 100000`, then the rational polynomial in `y`, `C20.Us13 y` and `C20.Uc12 y` stated in the conclusion, plus the reduction error term `(1 / 10000000 : ℝ) * (5 + 5 * (74997 / 100000 : ℝ))` (at the upper endpoint `h1`), is `≤ 0`. This is the `C20.seg_reduce` form of the distance bound, with `Real.sin y` and `Real.cos y` replaced by the Taylor polynomials `C20.Us13` and `C20.Uc12`. Proved by unfolding `C20.Us13` and `C20.Uc12` and `linear_combination` of the nonnegative Bernstein terms `(y - 63473 / 100000) ^ i * (74997 / 100000 - y) ^ (14 - i)`. -/
private theorem C20.segP2_cert {y : ℝ} (h0 : (63473 / 100000 : ℝ) ≤ y) (h1 : y ≤ (74997 / 100000 : ℝ)) :
    (-2736629492067 / 1000000000000 : ℝ) + (18415342051 / 15625000000 : ℝ) * y + ((154765157947 / 100000000000 : ℝ) + (-900812155681 / 1000000000000 : ℝ) * y) * C20.Us13 y + ((2021360339053 / 1000000000000 : ℝ) + (-217104502589 / 500000000000 : ℝ) * y) * C20.Uc12 y + (1 / 10000000 : ℝ) * (5 + 5 * (74997 / 100000 : ℝ)) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (28731362319393554869222734899587475067635282246979563428352770591357535014916969378751481 / 504061237680213231791798016059597174855594772965701510214398771200000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (1647025299866890830410066244313449507508575446557329876573546322321893957428143598423768867 / 2268275569560959543063091072268187286850176478345656795964794470400000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (1576855049343028623535642921127071419533376419826873392181212993307316610077230772554225263 / 348965472240147622009706318810490351823104073591639507071506841600000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (532893020940523555307612281497270813379195505642712530738061949242251922277328962248843769 / 29080456020012301834142193234207529318592006132636625589292236800000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (570532996526533832172904948391917390716085875012595239616779303312432127288714480170778141 / 10574711280004473394233524812439101570397093139140591123378995200000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (638234770683160806294021262087292013884230090557530510762566228248852193802738643193424849 / 5287355640002236697116762406219550785198546569570295561689497600000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (245230280025665764763769036394500867656336463937233790711035170152621728321894417596486087 / 1174967920000497043803724979159900174488565904348954569264332800000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (41075702989242465468432935974492110210493505557376464927754089687152019284937864890140549 / 146870990000062130475465622394987521811070738043619321158041600000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (339538739280576414232004615336356411499121438152327879574816292805239736956119930602258927 / 1174967920000497043803724979159900174488565904348954569264332800000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (44572261691110968487412852263171508595010517401040756659626778849813995267213216511482067 / 195827986666749507300620829859983362414760984058159094877388800000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (52473015145478297122227234902216522377932854562706222542140030331237358561093863500260063 / 391655973333499014601241659719966724829521968116318189754777600000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (61416690901804834701822161466937299985329193000162105405209830402756582767536556712468507 / 1077053926667122290153414564229908493281185412319875021825638400000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (23797019444182310821100896280948537775257216099214319242580690010435546140482245426501741 / 1436071902222829720204552752306544657708247216426500029100851200000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (2112403963175725823152570784061833555566723751638781445601956648712792372002446709131173 / 718035951111414860102276376153272328854123608213250014550425600000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (49388951769844901955123581350889572645061696645689134415042033895961489217119424657353 / 205153128888975674314936107472363522529749602346642861300121600000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


/-- First Bernstein certificate for the detour subphase `GC` (phase `C20.ph3`): if `h0` and `h1` hold, i.e. `74997 / 100000 ≤ y ≤ 241997 / 250000`, then the rational polynomial in `y`, `C20.Us13 y` and `C20.Uc12 y` stated in the conclusion, plus the reduction error term `(1 / 10000000 : ℝ) * (5 + 5 * (40551 / 25000 : ℝ))` (at the global upper endpoint `40551 / 25000`), is `≤ 0`. This is the `C20.seg_reduce` form of the distance bound, with `Real.sin y` and `Real.cos y` replaced by the Taylor polynomials `C20.Us13` and `C20.Uc12`. The same conclusion is certified on the other two subintervals by `C20.segP3_cert1` and `C20.segP3_cert2`, and combined by `C20.segP3_cert`. Proved by unfolding `C20.Us13` and `C20.Uc12` and `linear_combination` of the nonnegative Bernstein terms `(y - 74997 / 100000) ^ i * (241997 / 250000 - y) ^ (14 - i)`. -/
private theorem C20.segP3_cert0 {y : ℝ} (h0 : (74997 / 100000 : ℝ) ≤ y) (h1 : y ≤ (241997 / 250000 : ℝ)) :
    (-596058703803 / 200000000000 : ℝ) + (1503480256463 / 1000000000000 : ℝ) * y + ((811019743537 / 500000000000 : ℝ) + (-1 : ℝ) * y) * C20.Us13 y + ((1695716611439 / 1000000000000 : ℝ) + (0 : ℝ) * y) * C20.Uc12 y + (1 / 10000000 : ℝ) * (5 + 5 * (40551 / 25000 : ℝ)) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (771683185869601686978700131258380360544570694084471978552807670476001591828927584375 / 24118239012077049518344069361302213642085415435912333261118817881856315949056 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (55202367159742912728830008291981499352118322327163524077972658773363362357388647161875 / 168827673084539346628408485529115495494597908051386332827831725172994211643392 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (11373367092592830280775842380850360460202784055126660474575604271026323886119997947375 / 7673985140206333937654931160414340704299904911426651492174169326045191438336 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (248126193861658150893816749083705438995865387380015438826137489140626969330127354638175 / 63310377406702254985653182073418310810474215519269874810436896939872829366272 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (9756768653736829569328519510943025976675586437050789325056301726128133459354703994275 / 1438872213788687613310299592577688882056232170892497154782656748633473394688 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (3525675632073355117104978908464379252014811388499402482120460628951122949247989218879 / 411106346796767889517228455022196823444637763112142044223616213895278112768 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (212038322166690778434738821514931625605737061868538206913038517015673978102598009242597 / 21583083206830314199654493888665333230843482563387457321739851229502100920320 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (171846429200720658033242580022179897678561375292645939208689798629840398063491035943573 / 13489427004268946374784058680415833269277176602117160826087407018438813075200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (161426060264403524863404350739364764181329042634565606055758290360666763538098801469601 / 9635305003049247410560041914582738049483697572940829161491005013170580768000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (1535694615712186252027578732887786115938692973209635319462781243619150844748115229267141 / 86717745027443226695040377231244642445353278156467462453419045118535226912000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (14631573869147847295554937103495518901898445331082825711835632177466614772252515651466099 / 1083971812843040333688004715390558030566915976955843280667738063981690336400000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (105616215592298745423539770456223493518042916041951541307543918910443888137248969696424691 / 14904612426591804588210064836620172920295094683142845109181398379748242125500000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (17016606249628092231301929186703410967582248949852618697850268354812448259378273840741243 / 6986537074964908400723467892165706056388325632723208644928780490506988496328125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (326886833134676774762930840630265379034811084619673481698103265615443691472062490171844821 / 660545323451227703341127873441121299876714423457466999156902882738842548743750000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (164161393458274204097495942531191990199953462890799907494708935090068023903559315016640493 / 3632999278981752368376203303926167149321929329016068495362965855063634018090625000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- Second Bernstein certificate for the detour subphase `GC` (phase `C20.ph3`): if `h0` and `h1` hold, i.e. `241997 / 250000 ≤ y ≤ 237201 / 200000`, then the rational polynomial in `y`, `C20.Us13 y` and `C20.Uc12 y` stated in the conclusion, plus the reduction error term `(1 / 10000000 : ℝ) * (5 + 5 * (40551 / 25000 : ℝ))` (at the global upper endpoint `40551 / 25000`), is `≤ 0`. This is the `C20.seg_reduce` form of the distance bound, with `Real.sin y` and `Real.cos y` replaced by the Taylor polynomials `C20.Us13` and `C20.Uc12`. The same conclusion is certified on the other two subintervals by `C20.segP3_cert0` and `C20.segP3_cert2`, and combined by `C20.segP3_cert`. Proved by unfolding `C20.Us13` and `C20.Uc12` and `linear_combination` of the nonnegative Bernstein terms `(y - 241997 / 250000) ^ i * (237201 / 200000 - y) ^ (14 - i)`. -/
private theorem C20.segP3_cert1 {y : ℝ} (h0 : (241997 / 250000 : ℝ) ≤ y) (h1 : y ≤ (237201 / 200000 : ℝ)) :
    (-596058703803 / 200000000000 : ℝ) + (1503480256463 / 1000000000000 : ℝ) * y + ((811019743537 / 500000000000 : ℝ) + (-1 : ℝ) * y) * C20.Us13 y + ((1695716611439 / 1000000000000 : ℝ) + (0 : ℝ) * y) * C20.Uc12 y + (1 / 10000000 : ℝ) * (5 + 5 * (40551 / 25000 : ℝ)) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (336202533802545569991671690303881195929504692000358210549163899064459312954489477154079729664 / 7439904754318161140865421943362949211758459340874392321979088979292401792249148828125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (5731612957594676998915455426024455326913892664386823947329400571114958736316968664164134377984 / 7439904754318161140865421943362949211758459340874392321979088979292401792249148828125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (62610171881977047429568931347138999441666228523837486030079102546505250169396088040648566528 / 10405461194850575022189401319388740156305537539684464785984739831178184324823984375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (217871998327726610598882052009066449840417106678015752493318743948452412045549116212232025152 / 7630671542890421682938894300885076114624060862435274176388809209530668504870921875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (12770180435381822085831404549054544020323432566877307130270028344694103913314481538918882808 / 138739482598007666962525350925183202084073833862459530479796531082375790997653125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (1184654828767892488209144546679657864865555329038760481652907571181364085180049321940985902 / 5549579303920306678501014037007328083362953354498381219191861243295031639906125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (226708652076057614154322472411452657455947479282609777836939854920709107962903985353776296 / 616619922657811853166779337445258675929217039388709024354651249255003515545125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (825622344851529580174575183348322960972348886791982150596209299540826888219021316158074279 / 1726535783441873188866982144846724292601807710288385268193023497914009843526350 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (2609831008673437534463712345107248754158084415733422086879673255994088344358473191986656733 / 5524914507013994204374342863509517736325784672922832858217675193324831499284320 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (520002333953365272764833351858053596351877307673484421723448706145463110079503389847733171 / 1473310535203731787833158096935871396353542579446088762191380051553288399809152 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (82710311012393799416377845554363261169373658616942367892630224899150688261966079493385375 / 420945867201066225095188027695963256101012165556025360626108586158082399945472 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (10252425489885073301751882006591424092900605516234479965572781488823458747588480892123049525 / 129651327097928397329317912530356682879111746991255811072841444536689379183205376 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (1074760030050776301951749608170170600662092629290327281592171472456960511144601166581070375 / 49390981751591770411168728582993022049185427425240308980130074109215001593602048 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (5992498745491479925937062554639360459512317813343649567052438791181967867159434095577324375 / 1634392487052673129969583382200860002354863234798861133524304270523114598188285952 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (5133089256907924416140912812968610113665681404594351332662513762372161727795897664134815625 / 17978317357579404429665417204209460025903495582787472468767346975754260580071145472 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- Third Bernstein certificate for the detour subphase `GC` (phase `C20.ph3`): if `h0` and `h1` hold, i.e. `237201 / 200000 ≤ y ≤ 40551 / 25000`, then the rational polynomial in `y`, `C20.Us13 y` and `C20.Uc12 y` stated in the conclusion, plus the reduction error term `(1 / 10000000 : ℝ) * (5 + 5 * (40551 / 25000 : ℝ))` (at the global upper endpoint `40551 / 25000`), is `≤ 0`. This is the `C20.seg_reduce` form of the distance bound, with `Real.sin y` and `Real.cos y` replaced by the Taylor polynomials `C20.Us13` and `C20.Uc12`. The same conclusion is certified on the other two subintervals by `C20.segP3_cert0` and `C20.segP3_cert1`, and combined by `C20.segP3_cert`. Proved by unfolding `C20.Us13` and `C20.Uc12` and `linear_combination` of the nonnegative Bernstein terms `(y - 237201 / 200000) ^ i * (40551 / 25000 - y) ^ (14 - i)`. -/
private theorem C20.segP3_cert2 {y : ℝ} (h0 : (237201 / 200000 : ℝ) ≤ y) (h1 : y ≤ (40551 / 25000 : ℝ)) :
    (-596058703803 / 200000000000 : ℝ) + (1503480256463 / 1000000000000 : ℝ) * y + ((811019743537 / 500000000000 : ℝ) + (-1 : ℝ) * y) * C20.Us13 y + ((1695716611439 / 1000000000000 : ℝ) + (0 : ℝ) * y) * C20.Uc12 y + (1 / 10000000 : ℝ) * (5 + 5 * (40551 / 25000 : ℝ)) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (1642588562210535813165092100149955236373018049470192426452004403959091752894687252523141 / 94261186954998785281234175659174130318060652044774665145749804308468956736000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (5360307434325604474101160337092106081646914236999615952432727410975899094815269523914841 / 18852237390999757056246835131834826063612130408954933029149960861693791347200000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (275730620521790111247609781939736249337236420161538940101791400279882513076831551911337 / 129479652410712617144552439092272157030303093468097067507898082841303512000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (550214885543264991622452945669001198245952009672982874522587865791217204910492257572831 / 56647347929686770000741692102869068700757603392292467034705411243070286500000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (2774370845552201447337824550171981752191055975881710534037397236160664079644008926573 / 91959980405335665585619630037125111527203901610864394536859433836153062500000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (10873115896916520116317745985019817121541240416740506119824336042796523071384282549857 / 160929965709337414774834352564968945172606827819012690439504009213267859375000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (150993607698549775031315063386853889244783274904294119750157168422059057291900606777 / 1341083047577811789790286271374741209771723565158439086995866743443898828125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (951660703623096948010796079996281612545049372997216367609673004350208753771083087008 / 6705415237889058948951431356873706048858617825792195434979333717219494140625 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (130340670120156780693650641448117443362807357756559014437223326503826876737376228096 / 957916462555579849850204479553386578408373975113170776425619102459927734375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (283891014600203733412336259163628829978789294053462347935509290317827465403620140544 / 2873749387666739549550613438660159735225121925339512329276857307379783203125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (153715361365396873687919717438594015633757342715464718335585965497016734162010820608 / 2873749387666739549550613438660159735225121925339512329276857307379783203125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (132474569980265474280894971065187108242312432500026714029313295966707563586334294016 / 6322248652866827009011349565052351417495268235746927124409086076235523046875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (177521899923758184326823609263164361690027816667667272807928058190531198812522283008 / 31611243264334135045056747825261757087476341178734635622045430381177615234375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (378888526132573489928690102411305473225250967151266111020298275065162218869721399296 / 410946162436343755585737721728402842137192435323550263086590594955308998046875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (28757611692050012192587288826900655598549033826765926724055079391326410718060740608 / 410946162436343755585737721728402842137192435323550263086590594955308998046875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- Combined Bernstein certificate for the detour subphase `GC` (phase `C20.ph3`): if `h0` and `h1` hold, i.e. `74997 / 100000 ≤ y ≤ 40551 / 25000`, then the rational polynomial in `y`, `C20.Us13 y` and `C20.Uc12 y` stated in the conclusion, plus the reduction error term `(1 / 10000000 : ℝ) * (5 + 5 * (40551 / 25000 : ℝ))` (at the global upper endpoint `40551 / 25000`), is `≤ 0`. This is the `C20.seg_reduce` form of the distance bound, with `Real.sin y` and `Real.cos y` replaced by the Taylor polynomials `C20.Us13` and `C20.Uc12`. It combines the three subinterval certificates `C20.segP3_cert0`, `C20.segP3_cert1` and `C20.segP3_cert2`, split at `241997 / 250000` and `237201 / 200000`. -/
private theorem C20.segP3_cert {y : ℝ} (h0 : (74997 / 100000 : ℝ) ≤ y) (h1 : y ≤ (40551 / 25000 : ℝ)) :
    (-596058703803 / 200000000000 : ℝ) + (1503480256463 / 1000000000000 : ℝ) * y + ((811019743537 / 500000000000 : ℝ) + (-1 : ℝ) * y) * C20.Us13 y + ((1695716611439 / 1000000000000 : ℝ) + (0 : ℝ) * y) * C20.Uc12 y + (1 / 10000000 : ℝ) * (5 + 5 * (40551 / 25000 : ℝ)) ≤ 0 := by
  rcases le_total y (241997 / 250000 : ℝ) with hy0 | hy0
  · exact C20.segP3_cert0 h0 hy0
  rcases le_total y (237201 / 200000 : ℝ) with hy1 | hy1
  · exact C20.segP3_cert1 hy0 hy1
  exact C20.segP3_cert2 hy1 h1

/-- Bernstein certificate for the detour subphase `CB` (phase `C20.ph4`): if `h0` and `h1` hold, i.e. `1622039 / 1000000 ≤ y ≤ 2599201 / 1000000`, then the rational polynomial in `y`, `C20.Us13 y` and `C20.Uc12 y` stated in the conclusion, plus the reduction error term `(1 / 10000000 : ℝ) * (5 + 5 * (2599201 / 1000000 : ℝ))` (at the upper endpoint `h1`), is `≤ 0`. This is the `C20.seg_reduce` form of the distance bound, with `Real.sin y` and `Real.cos y` replaced by the Taylor polynomials `C20.Us13` and `C20.Uc12`. Proved by unfolding `C20.Us13` and `C20.Uc12` and `linear_combination` of the nonnegative Bernstein terms `(y - 1622039 / 1000000) ^ i * (2599201 / 1000000 - y) ^ (14 - i)`. -/
private theorem C20.segP4_cert {y : ℝ} (h0 : (1622039 / 1000000 : ℝ) ≤ y) (h1 : y ≤ (2599201 / 1000000 : ℝ)) :
    (-381339688277 / 125000000000 : ℝ) + (773448597033 / 500000000000 : ℝ) * y + ((-202488925713 / 125000000000 : ℝ) + (99868802123 / 100000000000 : ℝ) * y) * C20.Us13 y + ((806327788931 / 500000000000 : ℝ) + (51207775297 / 1000000000000 : ℝ) * y) * C20.Uc12 y + (1 / 10000000 : ℝ) * (5 + 5 * (2599201 / 1000000 : ℝ)) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (391333153245458060340626415848625445225771949379603549475001311753680808624386974512762160518362512509957 / 450621898157488721041186813373405868081415848862831335456368364237232827533247507735899013120000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (2481287269969200484394671258797641586885804752120351439706595509822784695807639047972823632878733162277141 / 225310949078744360520593406686702934040707924431415667728184182118616413766623753867949506560000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (2225934802655418563654258397854039610238713648002407871043631237355387616983470560246959950777188729570419 / 34663222935191440080091293336415836006262757604833179650489874172094832887172885210453770240000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (1975678324917486632769508460503501980179966071919828966311012136722023363441989100152179308028636999991621 / 8665805733797860020022823334103959001565689401208294912622468543023708221793221302613442560000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (1732868161336518496935054849980632965371851456538966669950947435352154437276321507981851614101666202572739 / 3151202085017403643644663030583257818751159782257561786408170379281348444288444110041251840000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (1499748276118478367591738026401731636280403749676310603465449855830890237713342390847195781811454154960501 / 1575601042508701821822331515291628909375579891128780893204085189640674222144222055020625920000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (182629166159959360107945865850611453070787254427424564718851075482330757837932378317223702511277787289237 / 150057242143685887792603001456345610416721894393217227924198589489588021156592576668631040000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (152958969135444186463102046504565911419008585631045431837966246271138727191801005880589207577989067773683 / 131300086875725151818527626274302409114631657594065074433673765803389518512018504585052160000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (878295657913990716369874302185781641782175218401395080709053554295133331637708558199898287790730124814179 / 1050400695005801214548221010194419272917053260752520595469390126427116148096148036680417280000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (702476147737410355711222350560022965421442878983754048117691828782085701146208372845107888494705510549461 / 1575601042508701821822331515291628909375579891128780893204085189640674222144222055020625920000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (544241888835626148784087070151558560794496708368710044057242363307655210087748265653810567513013402469299 / 3151202085017403643644663030583257818751159782257561786408170379281348444288444110041251840000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (36746652686890284165253418804077855936114023579945504806836786369513704381865187090100459556555846301231 / 787800521254350910911165757645814454687789945564390446602042594820337111072111027510312960000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (25692544352520304364063289435879012411234777695417640469328406747970414437579867146615677081146091850729 / 3151202085017403643644663030583257818751159782257561786408170379281348444288444110041251840000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (2328234282418742130307136330755245131526694192227875781767441178758992103058860708582285735532234587273 / 2926116221801874811955758528398739403126076940667735944521872495046966412553555245038305280000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (173614536945765022763217236427900700746020307610718596191284981274715914158052109626812849299313020201 / 5852232443603749623911517056797478806252153881335471889043744990093932825107110490076610560000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-! ### Points of the plane and the baseline path -/

/-- The point `(x, y)` of the plane. -/
noncomputable def C20.pt (x y : ℝ) : DiskPoint :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

/-- Distance between `C20.pt a b` and `C20.pt c d` is the Euclidean distance `Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2)` of the coordinate differences. No hypotheses on `a`, `b`, `c` or `d`. -/
theorem C20.pt_dist (a b c d : ℝ) :
    dist (C20.pt a b) (C20.pt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  simp [C20.pt, sq_abs]

/-- If `he : 0 ≤ e` and `h` gives the squared-coordinate bound `(a - c) ^ 2 + (b - d) ^ 2 ≤ e ^ 2`, then `dist (C20.pt a b) (C20.pt c d) ≤ e`. This is `C20.pt_dist` followed by `Real.sqrt_le_iff`. -/
theorem C20.pt_dist_le {a b c d e : ℝ} (he : 0 ≤ e) (h : (a - c) ^ 2 + (b - d) ^ 2 ≤ e ^ 2) :
    dist (C20.pt a b) (C20.pt c d) ≤ e := by
  rw [C20.pt_dist, Real.sqrt_le_iff]
  exact ⟨he, h⟩

/-- If `h : x ^ 2 + y ^ 2 ≤ 1`, then `C20.pt x y` lies in `MobilityMatters.Search.unitDisk`, the closed unit ball. The hypothesis is exactly the squared-norm bound for the point. -/
theorem C20.pt_mem {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) : C20.pt x y ∈ MobilityMatters.Search.unitDisk := by
  rw [MobilityMatters.Search.unitDisk, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [C20.pt, Real.norm_eq_abs, sq_abs]
  simpa using h

/-- `C20.pt 0 0` is the origin `0` of `DiskPoint`. No hypotheses. -/
theorem C20.pt_zero : C20.pt 0 0 = 0 := by
  ext i; fin_cases i <;> simp [C20.pt]

/-- For every `p : DiskPoint`, `C20.pt (p 0) (p 1) = p`: `C20.pt` reconstructs a point from its coordinates at indices `0` and `1`. No hypotheses on `p`. -/
private theorem C20.pt_eta (p : DiskPoint) : C20.pt (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp [C20.pt]

/-- If `hp : MobilityMatters.Search.DiskExit p`, then `p 0 ^ 2 + p 1 ^ 2 = 1`: an exit point lies on the unit sphere, so its squared coordinates sum to `1`. -/
theorem C20.sphere_sq {p : DiskPoint} (hp : MobilityMatters.Search.DiskExit p) : p 0 ^ 2 + p 1 ^ 2 = 1 := by
  have h : ‖p‖ = 1 := by simpa [MobilityMatters.Search.DiskExit, Metric.mem_sphere, dist_zero_right] using hp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 by positivity)
  rw [h] at h2
  linarith

/-- `C20.chi`, the source's arc length `χ₀ = 2631865 / 1000000` explored before the detour, is positive. -/
private theorem C20.chi_pos : 0 < C20.chi := by norm_num [C20.chi]
/-- `C20.lam`, the source's detour length `λ₀ = 5762 / 100000` of detour subphase 1, is positive. -/
private theorem C20.lam_pos : 0 < C20.lam := by norm_num [C20.lam]
/-- `C20.Gx`, the `x`-coordinate of `G = B + λ(-cos φ, sin φ)`, is positive. Proved from the rational enclosure `C20.Gx_b`. -/
private theorem C20.Gx_pos : 0 < C20.Gx := by have := C20.Gx_b; linarith
/-- `C20.l3 = Real.sqrt (C20.sc ^ 2 + (C20.lam * C20.sp) ^ 2)`, the length `|CB|`, is positive. Proved from the rational enclosure `C20.l3_b`. -/
private theorem C20.l3_pos : 0 < C20.l3 := by have := C20.l3_b; linarith
/-- `C20.chi`, the source's arc length `χ₀ = 2631865 / 1000000` explored before the detour, is strictly less than `Real.pi`. No hypotheses; proved from the rational enclosure `C20.pi_b`. -/
private theorem C20.chi_lt_pi : C20.chi < Real.pi := by
  have := C20.pi_b; rw [C20.chi]; linarith

/-- `C20.l3 ^ 2 = C20.sc ^ 2 + (C20.lam * C20.sp) ^ 2`: squaring `C20.l3 = Real.sqrt (C20.sc ^ 2 + (C20.lam * C20.sp) ^ 2)`, the length `|CB|` (Lemma 2.6 (b)), where `C20.sc = Real.sin C20.chi` and `C20.sp = Real.sin C20.phi`. No hypotheses; `Real.sq_sqrt` applied to the nonnegative radicand. -/
private theorem C20.l3_sq : C20.l3 ^ 2 = C20.sc ^ 2 + (C20.lam * C20.sp) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `C20.l3 * C20.e1 = C20.sc`: by `C20.e1 = C20.sc / C20.l3`, the `x`-component of the unit vector from `C` to `B`, so multiplying by `C20.l3` recovers `C20.sc`. No hypotheses; proved by unfolding `C20.e1` and `field_simp` with `C20.l3_pos.ne'`. -/
private theorem C20.l3_e1 : C20.l3 * C20.e1 = C20.sc := by
  rw [C20.e1]; field_simp [C20.l3_pos.ne']

/-- `C20.l3 * C20.e2 = C20.lam * C20.sp`: by `C20.e2 = C20.lam * C20.sp / C20.l3`, the `y`-component magnitude of the unit vector from `C` to `B`, so multiplying by `C20.l3` recovers `C20.lam * C20.sp`. No hypotheses; proved by unfolding `C20.e2` and `field_simp` with `C20.l3_pos.ne'`. -/
private theorem C20.l3_e2 : C20.l3 * C20.e2 = C20.lam * C20.sp := by
  rw [C20.e2]; field_simp [C20.l3_pos.ne']

/-- `C20.e1 ^ 2 + C20.e2 ^ 2 = 1`: the vector `(C20.e1, -C20.e2)`, from `C` to `B`, is a unit vector. No hypotheses; proved from `C20.l3_sq`, `C20.l3_e1` and `C20.l3_e2` by cancelling the positive factor `C20.l3 ^ 2`. -/
private theorem C20.e_sq : C20.e1 ^ 2 + C20.e2 ^ 2 = 1 := by
  have h := C20.l3_sq
  have hp := C20.l3_pos
  have h1 := C20.l3_e1
  have h2 := C20.l3_e2
  have : C20.l3 ^ 2 * (C20.e1 ^ 2 + C20.e2 ^ 2) = C20.l3 ^ 2 * 1 := by
    calc C20.l3 ^ 2 * (C20.e1 ^ 2 + C20.e2 ^ 2) = (C20.l3 * C20.e1) ^ 2 + (C20.l3 * C20.e2) ^ 2 := by
          ring
      _ = C20.l3 ^ 2 * 1 := by rw [h1, h2, h, mul_one]
  exact mul_left_cancel₀ (by positivity) this

/-- The baseline of the robot exploring clockwise (Algorithm `C(χ, φ, λ)`), with the
centre `O = (0, 0)`, the deployment point `A = (0, 1)` and the diameter `AA'` on the
`y`-axis: deployment `OA`, arc `AB` of length `χ`, detour subphase 1 `BG`, subphase 2 `GC`
(perpendicular to `AA'`), subphase 3 `CB`, then the arc `BA'`, after which the robot waits at
`A'`.  The other robot follows the reflection in `AA'`. -/
noncomputable def C20.path (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (0, t)
  else if t ≤ 1 + C20.chi then (Real.sin (t - 1), Real.cos (t - 1))
  else if t ≤ 1 + C20.chi + C20.lam then
    (C20.sc - (t - (1 + C20.chi)) * C20.cp, C20.cc + (t - (1 + C20.chi)) * C20.sp)
  else if t ≤ 1 + C20.chi + C20.lam + C20.Gx then
    (C20.Gx - (t - (1 + C20.chi + C20.lam)), C20.Gy)
  else if t ≤ 1 + C20.chi + C20.tau then
    ((t - (1 + C20.chi + C20.lam + C20.Gx)) * C20.e1,
      C20.Gy - (t - (1 + C20.chi + C20.lam + C20.Gx)) * C20.e2)
  else (Real.sin (min (t - 1 - C20.tau) Real.pi), Real.cos (min (t - 1 - C20.tau) Real.pi))

/-- On the deployment interval, `h : t ≤ 1` gives `C20.path t = (0, t)`: the robot moves straight from the centre `O = (0, 0)` to `A = (0, 1)` along the `y`-axis. -/
private theorem C20.path_1 {t : ℝ} (h : t ≤ 1) : C20.path t = (0, t) := by
  simp [C20.path, h]

/-- On the arc `AB`, `h1 : 1 ≤ t` and `h2 : t ≤ 1 + C20.chi` give `C20.path t = (Real.sin (t - 1), Real.cos (t - 1))`: the robot travels the unit circle from `A = (0, 1)` through angle `t - 1`, for arc length `C20.chi`. -/
private theorem C20.path_2 {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 1 + C20.chi) :
    C20.path t = (Real.sin (t - 1), Real.cos (t - 1)) := by
  rcases h1.eq_or_lt with h | h
  · subst h; simp [C20.path]
  · simp [C20.path, not_le.2 h, h2]

/-- On detour subphase 1 `BG`, `h1 : 1 + C20.chi ≤ t` and `h2 : t ≤ 1 + C20.chi + C20.lam` give `C20.path t = (C20.sc - (t - (1 + C20.chi)) * C20.cp, C20.cc + (t - (1 + C20.chi)) * C20.sp)`: starting from `B = (C20.sc, C20.cc)` the robot moves in direction `(-C20.cp, C20.sp)` for the elapsed time `t - (1 + C20.chi)`, up to the detour length `C20.lam`. -/
private theorem C20.path_3 {t : ℝ} (h1 : 1 + C20.chi ≤ t) (h2 : t ≤ 1 + C20.chi + C20.lam) :
    C20.path t = (C20.sc - (t - (1 + C20.chi)) * C20.cp,
      C20.cc + (t - (1 + C20.chi)) * C20.sp) := by
  have hc := C20.chi_pos
  rcases h1.eq_or_lt with h | h
  · subst h
    simp [C20.path, not_le.2 (show (1:ℝ) < 1 + C20.chi by linarith), C20.sc, C20.cc]
  · simp [C20.path, not_le.2 (show (1:ℝ) < t by linarith), not_le.2 h, h2]

/-- On detour subphase 2 `GC`, `h1 : 1 + C20.chi + C20.lam ≤ t` and `h2 : t ≤ 1 + C20.chi + C20.lam + C20.Gx` give `C20.path t = (C20.Gx - (t - (1 + C20.chi + C20.lam)), C20.Gy)`: starting from `G = (C20.Gx, C20.Gy)` the robot moves horizontally in direction `(-1, 0)` for the elapsed time `t - (1 + C20.chi + C20.lam)`, up to `C20.Gx`, reaching `C = (0, C20.Gy)` on the diameter `AA'`. -/
private theorem C20.path_4 {t : ℝ} (h1 : 1 + C20.chi + C20.lam ≤ t)
    (h2 : t ≤ 1 + C20.chi + C20.lam + C20.Gx) :
    C20.path t = (C20.Gx - (t - (1 + C20.chi + C20.lam)), C20.Gy) := by
  have hc := C20.chi_pos; have hl := C20.lam_pos
  rcases h1.eq_or_lt with h | h
  · subst h
    simp only [C20.path, (show ¬ (1 + C20.chi + C20.lam ≤ 1) by intro h; linarith),
      (show ¬ (1 + C20.chi + C20.lam ≤ 1 + C20.chi) by intro h; linarith), le_refl, ↓reduceIte, Prod.mk.injEq, C20.Gx, C20.Gy]
    constructor <;> ring
  · simp [C20.path, not_le.2 (show (1:ℝ) < t by linarith),
      not_le.2 (show 1 + C20.chi < t by linarith), not_le.2 h, h2]

/-- On detour subphase 3 `CB`, `h1 : 1 + C20.chi + C20.lam + C20.Gx ≤ t` and `h2 : t ≤ 1 + C20.chi + C20.tau` give `C20.path t = ((t - (1 + C20.chi + C20.lam + C20.Gx)) * C20.e1, C20.Gy - (t - (1 + C20.chi + C20.lam + C20.Gx)) * C20.e2)`: starting from `C = (0, C20.Gy)` the robot moves in the unit direction `(C20.e1, -C20.e2)` for the elapsed time `t - (1 + C20.chi + C20.lam + C20.Gx)`, up to `C20.l3`, reaching `B`. -/
private theorem C20.path_5 {t : ℝ} (h1 : 1 + C20.chi + C20.lam + C20.Gx ≤ t)
    (h2 : t ≤ 1 + C20.chi + C20.tau) :
    C20.path t = ((t - (1 + C20.chi + C20.lam + C20.Gx)) * C20.e1,
      C20.Gy - (t - (1 + C20.chi + C20.lam + C20.Gx)) * C20.e2) := by
  have hc := C20.chi_pos; have hl := C20.lam_pos; have hg := C20.Gx_pos
  rcases h1.eq_or_lt with h | h
  · subst h
    simp only [C20.path, (show ¬ (1 + C20.chi + C20.lam + C20.Gx ≤ 1) by intro h; linarith),
      (show ¬ (1 + C20.chi + C20.lam + C20.Gx ≤ 1 + C20.chi) by intro h; linarith),
      (show ¬ (1 + C20.chi + C20.lam + C20.Gx ≤ 1 + C20.chi + C20.lam) by
        intro h; linarith), le_refl, ↓reduceIte, Prod.mk.injEq]
    constructor <;> ring
  · simp [C20.path, not_le.2 (show (1:ℝ) < t by linarith),
      not_le.2 (show 1 + C20.chi < t by linarith),
      not_le.2 (show 1 + C20.chi + C20.lam < t by linarith), not_le.2 h, h2]

/-- On the final arc `BA'`, `h1 : 1 + C20.chi + C20.tau ≤ t` (no upper bound on `t`) gives `C20.path t = (Real.sin (min (t - 1 - C20.tau) Real.pi), Real.cos (min (t - 1 - C20.tau) Real.pi))`: the robot travels the unit circle from `B` through angle `t - 1 - C20.tau`, capped at `Real.pi` so that it stops at `A' = (0, -1)` and waits there. -/
private theorem C20.path_6 {t : ℝ} (h1 : 1 + C20.chi + C20.tau ≤ t) :
    C20.path t = (Real.sin (min (t - 1 - C20.tau) Real.pi),
      Real.cos (min (t - 1 - C20.tau) Real.pi)) := by
  have hc := C20.chi_pos; have hl := C20.lam_pos; have hg := C20.Gx_pos; have h3 := C20.l3_pos
  have htau : C20.tau = C20.lam + C20.Gx + C20.l3 := rfl
  rcases h1.eq_or_lt with h | h
  · subst h
    have hmin : min (1 + C20.chi + C20.tau - 1 - C20.tau) Real.pi = C20.chi := by
      rw [show 1 + C20.chi + C20.tau - 1 - C20.tau = C20.chi by ring]
      exact min_eq_left C20.chi_lt_pi.le
    rw [hmin]
    simp only [C20.path, (show ¬ (1 + C20.chi + C20.tau ≤ 1) by intro h; linarith),
      (show ¬ (1 + C20.chi + C20.tau ≤ 1 + C20.chi) by intro h; linarith),
      (show ¬ (1 + C20.chi + C20.tau ≤ 1 + C20.chi + C20.lam) by intro h; linarith),
      (show ¬ (1 + C20.chi + C20.tau ≤ 1 + C20.chi + C20.lam + C20.Gx) by
        intro h; linarith), le_refl, ↓reduceIte, Prod.mk.injEq]
    have e : 1 + C20.chi + C20.tau - (1 + C20.chi + C20.lam + C20.Gx) = C20.l3 := by
      rw [htau]; ring
    rw [e, C20.l3_e1, mul_comm C20.l3 C20.e2] at *
    rw [← C20.l3_e2.symm.trans (mul_comm _ _)]
    refine ⟨rfl, ?_⟩
    simp only [C20.Gy, C20.cc]; ring
  · simp [C20.path, not_le.2 (show (1:ℝ) < t by linarith),
      not_le.2 (show 1 + C20.chi < t by linarith),
      not_le.2 (show 1 + C20.chi + C20.lam < t by linarith),
      not_le.2 (show 1 + C20.chi + C20.lam + C20.Gx < t by linarith), not_le.2 h]

/-- The point of the clockwise baseline at time `t`. -/
noncomputable def C20.Q (t : ℝ) : DiskPoint := C20.pt (C20.path t).1 (C20.path t).2

/-- Unit speed of a path `Q` on `[a, b]`. -/
def PathLip (Q : ℝ → DiskPoint) (a b : ℝ) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → t ≤ b → dist (Q s) (Q t) ≤ t - s

/-- Unit speed of a path `Q` on `[a, ∞)`. -/
def PathLipI (Q : ℝ → DiskPoint) (a : ℝ) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → dist (Q s) (Q t) ≤ t - s

/-- Gluing two unit-speed intervals: if `h1 : PathLip Q a b` and `h2 : PathLip Q b c`, i.e. `Q` moves at speed at most `1` on `[a, b]` and on `[b, c]`, then `PathLip Q a c`, i.e. `Q` moves at speed at most `1` on `[a, c]`. Proved by splitting a pair `s ≤ t` at the joint `b` and applying the triangle inequality. -/
theorem PathLip.glue {Q : ℝ → DiskPoint} {a b c : ℝ} (h1 : PathLip Q a b) (h2 : PathLip Q b c) :
    PathLip Q a c := by
  intro s t hs hst ht
  by_cases htb : t ≤ b
  · exact h1 s t hs hst htb
  by_cases hsb : b ≤ s
  · exact h2 s t hsb hst ht
  rw [not_le] at htb hsb
  calc dist (Q s) (Q t) ≤ dist (Q s) (Q b) + dist (Q b) (Q t) := dist_triangle _ _ _
    _ ≤ (b - s) + (t - b) := add_le_add (h1 s b hs hsb.le le_rfl) (h2 b t le_rfl htb.le ht)
    _ = t - s := by ring

/-- Gluing a finite unit-speed interval to a ray: if `h1 : PathLip Q a b` and `h2 : PathLipI Q b`, i.e. `Q` moves at speed at most `1` on `[a, b]` and on `[b, ∞)`, then `PathLipI Q a`, i.e. `Q` moves at speed at most `1` on `[a, ∞)`. Proved by splitting a pair `s ≤ t` at the joint `b` and applying the triangle inequality. -/
theorem PathLip.glueI {Q : ℝ → DiskPoint} {a b : ℝ} (h1 : PathLip Q a b) (h2 : PathLipI Q b) :
    PathLipI Q a := by
  intro s t hs hst
  by_cases htb : t ≤ b
  · exact h1 s t hs hst htb
  by_cases hsb : b ≤ s
  · exact h2 s t hsb hst
  rw [not_le] at htb hsb
  calc dist (Q s) (Q t) ≤ dist (Q s) (Q b) + dist (Q b) (Q t) := dist_triangle _ _ _
    _ ≤ (b - s) + (t - b) := add_le_add (h1 s b hs hsb.le le_rfl) (h2 b t le_rfl htb.le)
    _ = t - s := by ring

/-- A chord is at most its arc. -/
theorem C20.arc_sq (a b : ℝ) :
    (Real.sin a - Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2 ≤ (a - b) ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  have h3 := Real.cos_sub a b
  have h4 : 1 - (a - b) ^ 2 / 2 ≤ Real.cos (a - b) := Real.one_sub_sq_div_two_le_cos
  nlinarith

/-- Unit speed of `C20.Q` on the deployment interval `[0, 1]`: for `s ≤ t` in `[0, 1]`, `dist (C20.Q s) (C20.Q t) ≤ t - s`, where `C20.Q` follows `C20.path_1`, moving straight from `O = (0, 0)` to `A = (0, 1)` along the `y`-axis. -/
private theorem C20.lip_1 : PathLip C20.Q 0 1 := by
  intro s t _ hst ht
  rw [C20.Q, C20.Q, C20.path_1 (hst.trans ht), C20.path_1 ht]
  exact C20.pt_dist_le (by linarith) (by ring_nf; nlinarith)

/-- Unit speed of `C20.Q` on the arc `AB`, on `[1, 1 + C20.chi]`: for `s ≤ t` in that interval, `dist (C20.Q s) (C20.Q t) ≤ t - s`, where `C20.Q` follows `C20.path_2`, travelling the unit circle through angle `t - 1`, so the chord bound `C20.arc_sq` applies. -/
private theorem C20.lip_2 : PathLip C20.Q 1 (1 + C20.chi) := by
  intro s t hs hst ht
  rw [C20.Q, C20.Q, C20.path_2 hs (hst.trans ht), C20.path_2 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  have := C20.arc_sq (s - 1) (t - 1)
  have e : (s - 1 - (t - 1)) ^ 2 = (t - s) ^ 2 := by ring
  linarith

/-- Unit speed of `C20.Q` on detour subphase 1 `BG`, on `[1 + C20.chi, 1 + C20.chi + C20.lam]`: for `s ≤ t` in that interval, `dist (C20.Q s) (C20.Q t) ≤ t - s`, where `C20.Q` follows `C20.path_3`, moving in the direction `(-C20.cp, C20.sp)` from `B`, a unit direction since `C20.sp = Real.sin C20.phi` and `C20.cp = Real.cos C20.phi`, so `C20.sp ^ 2 + C20.cp ^ 2 = 1`. -/
private theorem C20.lip_3 : PathLip C20.Q (1 + C20.chi) (1 + C20.chi + C20.lam) := by
  intro s t hs hst ht
  rw [C20.Q, C20.Q, C20.path_3 hs (hst.trans ht), C20.path_3 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  have h := Real.sin_sq_add_cos_sq C20.phi
  simp only [C20.sp, C20.cp] at *
  linear_combination (t - s) ^ 2 * h

/-- Unit speed of `C20.Q` on detour subphase 2 `GC`, on `[1 + C20.chi + C20.lam, 1 + C20.chi + C20.lam + C20.Gx]`: for `s ≤ t` in that interval, `dist (C20.Q s) (C20.Q t) ≤ t - s`, where `C20.Q` follows `C20.path_4`, moving horizontally in direction `(-1, 0)` from `G` towards `C` on the diameter `AA'`. -/
private theorem C20.lip_4 : PathLip C20.Q (1 + C20.chi + C20.lam) (1 + C20.chi + C20.lam + C20.Gx) := by
  intro s t hs hst ht
  rw [C20.Q, C20.Q, C20.path_4 hs (hst.trans ht), C20.path_4 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  ring_nf; exact le_rfl

/-- Unit speed of `C20.Q` on detour subphase 3 `CB`, on `[1 + C20.chi + C20.lam + C20.Gx, 1 + C20.chi + C20.tau]`: for `s ≤ t` in that interval, `dist (C20.Q s) (C20.Q t) ≤ t - s`, where `C20.Q` follows `C20.path_5`, moving in the unit direction `(C20.e1, -C20.e2)` from `C` back towards `B` (the unit-speed fact used is `C20.e_sq`). -/
private theorem C20.lip_5 : PathLip C20.Q (1 + C20.chi + C20.lam + C20.Gx) (1 + C20.chi + C20.tau) := by
  intro s t hs hst ht
  rw [C20.Q, C20.Q, C20.path_5 hs (hst.trans ht), C20.path_5 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  linear_combination (t - s) ^ 2 * C20.e_sq

/-- The truncated displacement `min (· - c) d` is `1`-Lipschitz: under the hypothesis `hst : s ≤ t`, `|min (s - c) d - min (t - c) d| ≤ t - s`, for any centre `c` and cap `d`. Used for the final arc, where the angle is `min (t - 1 - C20.tau) Real.pi`. -/
theorem C20.min_lip {s t c d : ℝ} (hst : s ≤ t) :
    |min (s - c) d - min (t - c) d| ≤ t - s := by
  rw [abs_le]
  constructor
  · rcases le_total (s - c) d with h1 | h1 <;> rcases le_total (t - c) d with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;> linarith
  · rcases le_total (s - c) d with h1 | h1 <;> rcases le_total (t - c) d with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;> linarith

/-- Unit speed of `C20.Q` on the final arc `BA'` and beyond, on `[1 + C20.chi + C20.tau, ∞)`: for `s ≤ t` with `1 + C20.chi + C20.tau ≤ s`, `dist (C20.Q s) (C20.Q t) ≤ t - s`, where `C20.Q` follows `C20.path_6`, travelling the unit circle with angle capped at `Real.pi` so the robot stops at `A' = (0, -1)`; the chord bound `C20.arc_sq` and the truncation bound `C20.min_lip` combine. -/
private theorem C20.lip_6 : PathLipI C20.Q (1 + C20.chi + C20.tau) := by
  intro s t hs hst
  rw [C20.Q, C20.Q, C20.path_6 hs, C20.path_6 (hs.trans hst)]
  refine C20.pt_dist_le (by linarith) ?_
  have h1 := C20.arc_sq (min (s - 1 - C20.tau) Real.pi) (min (t - 1 - C20.tau) Real.pi)
  have h2 := C20.min_lip (c := 1 + C20.tau) (d := Real.pi) hst
  have e1 : s - 1 - C20.tau = s - (1 + C20.tau) := by ring
  have e2 : t - 1 - C20.tau = t - (1 + C20.tau) := by ring
  rw [e1, e2] at h1
  have h3 : (min (s - (1 + C20.tau)) Real.pi - min (t - (1 + C20.tau)) Real.pi) ^ 2 ≤ (t - s) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [e1, e2]
  linarith

/-- Unit speed of `C20.Q` on the whole ray `[0, ∞)`: for `s ≤ t` with `0 ≤ s`, `dist (C20.Q s) (C20.Q t) ≤ t - s`. This glues the five finite pieces `C20.lip_1` through `C20.lip_5` with `PathLip.glue` and then attaches the final-arc ray `C20.lip_6` with `PathLip.glueI`. -/
private theorem C20.lipI_0 : PathLipI C20.Q 0 :=
  C20.lip_1.glue (C20.lip_2.glue (C20.lip_3.glue (C20.lip_4.glue C20.lip_5))) |>.glueI C20.lip_6

/-- The two baselines: robot `0` explores clockwise, robot `1` is its reflection in `AA'`. -/
noncomputable def C20.base (i : Fin 2) (t : ℝ) : DiskPoint :=
  C20.pt ((if i = 0 then 1 else -1) * (C20.path t).1) (C20.path t).2

/-- The sign factor in `C20.base` is a square root of unity: for `i : Fin 2`, the factor `if i = 0 then (1:ℝ) else -1` (clockwise for robot `0`, mirrored for robot `1`) squared equals `1`. This is what makes the reflection in `AA'` preserve distances, as used by `mirror_dist`. -/
theorem C20.sgn_sq (i : Fin 2) : ((if i = 0 then (1:ℝ) else -1)) ^ 2 = 1 := by
  split_ifs <;> norm_num

/-- Mirroring a path in the vertical axis preserves the distances along it. -/
theorem mirror_dist (P : ℝ → ℝ × ℝ) (i : Fin 2) (s t : ℝ) :
    dist (C20.pt ((if i = 0 then 1 else -1) * (P s).1) (P s).2)
        (C20.pt ((if i = 0 then 1 else -1) * (P t).1) (P t).2) =
      dist (C20.pt (P s).1 (P s).2) (C20.pt (P t).1 (P t).2) := by
  rw [C20.pt_dist, C20.pt_dist]
  congr 1
  have := C20.sgn_sq i
  linear_combination ((P s).1 - (P t).1) ^ 2 * this

/-- Robot `i`'s baseline `C20.base i` has speed at most `1`: `MobilityMatters.Search.SpeedBounded 1 (C20.base i)` means `dist (C20.base i s) (C20.base i t) ≤ 1 * (t - s)` for `0 ≤ s ≤ t`. It follows from `C20.lipI_0` because mirroring in the vertical axis preserves distances along the path (`mirror_dist`). -/
private theorem C20.base_speed (i : Fin 2) : MobilityMatters.Search.SpeedBounded 1 (C20.base i) := by
  intro s t hs hst
  rw [show dist (C20.base i s) (C20.base i t) = dist (C20.Q s) (C20.Q t) from
    mirror_dist C20.path i s t, one_mul]
  exact C20.lipI_0 s t hs hst

/-- Both baselines start at the centre: for every `i : Fin 2`, `C20.base i 0 = 0` (the zero point of `DiskPoint`), since `C20.path 0 = (0, 0)` by `C20.path_1` and `C20.pt` sends `(0, 0)` to `0`. -/
private theorem C20.base_start (i : Fin 2) : C20.base i 0 = 0 := by
  rw [C20.base, C20.path_1 (by norm_num)]
  simp [C20.pt_zero]

private theorem C20.path_norm {t : ℝ} (ht : 0 ≤ t) : (C20.path t).1 ^ 2 + (C20.path t).2 ^ 2 ≤ 1 := by
  have hc := C20.chi_pos; have hl := C20.lam_pos; have hg := C20.Gx_pos; have h3 := C20.l3_pos
  have htau : C20.tau = C20.lam + C20.Gx + C20.l3 := rfl
  have hk := C20.k_b
  have hks : C20.k = C20.sc * C20.cp - C20.cc * C20.sp := Real.sin_sub _ _
  have hχ := Real.sin_sq_add_cos_sq C20.chi
  have hφ := Real.sin_sq_add_cos_sq C20.phi
  rcases le_total t 1 with h1 | h1
  · rw [C20.path_1 h1]; simp only; nlinarith
  rcases le_total t (1 + C20.chi) with h2 | h2
  · rw [C20.path_2 h1 h2]; simp only; nlinarith [Real.sin_sq_add_cos_sq (t - 1)]
  rcases le_total t (1 + C20.chi + C20.lam) with h3' | h3'
  · rw [C20.path_3 h2 h3']; simp only
    simp only [C20.sc, C20.cc, C20.sp, C20.cp] at *
    have hu0 : 0 ≤ t - (1 + C20.chi) := by linarith
    have hu1 : t - (1 + C20.chi) ≤ C20.lam := by linarith
    simp only [C20.lam] at hu1 hk
    nlinarith [mul_nonneg hu0 (sub_nonneg.2 hu1)]
  rcases le_total t (1 + C20.chi + C20.lam + C20.Gx) with h4 | h4
  · rw [C20.path_4 h3' h4]; simp only
    have hv0 : 0 ≤ t - (1 + C20.chi + C20.lam) := by linarith
    have hv1 : t - (1 + C20.chi + C20.lam) ≤ C20.Gx := by linarith
    have hG : C20.Gx ^ 2 + C20.Gy ^ 2 ≤ 1 := by
      simp only [C20.Gx, C20.Gy, C20.sc, C20.cc, C20.sp, C20.cp] at *
      simp only [C20.lam] at *
      nlinarith
    nlinarith [mul_nonneg hv0 (sub_nonneg.2 hv1)]
  rcases le_total t (1 + C20.chi + C20.tau) with h5 | h5
  · rw [C20.path_5 h4 h5]; simp only
    set ρ := (t - (1 + C20.chi + C20.lam + C20.Gx)) / C20.l3 with hρ
    have hw : t - (1 + C20.chi + C20.lam + C20.Gx) = ρ * C20.l3 := by
      rw [hρ]; field_simp
    have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) h3.le
    have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one h3]; linarith
    rw [hw]
    have e1 := C20.l3_e1; have e2 := C20.l3_e2
    have hq : (ρ * C20.l3 * C20.e1) ^ 2 + (C20.Gy - ρ * C20.l3 * C20.e2) ^ 2 =
        ρ ^ 2 * (C20.sc ^ 2 + (C20.lam * C20.sp) ^ 2) - 2 * ρ * C20.Gy * (C20.lam * C20.sp) +
          C20.Gy ^ 2 := by
      rw [mul_assoc, mul_assoc, e1, e2]; ring
    rw [hq]
    have hB : C20.sc ^ 2 + (C20.Gy - C20.lam * C20.sp) ^ 2 = 1 := by
      simp only [C20.Gy, C20.sc, C20.cc]; nlinarith
    have hG2 : C20.Gy ^ 2 ≤ 1 := by have := C20.Gy_b; nlinarith
    nlinarith [mul_nonneg hρ0 (sub_nonneg.2 hρ1), sq_nonneg (C20.lam * C20.sp)]
  · rw [C20.path_6 h5]; simp only; nlinarith [Real.sin_sq_add_cos_sq (min (t - 1 - C20.tau) Real.pi)]

private theorem C20.base_inside (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
    C20.base i t ∈ MobilityMatters.Search.unitDisk := by
  apply C20.pt_mem
  have := C20.sgn_sq i
  have h := C20.path_norm ht
  calc ((if i = 0 then (1:ℝ) else -1) * (C20.path t).1) ^ 2 + (C20.path t).2 ^ 2
      = ((if i = 0 then (1:ℝ) else -1)) ^ 2 * (C20.path t).1 ^ 2 + (C20.path t).2 ^ 2 := by ring
    _ ≤ 1 := by rw [this, one_mul]; exact h

/-! ### The pickup inequality, phase by phase

`y ∈ [0, π]` is the arc distance from `A` of the exit, found by robot `1` at `(-sin y, cos y)`
(by symmetry robot `0` finds `(sin y, cos y)`), at time `s = 1 + y` if `y ≤ χ` and
`s = 1 + y + τ` after the detour.  At `m = (T + s)/2` robot `0` is in one of the phases of
Lemma 2.7: on the arc `AB`, on `BG`, `GC`, `CB` or on the arc `BA'` (or waiting at `A'`).
In each phase the claim `dist² ≤ ((T - s)/2)²` is reduced to a rational polynomial
inequality (Taylor bounds for `sin`, `cos`, enclosed constants) certified by an exact
Bernstein decomposition above. -/

theorem C20.mul_le_of_abs {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : a * b ≤ A * B := by
  calc a * b ≤ |a * b| := le_abs_self _
    _ = |a| * |b| := abs_mul a b
    _ ≤ A * B := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem C20.mul_mem {x y xl xh yl yh : ℝ} (hx : xl ≤ x ∧ x ≤ xh) (hy : yl ≤ y ∧ y ≤ yh)
    (h0 : 0 ≤ xl) (h1 : 0 ≤ yl) : xl * yl ≤ x * y ∧ x * y ≤ xh * yh :=
  ⟨mul_le_mul hx.1 hy.1 h1 (h0.trans hx.1),
    mul_le_mul hx.2 hy.2 (h1.trans hy.1) (h0.trans (hx.1.trans hx.2))⟩

/-- Replacing `sin y`, `cos y` by upper bounds (where their coefficients are non-negative) and
the real coefficients by rationals within `ε`. -/
theorem C20.seg_reduce {y h S C U V c0 c1 d0 d1 e0 e1 a0 a1 b0 b1 g0 g1 ε : ℝ}
    (hy0 : 0 ≤ y) (hyh : y ≤ h) (hS : S ≤ U) (hC : C ≤ V) (hd : 0 ≤ d0 + d1 * y)
    (he : 0 ≤ e0 + e1 * y) (hU : |U| ≤ 2) (hV : |V| ≤ 2)
    (h0 : |c0 - a0| ≤ ε) (h1 : |c1 - a1| ≤ ε) (h2 : |d0 - b0| ≤ ε) (h3 : |d1 - b1| ≤ ε)
    (h4 : |e0 - g0| ≤ ε) (h5 : |e1 - g1| ≤ ε) :
    c0 + c1 * y + (d0 + d1 * y) * S + (e0 + e1 * y) * C ≤
      a0 + a1 * y + (b0 + b1 * y) * U + (g0 + g1 * y) * V + ε * (5 + 5 * h) := by
  have hy : |y| ≤ h := by rw [abs_of_nonneg hy0]; exact hyh
  have s1 : (d0 + d1 * y) * S ≤ (d0 + d1 * y) * U := mul_le_mul_of_nonneg_left hS hd
  have s2 : (e0 + e1 * y) * C ≤ (e0 + e1 * y) * V := mul_le_mul_of_nonneg_left hC he
  have t0 : c0 - a0 ≤ ε := (abs_le.1 h0).2
  have t1 := C20.mul_le_of_abs h1 hy
  have t2 := C20.mul_le_of_abs h2 hU
  have t3 := C20.mul_le_of_abs h3 (show |y * U| ≤ h * 2 by
    rw [abs_mul]; exact mul_le_mul hy hU (abs_nonneg _) ((abs_nonneg _).trans hy))
  have t4 := C20.mul_le_of_abs h4 hV
  have t5 := C20.mul_le_of_abs h5 (show |y * V| ≤ h * 2 by
    rw [abs_mul]; exact mul_le_mul hy hV (abs_nonneg _) ((abs_nonneg _).trans hy))
  linear_combination s1 + s2 + t0 + t1 + t2 + t3 + t4 + t5

theorem C20.Us13_abs {y : ℝ} (h0 : 0 ≤ y) (h3 : y ≤ 3) : |C20.Us13 y| ≤ 2 := by
  have hu := C20.sin_le13 h0
  have hl := C20.sin_ge15 h0
  have h1 := Real.sin_le_one y
  have h2 := Real.neg_one_le_sin y
  have hp : y ^ 15 ≤ 3 ^ 15 := pow_le_pow_left₀ h0 h3 15
  rw [abs_le]; unfold C20.Us13; constructor <;> linarith

theorem C20.Uc12_abs {y : ℝ} (h0 : 0 ≤ y) (h3 : y ≤ 3) : |C20.Uc12 y| ≤ 2 := by
  have hu := C20.cos_le12 h0
  have hl := C20.cos_ge14 h0
  have h1 := Real.cos_le_one y
  have h2 := Real.neg_one_le_cos y
  have hp : y ^ 14 ≤ 3 ^ 14 := pow_le_pow_left₀ h0 h3 14
  rw [abs_le]; unfold C20.Uc12; constructor <;> linarith

/-- The chord between `(-sin a, cos a)` and `(sin b, cos b)`. -/
theorem C20.chord (a b : ℝ) :
    (Real.sin a + Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2 = 2 - 2 * Real.cos (a + b) := by
  rw [Real.cos_add]
  linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

theorem C20.arc_gen {z r ρ0 ρ1 : ℝ} (hz : 0 ≤ z) (hc : 2 - 2 * C20.Lc14 z - (ρ0 + ρ1 * z) ^ 2 ≤ 0)
    (hr : ρ0 + ρ1 * z ≤ r) (hp : 0 ≤ ρ0 + ρ1 * z) : 2 - 2 * Real.cos z ≤ r ^ 2 := by
  have h1 : C20.Lc14 z ≤ Real.cos z := C20.cos_ge14 hz
  have h2 : (ρ0 + ρ1 * z) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hp hr 2
  linarith

private theorem C20.GG : C20.Gx ^ 2 + C20.Gy ^ 2 = 1 + C20.lam ^ 2 - 2 * C20.lam * C20.k := by
  have hχ : C20.sc ^ 2 + C20.cc ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hφ : C20.sp ^ 2 + C20.cp ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hks : C20.k = C20.sc * C20.cp - C20.cc * C20.sp := Real.sin_sub _ _
  simp only [C20.Gx, C20.Gy]
  linear_combination hχ + C20.lam ^ 2 * hφ + 2 * C20.lam * hks

/-- Robot `0` still on the arc `AB` at time `m` (Lemma 2.7, pre-detour phase). -/
private theorem C20.ph1 {y m : ℝ} (hm : m = (C20.T + (1 + y)) / 2) (h0 : 0 ≤ y) (h1 : y ≤ 63473 / 100000) :
    (Real.sin y + Real.sin (m - 1)) ^ 2 + (Real.cos y - Real.cos (m - 1)) ^ 2 ≤
      ((C20.T - (1 + y)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord]
  apply C20.arc_gen (ρ0 := (1543 / 500 : ℝ)) (ρ1 := (-1 / 3 : ℝ))
  · simp only [C20.T]; linarith
  · exact C20.arcA1_cert (by simp only [C20.T]; linarith) (by simp only [C20.T]; linarith)
  · simp only [C20.T]; linarith
  · simp only [C20.T]; linarith

/-- Robot `0` on `BG` at time `m` (detour subphase 1). -/
private theorem C20.ph2 {y m : ℝ} (hm : m = (C20.T + (1 + y)) / 2) (hl : (63473 / 100000 : ℝ) ≤ y) (hh : y ≤ (74997 / 100000 : ℝ)) :
    (Real.sin y + (C20.sc - (m - (1 + C20.chi)) * C20.cp)) ^ 2 +
        (Real.cos y - (C20.cc + (m - (1 + C20.chi)) * C20.sp)) ^ 2 ≤
      ((C20.T - (1 + y)) / 2) ^ 2 := by
  subst hm
  have hy0 : 0 ≤ y := by linarith
  have hy3 : y ≤ 3 := by linarith
  have hsc := C20.sc_b; have hcc := C20.cc_b; have hsp := C20.sp_b; have hcp := C20.cp_b
  have hk := C20.k_b
  have red := C20.seg_reduce (y := y) (h := (74997 / 100000 : ℝ)) (S := Real.sin y) (C := Real.cos y)
    (U := C20.Us13 y) (V := C20.Uc12 y)
    (c0 := 2 - 2 * (-63473 / 200000 : ℝ) * C20.k + (-63473 / 200000 : ℝ) ^ 2 - (4629 / 2000 : ℝ) ^ 2) (c1 := -C20.k + (-63473 / 200000 : ℝ) + (4629 / 2000 : ℝ))
    (d0 := 2 * (C20.sc - (-63473 / 200000 : ℝ) * C20.cp)) (d1 := -C20.cp) (e0 := -2 * (C20.cc + (-63473 / 200000 : ℝ) * C20.sp))
    (e1 := -C20.sp) (a0 := (-2736629492067 / 1000000000000 : ℝ)) (a1 := (18415342051 / 15625000000 : ℝ)) (b0 := (154765157947 / 100000000000 : ℝ)) (b1 := (-900812155681 / 1000000000000 : ℝ)) (g0 := (2021360339053 / 1000000000000 : ℝ)) (g1 := (-217104502589 / 500000000000 : ℝ)) (ε := (1 / 10000000 : ℝ))
    hy0 hh (C20.sin_le13 hy0) (C20.cos_le12 hy0)
    (by nlinarith [mul_nonneg (sub_nonneg.2 hh) (show 0 ≤ C20.cp by linarith)])
    (by nlinarith [mul_nonneg (sub_nonneg.2 hh) (show 0 ≤ C20.sp by linarith)])
    (C20.Us13_abs hy0 hy3) (C20.Uc12_abs hy0 hy3)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have cert := C20.segP2_cert hl hh
  have hS := Real.sin_sq_add_cos_sq y
  have hχ : C20.sc ^ 2 + C20.cc ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hφ : C20.sp ^ 2 + C20.cp ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hks : C20.sc * C20.cp - C20.cc * C20.sp = C20.k := (Real.sin_sub _ _).symm
  simp only [C20.T, C20.chi]
  linear_combination red + cert + hS + hχ +
    ((5629 / 1000 + (1 + y)) / 2 - (1 + 2631865 / 1000000)) ^ 2 * hφ +
    (-2 * ((5629 / 1000 + (1 + y)) / 2 - (1 + 2631865 / 1000000))) * hks

/-- Robot `0` on `GC` at time `m` (detour subphase 2). -/
private theorem C20.ph3 {y m : ℝ} (hm : m = (C20.T + (1 + y)) / 2) (hl : (74997 / 100000 : ℝ) ≤ y) (hh : y ≤ (40551 / 25000 : ℝ))
    (hv : m - (1 + C20.chi + C20.lam) ≤ C20.Gx) :
    (Real.sin y + (C20.Gx - (m - (1 + C20.chi + C20.lam)))) ^ 2 + (Real.cos y - C20.Gy) ^ 2 ≤
      ((C20.T - (1 + y)) / 2) ^ 2 := by
  subst hm
  have hy0 : 0 ≤ y := by linarith
  have hy3 : y ≤ 3 := by linarith
  have hGx := C20.Gx_b; have hGy := C20.Gy_b; have hk := C20.k_b
  simp only [C20.T, C20.chi, C20.lam] at hv ⊢
  have red := C20.seg_reduce (y := y) (h := (40551 / 25000 : ℝ)) (S := Real.sin y) (C := Real.cos y)
    (U := C20.Us13 y) (V := C20.Uc12 y)
    (c0 := 2 + (2881 / 50000 : ℝ) ^ 2 - 2 * (2881 / 50000 : ℝ) * C20.k - 2 * (-74997 / 200000 : ℝ) * C20.Gx + (-74997 / 200000 : ℝ) ^ 2 - (4629 / 2000 : ℝ) ^ 2)
    (c1 := -C20.Gx + (-74997 / 200000 : ℝ) + (4629 / 2000 : ℝ)) (d0 := 2 * (C20.Gx - (-74997 / 200000 : ℝ))) (d1 := -1) (e0 := -2 * C20.Gy)
    (e1 := 0) (a0 := (-596058703803 / 200000000000 : ℝ)) (a1 := (1503480256463 / 1000000000000 : ℝ)) (b0 := (811019743537 / 500000000000 : ℝ)) (b1 := (-1 : ℝ)) (g0 := (1695716611439 / 1000000000000 : ℝ)) (g1 := (0 : ℝ)) (ε := (1 / 10000000 : ℝ))
    hy0 hh (C20.sin_le13 hy0) (C20.cos_le12 hy0) (by linarith) (by linarith)
    (C20.Us13_abs hy0 hy3) (C20.Uc12_abs hy0 hy3)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by norm_num, by norm_num⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by norm_num, by norm_num⟩)
  have cert := C20.segP3_cert hl hh
  have hS := Real.sin_sq_add_cos_sq y
  have hG := C20.GG
  simp only [C20.lam] at hG
  linear_combination red + cert + hS + hG

/-- Robot `0` on `CB` at time `m` (detour subphase 3, the recovering phase). -/
private theorem C20.ph4 {y m : ℝ} (hm : m = (C20.T + (1 + y)) / 2) (hl : (1622039 / 1000000 : ℝ) ≤ y) (hh : y ≤ (2599201 / 1000000 : ℝ))
    (hw : 0 ≤ m - (1 + C20.chi + C20.lam + C20.Gx)) :
    (Real.sin y + (m - (1 + C20.chi + C20.lam + C20.Gx)) * C20.e1) ^ 2 +
        (Real.cos y - (C20.Gy - (m - (1 + C20.chi + C20.lam + C20.Gx)) * C20.e2)) ^ 2 ≤
      ((C20.T - (1 + y)) / 2) ^ 2 := by
  subst hm
  have hy0 : 0 ≤ y := by linarith
  have hy3 : y ≤ 3 := by linarith
  have hGx := C20.Gx_b; have hGy := C20.Gy_b; have he1 := C20.e1_b; have he2 := C20.e2_b
  have hnw : (10137746794053016159 / 12500000000000000000 : ℝ) ≤ C20.Gx - (-74997 / 200000 : ℝ) ∧ C20.Gx - (-74997 / 200000 : ℝ) ≤ (40550987215920667517 / 50000000000000000000 : ℝ) := ⟨by linarith, by linarith⟩
  have hnG : (42392915004464107387 / 50000000000000000000 : ℝ) ≤ -C20.Gy ∧ -C20.Gy ≤ (10598228822782165067 / 12500000000000000000 : ℝ) := ⟨by linarith, by linarith⟩
  have p1 := C20.mul_mem hnw hnw (by norm_num) (by norm_num)
  have p2 := C20.mul_mem hnG hnG (by norm_num) (by norm_num)
  have p3 := C20.mul_mem hnw hnG (by norm_num) (by norm_num)
  have p4 := C20.mul_mem p3 he2 (by norm_num) (by norm_num)
  have p5 := C20.mul_mem hnG he2 (by norm_num) (by norm_num)
  have p6 := C20.mul_mem hnw he1 (by norm_num) (by norm_num)
  have p7 := C20.mul_mem hnw he2 (by norm_num) (by norm_num)
  simp only [C20.T, C20.chi, C20.lam] at hw ⊢
  have hwe1 := mul_nonneg hw (show 0 ≤ C20.e1 by linarith)
  have hwe2 := mul_nonneg hw (show 0 ≤ C20.e2 by linarith)
  have red := C20.seg_reduce (y := y) (h := (2599201 / 1000000 : ℝ)) (S := Real.sin y) (C := Real.cos y)
    (U := C20.Us13 y) (V := C20.Uc12 y)
    (c0 := 1 + (C20.Gx - (-74997 / 200000 : ℝ)) ^ 2 + C20.Gy ^ 2 + 2 * (C20.Gx - (-74997 / 200000 : ℝ)) * C20.Gy * C20.e2 - (4629 / 2000 : ℝ) ^ 2)
    (c1 := -(C20.Gx - (-74997 / 200000 : ℝ)) - C20.Gy * C20.e2 + (4629 / 2000 : ℝ)) (d0 := -2 * (C20.Gx - (-74997 / 200000 : ℝ)) * C20.e1)
    (d1 := C20.e1) (e0 := -2 * C20.Gy - 2 * (C20.Gx - (-74997 / 200000 : ℝ)) * C20.e2) (e1 := C20.e2) (a0 := (-381339688277 / 125000000000 : ℝ)) (a1 := (773448597033 / 500000000000 : ℝ)) (b0 := (-202488925713 / 125000000000 : ℝ)) (b1 := (99868802123 / 100000000000 : ℝ)) (g0 := (806327788931 / 500000000000 : ℝ)) (g1 := (51207775297 / 1000000000000 : ℝ)) (ε := (1 / 10000000 : ℝ))
    hy0 hh (C20.sin_le13 hy0) (C20.cos_le12 hy0) (by linarith) (by linarith)
    (C20.Us13_abs hy0 hy3) (C20.Uc12_abs hy0 hy3)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have cert := C20.segP4_cert hl hh
  have hS := Real.sin_sq_add_cos_sq y
  linear_combination red + cert + hS +
    ((5629 / 1000 + (1 + y)) / 2 - (1 + 2631865 / 1000000 + 5762 / 100000 + C20.Gx)) ^ 2 *
      C20.e_sq

/-- Robot `0` on the arc `BA'` at time `m` (post-detour phase), exit found before the detour. -/
private theorem C20.ph5 {y m : ℝ} (hm : m = (C20.T + (1 + y)) / 2) (hyc : y ≤ C20.chi)
    (h5 : 1 + C20.chi + C20.tau ≤ m) :
    (Real.sin y + Real.sin (m - 1 - C20.tau)) ^ 2 + (Real.cos y - Real.cos (m - 1 - C20.tau)) ^ 2 ≤
      ((C20.T - (1 + y)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord, ← Real.cos_two_pi_sub]
  have hpi := C20.pi_b; have ht := C20.tau_b
  simp only [C20.T, C20.chi] at hyc h5 ⊢
  apply C20.arc_gen (ρ0 := (6641931 / 10000000 : ℝ)) (ρ1 := (1 / 3 : ℝ))
  · linarith
  · exact C20.arcA5_cert (by linarith) (by linarith)
  · linarith
  · linarith

/-- Robot `0` on the arc `BA'` at time `m`, exit found after the detour. -/
private theorem C20.ph6a {y m : ℝ} (hm : m = (C20.T + (1 + y + C20.tau)) / 2) (hyc : C20.chi ≤ y)
    (ha : m - 1 - C20.tau ≤ Real.pi) :
    (Real.sin y + Real.sin (m - 1 - C20.tau)) ^ 2 + (Real.cos y - Real.cos (m - 1 - C20.tau)) ^ 2 ≤
      ((C20.T - (1 + y + C20.tau)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord, ← Real.cos_two_pi_sub]
  have hpi := C20.pi_b; have ht := C20.tau_b
  simp only [C20.T, C20.chi] at hyc ha ⊢
  apply C20.arc_gen (ρ0 := (3367813 / 10000000 : ℝ)) (ρ1 := (1 / 3 : ℝ))
  · linarith
  · exact C20.arcA6a_cert (by linarith) (by linarith)
  · linarith
  · linarith

/-- Robot `0` waiting at `A'` at time `m`. -/
private theorem C20.ph6b {y : ℝ} (hyπ : y ≤ Real.pi)
    (ha : Real.pi ≤ (C20.T + (1 + y + C20.tau)) / 2 - 1 - C20.tau) :
    (Real.sin y + Real.sin Real.pi) ^ 2 + (Real.cos y - Real.cos Real.pi) ^ 2 ≤
      ((C20.T - (1 + y + C20.tau)) / 2) ^ 2 := by
  have e : (Real.sin y + Real.sin Real.pi) ^ 2 + (Real.cos y - Real.cos Real.pi) ^ 2 =
      2 - 2 * Real.cos (Real.pi - y) := by
    rw [Real.sin_pi, Real.cos_pi, Real.cos_pi_sub]
    linear_combination Real.sin_sq_add_cos_sq y
  rw [e]
  have hpi := C20.pi_b; have ht := C20.tau_b
  simp only [C20.T] at ha ⊢
  apply C20.arc_gen (ρ0 := (126293 / 500000 : ℝ)) (ρ1 := (1 / 2 : ℝ))
  · linarith
  · exact C20.arcA6b_cert (by linarith) (by linarith)
  · linarith
  · linarith

/-- For every exit at arc distance `y ∈ [0, π]` from `A`, the finder's time `s` and the
fixed-midpoint inequality of `MeetingPlan`. -/
private theorem C20.core {y : ℝ} (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi) :
    ∃ s, 0 ≤ s ∧ s ≤ C20.T ∧ C20.path s = (Real.sin y, Real.cos y) ∧
      (Real.sin y + (C20.path ((C20.T + s) / 2)).1) ^ 2 +
          (Real.cos y - (C20.path ((C20.T + s) / 2)).2) ^ 2 ≤ ((C20.T - s) / 2) ^ 2 := by
  have hc := C20.chi_pos; have hl := C20.lam_pos; have hg := C20.Gx_pos; have h3 := C20.l3_pos
  have hGx := C20.Gx_b; have ht := C20.tau_b; have hpi := C20.pi_b
  have htau : C20.tau = C20.lam + C20.Gx + C20.l3 := rfl
  have hT : C20.T = 5629 / 1000 := rfl
  have hchi : C20.chi = 2631865 / 1000000 := rfl
  have hlam : C20.lam = 5762 / 100000 := rfl
  by_cases hyc : y ≤ C20.chi
  · refine ⟨1 + y, by linarith, by rw [hT]; linarith, ?_, ?_⟩
    · rw [C20.path_2 (by linarith) (by linarith)]; simp
    · set m := (C20.T + (1 + y)) / 2 with hm
      rcases le_total m (1 + C20.chi) with h2 | h2
      · rw [C20.path_2 (by rw [hm, hT]; linarith) h2]
        exact C20.ph1 hm hy0 (by rw [hm, hT, hchi] at h2; linarith)
      rcases le_total m (1 + C20.chi + C20.lam) with h3' | h3'
      · rw [C20.path_3 h2 h3']
        exact C20.ph2 hm (by rw [hm, hT, hchi] at h2; linarith)
          (by rw [hm, hT, hchi, hlam] at h3'; linarith)
      rcases le_total m (1 + C20.chi + C20.lam + C20.Gx) with h4 | h4
      · rw [C20.path_4 h3' h4]
        exact C20.ph3 hm (by rw [hm, hT, hchi, hlam] at h3'; linarith)
          (by rw [hm, hT, hchi, hlam] at h4; linarith) (by linarith)
      rcases le_total m (1 + C20.chi + C20.tau) with h5 | h5
      · rw [C20.path_5 h4 h5]
        exact C20.ph4 hm (by rw [hm, hT, hchi, hlam] at h4; linarith)
          (by rw [hm, hT, hchi] at h5; linarith) (by linarith)
      · have ha : m - 1 - C20.tau ≤ Real.pi := by rw [hm, hT]; rw [hchi] at hyc; linarith
        rw [C20.path_6 h5, min_eq_left ha]
        exact C20.ph5 hm hyc h5
  · have hyc' : C20.chi ≤ y := le_of_lt (not_le.1 hyc)
    refine ⟨1 + y + C20.tau, by linarith, by rw [hT]; linarith, ?_, ?_⟩
    · rw [C20.path_6 (by linarith), show 1 + y + C20.tau - 1 - C20.tau = y by ring,
        min_eq_left hyπ]
    · set m := (C20.T + (1 + y + C20.tau)) / 2 with hm
      have h5 : 1 + C20.chi + C20.tau ≤ m := by rw [hm, hT]; rw [hchi] at hyc'; linarith
      by_cases ha : m - 1 - C20.tau ≤ Real.pi
      · rw [C20.path_6 h5, min_eq_left ha]
        exact C20.ph6a hm hyc' ha
      · have ha' : Real.pi ≤ m - 1 - C20.tau := le_of_lt (not_le.1 ha)
        rw [C20.path_6 h5, min_eq_right ha']
        exact C20.ph6b hyπ ha'

/-- The common end of the four plans: a `core` inequality for every exit angle `y ∈ [0, π]` of
a path `P` in the half-plane `x ≥ 0` gives the pickup of every exit `p` by the mirrored pair of
baselines `base i = (±(P t).1, (P t).2)`, with `y = arccos (p 1)` and the finder chosen by the sign
of `p 0`. -/
theorem pickup_of_core {T : ℝ} {P : ℝ → ℝ × ℝ} {base : Fin 2 → ℝ → DiskPoint}
    (hbase : ∀ i t, base i t = C20.pt ((if i = 0 then 1 else -1) * (P t).1) (P t).2)
    (core : ∀ y, 0 ≤ y → y ≤ Real.pi → ∃ s, 0 ≤ s ∧ s ≤ T ∧ P s = (Real.sin y, Real.cos y) ∧
      (Real.sin y + (P ((T + s) / 2)).1) ^ 2 + (Real.cos y - (P ((T + s) / 2)).2) ^ 2 ≤
        ((T - s) / 2) ^ 2)
    (p : DiskPoint) (hp : MobilityMatters.Search.DiskExit p) :
    ∃ i j : Fin 2, i ≠ j ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ T ∧ base i s = p ∧
      dist p (base j ((T + s) / 2)) ≤ (T - s) / 2 := by
  have hsq := C20.sphere_sq hp
  have hp1 : -1 ≤ p 1 ∧ p 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (p 0)]
  have hy0 : 0 ≤ Real.arccos (p 1) := Real.arccos_nonneg _
  have hyπ : Real.arccos (p 1) ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos (Real.arccos (p 1)) = p 1 := Real.cos_arccos hp1.1 hp1.2
  have hsin : Real.sin (Real.arccos (p 1)) = |p 0| := by
    rw [Real.sin_arccos, show 1 - p 1 ^ 2 = p 0 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  obtain ⟨s, hs0, hsT, hpath, hineq⟩ := core _ hy0 hyπ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hr : 0 ≤ (T - s) / 2 := by linarith
  rcases le_or_gt (p 0) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hsin
    refine ⟨1, 0, by decide, s, hs0, hsT, ?_, ?_⟩
    · have e : base 1 s = C20.pt (p 0) (p 1) := by
        rw [hbase, hpath]
        simp only [h10, ↓reduceIte, hsin, hcos]
        congr 1; ring
      rw [e, C20.pt_eta]
    · conv_lhs => rw [← C20.pt_eta p]
      rw [hbase]
      simp only [↓reduceIte, one_mul]
      refine C20.pt_dist_le hr ?_
      rw [← hcos, show p 0 = -Real.sin (Real.arccos (p 1)) by linarith]
      linear_combination hineq
  · rw [abs_of_pos hpos] at hsin
    refine ⟨0, 1, by decide, s, hs0, hsT, ?_, ?_⟩
    · have e : base 0 s = C20.pt (p 0) (p 1) := by
        rw [hbase, hpath]
        simp only [↓reduceIte, one_mul, hsin, hcos]
      rw [e, C20.pt_eta]
    · conv_lhs => rw [← C20.pt_eta p]
      rw [hbase]
      simp only [h10, ↓reduceIte]
      refine C20.pt_dist_le hr ?_
      rw [← hcos, ← hsin]
      linear_combination hineq

theorem c20_meeting_plan : Nonempty (MeetingPlan ((5629 : ℝ) / 1000)) :=
  ⟨⟨C20.base, C20.base_start, C20.base_speed, C20.base_inside,
    pickup_of_core (fun _ _ => rfl) fun _ h0 h1 => C20.core h0 h1⟩⟩

end MobilityMatters.Survey.Evacuation.DiskTwoF2f
