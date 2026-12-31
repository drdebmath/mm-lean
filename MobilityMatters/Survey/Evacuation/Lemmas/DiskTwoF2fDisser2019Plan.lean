module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fPursuit
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoF2fCzyzowicz2020Plan

@[expose] public section

/-!
# Two face-to-face robots on the disk: Disser2019

Disser2019Second, Algorithm A and analysis, PDF pp. 7–13 → `ds19_meeting_plan` → PROVED.

The `MeetingPlan` of parent task #434 (`Lemmas/DiskTwoF2fPursuit.lean`) for the baselines of
Algorithm `A(p₁, α₁, d₁, p₂, α₂, d₂)` with the source's parameters (§4, p. 8) taken as exact:
`p₁ = 2.62666582851`, `α₁ = 2π/9`, `d₁ = 0.490011696287`, `p₂ = 2.97374843355`,
`α₂ = 0.05523991π`, `d₂ = 0.1670474016`, at the audited deadline `T = 5.6235` (the source's
`5.6234`, p. 8, rounded up at the last digit; EF2: the score is the absolute time).
The paper's worst-case analysis is not assumed: every inequality is certified here.

| source | Lean | status |
|---|---|---|
| Algorithm `A`, p. 7 (steps 1–10): deployment `OI`, arc `IC₁` (`p₁`), cut `C₁P₁` of depth `d₁` at angle `α₁` and back, arc to arc length `p₂`, cut `C₂P₂` (`d₂`, `α₂`) and back, arc `C₂I'`; robot `R₂` is the reflection in `II'` | `D19.path`, `D19.base` | DEFINED |
| unit speed of both baselines (arc ≤ chord, the four cut legs at unit speed) | `D19.base_speed` | PROVED |
| the baselines stay in the disk (`|C + u w|² = 1 - 2u sin(p - α) + u²`, `d ≤ 2 sin(p - α)`) | `D19.base_inside`, `D19.cut_norm` | PROVED |
| every exit is visited by its finder by `T` (`s = 1 + y`, `1 + 2d₁ + y` after the first cut, `1 + 2d₁ + 2d₂ + y` after the second) | `D19.core` | PROVED |
| §4 bound `5.6234` (Lemmas 1–5, worst-case candidates `E₁ … E₅`), in the fixed-midpoint form `dist p (other m) ≤ (T - s)/2`, `m = (T + s)/2`, at `T = 5.6235` | `D19.phA1` … `D19.phW`, `D19.core` | PROVED |
| Theorem 1, Proposition 1, Observation 1, Lemma 2 and the candidate analysis of Lemmas 1–5 (pp. 5–13) | — | NOT FORMALISED (not needed: the cost inequality is checked directly for every exit) |
| the plan | `ds19_meeting_plan` | PROVED |

Coordinates: `O = (0, 0)`, `I = (0, 1)`, `II'` the `y`-axis; robot `0` explores clockwise,
`C_k = (sin p_k, cos p_k)`, cut direction `(-cos α_k, sin α_k)` (the angle is measured from the line
perpendicular to `II'`, as the source's coordinates of `C₁', P₁', C₂', P₂'` on pp. 10 and 13 show);
robot `1` is the reflection `x ↦ -x`.  An exit at arc distance `y ∈ [0, π]` from `I` on the side of
robot `1` is found by robot `1` (the other side is symmetric).

Method (as the brief asks, without solving the meeting equation): a pickup and return by `T` is the
fixed-midpoint inequality, so `D19.core` checks `dist² ≤ ((T - s)/2)²` directly, split by the phase
of robot `0` at time `m`:
* arcs (`phA1`: arc `IC₁`; `phA2`: arc `C₁C₂`; `phA3`, `phA3b`: arc `C₂I'`; `phW`: waiting at
  `I'`): the distance is a chord, `2 - 2 cos z ≤ (ρ₀ + ρ₁ z)²` (`C20.arc_gen`, `cos ≥` its Taylor
  polynomial of degree 14), with `z` replaced by `2π - z` past `π`;
* cut legs (`phO1`, `phB1`: cut 1 out and back; `phO2`, `phB2`: cut 2 out and back): after
  squaring, the quadratic terms of the leg and the budget cancel, leaving
  `c₀ + c₁ v + (d₀ + d₁ v) sin v + (e₀ + e₁ v) cos v ≤ 0` with `v = y` (`phO1`) or `v = π - y`;
  `D19.red` replaces `sin v`, `cos v` by their Taylor polynomials (degrees 13, 12, with explicit
  remainders) and the coefficients, built from `π`, `sin pₖ`, `cos pₖ`, `sin αₖ`, `cos αₖ` and
  their products (enclosures of width `≤ 2.3·10⁻¹¹`: Taylor bounds of degree 20–23 and
  McCormick products), by rationals.
The resulting rational polynomials (degree 14) are bounded on their (rational, slightly enlarged)
intervals by exact Bernstein certificates checked by `linear_combination` (`D19.cert*`, one piece
each).  The smallest slacks of the distance inequality, computed offline, are `≈ 1.3·10⁻⁴` near
`E₁` (`y ≈ 0.6298`), `≈ 2·10⁻⁵` near `E₂` (`y ≈ 2.5899`), `≈ 1.4·10⁻⁴` at `E₃` and `≈ 2·10⁻⁶`
near `E₄` (`y ≈ 2.97221`, robot `0` returning on the second cut); the evacuation time itself is
at most `≈ 5.623358` (the source's `5.62335779` at `E₂`).  Rational endpoints and coefficients
were computed offline; nothing is assumed from them, each one is checked in Lean.
The helpers `C20.*` (Taylor ladder to degree 19, `C20.pt`, `C20.chord`, `C20.arc_gen`, `C20.Us13`,
`C20.Uc12`, `C20.Lc14`, `C20.pi_b`) come from the sibling lemma file
`Lemmas/DiskTwoF2fCzyzowicz2020Plan.lean`.  SE-f2f-hop is immaterial (two robots, one exit).

-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoF2f

/-! ### Taylor bounds of degree 20–23 (continuing the ladder `C20.cos_le4` … `C20.sin_ge19`) -/

/-- Upper Taylor bound of degree `20` for `Real.cos`: for `hx : 0 ≤ x`, `Real.cos x` is at most the
alternating polynomial `1 - x ^ 2 / 2 + x ^ 4 / 24 - … + x ^ 20 / 2432902008176640000`.
Proved by applying `C20.zero_le_of_deriv` to the difference of the polynomial and `Real.cos x`,
using `C20.sin_ge19` for the derivative bound. -/
private theorem D19.cos_le20 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000 + x ^ 20 / 2432902008176640000 := by
  have h := C20.zero_le_of_deriv (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000 + x ^ 20 / 2432902008176640000 - Real.cos x)
    (f' := fun x => -(x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - x ^ 19 / 121645100408832000) + Real.sin x) (fun x => by
      have := (((((((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add ((hasDerivAt_pow 12 x).div_const 479001600)).sub ((hasDerivAt_pow 14 x).div_const 87178291200)).add ((hasDerivAt_pow 16 x).div_const 20922789888000)).sub ((hasDerivAt_pow 18 x).div_const 6402373705728000)).add ((hasDerivAt_pow 20 x).div_const 2432902008176640000)).sub (Real.hasDerivAt_cos x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := C20.sin_ge19 hx; linarith) hx
  simp at h; linarith

/-- Upper Taylor bound of degree `21` for `Real.sin`: for `hx : 0 ≤ x`, `Real.sin x` is at most the
alternating polynomial `x - x ^ 3 / 6 + x ^ 5 / 120 - … + x ^ 21 / 51090942171709440000`.
Proved by applying `C20.zero_le_of_deriv` to the difference of the polynomial and `Real.sin x`,
using `D19.cos_le20` for the derivative bound. -/
private theorem D19.sin_le21 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - x ^ 19 / 121645100408832000 + x ^ 21 / 51090942171709440000 := by
  have h := C20.zero_le_of_deriv (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - x ^ 19 / 121645100408832000 + x ^ 21 / 51090942171709440000 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000 + x ^ 20 / 2432902008176640000 - Real.cos x) (fun x => by
      have := (((((((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add ((hasDerivAt_pow 13 x).div_const 6227020800)).sub ((hasDerivAt_pow 15 x).div_const 1307674368000)).add ((hasDerivAt_pow 17 x).div_const 355687428096000)).sub ((hasDerivAt_pow 19 x).div_const 121645100408832000)).add ((hasDerivAt_pow 21 x).div_const 51090942171709440000)).sub (Real.hasDerivAt_sin x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := D19.cos_le20 hx; linarith) hx
  simp at h; linarith

/-- Lower Taylor bound of degree `22` for `Real.cos`: for `hx : 0 ≤ x`, the alternating polynomial
`1 - x ^ 2 / 2 + x ^ 4 / 24 - … - x ^ 22 / 1124000727777607680000` is at most `Real.cos x`.
Proved by applying `C20.zero_le_of_deriv` to the difference of `Real.cos x` and the polynomial,
using `D19.sin_le21` for the derivative bound. -/
private theorem D19.cos_ge22 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000 + x ^ 20 / 2432902008176640000 - x ^ 22 / 1124000727777607680000 ≤ Real.cos x := by
  have h := C20.zero_le_of_deriv (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000 + x ^ 20 / 2432902008176640000 - x ^ 22 / 1124000727777607680000))
    (f' := fun x => -Real.sin x + (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - x ^ 19 / 121645100408832000 + x ^ 21 / 51090942171709440000)) (fun x => by
      have := (Real.hasDerivAt_cos x).sub ((((((((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add ((hasDerivAt_pow 12 x).div_const 479001600)).sub ((hasDerivAt_pow 14 x).div_const 87178291200)).add ((hasDerivAt_pow 16 x).div_const 20922789888000)).sub ((hasDerivAt_pow 18 x).div_const 6402373705728000)).add ((hasDerivAt_pow 20 x).div_const 2432902008176640000)).sub ((hasDerivAt_pow 22 x).div_const 1124000727777607680000))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := D19.sin_le21 hx; linarith) hx
  simp at h; linarith

-- Kept on this one declaration: the degree-23 `convert … ring` step exceeds the default limit.
set_option maxHeartbeats 1000000 in
/-- Lower Taylor bound of degree `23` for `Real.sin`: for `hx : 0 ≤ x`, the alternating polynomial
`x - x ^ 3 / 6 + x ^ 5 / 120 - … - x ^ 23 / 25852016738884976640000` is at most `Real.sin x`.
Proved by applying `C20.zero_le_of_deriv` to the difference of `Real.sin x` and the polynomial,
using `D19.cos_ge22` for the derivative bound. -/
private theorem D19.sin_ge23 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - x ^ 19 / 121645100408832000 + x ^ 21 / 51090942171709440000 - x ^ 23 / 25852016738884976640000 ≤ Real.sin x := by
  have h := C20.zero_le_of_deriv (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000 - x ^ 19 / 121645100408832000 + x ^ 21 / 51090942171709440000 - x ^ 23 / 25852016738884976640000))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000 + x ^ 20 / 2432902008176640000 - x ^ 22 / 1124000727777607680000)) (fun x => by
      have := (Real.hasDerivAt_sin x).sub ((((((((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add ((hasDerivAt_pow 13 x).div_const 6227020800)).sub ((hasDerivAt_pow 15 x).div_const 1307674368000)).add ((hasDerivAt_pow 17 x).div_const 355687428096000)).sub ((hasDerivAt_pow 19 x).div_const 121645100408832000)).add ((hasDerivAt_pow 21 x).div_const 51090942171709440000)).sub ((hasDerivAt_pow 23 x).div_const 25852016738884976640000))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := D19.cos_ge22 hx; linarith) hx
  simp at h; linarith

/-! ### The parameters and their enclosures

`p₁ = 2.62666582851`, `α₁ = 2π/9`, `d₁ = 0.490011696287`, `p₂ = 2.97374843355`,
`α₂ = 0.05523991π`, `d₂ = 0.1670474016` (Disser2019Second §4, taken as exact). -/

/-- The cut angles `α₁ = 2π/9`, `α₂ = 0.05523991π`. -/
noncomputable def D19.a1 : ℝ := 2 * Real.pi / 9
/-- The second cut angle `α₂ = 0.05523991π`, written as `(5523991 / 100000000 : ℝ) * Real.pi`. -/
noncomputable def D19.a2 : ℝ := (5523991 / 100000000 : ℝ) * Real.pi
/-- `C₁ = (sin p₁, cos p₁)`, `C₂ = (sin p₂, cos p₂)`: the cut points of robot `0`. -/
noncomputable def D19.sp1 : ℝ := Real.sin (262666582851 / 100000000000 : ℝ)
/-- `cos p₁` for `p₁ = 262666582851 / 100000000000` (`2.62666582851`): the second coordinate of
the cut point `C₁ = (sin p₁, cos p₁)` of robot `0`. -/
noncomputable def D19.cp1 : ℝ := Real.cos (262666582851 / 100000000000 : ℝ)
/-- `sin p₂` for `p₂ = 59474968671 / 20000000000` (`2.97374843355`): the first coordinate of
the cut point `C₂ = (sin p₂, cos p₂)` of robot `0`. -/
noncomputable def D19.sp2 : ℝ := Real.sin (59474968671 / 20000000000 : ℝ)
/-- `cos p₂` for `p₂ = 59474968671 / 20000000000` (`2.97374843355`): the second coordinate of
the cut point `C₂ = (sin p₂, cos p₂)` of robot `0`. -/
noncomputable def D19.cp2 : ℝ := Real.cos (59474968671 / 20000000000 : ℝ)
/-- The cut directions `(-cos αᵢ, sin αᵢ)`. -/
noncomputable def D19.ca1 : ℝ := Real.cos D19.a1
/-- `sin α₁`, i.e. `Real.sin D19.a1`: the second component of the first cut direction
`(-cos α₁, sin α₁)`. -/
noncomputable def D19.sa1 : ℝ := Real.sin D19.a1
/-- `cos α₂`, i.e. `Real.cos D19.a2`: the cosine whose negation is the first component of the
second cut direction `(-cos α₂, sin α₂)`. -/
noncomputable def D19.ca2 : ℝ := Real.cos D19.a2
/-- `sin α₂`, i.e. `Real.sin D19.a2`: the second component of the second cut direction
`(-cos α₂, sin α₂)`. -/
noncomputable def D19.sa2 : ℝ := Real.sin D19.a2

/-- The Pythagorean identity for the first cut point `C₁ = (D19.sp1, D19.cp1)`: `D19.sp1 ^ 2 + D19.cp1 ^ 2 = 1`,
from `Real.sin_sq_add_cos_sq` applied to `p₁`. -/
private theorem D19.pc1 : D19.sp1 ^ 2 + D19.cp1 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
/-- The Pythagorean identity for the second cut point `C₂ = (D19.sp2, D19.cp2)`: `D19.sp2 ^ 2 + D19.cp2 ^ 2 = 1`, from `Real.sin_sq_add_cos_sq` applied to `p₂`. -/
private theorem D19.pc2 : D19.sp2 ^ 2 + D19.cp2 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
/-- The Pythagorean identity for the first cut direction `(-cos α₁, sin α₁)`: `D19.sa1 ^ 2 + D19.ca1 ^ 2 = 1`, from `Real.sin_sq_add_cos_sq` applied to `D19.a1`. -/
private theorem D19.ac1 : D19.sa1 ^ 2 + D19.ca1 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
/-- The Pythagorean identity for the second cut direction `(-cos α₂, sin α₂)`: `D19.sa2 ^ 2 + D19.ca2 ^ 2 = 1`, from `Real.sin_sq_add_cos_sq` applied to `D19.a2`. -/
private theorem D19.ac2 : D19.sa2 ^ 2 + D19.ca2 ^ 2 = 1 := Real.sin_sq_add_cos_sq _

/-- A rational enclosure of `D19.sp1 = Real.sin p₁` for `p₁ = 262666582851 / 100000000000`, obtained by combining the Taylor bounds `D19.sin_ge23` and `D19.sin_le21` at `p₁`. -/
private theorem D19.sp1_b : (49247116411699693 / 100000000000000000 : ℝ) ≤ D19.sp1 ∧ D19.sp1 ≤ (246235582058584127 / 500000000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ (262666582851 / 100000000000 : ℝ) := by norm_num
  have hl := D19.sin_ge23 h0
  have hu := D19.sin_le21 h0
  unfold D19.sp1
  exact ⟨le_trans (by norm_num) hl, le_trans hu (by norm_num)⟩

/-- A rational enclosure of `D19.cp1 = Real.cos p₁` for `p₁ = 262666582851 / 100000000000`, obtained by combining the Taylor bounds `D19.cos_ge22` and `D19.cos_le20` at `p₁`. -/
private theorem D19.cp1_b : (-435164380583153959 / 500000000000000000 : ℝ) ≤ D19.cp1 ∧ D19.cp1 ≤ (-3481315044659231 / 4000000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ (262666582851 / 100000000000 : ℝ) := by norm_num
  have hl := D19.cos_ge22 h0
  have hu := D19.cos_le20 h0
  unfold D19.cp1
  exact ⟨le_trans (by norm_num) hl, le_trans hu (by norm_num)⟩

/-- A rational enclosure of `D19.sp2 = Real.sin p₂` for `p₂ = 59474968671 / 20000000000`, obtained by combining the Taylor bounds `D19.sin_ge23` and `D19.sin_le21` at `p₂`. -/
private theorem D19.sp2_b : (167057253695291307 / 1000000000000000000 : ℝ) ≤ D19.sp2 ∧ D19.sp2 ≤ (167057253698266417 / 1000000000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ (59474968671 / 20000000000 : ℝ) := by norm_num
  have hl := D19.sin_ge23 h0
  have hu := D19.sin_le21 h0
  unfold D19.sp2
  exact ⟨le_trans (by norm_num) hl, le_trans hu (by norm_num)⟩

/-- A rational enclosure of `D19.cp2 = Real.cos p₂` for `p₂ = 59474968671 / 20000000000`, obtained by combining the Taylor bounds `D19.cos_ge22` and `D19.cos_le20` at `p₂`. -/
private theorem D19.cp2_b : (-985947196349018351 / 1000000000000000000 : ℝ) ≤ D19.cp2 ∧ D19.cp2 ≤ (-123243399540750979 / 125000000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ (59474968671 / 20000000000 : ℝ) := by norm_num
  have hl := D19.cos_ge22 h0
  have hu := D19.cos_le20 h0
  unfold D19.cp2
  exact ⟨le_trans (by norm_num) hl, le_trans hu (by norm_num)⟩

/-- A rational enclosure of the first cut angle `D19.a1 = 2 * Real.pi / 9`, derived from the enclosure `C20.pi_b` of `Real.pi`. -/
private theorem D19.a1_b : (157079632679489661923 / 225000000000000000000 : ℝ) ≤ D19.a1 ∧ D19.a1 ≤ (314159265358979323847 / 450000000000000000000 : ℝ) := by
  have hpi := C20.pi_b
  unfold D19.a1
  constructor <;> linarith

/-- A rational enclosure of `D19.ca1 = Real.cos D19.a1`, obtained by transporting the enclosure `D19.a1_b` through monotonicity of cosine and combining the Taylor bounds `D19.cos_le20` and `D19.cos_ge22`. -/
private theorem D19.ca1_b : (153208888623795607 / 200000000000000000 : ℝ) ≤ D19.ca1 ∧ D19.ca1 ≤ (191511110779744509 / 250000000000000000 : ℝ) := by
  have hpi := C20.pi_b
  have ha := D19.a1_b
  have h0 : (0:ℝ) ≤ (157079632679489661923 / 225000000000000000000 : ℝ) := by norm_num
  have h1 : (0:ℝ) ≤ (314159265358979323847 / 450000000000000000000 : ℝ) := by norm_num
  have m1 := Real.cos_le_cos_of_nonneg_of_le_pi h0 (show D19.a1 ≤ Real.pi by linarith) ha.1
  have m2 := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ D19.a1 by linarith) (show (314159265358979323847 / 450000000000000000000 : ℝ) ≤ Real.pi by linarith) ha.2
  have hu := D19.cos_le20 h0
  have hl := D19.cos_ge22 h1
  unfold D19.ca1
  exact ⟨le_trans (by norm_num) (le_trans hl m2), le_trans m1 (le_trans hu (by norm_num))⟩

/-- A rational enclosure of `D19.sa1 = Real.sin D19.a1`, obtained by transporting the enclosure `D19.a1_b` through monotonicity of sine on `[0, π / 2]` and combining the Taylor bounds `D19.sin_ge23` and `D19.sin_le21`. -/
private theorem D19.sa1_b : (321393804843269663 / 500000000000000000 : ℝ) ≤ D19.sa1 ∧ D19.sa1 ≤ (642787609686539327 / 1000000000000000000 : ℝ) := by
  have hpi := C20.pi_b
  have ha := D19.a1_b
  have h0 : (0:ℝ) ≤ (157079632679489661923 / 225000000000000000000 : ℝ) := by norm_num
  have h1 : (0:ℝ) ≤ (314159265358979323847 / 450000000000000000000 : ℝ) := by norm_num
  have m1 := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi / 2) ≤ (157079632679489661923 / 225000000000000000000 : ℝ) by linarith) (show D19.a1 ≤ Real.pi / 2 by linarith) ha.1
  have m2 := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi / 2) ≤ D19.a1 by linarith) (show (314159265358979323847 / 450000000000000000000 : ℝ) ≤ Real.pi / 2 by linarith) ha.2
  have hl := D19.sin_ge23 h0
  have hu := D19.sin_le21 h1
  unfold D19.sa1
  exact ⟨le_trans (by norm_num) (le_trans hl m1), le_trans m2 (le_trans hu (by norm_num))⟩

/-- A rational enclosure of the second cut angle `D19.a2 = (5523991 / 100000000 : ℝ) * Real.pi`, derived from the enclosure `C20.pi_b` of `Real.pi`. -/
private theorem D19.a2_b : (867706477204806777055694693 / 5000000000000000000000000000 : ℝ) ≤ D19.a2 ∧ D19.a2 ≤ (1735412954409613554116913377 / 10000000000000000000000000000 : ℝ) := by
  have hpi := C20.pi_b
  unfold D19.a2
  constructor <;> linarith

/-- A rational enclosure of `D19.ca2 = Real.cos D19.a2`, obtained by transporting the enclosure `D19.a2_b` through monotonicity of cosine and combining the Taylor bounds `D19.cos_le20` and `D19.cos_ge22`. -/
private theorem D19.ca2_b : (61561216468075619 / 62500000000000000 : ℝ) ≤ D19.ca2 ∧ D19.ca2 ≤ (196995892697841981 / 200000000000000000 : ℝ) := by
  have hpi := C20.pi_b
  have ha := D19.a2_b
  have h0 : (0:ℝ) ≤ (867706477204806777055694693 / 5000000000000000000000000000 : ℝ) := by norm_num
  have h1 : (0:ℝ) ≤ (1735412954409613554116913377 / 10000000000000000000000000000 : ℝ) := by norm_num
  have m1 := Real.cos_le_cos_of_nonneg_of_le_pi h0 (show D19.a2 ≤ Real.pi by linarith) ha.1
  have m2 := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ D19.a2 by linarith) (show (1735412954409613554116913377 / 10000000000000000000000000000 : ℝ) ≤ Real.pi by linarith) ha.2
  have hu := D19.cos_le20 h0
  have hl := D19.cos_ge22 h1
  unfold D19.ca2
  exact ⟨le_trans (by norm_num) (le_trans hl m2), le_trans m1 (le_trans hu (by norm_num))⟩

/-- A rational enclosure of `D19.sa2 = Real.sin D19.a2`, obtained by transporting the enclosure `D19.a2_b` through monotonicity of sine on `[0, π / 2]` and combining the Taylor bounds `D19.sin_ge23` and `D19.sin_le21`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.sa2_b : (34534305555205949 / 200000000000000000 : ℝ) ≤ D19.sa2 ∧ D19.sa2 ≤ (86335763888014873 / 500000000000000000 : ℝ) := by
  have hpi := C20.pi_b
  have ha := D19.a2_b
  have h0 : (0:ℝ) ≤ (867706477204806777055694693 / 5000000000000000000000000000 : ℝ) := by norm_num
  have h1 : (0:ℝ) ≤ (1735412954409613554116913377 / 10000000000000000000000000000 : ℝ) := by norm_num
  have m1 := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi / 2) ≤ (867706477204806777055694693 / 5000000000000000000000000000 : ℝ) by linarith) (show D19.a2 ≤ Real.pi / 2 by linarith) ha.1
  have m2 := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi / 2) ≤ D19.a2 by linarith) (show (1735412954409613554116913377 / 10000000000000000000000000000 : ℝ) ≤ Real.pi / 2 by linarith) ha.2
  have hl := D19.sin_ge23 h0
  have hu := D19.sin_le21 h1
  unfold D19.sa2
  exact ⟨le_trans (by norm_num) (le_trans hl m1), le_trans m2 (le_trans hu (by norm_num))⟩

/-- McCormick: the four products of the distances to the ends of two enclosures.
Unlike `C20.mul_mem`, which needs `0 ≤ xl` and `0 ≤ yl` and encloses `x * y` between `xl * yl`
and `xh * yh`, this lemma has no sign hypothesis; the enclosures used here contain negative
values (e.g. cosines of obtuse angles), so `C20.mul_mem` does not apply. -/
private theorem D19.mc {x y xl xh yl yh : ℝ} (hx : xl ≤ x ∧ x ≤ xh) (hy : yl ≤ y ∧ y ≤ yh) :
    0 ≤ (x - xl) * (y - yl) ∧ 0 ≤ (xh - x) * (yh - y) ∧ 0 ≤ (x - xl) * (yh - y) ∧
      0 ≤ (xh - x) * (y - yl) :=
  ⟨mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.1), mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.2),
    mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.2), mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.1)⟩

/-- A rational enclosure of the product `D19.sp1 * D19.ca1`, obtained from the enclosures `D19.sp1_b` and `D19.ca1_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.X1_b : (377254798668159751 / 1000000000000000000 : ℝ) ≤ D19.sp1 * D19.ca1 ∧ D19.sp1 * D19.ca1 ≤ (188627399334145497 / 500000000000000000 : ℝ) := by
  have hx := D19.sp1_b
  have hy := D19.ca1_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of the product `D19.cp1 * D19.sa1`, obtained from the enclosures `D19.cp1_b` and `D19.sa1_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.Y1_b : (-13985913600788451 / 25000000000000000 : ℝ) ≤ D19.cp1 * D19.sa1 ∧ D19.cp1 * D19.sa1 ≤ (-559436544030573749 / 1000000000000000000 : ℝ) := by
  have hx := D19.cp1_b
  have hy := D19.sa1_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of `Real.pi * (D19.sp1 * D19.ca1)`, obtained from the enclosure `C20.pi_b` of `Real.pi` and the enclosure `D19.X1_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.piX1_b : (296295226006846797 / 250000000000000000 : ℝ) ≤ Real.pi * (D19.sp1 * D19.ca1) ∧ Real.pi * (D19.sp1 * D19.ca1) ≤ (1185180904027799501 / 1000000000000000000 : ℝ) := by
  have hx := C20.pi_b
  have hy := D19.X1_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of `Real.pi * (D19.cp1 * D19.sa1)`, obtained from the enclosure `C20.pi_b` of `Real.pi` and the enclosure `D19.Y1_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.piY1_b : (-878760868439571399 / 500000000000000000 : ℝ) ≤ Real.pi * (D19.cp1 * D19.sa1) ∧ Real.pi * (D19.cp1 * D19.sa1) ≤ (-439380434219028347 / 250000000000000000 : ℝ) := by
  have hx := C20.pi_b
  have hy := D19.Y1_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of `Real.pi * D19.ca1`, obtained from the enclosure `C20.pi_b` of `Real.pi` and the enclosure `D19.ca1_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.pica1_b : (75206237338308301 / 31250000000000000 : ℝ) ≤ Real.pi * D19.ca1 ∧ Real.pi * D19.ca1 ≤ (601649898706466409 / 250000000000000000 : ℝ) := by
  have hx := C20.pi_b
  have hy := D19.ca1_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of `Real.pi * D19.sa1`, obtained from the enclosure `C20.pi_b` of `Real.pi` and the enclosure `D19.sa1_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.pisa1_b : (403875366481955073 / 200000000000000000 : ℝ) ≤ Real.pi * D19.sa1 ∧ Real.pi * D19.sa1 ≤ (2019376832409775369 / 1000000000000000000 : ℝ) := by
  have hx := C20.pi_b
  have hy := D19.sa1_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of the product `D19.sp2 * D19.ca2`, obtained from the enclosures `D19.sp2_b` and `D19.ca2_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.X2_b : (8227398205838443 / 50000000000000000 : ℝ) ≤ D19.sp2 * D19.ca2 ∧ D19.sp2 * D19.ca2 ≤ (164547964119699283 / 1000000000000000000 : ℝ) := by
  have hx := D19.sp2_b
  have hy := D19.ca2_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of the product `D19.cp2 * D19.sa2`, obtained from the enclosures `D19.cp2_b` and `D19.sa2_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.Y2_b : (-5320156521877443 / 31250000000000000 : ℝ) ≤ D19.cp2 * D19.sa2 ∧ D19.cp2 * D19.sa2 ≤ (-170245008696104913 / 1000000000000000000 : ℝ) := by
  have hx := D19.cp2_b
  have hy := D19.sa2_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of `Real.pi * (D19.sp2 * D19.ca2)`, obtained from the enclosure `C20.pi_b` of `Real.pi` and the enclosure `D19.X2_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.piX2_b : (516942675232397961 / 1000000000000000000 : ℝ) ≤ Real.pi * (D19.sp2 * D19.ca2) ∧ Real.pi * (D19.sp2 * D19.ca2) ≤ (516942675241604157 / 1000000000000000000 : ℝ) := by
  have hx := C20.pi_b
  have hy := D19.X2_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of `Real.pi * (D19.cp2 * D19.sa2)`, obtained from the enclosure `C20.pi_b` of `Real.pi` and the enclosure `D19.Y2_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.piY2_b : (-267420234321248017 / 500000000000000000 : ℝ) ≤ Real.pi * (D19.cp2 * D19.sa2) ∧ Real.pi * (D19.cp2 * D19.sa2) ≤ (-534840468630013659 / 1000000000000000000 : ℝ) := by
  have hx := C20.pi_b
  have hy := D19.Y2_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of `Real.pi * D19.ca2`, obtained from the enclosure `C20.pi_b` of `Real.pi` and the enclosure `D19.ca2_b` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.pica2_b : (1547202123217258903 / 500000000000000000 : ℝ) ≤ Real.pi * D19.ca2 ∧ Real.pi * D19.ca2 ≤ (309440424643451781 / 100000000000000000 : ℝ) := by
  have hx := C20.pi_b
  have hy := D19.ca2_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-- A rational enclosure of the product `Real.pi * D19.sa2`, obtained from the enclosures `C20.pi_b` of `Real.pi` and `D19.sa2_b` of `D19.sa2` by the McCormick product lemma `D19.mc`. The conclusion is the conjunction of the stated rational lower and upper bounds; there are no hypotheses. -/
private theorem D19.pisa2_b : (21698544125812039 / 40000000000000000 : ℝ) ≤ Real.pi * D19.sa2 ∧ Real.pi * D19.sa2 ≤ (27123180157265049 / 50000000000000000 : ℝ) := by
  have hx := C20.pi_b
  have hy := D19.sa2_b
  obtain ⟨m1, m2, m3, m4⟩ := D19.mc hx hy
  constructor <;> nlinarith

/-! ### Reduction of a phase inequality to a rational polynomial -/

/-- Error bound for replacing `Real.sin v` by its degree-13 Taylor polynomial `C20.Us13 v`. The hypotheses are `hv0 : 0 ≤ v`, `hvh : v ≤ h` (so `v ^ 15 ≤ h ^ 15`), and `hδ : h ^ 15 / 1307674368000 ≤ δ`. The conclusion is `|Real.sin v - C20.Us13 v| ≤ δ`, obtained from the upper bound `C20.sin_le13` and the lower bound `C20.sin_ge15` at `v`. -/
private theorem D19.sin_err {v h δ : ℝ} (hv0 : 0 ≤ v) (hvh : v ≤ h) (hδ : h ^ 15 / 1307674368000 ≤ δ) :
    |Real.sin v - C20.Us13 v| ≤ δ := by
  have hu := C20.sin_le13 hv0
  have hl := C20.sin_ge15 hv0
  have hp : v ^ 15 ≤ h ^ 15 := pow_le_pow_left₀ hv0 hvh 15
  rw [abs_le]; unfold C20.Us13; constructor <;> linarith

/-- Error bound for replacing `Real.cos v` by its degree-12 Taylor polynomial `C20.Uc12 v`. The hypotheses are `hv0 : 0 ≤ v`, `hvh : v ≤ h` (so `v ^ 14 ≤ h ^ 14`), and `hδ : h ^ 14 / 87178291200 ≤ δ`. The conclusion is `|Real.cos v - C20.Uc12 v| ≤ δ`, obtained from the upper bound `C20.cos_le12` and the lower bound `C20.cos_ge14` at `v`. -/
private theorem D19.cos_err {v h δ : ℝ} (hv0 : 0 ≤ v) (hvh : v ≤ h) (hδ : h ^ 14 / 87178291200 ≤ δ) :
    |Real.cos v - C20.Uc12 v| ≤ δ := by
  have hu := C20.cos_le12 hv0
  have hl := C20.cos_ge14 hv0
  have hp : v ^ 14 ≤ h ^ 14 := pow_le_pow_left₀ hv0 hvh 14
  rw [abs_le]; unfold C20.Uc12; constructor <;> linarith

/-- Replacing `sin v`, `cos v` by Taylor polynomials (errors `δ₁`, `δ₂`) and the real
coefficients by rationals within `ε`.
Unlike `C20.seg_reduce`, which needs one-sided bounds `S ≤ U`, `C ≤ V` and non-negative
coefficients `0 ≤ d0 + d1 v`, `0 ≤ e0 + e1 v`, this lemma takes two-sided errors
`|S - U| ≤ δ₁`, `|C - V| ≤ δ₂` and coefficients of either sign bounded by `16`, at the extra
cost `(16 + 16 h) (δ₁ + δ₂)`. -/
private theorem D19.red {v h S C U V δ1 δ2 c0 c1 d0 d1 e0 e1 a0 a1 b0 b1 g0 g1 ε : ℝ}
    (hv0 : 0 ≤ v) (hvh : v ≤ h) (hS : |S - U| ≤ δ1) (hC : |C - V| ≤ δ2) (hU : |U| ≤ 2)
    (hV : |V| ≤ 2) (hd0 : |d0| ≤ 16) (hd1 : |d1| ≤ 16) (he0 : |e0| ≤ 16) (he1 : |e1| ≤ 16)
    (h0 : |c0 - a0| ≤ ε) (h1 : |c1 - a1| ≤ ε) (h2 : |d0 - b0| ≤ ε) (h3 : |d1 - b1| ≤ ε)
    (h4 : |e0 - g0| ≤ ε) (h5 : |e1 - g1| ≤ ε) :
    c0 + c1 * v + (d0 + d1 * v) * S + (e0 + e1 * v) * C ≤
      a0 + a1 * v + (b0 + b1 * v) * U + (g0 + g1 * v) * V + ε * (5 + 5 * h) +
        (16 + 16 * h) * (δ1 + δ2) := by
  have hv : |v| ≤ h := by rw [abs_of_nonneg hv0]; exact hvh
  have hd : |d0 + d1 * v| ≤ 16 + 16 * h := by
    have q1 := C20.mul_le_of_abs hd1 hv
    have q2 := C20.mul_le_of_abs (show |-d1| ≤ 16 by rw [abs_neg]; exact hd1) hv
    have := abs_le.1 hd0
    rw [abs_le]; constructor <;> nlinarith
  have he : |e0 + e1 * v| ≤ 16 + 16 * h := by
    have q1 := C20.mul_le_of_abs he1 hv
    have q2 := C20.mul_le_of_abs (show |-e1| ≤ 16 by rw [abs_neg]; exact he1) hv
    have := abs_le.1 he0
    rw [abs_le]; constructor <;> nlinarith
  have s1 := C20.mul_le_of_abs hd hS
  have s2 := C20.mul_le_of_abs he hC
  have t0 : c0 - a0 ≤ ε := (abs_le.1 h0).2
  have t1 := C20.mul_le_of_abs h1 hv
  have t2 := C20.mul_le_of_abs h2 hU
  have t3 := C20.mul_le_of_abs h3 (show |v * U| ≤ h * 2 by
    rw [abs_mul]; exact mul_le_mul hv hU (abs_nonneg _) ((abs_nonneg _).trans hv))
  have t4 := C20.mul_le_of_abs h4 hV
  have t5 := C20.mul_le_of_abs h5 (show |v * V| ≤ h * 2 by
    rw [abs_mul]; exact mul_le_mul hv hV (abs_nonneg _) ((abs_nonneg _).trans hv))
  linear_combination s1 + s2 + t0 + t1 + t2 + t3 + t4 + t5

/-! ### The baselines -/

/-- The baseline of robot `0` (Algorithm `A(p₁, α₁, d₁, p₂, α₂, d₂)`, p. 7), with the centre
`O = (0, 0)`, the deployment point `I = (0, 1)` and `II'` on the `y`-axis: deployment `OI`, arc
`IC₁` (length `p₁`), first cut `C₁P₁` of length `d₁` in the direction `(-cos α₁, sin α₁)`
and back `P₁C₁`, arc `C₁C₂` (to arc length `p₂`), second cut `C₂P₂` (`d₂`, `α₂`) and back,
then the arc `C₂I'`, after which the robot waits at `I'`.  Robot `1` is the reflection in `II'`.
The cuts are measured from the line `C₁C₁'` perpendicular to `II'` (Fig. 5; e.g.
`C₁' ≈ (0.49247, -0.87033)`, `P₁' ≈ (0.11710, -0.55536)` on p. 10). -/
noncomputable def D19.path (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (0, t)
  else if t ≤ (362666582851 / 100000000000 : ℝ) then (Real.sin (t - 1), Real.cos (t - 1))
  else if t ≤ (4116677524797 / 1000000000000 : ℝ) then (D19.sp1 - (t - (362666582851 / 100000000000 : ℝ)) * D19.ca1, D19.cp1 + (t - (362666582851 / 100000000000 : ℝ)) * D19.sa1)
  else if t ≤ (1151672305271 / 250000000000 : ℝ) then (D19.sp1 - ((1151672305271 / 250000000000 : ℝ) - t) * D19.ca1, D19.cp1 + ((1151672305271 / 250000000000 : ℝ) - t) * D19.sa1)
  else if t ≤ (1238442956531 / 250000000000 : ℝ) then (Real.sin (t - (990011696287 / 500000000000 : ℝ)), Real.cos (t - (990011696287 / 500000000000 : ℝ)))
  else if t ≤ (1280204806931 / 250000000000 : ℝ) then (D19.sp2 - (t - (1238442956531 / 250000000000 : ℝ)) * D19.ca2, D19.cp2 + (t - (1238442956531 / 250000000000 : ℝ)) * D19.sa2)
  else if t ≤ (1321966657331 / 250000000000 : ℝ) then (D19.sp2 - ((1321966657331 / 250000000000 : ℝ) - t) * D19.ca2, D19.cp2 + ((1321966657331 / 250000000000 : ℝ) - t) * D19.sa2)
  else (Real.sin (min (t - (1157059097887 / 500000000000 : ℝ)) Real.pi), Real.cos (min (t - (1157059097887 / 500000000000 : ℝ)) Real.pi))

/-- First leg of the baseline `D19.path`: for `h : t ≤ 1` the robot travels the deployment segment `OI` from `O = (0, 0)` to `I = (0, 1)`, so `D19.path t = (0, t)`. -/
private theorem D19.path_1 {t : ℝ} (h : t ≤ 1) : D19.path t = (0, t) := by
  simp only [D19.path, ite_eq_left h]

/-- Second leg of the baseline `D19.path`: for `1 ≤ t ≤ 362666582851 / 100000000000` the robot travels the arc `IC₁`, so `D19.path t = (Real.sin (t - 1), Real.cos (t - 1))`, at arc distance `t - 1` from `I`. -/
private theorem D19.path_2 {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ (362666582851 / 100000000000 : ℝ)) :
    D19.path t = (Real.sin (t - 1), Real.cos (t - 1)) := by
  rcases h1.eq_or_lt with h | h
  · subst h
    unfold D19.path
    rw [ite_eq_left le_rfl]
    simp only [Prod.mk.injEq]
    constructor <;> norm_num
  · unfold D19.path
    rw [ite_eq_right (not_le.2 (by linarith)), ite_eq_left h2]

/-- Third leg of the baseline `D19.path`: for `362666582851 / 100000000000 ≤ t ≤ 4116677524797 / 1000000000000` the robot travels the first cut outward from `C₁ = (D19.sp1, D19.cp1)` in the direction `(-D19.ca1, D19.sa1)`, so `D19.path t = (D19.sp1 - (t - 362666582851 / 100000000000) * D19.ca1, D19.cp1 + (t - 362666582851 / 100000000000) * D19.sa1)`. -/
private theorem D19.path_3 {t : ℝ} (h1 : (362666582851 / 100000000000 : ℝ) ≤ t) (h2 : t ≤ (4116677524797 / 1000000000000 : ℝ)) :
    D19.path t = (D19.sp1 - (t - (362666582851 / 100000000000 : ℝ)) * D19.ca1, D19.cp1 + (t - (362666582851 / 100000000000 : ℝ)) * D19.sa1) := by
  rcases h1.eq_or_lt with h | h
  · subst h
    unfold D19.path
    rw [ite_eq_right (by norm_num)]
    rw [ite_eq_left le_rfl]
    simp only [Prod.mk.injEq, D19.sp1, D19.cp1]
    constructor <;> norm_num
  · unfold D19.path
    rw [ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_left h2]

/-- Fourth leg of the baseline `D19.path`: for `4116677524797 / 1000000000000 ≤ t ≤ 1151672305271 / 250000000000` the robot returns along the first cut from `P₁` back to `C₁` in the opposite direction, so `D19.path t = (D19.sp1 - (1151672305271 / 250000000000 - t) * D19.ca1, D19.cp1 + (1151672305271 / 250000000000 - t) * D19.sa1)`. -/
private theorem D19.path_4 {t : ℝ} (h1 : (4116677524797 / 1000000000000 : ℝ) ≤ t) (h2 : t ≤ (1151672305271 / 250000000000 : ℝ)) :
    D19.path t = (D19.sp1 - ((1151672305271 / 250000000000 : ℝ) - t) * D19.ca1, D19.cp1 + ((1151672305271 / 250000000000 : ℝ) - t) * D19.sa1) := by
  rcases h1.eq_or_lt with h | h
  · subst h
    unfold D19.path
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    rw [ite_eq_left le_rfl]
    simp only [Prod.mk.injEq]
    constructor <;> norm_num
  · unfold D19.path
    rw [ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_left h2]

/-- Fifth leg of the baseline `D19.path`: for `1151672305271 / 250000000000 ≤ t ≤ 1238442956531 / 250000000000` the robot travels the arc `C₁C₂`, so `D19.path t = (Real.sin (t - 990011696287 / 500000000000), Real.cos (t - 990011696287 / 500000000000))`, at arc distance `t - 990011696287 / 500000000000` from `I`. -/
private theorem D19.path_5 {t : ℝ} (h1 : (1151672305271 / 250000000000 : ℝ) ≤ t) (h2 : t ≤ (1238442956531 / 250000000000 : ℝ)) :
    D19.path t = (Real.sin (t - (990011696287 / 500000000000 : ℝ)), Real.cos (t - (990011696287 / 500000000000 : ℝ))) := by
  rcases h1.eq_or_lt with h | h
  · subst h
    unfold D19.path
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    rw [ite_eq_left le_rfl]
    simp only [Prod.mk.injEq, D19.sp1, D19.cp1]
    constructor <;> norm_num
  · unfold D19.path
    rw [ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_left h2]

/-- Sixth leg of the baseline `D19.path`: for `1238442956531 / 250000000000 ≤ t ≤ 1280204806931 / 250000000000` the robot travels the second cut outward from `C₂ = (D19.sp2, D19.cp2)` in the direction `(-D19.ca2, D19.sa2)`, so `D19.path t = (D19.sp2 - (t - 1238442956531 / 250000000000) * D19.ca2, D19.cp2 + (t - 1238442956531 / 250000000000) * D19.sa2)`. -/
private theorem D19.path_6 {t : ℝ} (h1 : (1238442956531 / 250000000000 : ℝ) ≤ t) (h2 : t ≤ (1280204806931 / 250000000000 : ℝ)) :
    D19.path t = (D19.sp2 - (t - (1238442956531 / 250000000000 : ℝ)) * D19.ca2, D19.cp2 + (t - (1238442956531 / 250000000000 : ℝ)) * D19.sa2) := by
  rcases h1.eq_or_lt with h | h
  · subst h
    unfold D19.path
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    rw [ite_eq_left le_rfl]
    simp only [Prod.mk.injEq, D19.sp2, D19.cp2]
    constructor <;> norm_num
  · unfold D19.path
    rw [ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_left h2]

/-- Seventh leg of the baseline `D19.path`: for `1280204806931 / 250000000000 ≤ t ≤ 1321966657331 / 250000000000` the robot returns along the second cut from `P₂` back to `C₂` in the opposite direction, so `D19.path t = (D19.sp2 - (1321966657331 / 250000000000 - t) * D19.ca2, D19.cp2 + (1321966657331 / 250000000000 - t) * D19.sa2)`. -/
private theorem D19.path_7 {t : ℝ} (h1 : (1280204806931 / 250000000000 : ℝ) ≤ t) (h2 : t ≤ (1321966657331 / 250000000000 : ℝ)) :
    D19.path t = (D19.sp2 - ((1321966657331 / 250000000000 : ℝ) - t) * D19.ca2, D19.cp2 + ((1321966657331 / 250000000000 : ℝ) - t) * D19.sa2) := by
  rcases h1.eq_or_lt with h | h
  · subst h
    unfold D19.path
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    rw [ite_eq_left le_rfl]
    simp only [Prod.mk.injEq]
    constructor <;> norm_num
  · unfold D19.path
    rw [ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_left h2]

/-- Final leg of the baseline `D19.path`: for `1321966657331 / 250000000000 ≤ t` (with no upper bound on `t`) the robot travels the arc `C₂I'` and then waits at `I'`, so `D19.path t = (Real.sin (min (t - 1157059097887 / 500000000000) Real.pi), Real.cos (min (t - 1157059097887 / 500000000000) Real.pi))`; the `min` with `Real.pi` freezes the point at `I'` once the arc is complete. -/
private theorem D19.path_8 {t : ℝ} (h1 : (1321966657331 / 250000000000 : ℝ) ≤ t) :
    D19.path t = (Real.sin (min (t - (1157059097887 / 500000000000 : ℝ)) Real.pi), Real.cos (min (t - (1157059097887 / 500000000000 : ℝ)) Real.pi)) := by
  rcases h1.eq_or_lt with h | h
  · subst h
    unfold D19.path
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    rw [ite_eq_left le_rfl]
    have hpi := C20.pi_b
    rw [min_eq_left (show (1321966657331 / 250000000000 : ℝ) - (1157059097887 / 500000000000 : ℝ) ≤ Real.pi by norm_num; linarith)]
    simp only [Prod.mk.injEq, D19.sp2, D19.cp2]
    constructor <;> norm_num
  · unfold D19.path
    rw [ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 (by linarith))]

/-- The point of the baseline of robot `0` at time `t`. -/
noncomputable def D19.Q (t : ℝ) : DiskPoint := C20.pt (D19.path t).1 (D19.path t).2

/-- Unit speed of the baseline `D19.Q` on the deployment interval `[0, 1]`: for `s t` with `0 ≤ s ≤ t ≤ 1`, `dist (D19.Q s) (D19.Q t) ≤ t - s`, since on this interval `D19.path` is the vertical segment `(0, t)` by `D19.path_1`. -/
private theorem D19.lip_1 : PathLip D19.Q 0 1 := by
  intro s t _ hst ht
  rw [D19.Q, D19.Q, D19.path_1 (hst.trans ht), D19.path_1 ht]
  exact C20.pt_dist_le (by linarith) (by ring_nf; nlinarith)

/-- Unit speed of the baseline `D19.Q` on the arc `IC₁`: for `s t` with `1 ≤ s ≤ t ≤ 362666582851 / 100000000000`, `dist (D19.Q s) (D19.Q t) ≤ t - s`. On this interval `D19.path` is `(Real.sin (t - 1), Real.cos (t - 1))` by `D19.path_2`, and the chord is at most the arc, via `C20.arc_sq`. -/
private theorem D19.lip_2 : PathLip D19.Q 1 (362666582851 / 100000000000 : ℝ) := by
  intro s t hs hst ht
  rw [D19.Q, D19.Q, D19.path_2 hs (hst.trans ht), D19.path_2 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  have := C20.arc_sq (s - 1) (t - 1)
  have e : (s - 1 - (t - 1)) ^ 2 = (t - s) ^ 2 := by ring
  linarith

/-- Unit speed of the baseline `D19.Q` on the first cut outward, from `C₁` toward `P₁`: for `s t` with `362666582851 / 100000000000 ≤ s ≤ t ≤ 4116677524797 / 1000000000000`, `dist (D19.Q s) (D19.Q t) ≤ t - s`. On this interval `D19.path` moves linearly in the direction `(-D19.ca1, D19.sa1)` by `D19.path_3`, so the squared distance is `(t - s)² · D19.ac1`, with `D19.ac1` the squared length of that direction. -/
private theorem D19.lip_3 : PathLip D19.Q (362666582851 / 100000000000 : ℝ) (4116677524797 / 1000000000000 : ℝ) := by
  intro s t hs hst ht
  rw [D19.Q, D19.Q, D19.path_3 hs (hst.trans ht), D19.path_3 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  linear_combination (t - s) ^ 2 * D19.ac1

/-- Unit speed of the baseline `D19.Q` on the first cut back, from `P₁` toward `C₁`: for `s t` with `4116677524797 / 1000000000000 ≤ s ≤ t ≤ 1151672305271 / 250000000000`, `dist (D19.Q s) (D19.Q t) ≤ t - s`. On this interval `D19.path` moves linearly in the opposite direction by `D19.path_4`, so as in `D19.lip_3` the squared distance is `(t - s)² · D19.ac1`. -/
private theorem D19.lip_4 : PathLip D19.Q (4116677524797 / 1000000000000 : ℝ) (1151672305271 / 250000000000 : ℝ) := by
  intro s t hs hst ht
  rw [D19.Q, D19.Q, D19.path_4 hs (hst.trans ht), D19.path_4 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  linear_combination (t - s) ^ 2 * D19.ac1

/-- Unit speed of the baseline `D19.Q` on the arc `C₁C₂`: for `s t` with `1151672305271 / 250000000000 ≤ s ≤ t ≤ 1238442956531 / 250000000000`, `dist (D19.Q s) (D19.Q t) ≤ t - s`. On this interval `D19.path` is `(Real.sin (t - 990011696287 / 500000000000), Real.cos (t - 990011696287 / 500000000000))` by `D19.path_5`, and the chord is at most the arc, via `C20.arc_sq`. -/
private theorem D19.lip_5 : PathLip D19.Q (1151672305271 / 250000000000 : ℝ) (1238442956531 / 250000000000 : ℝ) := by
  intro s t hs hst ht
  rw [D19.Q, D19.Q, D19.path_5 hs (hst.trans ht), D19.path_5 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  have := C20.arc_sq (s - (990011696287 / 500000000000 : ℝ)) (t - (990011696287 / 500000000000 : ℝ))
  have e : (s - (990011696287 / 500000000000 : ℝ) - (t - (990011696287 / 500000000000 : ℝ))) ^ 2 = (t - s) ^ 2 := by ring
  linarith

/-- Unit speed of the baseline `D19.Q` on the second cut outward, from `C₂` toward `P₂`: for `s t` with `1238442956531 / 250000000000 ≤ s ≤ t ≤ 1280204806931 / 250000000000`, `dist (D19.Q s) (D19.Q t) ≤ t - s`. On this interval `D19.path` moves linearly in the direction `(-D19.ca2, D19.sa2)` by `D19.path_6`, so the squared distance is `(t - s)² · D19.ac2`, with `D19.ac2` the squared length of that direction. -/
private theorem D19.lip_6 : PathLip D19.Q (1238442956531 / 250000000000 : ℝ) (1280204806931 / 250000000000 : ℝ) := by
  intro s t hs hst ht
  rw [D19.Q, D19.Q, D19.path_6 hs (hst.trans ht), D19.path_6 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  linear_combination (t - s) ^ 2 * D19.ac2

/-- Unit speed of the baseline `D19.Q` on the second cut back, from `P₂` toward `C₂`: for `s t` with `1280204806931 / 250000000000 ≤ s ≤ t ≤ 1321966657331 / 250000000000`, `dist (D19.Q s) (D19.Q t) ≤ t - s`. On this interval `D19.path` moves linearly in the opposite direction by `D19.path_7`, so as in `D19.lip_6` the squared distance is `(t - s)² · D19.ac2`. -/
private theorem D19.lip_7 : PathLip D19.Q (1280204806931 / 250000000000 : ℝ) (1321966657331 / 250000000000 : ℝ) := by
  intro s t hs hst ht
  rw [D19.Q, D19.Q, D19.path_7 hs (hst.trans ht), D19.path_7 (hs.trans hst) ht]
  refine C20.pt_dist_le (by linarith) ?_
  linear_combination (t - s) ^ 2 * D19.ac2

/-- Unit speed of the baseline `D19.Q` from `1321966657331 / 250000000000` onward, on the arc `C₂I'` and then waiting at `I'`: for `s t` with `1321966657331 / 250000000000 ≤ s ≤ t` (no upper bound on `t`), `dist (D19.Q s) (D19.Q t) ≤ t - s`. On this interval `D19.path` is given by `D19.path_8` with the arc angle capped by `min · Real.pi`; the chord is at most the arc, via `C20.arc_sq`, and the cap changes the angle by at most `t - s`, via `C20.min_lip`. -/
private theorem D19.lip_8 : PathLipI D19.Q (1321966657331 / 250000000000 : ℝ) := by
  intro s t hs hst
  rw [D19.Q, D19.Q, D19.path_8 hs, D19.path_8 (hs.trans hst)]
  refine C20.pt_dist_le (by linarith) ?_
  have h1 := C20.arc_sq (min (s - (1157059097887 / 500000000000 : ℝ)) Real.pi) (min (t - (1157059097887 / 500000000000 : ℝ)) Real.pi)
  have h2 := C20.min_lip (c := (1157059097887 / 500000000000 : ℝ)) (d := Real.pi) hst
  have h3 : (min (s - (1157059097887 / 500000000000 : ℝ)) Real.pi - min (t - (1157059097887 / 500000000000 : ℝ)) Real.pi) ^ 2 ≤ (t - s) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

/-- Unit speed of the baseline `D19.Q` from time `0` onward: for `s t` with `0 ≤ s ≤ t` (no upper bound on `t`), `dist (D19.Q s) (D19.Q t) ≤ t - s`. Assembled by gluing the leg estimates `D19.lip_1` through `D19.lip_7` with `PathLip.glue` and then the unbounded final leg `D19.lip_8` with `PathLip.glueI`. -/
private theorem D19.lipI_0 : PathLipI D19.Q 0 :=
  (D19.lip_1.glue (D19.lip_2.glue (D19.lip_3.glue (D19.lip_4.glue (D19.lip_5.glue
    (D19.lip_6.glue D19.lip_7)))))).glueI D19.lip_8

/-- The two baselines: robot `0` explores clockwise, robot `1` is its reflection in `II'`. -/
noncomputable def D19.base (i : Fin 2) (t : ℝ) : DiskPoint :=
  C20.pt ((if i = 0 then 1 else -1) * (D19.path t).1) (D19.path t).2

/-- Unit speed of the baseline `D19.base i` of robot `i : Fin 2`: `MobilityMatters.Search.SpeedBounded 1 (D19.base i)`, i.e. for `0 ≤ s ≤ t`, `dist (D19.base i s) (D19.base i t) ≤ 1 * (t - s)`. Robot `1` is the reflection of robot `0` in the `y`-axis, which preserves distances (`mirror_dist`), so this reduces to `D19.lipI_0` for `D19.Q`. -/
private theorem D19.base_speed (i : Fin 2) : MobilityMatters.Search.SpeedBounded 1 (D19.base i) := by
  intro s t hs hst
  rw [show dist (D19.base i s) (D19.base i t) = dist (D19.Q s) (D19.Q t) from
    mirror_dist D19.path i s t, one_mul]
  exact D19.lipI_0 s t hs hst

/-- Deployment of the baseline `D19.base i` of robot `i : Fin 2`: `D19.base i 0 = 0`, the origin `O`. At time `0`, `D19.path 0 = (0, 0)` by `D19.path_1`, so the sign factor in `D19.base` multiplies the first coordinate `0` and `C20.pt 0 0 = 0`. -/
private theorem D19.base_start (i : Fin 2) : D19.base i 0 = 0 := by
  rw [D19.base, D19.path_1 (by norm_num)]
  simp [C20.pt_zero]

/-- A cut stays in the disk: `|C + u w|² = 1 - 2u sin(p - α) + u² ≤ 1` for `0 ≤ u ≤ d ≤ 2 sin(p - α)`. -/
private theorem D19.cut_norm {sp cp ca sa X Y K d u : ℝ} (hp : sp ^ 2 + cp ^ 2 = 1) (ha : sa ^ 2 + ca ^ 2 = 1)
    (hX : X = sp * ca) (hY : Y = cp * sa) (hK : K ≤ X - Y) (hd : d ≤ 2 * K) (hu0 : 0 ≤ u)
    (hu1 : u ≤ d) : (sp - u * ca) ^ 2 + (cp + u * sa) ^ 2 ≤ 1 := by
  have key : (sp - u * ca) ^ 2 + (cp + u * sa) ^ 2 = 1 - 2 * u * (X - Y) + u ^ 2 := by
    rw [hX, hY]; linear_combination hp + u ^ 2 * ha
  rw [key]
  nlinarith [mul_nonneg hu0 (sub_nonneg.2 hu1), mul_nonneg hu0 (sub_nonneg.2 hK)]

/-- The baseline `D19.path t` stays in the closed unit disk for every `t` with `ht : 0 ≤ t`: `(D19.path t).1 ^ 2 + (D19.path t).2 ^ 2 ≤ 1`. Checked leg by leg: the deployment segment and the arcs by `Real.sin_sq_add_cos_sq` (through `D19.path_1`, `D19.path_2`, `D19.path_5`, `D19.path_8`), and the four cut legs by `D19.cut_norm` (through `D19.path_3`, `D19.path_4`, `D19.path_6`, `D19.path_7`). -/
private theorem D19.path_norm {t : ℝ} (ht : 0 ≤ t) : (D19.path t).1 ^ 2 + (D19.path t).2 ^ 2 ≤ 1 := by
  have hX1 := D19.X1_b; have hY1 := D19.Y1_b; have hX2 := D19.X2_b; have hY2 := D19.Y2_b
  rcases le_total t 1 with h1 | h1
  · rw [D19.path_1 h1]; simp only; nlinarith
  rcases le_total t (362666582851 / 100000000000 : ℝ) with h2 | h2
  · rw [D19.path_2 h1 h2]; simp only; nlinarith [Real.sin_sq_add_cos_sq (t - 1)]
  rcases le_total t (4116677524797 / 1000000000000 : ℝ) with h3 | h3
  · rw [D19.path_3 h2 h3]
    exact D19.cut_norm D19.pc1 D19.ac1 rfl rfl (K := (1873382685397467 / 2000000000000000 : ℝ)) (d := (490011696287 / 1000000000000 : ℝ)) (by linarith) (by norm_num)
      (by linarith) (by linarith)
  rcases le_total t (1151672305271 / 250000000000 : ℝ) with h4 | h4
  · rw [D19.path_4 h3 h4]
    exact D19.cut_norm D19.pc1 D19.ac1 rfl rfl (K := (1873382685397467 / 2000000000000000 : ℝ)) (d := (490011696287 / 1000000000000 : ℝ)) (by linarith) (by norm_num)
      (by linarith) (by linarith)
  rcases le_total t (1238442956531 / 250000000000 : ℝ) with h5 | h5
  · rw [D19.path_5 h4 h5]; simp only; nlinarith [Real.sin_sq_add_cos_sq (t - (990011696287 / 500000000000 : ℝ))]
  rcases le_total t (1280204806931 / 250000000000 : ℝ) with h6 | h6
  · rw [D19.path_6 h5 h6]
    exact D19.cut_norm D19.pc2 D19.ac2 rfl rfl (K := (334792972812873773 / 1000000000000000000 : ℝ)) (d := (52202313 / 312500000 : ℝ)) (by linarith) (by norm_num)
      (by linarith) (by linarith)
  rcases le_total t (1321966657331 / 250000000000 : ℝ) with h7 | h7
  · rw [D19.path_7 h6 h7]
    exact D19.cut_norm D19.pc2 D19.ac2 rfl rfl (K := (334792972812873773 / 1000000000000000000 : ℝ)) (d := (52202313 / 312500000 : ℝ)) (by linarith) (by norm_num)
      (by linarith) (by linarith)
  · rw [D19.path_8 h7]; simp only
    nlinarith [Real.sin_sq_add_cos_sq (min (t - (1157059097887 / 500000000000 : ℝ)) Real.pi)]

/-- The baseline `D19.base i` of robot `i : Fin 2` stays in the unit disk at every time `t` with `ht : 0 ≤ t`: `D19.base i t ∈ MobilityMatters.Search.unitDisk`. The sign factor `(if i = 0 then 1 else -1)` squares to `1` (`C20.sgn_sq`), so the squared norm of `D19.base i t` equals that of `D19.path t`, which is at most `1` by `D19.path_norm`; membership then follows from `C20.pt_mem`. -/
private theorem D19.base_inside (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) :
    D19.base i t ∈ MobilityMatters.Search.unitDisk := by
  apply C20.pt_mem
  have := C20.sgn_sq i
  have h := D19.path_norm ht
  calc ((if i = 0 then (1:ℝ) else -1) * (D19.path t).1) ^ 2 + (D19.path t).2 ^ 2
      = ((if i = 0 then (1:ℝ) else -1)) ^ 2 * (D19.path t).1 ^ 2 + (D19.path t).2 ^ 2 := by ring
    _ ≤ 1 := by rw [this, one_mul]; exact h

/-! ### Bernstein certificates of the polynomial bounds -/

private theorem D19.certO1 {v : ℝ} (h0 : (31491582851 / 50000000000 : ℝ) ≤ v) (h1 : v ≤ (804927524797 / 500000000000 : ℝ)) :
    (-2655058222965283 / 1000000000000000 : ℝ) + (1060142828790719 / 1000000000000000 : ℝ) * v + ((733710684597377 / 500000000000000 : ℝ) + (-383022221559489 / 500000000000000 : ℝ) * v) * C20.Us13 v + ((1072752753825957 / 500000000000000 : ℝ) + (-642787609686539 / 1000000000000000 : ℝ) * v) * C20.Uc12 v + (26032620900100919559507 / 62500000000000000000000000000 : ℝ) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (145210597653866833257345752767521293688207859343035704106085311603697547904172363818093469242472784440902304848939655174135123888374157495489808397644001676486534925889727 / 204664506093270090288344962799320738546158844471053505089893667274422179971353470102212507423916061915616208251227050092020025416032690472446407104452704681115272121351808000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (457719523806892195572939665927884053594625886688065621841605736581862428145720536481149891236804506686671797677808728787753052736071574526451214888817884665374544716275463227 / 2387752571088151053364024565992075283038519852162290892715426118201592099665790484525812586612354055682189096264315584406900296520381388845208082885281554613011508082437760000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (6296390692238654409779463816558697201794395130918713017900552507656733788595382132846549036572007278186394637883669766892722179001666469258920222324325358972095252085124201401 / 1574342354563616079141115098456313373431991111315796192999182055957093692087334385401634672491662014735509294240208077630923272431020695941895439265020805239348247087321600000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (899400667225652962642937994113904130017157823415420804122319599456516429598545236427620412931707383301334763464326392903674961178965062610900209485308649985626202717233885556529 / 27550991204863281384969514222985484035059844448026433377485685979249139611528351744528606768604085257871412649203641358541157267542862178983170187137864091688594324028128000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (553244668914721945683476848708844245273513901010885847994359939084702425890899065460318311197718634271315332104266098203978021874536101685485438458117468382246649253651193056669 / 3710571206042192779120473296024981014822874673134873182152954340639614762495400908354021113616711819241941097535843954012277073069745748011201372005099540968160851720960000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (220306029661249234453988669983127636915034323684391207718735185080895245077599512208480388161478674982246041779100589628252701232014864937313173673009692872093226217230167302013361 / 500927112815696025181263894963372437001088080873207879590648835986347992936879122627792850338256095597662048167338933791657404864415675981512185220688438030701714982329600000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (3005554323503603719911343185606286452755690365702019835616915224717617027120328315238717550913245099274479377198478686178782818002033007543732437978329198184593089189459518130666767 / 3339514085437973501208425966422482913340587205821385863937658906575653286245860817518619002255040637317746987782259558611049365762771173210081234804589586871344766548864000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (1847050400923870198631781192154294343854024091802319365373862139750009076829100702072666526248821629585440668953474949826227786578533627888819728905247076349578088982069607892676269 / 1391464202265822292170177486009367880558578002425577443307357877739855535935775340632757917606266932215727911575941482754603902401154655504200514501912327863060319395360000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (479998264295769145312531426655562565555176168942850789449054559277865499198895902525797070702419899084964542409930532225525201116826799937938796634116072845095570457634986628050946703 / 333951408543797350120842596642248291334058720582138586393765890657565328624586081751861900225504063731774698778225955861104936576277117321008123480458958687134476654886400000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (820879554580913186645522814969410406106750913159597978271560813093322903654307835411720006404315224327909701162221352121030874678547453861670632181300175070137134006304117914860701063 / 715610161165280035973234135661960624287268686961725542272355479980497132766970175182561214768937279425231497381912762559510578377736679973588836029554911472431021403328000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (22315343693712777041180034198018646283507095551381868171844266561269485736030245384560895450877115839086554704140752042211270824517131986519075018045876911606513312633523124678023317509 / 33395140854379735012084259664224829133405872058213858639376589065756532862458608175186190022550406373177469877822595586110493657627711732100812348045895868713447665488640000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (69300811869826592341635970374790182765003750296302226044458874700870954430539983910036348191313969433115036169824212714514838777317717880787422109955862767827265103235880143493834294579 / 250463556407848012590631947481686218500544040436603939795324417993173996468439561313896425169128047798831024083669466895828702432207837990756092610344219015350857491164800000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (773650535616367828908127192347771985359710635797277067169523330350720802402509135954396304937535054037170410394204896081182426129535682747627587238754968065159141642373957618879561158413 / 10018542256313920503625277899267448740021761617464157591812976719726959858737582452555857006765121911953240963346778675833148097288313519630243704413768760614034299646592000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (942967472051257995974571748465652655769250055522347910729486649280733015173817614509569487296627843324087349076824262781174236311106543209861308841757714224451750331930774507381851413979 / 72356138517822759192849229272487129789046056126130027051982609642472487868660317712903411715525880475217851401948957103239402924860042086218426754099441048879136608558720000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (13090398256235062842120055547225561382585559611360812232065436876357070673905747790920591744603595840045520357719969475595283631225012434000952380068509573206357010729098097111015437373131 / 13024104933208096654712861269047683362028290102703404869356869735645047816358857188322614108794658485539213252350812278583092526474807575519316815737899388798244589540569600000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


private theorem D19.certB1 {v : ℝ} (h0 : (551714211421 / 1000000000000 : ℝ) ≤ v) (h1 : v ≤ (382934400999 / 250000000000 : ℝ)) :
    (510967680604503 / 250000000000000 : ℝ) + (-1953502121615281 / 1000000000000000 : ℝ) * v + ((1407579934083599 / 1000000000000000 : ℝ) + (-383022221559489 / 500000000000000 : ℝ) * v) * C20.Us13 v + ((-16369473293133 / 7812500000000 : ℝ) + (642787609686539 / 1000000000000000 : ℝ) * v) * C20.Uc12 v + (156608377255935093575983 / 781250000000000000000000000000 : ℝ) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (124411276784579771340749916195210184660459962122508449285540397542213396545792867596151097600143171223345651847285738265573916201352280165607842670241957711687081199995456047524459518732409 / 2347256287516027443783115470195183623263533037254395370593220765683591616990562107423305482928083178678411786400478768582479022872932826918130800247145017147064208984375000000000000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (21745322585398313383771383462073980075168081610645606609077492401661784510405592967212864248859586455308995158410438603520771765811332274709195580185770403892568571713803727810328315274962397 / 293407035939503430472889433774397952907941629656799421324152595710448952123820263427913185366010397334801473300059846072809877859116603364766350030893127143383026123046875000000000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (6032063129494686187404654364175435275190402368638538453670072836561768009857641895652593985916875784722732643594758822597897474880676682579791965064816391691513782296155042028318228406591181 / 3761628665891069621447300433005101960358226021241018222104520457826268616972054659332220325205261504292326580769998026574485613578417991855978846549911886453628540039062500000000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (468083336837653329756320316617443104787568004229013476180622973232720192411618107095362369116460895880833290355977420775968973723404657225339149812410291455221245857579198665673262840093777 / 33585970231170264477208039580402696074627018046794805554504646944877398365821916601180538617904120574038630185446410951557907264093017784428382558481356129050254821777343750000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (1463194063657334571088438663615184819615314922756015359110480911012006141899334760870545916093688500821309912421565802263968416825581447883716068984520237860651084393565394667747535181528341 / 21372890147108350121859661551165352047489920575233058080139320783103798960068492382569433665938985819842764663465897878264122804422829499181697991760862991213798522949218750000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (582283997654998919508160786318763173714664325423845155142752237724541175467558902256124559953779934950087210561812243246835745869187522482649351720589904476731042224529268085601739405102479 / 2671611268388543765232457693895669005936240071904132260017415097887974870008561547821179208242373227480345582933237234783015350552853687397712248970107873901724815368652343750000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (71525578273036194213956301874609058025592872897429064726243816007439452676034746421888546375226818921155806879942375529944975303070525032666661336143833181319841468882609729245927306054367 / 148422848243807986957358760771981611440902226216896236667634172104887492778253419323398844902354068193352532385179846376834186141825204855428458276117104105651378631591796875000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (3562387565419234695156956667867613130030564640246093591113310332279217759950826784682622401139480810619814223354490329578499955867733187188716765515440364564732056558036405345572748200139 / 4638214007618999592417461274124425357528194569278007395863567878277734149320419353856213903198564631042266637036870199276068316932037651732139321128659503301605582237243652343750000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (2778394627457002371357050979231778710484768329268575306921484571033237201720221830382484233138814559676336731280325104065278122283382681328117538475381801276316716470590728976044202536829 / 3092142671745999728278307516082950238352129712852004930575711918851822766213612902570809268799043087361511091357913466184045544621358434488092880752439668867737054824829101562500000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (299421050943156759328958736691286907096070079037771773449354894488927830202527055743950174493579981542926039844030984988888614570979413730909767736185301135888226399442393622959417271917 / 386517833968249966034788439510368779794016214106500616321963989856477845776701612821351158599880385920188886419739183273005693077669804311011610094054958608467131853103637695312500000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (13459109914642760255027179665932309894927791632782159573290585204359684214455085257887153264801504763336363708465218048938520602310258190131590035610583495227006159726285294698386533489 / 27608416712017854716770602822169198556715443864750044022997427846891274698335829487239368471420027565727777601409941662357549505547843165072257863861068472033366560935974121093750000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (28982253473794533158108774393752135165294698640786596204935474168356232565627341107817138137318868377908428739048360138862251725626666302076114529925106697696856210948176141821054746037 / 132865505426585925824458526081689268054193073599109586860675121513164259485741179407339460768708882660064929706785344250095706995448995231910240969831392021660576574504375457763671875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (2915382366699132887228576459683103538621403988577202003383901622105826811112703985499996013468942207168763363360375922209716460276923366892032660455046860325961681889364243954292740901 / 44288501808861975274819508693896422684731024533036528953558373837721419828580393135779820256236294220021643235595114750031902331816331743970080323277130673886858858168125152587890625 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (6922845028284271691217924273529669150155374130139250013286212742569575111087865904234495016330283879489374356875909892938175976285767208132949680931497019707999429020558158630403048952 / 575750523515205678572653613020653494901503318929474876396258859890378457771545110765137663331071824860281362062736491750414730313612312671611044202602698760529165156185626983642578125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (82668756843145067158368342968827534539306795724397910957631998525819582991143094773575806300504641295258634112965304266903211584352705618796065422046126463113372480049031554857475024 / 82250074787886525510379087574379070700214759847067839485179837127196922538792158680733951904438832122897337437533784535773532901944616095944434886086099822932737879455089569091796875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


private theorem D19.certO2 {v : ℝ} (h0 : (100695518143 / 200000000000 : ℝ) ≤ v) (h1 : v ≤ (12873170627 / 25000000000 : ℝ)) :
    (1831996651274937 / 1000000000000000 : ℝ) + (-167467600529837 / 500000000000000 : ℝ) * v + ((-490877099798993 / 1000000000000000 : ℝ) + (98497946348921 / 100000000000000 : ℝ) * v) * C20.Us13 v + ((-2855108574679 / 1562500000000 : ℝ) + (-17267152777603 / 100000000000000 : ℝ) * v) * C20.Uc12 v + (13619842023203988693 / 78125000000000000000000000000 : ℝ) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (100882552230870604621191250258311027626109962007168307349861827568838325387363935656937201653167243395407104004303685798469509714121834931054900515758394331632003526368230126252661 / 6168474967663976148824905266310756273675186718528156858363697580495547463400622587203993258616842004330898092889712482971560980658534443520000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (82186108101904802926895882792022258039347760551884289332706424065283292243531532760979534158691896913546219463358122139834465468419381514315379246867716547517279488253826099452903 / 385529685478998509301556579144422267104699169908009803647731098780971716462538911700249578663552625270681130805607030185722561291158402720000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (9509892122498230453848590927938405612123471908836189616396278460740701525522503771987247227701010673689009678389827897707325902747904982717541615761640229104306757622491608952267 / 7414032413057663640414549598931197444321137882846342377840982668864840701202671378850953435837550485974637130877058272802356947906892360000000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (1092989537998229079121244328781484177128961706825492944019795892623171772092080650591606829841044024319007274315881782878360426338882703951174680617536533409180957803469395128863 / 231688512908051988762954674966599920135035558838948199307530708402026271912583480589092294869923452686707410339908071025073654622090386250000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (1370761113152656783698791675066830092529501676092723672375521210092325742610022484091983442788632152137781014420755274931994041551297415461017727464501099998015938299888683867777 / 115844256454025994381477337483299960067517779419474099653765354201013135956291740294546147434961726343353705169954035512536827311045193125000000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (154776804096408836675311304110539765608058353796113368288251145039211003317566010177418434778485312333532193612171583052662522598290308245273964714892943113713202962711540672253 / 7240266028376624648842333592706247504219861213717131228360334637563320997268233768409134214685107896459606573122127219533551706940324570312500000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (2467010721618336035013616436389128157684741090754293786436666080390730164848415626148381550704835264866606375757654084107235585249937327618492174775339275884882890028174875631 / 86193643194959817248123018960788660764522157306156324147146840923372869015098021052489693031965570195947697299072943089685139368337197265625000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (271144100182791740792316330105470886988679128888658997845972272390606980794394161660306564808537250704836866637651274734754126308696583452981074527683480161180906523514241459 / 9427429724448730011513455198836259771119610955360847953594185725993907548526346052616060175371234240181779392086103150434312118411880950927734375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (204563871855982119452041105952364632355119583151618651512555248879922914447644387488471489313650359287757589477417004021548551709299653169924372650549958064916675313048475857 / 9427429724448730011513455198836259771119610955360847953594185725993907548526346052616060175371234240181779392086103150434312118411880950927734375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (343535413674481172406675360004933905628103421147499793799572524345334523393459397603866241535382536608860730083682191308980490298945293760055864805676013007737924528711925968 / 28282289173346190034540365596508779313358832866082543860782557177981722645579038157848180526113702720545338176258309451302936355235642852783203125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (138862649341490013917237794208973139831139090742267248935925624791561663927666695289878620764914412590255976019051238284246930731378037465829142726878391959081626420431558208 / 28282289173346190034540365596508779313358832866082543860782557177981722645579038157848180526113702720545338176258309451302936355235642852783203125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (423395025088265081993296822555239457377389041686956597435974114684232630281491450150252992110220707535371430506123677806003756178589773077328200484113767298097259109973469184 / 311105180906808090379944021561596572446947161526907982468608128957798949101369419736329985787250729925998719938841403964332299907592071380615234375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (72726084697778157112250588108295559590859119914009048568140813922603367825465156976370417336856491539661122139358761554884783507919385283998288895808567351763974595736113152 / 311105180906808090379944021561596572446947161526907982468608128957798949101369419736329985787250729925998719938841403964332299907592071380615234375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (11284197672233139853017211727100920271592286384585314329401471745442013287949117300322539537475243336081016617776077332908804979365620792919001687312218482726780380898852864 / 577766764541215024991324611471536491687187585692829110298843668064483762616828922367469973604894212719711908457848321648045699828385275421142578125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (125604798707343977312026618043252075167421352885078776295497191224793116506496693584189824165081104972782102938960988150430260004697975432969691093242727649445570064678912 / 577766764541215024991324611471536491687187585692829110298843668064483762616828922367469973604894212719711908457848321648045699828385275421142578125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


private theorem D19.certB2 {v : ℝ} (h0 : (33876557503 / 200000000000 : ℝ) ≤ v) (h1 : v ≤ (125869397679 / 250000000000 : ℝ)) :
    (1000454461686709 / 500000000000000 : ℝ) + (-335213171746163 / 500000000000000 : ℝ) * v + ((500953074565171 / 1000000000000000 : ℝ) + (-98497946348921 / 100000000000000 : ℝ) * v) * C20.Us13 v + ((-2001141977374341 / 1000000000000000 : ℝ) + (17267152777603 / 100000000000000 : ℝ) * v) * C20.Uc12 v + (270327051304073605423 / 1562500000000000000000000000000 : ℝ) ≤ 0 := by
  unfold C20.Us13 C20.Uc12
  linear_combination (19720862962382616254573809087936128514271966291061452551096455381546861414612550095464428796217932747256627185363845151846991673839898426334265208948138396247337429474118270207 / 3146141850807787865451436101721000310875304444634052174295318731817249090923504494412055367996579210372892236822692512754431976713029056033190240419904306194946510007409049600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (97600146840682852192836772532159473279979752581615287035931845246447708273231524273596025749505184879173409978395557670357097319587661505710974800015926170810177993217185474795199 / 13764370597284071911350032945029376360079456945273978262542019451700464772790332163052742234985034045381403536099279743300639898119502120145207301837081339602890981282414592000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (11835964032364003616300568227216815919117418143376099129304025375162666873964370264265587350970444673450206176391413163927628840612964614734296202876906825402850342512613039673341 / 98036827615983418172008781659753392878058810151524061699017232561969122313321454152797309365990270978500025185892305863964671639027792878527117534452146293467884482068480000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (84315089075397584509366571405254372484829856057814312042004686253004055073098418939029737378714458542860498903222074585685878099971330241566161460939883673962845909190001068328039 / 91909525889984454536258232806018805823180134517053807842828655526846052168738863268247477530615879042343773611774036747466879661588555823619172688548887150126141701939200000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (518810772210429705675960680378461001489469681735989913962051474095761083871555256967705581616986461934691668775084562998403265481870367560870288441680207336364677061390618287918981 / 125331171668160619822170317462752917031609274341437010694766348445699162048280268093064742087203471421377873106964595564727563174893485214026144575293937022899284139008000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (974676466931033026381447178703973931503414093063267951252137332205646684386060974683282117612078495654932729532823122020114362774883961262183603588999434611630826105282558925432533 / 78331982292600387388856448414220573144755796463398131684228967778561976280175167558165463804502169638361170691852872227954726984308428258766340359558710639312052586880000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (574861558081280485337688965931070508609354489422354643860570352741203292238611748762377501173251516908239714826932367231599975388546446337577510239400092330736537293308813433424823 / 21758883970166774274682346781727936984654387906499481023396935494044993411159768766157073279028380455100325192181353396654090828974563405212872322099641844253347940800000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (139034456911162277740960045139602732218760027996154924581178989950238072156252671414147870290350509028026261988209245970337863497350565828871318466161728601326287818020373929687777 / 3399825620338558480419116684644990153852248110390543909905771170944530220493713869712042699848184446109425811278336468227201692027275532064511300328069038164585615750000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (530785512580476102759664594856007399416676570372785949510219900423620725813236347532742651253870771688801766274360902322947999471832714546301726711355822487891398301795774186220509 / 11332752067795194934730388948816633846174160367968479699685903903148434068312379565706808999493948153698086037594454894090672306757585106881704334426896793881952052500000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (93884876512570461753914695200349923299229084786270431508148270452813671777737897395587820161816788046129277903186015059896731756877115013334310212250573299750965367913841235061893 / 2360990014123998944735497697670132051286283409993433270767896646489257097565079076188918541561239198687101257832178102935556730574496897267021736338936832058740010937500000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (438362161000895726142407741740949261735306596977509135433261672854324737859024778397695293659018078104661966984919525907638196091710837311598649746362532785738930111810668052478847 / 17707425105929992085516232732525990384647125574950749530759224848669428231738093071416889061709293990153259433741335772016675479308726729502663022542026240440550082031250000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (669428809163538232787321194352965000223384576913097229027245403410144166316562887469669564833699930915005511914297711148507438779981403457389654605614480033418045239830290056437871 / 60869273801634347793962050018058091947224494163893201511984835417301159546599694932995556149625698091151829303485841716307321960123748132665404139988215201514390906982421875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (335276027548122099391369734732443594466696003616172564202296296779543850283289864028342888675500125386196927657141573114059912721833128181259540258447689000496175438815827079242101 / 101448789669390579656603416696763486578707490273155335853308059028835265910999491554992593582709496818586382172476402860512203266872913554442340233313692002523984844970703125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (3973703788679283793367314031964547800308203137879547577429765188016106276193815296622049811434670137055443304333118174489979283310574494663537243226321977310584598467047997331029544 / 6594171328510387677679222085289626627615986867755096830465023836874292284214966951074518582876117293208114841210966185933293212346739381038752115165389980164059014923095703125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (1661355743810716497938945016766944194318662980429121756928220091140397649529807260153231913167731638531055760876514275340217489198345260843322020531905344958414615628087170970046512 / 32970856642551938388396110426448133138079934338775484152325119184371461421074834755372592914380586466040574206054830929666466061733696905193760575826949900820295074615478515625 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


private theorem D19.certA1 {z : ℝ} (h0 : (9247 / 4000 : ℝ) ≤ z) (h1 : z ≤ (325649748553 / 100000000000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((9247 / 3000 : ℝ) + (-1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (692966043469976018712407241277305008813388488329873620078315434511750936508178710937500000000000000000000000000000000000000000000000000000000000000000000000000 / 156806021838689887093140290420308441109893038691937217884160922323591723030129844499572613746976294491567375847586883943943126122919315655790786876546381819181 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (8711132693625763161829307503018935816402777343017672179534393951618927530944347381591796875000000000000000000000000000000000000000000000000000000000000000000000 / 156806021838689887093140290420308441109893038691937217884160922323591723030129844499572613746976294491567375847586883943943126122919315655790786876546381819181 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (3879125045892907059289352507810085683826015858972162362056781672260751824437174946069717407226562500000000000000000000000000000000000000000000000000000000000000 / 12062001679899222084087714647716033931530233745533632144935455563353209463856141884582508749767407268582105834429760303380240470993793511983906682811260139937 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (13691296970700242623152575302040873884275718976615606796838652652108092474393534350022673606872558593750000000000000000000000000000000000000000000000000000000000 / 12062001679899222084087714647716033931530233745533632144935455563353209463856141884582508749767407268582105834429760303380240470993793511983906682811260139937 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (2987940881048583217688508228157909857106602702035159250090620921694734641955044009637827549129724502563476562500000000000000000000000000000000000000000000000000 / 1096545607263565644007974058883275811957293976866693831357768687577564496714194716780228068160673388052918712220887300307294588272163046543991516619205467267 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (5151263517971344584024692898038345136694703438428698025780010380829216706387202333135512971447577178478240966796875000000000000000000000000000000000000000000000 / 1096545607263565644007974058883275811957293976866693831357768687577564496714194716780228068160673388052918712220887300307294588272163046543991516619205467267 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (2186923357914124364891091446311710938690916905588597640810667520937134246126599964148465507569726412118870019912719726562500000000000000000000000000000000000000 / 365515202421188548002658019627758603985764658955564610452589562525854832238064905593409356053557796017639570740295766769098196090721015514663838873068489089 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (2083089015526839707060133883683509827342429803457470617387891220506916130741145612833906997367183377670363514482498168945312500000000000000000000000000000000000 / 365515202421188548002658019627758603985764658955564610452589562525854832238064905593409356053557796017639570740295766769098196090721015514663838873068489089 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (10385974719445504813532224648711007357789097078834734058633280046927354150884227801774007794534724158735582288308397606191635131835937500000000000000000000000000 / 2558606416948319836018606137394310227900352612688952273168126937680983825666454339153865492374904572123476995182070367383687372635047108602646872111479423623 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (16387475589326362660798527117131469145558184242742078281939997148371400900465625745767631762797256961212639010368544702984166388702392578125000000000000000000000 / 7675819250844959508055818412182930683701057838066856819504380813042951476999363017461596477124713716370430985546211102151062117905141325807940616334438270869 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (6185216099575215383395168178120518744809676447232369504397555202105634398370573652821222029601940844810637720102664381209370130189728256225585937500000000000000 / 7675819250844959508055818412182930683701057838066856819504380813042951476999363017461596477124713716370430985546211102151062117905141325807940616334438270869 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (17449161701620781027770823833431176104484816825852656111794117470611649839102601427784608421429741225144414782251062577030287247340391540052170410156250000000000 / 84434011759294554588614002534012237520711636218735425014548188943472466246992993192077561248371850880074740841008322123661683296956554583887346779678820979559 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (2725705067305629056977033507681584004616835077622213898098946796089843029329068050716613741208818678590808237731128912939034714182048697261623042852319335937500 / 84434011759294554588614002534012237520711636218735425014548188943472466246992993192077561248371850880074740841008322123661683296956554583887346779678820979559 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (20401091545618296509391210235596543604655235124562434515094595859973130669971508950421768998585204823480144699553094803308079359841797175277380613864499440140625 / 8781137222966633677215856263537272702154010166748484201513011650121136489687271291976066369830672491527773047464865500860815062883481676724284065086597381874136 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (226896014091864156954574896659775000144038912449522041435017997787142914907006630311318064622390309525935691655200261251909197718168382737953911744084201457796431 / 196697473794452594369635180303234908528249827735166046113891460962713457368994876940263886684207063810222116263212987219282257408589989558623963057939781353980646400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


private theorem D19.certA2 {z : ℝ} (h0 : (252864989247 / 250000000000 : ℝ) ≤ z) (h1 : z ≤ (533320518251 / 500000000000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((99189565012320676153 / 150000000000000000000 : ℝ) + (1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (429942310197093502060445584267640715937673649693595758267284528464519142649475195589113856620741492732222734033655782972901189500428200475942875501918464614610588474896 / 17964454631088216894427955495964878987396022140523623770472621675518486389677097984295168417448355876767149623267080665734147941830187352089589784337475 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (266602297549011476933552804565865623008806000953381358616077612880831080093714407067211740769777607325985360532144100576090031363132036581707912897466895234472804857456 / 855450220528010328306093118855470427971239149548743989070124841691356494746528475442627067497540756036530934441289555511149901991913683432837608777975 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (1602296269977541817282716154892183915481238959390270847545998186857837719632593678767824795121479742726277798247828529865366908857447535522220183722227856424187827825756 / 855450220528010328306093118855470427971239149548743989070124841691356494746528475442627067497540756036530934441289555511149901991913683432837608777975 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (17654778422239664815867237274040894551841668641500314899102462845765432333220117504250783071859136104116889348323716061644321588599167134651986955083892536629571030172488 / 2566350661584030984918279356566411283913717448646231967210374525074069484239585426327881202492622268109592803323868666533449705975741050298512826333925 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (1339724926105482360433088513582754203693496715219545001507658018179450425701454643221276015919956018473307008117483357138443935755747321333866518503993044931117215722271 / 77768201866182757118735738077770038906476286322613089915465894699214226795138952312966097045230977821502812221935414137377263817446698493894328070725 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (2415561304330352117552052883903435573839161192438360758205996125624248863448652236911461126159838156389911316176433005325433130106373930775320627949481286934570780823243 / 77768201866182757118735738077770038906476286322613089915465894699214226795138952312966097045230977821502812221935414137377263817446698493894328070725 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (38714505685274388006506798419528765876857750510192937394826364984114836460573762948855139404083277260330980206581494271912003973574771837634912826739519377398799283338271 / 933218422394193085424828856933240466877715435871357078985590736390570721541667427755593164542771733858033746663224969648527165809360381926731936848700 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (67866912852556322721309341894438648199388692417983423876542901640073991160196127512040590372352080590858282506008551315613090315436553781802547557495331509237771968951243 / 1633132239189837899493450499633170817036002012774874888224783788683498762697917998572288037949850534251559056660643696884922540166380668371780889485225 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (116548434486504998068107263428291511261181240737015008417469545877185918586957940112412028074299395739362253063072541292756932386654821815138918841258247446638219342994919 / 3732873689576772341699315427732961867510861743485428315942362945562282886166669711022372658171086935432134986652899878594108663237441527706927747394800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (194604925151419928152933307742557863321365685095813093295691438633221756843105767169960858039403153558355706029385008978156450623084987195054416564541648821229974027231027 / 11198621068730317025097946283198885602532585230456284947827088836686848658500009133067117974513260806296404959958699635782325989712324583120783242184400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (935958303047231212620299238561139898338444923550293747405638262900949851375652308450227270621136025919476071927367263669287506642047199284165123915386233045910477689872973 / 134383452824763804301175355398386627230391022765475419373925066040242183902000109596805415694159129675556859519504395629387911876547894997449398906212800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (1407149749826782583914365281560331473741265783489999918428221886745971765864699699620267198493826223929257808376988733306751699204543966568459088271388201376896140800341009 / 739108990536200923656464454691126449767150625210114806556587863221332011461000602782429786317875213215562727357274175961633515321013422485971693984170400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (5645840306947133737566167323007037107345988254304320924851191234062025196949117187284334777154577719980669253697139495904543185803714322720582149297624328838650713900026991 / 17738615772868822167755146912587034794411615005042755357358108717311968275064014466778314871629005117173505456574580223079204367704322139663320655620089600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (436986833826144681931205375309565154964572676696797258601880620398628943212328040590364436227528624172502459013082963886650022588826730155122037855740982713976247982964231 / 17738615772868822167755146912587034794411615005042755357358108717311968275064014466778314871629005117173505456574580223079204367704322139663320655620089600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (106841780292908076409971415254558884548067777983917142073116904024983927255567796591697656883280172969546043992990806904168826289199592351272859740453177358174330610306999 / 6456856141324251269062873476181680665165827861835562950078351573101556452123301265907306613272957862651155986193147201200830389844373258837448718645712614400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


private theorem D19.certA3 {z : ℝ} (h0 : (334919156341 / 1000000000000 : ℝ) ≤ z) (h1 : z ≤ (84306751889 / 250000000000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((33483655223620676153 / 150000000000000000000 : ℝ) + (1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (81495335627915773734654120374083708385178358560561243612719617125326321834401117271768782194286470939406536503341814453798238464824549146537489300898535396205266981767090901 / 9833290892253226576829145688929265862883395486665480870846267409189898866556541349496505163312220659199364878776595456008904843750000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (44162818021623583924845134850290464767075982744595251340962544177710112666487787317749554214735024460564177464372435781997519912595322580892070120105390962817058488254046301 / 409720453843884440701214403705386077620141478611061702951927808716245786106522556229021048471342527466640203282358144000371035156250000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (30588292029452819381230202389216381645976909930633297893604740754421108387392788082122683543159393030346721098701302787287646626798466171531676172921139537345674447367922187 / 47275436981986666234755508119852239725400939839737888802145516390336052243060294949502428669770291630766177301810555076965888671875000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (7013186251956068090497405047281601876405700013630646956103513921193236942520341884181446751908068724013976076794945231672122998956137200803049518179379075961380693192669423 / 2954714811374166639672219257490764982837558739983618050134094774396003265191268434343901791860643226922886081363159692310368041992187500 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (5847295800114241084491847650578178676035952199178431836699353833514857804490884269665132198422778382124277321039630303189764938777863712805701948268978120476087147100979979 / 984904937124722213224073085830254994279186246661206016711364924798667755063756144781300597286881075640962027121053230770122680664062500 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (7898163241372805839686198388482424366170530945012176013313026630609048348908652418281062981642964989849552531587838772573658097204618246703282578575172379347087559995368346 / 738678702843541659918054814372691245709389684995904512533523693599000816297817108585975447965160806730721520340789923077592010498046875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (3512394882562071957043633534208311647692708498578481758904854599271944399365618828919665999890193457535836510564832706400283823477889262556622618173560353464866658564780068 / 246226234281180553306018271457563748569796561665301504177841231199666938765939036195325149321720268910240506780263307692530670166015625 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (1171585393625278818863816147281167770912998408082834701069383517352416071681962808770743931952889764889315531027268874604131384677756313705204026623355514598113103414378624 / 82075411427060184435339423819187916189932187221767168059280410399888979588646345398441716440573422970080168926754435897510223388671875 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (18466923792565400453907447864585169181580584162381444840927367080333873375935845183389539041228882591488651770897041014802220662441328688031877053135025690613915206595909056 / 1723583639968263873142127900202946239988575931657110529244888618397668571361573253367276045252041882371683547461843153847714691162109375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (30807781780205424294092031802489165535569941954990959113644951396242762833369175987867177921615038744305509488600928919991584294376872320247731196913041585148860887405204992 / 5170750919904791619426383700608838719965727794971331587734665855193005714084719760101828135756125647115050642385529461543144073486328125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (4112927686212277816915585968152710096280604316278047431289436507308956099604780163882382859617194136093236329324749776799443729439682771178065104892929467120060976811840512 / 1723583639968263873142127900202946239988575931657110529244888618397668571361573253367276045252041882371683547461843153847714691162109375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (3371491075062929046878153594179073202880514001972846522559308664848663175111015257854501419593865630403042986827782212438929092360994504789476178696211983836679876714840064 / 5170750919904791619426383700608838719965727794971331587734665855193005714084719760101828135756125647115050642385529461543144073486328125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (6202343241811549719411695789426853060951127540360414765845195842066653680109866954554372443022369204905184037059801003139166210764974333595801676421407738677933060394172416 / 56878260118952707813690220706697225919623005744684647465081324407123062854931917361120109493317382118265557066240824076974584808349609375 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (2087341048831577575465683904526330638987003328912651503913830465733246440755248494909578836690455909754823336541065944101450455023694620252466198969638487416886000780181504 / 246472460515461733859324289729021312318366358226966805682019072430866605704704975231520474471041989179150747287043571000223200836181640625 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (57605609270420627867214648028783291379987074465699536773619802969415504941036604690836811575708332352494680087659088498977232361361884030703825091644511292370392543133696 / 5175921670824696411045810084309447558685693522766302919322400521048198719798804479861929963891881772762165693027914991004687217559814453125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


private theorem D19.certA3b {z : ℝ} (h0 : (41947287659 / 250000000000 : ℝ) ≤ z) (h1 : z ≤ (83935877371 / 500000000000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((16778915063620676153 / 150000000000000000000 : ℝ) + (1 / 3 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (171445137231459877111824698351869120047522205939704748387100108280822294230474852121791542883860355005915682674201270396848154296952376401614453957344314662120187706224 / 1789292555251384701976138577415097230009513444451778934991958980074405082326794773102227741592628604684488951671725 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (48011345947964543258448996399600599559132079184125588925330632788948278957176413926251095166522335838729848760198904589614641605050299780955199862151019200431606331408 / 36516174596967034734206909743165249592030886621464876224325693470906226169934587206167913093727114381316101054525 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (164634113972114099136492405248603266003607244649578850779739103790366647239209094755931601454928746967882280275251151904611203720927112165301174034551340758660519661916 / 19662555552213018703034489861704365164939708180788779505406142638180275629964777726398107050468446205324054413975 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (644913386777593709746235049220976660916611855945040123487486779229966451786780566976021643590869310469973048872978105221527715568359263338833281276936293337495453751608 / 19662555552213018703034489861704365164939708180788779505406142638180275629964777726398107050468446205324054413975 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (157822408984952853362784748992366605164227909378805740769319188343513845058897154013554387815139185283038645212088428075179134364897890604829465918878315288390476009719 / 1787505050201183518457680896518578651358155289162616318673285694380025057269525247854373368224404200484004946725 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (308832601688002707804427086823880505463631305751791208533209359679761822801085322839318682490558914257913139623617495815763908943448502866536453077107185298510065325511 / 1787505050201183518457680896518578651358155289162616318673285694380025057269525247854373368224404200484004946725 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (604040089087071663883613672995760374448234976797382426643401787215134516900931911980959016071941475667515282762607990671041599508811915508814655567464190721793597438359 / 2383340066934911357943574528691438201810873718883488424897714259173366743026033663805831157632538933978673262300 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (1180828586147812291311310775387560633163241435613416497351817547467449644377002892335961741581874429574465746635585544616019745657631629368142550438771780135211611245671 / 4170845117136094876401255425210016853169029008046104743570999953553391800295558911660204525856943134462678209025 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (329593037335659936012095106262764059297789102749480554737784474224332600021219176211484447783997573682525978937870959412952172089499280593374511798975621856443479295057 / 1361908609677092204539185444966536115320499267933421957084408148099066710300590665031903518647165105130670435600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (4505285247027711662337820633086618718822729414763361056552978869813221980612657795298276078750002723511448554683639858109019644771185148735960583899205486643866503495431 / 28600080803218936295322894344297258421730484626601861098772571110080400916312403965669973891590467207744079147600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (8792525035167671383948122196201734202302657526546720771995963647666959275925777265650136283060953634126361812481405026604851027159114869186792382086167979796530309594839 / 114400323212875745181291577377189033686921938506407444395090284440321603665249615862679895566361868830976316590400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (17148937337499121452110652852607507314721223450878048369625690023489453869780949195522403866243645597065070366018468485165132242506512937792143380686930856397123829050791 / 629201777670816598497103675574539685278070661785240944172996564421768820158872887244739425614990278570369741247200 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (33425605579261721305392418841574697829046977846829587279750118396779991113558243585641677639562248484807536810242560558719740627306442177021003831893965763549417591970679 / 5033614221366532787976829404596317482224565294281927553383972515374150561270983097957915404919922228562957929977600 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (65106585707036958365024387200867222852311284811860602419542219137471217408942190050139163994006996454644037269106764519843924344547888661214395598165847970459626725447751 / 65436984877764926243698782259752127268919348825665058193991642699863957296522780273452900263958988971318453089708800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (126723745991303510082345598420786196093050545974586847491771101925097361541316830738442497409378478466346834825139869841506945963889109244893117341394112429196156797776919 / 1832235576577417934823565903273059563529741767118621629431765995596190804302637847656681207390851691196916686511846400 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


private theorem D19.certW {z : ℝ} (h0 : (0 : ℝ) ≤ z) (h1 : z ≤ (167789150637 / 1000000000000 : ℝ)) :
    2 - 2 * C20.Lc14 z - ((16778915063620676153 / 200000000000000000000 : ℝ) + (1 / 2 : ℝ) * z) ^ 2 ≤ 0 := by
  unfold C20.Lc14
  linear_combination (7038299767804920971875460604122571985225000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 14018264775992436266306910139037681672895524848111475610361542312264959511200041715907507058250925606581811506761123216587753977590244516699084358655566894489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (112612796284945283954574001755021007793150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 14018264775992436266306910139037681672895524848111475610361542312264959511200041715907507058250925606581811506761123216587753977590244516699084358655566894489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (802366173530426474839468357840119050655475000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 14018264775992436266306910139037681672895524848111475610361542312264959511200041715907507058250925606581811506761123216587753977590244516699084358655566894489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (3406537087620376783379515817090406202621900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 14018264775992436266306910139037681672895524848111475610361542312264959511200041715907507058250925606581811506761123216587753977590244516699084358655566894489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (9677728230955785822036868250030327208068944023446750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 14018264775992436266306910139037681672895524848111475610361542312264959511200041715907507058250925606581811506761123216587753977590244516699084358655566894489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (19510827458540533357352612159770490623007640234467500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 14018264775992436266306910139037681672895524848111475610361542312264959511200041715907507058250925606581811506761123216587753977590244516699084358655566894489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (9601231615892580172926627014834560331143159224796787503272632356129784563325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 4672754925330812088768970046345893890965174949370491870120514104088319837066680571969169019416975202193937168920374405529251325863414838899694786218522298163 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (10531938296056944332338504719734636473863351922634300026181058849038276506600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 4672754925330812088768970046345893890965174949370491870120514104088319837066680571969169019416975202193937168920374405529251325863414838899694786218522298163 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (60188708672605282589411761784298912707197020586475983406904913294365217899674046650483405666270834759375000000000000000000000000000000000000000000000000000000000000000000 / 32709284477315684621382790324421257236756224645593443090843598728618238859466764003784183135918826415357560182442620838704759281043903872297863503529656087141 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (108506304712044646711640114786208980868225591595595493627057137681320629253732839708701301992875025668750000000000000000000000000000000000000000000000000000000000000000000 / 98127853431947053864148370973263771710268673936780329272530796185854716578400292011352549407756479246072680547327862516114277843131711616893590510588968261423 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (46704684513776640888313346078929997944390139855292975404931239521388563094308879895743304095206293680966823898888495344257022187500000000000000000000000000000000000000000 / 98127853431947053864148370973263771710268673936780329272530796185854716578400292011352549407756479246072680547327862516114277843131711616893590510588968261423 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (1950493291578827698689392638941840701277426529566793481283682242822063991364274503566362346903571942695327942221997339575441250000000000000000000000000000000000000000000 / 14018264775992436266306910139037681672895524848111475610361542312264959511200041715907507058250925606581811506761123216587753977590244516699084358655566894489 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (26784235427376774017910939915077470500212443775997590070200528518074466571885548547074998382525032508007987862163697554441555412566360970104047850645859375000000000000000 / 1079406387751417592505632080705901488812955413304583621997838758044401882362403212124878043485321271706799486020606487677257056274448827785829495616478650875653 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (2218616828499975586126881506126731999457455312269532572927692929976224320769455000168387132900738790935472622139804814265158325132721940208095701291718750000000000000000 / 1079406387751417592505632080705901488812955413304583621997838758044401882362403212124878043485321271706799486020606487677257056274448827785829495616478650875653 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (11836922188199702602914001093038296516043832382151471515054899014720449776074347495468149116943653347465525190221129144864980362491128231806523162576532853090187824462687677 / 2514585120905702423501120495212468108338660930834358005806165170740238625151454522966115890103404434568160082633604873692938038296955989209868392988148665079921228800 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))


/-! ### The pickup inequality, phase by phase -/

/-- Robot `0` on the outward leg of cut 1 at time `m` (phase `O1`). -/
private theorem D19.phO1 {y m : ℝ} (hm : m = ((11247 / 2000 : ℝ) + (1 + y)) / 2) (hl : (31491582851 / 50000000000 : ℝ) ≤ y) (hh : y ≤ (804927524797 / 500000000000 : ℝ)) :
    (Real.sin y + (D19.sp1 - (m - (362666582851 / 100000000000 : ℝ)) * D19.ca1)) ^ 2 + (Real.cos y - (D19.cp1 + (m - (362666582851 / 100000000000 : ℝ)) * D19.sa1)) ^ 2 ≤
      (((11247 / 2000 : ℝ) - (1 + y)) / 2) ^ 2 := by
  subst hm
  have hpi := C20.pi_b
  obtain ⟨q0l, q0u⟩ := D19.sp1_b
  obtain ⟨q1l, q1u⟩ := D19.cp1_b
  obtain ⟨q2l, q2u⟩ := D19.ca1_b
  obtain ⟨q3l, q3u⟩ := D19.sa1_b
  obtain ⟨q4l, q4u⟩ := D19.X1_b
  obtain ⟨q5l, q5u⟩ := D19.Y1_b
  have hv0 : (31491582851 / 50000000000 : ℝ) ≤ y := by linarith
  have hv1 : y ≤ (804927524797 / 500000000000 : ℝ) := by linarith
  have hz : (0 : ℝ) ≤ y := by linarith
  have red := D19.red (v := y) (h := (804927524797 / 500000000000 : ℝ)) (S := Real.sin y) (C := Real.cos y)
    (U := C20.Us13 y) (V := C20.Uc12 y) (δ1 := (96672288897 / 100000000000000000000 : ℝ)) (δ2 := (900754595153 / 100000000000000000000 : ℝ))
    (c0 := ((-32450160834538602711799 / 10000000000000000000000 : ℝ) + (31491582851 / 50000000000 : ℝ) * (D19.sp1 * D19.ca1) + (-31491582851 / 50000000000 : ℝ) * (D19.cp1 * D19.sa1))) (c1 := ((199683417149 / 100000000000 : ℝ) + (-1 : ℝ) * (D19.sp1 * D19.ca1) + (1 : ℝ) * (D19.cp1 * D19.sa1))) (d0 := ((2 : ℝ) * (D19.sp1) + (31491582851 / 50000000000 : ℝ) * (D19.ca1))) (d1 := ((-1 : ℝ) * (D19.ca1))) (e0 := ((-2 : ℝ) * (D19.cp1) + (31491582851 / 50000000000 : ℝ) * (D19.sa1))) (e1 := ((-1 : ℝ) * (D19.sa1)))
    (a0 := (-2655058222965283 / 1000000000000000 : ℝ)) (a1 := (1060142828790719 / 1000000000000000 : ℝ)) (b0 := (733710684597377 / 500000000000000 : ℝ)) (b1 := (-383022221559489 / 500000000000000 : ℝ)) (g0 := (1072752753825957 / 500000000000000 : ℝ)) (g1 := (-642787609686539 / 1000000000000000 : ℝ)) (ε := (751 / 500000000000000 : ℝ))
    hz hv1 (D19.sin_err hz hv1 (by norm_num)) (D19.cos_err hz hv1 (by norm_num))
    (C20.Us13_abs hz (by linarith)) (C20.Uc12_abs hz (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have cert := D19.certO1 hv0 hv1
  linear_combination red + cert + Real.sin_sq_add_cos_sq y + D19.pc1 + (((11247 / 2000 : ℝ) + (1 + y)) / 2 - (362666582851 / 100000000000 : ℝ)) ^ 2 * D19.ac1

/-- Robot `0` on the return leg of cut 1 at time `m` (phase `B1`). -/
private theorem D19.phB1 {y m : ℝ} (hm : m = ((11247 / 2000 : ℝ) + (1 + y)) / 2) (hl : (804927524797 / 500000000000 : ℝ) ≤ y) (hh : y ≤ (323734805271 / 125000000000 : ℝ)) :
    (Real.sin y + (D19.sp1 - ((1151672305271 / 250000000000 : ℝ) - m) * D19.ca1)) ^ 2 + (Real.cos y - (D19.cp1 + ((1151672305271 / 250000000000 : ℝ) - m) * D19.sa1)) ^ 2 ≤
      (((11247 / 2000 : ℝ) - (1 + y)) / 2) ^ 2 := by
  subst hm
  have hpi := C20.pi_b
  obtain ⟨q0l, q0u⟩ := D19.sp1_b
  obtain ⟨q1l, q1u⟩ := D19.cp1_b
  obtain ⟨q2l, q2u⟩ := D19.ca1_b
  obtain ⟨q3l, q3u⟩ := D19.sa1_b
  obtain ⟨q4l, q4u⟩ := D19.X1_b
  obtain ⟨q5l, q5u⟩ := D19.Y1_b
  obtain ⟨q6l, q6u⟩ := D19.piX1_b
  obtain ⟨q7l, q7u⟩ := D19.piY1_b
  obtain ⟨q8l, q8u⟩ := D19.pica1_b
  obtain ⟨q9l, q9u⟩ := D19.pisa1_b
  have hs : Real.sin y = Real.sin (Real.pi - y) := (Real.sin_pi_sub y).symm
  have hc : Real.cos y = -Real.cos (Real.pi - y) := by rw [Real.cos_pi_sub]; ring
  rw [hs, hc]
  have hv0 : (551714211421 / 1000000000000 : ℝ) ≤ (Real.pi - y) := by linarith
  have hv1 : (Real.pi - y) ≤ (382934400999 / 250000000000 : ℝ) := by linarith
  have hz : (0 : ℝ) ≤ (Real.pi - y) := by linarith
  have red := D19.red (v := (Real.pi - y)) (h := (382934400999 / 250000000000 : ℝ)) (S := Real.sin (Real.pi - y)) (C := Real.cos (Real.pi - y))
    (U := C20.Us13 (Real.pi - y)) (V := C20.Uc12 (Real.pi - y)) (δ1 := (45842258361 / 100000000000000000000 : ℝ)) (δ2 := (448924067423 / 100000000000000000000 : ℝ))
    (c0 := ((-104207529762397710616559 / 62500000000000000000000 : ℝ) + (-323734805271 / 125000000000 : ℝ) * (D19.sp1 * D19.ca1) + (323734805271 / 125000000000 : ℝ) * (D19.cp1 * D19.sa1) + (254202694729 / 250000000000 : ℝ) * (Real.pi) + (1 : ℝ) * (Real.pi * (D19.sp1 * D19.ca1)) + (-1 : ℝ) * (Real.pi * (D19.cp1 * D19.sa1)))) (c1 := ((-254202694729 / 250000000000 : ℝ) + (-1 : ℝ) * (D19.sp1 * D19.ca1) + (1 : ℝ) * (D19.cp1 * D19.sa1))) (d0 := ((2 : ℝ) * (D19.sp1) + (-323734805271 / 125000000000 : ℝ) * (D19.ca1) + (1 : ℝ) * (Real.pi * D19.ca1))) (d1 := ((-1 : ℝ) * (D19.ca1))) (e0 := ((2 : ℝ) * (D19.cp1) + (323734805271 / 125000000000 : ℝ) * (D19.sa1) + (-1 : ℝ) * (Real.pi * D19.sa1))) (e1 := ((1 : ℝ) * (D19.sa1)))
    (a0 := (510967680604503 / 250000000000000 : ℝ)) (a1 := (-1953502121615281 / 1000000000000000 : ℝ)) (b0 := (1407579934083599 / 1000000000000000 : ℝ)) (b1 := (-383022221559489 / 500000000000000 : ℝ)) (g0 := (-16369473293133 / 7812500000000 : ℝ)) (g1 := (642787609686539 / 1000000000000000 : ℝ)) (ε := (3141 / 1000000000000000 : ℝ))
    hz hv1 (D19.sin_err hz hv1 (by norm_num)) (D19.cos_err hz hv1 (by norm_num))
    (C20.Us13_abs hz (by linarith)) (C20.Uc12_abs hz (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have cert := D19.certB1 hv0 hv1
  linear_combination red + cert + Real.sin_sq_add_cos_sq (Real.pi - y) + D19.pc1 + ((1151672305271 / 250000000000 : ℝ) - ((11247 / 2000 : ℝ) + (1 + y)) / 2) ^ 2 * D19.ac1

/-- Robot `0` on the outward leg of cut 2 at time `m` (phase `O2`). -/
private theorem D19.phO2 {y m : ℝ} (hm : m = ((11247 / 2000 : ℝ) + ((990011696287 / 500000000000 : ℝ) + y)) / 2) (hl : (262666582851 / 100000000000 : ℝ) ≤ y) (hh : y ≤ (1319057531437 / 500000000000 : ℝ)) :
    (Real.sin y + (D19.sp2 - (m - (1238442956531 / 250000000000 : ℝ)) * D19.ca2)) ^ 2 + (Real.cos y - (D19.cp2 + (m - (1238442956531 / 250000000000 : ℝ)) * D19.sa2)) ^ 2 ≤
      (((11247 / 2000 : ℝ) - ((990011696287 / 500000000000 : ℝ) + y)) / 2) ^ 2 := by
  subst hm
  have hpi := C20.pi_b
  obtain ⟨q0l, q0u⟩ := D19.sp2_b
  obtain ⟨q1l, q1u⟩ := D19.cp2_b
  obtain ⟨q2l, q2u⟩ := D19.ca2_b
  obtain ⟨q3l, q3u⟩ := D19.sa2_b
  obtain ⟨q4l, q4u⟩ := D19.X2_b
  obtain ⟨q5l, q5u⟩ := D19.Y2_b
  obtain ⟨q6l, q6u⟩ := D19.piX2_b
  obtain ⟨q7l, q7u⟩ := D19.piY2_b
  obtain ⟨q8l, q8u⟩ := D19.pica2_b
  obtain ⟨q9l, q9u⟩ := D19.pisa2_b
  have hs : Real.sin y = Real.sin (Real.pi - y) := (Real.sin_pi_sub y).symm
  have hc : Real.cos y = -Real.cos (Real.pi - y) := by rw [Real.cos_pi_sub]; ring
  rw [hs, hc]
  have hv0 : (100695518143 / 200000000000 : ℝ) ≤ (Real.pi - y) := by linarith
  have hv1 : (Real.pi - y) ≤ (12873170627 / 25000000000 : ℝ) := by linarith
  have hz : (0 : ℝ) ≤ (Real.pi - y) := by linarith
  have red := D19.red (v := (Real.pi - y)) (h := (12873170627 / 25000000000 : ℝ)) (S := Real.sin (Real.pi - y)) (C := Real.cos (Real.pi - y))
    (U := C20.Us13 (Real.pi - y)) (V := C20.Uc12 (Real.pi - y)) (δ1 := (3629 / 100000000000000000000 : ℝ)) (δ2 := (105689 / 100000000000000000000 : ℝ))
    (c0 := ((41984460159714840301 / 5000000000000000000000 : ℝ) + (1152010129837 / 500000000000 : ℝ) * (D19.sp2 * D19.ca2) + (-1152010129837 / 500000000000 : ℝ) * (D19.cp2 * D19.sa2) + (167432043469 / 250000000000 : ℝ) * (Real.pi) + (-1 : ℝ) * (Real.pi * (D19.sp2 * D19.ca2)) + (1 : ℝ) * (Real.pi * (D19.cp2 * D19.sa2)))) (c1 := ((-167432043469 / 250000000000 : ℝ) + (1 : ℝ) * (D19.sp2 * D19.ca2) + (-1 : ℝ) * (D19.cp2 * D19.sa2))) (d0 := ((2 : ℝ) * (D19.sp2) + (1152010129837 / 500000000000 : ℝ) * (D19.ca2) + (-1 : ℝ) * (Real.pi * D19.ca2))) (d1 := ((1 : ℝ) * (D19.ca2))) (e0 := ((2 : ℝ) * (D19.cp2) + (-1152010129837 / 500000000000 : ℝ) * (D19.sa2) + (1 : ℝ) * (Real.pi * D19.sa2))) (e1 := ((-1 : ℝ) * (D19.sa2)))
    (a0 := (1831996651274937 / 1000000000000000 : ℝ)) (a1 := (-167467600529837 / 500000000000000 : ℝ)) (b0 := (-490877099798993 / 1000000000000000 : ℝ)) (b1 := (98497946348921 / 100000000000000 : ℝ)) (g0 := (-2855108574679 / 1562500000000 : ℝ)) (g1 := (-17267152777603 / 100000000000000 : ℝ)) (ε := (5753 / 250000000000000 : ℝ))
    hz hv1 (D19.sin_err hz hv1 (by norm_num)) (D19.cos_err hz hv1 (by norm_num))
    (C20.Us13_abs hz (by linarith)) (C20.Uc12_abs hz (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have cert := D19.certO2 hv0 hv1
  linear_combination red + cert + Real.sin_sq_add_cos_sq (Real.pi - y) + D19.pc2 + (((11247 / 2000 : ℝ) + ((990011696287 / 500000000000 : ℝ) + y)) / 2 - (1238442956531 / 250000000000 : ℝ)) ^ 2 * D19.ac2

/-- Robot `0` on the return leg of cut 2 at time `m` (phase `B2`). -/
private theorem D19.phB2 {y m : ℝ} (hm : m = ((11247 / 2000 : ℝ) + ((990011696287 / 500000000000 : ℝ) + y)) / 2) (hl : (1319057531437 / 500000000000 : ℝ) ≤ y) (hh : y ≤ (1486104933037 / 500000000000 : ℝ)) :
    (Real.sin y + (D19.sp2 - ((1321966657331 / 250000000000 : ℝ) - m) * D19.ca2)) ^ 2 + (Real.cos y - (D19.cp2 + ((1321966657331 / 250000000000 : ℝ) - m) * D19.sa2)) ^ 2 ≤
      (((11247 / 2000 : ℝ) - ((990011696287 / 500000000000 : ℝ) + y)) / 2) ^ 2 := by
  subst hm
  have hpi := C20.pi_b
  obtain ⟨q0l, q0u⟩ := D19.sp2_b
  obtain ⟨q1l, q1u⟩ := D19.cp2_b
  obtain ⟨q2l, q2u⟩ := D19.ca2_b
  obtain ⟨q3l, q3u⟩ := D19.sa2_b
  obtain ⟨q4l, q4u⟩ := D19.X2_b
  obtain ⟨q5l, q5u⟩ := D19.Y2_b
  obtain ⟨q6l, q6u⟩ := D19.piX2_b
  obtain ⟨q7l, q7u⟩ := D19.piY2_b
  obtain ⟨q8l, q8u⟩ := D19.pica2_b
  obtain ⟨q9l, q9u⟩ := D19.pisa2_b
  have hs : Real.sin y = Real.sin (Real.pi - y) := (Real.sin_pi_sub y).symm
  have hc : Real.cos y = -Real.cos (Real.pi - y) := by rw [Real.cos_pi_sub]; ring
  rw [hs, hc]
  have hv0 : (33876557503 / 200000000000 : ℝ) ≤ (Real.pi - y) := by linarith
  have hv1 : (Real.pi - y) ≤ (125869397679 / 250000000000 : ℝ) := by linarith
  have hz : (0 : ℝ) ≤ (Real.pi - y) := by linarith
  have red := D19.red (v := (Real.pi - y)) (h := (125869397679 / 250000000000 : ℝ)) (S := Real.sin (Real.pi - y)) (C := Real.cos (Real.pi - y))
    (U := C20.Us13 (Real.pi - y)) (V := C20.Uc12 (Real.pi - y)) (δ1 := (259 / 10000000000000000000 : ℝ)) (δ2 := (77147 / 100000000000000000000 : ℝ))
    (c0 := ((889777424781787624457 / 1000000000000000000000 : ℝ) + (-1486104933037 / 500000000000 : ℝ) * (D19.sp2 * D19.ca2) + (1486104933037 / 500000000000 : ℝ) * (D19.cp2 * D19.sa2) + (83908342669 / 250000000000 : ℝ) * (Real.pi) + (1 : ℝ) * (Real.pi * (D19.sp2 * D19.ca2)) + (-1 : ℝ) * (Real.pi * (D19.cp2 * D19.sa2)))) (c1 := ((-83908342669 / 250000000000 : ℝ) + (-1 : ℝ) * (D19.sp2 * D19.ca2) + (1 : ℝ) * (D19.cp2 * D19.sa2))) (d0 := ((2 : ℝ) * (D19.sp2) + (-1486104933037 / 500000000000 : ℝ) * (D19.ca2) + (1 : ℝ) * (Real.pi * D19.ca2))) (d1 := ((-1 : ℝ) * (D19.ca2))) (e0 := ((2 : ℝ) * (D19.cp2) + (1486104933037 / 500000000000 : ℝ) * (D19.sa2) + (-1 : ℝ) * (Real.pi * D19.sa2))) (e1 := ((1 : ℝ) * (D19.sa2)))
    (a0 := (1000454461686709 / 500000000000000 : ℝ)) (a1 := (-335213171746163 / 500000000000000 : ℝ)) (b0 := (500953074565171 / 1000000000000000 : ℝ)) (b1 := (-98497946348921 / 100000000000000 : ℝ)) (g0 := (-2001141977374341 / 1000000000000000 : ℝ)) (g1 := (17267152777603 / 100000000000000 : ℝ)) (ε := (5753 / 250000000000000 : ℝ))
    hz hv1 (D19.sin_err hz hv1 (by norm_num)) (D19.cos_err hz hv1 (by norm_num))
    (C20.Us13_abs hz (by linarith)) (C20.Uc12_abs hz (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have cert := D19.certB2 hv0 hv1
  linear_combination red + cert + Real.sin_sq_add_cos_sq (Real.pi - y) + D19.pc2 + ((1321966657331 / 250000000000 : ℝ) - ((11247 / 2000 : ℝ) + ((990011696287 / 500000000000 : ℝ) + y)) / 2) ^ 2 * D19.ac2

/-- Robot `0` on the boundary at time `m` (phase `A1`). -/
private theorem D19.phA1 {y m : ℝ} (hm : m = ((11247 / 2000 : ℝ) + (1 + y)) / 2) (hl : (0 : ℝ) ≤ y) (hh : y ≤ (31491582851 / 50000000000 : ℝ)) :
    (Real.sin y + Real.sin (m - 1)) ^ 2 + (Real.cos y - Real.cos (m - 1)) ^ 2 ≤
      (((11247 / 2000 : ℝ) - (1 + y)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord]
  have hpi := C20.pi_b
  apply C20.arc_gen (ρ0 := (9247 / 3000 : ℝ)) (ρ1 := (-1 / 3 : ℝ))
  · linarith
  · exact D19.certA1 (by linarith) (by linarith)
  · linarith
  · linarith

/-- Robot `0` on the boundary at time `m` (phase `A2`). -/
private theorem D19.phA2 {y m : ℝ} (hm : m = ((11247 / 2000 : ℝ) + (1 + y)) / 2) (hl : (323734805271 / 125000000000 : ℝ) ≤ y) (hh : y ≤ (262666582851 / 100000000000 : ℝ)) :
    (Real.sin y + Real.sin (m - (990011696287 / 500000000000 : ℝ))) ^ 2 + (Real.cos y - Real.cos (m - (990011696287 / 500000000000 : ℝ))) ^ 2 ≤
      (((11247 / 2000 : ℝ) - (1 + y)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord, ← Real.cos_two_pi_sub]
  have hpi := C20.pi_b
  apply C20.arc_gen (ρ0 := (99189565012320676153 / 150000000000000000000 : ℝ)) (ρ1 := (1 / 3 : ℝ))
  · linarith
  · exact D19.certA2 (by linarith) (by linarith)
  · linarith
  · linarith

/-- Robot `0` on the boundary at time `m` (phase `A3`). -/
private theorem D19.phA3 {y m : ℝ} (hm : m = ((11247 / 2000 : ℝ) + ((990011696287 / 500000000000 : ℝ) + y)) / 2) (hl : (1486104933037 / 500000000000 : ℝ) ≤ y) (hh : y ≤ (59474968671 / 20000000000 : ℝ)) :
    (Real.sin y + Real.sin (m - (1157059097887 / 500000000000 : ℝ))) ^ 2 + (Real.cos y - Real.cos (m - (1157059097887 / 500000000000 : ℝ))) ^ 2 ≤
      (((11247 / 2000 : ℝ) - ((990011696287 / 500000000000 : ℝ) + y)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord, ← Real.cos_two_pi_sub]
  have hpi := C20.pi_b
  apply C20.arc_gen (ρ0 := (33483655223620676153 / 150000000000000000000 : ℝ)) (ρ1 := (1 / 3 : ℝ))
  · linarith
  · exact D19.certA3 (by linarith) (by linarith)
  · linarith
  · linarith

/-- Robot `0` on the arc `C₂I'` at time `m`, exit found after the second cut. -/
private theorem D19.phA3b {y m : ℝ} (hm : m = ((11247 / 2000 : ℝ) + ((1157059097887 / 500000000000 : ℝ) + y)) / 2) (hl : (59474968671 / 20000000000 : ℝ) ≤ y) (ha : m - (1157059097887 / 500000000000 : ℝ) ≤ Real.pi) :
    (Real.sin y + Real.sin (m - (1157059097887 / 500000000000 : ℝ))) ^ 2 + (Real.cos y - Real.cos (m - (1157059097887 / 500000000000 : ℝ))) ^ 2 ≤
      (((11247 / 2000 : ℝ) - ((1157059097887 / 500000000000 : ℝ) + y)) / 2) ^ 2 := by
  subst hm
  rw [C20.chord, ← Real.cos_two_pi_sub]
  have hpi := C20.pi_b
  apply C20.arc_gen (ρ0 := (16778915063620676153 / 150000000000000000000 : ℝ)) (ρ1 := (1 / 3 : ℝ))
  · linarith
  · exact D19.certA3b (by linarith) (by linarith)
  · linarith
  · linarith

/-- Robot `0` waiting at `I'` at time `m`. -/
private theorem D19.phW {y : ℝ} (hyπ : y ≤ Real.pi)
    (ha : Real.pi ≤ ((11247 / 2000 : ℝ) + ((1157059097887 / 500000000000 : ℝ) + y)) / 2 - (1157059097887 / 500000000000 : ℝ)) :
    (Real.sin y + Real.sin Real.pi) ^ 2 + (Real.cos y - Real.cos Real.pi) ^ 2 ≤
      (((11247 / 2000 : ℝ) - ((1157059097887 / 500000000000 : ℝ) + y)) / 2) ^ 2 := by
  have e : (Real.sin y + Real.sin Real.pi) ^ 2 + (Real.cos y - Real.cos Real.pi) ^ 2 =
      2 - 2 * Real.cos (Real.pi - y) := by
    rw [Real.sin_pi, Real.cos_pi, Real.cos_pi_sub]
    linear_combination Real.sin_sq_add_cos_sq y
  rw [e]
  have hpi := C20.pi_b
  apply C20.arc_gen (ρ0 := (16778915063620676153 / 200000000000000000000 : ℝ)) (ρ1 := (1 / 2 : ℝ))
  · linarith
  · exact D19.certW (by linarith) (by linarith)
  · linarith
  · linarith

/-- For every exit at arc distance `y ∈ [0, π]` from `I`, the finder's time `s` and the
fixed-midpoint inequality of `MeetingPlan`. -/
private theorem D19.core {y : ℝ} (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi) :
    ∃ s, 0 ≤ s ∧ s ≤ (11247 / 2000 : ℝ) ∧ D19.path s = (Real.sin y, Real.cos y) ∧
      (Real.sin y + (D19.path (((11247 / 2000 : ℝ) + s) / 2)).1) ^ 2 +
          (Real.cos y - (D19.path (((11247 / 2000 : ℝ) + s) / 2)).2) ^ 2 ≤ (((11247 / 2000 : ℝ) - s) / 2) ^ 2 := by
  have hpi := C20.pi_b
  by_cases hy1 : y ≤ (262666582851 / 100000000000 : ℝ)
  · refine ⟨1 + y, by linarith, by linarith, ?_, ?_⟩
    · rw [D19.path_2 (by linarith) (by linarith)]; simp
    · set m := ((11247 / 2000 : ℝ) + (1 + y)) / 2 with hm
      rcases le_total m (362666582851 / 100000000000 : ℝ) with h2 | h2
      · rw [D19.path_2 (by rw [hm]; linarith) h2]
        exact D19.phA1 hm hy0 (by rw [hm] at h2; linarith)
      rcases le_total m (4116677524797 / 1000000000000 : ℝ) with h3 | h3
      · rw [D19.path_3 h2 h3]
        exact D19.phO1 hm (by rw [hm] at h2; linarith) (by rw [hm] at h3; linarith)
      rcases le_total m (1151672305271 / 250000000000 : ℝ) with h4 | h4
      · rw [D19.path_4 h3 h4]
        exact D19.phB1 hm (by rw [hm] at h3; linarith) (by rw [hm] at h4; linarith)
      · rw [D19.path_5 h4 (by rw [hm]; linarith)]
        exact D19.phA2 hm (by rw [hm] at h4; linarith) hy1
  by_cases hy2 : y ≤ (59474968671 / 20000000000 : ℝ)
  · have hy1' : (262666582851 / 100000000000 : ℝ) ≤ y := le_of_lt (not_le.1 hy1)
    refine ⟨(990011696287 / 500000000000 : ℝ) + y, by linarith, by linarith, ?_, ?_⟩
    · rw [D19.path_5 (by linarith) (by linarith)]; simp
    · set m := ((11247 / 2000 : ℝ) + ((990011696287 / 500000000000 : ℝ) + y)) / 2 with hm
      have h5 : (1238442956531 / 250000000000 : ℝ) ≤ m := by rw [hm]; linarith
      rcases le_total m (1280204806931 / 250000000000 : ℝ) with h6 | h6
      · rw [D19.path_6 h5 h6]
        exact D19.phO2 hm hy1' (by rw [hm] at h6; linarith)
      rcases le_total m (1321966657331 / 250000000000 : ℝ) with h7 | h7
      · rw [D19.path_7 h6 h7]
        exact D19.phB2 hm (by rw [hm] at h6; linarith) (by rw [hm] at h7; linarith)
      · have ha : m - (1157059097887 / 500000000000 : ℝ) ≤ Real.pi := by rw [hm]; linarith
        rw [D19.path_8 h7, min_eq_left ha]
        exact D19.phA3 hm (by rw [hm] at h7; linarith) hy2
  · have hy2' : (59474968671 / 20000000000 : ℝ) ≤ y := le_of_lt (not_le.1 hy2)
    refine ⟨(1157059097887 / 500000000000 : ℝ) + y, by linarith, by linarith, ?_, ?_⟩
    · rw [D19.path_8 (by linarith), show (1157059097887 / 500000000000 : ℝ) + y - (1157059097887 / 500000000000 : ℝ) = y by ring, min_eq_left hyπ]
    · set m := ((11247 / 2000 : ℝ) + ((1157059097887 / 500000000000 : ℝ) + y)) / 2 with hm
      have h8 : (1321966657331 / 250000000000 : ℝ) ≤ m := by rw [hm]; linarith
      by_cases ha : m - (1157059097887 / 500000000000 : ℝ) ≤ Real.pi
      · rw [D19.path_8 h8, min_eq_left ha]
        exact D19.phA3b hm hy2' ha
      · have ha' : Real.pi ≤ m - (1157059097887 / 500000000000 : ℝ) := le_of_lt (not_le.1 ha)
        rw [D19.path_8 h8, min_eq_right ha']
        exact D19.phW hyπ ha'

theorem ds19_meeting_plan : Nonempty (MeetingPlan ((56235 : ℝ) / 10000)) := by
  rw [show (56235 : ℝ) / 10000 = 11247 / 2000 by norm_num]
  exact ⟨⟨D19.base, D19.base_start, D19.base_speed, D19.base_inside,
    pickup_of_core (fun _ _ => rfl) fun _ h0 h1 => D19.core h0 h1⟩⟩

end MobilityMatters.Survey.Evacuation.DiskTwoF2f
