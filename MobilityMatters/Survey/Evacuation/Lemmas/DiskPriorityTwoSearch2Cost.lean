module

public import MobilityMatters.Survey.EvacuationDisk
public import Mathlib.Analysis.Real.Pi.Bounds
public import MobilityMatters.Survey.Evacuation.Lemmas.Shared.Helpers20

@[expose] public section

/-!
# Priority evacuation with two servants: the cost inequalities of `SEARCH2(α, ρ)`

Stub of a subtask of hub task 523 (`evacuation` / `disk_priority_two`, under hub task 429); task 523
(`Lemmas/DiskPriorityTwoSearch2.lean`) builds the strategy and reduces the queen's cost to these
    lemmas.
Pure real geometry of Algorithm `SEARCH2(α, ρ)` of [Czyzowicz2018GodSaveQueen]
(arXiv 1804.06011, `papers/Czyzowicz2018GodSaveQueen.arxiv.pdf`, §3.2, PDF p. 12-13, Lemma 3.4 and
Theorem 3.3), with `α = 0.6361`, `ρ = 0.7944`.  Notation of the source (p. 7):
`C_θ = circlePoint θ`, `K(θ, ρ) = (1 - ρ) C_{π-θ} + ρ C_{-θ}`.  Since `C_{π-α/2} = -C_{-α/2}`,
`K = K(α/2, ρ) = (2ρ - 1) C_{-α/2} = r0 • E` with `r0 = 0.5888`, `E = C_{-α/2}`.

Writing the time as `1 + s` (`s` = arc already searched by each servant):
* servant 1 searches clockwise, at `C_{π-α-s}`; servant 2 counter-clockwise, at `C_{π+s}`;
* the queen, after her arc `C_{π-α} → C_π` (`0 ≤ s ≤ α`), walks the segment from `A = C_π` to `K`
  (length `AK`, at `A + (u/AK) • (K - A)` for `s = α + u`), then the radius from `K` to `E`
  (at `(r0 + v) • E` for `s = α + AK + v`, `0 ≤ v ≤ 1 - r0`).
An exit found by a servant at time `1 + s` costs the queen `1 + s + dist (queen) (exit)`.
The four statements below are these costs on the two queen segments, for both servants; each is
at most `bound = 3.8328`.  Numerically (400001 samples) the worst cases are `≈ 3.8326972`
(`phase2_cw`, `u ≈ 1.4646`), `≈ 3.8278502` (`phase2_ccw`), `≈ 3.8327025` (`phase3_cw` and
`phase3_ccw`, which are mirror images across the line `0E`, `v ≈ 0.1149`): the margin is about
`1·10⁻⁴`, so the proof needs Taylor bounds of high order (as in
`Survey/Evacuation/Rows/DiskPriorityOneCost.lean`, task 520) and a centred (second-order) estimate
near the maxima, not plain interval bounds.
-/

namespace MobilityMatters.Survey.Evacuation.LemmasDiskPriorityTwo.Search2Cost

open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.Evacuation.TaylorTrig

/-- The parameter `α` of `SEARCH2` (the source's `α = 0.6361`). -/
noncomputable def α : ℝ := 6361 / 10000

/-- `2ρ - 1` for the source's `ρ = 0.7944`: the distance of `K` from the centre. -/
noncomputable def r0 : ℝ := 5888 / 10000

/-- The deadline: the source's `3.8327`, rounded up at the last digit. -/
noncomputable def bound : ℝ := 38328 / 10000

/-- `A = C_π`, where the queen's arc ends and her first segment starts. -/
noncomputable def A : EuclideanSpace ℝ (Fin 2) := circlePoint Real.pi

/-- `E = C_{-α/2}`, the point where the two servants meet. -/
noncomputable def E : EuclideanSpace ℝ (Fin 2) := circlePoint (-(α / 2))

/-- `K = K(α/2, ρ) = (2ρ - 1) C_{-α/2}`, the end of the queen's first segment. -/
noncomputable def K : EuclideanSpace ℝ (Fin 2) := r0 • E

/-- The length `AK` of the queen's first segment (`≈ 1.5701`). -/
noncomputable def AK : ℝ := dist A K

/-! ## Proofs

Status ([Czyzowicz2018GodSaveQueen] §3.2, Algorithm `SEARCH2(α, ρ)`, Lemma 3.4 and the proof of
Theorem 3.3, PDF pp. 12-13; parameters `α = 0.6361`, `ρ = 0.7944`, deadline `3.8328`):

| source | Lean | status |
|---|---|---|
| `|AK|² = 1 + (2ρ-1)² + 2(2ρ-1) cos(α/2)` (`A = C_π`, `K = K(α/2, ρ)`) | `AK_sq`, `AK_b` | PROVED |
| queen on `AK`, exit found clockwise: cost `≤ 3.8328` | `phase2_cw` | PROVED |
| queen on `AK`, exit found counter-clockwise: cost `≤ 3.8328` | `phase2_ccw` | PROVED |
| queen on `KE`, exit found clockwise: cost `≤ 3.8328` | `phase3_cw` | PROVED |
| queen on `KE`, exit found counter-clockwise: cost `≤ 3.8328` | `phase3_ccw` | PROVED |

Method.  Each distance is reduced to scalars (`phase2_alg`, `dist_rE_sq`); the cost bound becomes
`dist² ≤ (bound - elapsed)²`.  The trigonometric constants `cos(α/2)`, `sin(α/2)`, `cos α`,
`sin α`, `cos 2α`, `sin 2α` are enclosed by Taylor bounds (`cos_le12`, `cos_ge14`, `sin_le13`,
`sin_ge15`, proved here by repeated integration), `π` by Mathlib's `Real.pi_gt_d20`.
* Segment `AK` (`u ∈ [0, AK]`): after `cos(θ₀ + u) = cos θ₀ cos u - sin θ₀ sin u`, the claim is
  `a₀ + a₁u + (a₂ + a₃u) cos u + (a₄ + a₅u) sin u ≤ 0` with constant `aᵢ`; `glue2` replaces the
  `aᵢ` by rational upper bounds and `cos u`, `sin u` by their Taylor polynomials of degree 12, 13
  (errors `≤ 7·10⁻⁹`), leaving a rational polynomial `Pcw`, `Pccw` of degree 14 in `u`.
* Radius `KE`: with `β = π - 3α/2 - |AK| - v` the claim is
  `1 + (Q - β)² - 2 (Q - β) cos β ≤ (B' + β)²` (`phase3_core`, `Q`, `B'` constants), reduced to a
  rational polynomial `G3` of degree 7 in `β` through `cos β ≥ 1 - β²/2 + β⁴/24 - β⁶/720`.
* Each polynomial is bounded on a few pieces (five for `Pcw`, one for `Pccw`, three for `G3`) by an
  exact Bernstein certificate: the polynomial is a non-negative rational combination of
  `(x - l)^k (h - x)^(n-k)`, checked by `linear_combination` (no `native_decide`).
The margins are about `1·10⁻⁴` (`phase2_cw`, `phase3_*`) and `5·10⁻³` (`phase2_ccw`).
-/

/-- For `0 ≤ x`, the degree-10 Taylor polynomial of `Real.cos` at `0` is a lower bound for `Real.cos x`. -/
theorem cos_ge10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
      x ^ 8 / 40320 - x ^ 10 / 3628800))
    (f' := fun x => -Real.sin x + (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 /
        362880)) (fun x => by
      have :=
          (Real.hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2
          x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6
          x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10
          x).div_const 3628800))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := sin_le_taylor9 hx; linarith) hx
  simp at h; linarith

/-- For `0 ≤ x`, the degree-11 Taylor polynomial of `Real.sin` at `0` is a lower bound for `Real.sin x`. -/
theorem sin_ge11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x :=
        by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 /
      5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
        x ^ 10 / 3628800)) (fun x => by
      have :=
          (Real.hasDerivAt_sin x).sub ((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const
          6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const
          5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const
          39916800))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := cos_ge10 hx; linarith) hx
  simp at h; linarith

/-- For `0 ≤ x`, `Real.cos x` is at most the degree-12 Taylor polynomial of `Real.cos` at `0`. -/
theorem cos_le12 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
        x ^ 12 / 479001600 := by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 /
      40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - Real.cos x)
    (f' := fun x => -(x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 /
        39916800) + Real.sin x) (fun x => by
      have :=
          (((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add
          ((hasDerivAt_pow 12 x).div_const 479001600)).sub (Real.hasDerivAt_cos x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := sin_ge11 hx; linarith) hx
  simp at h; linarith

/-- For `0 ≤ x`, `Real.sin x` is at most the degree-13 Taylor polynomial of `Real.sin` at `0`. -/
theorem sin_le13 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
        x ^ 13 / 6227020800 := by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 /
      362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
        x ^ 12 / 479001600 - Real.cos x) (fun x => by
      have :=
          (((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5
          x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9
          x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add ((hasDerivAt_pow
          13 x).div_const 6227020800)).sub (Real.hasDerivAt_sin x)
      convert this using 1; push_cast; ring)
    (fun x hx => by have := cos_le12 hx; linarith) hx
  simp at h; linarith

/-- For `0 ≤ x`, the degree-14 Taylor polynomial of `Real.cos` at `0` is a lower bound for `Real.cos x`. -/
theorem cos_ge14 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 /
        479001600 - x ^ 14 / 87178291200 ≤ Real.cos x := by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
      x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200))
    (f' := fun x => -Real.sin x + (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
        x ^ 11 / 39916800 + x ^ 13 / 6227020800)) (fun x => by
      have :=
          (Real.hasDerivAt_cos x).sub ((((((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2
          x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6
          x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10
          x).div_const 3628800)).add ((hasDerivAt_pow 12 x).div_const 479001600)).sub
          ((hasDerivAt_pow 14 x).div_const 87178291200))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := sin_le13 hx; linarith) hx
  simp at h; linarith

/-- For `0 ≤ x`, the degree-15 Taylor polynomial of `Real.sin` at `0` is a lower bound for `Real.sin x`. -/
theorem sin_ge15 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 /
        6227020800 - x ^ 15 / 1307674368000 ≤ Real.sin x := by
  have h := apply_zero_le_of_deriv_nonneg (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 /
      5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
        x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200)) (fun x => by
      have :=
          (Real.hasDerivAt_sin x).sub ((((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const
          6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const
          5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const
          39916800)).add ((hasDerivAt_pow 13 x).div_const 6227020800)).sub ((hasDerivAt_pow 15
          x).div_const 1307674368000))
      convert this using 1; push_cast; ring)
    (fun x hx => by have := cos_ge14 hx; linarith) hx
  simp at h; linarith


/-- The definition of `α`: the parameter of `SEARCH2` is the rational number `6361 / 10000`. -/
theorem α_eq : α = 6361 / 10000 := rfl

/-- The definition of `r0`: it is the rational number `5888 / 10000`. -/
theorem r0_eq : r0 = 5888 / 10000 := rfl

/-- The definition of `bound`: the deadline is the rational number `38328 / 10000`. -/
theorem bound_eq : bound = 38328 / 10000 := rfl

/-- `π > 3.14159265358`, as a fraction. -/
theorem pi_gt' : ((157079632679 / 50000000000 : ℝ)) < Real.pi := by
  have := Real.pi_gt_d20; norm_num at this ⊢; linarith

/-- `π < 3.14159265359`, as a fraction. -/
theorem pi_lt' : Real.pi < ((314159265359 / 100000000000 : ℝ)) := by
  have := Real.pi_lt_d20; norm_num at this ⊢; linarith

/-- An explicit rational enclosure of `Real.cos (α / 2)`, obtained from `cos_ge14` and `cos_le12` at `α / 2`. -/
theorem ca_b : (94984701775363 / 100000000000000 : ℝ) ≤ Real.cos (α / 2) ∧ Real.cos (α / 2) ≤
    (949847017753631 / 1000000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ (α / 2) := by rw [α_eq]; norm_num
  have hl := cos_ge14 h0
  have hu := cos_le12 h0
  rw [α_eq] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- An explicit rational enclosure of `Real.sin (α / 2)`, obtained from `sin_ge15` and `sin_le13` at `α / 2`. -/
theorem sa_b : (312714954654449 / 1000000000000000 : ℝ) ≤ Real.sin (α / 2) ∧ Real.sin (α / 2) ≤
    (6254299093089 / 20000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ (α / 2) := by rw [α_eq]; norm_num
  have hl := sin_ge15 h0
  have hu := sin_le13 h0
  rw [α_eq] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- An explicit rational enclosure of `Real.cos α`, obtained from `cos_ge14` and `cos_le12` at `α`. -/
theorem c1_b : (80441871427093 / 100000000000000 : ℝ) ≤ Real.cos α ∧ Real.cos α ≤ (804418714270951 /
    1000000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ α := by rw [α_eq]; norm_num
  have hl := cos_ge14 h0
  have hu := cos_le12 h0
  rw [α_eq] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `Real.sin α` to width `2 / 10^15`:
`594062734170981 / 10^15 ≤ Real.sin α ≤ 594062734170983 / 10^15`.
The lower bound comes from `sin_ge15` and the upper bound from `sin_le13`, both at `α`. -/
theorem s1_b : (594062734170981 / 1000000000000000 : ℝ) ≤ Real.sin α ∧ Real.sin α ≤
    (594062734170983 / 1000000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ α := by rw [α_eq]; norm_num
  have hl := sin_ge15 h0
  have hu := sin_le13 h0
  rw [α_eq] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `Real.cos (2 * α)`, with lower bound
`58835787147271 / 200000000000000` and upper bound `58835787214013 / 200000000000000`.
The lower bound comes from `cos_ge14` and the upper bound from `cos_le12`, both at `2 * α`. -/
theorem c2_b : (58835787147271 / 200000000000000 : ℝ) ≤ Real.cos (2 * α) ∧ Real.cos (2 * α) ≤
    (58835787214013 / 200000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ (2 * α) := by rw [α_eq]; norm_num
  have hl := cos_ge14 h0
  have hu := cos_le12 h0
  rw [α_eq] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num

/-- Rational enclosure of `Real.sin (2 * α)`, with lower bound
`477875180818011 / 500000000000000` and upper bound `477875180832163 / 500000000000000`.
The lower bound comes from `sin_ge15` and the upper bound from `sin_le13`, both at `2 * α`. -/
theorem s2_b : (477875180818011 / 500000000000000 : ℝ) ≤ Real.sin (2 * α) ∧ Real.sin (2 * α) ≤
    (477875180832163 / 500000000000000 : ℝ) := by
  have h0 : (0:ℝ) ≤ (2 * α) := by rw [α_eq]; norm_num
  have hl := sin_ge15 h0
  have hu := sin_le13 h0
  rw [α_eq] at hl hu ⊢
  constructor
  · refine le_trans ?_ hl; norm_num
  · refine le_trans hu ?_; norm_num


/-- The square of the queen's first segment. -/
theorem AK_sq : AK ^ 2 = 1 + r0 ^ 2 + 2 * r0 * Real.cos (α / 2) := by
  have hca := Real.sin_sq_add_cos_sq (α / 2)
  rw [AK, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  simp only [sq_abs, A, K, E, PiLp.smul_apply, smul_eq_mul, circlePoint_zero, circlePoint_one,
    Real.cos_pi, Real.sin_pi, Real.cos_neg, Real.sin_neg]
  linear_combination r0 ^ 2 * hca

/-- Rational enclosure of `AK = dist A K`, the length of the queen's first segment, between
`1962629489401 / 1250000000000` and `15701035915209 / 10000000000000`.
Derived from `AK_sq` and the enclosure `ca_b` of `Real.cos (α / 2)`, using `0 ≤ AK`. -/
theorem AK_b : (1962629489401 / 1250000000000 : ℝ) ≤ AK ∧ AK ≤ (15701035915209 /
    10000000000000 : ℝ) := by
  have h := AK_sq
  have hc := ca_b
  have h0 : 0 ≤ AK := dist_nonneg
  rw [r0_eq] at h
  constructor <;> nlinarith [hc.1, hc.2]

/-- Product of interval bounds, for non-negative lower bounds: if `xl ≤ x ≤ xh`,
`yl ≤ y ≤ yh`, `0 ≤ xl` and `0 ≤ yl`, then `xl * yl ≤ x * y ≤ xh * yh`.
The non-negativity hypotheses are what make `mul_le_mul` apply in both directions. -/
theorem mul_bounds {x y xl xh yl yh : ℝ} (hx : xl ≤ x ∧ x ≤ xh) (hy : yl ≤ y ∧ y ≤ yh)
    (hxl : 0 ≤ xl) (hyl : 0 ≤ yl) : xl * yl ≤ x * y ∧ x * y ≤ xh * yh :=
  ⟨mul_le_mul hx.1 hy.1 hyl (le_trans hxl hx.1),
    mul_le_mul hx.2 hy.2 (le_trans hyl hy.1) (le_trans hxl (le_trans hx.1 hx.2))⟩

/-- Replacing the coefficients by upper bounds and `cos u`, `sin u` by their Taylor polynomials
`X`, `Y` (errors at most `dc`, `ds`), for the sign pattern of both segment phases. -/
theorem glue2 {u cu su a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 X Y dc ds uh : ℝ}
    (hu : 0 ≤ u) (huh : u ≤ uh) (hcl : X - dc ≤ cu) (hcu : cu ≤ X) (hsl : Y - ds ≤ su)
    (hsu : su ≤ Y) (hc0 : 0 ≤ cu) (hs0 : 0 ≤ su)
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5)
    (hb2 : b2 ≤ 0) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4) (hb5 : b5 ≤ 0) :
    a0 + a1 * u + (a2 + a3 * u) * cu + (a4 + a5 * u) * su ≤
      b0 + b1 * u + (b2 + b3 * u) * X + (b4 + b5 * u) * Y - b2 * dc - b5 * uh * ds := by
  have hds : 0 ≤ ds := by linarith
  have e1 : a1 * u ≤ b1 * u := mul_le_mul_of_nonneg_right h1 hu
  have e2 : a2 * cu ≤ b2 * cu := mul_le_mul_of_nonneg_right h2 hc0
  have e3 : a3 * (u * cu) ≤ b3 * (u * cu) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hu hc0)
  have e4 : a4 * su ≤ b4 * su := mul_le_mul_of_nonneg_right h4 hs0
  have e5 : a5 * (u * su) ≤ b5 * (u * su) := mul_le_mul_of_nonneg_right h5 (mul_nonneg hu hs0)
  have f2 : b2 * cu ≤ b2 * (X - dc) := mul_le_mul_of_nonpos_left hcl hb2
  have f3 : b3 * (u * cu) ≤ b3 * (u * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcu hu) hb3
  have f4 : b4 * su ≤ b4 * Y := mul_le_mul_of_nonneg_left hsu hb4
  have f5 : b5 * (u * su) ≤ b5 * (u * (Y - ds)) :=
    mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hsl hu) hb5
  have f6 : -b5 * (u * ds) ≤ -b5 * (uh * ds) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huh hds) (by linarith)
  linear_combination e1 + e2 + e3 + e4 + e5 + f2 + f3 + f4 + f5 + f6 + h0

/-! ### The segment `AK` -/

/-- The Taylor polynomial of `cos` of degree 12 (an upper bound for `x ≥ 0`). -/
noncomputable def Uc12 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600

/-- The Taylor polynomial of `sin` of degree 13 (an upper bound for `x ≥ 0`). -/
noncomputable def Us13 (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 /
      6227020800

/-- The Taylor polynomial of `cos` of degree 6 (a lower bound for `x ≥ 0`). -/
noncomputable def Lc6 (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720

/-- The rational polynomial bounding the clockwise cost on the segment `AK`. -/
noncomputable def Pcw (u : ℝ) : ℝ :=
  (-44363133830238479754487007630943 / 10000000000000000000000000000000 : ℝ) + (3779553271 /
      1000000000 : ℝ) * u + ((-923782807 / 1000000000 : ℝ) + (634683399 / 500000000 : ℝ) * u) *
      Uc12 u +
    ((3001254151 / 1000000000 : ℝ) + (-2872213273 / 1000000000 : ℝ) * u) * Us13 u

/-- The rational polynomial bounding the counter-clockwise cost on the segment `AK`, in terms of
the displacement `u` along that segment: the same shape as `Pcw`, with `Uc12` (degree-12 Taylor
polynomial of `Real.cos`) and `Us13` (degree-13 Taylor polynomial of `Real.sin`) substituted for
`Real.cos u` and `Real.sin u`. `Pccw_0` shows it is non-positive on `[0, 7851 / 5000]`. -/
noncomputable def Pccw (u : ℝ) : ℝ :=
  (-22181566864719058711707738192119 / 5000000000000000000000000000000 : ℝ) + (3779553271 /
      1000000000 : ℝ) * u + ((-157877589 / 62500000 : ℝ) + (1144923177 / 500000000 : ℝ) * u) *
      Uc12 u +
    ((932740033 / 500000000 : ℝ) + (-1074419009 / 500000000 : ℝ) * u) * Us13 u

/-- The rational polynomial in `β` bounding the cost on the radius `KE`: a square in
`925734641 / 10^11 + β`, minus `1`, minus a square in `75383691379 / 62500000000 - β`, plus twice
that quantity times `Lc6 β` (the degree-6 Taylor polynomial of `Real.cos`), minus `6 / 10^10`.
`G3_0`, `G3_1` and `G3_2` show it is non-negative on their respective pieces of the `β`-interval. -/
noncomputable def G3 (β : ℝ) : ℝ :=
  ((925734641 / 100000000000 : ℝ) + β) ^ 2 - 1 - ((75383691379 / 62500000000 : ℝ) - β) ^ 2 + 2 *
      ((75383691379 / 62500000000 : ℝ) - β) * Lc6 β - 6 * (1 / 10000000000 : ℝ)

/-- `Pcw u ≤ 0` for `u` from `0` to `157 / 200`, one piece of the
partition of `[0, 7851 / 5000]` into the five pieces handled by `Pcw_0`–`Pcw_4`:
one piece of the Bernstein-certificate check that the clockwise cost on the segment
`AK` stays within `bound`. -/
theorem Pcw_0 {u : ℝ} (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (157 / 200 : ℝ)) :
    Pcw u ≤ 0 := by
  unfold Pcw Uc12 Us13
  linear_combination (109774769971688406537189391628171264 /
      691043118770656541832252590631125 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (1407425738703541691520651482794397696 / 691043118770656541832252590631125 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (8337449491888185410884234638163585024 / 691043118770656541832252590631125 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (90718337546494572431410815657963020288 / 2073129356311969625496757771893375 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (224994092714523115992323743059398305792 / 2073129356311969625496757771893375 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (403526658937559522283453026918796611584 / 2073129356311969625496757771893375 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (1618587474393518943535029841610584752128 / 6219388068935908876490273315680125 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (546106626823719806343623703878071334144 / 2073129356311969625496757771893375 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (8827110412885426263849952914838381052396 / 43535716482551362135431913209760875 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (92504959015848902912319118122615419518627 / 783642896685924518437774437775695750 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (641303300344287631149670176497588520104843 / 12538286346974792295004391004411132000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (440940987069589235845779905420076466064085797 /
        27584229963344543049009660209704490400000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (225391142554370760307920724358762597405250349531 /
        66202151912026903317623184503290776960000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (112725608576011058703347942356710237611700535933 /
        255000881438918442408622636605268177920000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (302760170549231326950094314131450661124127757403459 /
        11475039664751329908388018647237068006400000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- `Pcw u ≤ 0` for `u` from `157 / 200` to `589 / 500`, one piece of the
partition of `[0, 7851 / 5000]` into the five pieces handled by `Pcw_0`–`Pcw_4`:
one piece of the Bernstein-certificate check that the clockwise cost on the segment
`AK` stays within `bound`. -/
theorem Pcw_1 {u : ℝ} (h0 : (157 / 200 : ℝ) ≤ u) (h1 : u ≤ (589 / 500 : ℝ)) :
    Pcw u ≤ 0 := by
  unfold Pcw Uc12 Us13
  linear_combination (37845021318653915868761789266431332640515969675432375 /
      89121957977681482571953163925178651621231951872 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (119409567875444564924054421499899034677396138420491275 /
        22280489494420370642988290981294662905307987968 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (4871559820667191928662381678785712477088663121471535 /
        155807618842100494006911125743319321016139776 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (23934936290865766961617322995522972535178867923635279 /
        214235475907888179259502797897064066397192192 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (7597496857831275594238370176242399325843045955107819 /
        27822789078946516786948415311307021610024960 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (117523903576358686145470793645006118733450964635569691 /
        243449404440782021885798633973936439087718400 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (258173114477806169962368439485191080003125725285490457 /
        405749007401303369809664389956560731812864000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (80502066363377059521922510563291032650010540415031777 /
        126796564812907303065520121861425228691520000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (1221415537320065757638903925139745042243811104976866053 /
        2535931296258146061310402437228504573830400000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (2627306192805352141435170914829073908001782785444841331 /
        9509742360968047729914009139606892151864000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (5604506637046258507611968162668290848552767146601106737 /
        47548711804840238649570045698034460759320000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (1692384904782983717760025557286208981376658747300310857 /
        46699627665468091530827723453426702531475000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (24791651302113345482834399309326186407403505565575990173 /
        3268973936582766407157940641739869177203250000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (4664970814166133725028452429978196043349159080490608961 /
        4829166042679086737846957766206624920868437500000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (14992048058746517815695994841054468958673315918957002031 /
        265604132347349770581582677141364370647764062500000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- `Pcw u ≤ 0` for `u` from `589 / 500` to `687 / 500`, one piece of the
partition of `[0, 7851 / 5000]` into the five pieces handled by `Pcw_0`–`Pcw_4`:
one piece of the Bernstein-certificate check that the clockwise cost on the segment
`AK` stays within `bound`. -/
theorem Pcw_2 {u : ℝ} (h0 : (589 / 500 : ℝ) ≤ u) (h1 : u ≤ (687 / 500 : ℝ)) :
    Pcw u ≤ 0 := by
  unfold Pcw Uc12 Us13
  linear_combination (14992048058746517815695994841054468958673315918957002031 /
      15643146817721990444885213972948582400000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (13328979083190269784155299211953870898930612173760573273 /
        1117367629837285031777515283782041600000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (35351504721041027146358643851899134011334954009477435277 /
        515708136847977706974237823284019200000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (941225525620707424729492938331076941038591840677054027 /
        3906879824605891719501801691545600000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (9034712274372041350559066081944533694178390814153405551 /
        15627519298423566878007206766182400000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (7824257022554963165716543823066944138140835895046889433 /
        7813759649211783439003603383091200000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (2239592178778134227152049377327421925743642760986415013 /
        1736391033158174097556356307353600000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (634985338016406185457210215869579431062389700657321393 /
        506447384671134111787270589644800000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (1603022123186792578204564906923037772781441439810749157 /
        1736391033158174097556356307353600000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (148068365880138036151571617930576556039440469459765659 /
        289398505526362349592726051225600000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (121393423241150442111706538470769007337260775408447997 /
        578797011052724699185452102451200000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (97953902816632964623262699679827176346408079062702651 /
        1591691780394992922759993281740800000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (25870983068686540099047057273501690159283243099022911 /
        2122255707193323897013324375654400000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (20077255674407118021014928043468639411485759021762313 /
        13794662096756605330586608441753600000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (1383930273965430692455973553974057671719208209868189 /
        17556842668599315875292047107686400000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- `Pcw u ≤ 0` for `u` from `687 / 500` to `184 / 125`, one piece of the
partition of `[0, 7851 / 5000]` into the five pieces handled by `Pcw_0`–`Pcw_4`:
one piece of the Bernstein-certificate check that the clockwise cost on the segment
`AK` stays within `bound`. -/
theorem Pcw_3 {u : ℝ} (h0 : (687 / 500 : ℝ) ≤ u) (h1 : u ≤ (184 / 125 : ℝ)) :
    Pcw u ≤ 0 := by
  unfold Pcw Uc12 Us13
  linear_combination (1383930273965430692455973553974057671719208209868189 /
      1071584635534626213091555609600000000000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (6398110841613023707508049809418815938812027975971981 /
        420979678245746012285968275200000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (662758533512835476970294857126899424852660964771871 /
        8095763043187423313191697600000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (405052352566651963529435765184851662354897497735791 /
        1517955570597641871223443300000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (20218544334134787890878786884090190684100758705103 / 34498990240855497073260075000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (3939432048037640281141771209613443728815493619721 / 4312373780106937134157509375000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (3351324318120310434342358202846306727075572309399 / 3234280335080202850618132031250000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (406650417756954183980728839989644175769629288737 / 471665882199196249048477587890625 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (846306746658917025134582511839882524925575676533 / 1617140167540101425309066015625000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (1656669896085077621328355494614987841978054063647 / 7277130753930456413890797070312500 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (1005544918051648355348261488860276974897523592991 / 14554261507860912827781594140625000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (52540614403427499183517738750737245873269685693 / 3638565376965228206945398535156250 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (1098711571327483563659307423170847369033678148957 / 480290629759410123316792606640625000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (362739372545386374726253547129908171128981931807 / 1040629697812055267186383981054687500 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (559738919603220420978578712913310628805745821471 /
        14568815769368773740609375734765625000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

/-- `Pcw u ≤ 0` for `u` from `184 / 125` to `7851 / 5000`, one piece of the
partition of `[0, 7851 / 5000]` into the five pieces handled by `Pcw_0`–`Pcw_4`:
one piece of the Bernstein-certificate check that the clockwise cost on the segment
`AK` stays within `bound`. -/
theorem Pcw_4 {u : ℝ} (h0 : (184 / 125 : ℝ) ≤ u) (h1 : u ≤ (7851 / 5000 : ℝ)) :
    Pcw u ≤ 0 := by
  unfold Pcw Uc12 Us13
  linear_combination (143293163418424427770516150505807520974270930296576000 /
      3837602479686424963556164481898427947899841 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (2713591575485985082436719365318749731358036277729382400 /
        3837602479686424963556164481898427947899841 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (6213896102975982719373298754438274258048224569963509760 /
        885600572235328837743730265053483372592271 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (1790086797043489788639733512599023951094853110662979584 /
        42171455820729944654463345954927779647251 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (3233484679522000809694721732976628393216801180535584768 /
        19168843554877247570210611797694445294205 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (311996798129963164357296889030845887075957542904017801216 /
        670909524420703664957371412919305585297175 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (344071561729792134292651991773955149367418612250149797888 /
        372727513567057591642984118288503102942875 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (838575752689567044192423637174665508116169086599842011392 /
        621212522611762652738306863814171838238125 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (13698664939155260410548617262909303550928493214804796081132 /
        9318187839176439791074602957212577573571875 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (37031070384975660504954305504459808206061970731766269438211 /
        31060626130588132636915343190708591911906250 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (252537354544984104357623854937958560875587937572129543826847 /
        354978584349578658707603922179526764707500000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    ((47 * 10 ^ 60 + 448733199594808500177739236728324699235887452510933844119107) /
        156190577113814609831345725758991776471300000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    ((5129 * 10 ^ 60 + 102419860312557590775461154466515619540597454168141198209337) /
        58311148789157454337035737616690263215952000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    ((469601 * 10 ^ 60 + 801533790574070516189555544207372236897661772278283945215711) /
        30321797370361876255258583560678936872295040000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    ((1519642 * 10 ^ 60 + 358470384157873428160766601153502716525108540590612266370611) /
        1212871894814475050210343342427157474891801600000000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

theorem Pcw_nonpos {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ (7851 / 5000 : ℝ)) : Pcw u ≤ 0 := by
  rcases le_total u (157 / 200 : ℝ) with g0 | g0
  · exact Pcw_0 h0 g0
  rcases le_total u (589 / 500 : ℝ) with g1 | g1
  · exact Pcw_1 g0 g1
  rcases le_total u (687 / 500 : ℝ) with g2 | g2
  · exact Pcw_2 g1 g2
  rcases le_total u (184 / 125 : ℝ) with g3 | g3
  · exact Pcw_3 g2 g3
  exact Pcw_4 g3 h1

theorem Pccw_0 {u : ℝ} (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (7851 / 5000 : ℝ)) :
    Pccw u ≤ 0 := by
  unfold Pccw Uc12 Us13
  linear_combination (42494841289940257216440110097801513671875000000000000 /
      3380256705883097717088425093655988884190518881995507401 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 14)) +
    (518881952309601833452036541369221191406250000000000000 /
        3380256705883097717088425093655988884190518881995507401 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 13)) +
    (2891764945969485649371831268899937744140625000000000000 /
        3380256705883097717088425093655988884190518881995507401 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 12)) +
    (9730909233470698989605879763099750976562500000000000000 /
        3380256705883097717088425093655988884190518881995507401 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 11)) +
    (22037034658165032579463932268446190185546875000000000000 /
        3380256705883097717088425093655988884190518881995507401 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 10)) +
    (35426239154065092433561929918161325683593750000000000000 /
        3380256705883097717088425093655988884190518881995507401 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 9)) +
    (13845449799881069367714466480669666220703125000000000000 /
        1126752235294365905696141697885329628063506293998502467 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 8)) +
    (83788856468513234259240867460937887842062500000000000000 /
        7887265647060561339872991885197307396444544057989517269 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (53326449096276557644096046166932917569158023437500000000 /
        7887265647060561339872991885197307396444544057989517269 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 8) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (73912737355508819273309082149427457430487971603066406250 /
        23661796941181684019618975655591922189333632173968551807 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 9) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (27510648526734016817126845111442917804259115793491146875 /
        27042053647064781736707400749247911073524151055964059208 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 10) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (1844272728109151036040745864585093991258275254823769626975 /
        8328952523295952774905879430768356610645438525236930236064 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 11) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (970533084669211233696144207853742513825753672756546314304557 / (33 * 10 ^ 60 +
        315810093183811099623517723073426442581754100947720944256000) : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 12) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    ((7953 * 10 ^ 60 + 555302299096057573357244512971861771886389492390859972951181) / (4331055 *
        10 ^ 60 + 312113895442951057303999545437535628033123203722753280000000) : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 13) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    ((754361 * 10 ^ 60 + 886566723582779277125742052091809983302604449510023536232163) /
        (43310553121 * 10 ^ 60 +
        138954429510573039995454375356280331232037227532800000000000) : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 14) (pow_nonneg (sub_nonneg.2 h1) 0))

theorem Pccw_nonpos {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ (7851 / 5000 : ℝ)) : Pccw u ≤ 0 := by
  exact Pccw_0 h0 h1

theorem G3_0 {β : ℝ} (h0 : (206139 / 1000000 : ℝ) ≤ β) (h1 : β ≤ (103 / 250 : ℝ)) :
    0 ≤ G3 β := by
  unfold G3 Lc6
  linear_combination (10131389124793187241815703496189140017690443609 /
      39170449501199077164566082718414331552500000 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (103739863276239056303521826721113184952739788109 /
        39170449501199077164566082718414331552500000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (87336761017119329655357526071125292884358758 / 9792612375299769291141520679603582888125 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (227229002014439212969125378103362607698656 / 15668179800479630865826433087365732621 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (598893725739838099250627693151569761792000 / 47004539401438892597479299262097197863 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (286622860449703588104013436437309952000000 / 47004539401438892597479299262097197863 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (207161401787499252359363407657779200000000 / 141013618204316677792437897786291593589 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (6524074311252699827618584115200000000000 / 47004539401438892597479299262097197863 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 0))

theorem G3_1 {β : ℝ} (h0 : (103 / 250 : ℝ) ≤ β) (h1 : β ≤ (103 / 200 : ℝ)) :
    0 ≤ G3 β := by
  unfold G3 Lc6
  linear_combination (127423326391654293508175471 / 7206292180223847656250 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (1990311618099162590823357323 / 21618876540671542968750 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (90015489852647052561886323 / 480419478681589843750 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (10599001268649909895038673 / 57650337441790781250 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (23255968628416574206871779 / 276721619720595750000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (160804410321112148514909 / 12298738654248700000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (350998207125076577806787 / 295169727701968800000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (228937005707426902502269 / 177101836621181280000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 0))

theorem G3_2 {β : ℝ} (h0 : (103 / 200 : ℝ) ≤ β) (h1 : β ≤ (30867 / 50000 : ℝ)) :
    0 ≤ G3 β := by
  unfold G3 Lc6
  linear_combination (2235712946361590844748720703125 / 1653409482038323806573395514 : ℝ) *
      (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 0) (pow_nonneg (sub_nonneg.2 h1) 7)) +
    (2082589145889993003796968906250 / 118100677288451700469528251 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 1) (pow_nonneg (sub_nonneg.2 h1) 6)) +
    (35139015239056383753592145396875 / 314935139435871201252075336 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 2) (pow_nonneg (sub_nonneg.2 h1) 5)) +
    (110120562625913965280235685184425 / 314935139435871201252075336 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 3) (pow_nonneg (sub_nonneg.2 h1) 4)) +
    (1234834899313767751262996779361489 / 2099567596239141341680502240 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 4) (pow_nonneg (sub_nonneg.2 h1) 3)) +
    (7312049973682390386729032812410227 / 13390099465810850393370550000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 5) (pow_nonneg (sub_nonneg.2 h1) 2)) +
    (173772492967006194923758148113572464223 / 656114873824731669275156950000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 6) (pow_nonneg (sub_nonneg.2 h1) 1)) +
    (241315501255137924788927173261240326061 / 4592804116773121684926098650000000 : ℝ) *
        (mul_nonneg (pow_nonneg (sub_nonneg.2 h0) 7) (pow_nonneg (sub_nonneg.2 h1) 0))

theorem G3_nonneg {β : ℝ} (h0 : (206139 / 1000000 : ℝ) ≤ β) (h1 : β ≤ (30867 / 50000 : ℝ)) : 0 ≤
    G3 β := by
  rcases le_total β (103 / 250 : ℝ) with g0 | g0
  · exact G3_0 h0 g0
  rcases le_total β (103 / 200 : ℝ) with g1 | g1
  · exact G3_1 g0 g1
  exact G3_2 g1 h1

theorem trig_u {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ (15701035915209 / 10000000000000 : ℝ)) :
    Uc12 u - (7 / 1000000000 : ℝ) ≤ Real.cos u ∧ Real.cos u ≤ Uc12 u ∧ Us13 u - (1 /
        1000000000 : ℝ) ≤ Real.sin u ∧
      Real.sin u ≤ Us13 u ∧ 0 ≤ Real.cos u ∧ 0 ≤ Real.sin u := by
  have hpi := pi_gt'
  have p14 : u ^ 14 ≤ ((15701035915209 / 10000000000000 : ℝ)) ^ 14 := pow_le_pow_left₀ h0 h1 14
  have p15 : u ^ 15 ≤ ((15701035915209 / 10000000000000 : ℝ)) ^ 15 := pow_le_pow_left₀ h0 h1 15
  have a1 := cos_ge14 h0
  have a2 := cos_le12 h0
  have a3 := sin_ge15 h0
  have a4 := sin_le13 h0
  have n14 : ((15701035915209 / 10000000000000 : ℝ)) ^ 14 / 87178291200 ≤ (7 / 1000000000 : ℝ) :=
      by norm_num
  have n15 : ((15701035915209 / 10000000000000 : ℝ)) ^ 15 / 1307674368000 ≤ (1 / 1000000000 : ℝ) :=
      by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Uc12; linarith
  · unfold Uc12; linarith
  · unfold Us13; linarith
  · unfold Us13; linarith
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  · exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)

theorem phase2_cw_core {u K ca sa c2 s2 cu su : ℝ} (hK : (1962629489401 / 1250000000000 : ℝ) ≤
    K ∧ K ≤ (15701035915209 / 10000000000000 : ℝ))
    (hca : (94984701775363 / 100000000000000 : ℝ) ≤ ca ∧ ca ≤ (949847017753631 /
        1000000000000000 : ℝ)) (hsa : (312714954654449 / 1000000000000000 : ℝ) ≤ sa ∧ sa ≤
        (6254299093089 / 20000000000000 : ℝ))
    (hc : (58835787147271 / 200000000000000 : ℝ) ≤ c2 ∧ c2 ≤ (58835787214013 /
        200000000000000 : ℝ)) (hs : (477875180818011 / 500000000000000 : ℝ) ≤ s2 ∧ s2 ≤
        (477875180832163 / 500000000000000 : ℝ))
    (hu0 : 0 ≤ u) (hu1 : u ≤ (15701035915209 / 10000000000000 : ℝ)) (hcl : Uc12 u - (7 /
        1000000000 : ℝ) ≤ cu) (hcu : cu ≤ Uc12 u)
    (hsl : Us13 u - (1 / 1000000000 : ℝ) ≤ su) (hsu : su ≤ Us13 u) (hc0 : 0 ≤ cu) (hs0 : 0 ≤ su) :
    K * (2 - 2 * (c2 * cu - s2 * su)) + 2 * u * ((1 + r0 * ca) * (c2 * cu - s2 * su) + r0 * sa *
        (s2 * cu + c2 * su) - (1 + r0 * ca)) +
      K * u ^ 2 ≤ K * (bound - 1 - α - u) ^ 2 := by
  rw [r0_eq, bound_eq, α_eq]
  have p0 := mul_bounds hK hc (by norm_num) (by norm_num)
  have p1 := mul_bounds hK hs (by norm_num) (by norm_num)
  have p2 := mul_bounds hca hc (by norm_num) (by norm_num)
  have p3 := mul_bounds hsa hs (by norm_num) (by norm_num)
  have p4 := mul_bounds hsa hc (by norm_num) (by norm_num)
  have p5 := mul_bounds hca hs (by norm_num) (by norm_num)
  have g := glue2 (u := u) (cu := cu) (su := su) (X := Uc12 u) (Y := Us13 u) (uh :=
      (15701035915209 / 10000000000000 : ℝ))
    (dc := (7 / 1000000000 : ℝ)) (ds := (1 / 1000000000 : ℝ))
    (a0 := K * (2 - (21967 / 10000) ^ 2))
    (a1 := 2 * (21967 / 10000) * K - 2 * (1 + 5888 / 10000 * ca))
    (a2 := -2 * (K * c2))
    (a3 := 2 * (c2 + 5888 / 10000 * (ca * c2) + 5888 / 10000 * (sa * s2)))
    (a4 := 2 * (K * s2))
    (a5 := 2 * (5888 / 10000 * (sa * c2) - s2 - 5888 / 10000 * (ca * s2)))
    (b0 := (-2218156697 / 500000000 : ℝ))
    (b1 := (3779553271 / 1000000000 : ℝ))
    (b2 := (-923782807 / 1000000000 : ℝ))
    (b3 := (634683399 / 500000000 : ℝ))
    (b4 := (3001254151 / 1000000000 : ℝ))
    (b5 := (-2872213273 / 1000000000 : ℝ))
    hu0 hu1 hcl hcu hsl hsu hc0 hs0
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp := Pcw_nonpos hu0 (by linarith)
  unfold Pcw at hp
  linear_combination g + hp

theorem phase2_ccw_core {u K ca sa c1 s1 cu su : ℝ} (hK : (1962629489401 / 1250000000000 : ℝ) ≤
    K ∧ K ≤ (15701035915209 / 10000000000000 : ℝ))
    (hca : (94984701775363 / 100000000000000 : ℝ) ≤ ca ∧ ca ≤ (949847017753631 /
        1000000000000000 : ℝ)) (hsa : (312714954654449 / 1000000000000000 : ℝ) ≤ sa ∧ sa ≤
        (6254299093089 / 20000000000000 : ℝ))
    (hc : (80441871427093 / 100000000000000 : ℝ) ≤ c1 ∧ c1 ≤ (804418714270951 /
        1000000000000000 : ℝ)) (hs : (594062734170981 / 1000000000000000 : ℝ) ≤ s1 ∧ s1 ≤
        (594062734170983 / 1000000000000000 : ℝ))
    (hu0 : 0 ≤ u) (hu1 : u ≤ (15701035915209 / 10000000000000 : ℝ)) (hcl : Uc12 u - (7 /
        1000000000 : ℝ) ≤ cu) (hcu : cu ≤ Uc12 u)
    (hsl : Us13 u - (1 / 1000000000 : ℝ) ≤ su) (hsu : su ≤ Us13 u) (hc0 : 0 ≤ cu) (hs0 : 0 ≤ su) :
    K * (2 - 2 * (c1 * cu - s1 * su)) + 2 * u * ((1 + r0 * ca) * (c1 * cu - s1 * su) + r0 * sa *
        (-(s1 * cu + c1 * su)) - (1 + r0 * ca)) +
      K * u ^ 2 ≤ K * (bound - 1 - α - u) ^ 2 := by
  rw [r0_eq, bound_eq, α_eq]
  have p0 := mul_bounds hK hc (by norm_num) (by norm_num)
  have p1 := mul_bounds hK hs (by norm_num) (by norm_num)
  have p2 := mul_bounds hca hc (by norm_num) (by norm_num)
  have p3 := mul_bounds hsa hs (by norm_num) (by norm_num)
  have p4 := mul_bounds hca hs (by norm_num) (by norm_num)
  have p5 := mul_bounds hsa hc (by norm_num) (by norm_num)
  have g := glue2 (u := u) (cu := cu) (su := su) (X := Uc12 u) (Y := Us13 u) (uh :=
      (15701035915209 / 10000000000000 : ℝ))
    (dc := (7 / 1000000000 : ℝ)) (ds := (1 / 1000000000 : ℝ))
    (a0 := K * (2 - (21967 / 10000) ^ 2))
    (a1 := 2 * (21967 / 10000) * K - 2 * (1 + 5888 / 10000 * ca))
    (a2 := -2 * (K * c1))
    (a3 := 2 * (c1 + 5888 / 10000 * (ca * c1) - 5888 / 10000 * (sa * s1)))
    (a4 := 2 * (K * s1))
    (a5 := 2 * (-s1 - 5888 / 10000 * (ca * s1) - 5888 / 10000 * (sa * c1)))
    (b0 := (-2218156697 / 500000000 : ℝ))
    (b1 := (3779553271 / 1000000000 : ℝ))
    (b2 := (-157877589 / 62500000 : ℝ))
    (b3 := (1144923177 / 500000000 : ℝ))
    (b4 := (932740033 / 500000000 : ℝ))
    (b5 := (-1074419009 / 500000000 : ℝ))
    hu0 hu1 hcl hcu hsl hsu hc0 hs0
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, hK.1,
        hK.2, hca.1, hca.2, hsa.1, hsa.2, hc.1, hc.2, hs.1, hs.2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp := Pccw_nonpos hu0 (by linarith)
  unfold Pccw at hp
  linear_combination g + hp


/-- The squared distance from the queen on `AK` to a point of the circle, in scalars. -/
theorem phase2_alg {K ca sa cp sp t u : ℝ} (ht : t * K = u)
    (hK : K ^ 2 = 1 + r0 ^ 2 + 2 * r0 * ca) (hca : sa ^ 2 + ca ^ 2 = 1)
    (hp : sp ^ 2 + cp ^ 2 = 1) :
    K * ((-1 + t * (r0 * ca + 1) + cp) ^ 2 + (t * (-(r0 * sa)) - sp) ^ 2) =
      K * (2 - 2 * cp) + 2 * u * ((1 + r0 * ca) * cp + r0 * sa * sp - (1 + r0 * ca)) +
        K * u ^ 2 := by
  linear_combination K * hp + (2 * ((1 + r0 * ca) * cp + r0 * sa * sp - (1 + r0 * ca)) +
    K * (t * K + u)) * ht - K * t ^ 2 * hK + K * t ^ 2 * r0 ^ 2 * hca

/-- The squared distance from a point of the radius `0E` to a point of the circle. -/
theorem dist_rE_sq (r θ : ℝ) :
    dist (r • E) (circlePoint θ) ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos (θ + α / 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  simp only [sq_abs, E, PiLp.smul_apply, smul_eq_mul, circlePoint_zero, circlePoint_one,
    Real.cos_neg, Real.sin_neg]
  rw [Real.cos_add]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (α / 2) + Real.sin_sq_add_cos_sq θ

/-- The radius `KE` in the variable `β = π - 3α/2 - |AK| - v`, for `π ∈ (p₋, p₊)`,
`|AK| ∈ [K₋, K₊]`. -/
theorem phase3_core {β p K : ℝ} (hp : (157079632679 / 50000000000 : ℝ) < p ∧ p < (314159265359 /
    100000000000 : ℝ)) (hK : (1962629489401 / 1250000000000 : ℝ) ≤ K ∧ K ≤ (15701035915209 /
    10000000000000 : ℝ))
    (hβ0 : (206139 / 1000000 : ℝ) ≤ β) (hβ1 : β ≤ (30867 / 50000 : ℝ)) :
    1 + (r0 + p - 3 * α / 2 - K - β) ^ 2 - 2 * (r0 + p - 3 * α / 2 - K - β) * Real.cos β ≤
      (bound - 1 + α / 2 - p + β) ^ 2 := by
  have hG := G3_nonneg hβ0 hβ1
  unfold G3 Lc6 at hG
  have hc := cos_ge_taylor6 (show 0 ≤ β by linarith)
  have hc1 := Real.cos_le_one β
  have hc2 := Real.neg_one_le_cos β
  rw [r0_eq, α_eq, bound_eq]
  have hQ1 : 0 ≤ (1 / 10000000000 : ℝ) + ((5888 / 10000 + p - 3 * (6361 / 10000) / 2 - K) -
      (75383691379 / 62500000000 : ℝ)) := by
    linarith [hp.1, hp.2, hK.1, hK.2]
  have hQ2 : 0 ≤ (1 / 10000000000 : ℝ) - ((5888 / 10000 + p - 3 * (6361 / 10000) / 2 - K) -
      (75383691379 / 62500000000 : ℝ)) := by
    linarith [hp.1, hp.2, hK.1, hK.2]
  have hW1 : 0 ≤ 6 + (2 * β - (5888 / 10000 + p - 3 * (6361 / 10000) / 2 - K) - (75383691379 /
      62500000000 : ℝ) +
      2 * Real.cos β) := by linarith [hp.1, hp.2, hK.1, hK.2]
  have hW2 : 0 ≤ 6 - (2 * β - (5888 / 10000 + p - 3 * (6361 / 10000) / 2 - K) - (75383691379 /
      62500000000 : ℝ) +
      2 * Real.cos β) := by linarith [hp.1, hp.2, hK.1, hK.2]
  have hB : ((925734641 / 100000000000 : ℝ) + β) ^ 2 ≤ (38328 / 10000 - 1 + 6361 / 10000 / 2 - p +
      β) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [hp.2]) 2
  have hcos : 2 * ((75383691379 / 62500000000 : ℝ) - β) * (1 - β ^ 2 / 2 + β ^ 4 / 24 - β ^ 6 /
      720) ≤
      2 * ((75383691379 / 62500000000 : ℝ) - β) * Real.cos β :=
    mul_le_mul_of_nonneg_left hc (by linarith)
  linear_combination hB + hcos + (1 / 2 : ℝ) * mul_nonneg hQ1 hW1 +
    (1 / 2 : ℝ) * mul_nonneg hQ2 hW2 + hG

/-- Queen on the segment `AK`, exit found by the clockwise servant. -/
theorem phase2_cw {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ AK) :
    1 + α + u + dist (A + (u / AK) • (K - A)) (circlePoint (Real.pi - 2 * α - u)) ≤ bound := by
  have hK := AK_b
  have hK0 : 0 < AK := by linarith [hK.1]
  have hu1 : u ≤ (15701035915209 / 10000000000000 : ℝ) := le_trans h1 hK.2
  have ht : u / AK * AK = u := div_mul_cancel₀ u hK0.ne'
  have hD : dist (A + (u / AK) • (K - A)) (circlePoint (Real.pi - 2 * α - u)) ^ 2 =
      (-1 + u / AK * (r0 * Real.cos (α / 2) + 1) + Real.cos (2 * α + u)) ^ 2 +
        (u / AK * (-(r0 * Real.sin (α / 2))) - Real.sin (2 * α + u)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      show Real.pi - 2 * α - u = Real.pi - (2 * α + u) by ring]
    simp only [sq_abs, A, K, E, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      circlePoint_zero, circlePoint_one, Real.cos_pi, Real.sin_pi, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_sub, Real.sin_pi_sub]
    ring
  have halg := phase2_alg (K := AK) (ca := Real.cos (α / 2)) (sa := Real.sin (α / 2))
    (cp := Real.cos (2 * α + u)) (sp := Real.sin (2 * α + u)) ht AK_sq
    (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
  have tr := trig_u h0 hu1
  have hcore := phase2_cw_core hK ca_b sa_b c2_b s2_b h0 hu1 tr.1 tr.2.1 tr.2.2.1 tr.2.2.2.1
    tr.2.2.2.2.1 tr.2.2.2.2.2
  rw [← Real.cos_add, ← Real.sin_add] at hcore
  have hR : 0 ≤ bound - 1 - α - u := by rw [bound_eq, α_eq]; linarith [hK.2]
  have hsq : dist (A + (u / AK) • (K - A)) (circlePoint (Real.pi - 2 * α - u)) ^ 2 ≤
      (bound - 1 - α - u) ^ 2 := by
    rw [hD]
    refine le_of_mul_le_mul_left ?_ hK0
    rw [halg]
    exact hcore
  nlinarith [dist_nonneg (x := A + (u / AK) • (K - A)) (y := circlePoint (Real.pi - 2 * α - u))]

/-- Queen on the segment `AK`, exit found by the counter-clockwise servant. -/
theorem phase2_ccw {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ AK) :
    1 + α + u + dist (A + (u / AK) • (K - A)) (circlePoint (Real.pi + α + u)) ≤ bound := by
  have hK := AK_b
  have hK0 : 0 < AK := by linarith [hK.1]
  have hu1 : u ≤ (15701035915209 / 10000000000000 : ℝ) := le_trans h1 hK.2
  have ht : u / AK * AK = u := div_mul_cancel₀ u hK0.ne'
  have hD : dist (A + (u / AK) • (K - A)) (circlePoint (Real.pi + α + u)) ^ 2 =
      (-1 + u / AK * (r0 * Real.cos (α / 2) + 1) + Real.cos (α + u)) ^ 2 +
        (u / AK * (-(r0 * Real.sin (α / 2))) - -Real.sin (α + u)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      show Real.pi + α + u = (α + u) + Real.pi by ring]
    simp only [sq_abs, A, K, E, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      circlePoint_zero, circlePoint_one, Real.cos_pi, Real.sin_pi, Real.cos_neg, Real.sin_neg,
      Real.cos_add_pi, Real.sin_add_pi]
    ring
  have hps : (-Real.sin (α + u)) ^ 2 + Real.cos (α + u) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.sin_sq_add_cos_sq _
  have halg := phase2_alg (K := AK) (ca := Real.cos (α / 2)) (sa := Real.sin (α / 2))
    (cp := Real.cos (α + u)) (sp := -Real.sin (α + u)) ht AK_sq
    (Real.sin_sq_add_cos_sq _) hps
  have tr := trig_u h0 hu1
  have hcore := phase2_ccw_core hK ca_b sa_b c1_b s1_b h0 hu1 tr.1 tr.2.1 tr.2.2.1 tr.2.2.2.1
    tr.2.2.2.2.1 tr.2.2.2.2.2
  rw [← Real.cos_add, ← Real.sin_add] at hcore
  have hR : 0 ≤ bound - 1 - α - u := by rw [bound_eq, α_eq]; linarith [hK.2]
  have hsq : dist (A + (u / AK) • (K - A)) (circlePoint (Real.pi + α + u)) ^ 2 ≤
      (bound - 1 - α - u) ^ 2 := by
    rw [hD]
    refine le_of_mul_le_mul_left ?_ hK0
    rw [halg]
    exact hcore
  nlinarith [dist_nonneg (x := A + (u / AK) • (K - A)) (y := circlePoint (Real.pi + α + u))]

/-- Queen on the radius `KE`, exit found by the clockwise servant. -/
theorem phase3_cw {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 - r0) :
    1 + α + AK + v + dist ((r0 + v) • E) (circlePoint (Real.pi - 2 * α - AK - v)) ≤ bound := by
  have hK := AK_b
  have hp : (157079632679 / 50000000000 : ℝ) < Real.pi ∧ Real.pi < (314159265359 /
      100000000000 : ℝ) := ⟨pi_gt', pi_lt'⟩
  have hd := dist_rE_sq (r0 + v) (Real.pi - 2 * α - AK - v)
  rw [show Real.pi - 2 * α - AK - v + α / 2 = Real.pi - 3 * α / 2 - AK - v by ring] at hd
  have hcore := phase3_core (β := Real.pi - 3 * α / 2 - AK - v) hp hK
    (by linarith [α_eq, r0_eq, hp.1, hK.2]) (by linarith [α_eq, r0_eq, hp.2, hK.1])
  have hR : 0 ≤ bound - 1 - α - AK - v := by linarith [bound_eq, α_eq, r0_eq, hK.2]
  have hsq : dist ((r0 + v) • E) (circlePoint (Real.pi - 2 * α - AK - v)) ^ 2 ≤
      (bound - 1 - α - AK - v) ^ 2 := by
    rw [hd]; linear_combination hcore
  nlinarith [dist_nonneg (x := (r0 + v) • E) (y := circlePoint (Real.pi - 2 * α - AK - v))]

/-- Queen on the radius `KE`, exit found by the counter-clockwise servant. -/
theorem phase3_ccw {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 - r0) :
    1 + α + AK + v + dist ((r0 + v) • E) (circlePoint (Real.pi + α + AK + v)) ≤ bound := by
  have hK := AK_b
  have hp : (157079632679 / 50000000000 : ℝ) < Real.pi ∧ Real.pi < (314159265359 /
      100000000000 : ℝ) := ⟨pi_gt', pi_lt'⟩
  have hd := dist_rE_sq (r0 + v) (Real.pi + α + AK + v)
  rw [show Real.pi + α + AK + v + α / 2 = -(Real.pi - 3 * α / 2 - AK - v) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_neg] at hd
  have hcore := phase3_core (β := Real.pi - 3 * α / 2 - AK - v) hp hK
    (by linarith [α_eq, r0_eq, hp.1, hK.2]) (by linarith [α_eq, r0_eq, hp.2, hK.1])
  have hR : 0 ≤ bound - 1 - α - AK - v := by linarith [bound_eq, α_eq, r0_eq, hK.2]
  have hsq : dist ((r0 + v) • E) (circlePoint (Real.pi + α + AK + v)) ^ 2 ≤
      (bound - 1 - α - AK - v) ^ 2 := by
    rw [hd]; linear_combination hcore
  nlinarith [dist_nonneg (x := (r0 + v) • E) (y := circlePoint (Real.pi + α + AK + v))]

end MobilityMatters.Survey.Evacuation.LemmasDiskPriorityTwo.Search2Cost
