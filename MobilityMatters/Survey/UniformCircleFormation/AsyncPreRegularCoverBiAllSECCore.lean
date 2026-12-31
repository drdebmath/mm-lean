module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs

@[expose] public section

/-!
# Uniform circle formation in ASYNC: analytic core of Lemma 5.2.17

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.2.16, 5.2.17 pp. 44-45 (slope argument)
and Obs. 4.1.1. Subtask of #1353.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.2.16-5.2.17 (analytic core) | `bas_core` | PROVED |

Proof (the route of the brief, in coordinates): with `H_l = h + ⟨ν_l, o - c⟩ > 0`, both points of
pair `l+1` are the rotated pair-`l` points scaled by `H_{l+1}/H_l`, so the tangential offset over
`H_l` is a constant `τ_k` per position `k` in the pair and `|z - c|² = H_l²(1 + τ_k²)`. The two
parities at distance `R` give `τ_0² = τ_1²`. If `o ≠ c`, a pair at distance `R` maximises
`⟨ν_l, o - c⟩`, hence is within `π/3` of `o - c` (`basc_exists_near`); for `τ_1 = τ_0` the vector
`-(o - c)` rotated by the pair's offset, and for `τ_1 = -τ_0` (then `τ_0² < 1/3` from the gap
`< δ/2 ≤ π/3`, `basc_cw_pair`) the vector `c - o`, puts every point at distance `R` in an open
half-plane, against `hsec`. So `o = c`, all `H_l = h`, and all distances are `R`. (`hne` is not
needed: `H_l > 0` already keeps the points off `c`.)
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The inner product with `!₂[a, b]` in coordinates. -/
theorem basc_inner2 (a b : ℝ) (v : P) : inner ℝ (!₂[a, b]) v = a * v.ofLp 0 + b * v.ofLp 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- The squared distance in coordinates. -/
theorem basc_dist_sq (x c : P) : dist x c ^ 2 = (x - c).ofLp 0 ^ 2 + (x - c).ofLp 1 ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [sq_abs]

/-- Two points `H e (1 ± i t)` (`e` a unit vector, `H > 0`) whose clockwise angle is below `π/3`
have `t² < 1/3`. -/
theorem basc_cw_pair {c x y : P} {H cs sn t : ℝ} (hH : 0 < H) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (hx0 : (x - c).ofLp 0 = H * (cs - sn * t)) (hx1 : (x - c).ofLp 1 = H * (sn + cs * t))
    (hy0 : (y - c).ofLp 0 = H * (cs + sn * t)) (hy1 : (y - c).ofLp 1 = H * (sn - cs * t))
    (hlt : cw c x y < Real.pi / 3) : t ^ 2 < 1 / 3 := by
  have hpi := Real.pi_pos
  have hb0 : (⟨cs, sn⟩ : ℂ) ≠ 0 := by
    intro h0
    have h1 : cs = 0 := by simpa using congrArg Complex.re h0
    have h2 : sn = 0 := by simpa using congrArg Complex.im h0
    rw [h1, h2] at hcs; norm_num at hcs
  have ha : (H : ℂ) * ⟨cs, sn⟩ ≠ 0 := mul_ne_zero (by exact_mod_cast hH.ne') hb0
  have hb : (⟨1, t⟩ : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hbc : (starRingEnd ℂ) (⟨1, t⟩ : ℂ) ≠ 0 := by simpa using hb
  have hxe : (⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ : ℂ) = ((H : ℂ) * ⟨cs, sn⟩) * ⟨1, t⟩ := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hx0, hx1] <;> ring
  have hye : (⟨(y - c).ofLp 0, (y - c).ofLp 1⟩ : ℂ) =
      ((H : ℂ) * ⟨cs, sn⟩) * (starRingEnd ℂ) ⟨1, t⟩ := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hy0, hy1] <;> ring
  have hang : ((argAt c x - argAt c y : ℝ) : Real.Angle) =
      ((2 * Complex.arg (⟨1, t⟩ : ℂ) : ℝ) : Real.Angle) := by
    unfold argAt
    rw [hxe, hye, Real.Angle.coe_sub, Complex.arg_mul_coe_angle ha hb,
      Complex.arg_mul_coe_angle ha hbc, Complex.arg_conj_coe_angle, two_mul, Real.Angle.coe_add]
    abel
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (argAt c x - argAt c y)
  have hsub := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 (argAt c x - argAt c y)
  unfold cw at hlt
  rw [zsmul_eq_mul] at hsub
  have hβ : |Complex.arg (⟨1, t⟩ : ℂ)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
  rw [abs_lt] at hβ
  have hv0 : 0 ≤ toIcoMod Real.two_pi_pos 0 (argAt c x - argAt c y) := hmem.1
  set v := toIcoMod Real.two_pi_pos 0 (argAt c x - argAt c y) with hv
  set d := toIcoDiv Real.two_pi_pos 0 (argAt c x - argAt c y) with hd
  have hm : v - 2 * Complex.arg (⟨1, t⟩ : ℂ) = 2 * Real.pi * ((k - d : ℤ) : ℝ) := by
    push_cast; linarith
  have h1 : (-1 : ℝ) < ((k - d : ℤ) : ℝ) := by nlinarith
  have h2 : ((k - d : ℤ) : ℝ) < 1 := by nlinarith
  have h1' : (-1 : ℤ) < k - d := by exact_mod_cast h1
  have h2' : k - d < 1 := by exact_mod_cast h2
  have hm0 : ((k - d : ℤ) : ℝ) = 0 := by
    have : k - d = 0 := by omega
    rw [this]; simp
  rw [hm0, mul_zero] at hm
  have hβ0 : 0 ≤ Complex.arg (⟨1, t⟩ : ℂ) := by linarith
  have ht0 : 0 ≤ t := by simpa using Complex.arg_nonneg_iff.mp hβ0
  have htan : Real.tan (Complex.arg (⟨1, t⟩ : ℂ)) = t := by rw [Complex.tan_arg]; simp
  have hlt6 : Complex.arg (⟨1, t⟩ : ℂ) < Real.pi / 6 := by linarith
  have htt := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hlt6
  rw [htan, Real.tan_pi_div_six] at htt
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := by positivity
  have h4 : t * Real.sqrt 3 < 1 := by rw [lt_div_iff₀ h3p] at htt; linarith
  nlinarith [mul_nonneg ht0 h3p.le]

/-- Among `N/2 = M` evenly spaced unit normals at angles `ψ - lδ` (`Mδ = 2π`, `δ ≤ 2π/3`) one is
within `π/3` of the direction of `u`. -/
theorem basc_exists_near {M : ℕ} (hM : 0 < M) (ψ u0 u1 δ : ℝ) (hδM : (M : ℝ) * δ = 2 * Real.pi)
    (hδ : 0 < δ) (hδ3 : δ ≤ 2 * Real.pi / 3) :
    ∃ l : ℕ, 0 ≤ Real.cos (ψ - l * δ) * u0 + Real.sin (ψ - l * δ) * u1 ∧
      u0 ^ 2 + u1 ^ 2 ≤ 4 * (Real.cos (ψ - l * δ) * u0 + Real.sin (ψ - l * δ) * u1) ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨ρ, φ, hρ, hu0, hu1⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ u0 = ρ * Real.cos φ ∧ u1 = ρ * Real.sin φ :=
    ⟨‖(⟨u0, u1⟩ : ℂ)‖, Complex.arg ⟨u0, u1⟩, norm_nonneg _,
      (Complex.norm_mul_cos_arg ⟨u0, u1⟩).symm, (Complex.norm_mul_sin_arg ⟨u0, u1⟩).symm⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |(ψ - φ) / δ - k| ≤ 1 / 2 := ⟨round ((ψ - φ) / δ), abs_sub_round _⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℝ) = (k : ℝ) - M * ((k / (M : ℤ) : ℤ) : ℝ) := by
    refine ⟨(k % (M : ℤ)).toNat, ?_⟩
    have h1 : ((k % (M : ℤ)).toNat : ℤ) = k % (M : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))
    have h2 := Int.emod_def k (M : ℤ)
    have h3 : (((k % (M : ℤ)).toNat : ℤ) : ℝ) = ((k - (M : ℤ) * (k / (M : ℤ)) : ℤ) : ℝ) := by
      rw [h1, h2]
    push_cast at h3
    exact h3
  refine ⟨l, ?_⟩
  have hcosx : 1 / 2 ≤ Real.cos (ψ - l * δ - φ) := by
    have e : ψ - l * δ - φ = ((ψ - φ) - k * δ) + ((k / (M : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hl, ← hδM]; ring
    rw [e, Real.cos_add_int_mul_two_pi]
    have hb : |(ψ - φ) - k * δ| ≤ Real.pi / 3 := by
      have : (ψ - φ) - k * δ = δ * ((ψ - φ) / δ - k) := by field_simp
      rw [this, abs_mul, abs_of_pos hδ]
      calc δ * |(ψ - φ) / δ - k| ≤ δ * (1 / 2) := by gcongr
        _ ≤ Real.pi / 3 := by linarith
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hb
  have hf : Real.cos (ψ - l * δ) * u0 + Real.sin (ψ - l * δ) * u1 =
      ρ * Real.cos (ψ - l * δ - φ) := by
    rw [hu0, hu1, Real.cos_sub (ψ - l * δ) φ]; ring
  have hcs := Real.cos_sq_add_sin_sq φ
  have hsq : u0 ^ 2 + u1 ^ 2 = ρ ^ 2 := by rw [hu0, hu1]; linear_combination ρ ^ 2 * hcs
  rw [hf, hsq]
  constructor
  · nlinarith
  · have h4 : 1 ≤ 4 * Real.cos (ψ - l * δ - φ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg ρ)]

/-- Analytic core of Lemma 5.2.17. Points `z l` (`N`-periodic) around `c` in a disk of radius `R`;
`z (l+2)` is the clockwise rotation by `δ = 4π/N` of `z l`, scaled from `c`; the pair
`z(2l+q), z(2l+q+1)` lies on the line `⟨ν_l, · - o⟩ = h` with `ν_l` at angle `ψ - lδ`, `c` strictly
inside every line; the gap inside a pair is the smaller one; the points at distance `R` are in no
open half-plane through `c` (Obs. 4.1.1). If a point of even index and one of odd index are at
distance `R`, all are. -/
theorem bas_core {z : ℕ → P} {c o : P} {N q i j : ℕ} {R h ψ : ℝ} (hN : 6 ≤ N) (hNe : Even N)
    (hq : q < 2) (hper : ∀ l, z (l + N) = z l) (hne : ∀ l, z l ≠ c)
    (hR : ∀ l, dist (z l) c ≤ R)
    (hrot : ∀ l, ∃ s : ℝ, 0 < s ∧ z (l + 2) - c = s •
      !₂[Real.cos (4 * Real.pi / (N : ℝ)) * (z l - c).ofLp 0 +
          Real.sin (4 * Real.pi / (N : ℝ)) * (z l - c).ofLp 1,
        -Real.sin (4 * Real.pi / (N : ℝ)) * (z l - c).ofLp 0 +
          Real.cos (4 * Real.pi / (N : ℝ)) * (z l - c).ofLp 1])
    (hgap : ∀ l, cw c (z l) (z (l + 1)) + cw c (z (l + 1)) (z (l + 2)) = 4 * Real.pi / (N : ℝ))
    (hin : ∀ l : ℕ, inner ℝ (!₂[Real.cos (ψ - (l : ℝ) * (4 * Real.pi / (N : ℝ))),
        Real.sin (ψ - (l : ℝ) * (4 * Real.pi / (N : ℝ)))]) (c - o) < h)
    (hline : ∀ l : ℕ, ∀ k < 2, inner ℝ (!₂[Real.cos (ψ - (l : ℝ) * (4 * Real.pi / (N : ℝ))),
        Real.sin (ψ - (l : ℝ) * (4 * Real.pi / (N : ℝ)))]) (z (2 * l + q + k) - o) = h)
    (hsmall : ∀ l : ℕ, cw c (z (2 * l + q)) (z (2 * l + q + 1)) <
      cw c (z (2 * l + q + 1)) (z (2 * l + q + 2)))
    (hsec : ∀ v : P, ∃ l, dist (z l) c = R ∧ 0 ≤ inner ℝ (z l - c) v)
    (hi : Even i) (hj : Odd j) (hzi : dist (z i) c = R) (hzj : dist (z j) c = R) :
    ∀ l, dist (z l) c = R := by
  obtain ⟨M, hM⟩ := hNe
  have hpi := Real.pi_pos
  have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hMpos : (0 : ℝ) < M := by
    have : (N : ℝ) = M + M := by exact_mod_cast hM
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 4 * Real.pi / (N : ℝ) := ⟨_, rfl⟩
  rw [← hδ] at hrot hgap hin hline
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ3 : δ ≤ 2 * Real.pi / 3 := by
    rw [hδ, div_le_div_iff₀ hNpos (by norm_num)]; nlinarith
  have hMδ : (M : ℝ) * δ = 2 * Real.pi := by
    rw [hδ]
    have : (N : ℝ) = M + M := by exact_mod_cast hM
    rw [this]; field_simp; ring
  -- coordinates
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, ∀ n, X n = (z n - c).ofLp 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, ∀ n, Y n = (z n - c).ofLp 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u : ℝ, u = (o - c).ofLp 0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u : ℝ, u = (o - c).ofLp 1 := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ f : ℕ → ℝ, ∀ l, f l = Real.cos (ψ - (l : ℝ) * δ) := ⟨_, fun _ => rfl⟩
  obtain ⟨sn, hsn⟩ : ∃ f : ℕ → ℝ, ∀ l, f l = Real.sin (ψ - (l : ℝ) * δ) := ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ l, H l = h + (cs l * u0 + sn l * u1) := ⟨_, fun _ => rfl⟩
  have hC2 : ∀ l, cs l ^ 2 + sn l ^ 2 = 1 := fun l => by
    rw [hcs, hsn]; exact Real.cos_sq_add_sin_sq _
  have hdist : ∀ n, dist (z n) c ^ 2 = X n ^ 2 + Y n ^ 2 := fun n => by
    rw [hX, hY]; exact basc_dist_sq _ _
  have hHpos : ∀ l, 0 < H l := by
    intro l
    have := hin l
    rw [basc_inner2] at this
    have e0 : (c - o).ofLp 0 = -u0 := by rw [hu0]; simp
    have e1 : (c - o).ofLp 1 = -u1 := by rw [hu1]; simp
    rw [e0, e1, ← hcs, ← hsn] at this
    rw [hH]; linarith
  have hL : ∀ l k, k < 2 → cs l * X (2 * l + q + k) + sn l * Y (2 * l + q + k) = H l := by
    intro l k hk
    have := hline l k hk
    rw [basc_inner2] at this
    have e0 : (z (2 * l + q + k) - o).ofLp 0 = X (2 * l + q + k) - u0 := by rw [hX, hu0]; simp
    have e1 : (z (2 * l + q + k) - o).ofLp 1 = Y (2 * l + q + k) - u1 := by rw [hY, hu1]; simp
    rw [e0, e1, ← hcs, ← hsn] at this
    rw [hH]; linarith
  have hR2 : ∀ n, ∃ s : ℝ, 0 < s ∧ X (n + 2) = s * (Real.cos δ * X n + Real.sin δ * Y n) ∧
      Y (n + 2) = s * (-Real.sin δ * X n + Real.cos δ * Y n) := by
    intro n
    obtain ⟨s, hs, he⟩ := hrot n
    exact ⟨s, hs, by simp [hX, hY, he], by simp [hX, hY, he]⟩
  have hcsS : ∀ l, cs (l + 1) = cs l * Real.cos δ + sn l * Real.sin δ := by
    intro l
    simp only [hcs, hsn, Nat.cast_add, Nat.cast_one]
    rw [show ψ - ((l : ℝ) + 1) * δ = (ψ - l * δ) - δ by ring, Real.cos_sub]
  have hsnS : ∀ l, sn (l + 1) = sn l * Real.cos δ - cs l * Real.sin δ := by
    intro l
    simp only [hcs, hsn, Nat.cast_add, Nat.cast_one]
    rw [show ψ - ((l : ℝ) + 1) * δ = (ψ - l * δ) - δ by ring, Real.sin_sub]
  have hstep : ∀ l k, k < 2 → ∃ s : ℝ, 0 < s ∧ H (l + 1) = s * H l ∧
      (-sn (l + 1) * X (2 * (l + 1) + q + k) + cs (l + 1) * Y (2 * (l + 1) + q + k)) =
        s * (-sn l * X (2 * l + q + k) + cs l * Y (2 * l + q + k)) := by
    intro l k hk
    obtain ⟨s, hs, e3, e4⟩ := hR2 (2 * l + q + k)
    have hidx : 2 * (l + 1) + q + k = 2 * l + q + k + 2 := by ring
    have e1 := hL (l + 1) k hk
    rw [hidx] at e1 ⊢
    have e2 := hL l k hk
    have e5 := hcsS l
    have e6 := hsnS l
    have e7 := Real.cos_sq_add_sin_sq δ
    refine ⟨s, hs, ?_, ?_⟩
    · linear_combination (-1) * e1 + cs (l + 1) * e3 +
        s * (Real.cos δ * X (2 * l + q + k) + Real.sin δ * Y (2 * l + q + k)) * e5 +
        sn (l + 1) * e4 +
        s * (-Real.sin δ * X (2 * l + q + k) + Real.cos δ * Y (2 * l + q + k)) * e6 +
        s * (cs l * X (2 * l + q + k) + sn l * Y (2 * l + q + k)) * e7 + s * e2
    · linear_combination (-sn (l + 1)) * e3 -
        s * (Real.cos δ * X (2 * l + q + k) + Real.sin δ * Y (2 * l + q + k)) * e6 +
        cs (l + 1) * e4 +
        s * (-Real.sin δ * X (2 * l + q + k) + Real.cos δ * Y (2 * l + q + k)) * e5 +
        s * (-sn l * X (2 * l + q + k) + cs l * Y (2 * l + q + k)) * e7
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℝ, ∀ l k,
      T l k = -sn l * X (2 * l + q + k) + cs l * Y (2 * l + q + k) := ⟨_, fun _ _ => rfl⟩
  have hinv : ∀ k, k < 2 → ∀ l, T l k * H 0 = T 0 k * H l := by
    intro k hk l
    induction l with
    | zero => rfl
    | succ l ih =>
      obtain ⟨s, -, e1, e2⟩ := hstep l k hk
      rw [hT (l + 1) k, e2, ← hT l k, e1]
      linear_combination s * ih
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℕ → ℝ, ∀ k, τ k = T 0 k / H 0 := ⟨_, fun _ => rfl⟩
  have hTl : ∀ l k, k < 2 →
      -sn l * X (2 * l + q + k) + cs l * Y (2 * l + q + k) = τ k * H l := by
    intro l k hk
    rw [← hT, hτdef]
    have := hinv k hk l
    have h0 := (hHpos 0).ne'
    field_simp
    linarith
  have hXY : ∀ l k, k < 2 → X (2 * l + q + k) = cs l * H l - sn l * (τ k * H l) ∧
      Y (2 * l + q + k) = sn l * H l + cs l * (τ k * H l) := by
    intro l k hk
    have e2 := hL l k hk
    have eT := hTl l k hk
    have e7 := hC2 l
    constructor
    · linear_combination cs l * e2 - sn l * eT - X (2 * l + q + k) * e7
    · linear_combination sn l * e2 + cs l * eT - Y (2 * l + q + k) * e7
  have hd2 : ∀ l k, k < 2 → dist (z (2 * l + q + k)) c ^ 2 = H l ^ 2 * (1 + τ k ^ 2) := by
    intro l k hk
    rw [hdist, (hXY l k hk).1, (hXY l k hk).2]
    linear_combination (H l ^ 2 * (1 + τ k ^ 2)) * hC2 l
  have hidx : ∀ n, ∃ l k, k < 2 ∧ n + M + M = 2 * l + q + k :=
    fun n => ⟨(n + M + M - q) / 2, (n + M + M - q) % 2, by omega, by omega⟩
  have hzN : ∀ n, z n = z (n + M + M) := fun n => by
    rw [← hper n, hM]; congr 1; omega
  have hratio : ∀ l k k', k < 2 → k' < 2 → dist (z (2 * l + q + k)) c = R →
      τ k' ^ 2 ≤ τ k ^ 2 := by
    intro l k k' hk hk' hd
    have h1 := hd2 l k hk
    rw [hd] at h1
    have h3 : dist (z (2 * l + q + k')) c ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg (hR _) 2
    rw [hd2 l k' hk', h1] at h3
    have hHl := hHpos l
    have := le_of_mul_le_mul_left h3 (by positivity)
    linarith
  obtain ⟨li, ki, hki, hi'⟩ := hidx i
  obtain ⟨lj, kj, hkj, hj'⟩ := hidx j
  have hzi' : dist (z (2 * li + q + ki)) c = R := by rw [← hi', ← hzN]; exact hzi
  have hzj' : dist (z (2 * lj + q + kj)) c = R := by rw [← hj', ← hzN]; exact hzj
  have hτ : τ 0 ^ 2 = τ 1 ^ 2 := by
    have a1 := hratio li ki 0 hki (by norm_num) hzi'
    have a2 := hratio li ki 1 hki (by norm_num) hzi'
    have a3 := hratio lj kj 0 hkj (by norm_num) hzj'
    have a4 := hratio lj kj 1 hkj (by norm_num) hzj'
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    have hne' : ki ≠ kj := by omega
    rcases (show ki = 0 ∨ ki = 1 by omega) with h0 | h0 <;>
      rcases (show kj = 0 ∨ kj = 1 by omega) with h1 | h1 <;>
      simp only [h0, h1] at a1 a2 a3 a4 hne' <;> first | exact absurd rfl hne' | linarith
  have hτk : ∀ k, k < 2 → τ k ^ 2 = τ 0 ^ 2 := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with h0 | h0 <;> simp [h0, hτ]
  have hall : ∀ l k, k < 2 → dist (z (2 * l + q + k)) c ^ 2 = H l ^ 2 * (1 + τ 0 ^ 2) := by
    intro l k hk; rw [hd2 l k hk, hτk k hk]
  have hmax : ∀ l k, k < 2 → dist (z (2 * l + q + k)) c = R → ∀ l', H l' ≤ H l := by
    intro l k hk hd l'
    have h1 := hall l k hk
    rw [hd] at h1
    have h3 : dist (z (2 * l' + q + k)) c ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg (hR _) 2
    rw [hall l' k hk, h1] at h3
    have := le_of_mul_le_mul_right h3 (by positivity)
    nlinarith [hHpos l, hHpos l']
  have hR0 : 0 ≤ R := hzi ▸ dist_nonneg
  by_cases hU : u0 ^ 2 + u1 ^ 2 = 0
  · have hu0' : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
    have hu1' : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
    have hHc : ∀ l, H l = h := fun l => by rw [hH, hu0', hu1']; ring
    intro n
    obtain ⟨l, k, hk, hn⟩ := hidx n
    rw [hzN n, hn]
    have e1 : dist (z (2 * l + q + k)) c ^ 2 = h ^ 2 * (1 + τ 0 ^ 2) := by
      rw [hall l k hk, hHc]
    have e2 : R ^ 2 = h ^ 2 * (1 + τ 0 ^ 2) := by rw [← hzi', hall li ki hki, hHc]
    have hd0 := dist_nonneg (x := z (2 * l + q + k)) (y := c)
    exact le_antisymm (hR _) (by nlinarith)
  · exfalso
    have hUpos : 0 < u0 ^ 2 + u1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hU)
    obtain ⟨l0, hf0, hf0'⟩ := basc_exists_near (M := M) (by exact_mod_cast hMpos) ψ u0 u1 δ hMδ
      hδpos hδ3
    rw [← hcs, ← hsn] at hf0 hf0'
    have hgood : ∀ l k, k < 2 → dist (z (2 * l + q + k)) c = R →
        0 < cs l * u0 + sn l * u1 ∧ u0 ^ 2 + u1 ^ 2 ≤ 4 * (cs l * u0 + sn l * u1) ^ 2 := by
      intro l k hk hd
      have h1 := hmax l k hk hd l0
      rw [hH, hH] at h1
      have hp0 : 0 < cs l0 * u0 + sn l0 * u1 := by
        rcases hf0.lt_or_eq with h | h
        · exact h
        · rw [← h] at hf0'; linarith
      constructor
      · linarith
      · nlinarith
    -- the point given by `hsec`
    have hpt : ∀ v : P, ∃ l k, k < 2 ∧ dist (z (2 * l + q + k)) c = R ∧
        0 ≤ v.ofLp 0 * X (2 * l + q + k) + v.ofLp 1 * Y (2 * l + q + k) := by
      intro v
      obtain ⟨n, hn, hn'⟩ := hsec v
      obtain ⟨l, k, hk, hnk⟩ := hidx n
      rw [hzN n, hnk] at hn hn'
      refine ⟨l, k, hk, hn, ?_⟩
      rw [real_inner_comm] at hn'
      have : v = !₂[v.ofLp 0, v.ofLp 1] := by
        ext m; fin_cases m <;> simp
      rw [this, basc_inner2] at hn'
      rw [hX, hY]
      simpa using hn'
    rcases mul_eq_zero.mp (show (τ 0 - τ 1) * (τ 0 + τ 1) = 0 by linear_combination hτ) with
      hτe | hτe
    · -- equal tangential offsets: `v = -(u rotated by the pair's direction)`
      obtain ⟨l, k, hk, hd, hv⟩ := hpt (!₂[-(u0 - τ 0 * u1), -(u1 + τ 0 * u0)])
      have htk : τ k = τ 0 := by
        rcases (show k = 0 ∨ k = 1 by omega) with h0 | h0
        · rw [h0]
        · rw [h0]; linarith
      obtain ⟨hgp, -⟩ := hgood l k hk hd
      have hHl := hHpos l
      obtain ⟨ex, ey⟩ := hXY l k hk
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
      rw [ex, ey, htk] at hv
      have key : -(u0 - τ 0 * u1) * (cs l * H l - sn l * (τ 0 * H l)) +
          -(u1 + τ 0 * u0) * (sn l * H l + cs l * (τ 0 * H l)) =
          -(H l * (1 + τ 0 ^ 2) * (cs l * u0 + sn l * u1)) := by ring
      rw [key] at hv
      have : 0 < H l * (1 + τ 0 ^ 2) * (cs l * u0 + sn l * u1) := by positivity
      linarith
    · -- opposite tangential offsets: `v = -u`, using the small gap inside a pair
      have hτ1 : τ 1 = -τ 0 := by linarith
      have hsm := hsmall 0
      simp only [mul_zero, zero_add] at hsm
      have hgq := hgap q
      have hcwlt : cw c (z q) (z (q + 1)) < Real.pi / 3 := by linarith
      obtain ⟨x0, y0⟩ := hXY 0 0 (by norm_num)
      obtain ⟨x1, y1⟩ := hXY 0 1 (by norm_num)
      simp only [mul_zero, zero_add, add_zero] at x0 y0 x1 y1
      rw [hτ1] at x1 y1
      have ht3 : τ 0 ^ 2 < 1 / 3 := by
        refine basc_cw_pair (hHpos 0) (hC2 0) ?_ ?_ ?_ ?_ hcwlt
        · rw [← hX, x0]; ring
        · rw [← hY, y0]; ring
        · rw [← hX, x1]; ring
        · rw [← hY, y1]; ring
      obtain ⟨l, k, hk, hd, hv⟩ := hpt (!₂[-u0, -u1])
      obtain ⟨hgp, hg4⟩ := hgood l k hk hd
      have hHl := hHpos l
      obtain ⟨ex, ey⟩ := hXY l k hk
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
      rw [ex, ey] at hv
      have hr : (cs l * u0 + sn l * u1) ^ 2 + (-sn l * u0 + cs l * u1) ^ 2 = u0 ^ 2 + u1 ^ 2 := by
        linear_combination (u0 ^ 2 + u1 ^ 2) * hC2 l
      have hr3 : (-sn l * u0 + cs l * u1) ^ 2 ≤ 3 * (cs l * u0 + sn l * u1) ^ 2 := by linarith
      have hsqk := hτk k hk
      have hp2 : 0 < (cs l * u0 + sn l * u1) ^ 2 := by positivity
      have hprod : (τ k * (-sn l * u0 + cs l * u1)) ^ 2 < (cs l * u0 + sn l * u1) ^ 2 := by
        rw [mul_pow, hsqk]
        have hA := mul_le_mul_of_nonneg_left hr3 (sq_nonneg (τ 0))
        have hB : 0 < (1 - 3 * τ 0 ^ 2) * (cs l * u0 + sn l * u1) ^ 2 :=
          mul_pos (by linarith) hp2
        linarith
      have hpos : 0 < (cs l * u0 + sn l * u1) + τ k * (-sn l * u0 + cs l * u1) := by
        have h1 := abs_lt_of_sq_lt_sq hprod hgp.le
        have h2 := neg_abs_le (τ k * (-sn l * u0 + cs l * u1))
        linarith
      have key : -u0 * (cs l * H l - sn l * (τ k * H l)) + -u1 * (sn l * H l + cs l * (τ k * H l)) =
          -(H l * ((cs l * u0 + sn l * u1) + τ k * (-sn l * u0 + cs l * u1))) := by ring
      rw [key] at hv
      have : 0 < H l * ((cs l * u0 + sn l * u1) + τ k * (-sn l * u0 + cs l * u1)) := by positivity
      linarith


end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle