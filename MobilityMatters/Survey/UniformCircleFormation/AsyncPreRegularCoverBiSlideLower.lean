module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiEquidEdge
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiEquidCentre

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular case (c), lower bound of the Pre-regular slides

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.19 case (c) p. 46, Lemmas 5.2.7, 5.2.15
pp. 42-44; supporting polygon / Pre-regular §4.1 p. 19. Subtask of #1289 (#1128, #1108).

With `A_j` the regular `m`-gon on the circle of radius `R` and `B_j` the points at distance `lam`
on the rays at angle `θ0 + α + 2πj/m`, a Pre-regular `A ∪ B` has `lam ≥ R cos(π/2m) / cos(μ - π/2m)`
(`μ = min α (2π/m - α)`): its supporting polygon is centred at `c`.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.19 case (c), lower bound | `bcs_lower` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

def bcsLowerPhase (θ : ℝ) (m j : ℕ) : ℝ :=
  θ + (j : ℝ) * (2 * Real.pi / m)

def bcsLowerNormal (φ : ℝ) (n k : ℕ) : ℝ :=
  φ + Real.pi * (2 * (k : ℝ) + 1) / n

/-- For any angle `t`, choose an integer `z` so that `t - z * (2 * Real.pi)` lies in `[-Real.pi, Real.pi]`. The cosine of the shifted angle equals `Real.cos t`, since the shift is an integer multiple of `2 * Real.pi`. -/
theorem bcsLowerTurn (t : ℝ) :
    ∃ z : ℤ, -Real.pi ≤ t - (z : ℝ) * (2 * Real.pi) ∧
      t - (z : ℝ) * (2 * Real.pi) ≤ Real.pi ∧
      Real.cos (t - (z : ℝ) * (2 * Real.pi)) = Real.cos t := by
  let z : ℤ := ⌊(t + Real.pi) / (2 * Real.pi)⌋
  have hlo : (z : ℝ) ≤ (t + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hhi : (t + Real.pi) / (2 * Real.pi) < (z : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo' := (le_div_iff₀ Real.two_pi_pos).mp hlo
  have hhi' := (div_lt_iff₀ Real.two_pi_pos).mp hhi
  refine ⟨z, by linarith only [hlo'], by nlinarith only [hhi'], ?_⟩
  simpa only [sub_add_cancel] using
    (Real.cos_add_int_mul_two_pi (t - (z : ℝ) * (2 * Real.pi)) z).symm

/-- If `t` and `d` both lie in `[-Real.pi, Real.pi]` and `d` is nonnegative, then `Real.cos d ≤ Real.cos t` implies `|t| ≤ d`. The proof uses that cosine is strictly antitone on `[0, Real.pi]`, together with `Real.cos |t| = Real.cos t`. -/
theorem bcsLowerAbsOfCos {t d : ℝ} (ht₀ : -Real.pi ≤ t) (ht₁ : t ≤ Real.pi)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ Real.pi) (hc : Real.cos d ≤ Real.cos t) : |t| ≤ d := by
  have hcos : Real.cos |t| = Real.cos t := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  by_contra! h
  have hlt := Real.strictAntiOn_cos
    (show d ∈ Set.Icc 0 Real.pi from ⟨hd₀, hd₁⟩)
    (show |t| ∈ Set.Icc 0 Real.pi from ⟨abs_nonneg _, abs_le.mpr ⟨ht₀, ht₁⟩⟩) h
  rw [hcos] at hlt
  exact (not_lt_of_ge hc) hlt

/-- Two vertices `polyVertex c r θ m i` and `polyVertex c s η m j`, with positive radii `r` and `s`, that are equal must have the same phase modulo `2 * Real.pi`: there is an integer `z` with `bcsLowerPhase θ m i - bcsLowerPhase η m j = z * (2 * Real.pi)`. Here `bcsLowerPhase θ m j = θ + j * (2 * Real.pi / m)`. -/
theorem bcsLowerVertexAngleEq {c : P} {r s θ η : ℝ} {m i j : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (h : polyVertex c r θ m i = polyVertex c s η m j) :
    ∃ z : ℤ, bcsLowerPhase θ m i - bcsLowerPhase η m j = (z : ℝ) * (2 * Real.pi) := by
  let a := bcsLowerPhase θ m i
  let b := bcsLowerPhase η m j
  have hp (v : ℝ) : r * Real.cos (a - v) = s * Real.cos (b - v) := calc
    _ = inner ℝ (polyVertex c r θ m i - c) (!₂[Real.cos v, Real.sin v] : P) :=
      (bce1358_vertex_projection c r θ m i v).symm
    _ = inner ℝ (polyVertex c s η m j - c) (!₂[Real.cos v, Real.sin v] : P) := by rw [h]
    _ = _ := bce1358_vertex_projection c s η m j v
  have ha : r = s * Real.cos (b - a) := by
    simpa only [sub_self, Real.cos_zero, mul_one] using hp a
  have hb : r * Real.cos (a - b) = s := by
    simpa only [sub_self, Real.cos_zero, mul_one] using hp b
  have hrs : r = s := by
    apply le_antisymm
    · rw [ha]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one (b - a)) hs.le
    · rw [← hb]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one (a - b)) hr.le
  have hc : Real.cos (a - b) = 1 := by
    have hz : r * (Real.cos (a - b) - 1) = 0 := by
      rw [mul_sub, hb, mul_one, hrs, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hr.ne')
  obtain ⟨z, hlo, hhi, hcos⟩ := bcsLowerTurn (a - b)
  have hz : |a - b - (z : ℝ) * (2 * Real.pi)| ≤ 0 :=
    bcsLowerAbsOfCos hlo hhi le_rfl Real.pi_pos.le (by rw [hcos, hc, Real.cos_zero])
  exact ⟨z, sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))⟩

/-- If the phases of indices `i` and `j` differ by an integer multiple of `2 * Real.pi`, namely `bcsLowerPhase θ m i = bcsLowerPhase η m j + z * (2 * Real.pi)`, then the corresponding vertices on the circle of radius `r` about `c` coincide: `polyVertex c r θ m i = polyVertex c r η m j`. -/
theorem bcsLowerVertexOfTurn {c : P} {r θ η : ℝ} {m i j : ℕ} {z : ℤ}
    (h : bcsLowerPhase θ m i = bcsLowerPhase η m j + (z : ℝ) * (2 * Real.pi)) :
    polyVertex c r θ m i = polyVertex c r η m j := by
  have hphase (t : ℝ) (k : ℕ) :
      t + 2 * Real.pi * (k : ℝ) / m = bcsLowerPhase t m k := by
    unfold bcsLowerPhase
    ring
  unfold polyVertex
  rw [hphase θ i, hphase η j, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- For a positive step `g`, an integer `z` whose multiple `z * g` lies strictly between `-g` and `g` must be `0`. This excludes every nonzero integer turn. -/
theorem bcsLowerNoNonzeroTurn {g : ℝ} (hg : 0 < g) {z : ℤ}
    (hlo : -g < (z : ℝ) * g) (hhi : (z : ℝ) * g < g) : z = 0 := by
  by_contra hz
  have h : z ≤ -1 ∨ 1 ≤ z := by omega
  rcases h with h | h
  · have h' : (z : ℝ) ≤ -1 := by exact_mod_cast h
    have he := mul_le_mul_of_nonneg_right h' hg.le
    rw [neg_one_mul] at he
    exact (not_le_of_gt hlo) he
  · have h' : (1 : ℝ) ≤ z := by exact_mod_cast h
    have he := mul_le_mul_of_nonneg_right h' hg.le
    rw [one_mul] at he
    exact (not_le_of_gt hhi) he

/-- For `m > 0` and `r > 0`, the map `j ↦ polyVertex c r θ m j` is injective on `Finset.range m`. Indices below `m` therefore give distinct vertices on the regular `m`-gon. -/
theorem bcsLowerVertexInj {c : P} {r θ : ℝ} {m : ℕ} (hm : 0 < m) (hr : 0 < r) :
    Set.InjOn (fun j => polyVertex c r θ m j) (Finset.range m : Set ℕ) := by
  intro i hi j hj hij
  have hi' : (i : ℝ) < m := by
    exact_mod_cast (Finset.mem_range.mp (Finset.mem_coe.mp hi))
  have hj' : (j : ℝ) < m := by
    exact_mod_cast (Finset.mem_range.mp (Finset.mem_coe.mp hj))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let g : ℝ := 2 * Real.pi / m
  have hg : 0 < g := div_pos Real.two_pi_pos hm'
  have hmg : (m : ℝ) * g = 2 * Real.pi := by
    dsimp only [g]
    rw [mul_comm (m : ℝ), div_mul_cancel₀ _ hm'.ne']
  obtain ⟨z, hz⟩ := bcsLowerVertexAngleEq hr hr hij
  change θ + (i : ℝ) * g - (θ + (j : ℝ) * g) = (z : ℝ) * (2 * Real.pi) at hz
  have hlo : -(2 * Real.pi) < (z : ℝ) * (2 * Real.pi) := by
    linarith only [hz, hmg, mul_lt_mul_of_pos_right hj' hg,
      mul_nonneg (Nat.cast_nonneg i) hg.le]
  have hhi : (z : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
    linarith only [hz, hmg, mul_lt_mul_of_pos_right hi' hg,
      mul_nonneg (Nat.cast_nonneg j) hg.le]
  rw [bcsLowerNoNonzeroTurn Real.two_pi_pos hlo hhi, Int.cast_zero, zero_mul] at hz
  have hzero : ((i : ℝ) - (j : ℝ)) * g = 0 := by nlinarith only [hz]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hg.ne')
  exact_mod_cast he

/-- Under the step identity `(m : ℝ) * g = 2 * Real.pi`, shifting the starting angle by `a` changes the difference of two phases by `a` plus an integer multiple of `g`: `(θ + a + i * g - (θ + j * g)) - z * (2 * Real.pi) = a + ((i : ℤ) - (j : ℤ) - z * (m : ℤ)) * g`. -/
theorem bcsLowerOffset {m : ℕ} {θ a g : ℝ} (hmg : (m : ℝ) * g = 2 * Real.pi)
    (i j : ℕ) (z : ℤ) :
    (θ + a + (i : ℝ) * g - (θ + (j : ℝ) * g)) - (z : ℝ) * (2 * Real.pi) =
      a + (((i : ℤ) - (j : ℤ) - z * (m : ℤ) : ℤ) : ℝ) * g := by
  rw [← hmg]
  push_cast
  ring

/-- If `0 < a < g` and `t = a + z * g` for some integer `z`, with `|t| ≤ g / 2`, then `|t|` is the nearer offset `min a (g - a)`. Only the turns `z = 0` and `z = -1` can satisfy the bound, giving `t = a` or `t = a - g`. -/
theorem bcsLowerNearOffset {g a t : ℝ} (hg : 0 < g) (ha : 0 < a) (hag : a < g)
    {z : ℤ} (he : t = a + (z : ℝ) * g) (ht : |t| ≤ g / 2) :
    |t| = min a (g - a) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  have hz : z = 0 ∨ z = -1 := by
    by_contra h
    have hh : z ≤ -2 ∨ 1 ≤ z := by omega
    rcases hh with hh | hh
    · have hh' : (z : ℝ) ≤ -2 := by exact_mod_cast hh
      have hm := mul_le_mul_of_nonneg_right hh' hg.le
      nlinarith only [hm, he, hlo, hag, hg]
    · have hh' : (1 : ℝ) ≤ z := by exact_mod_cast hh
      have hm := mul_le_mul_of_nonneg_right hh' hg.le
      nlinarith only [hm, he, hhi, ha, hg]
  rcases hz with rfl | rfl
  · rw [Int.cast_zero, zero_mul, add_zero] at he
    rw [he] at hhi
    rw [he, abs_of_pos ha, min_eq_left (by linarith only [hhi])]
  · have he' : t = a - g := by
      norm_num at he
      linarith only [he]
    rw [he'] at hlo
    rw [he', abs_of_neg (sub_neg.mpr hag), min_eq_right (by linarith only [hlo]), neg_sub]

/-- If a vertex `polyVertex c r θ m j` with `r > 0` lies on the supporting-polygon edge `supEdge c ρ φ n k` of radius `ρ > 0`, and `Real.pi / n` lies in `(0, Real.pi / 2)`, then its phase `bcsLowerPhase θ m j` is within `Real.pi / n` of the edge normal `bcsLowerNormal φ n k` modulo `2 * Real.pi`, and its projection onto that normal is `ρ * Real.cos (Real.pi / n)`. -/
theorem bcsLowerOnEdge {c : P} {ρ φ r θ : ℝ} {n m k j : ℕ}
    (hρ : 0 < ρ) (hr : 0 < r) (hd₀ : 0 < Real.pi / n) (hd₁ : Real.pi / n < Real.pi / 2)
    (hseg : polyVertex c r θ m j ∈ supEdge c ρ φ n k) :
    ∃ z : ℤ,
      |bcsLowerPhase θ m j - bcsLowerNormal φ n k - (z : ℝ) * (2 * Real.pi)| ≤ Real.pi / n ∧
      r * Real.cos (bcsLowerPhase θ m j - bcsLowerNormal φ n k - (z : ℝ) * (2 * Real.pi)) =
        ρ * Real.cos (Real.pi / n) := by
  let x := polyVertex c r θ m j
  let L := polyVertex c ρ φ n k
  let U := polyVertex c ρ φ n (k + 1)
  let t := bcsLowerPhase θ m j
  let β := bcsLowerNormal φ n k
  let d : ℝ := Real.pi / n
  change x ∈ segment ℝ L U at hseg
  have hx : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • L + b • U = x := hseg
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hx
  have hxc : x - c = a • (L - c) + b • (U - c) := calc
    _ = (a • L + b • U) - (a • c + b • c) := by rw [hx, ← add_smul, hab, one_smul]
    _ = _ := by
      simp only [smul_sub]
      abel
  have hp (v : ℝ) :
      r * Real.cos (t - v) =
        a * (ρ * Real.cos (bcsLowerPhase φ n k - v)) +
        b * (ρ * Real.cos (bcsLowerPhase φ n (k + 1) - v)) := calc
    _ = inner ℝ (x - c) (!₂[Real.cos v, Real.sin v] : P) :=
      (bce1358_vertex_projection c r θ m j v).symm
    _ = _ := by
      rw [hxc, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [L, U, bce1358_vertex_projection, bcsLowerPhase]
  have hrρ : r ≤ ρ := calc
    r = r * Real.cos (t - t) := by rw [sub_self, Real.cos_zero, mul_one]
    _ = _ := hp t
    _ ≤ a * ρ + b * ρ := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ ha
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.cos_le_one (bcsLowerPhase φ n k - t)) hρ.le
      · apply mul_le_mul_of_nonneg_left _ hb
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.cos_le_one (bcsLowerPhase φ n (k + 1) - t)) hρ.le
    _ = ρ := by rw [← add_mul, hab, one_mul]
  have hL : bcsLowerPhase φ n k - β = -d := by
    dsimp only [bcsLowerPhase, β, bcsLowerNormal, d]
    ring
  have hU : bcsLowerPhase φ n (k + 1) - β = d := by
    dsimp only [bcsLowerPhase, β, bcsLowerNormal, d]
    push_cast
    ring
  have he : r * Real.cos (t - β) = ρ * Real.cos d := by
    rw [hp β, hL, hU, Real.cos_neg, ← add_mul, hab, one_mul]
  have hcd : 0 < Real.cos d := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith only [hd₀, Real.pi_pos], hd₁⟩
  have hc : Real.cos d ≤ Real.cos (t - β) := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_left h hr
    have hle := mul_le_mul_of_nonneg_right hrρ hcd.le
    linarith only [hlt, hle, he]
  obtain ⟨z, hlo, hhi, hcos⟩ := bcsLowerTurn (t - β)
  have hdπ : d ≤ Real.pi := by linarith only [hd₁, Real.pi_pos]
  change ∃ z : ℤ, |t - β - (z : ℝ) * (2 * Real.pi)| ≤ d ∧
    r * Real.cos (t - β - (z : ℝ) * (2 * Real.pi)) = ρ * Real.cos d
  exact ⟨z, bcsLowerAbsOfCos hlo hhi hd₀.le hdπ (hcos.symm ▸ hc), by rw [hcos, he]⟩

/-- The gap between two numbers `u` and `v`, each within distance `d` of `0`, is at most twice `d`: `|v - u| ≤ 2 * d`. -/
theorem bcsLowerGapLe {u v d : ℝ} (hu : |u| ≤ d) (hv : |v| ≤ d) : |v - u| ≤ 2 * d := by
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp hu
  obtain ⟨hv₀, hv₁⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith only [hv₀, hu₁], by linarith only [hu₀, hv₁]⟩

/-- If `R ≥ 0`, `d < Real.pi / 2`, and `u` and `v` both lie within distance `d` of `0` with `|v - u| = g`, then the projection equality `R * Real.cos u = r * Real.cos v` forces the lower bound `R * Real.cos d / Real.cos (g - d) ≤ r`. The denominator is positive because `g ≤ 2 * d`. -/
theorem bcsLowerCompare {R r d g u v : ℝ} (hR : 0 ≤ R) (hdπ : d < Real.pi / 2)
    (hu : |u| ≤ d) (hv : |v| ≤ d) (hg : |v - u| = g)
    (hproj : R * Real.cos u = r * Real.cos v) :
    R * Real.cos d / Real.cos (g - d) ≤ r := by
  have hg₀ : 0 ≤ g := hg ▸ abs_nonneg _
  have hg₂ : g ≤ 2 * d := hg ▸ bcsLowerGapLe hu hv
  have hden : 0 < Real.cos (g - d) := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith only [hg₀, hdπ], by linarith only [hg₂, hdπ]⟩
  let ψ := if u ≤ v then -u else u
  have hψ : |ψ| ≤ d := by
    dsimp only [ψ]
    split_ifs <;> simpa only [abs_neg] using hu
  have hvcos : Real.cos (g - ψ) = Real.cos v := by
    dsimp only [ψ]
    split_ifs with h
    · rw [← hg, abs_of_nonneg (sub_nonneg.mpr h), show v - u - -u = v by ring]
    · rw [← hg, abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), show -(v - u) - u = -v by ring,
        Real.cos_neg]
  have hp : R * Real.cos ψ = r * Real.cos (g - ψ) := by
    rw [hvcos]
    dsimp only [ψ]
    split_ifs <;> simpa only [Real.cos_neg] using hproj
  obtain ⟨hψ₀, hψ₁⟩ := abs_le.mp hψ
  have hs : 0 ≤ Real.sin g * Real.sin (d - ψ) :=
    mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hg₀ (by linarith only [hg₂, hdπ]))
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hψ₁)
        (by linarith only [hψ₀, hdπ]))
  -- Compare the ratios by cross multiplication and the sine subtraction identity.
  have hi : Real.cos ψ * Real.cos (g - d) - Real.cos d * Real.cos (g - ψ) =
      Real.sin g * Real.sin (d - ψ) := by
    rw [Real.cos_sub g d, Real.cos_sub g ψ, Real.sin_sub]
    ring
  rw [← hi] at hs
  have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mp hs) hR
  have hh' : (R * Real.cos ψ) * Real.cos (g - d) =
      (r * Real.cos (g - ψ)) * Real.cos (g - d) :=
    congrArg (fun x : ℝ => x * Real.cos (g - d)) hp
  obtain ⟨hv₀, hv₁⟩ := abs_le.mp hv
  have hcv : 0 < Real.cos (g - ψ) := by
    rw [hvcos]
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith only [hv₀, hdπ], by linarith only [hv₁, hdπ]⟩
  apply (div_le_iff₀ hden).mpr
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_right hn hcv
  nlinarith only [hlt, hh, hh']

/-- Lower bound: a Pre-regular slide has `lam ≥ R cos(π/2m) / cos(μ - π/2m)`
(`μ = min α (2π/m - α)`); its supporting polygon is centred at `c` (`bce_centre`). -/
theorem bcs_lower {c : P} {R θ0 α lam : ℝ} {m : ℕ} (hm : 3 ≤ m) (hR : 0 < R) (hα0 : 0 < α)
    (hα : α < 2 * Real.pi / m) (h3 : R / 3 ≤ lam) (hlR : lam ≤ R)
    (hP : IsPreRegular ((Finset.range m).image (fun j => polyVertex c R θ0 m j) ∪
      (Finset.range m).image (fun j => polyVertex c lam (θ0 + α) m j))) :
    R * Real.cos (Real.pi / (2 * m)) / Real.cos (min α (2 * Real.pi / m - α) - Real.pi / (2 * m))
      ≤ lam := by
  classical
  have hm₀ : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hm₃ : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam : 0 < lam := by linarith only [hR, h3]
  let g : ℝ := 2 * Real.pi / m
  have hg : 0 < g := div_pos Real.two_pi_pos hmR
  have hmg : (m : ℝ) * g = 2 * Real.pi := by
    dsimp only [g]
    rw [mul_comm (m : ℝ), div_mul_cancel₀ _ hmR.ne']
  let A : ℕ → P := fun j => polyVertex c R θ0 m j
  let B : ℕ → P := fun j => polyVertex c lam (θ0 + α) m j
  let T := (Finset.range m).image A ∪ (Finset.range m).image B
  change IsPreRegular T at hP
  have hdis : Disjoint ((Finset.range m).image A) ((Finset.range m).image B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    have he : polyVertex c lam (θ0 + α) m j = polyVertex c R θ0 m i := hj.trans hi.symm
    obtain ⟨z, hz⟩ := bcsLowerVertexAngleEq hlam hR he
    have hz' : (0 : ℝ) = α + (((j : ℤ) - (i : ℤ) - z * (m : ℤ) : ℤ) : ℝ) * g := calc
      _ = (θ0 + α + (j : ℝ) * g - (θ0 + (i : ℝ) * g)) - (z : ℝ) * (2 * Real.pi) :=
        (sub_eq_zero.mpr hz).symm
      _ = _ := bcsLowerOffset hmg j i z
    have hzero := bcsLowerNearOffset hg hα0 hα hz' (by rw [abs_zero]; positivity)
    have hpos : 0 < min α (g - α) := lt_min hα0 (sub_pos.mpr hα)
    rw [abs_zero] at hzero
    linarith only [hpos, hzero]
  have hcardA : ((Finset.range m).image A).card = m := by
    rw [Finset.card_image_of_injOn (bcsLowerVertexInj (c := c) (θ := θ0) hm₀ hR),
      Finset.card_range]
  have hcardB : ((Finset.range m).image B).card = m := by
    rw [Finset.card_image_of_injOn (bcsLowerVertexInj (c := c) (θ := θ0 + α) hm₀ hlam),
      Finset.card_range]
  have hN : T.card = 2 * m := by
    change ((Finset.range m).image A ∪ (Finset.range m).image B).card = 2 * m
    rw [Finset.card_union_of_disjoint hdis, hcardA, hcardB]
    omega
  have hA (j : ℕ) (hj : j < m) : A j ∈ T :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
  have hB (j : ℕ) (hj : j < m) : B j ∈ T :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
  obtain ⟨o, ρ, φ, p, hs⟩ := hP.2
  obtain ⟨hle, hon, hseg⟩ := bce_edge (show 6 ≤ T.card by omega) hs
  have ho : o = c := bce_centre hm hN hs hle hon hseg hR hα0 hα hA
    (fun j hj => ⟨lam, hlam, hB j hj⟩)
  subst o
  have hA₀ := hA 0 hm₀
  obtain ⟨k, hk⟩ := hon _ hA₀
  let K := 2 * k + p
  let d : ℝ := Real.pi / T.card
  have hdEq : d = Real.pi / (2 * (m : ℝ)) := by
    simp [d, hN, Nat.cast_mul]
  have hd : 0 < d := by rw [hdEq]; positivity
  have hdπ : d < Real.pi / 2 := by
    rw [hdEq, div_lt_iff₀ (show (0 : ℝ) < 2 * m by positivity)]
    nlinarith only [mul_pos Real.pi_pos (show 0 < (m : ℝ) - 1 by linarith only [hm₃])]
  have hgd : g = 4 * d := by
    rw [hdEq]
    dsimp only [g]
    field_simp [hmR.ne']
    ring
  let β := bcsLowerNormal φ T.card K
  obtain ⟨z, hu, hue⟩ := bcsLowerOnEdge (n := T.card) (m := m) (k := K)
    (j := 0) (φ := φ) (θ := θ0) (c := c) hs.1 hR hd hdπ (hseg _ hA₀ k hk)
  let u := bcsLowerPhase θ0 m 0 - β - (z : ℝ) * (2 * Real.pi)
  change |u| ≤ d at hu
  change R * Real.cos u = ρ * Real.cos d at hue
  have hdiff (a : ℝ) (j : ℕ) (w : ℤ) :
      bcsLowerPhase (θ0 + a) m j - β - (w : ℝ) * (2 * Real.pi) - u =
        a + (((j : ℤ) - (w - z) * (m : ℤ) : ℤ) : ℝ) * g := calc
    _ = (θ0 + a + (j : ℝ) * g - (θ0 + (0 : ℝ) * g)) -
        ((w - z : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [u, bcsLowerPhase, g]
      push_cast
      ring
    _ = _ := by simpa using (bcsLowerOffset (θ := θ0) (a := a) hmg j 0 (w - z))
  let E := T.filter fun x => x ∈ supEdge c ρ φ T.card K
  have hE : E.card = 2 := (hs.2.2 k).1
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < E.card by omega)
  obtain ⟨q, hq, hqA⟩ : ∃ q ∈ E, q ≠ A 0 := by
    by_cases h : x = A 0
    · exact ⟨y, hy, fun he => hxy (h.trans he.symm)⟩
    · exact ⟨x, hx, h⟩
  have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
  have hqs : q ∈ supEdge c ρ φ T.card K := (Finset.mem_filter.mp hq).2
  -- Two distinct A-vertices cannot fit on one edge: its angular width is half their spacing.
  rcases Finset.mem_union.mp hqT with hqT | hqT
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqT
    obtain ⟨w, hv, _⟩ := bcsLowerOnEdge (n := T.card) (m := m) (k := K)
      (j := j) (φ := φ) (θ := θ0) (c := c) hs.1 hR hd hdπ hqs
    let v := bcsLowerPhase θ0 m j - β - (w : ℝ) * (2 * Real.pi)
    change |v| ≤ d at hv
    have he : v - u = (((j : ℤ) - (w - z) * (m : ℤ) : ℤ) : ℝ) * g := by
      simpa only [add_zero, zero_add] using hdiff 0 j w
    obtain ⟨hlo, hhi⟩ := abs_le.mp (bcsLowerGapLe hu hv)
    rw [he] at hlo hhi
    have hw : (j : ℤ) - (w - z) * (m : ℤ) = 0 := bcsLowerNoNonzeroTurn hg
      (by linarith only [hlo, hgd, hd]) (by linarith only [hhi, hgd, hd])
    have hvu : v - u = 0 := by rw [he, hw, Int.cast_zero, zero_mul]
    have ht : bcsLowerPhase θ0 m j = bcsLowerPhase θ0 m 0 +
        ((w - z : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [u, v] at hvu
      push_cast
      nlinarith only [hvu]
    exact (hqA (bcsLowerVertexOfTurn ht)).elim
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqT
    obtain ⟨w, hv, hve⟩ := bcsLowerOnEdge (n := T.card) (m := m) (k := K)
      (j := j) (φ := φ) (θ := θ0 + α) (c := c) hs.1 hlam hd hdπ hqs
    let v := bcsLowerPhase (θ0 + α) m j - β - (w : ℝ) * (2 * Real.pi)
    change |v| ≤ d at hv
    change lam * Real.cos v = ρ * Real.cos d at hve
    have hnear : |v - u| ≤ g / 2 :=
      (bcsLowerGapLe hu hv).trans_eq (by linarith only [hgd])
    have hgap := bcsLowerNearOffset hg hα0 hα (hdiff α j w) hnear
    have hlower := bcsLowerCompare (hlam.le.trans hlR) hdπ hu hv hgap (hue.trans hve.symm)
    simpa only [hdEq] using hlower

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
