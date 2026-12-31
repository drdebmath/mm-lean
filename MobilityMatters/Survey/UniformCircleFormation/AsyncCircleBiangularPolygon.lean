module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

/-!
# UCF ASYNC: construct the regular supporting polygon of alternating SEC pairs

Source: [Flocchini2017Uniform] (arXiv version), §3.1 p. 7 (supporting polygon) and the proof of
Lemma 5.3.8 p. 63 (pairs on `SEC` alternating with gaps form a Pre-regular set).

The points `p (2j)` and `p (2j+1)` lie on the circle `(o, r)` at the angles `φ - 2ωj` and
`φ - δ - 2ωj`, with `ω = 2π/|S|` and `0 < δ < ω`. The supporting polygon is the regular
`|S|`-gon with centre `o`, circumradius `r cos(δ/2) / cos(ω/2)` and phase `φ - δ/2 - ω/2`
(counterclockwise vertices), with marking `0`. Edge `2k` has outer normal at angle
`α_k = φ - δ/2 + 2kω`, through the angular midpoint of one close pair; its line is at distance
`r cos(δ/2)` from `o`. Projecting onto the normal, a point of `S` on that line is at angular offset
`±δ/2` from `α_k` (modulo `2π`); no point of `S` is on the line of an odd edge, by parity of
`|S|` and `δ < ω`. Projecting tangentially, the two points at offsets `±δ/2` lie in the edge
segment because `tan(δ/2) ≤ tan(ω/2)`.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §3.1 and Lemmas 5.3.7–5.3.8 | `alternating_sec_pairs_preRegular` | PROVED |
| normal projection: angles on an edge line | `bg_cos_key` | PROVED (helper) |
| tangential projection: point in an edge segment | `bgPt_mem_segment` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The point at angle `θ` on the circle with centre `o` and radius `r`. -/
noncomputable def bgPt (o : P) (r θ : ℝ) : P := o + !₂[r * Real.cos θ, r * Real.sin θ]

/-- The vertex `i` of the regular `n`-gon `polyVertex o ρ ψ n i` is the point `bgPt o ρ (ψ + 2π i / n)`; the equality holds by definition. -/
theorem bg_pv (o : P) (ρ ψ : ℝ) (n i : ℕ) :
    polyVertex o ρ ψ n i = bgPt o ρ (ψ + 2 * Real.pi * i / n) := rfl

/-- The one-vertex polygon `polyVertex o r θ 1 0` is the point `bgPt o r θ` at angle `θ` on the circle `(o, r)`. -/
theorem bg_p1 (o : P) (r θ : ℝ) : polyVertex o r θ 1 0 = bgPt o r θ := by
  unfold polyVertex bgPt
  simp

/-- Angles that differ by an integer multiple of `2π` give the same point: if the second angle equals the first plus `l · 2π` with `l : ℤ`, the two `bgPt o r` points are equal. -/
theorem bgPt_eq (o : P) (r : ℝ) {θ' θ : ℝ} (l : ℤ) (h : θ' = θ + l * (2 * Real.pi)) :
    bgPt o r θ' = bgPt o r θ := by
  rw [h]
  unfold bgPt
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Projection onto a direction: the inner product of `bgPt o r θ - o` with the unit vector `(cos α, sin α)` equals `r cos (θ - α)`. -/
theorem bgPt_inner (o : P) (r θ α : ℝ) :
    inner ℝ (bgPt o r θ - o) (!₂[Real.cos α, Real.sin α] : P) = r * Real.cos (θ - α) := by
  rw [Real.cos_sub]
  simp [bgPt, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- If the endpoints `x` and `y` of a segment have the same inner product `h` of `(· - o)` with `u`, then every point `z` of the segment has that inner product `h`. -/
theorem bg_segment_inner {o x y z u : P} {h : ℝ} (hx : inner ℝ (x - o) u = h)
    (hy : inner ℝ (y - o) u = h) (hz : z ∈ segment ℝ x y) : inner ℝ (z - o) u = h := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have e : a • x + b • y - o = a • (x - o) + b • (y - o) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy]
  linear_combination h * hab

/-- Tangential projection: a point of the circle `(o, r)` at offset `c` from the normal angle
`α` lies on the edge from angle `α - w` to `α + w` of the polygon of circumradius `ρ`. -/
theorem bgPt_mem_segment (o : P) {ρ r α c w : ℝ} (hρ0 : 0 < ρ) (hw : 0 < Real.sin w)
    (hρ : ρ * Real.cos w = r * Real.cos c) (hle : |r * Real.sin c| ≤ ρ * Real.sin w) :
    bgPt o r (α + c) ∈ segment ℝ (bgPt o ρ (α - w)) (bgPt o ρ (α + w)) := by
  have hP : 0 < ρ * Real.sin w := mul_pos hρ0 hw
  obtain ⟨q, hq⟩ : ∃ q, q * (ρ * Real.sin w) = r * Real.sin c :=
    ⟨_, div_mul_cancel₀ _ hP.ne'⟩
  obtain ⟨h1, h2⟩ := abs_le.mp hle
  have hq1 : q ≤ 1 := by nlinarith
  have hq2 : -1 ≤ q := by nlinarith
  refine ⟨1 - (1 + q) / 2, (1 + q) / 2, by linarith, by linarith, by ring, ?_⟩
  ext i
  fin_cases i
  · simp [bgPt]
    rw [Real.cos_add, Real.cos_sub, Real.cos_add]
    linear_combination Real.cos α * hρ - Real.sin α * hq
  · simp [bgPt]
    rw [Real.sin_add, Real.sin_sub, Real.sin_add]
    linear_combination Real.sin α * hρ + Real.cos α * hq

/-- Normal projection: a point at offset `s δ/2 + M ω` (`s = ±1`, `0 < δ < ω = 2π/n`) from a
normal angle is on the line at distance `cos(δ/2)` only if `M` is a multiple of `n`. -/
theorem bg_cos_key {n : ℕ} {ω δ s : ℝ} (hωn : ω * n = 2 * Real.pi)
    (hδ : 0 < δ) (hsm : δ < ω) (hs : s = 1 ∨ s = -1) (M : ℤ)
    (h : Real.cos (s * δ / 2 + M * ω) = Real.cos (δ / 2)) : ∃ l : ℤ, M = n * l := by
  have hmult : ∀ N : ℤ, δ ≠ N * ω := by
    intro N hN
    rcases le_or_gt N 0 with hN0 | hN0
    · have h1 : (N : ℝ) ≤ 0 := by exact_mod_cast hN0
      nlinarith
    · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
      nlinarith
  have hω : ω ≠ 0 := (by linarith : (0 : ℝ) < ω).ne'
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp h
  have hkn : (k : ℝ) * n * ω = 2 * k * Real.pi := by linear_combination (k : ℝ) * hωn
  rcases hs with rfl | rfl <;> rcases hk with hk | hk
  · refine ⟨-k, ?_⟩
    have e : ((M : ℝ) + k * n) * ω = 0 := by linear_combination -hk + hkn
    have e2 : (M : ℝ) + k * n = 0 := (mul_eq_zero.mp e).resolve_right hω
    have e3 : M + k * n = 0 := by exact_mod_cast e2
    linear_combination e3
  · exact (hmult (k * n - M) (by push_cast; linear_combination hk - hkn)).elim
  · exact (hmult (k * n + M) (by push_cast; linear_combination hk - hkn)).elim
  · refine ⟨k, ?_⟩
    have e : ((M : ℝ) - k * n) * ω = 0 := by linear_combination hk - hkn
    have e2 : (M : ℝ) - k * n = 0 := (mul_eq_zero.mp e).resolve_right hω
    have e3 : M - k * n = 0 := by exact_mod_cast e2
    linear_combination e3

/-- Pairs of points on a circle `(o, r)` at angles `φ - 2ωj` and `φ - δ - 2ωj`, with `ω = 2π/|S|`, `0 < δ < ω`, `|S|` even and `|S| ≥ 5`, form a Pre-regular set `S`: the regular `|S|`-gon of circumradius `r cos(δ/2)/cos(ω/2)` supports it, with even edges holding two points and odd edges none. -/
theorem alternating_sec_pairs_preRegular {S : Finset P} {p : ℕ → P} {o : P}
    {r φ δ : ℝ} (h5 : 5 ≤ S.card) (he : Even S.card)
    (hr : 0 < r) (hδ : 0 < δ) (hsmall : δ < 2 * Real.pi / S.card)
    (hS : S = (Finset.range S.card).image p)
    (hpair₁ : ∀ j : ℕ,
      p (2 * j) = polyVertex o r (φ - 2 * (2 * Real.pi / S.card) * j) 1 0)
    (hpair₂ : ∀ j : ℕ,
      p (2 * j + 1) = polyVertex o r (φ - δ - 2 * (2 * Real.pi / S.card) * j) 1 0) :
    IsPreRegular S := by
  obtain ⟨m, hm⟩ := he
  have hn0 : 0 < S.card := by omega
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := hm0
  have hcardR : (S.card : ℝ) = m + m := by exact_mod_cast hm
  have hcard5 : (5 : ℝ) ≤ S.card := by exact_mod_cast h5
  obtain ⟨ω, hω_def⟩ : ∃ ω : ℝ, ω = 2 * Real.pi / S.card := ⟨_, rfl⟩
  rw [← hω_def] at hsmall hpair₁ hpair₂
  have hωn : ω * S.card = 2 * Real.pi := by
    rw [hω_def]; exact div_mul_cancel₀ _ (by linarith)
  have hω : 0 < ω := by rw [hω_def]; exact div_pos (by linarith [Real.pi_pos]) (by linarith)
  have h2 : 2 * ω * m = 2 * Real.pi := by linear_combination hωn - ω * hcardR
  have hω5 : ω * 5 ≤ ω * S.card := mul_le_mul_of_nonneg_left hcard5 hω.le
  have hω2 : ω / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcw : 0 < Real.cos (ω / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hω2⟩
  have hsw : 0 < Real.sin (ω / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsd : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcd : 0 < Real.cos (δ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsub : 0 < Real.sin (ω / 2 - δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = r * Real.cos (δ / 2) / Real.cos (ω / 2) := ⟨_, rfl⟩
  have hρ : ρ * Real.cos (ω / 2) = r * Real.cos (δ / 2) := by
    rw [hρ_def]; exact div_mul_cancel₀ _ hcw.ne'
  have hρpos : 0 < ρ := by rw [hρ_def]; exact div_pos (mul_pos hr hcd) hcw
  have hρs : r * Real.sin (δ / 2) ≤ ρ * Real.sin (ω / 2) := by
    have e : (ρ * Real.sin (ω / 2) - r * Real.sin (δ / 2)) * Real.cos (ω / 2) =
        r * Real.sin (ω / 2 - δ / 2) := by
      rw [Real.sin_sub]; linear_combination Real.sin (ω / 2) * hρ
    have : 0 < (ρ * Real.sin (ω / 2) - r * Real.sin (δ / 2)) * Real.cos (ω / 2) := by
      rw [e]; exact mul_pos hr hsub
    nlinarith
  have hrs : 0 < r * Real.sin (δ / 2) := mul_pos hr hsd
  have hle₁ : |r * Real.sin (δ / 2)| ≤ ρ * Real.sin (ω / 2) := by
    rw [abs_of_pos hrs]; exact hρs
  have hle₂ : |r * Real.sin (-(δ / 2))| ≤ ρ * Real.sin (ω / 2) := by
    rw [Real.sin_neg, mul_neg, abs_neg, abs_of_pos hrs]; exact hρs
  have hρ₂ : ρ * Real.cos (ω / 2) = r * Real.cos (-(δ / 2)) := by
    rw [Real.cos_neg]; exact hρ
  -- the points of `S`
  have hp1 : ∀ j : ℕ, p (2 * j) = bgPt o r (φ - 2 * ω * j) := fun j => by
    rw [hpair₁ j, bg_p1]
  have hp2 : ∀ j : ℕ, p (2 * j + 1) = bgPt o r (φ - δ - 2 * ω * j) := fun j => by
    rw [hpair₂ j, bg_p1]
  have hmemS : ∀ i < S.card, p i ∈ S := fun i hi => by
    rw [hS]; exact Finset.mem_image_of_mem p (Finset.mem_range.mpr hi)
  have hq : ∀ j : ℕ, ∃ l : ℤ, (2 * ω * j : ℝ) = 2 * ω * (j % m : ℕ) + l * (2 * Real.pi) :=
    fun j => by
      refine ⟨(j / m : ℕ), ?_⟩
      have hj : (j : ℝ) = m * (j / m : ℕ) + (j % m : ℕ) := by
        exact_mod_cast (Nat.div_add_mod j m).symm
      rw [Int.cast_natCast]
      linear_combination 2 * ω * hj + ((j / m : ℕ) : ℝ) * h2
  have hjm : ∀ j : ℕ, 2 * (j % m) + 1 < S.card := fun j => by
    have := Nat.mod_lt j hm0; omega
  have hin1 : ∀ j : ℕ, p (2 * j) ∈ S := fun j => by
    obtain ⟨l, hl⟩ := hq j
    have e : p (2 * j) = p (2 * (j % m)) := by
      rw [hp1, hp1]
      exact bgPt_eq o r (-l) (by push_cast; linear_combination -hl)
    rw [e]; exact hmemS _ (by have := hjm j; omega)
  have hin2 : ∀ j : ℕ, p (2 * j + 1) ∈ S := fun j => by
    obtain ⟨l, hl⟩ := hq j
    have e : p (2 * j + 1) = p (2 * (j % m) + 1) := by
      rw [hp2, hp2]
      exact bgPt_eq o r (-l) (by push_cast; linear_combination -hl)
    rw [e]; exact hmemS _ (hjm j)
  have hrep : ∀ x ∈ S, ∀ k : ℕ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ M : ℤ,
      x = bgPt o r ((φ - δ / 2 + 2 * k * ω) + s * δ / 2 + ((2 * M : ℤ) : ℝ) * ω) := by
    intro x hx k
    rw [hS] at hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · refine ⟨1, Or.inl rfl, -((j : ℤ) + k), ?_⟩
      rw [hp1]; congr 1; push_cast; ring
    · refine ⟨-1, Or.inr rfl, -((j : ℤ) + k), ?_⟩
      rw [hp2]; congr 1; push_cast; ring
  -- projections onto an edge normal
  have hline : ∀ (β : ℝ) (x : P),
      x ∈ segment ℝ (bgPt o ρ (β - ω / 2)) (bgPt o ρ (β + ω / 2)) →
      inner ℝ (x - o) (!₂[Real.cos β, Real.sin β] : P) = r * Real.cos (δ / 2) := by
    intro β x hx
    refine bg_segment_inner ?_ ?_ hx
    · rw [bgPt_inner, show β - ω / 2 - β = -(ω / 2) by ring, Real.cos_neg, hρ]
    · rw [bgPt_inner, show β + ω / 2 - β = ω / 2 by ring, hρ]
  have hcosS : ∀ β θ : ℝ,
      inner ℝ (bgPt o r θ - o) (!₂[Real.cos β, Real.sin β] : P) = r * Real.cos (δ / 2) →
      Real.cos (θ - β) = Real.cos (δ / 2) := by
    intro β θ h
    rw [bgPt_inner] at h
    exact mul_left_cancel₀ hr.ne' h
  have hv' : ∀ (i : ℕ) (θ : ℝ), θ = φ - δ / 2 - ω / 2 + i * ω →
      polyVertex o ρ (φ - δ / 2 - ω / 2) S.card i = bgPt o ρ θ := by
    intro i θ hθ
    rw [hθ, bg_pv]
    congr 1
    rw [hω_def]
    ring
  have hδ2 : δ < 2 * Real.pi := by linarith [Real.pi_pos]
  unfold IsPreRegular IsSupporting IsMarkedSupporting
  refine ⟨hn0, o, ρ, φ - δ / 2 - ω / 2, 0, hρpos, ⟨m, hm⟩, fun k => ⟨?_, ?_⟩⟩
  · show EdgePair S o ρ (φ - δ / 2 - ω / 2) (2 * k)
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = φ - δ / 2 + 2 * k * ω := ⟨_, rfl⟩
    unfold EdgePair
    rw [hv' (2 * k) (α - ω / 2) (by rw [hα]; push_cast; ring),
      hv' (2 * k + 1) (α + ω / 2) (by rw [hα]; push_cast; ring)]
    have ha : bgPt o r (α + δ / 2) ∈ S := by
      have e : bgPt o r (α + δ / 2) = p (2 * ((m - 1) * k)) := by
        rw [hp1]
        exact bgPt_eq o r (k : ℤ)
          (by rw [hα]; push_cast [Nat.cast_sub hm1]; linear_combination (k : ℝ) * h2)
      rw [e]; exact hin1 _
    have hb : bgPt o r (α + -(δ / 2)) ∈ S := by
      have e : bgPt o r (α + -(δ / 2)) = p (2 * ((m - 1) * k) + 1) := by
        rw [hp2]
        exact bgPt_eq o r (k : ℤ)
          (by rw [hα]; push_cast [Nat.cast_sub hm1]; linear_combination (k : ℝ) * h2)
      rw [e]; exact hin2 _
    have hab : bgPt o r (α + δ / 2) ≠ bgPt o r (α + -(δ / 2)) := by
      intro h
      have h' := congrArg
        (fun v => inner ℝ (v - o) (!₂[Real.cos (α + δ / 2), Real.sin (α + δ / 2)] : P)) h
      simp only [bgPt_inner] at h'
      rw [sub_self, show α + -(δ / 2) - (α + δ / 2) = -δ by ring, Real.cos_zero,
        Real.cos_neg] at h'
      have hc : Real.cos δ = 1 := mul_left_cancel₀ hr.ne' (by linarith)
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hδ2).mp hc
      linarith
    have hfilt : S.filter (fun x => x ∈ segment ℝ (bgPt o ρ (α - ω / 2))
        (bgPt o ρ (α + ω / 2))) = {bgPt o r (α + δ / 2), bgPt o r (α + -(δ / 2))} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hseg⟩
        have hin := hline α x hseg
        obtain ⟨s, hs, M, rfl⟩ := hrep x hx k
        have hc := hcosS α _ hin
        have hc' : Real.cos (s * δ / 2 + ((2 * M : ℤ) : ℝ) * ω) = Real.cos (δ / 2) := by
          rw [← hc]; congr 1; rw [hα]; ring
        obtain ⟨l, hl⟩ := bg_cos_key hωn hδ hsmall hs (2 * M) hc'
        have hlR : ((2 * M : ℤ) : ℝ) = S.card * l := by exact_mod_cast hl
        have e : bgPt o r (φ - δ / 2 + 2 * k * ω + s * δ / 2 + ((2 * M : ℤ) : ℝ) * ω) =
            bgPt o r (α + s * δ / 2) :=
          bgPt_eq o r l (by rw [hα]; linear_combination ω * hlR + (l : ℝ) * hωn)
        rw [e]
        rcases hs with rfl | rfl
        · left; congr 1; ring
        · right; congr 1; ring
      · rintro (rfl | rfl)
        · exact ⟨ha, bgPt_mem_segment o hρpos hsw hρ hle₁⟩
        · exact ⟨hb, bgPt_mem_segment o hρpos hsw hρ₂ hle₂⟩
    rw [hfilt, Finset.card_pair hab]
  · show EdgeEmpty S o ρ (φ - δ / 2 - ω / 2) (2 * k + 1)
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = φ - δ / 2 + 2 * k * ω + ω := ⟨_, rfl⟩
    unfold EdgeEmpty
    rw [hv' (2 * k + 1) (α - ω / 2) (by rw [hα]; push_cast; ring),
      hv' (2 * k + 1 + 1) (α + ω / 2) (by rw [hα]; push_cast; ring)]
    intro x hx hxo
    have hin := hline α x (openSegment_subset_segment ℝ _ _ hxo)
    obtain ⟨s, hs, M, rfl⟩ := hrep x hx k
    have hc := hcosS α _ hin
    have hc' : Real.cos (s * δ / 2 + ((2 * M - 1 : ℤ) : ℝ) * ω) = Real.cos (δ / 2) := by
      rw [← hc]; congr 1; rw [hα]; push_cast; ring
    obtain ⟨l, hl⟩ := bg_cos_key hωn hδ hsmall hs (2 * M - 1) hc'
    have hmZ : (S.card : ℤ) = m + m := by exact_mod_cast hm
    obtain ⟨q, hq'⟩ : ∃ q : ℤ, q = (m : ℤ) * l := ⟨_, rfl⟩
    have : 2 * M - 1 = 2 * q := by rw [hl, hmZ, hq']; ring
    omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
