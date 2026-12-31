module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiStill

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.2.20, the supporting polygon is centred (non-companion case)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.20 pp. 46-47 (with Lemma 5.2.3,
Lemma 5.2.7, Obs. 5.2.13). Subtask of #1281 (#1127, #1109).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.20 (non-companion case: the supporting polygon is centred at the centre of SED) | `dbf_center` | PROVED (from #1803 `dbc_still_rot`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The angle of the outward normal of marked edge `2j + pm` of an `n`-gon with phase `φ`
(`polyEdgesNormal φ n (2j + pm)` is the unit vector at this angle). -/
def dbcAng (φ : ℝ) (n pm j : ℕ) : ℝ := φ + Real.pi * (2 * ((2 * j + pm : ℕ) : ℝ) + 1) / n

/-- Marked edge `j + 2` has its normal turned by `8π/n` from that of marked edge `j`. -/
theorem dbcAng_add_two (φ : ℝ) (n pm j : ℕ) :
    dbcAng φ n pm (j + 2) = dbcAng φ n pm j + 8 * Real.pi / n := by
  unfold dbcAng; push_cast; ring

/-- A rotation by `θ` of a vector and of a direction keeps their inner product. -/
theorem dbc_rot_inv (x y A θ : ℝ) :
    (Real.cos θ * x - Real.sin θ * y) * Real.cos (A + θ) +
      (Real.sin θ * x + Real.cos θ * y) * Real.sin (A + θ) =
      x * Real.cos A + y * Real.sin A := by
  rw [Real.cos_add, Real.sin_add]
  linear_combination (x * Real.cos A + y * Real.sin A) * Real.sin_sq_add_cos_sq θ

/-- The unit vectors at angles `a` and `a + θ`, `0 < θ < 2π`, differ. -/
theorem dbc_ne_dir (a θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    ¬ (Real.cos a = Real.cos (a + θ) ∧ Real.sin a = Real.sin (a + θ)) := by
  rintro ⟨hc, hs⟩
  have e : Real.cos θ = Real.cos (a + θ) * Real.cos a + Real.sin (a + θ) * Real.sin a := by
    rw [← Real.cos_sub]; congr 1; ring
  rw [← hc, ← hs] at e
  have h : Real.cos θ = 1 := by linear_combination e + Real.sin_sq_add_cos_sq a
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h1).mp h
  linarith

/-- Lemma 5.2.20, first step: in a non-companion Pre-regular completion of a Double-biangular
set (one analogy class still on `SEC`, the other sliding radially in `SED`), every marked supporting
polygon is centred at the centre of `SED(S)`. -/
theorem dbf_center {S M T : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hH : ¬ IsHalfDisk S) (hMS : M ⊆ S)
    (hMc : ∃ z ∈ S, M = analogyClass S z) (hF : ∀ x ∈ S, x ∉ M → OnSEC S x)
    (hT : T ∈ pfsComp S M) (hcT : center T = center S) (hrT : radius T = radius S)
    {o : P} {ρ φ : ℝ} {pm : ℕ} (hms : IsMarkedSupporting T o ρ φ pm)
    (hnc : ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
      p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q) :
    o = center S := by
  obtain ⟨h4, s, hs⟩ := dbc_still_rot h5 hC h2 hH hMS hMc hF hT hcT hrT hms hnc
  have hcard : T.card = S.card := pfs_card hT
  have hnpos : (0 : ℝ) < T.card := by exact_mod_cast (show 0 < T.card by omega)
  -- the still point `s j` lies on the line of marked edge `2j + pm`
  have hline : ∀ j : ℕ,
      ((s j).ofLp 0 - o.ofLp 0) * Real.cos (dbcAng φ T.card pm j) +
        ((s j).ofLp 1 - o.ofLp 1) * Real.sin (dbcAng φ T.card pm j) =
        ρ * Real.cos (Real.pi / T.card) := by
    intro j
    have h := pfs_nrm (s j) o φ T.card (2 * j + pm)
    rw [supUnique_sv_eq o ρ φ T.card (2 * j + pm) (hs j).2.2.1] at h
    exact h.symm
  -- the offset `c - o` has the same component along the normals of marked edges `j`, `j + 2`
  have hE : ∀ j : ℕ,
      ((center S).ofLp 0 - o.ofLp 0) * Real.cos (dbcAng φ T.card pm (j + 2)) +
        ((center S).ofLp 1 - o.ofLp 1) * Real.sin (dbcAng φ T.card pm (j + 2)) =
      ((center S).ofLp 0 - o.ofLp 0) * Real.cos (dbcAng φ T.card pm j) +
        ((center S).ofLp 1 - o.ofLp 1) * Real.sin (dbcAng φ T.card pm j) := by
    intro j
    have h1 := hline (j + 2)
    have h2 := hline j
    obtain ⟨-, -, -, hx, hy⟩ := hs j
    have hk := dbc_rot_inv ((s j).ofLp 0 - (center S).ofLp 0) ((s j).ofLp 1 - (center S).ofLp 1)
      (dbcAng φ T.card pm j) (8 * Real.pi / T.card)
    rw [← hx, ← hy, ← dbcAng_add_two] at hk
    linear_combination h1 - h2 - hk
  have hθ0 : 0 < 8 * Real.pi / T.card := div_pos (by positivity) hnpos
  rcases (show T.card = 8 ∨ 12 ≤ T.card by omega) with h8 | h12
  · -- `n = 8`: opposite normals give the components along two orthogonal normals
    have e2 : dbcAng φ T.card pm (0 + 2) = dbcAng φ T.card pm 0 + Real.pi := by
      unfold dbcAng; rw [h8]; push_cast; ring
    have e3 : dbcAng φ T.card pm (1 + 2) = dbcAng φ T.card pm 1 + Real.pi := by
      unfold dbcAng; rw [h8]; push_cast; ring
    have e1 : dbcAng φ T.card pm 1 = dbcAng φ T.card pm 0 + Real.pi / 2 := by
      unfold dbcAng; rw [h8]; push_cast; ring
    have hE0 := hE 0
    rw [e2, Real.cos_add_pi, Real.sin_add_pi] at hE0
    have hE1 := hE 1
    rw [e3, Real.cos_add_pi, Real.sin_add_pi, e1, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two] at hE1
    have hd0 : (center S).ofLp 0 - o.ofLp 0 = 0 := by
      linear_combination (-(Real.cos (dbcAng φ T.card pm 0)) / 2) * hE0 +
        (Real.sin (dbcAng φ T.card pm 0) / 2) * hE1 -
        ((center S).ofLp 0 - o.ofLp 0) * Real.sin_sq_add_cos_sq (dbcAng φ T.card pm 0)
    have hd1 : (center S).ofLp 1 - o.ofLp 1 = 0 := by
      linear_combination (-(Real.sin (dbcAng φ T.card pm 0)) / 2) * hE0 -
        (Real.cos (dbcAng φ T.card pm 0) / 2) * hE1 -
        ((center S).ofLp 1 - o.ofLp 1) * Real.sin_sq_add_cos_sq (dbcAng φ T.card pm 0)
    exact pfs_ext (by linarith) (by linarith)
  · -- `n ≥ 12`: three distinct normals with the same component of `c - o`
    have h12r : (12 : ℝ) ≤ T.card := by exact_mod_cast h12
    have hθ2 : 8 * Real.pi / T.card < 2 * Real.pi := by
      rw [div_lt_iff₀ hnpos]; nlinarith [Real.pi_pos]
    have hθθ : 8 * Real.pi / T.card + 8 * Real.pi / T.card < 2 * Real.pi := by
      rw [← add_div, div_lt_iff₀ hnpos]; nlinarith [Real.pi_pos]
    have hθθ0 : 0 < 8 * Real.pi / T.card + 8 * Real.pi / T.card := by linarith
    have e4 : dbcAng φ T.card pm (0 + 2 + 2) =
        dbcAng φ T.card pm 0 + (8 * Real.pi / T.card + 8 * Real.pi / T.card) := by
      unfold dbcAng; push_cast; ring
    have d12 := dbc_ne_dir (dbcAng φ T.card pm 0) _ hθ0 hθ2
    rw [← dbcAng_add_two] at d12
    have d13 := dbc_ne_dir (dbcAng φ T.card pm 0) _ hθθ0 hθθ
    rw [← e4] at d13
    have d23 := dbc_ne_dir (dbcAng φ T.card pm (0 + 2)) _ hθ0 hθ2
    rw [← dbcAng_add_two] at d23
    obtain ⟨hd0, hd1⟩ := pfs_three rfl (hE 0) ((hE (0 + 2)).trans (hE 0)) d12 d13 d23
    exact pfs_ext (by linarith) (by linarith)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
