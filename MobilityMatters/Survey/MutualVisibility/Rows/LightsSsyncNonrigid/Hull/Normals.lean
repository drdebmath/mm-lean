module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Shared.Inner2

@[expose] public section

/-!
# hullProg (hub task #1844, piece of #1933): finitely many edge directions

Status: PROVED (`normals_gap`). New program (#1844), no paper attribution and no row credit
(coordinator ruling 28 Nov 2026).

In the plane, the unit vectors orthogonal to a nonzero vector `v` are `a` and `-a` for any one of
them (`unit_perp_eq`), so the unit normals of the lines through two points of a finite set form a
finite set, and the positive values of `1 - ⟪u, u'⟫²` over pairs of them have a positive minimum.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Normals

open MobilityMatters MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- The inner product in coordinates; the proof is the shared `Shared.Inner2.inner_coord2`. -/
theorem inner_two (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.Inner2.inner_coord2 x y

theorem norm_one_two {x : P} (h : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 = 1 := by
  have e := real_inner_self_eq_norm_sq x
  rw [h, inner_two] at e
  linear_combination e

/-- **Two unit vectors orthogonal to the same nonzero plane vector are equal or opposite.** -/
theorem unit_perp_eq {v a u : P} (hv : v ≠ 0) (ha : ‖a‖ = 1) (hu : ‖u‖ = 1)
    (hav : inner ℝ a v = 0) (huv : inner ℝ u v = 0) : u = a ∨ u = -a := by
  have ha2 := norm_one_two ha
  have hu2 := norm_one_two hu
  rw [inner_two] at hav huv
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i
    · simpa using h.1
    · simpa using h.2
  have hc : u 0 * a 1 - u 1 * a 0 = 0 := by
    rcases hv' with h | h
    · apply mul_left_cancel₀ h
      linear_combination a 1 * huv - u 1 * hav
    · apply mul_left_cancel₀ h
      linear_combination u 0 * hav - a 0 * huv
  have hi : (u 0 * a 0 + u 1 * a 1 - 1) * (u 0 * a 0 + u 1 * a 1 + 1) = 0 := by
    linear_combination (a 0 ^ 2 + a 1 ^ 2) * hu2 + ha2 - (u 0 * a 1 - u 1 * a 0) * hc
  rcases mul_eq_zero.1 hi with h1 | h1
  · left
    have h0 : (u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2 = 0 := by
      linear_combination hu2 + ha2 - 2 * h1
    obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
    have f0 := pow_eq_zero_iff (two_ne_zero) |>.1 e0
    have f1 := pow_eq_zero_iff (two_ne_zero) |>.1 e1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; linarith
    · simp only [Fin.mk_one, Fin.isValue]; linarith
  · right
    have h0 : (u 0 + a 0) ^ 2 + (u 1 + a 1) ^ 2 = 0 := by
      linear_combination hu2 + ha2 + 2 * h1
    obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
    have f0 := pow_eq_zero_iff (two_ne_zero) |>.1 e0
    have f1 := pow_eq_zero_iff (two_ne_zero) |>.1 e1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.neg_apply]; linarith
    · simp only [Fin.mk_one, Fin.isValue, PiLp.neg_apply]; linarith

/-- The unit vectors orthogonal to a nonzero plane vector form a finite set. -/
theorem finite_unit_perp (v : P) (hv : v ≠ 0) :
    {u : P | ‖u‖ = 1 ∧ inner ℝ u v = 0}.Finite := by
  rcases Set.eq_empty_or_nonempty {u : P | ‖u‖ = 1 ∧ inner ℝ u v = 0} with h | ⟨a, ha, hav⟩
  · rw [h]
    exact Set.finite_empty
  · refine (Set.toFinite ({a, -a} : Set P)).subset ?_
    rintro u ⟨hu, huv⟩
    rcases unit_perp_eq hv ha hu hav huv with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- **The unit normals of the lines through two points of a finite set are finitely many**, so two
of them that are not parallel make an angle bounded away from `0`: `1 - ⟪u, u'⟫² ≥ κ > 0`. -/
theorem normals_gap (E : Finset P) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u u' : P, ‖u‖ = 1 → ‖u'‖ = 1 →
      (∃ c ∈ E, ∃ d ∈ E, c ≠ d ∧ inner ℝ u (d - c) = 0) →
      (∃ c ∈ E, ∃ d ∈ E, c ≠ d ∧ inner ℝ u' (d - c) = 0) →
      inner ℝ u u' ^ 2 < 1 → κ ≤ 1 - inner ℝ u u' ^ 2 := by
  classical
  set S : Set P := {u | ‖u‖ = 1 ∧ ∃ c ∈ E, ∃ d ∈ E, c ≠ d ∧ inner ℝ u (d - c) = 0} with hSdef
  have hS : S.Finite := by
    refine (Set.Finite.biUnion (s := ((E ×ˢ E).filter (fun q => q.1 ≠ q.2) : Set (P × P)))
      (t := fun q => {u : P | ‖u‖ = 1 ∧ inner ℝ u (q.2 - q.1) = 0}) (Finset.finite_toSet _)
      (fun q hq => finite_unit_perp _ ?_)).subset ?_
    · have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
      exact sub_ne_zero.2 (Ne.symm hq')
    · rintro u ⟨hu, c, hc, d, hd, hcd, h⟩
      refine Set.mem_iUnion₂.2 ⟨(c, d), ?_, hu, h⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, hd⟩, hcd⟩)
  set V : Set ℝ := (fun q : P × P => 1 - inner ℝ q.1 q.2 ^ 2) ''
    ((S ×ˢ S) ∩ {q | inner ℝ q.1 q.2 ^ 2 < 1}) with hVdef
  have hV : V.Finite := ((hS.prod hS).inter_of_left _).image _
  set F : Finset ℝ := insert 1 hV.toFinset with hFdef
  have hF : F.Nonempty := Finset.insert_nonempty _ _
  refine ⟨F.min' hF, ?_, ?_⟩
  · refine (Finset.lt_min'_iff F hF).2 fun y hy => ?_
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := (Set.Finite.mem_toFinset hV).1 h
      have hq' : inner ℝ q.1 q.2 ^ 2 < 1 := hq
      show 0 < 1 - inner ℝ q.1 q.2 ^ 2
      linarith
  · intro u u' hu hu' h1 h2 hlt
    refine Finset.min'_le F _ (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hV).2 ?_))
    exact ⟨(u, u'), ⟨⟨⟨hu, h1⟩, ⟨hu', h2⟩⟩, hlt⟩, rfl⟩

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Normals
