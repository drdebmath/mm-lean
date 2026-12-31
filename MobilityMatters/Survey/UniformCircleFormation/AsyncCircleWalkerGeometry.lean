module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.IssedNonempty
public import MobilityMatters.Survey.UniformCircleFormation.Shared.IssedUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.WgArgatSmul

@[expose] public section

/-!
# UCF ASYNC: disk, footprints and relocation after moving one class to SEC/3

Source: [Flocchini2017Uniform] (arXiv version), §4.1 and Lemmas 5.3.7–5.3.8 (p. 63).

All points of the Valid set `S` lie on `SEC(S)`, and `C` is a movable analogy class. Moving `C`
radially to `SEC/3` gives `T = (S \ C) ∪ F'(C)`. Since `SED(S \ C) = SED(S)` and every image lies
in that disk, `SED(T) = SED(S)` (uniqueness of the smallest enclosing disk, copied from the pattern
of `isSED_unique`). Positive radial scalings keep rays distinct and the sign of `cross` for a
principal direction, so `T` is neither Co-radial nor Half-disk. The footprint on `T` inverts the
move, the internal points of `T` are `F'(C)`, the external ones are `S \ C`, and the footprints
relocate `I(T)` onto `C` inside the occupied sectors: the clockwise angle from `F'(x)` to `x` is
zero, while no point of `S \ C` lies on the ray of `x` (`S` is not Co-radial).

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 and Lemmas 5.3.7–5.3.8 | `movable_class_radial_geometry` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Helpers (patterns of `AsyncCircleFrameGeom`, `AsyncCircleFrameClasses`) -/

/-- The clockwise angle `cw c a b` is nonnegative, since it is a reduction into `[0, 2π)`. -/
theorem wg_cw_nonneg (c a b : P) : 0 ≤ cw c a b :=
  (toIcoMod_mem_Ico Real.two_pi_pos 0 (argAt c a - argAt c b)).1

/-- Two points with the same argument about `c` are at clockwise angle zero.
Used in the relocation step: `F'(x)` and `x` lie on one ray from the centre. -/
theorem wg_cw_zero {c a b : P} (h : argAt c a = argAt c b) : cw c a b = 0 := by
  unfold cw; rw [h, sub_self]; exact ucf_tm_nonneg le_rfl Real.two_pi_pos

/-- A positive radial scaling about `c` keeps the argument: if `y - c = t • (x - c)` with
`0 < t`, then `argAt c y = argAt c x`. Applied to `antiFoot` with `t = 1/3`.
Thin application of `ucf_argAt_smul` (`Shared/WgArgatSmul`). -/
theorem wg_argAt_smul {c x y : P} {t : ℝ} (ht : 0 < t) (h : y - c = t • (x - c)) :
    argAt c y = argAt c x :=
  ucf_argAt_smul ht h

/-- `cross` is linear in its second argument under scalar multiplication. Used to show that
a positive radial scaling keeps the sign of `cross` with a principal direction (not Half-disk). -/
theorem wg_cross_smul (k : ℝ) (u w : P) : cross u (k • w) = k * cross u w := by
  simp [cross]
  ring

/-- A set with a smallest enclosing disk is nonempty: for the empty set every radius,
hence `ρ - 1`, would also enclose it, contradicting minimality. -/
theorem wg_isSED_nonempty {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) : S.Nonempty :=
  ucf_isSED_nonempty h

/-- Uniqueness of the smallest enclosing disk: two smallest enclosing disks of `S` have the
same radius and the same centre (otherwise the disk about the midpoint of the centres, of
radius `√(ρ² - |c c'|²/4)`, would enclose `S` and be smaller, by the parallelogram law). -/
theorem wg_isSED_unique {S : Finset P} {c c' : P} {ρ ρ' : ℝ} (h : IsSED S c ρ)
    (h' : IsSED S c' ρ') : c = c' ∧ ρ = ρ' :=
  ucf_isSED_unique h h'

/-- If `S` has some smallest enclosing disk, then `center S` and `radius S` form one. -/
theorem wg_isSED_self {S : Finset P} (hex : ∃ c ρ, IsSED S c ρ) :
    IsSED S (center S) (radius S) := by
  unfold center radius
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec hex)

/-- A nonzero `radius S` means `S` has a smallest enclosing disk, given by `center S` and
`radius S` (`radius` is `0` by definition when no such disk exists). -/
theorem wg_isSED_of_radius {S : Finset P} (h : radius S ≠ 0) :
    IsSED S (center S) (radius S) := by
  by_cases hex : ∃ c ρ, IsSED S c ρ
  · exact wg_isSED_self hex
  · unfold radius at h
    rw [dite_eq_right hex] at h
    exact (h rfl).elim

/-- Any smallest enclosing disk `(c, ρ)` of `T` is the one read by `center T` and `radius T`.
Used to show `SED(T) = SED(S)` after the radial move. -/
theorem wg_center_of_isSED {T : Finset P} {c : P} {ρ : ℝ} (h : IsSED T c ρ) :
    center T = c ∧ radius T = ρ :=
  wg_isSED_unique (wg_isSED_self ⟨c, ρ, h⟩) h

/-! ## The radial move of a movable class -/

/-- [Flocchini2017Uniform], §4.1 and Lemmas 5.3.7–5.3.8 (p. 63). For a Valid set `S` on its
`SEC` and a movable analogy class `C`, moving `C` radially to `SEC/3` gives `T` with the same
`SED`, neither Co-radial nor Half-disk, every point on `SEC` or `SEC/3`, footprints inverting
the move, `I(T) = F'(C)`, `E(T) = S \ C`, and a relocation of `I(T)` onto `C`. -/
theorem movable_class_radial_geometry {S C : Finset P} (hV : IsValid S)
    (hS : ∀ x ∈ S, OnSEC S x) (hM : IsMovable S C) :
    let T := (S \ C) ∪ C.image (antiFoot S)
    let g := fun x => if x ∈ C then antiFoot S x else x
    S.image g = T ∧ Set.InjOn g (S : Set P) ∧
      (∀ x ∈ S, ∃ t : ℝ, 0 < t ∧ g x - center S = t • (x - center S)) ∧
      center T = center S ∧ ¬ IsCoRadial T ∧ ¬ IsHalfDisk T ∧
      (∀ x ∈ T, OnSEC T x ∨ OnSEC3 T x) ∧
      (∀ x ∈ S, foot T (g x) = x) ∧
      (∀ x ∈ S, g x ∈ intPts T ↔ x ∈ C) ∧
      intPts T = C.image (antiFoot S) ∧ extPts T = S \ C ∧ IsRelocation T C := by
  intro T g
  have hd : ∀ x ∈ S, dist x (center S) = radius S := hS
  obtain ⟨⟨x0, _, hCeq⟩, _, hcen, hrad⟩ := hM
  have hCsub : C ⊆ S := by rw [hCeq]; exact Finset.filter_subset _ _
  have hρ : 0 < radius S := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by have := hV.1; omega : 1 < S.card)
    by_contra hneg
    have h1 : dist x (center S) = 0 := le_antisymm (by rw [hd x hx]; linarith) dist_nonneg
    have h2 : dist y (center S) = 0 := le_antisymm (by rw [hd y hy]; linarith) dist_nonneg
    exact hxy ((dist_eq_zero.1 h1).trans (dist_eq_zero.1 h2).symm)
  have hρ0 : radius S ≠ 0 := hρ.ne'
  have hSC : IsSED (S \ C) (center S) (radius S) := by
    have := wg_isSED_of_radius (S := S \ C) (by rw [hrad]; exact hρ0)
    rwa [hcen, hrad] at this
  have haf : ∀ x ∈ S, antiFoot S x - center S = (1 / 3 : ℝ) • (x - center S) := by
    intro x hx
    unfold antiFoot
    rw [hd x hx, add_sub_cancel_left, div_right_comm, div_self hρ0]
  have hdaf : ∀ x ∈ S, dist (antiFoot S x) (center S) = radius S / 3 := by
    intro x hx
    rw [dist_eq_norm, haf x hx, norm_smul, ← dist_eq_norm, hd x hx, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    ring
  have hTmem : ∀ z, z ∈ T ↔ (z ∈ S ∧ z ∉ C) ∨ ∃ x ∈ C, antiFoot S x = z := by
    intro z
    simp only [T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  have hgC : ∀ x ∈ C, g x = antiFoot S x := by
    intro x hx; simp only [g, ite_eq_left hx]
  have hgN : ∀ x ∉ C, g x = x := by
    intro x hx; simp only [g, ite_eq_right hx]
  have hgray : ∀ x ∈ S, ∃ t : ℝ, 0 < t ∧ g x - center S = t • (x - center S) := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact ⟨1 / 3, by norm_num, by rw [hgC x hxC, haf x hx]⟩
    · exact ⟨1, one_pos, by rw [hgN x hxC, one_smul]⟩
  have hTdisk : ∀ z ∈ T, dist z (center S) ≤ radius S := by
    intro z hz
    rcases (hTmem z).1 hz with ⟨hz, -⟩ | ⟨x, hxC, rfl⟩
    · exact (hd z hz).le
    · rw [hdaf x (hCsub hxC)]; linarith
  have hSEDT : IsSED T (center S) (radius S) :=
    ⟨hTdisk, fun c' ρ' h => hSC.2 c' ρ' fun x hx =>
      h x ((hTmem x).2 (Or.inl (Finset.mem_sdiff.1 hx)))⟩
  obtain ⟨hcT, hrT⟩ := wg_center_of_isSED hSEDT
  have hon : ∀ z, OnSEC T z ↔ dist z (center S) = radius S := by
    intro z; unfold OnSEC; rw [hcT, hrT]
  -- (1) the image
  have himg : S.image g = T := by
    ext z
    simp only [Finset.mem_image]
    rw [hTmem]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxC : x ∈ C
      · exact Or.inr ⟨x, hxC, (hgC x hxC).symm⟩
      · rw [hgN x hxC]; exact Or.inl ⟨hx, hxC⟩
    · rintro (⟨hz, hzC⟩ | ⟨x, hxC, rfl⟩)
      · exact ⟨z, hz, hgN z hzC⟩
      · exact ⟨x, hCsub hxC, hgC x hxC⟩
  have hgT : ∀ x ∈ S, g x ∈ T := by
    intro x hx; rw [← himg]; exact Finset.mem_image_of_mem g hx
  -- (8) footprints invert the move
  have hfoot : ∀ x ∈ S, foot T (g x) = x := by
    intro x hx
    unfold foot
    rw [hcT, hrT]
    by_cases hxC : x ∈ C
    · rw [hgC x hxC, hdaf x hx, haf x hx, smul_smul]
      have : radius S / (radius S / 3) * (1 / 3) = 1 := by field_simp
      rw [this, one_smul, add_sub_cancel]
    · rw [hgN x hxC, hd x hx, div_self hρ0, one_smul, add_sub_cancel]
  have hinj : Set.InjOn g (S : Set P) := by
    intro x hx y hy hxy
    calc x = foot T (g x) := (hfoot x hx).symm
      _ = foot T (g y) := by rw [hxy]
      _ = y := hfoot y hy
  -- (5) not Co-radial
  have hnco : ¬ IsCoRadial T := by
    rintro ⟨z, hz, w, hw, hzw, hsr⟩
    rw [hcT] at hsr
    rw [← himg] at hz hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨s, hs, hsx⟩ := hgray x hx
    obtain ⟨t, ht, hty⟩ := hgray y hy
    rw [hsx, hty] at hsr
    have h1 := (hsr.pos_smul_left (inv_pos.2 hs)).pos_smul_right (inv_pos.2 ht)
    rw [inv_smul_smul₀ hs.ne', inv_smul_smul₀ ht.ne'] at h1
    exact hV.2.1 ⟨x, hx, y, hy, fun h => hzw (by rw [h]), h1⟩
  -- (6) not Half-disk
  have hnhd : ¬ IsHalfDisk T := by
    rintro ⟨v, hv0, hv⟩
    apply hV.2.2.1
    refine ⟨v, hv0, fun x hx => ?_⟩
    obtain ⟨t, ht, hxt⟩ := hgray x hx
    have h := hv (g x) (hgT x hx)
    rw [hcT, hxt, wg_cross_smul] at h
    by_contra hpos
    nlinarith [mul_pos ht (not_le.1 hpos)]
  -- (7) every point on SEC or SEC/3
  have hsec : ∀ z ∈ T, OnSEC T z ∨ OnSEC3 T z := by
    intro z hz
    unfold OnSEC3
    rw [hon, hcT, hrT]
    rcases (hTmem z).1 hz with ⟨hz, -⟩ | ⟨x, hxC, rfl⟩
    · exact Or.inl (hd z hz)
    · exact Or.inr (hdaf x (hCsub hxC))
  -- (9) internal images
  have hintIff : ∀ x ∈ S, g x ∈ intPts T ↔ x ∈ C := by
    intro x hx
    rw [intPts, Finset.mem_filter, hon]
    by_cases hxC : x ∈ C
    · refine iff_of_true ⟨hgT x hx, ?_⟩ hxC
      rw [hgC x hxC, hdaf x hx]; intro h; linarith
    · refine iff_of_false ?_ hxC
      rintro ⟨-, h⟩
      exact h (by rw [hgN x hxC]; exact hd x hx)
  -- (10) internal points
  have hint : intPts T = C.image (antiFoot S) := by
    ext z
    rw [intPts, Finset.mem_filter, hon, hTmem, Finset.mem_image]
    constructor
    · rintro ⟨(⟨hz, -⟩ | h), hne⟩
      · exact absurd (hd z hz) hne
      · exact h
    · rintro ⟨x, hxC, rfl⟩
      exact ⟨Or.inr ⟨x, hxC, rfl⟩, by rw [hdaf x (hCsub hxC)]; intro h; linarith⟩
  -- (11) external points
  have hext : extPts T = S \ C := by
    ext z
    rw [extPts, Finset.mem_filter, hon, hTmem, Finset.mem_sdiff]
    constructor
    · rintro ⟨(h | ⟨x, hxC, rfl⟩), he⟩
      · exact h
      · exfalso; rw [hdaf x (hCsub hxC)] at he; linarith
    · rintro ⟨hz, hzC⟩
      exact ⟨Or.inl ⟨hz, hzC⟩, hd z hz⟩
  -- (12) the footprints relocate I(T) onto C
  have hfa : ∀ x ∈ C, foot T (antiFoot S x) = x := by
    intro x hxC; rw [← hgC x hxC]; exact hfoot x (hCsub hxC)
  have hreloc : IsRelocation T C := by
    refine ⟨foot T, ⟨?_, ?_⟩, ?_⟩
    · intro z hz w hw hzw
      rw [Finset.mem_coe, hint] at hz hw
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.1 hw
      rw [hfa x hxC, hfa y hyC] at hzw
      rw [hzw]
    · intro z hz
      rw [hint] at hz
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.1 hz
      have hx := hCsub hxC
      rw [hfa x hxC, hext, hcT]
      refine ⟨(hon x).2 (hd x hx), Or.inl fun e he => ?_⟩
      rw [Finset.mem_sdiff] at he
      have harg : argAt (center S) (antiFoot S x) = argAt (center S) x :=
        wg_argAt_smul (by norm_num : (0 : ℝ) < 1 / 3) (haf x hx)
      rw [wg_cw_zero harg]
      rcases (wg_cw_nonneg (center S) (antiFoot S x) e).lt_or_eq with h | h
      · exact h
      · exfalso
        have h2 := ucf_cw_eq_zero h.symm
        rw [harg] at h2
        exact hV.2.1 ⟨x, hx, e, he.1, fun hxe => he.2 (hxe ▸ hxC), ucf_sameRay_of_arg h2⟩
    · rw [hint]
      ext x
      simp only [Finset.mem_image]
      constructor
      · intro hxC
        exact ⟨antiFoot S x, ⟨x, hxC, rfl⟩, hfa x hxC⟩
      · rintro ⟨z, ⟨y, hyC, rfl⟩, rfl⟩
        rw [hfa y hyC]; exact hyC
  exact ⟨himg, hinj, hgray, hcT, hnco, hnhd, hsec, hfoot, hintIff, hint, hext, hreloc⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
