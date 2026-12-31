module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleOccupiedSectorCount
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishReachTwo
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsroPrefDir
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsSeqSurj

@[expose] public section

/-!
# Occupied sectors, order isomorphisms and finish correspondences of Valid and Ready sets

Source: [Flocchini2017Uniform] (arXiv version), §4.1: Proposition 4.1.9 p. 24, Propositions 4.1.20
and 4.1.21 pp. 30-31, and the sector bookkeeping of the proof of Lemma 5.3.10 p. 65. Subtask (B) of
#1059.

| Source | Lean name | Status |
| --- | --- | --- |
| Valid sets have external points | `fs_ext_nonempty` | PROVED |
| Prop. 4.1.9 p. 24 | `fs_sector_count` | PROVED (via `fsc_occupied_sector_count`, #1085) |
| uniqueness in Prop. 4.1.20 (order isomorphisms agreeing at a point) | `fs_orderIso_eq` | PROVED |
| existence in Prop. 4.1.20 (correspondence from a relocation) | `fs_corr_of_reloc` | PROVED (via `dup_fsro_finish_corr`, `Shared/DupFsroPrefDir.lean`) |
| finish set on `SEC` (p. 30) | `finishSet_onSEC` | PROVED (in `Shared/Helpers02Finish`) |
| proof of Lemma 5.3.10 p. 65 (in-sector moves keep `SED` and relocations) | `fs_move_sed` | PROVED |
| Prop. 4.1.21 p. 31, for any correspondence onto points of `SEC` | `fs_reach` | PROVED (via `frt_finish_reach`, #1087) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A Valid set has points on its `SEC`. -/
theorem fs_ext_nonempty {S : Finset P} (hS : IsValid S) : (extPts S).Nonempty := by
  exact fr_ext_ne (fr_valid_ne hS)

/-- Proposition 4.1.9: in a Valid and Ready set, either every occupied sector holds exactly one
internal point, or every occupied sector holds exactly two. -/
theorem fs_sector_count {S : Finset P} (hS : IsValid S) (hR : IsReady S) :
    (∀ x ∈ intPts S, ((intPts S).filter fun y => SameSector (center S) (extPts S) x y).card = 1) ∨
      (∀ x ∈ intPts S,
        ((intPts S).filter fun y => SameSector (center S) (extPts S) x y).card = 2) := by
  exact fsc_occupied_sector_count hS hR

/-- In a non-co-radial set `A` with a point `e ∈ A`, every point of `A` occurs in the clockwise sequence `cwSeq A e` (injectivity on the first `A.card` indices plus a cardinality count). -/
private theorem fs_seq_surj {A : Finset P} (hC : ¬ IsCoRadial A) {e : P} (he : e ∈ A) :
    ∀ x ∈ A, ∃ i, cwSeq A e i = x := dup_fs_seq_surj hC he

/-- Two clockwise-order isomorphisms of a non-co-radial set that agree at one point agree
everywhere (iterate `cwNext`). -/
theorem fs_orderIso_eq {A B : Finset P} (hC : ¬ IsCoRadial A) {g g' : P → P}
    (hg : IsOrderIso A B g) (hg' : IsOrderIso A B g') {x₀ : P} (hx₀ : x₀ ∈ A)
    (h0 : g x₀ = g' x₀) : ∀ x ∈ A, g x = g' x := by
  have h (i : ℕ) : g (cwSeq A x₀ i) = g' (cwSeq A x₀ i) := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      rw [fc_seq_succ, hg.2 _ (fc_seq_mem hx₀ i), hg'.2 _ (fc_seq_mem hx₀ i), ih]
  intro x hx
  obtain ⟨i, rfl⟩ := fs_seq_surj hC hx₀ x hx
  exact h i

/-! Sorting a relocation into an order-preserving correspondence (task #1086); the sorting helpers live in `Shared/DupFsroPrefDir`. -/
/-- Existence part of Proposition 4.1.20: every relocation of `I(S)` carries an order-preserving
correspondence within occupied sectors (sort the points of each sector). -/
theorem fs_corr_of_reloc {S F : Finset P} (hS : IsValid S) (hF : IsRelocation S F) :
    ∃ g, IsFinishCorr S g F := by
  exact dup_fsro_finish_corr hS hF

/-- `SameSector` is symmetric. -/
private theorem fs_sector_symm {c x y : P} {E : Finset P} (h : SameSector c E x y) :
    SameSector c E y x := h.symm

/-- If `x` and `y` are in the same sector of `E` around `c`, then no point of `E` lies on the ray from `c` through `x`. -/
private theorem fs_sector_off {c x y : P} {E : Finset P} (h : SameSector c E x y) :
    ∀ e ∈ E, argAt c e ≠ argAt c x := by
  intro e he hea
  rcases h with h | h
  · have hh := h e he
    rw [fr_cw_zero hea.symm] at hh
    exact (not_lt_of_ge (fc_cw_mem c x y).1) hh
  · have hh := h e he
    have heq : cw c y e = cw c y x := by unfold cw; rw [hea]
    rw [heq] at hh
    exact (lt_irrefl _) hh

/-- For a Valid set `S`, `SameSector` with respect to its centre and external points is transitive: if `x` shares a sector with `y` and with `z`, then `y` shares a sector with `z`. -/
private theorem fs_sector_trans {S : Finset P} (hS : IsValid S) {x y z : P}
    (hxy : SameSector (center S) (extPts S) x y)
    (hxz : SameSector (center S) (extPts S) x z) :
    SameSector (center S) (extPts S) y z := by
  have hE : ∀ e ∈ extPts S, dist e (center S) = radius S := fun _ he => (fc_ext_mem he).2
  have h2 := fr_ext_two hS
  obtain ⟨a, ha⟩ := fr_start_exists (c := center S) (fs_ext_nonempty hS) x
  have hy := (fr_sameSector_start hE h2 (fs_sector_off hxy)
    (fs_sector_off (fs_sector_symm hxy)) hxy a).1 ha
  have hz := (fr_sameSector_start hE h2 (fs_sector_off hxz)
    (fs_sector_off (fs_sector_symm hxz)) hxz a).1 ha
  rcases le_total (cw (center S) a y) (cw (center S) a z) with h | h
  · exact Or.inl (fr_sameSector_of hE ha.1 (h2 a ha.1)
      (fs_sector_off (fs_sector_symm hxy) a ha.1) h ((fr_isStart_iff hE ha.1 (h2 a ha.1) z).1 hz))
  · exact Or.inr (fr_sameSector_of hE ha.1 (h2 a ha.1)
      (fs_sector_off (fs_sector_symm hxz) a ha.1) h ((fr_isStart_iff hE ha.1 (h2 a ha.1) y).1 hy))

/-- Transport of relocations along a bijection of internal points: if `T` has the same centre, radius and external points as the Valid set `S`, and `g` is a bijection from the internal points of `S` onto those of `T` that keeps each point in its sector, then every relocation `R` of `T` is a relocation of `S`. -/
private theorem fs_transport_reloc {S T R : Finset P} (hS : IsValid S) {g : P → P}
    (hc : center T = center S) (hr : radius T = radius S) (hE : extPts T = extPts S)
    (hg : Set.BijOn g (intPts S : Set P) (intPts T : Set P))
    (hsec : ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x))
    (hrel : IsRelocation T R) : IsRelocation S R := by
  obtain ⟨f, hf, rfl⟩ := hrel
  refine ⟨fun x => f (g x), ⟨hf.1.comp hg.2.1 hg.1, ?_⟩, ?_⟩
  · intro x hx
    have hxg : g x ∈ intPts T := hg.1 hx
    have ⟨hon, hs⟩ := hf.2 (g x) hxg
    rw [hc, hE] at hs
    exact ⟨by simpa only [OnSEC, hc, hr] using hon,
      fs_sector_trans hS (fs_sector_symm (hsec x hx)) hs⟩
  · ext q
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hg.2.2 hy
      exact ⟨x, hx, congrArg f hxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g x, hg.1 hx, rfl⟩

/-- Moving the internal points of a Valid and Ready set within their occupied sectors, keeping
their order and the external points, keeps `SED` and the relocations of the internal points. -/
theorem fs_move_sed {S S' : Finset P} (hS : IsValid S) (hR : IsReady S) (hS' : IsValid S')
    (hR' : IsReady S') (hE : extPts S' = extPts S)
    (hg : ∃ g, IsOrderIso S S' g ∧ (∀ x ∈ extPts S, g x = x) ∧
      ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x)) :
    center S' = center S ∧ radius S' = radius S ∧ ∀ R, IsRelocation S' R ↔ IsRelocation S R := by
  classical
  clear hR hR'
  obtain ⟨g, horder, hfix, hsector⟩ := hg
  have hsed {T : Finset P} (hT : IsValid T) : IsSED (extPts T) (center T) (radius T) :=
    ft_sed_sub (isSED_center (fr_valid_ne hT)) (Finset.filter_subset _ _)
      (fun x hx hon => Finset.mem_filter.2 ⟨hx, hon⟩)
  have hsed' := hsed hS'
  rw [hE] at hsed'
  obtain ⟨hc, hr⟩ := isSED_unique hsed' (hsed hS)
  have hmap : Set.MapsTo g (intPts S : Set P) (intPts S' : Set P) := by
    intro x hx
    have hxS := (fc_int_mem hx).1
    have hgx : g x ∈ S' := horder.1.1 hxS
    refine Finset.mem_filter.2 ⟨hgx, fun hon => ?_⟩
    have he' : g x ∈ extPts S' := Finset.mem_filter.2 ⟨hgx, hon⟩
    rw [hE] at he'
    have hxe : x = g x := horder.1.2.1 hxS (fc_ext_mem he').1 (hfix _ he').symm
    exact (fc_int_mem hx).2 (hxe ▸ (fc_ext_mem he').2)
  have hsurj : Set.SurjOn g (intPts S : Set P) (intPts S' : Set P) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := horder.1.2.2 (fc_int_mem hy).1
    refine ⟨x, Finset.mem_filter.2 ⟨hx, fun hon => ?_⟩, hxy⟩
    have he : x ∈ extPts S := Finset.mem_filter.2 ⟨hx, hon⟩
    have he' : x ∈ extPts S' := hE.symm ▸ he
    have hxy' : x = y := (hfix x he).symm.trans hxy
    exact (fc_int_mem hy).2 (hxy' ▸ (fc_ext_mem he').2)
  have hbij : Set.BijOn g (intPts S : Set P) (intPts S' : Set P) :=
    ⟨hmap, fun x hx y hy h => horder.1.2.1 (fc_int_mem hx).1 (fc_int_mem hy).1 h, hsurj⟩
  let k : P → P := fun y => if hy : y ∈ intPts S' then Classical.choose (hsurj hy) else y
  have hk {y : P} (hy : y ∈ intPts S') : k y ∈ intPts S ∧ g (k y) = y := by
    simpa only [k, dite_eq_left hy, Finset.mem_coe] using Classical.choose_spec (hsurj hy)
  have hkg {x : P} (hx : x ∈ intPts S) : k (g x) = x :=
    hbij.2.1 (hk (hmap hx)).1 hx (hk (hmap hx)).2
  have hbij' : Set.BijOn k (intPts S' : Set P) (intPts S : Set P) :=
    ⟨fun _ hy => (hk hy).1,
      fun y hy z hz e => (hk hy).2.symm.trans ((congrArg g e).trans (hk hz).2),
      fun x hx => ⟨g x, hmap hx, hkg hx⟩⟩
  have hsector' : ∀ x ∈ intPts S', SameSector (center S') (extPts S') x (k x) := by
    intro x hx
    have h := hsector (k x) (hk hx).1
    rw [(hk hx).2] at h
    rw [hc, hE]
    exact fs_sector_symm h
  exact ⟨hc, hr, fun _ =>
    ⟨fs_transport_reloc hS hc hr hE hbij hsector,
      fs_transport_reloc hS' hc.symm hr.symm hE.symm hbij' hsector'⟩⟩

/-- Proposition 4.1.21 for any correspondence `g` onto points `F` of `SEC(S)`: while some internal
point is off its line, one such point reaches the point of its line on `SEC/3` with no other point
co-radial with the segment. -/
theorem fs_reach {S F : Finset P} (hS : IsValid S) (hR : IsReady S)
    (hF : ∀ x ∈ F, OnSEC S x) (g : P → P) (hg : IsFinishCorr S g F)
    (hoff : ∃ x ∈ intPts S, ¬ SameRay ℝ (x - center S) (g x - center S)) :
    ∃ x ∈ intPts S, ¬ SameRay ℝ (x - center S) (g x - center S) ∧
      ∀ y ∈ segment ℝ x (antiFoot S (g x)), ∀ z ∈ S, z ≠ x →
        ¬ SameRay ℝ (y - center S) (z - center S) := by
  apply frt_finish_reach hS _ hF g hg hoff
  intro x hx
  rcases fs_sector_count hS hR with h | h
  · simpa only [h x hx] using (show 1 ≤ (2 : ℕ) by decide)
  · simpa only [h x hx] using (le_refl (2 : ℕ))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
