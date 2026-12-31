module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacSortedIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfCard
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacEndData
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacQuarters
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarReflect
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacCircleAngles
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolyAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridMul
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankFirst
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinDepthLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinRank

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedGeom

@[expose] public section

/-!
# Target maps of Valid and Ready sets: existence and transport under in-sector moves

Source: [Flocchini2017Uniform] (arXiv version), §4.1 pp. 25-26 (point-target correspondence) and the proof of Lemma 5.3.10 p. 65. Subtask of #1079 (parent #1059).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 pp. 25-26, existence of the correspondence (Ready sets) | `tre_exists_targetMap` | PROVED |
| proof of Lemma 5.3.10 p. 65, in-sector moves | `tre_targetMap_transport` | PROVED |

Proofs. `T = E(S) ∪ P` (`P` the principal relocation) is Valid and on `SEC` with the disk of `S`
(`std_relocation_valid`, `ft_center_radius`). The correspondence `σ : S → T` matches clockwise
ranks from an external point `e0` (`acc_iso`); it fixes `E(S)` because a point and its relocation
lie in the same open sector, so they lie on the same side of every external point as seen from
`e0` (`tre_sec_rank`). Axis cases: the all-on-`SEC` existence for `T` (`lct_axis_exists_target`;
`primeSet T = T`) gives `τ'`, composed with `σ`. No-axis case: `pool2 S T` is a nonempty set of
heaviest concordance classes of `T`, a chosen class `C` exists, and the order isomorphism onto the
regular `n`-gon through a point of `C` fixes all of `C` (`tre_noaxis`, the argument of
`acc_exists_target`). Transport: `SED(S') = SED(S)` (`ft_sed_sub`, `isSED_unique`); same sector is
an equivalence (`lte_sameSector_trans`), so `S` and `S'` have the same relocations, principal relocation,
prime set and `pool2`; `σ ∘ g⁻¹` and `τ ∘ g⁻¹` work.

Provenance. The supporting lemmas of `acc_exists_target` and `lct_axis_exists_target` are imported
through `AsyncCircleLockedGeom` (hub task 6423), which re-exports the public frame, rank residue,
symmetry-shift, orbit and `lac_cut` lemmas and states the `lte_*` lemmas once (hub task 6473; the
suffixed copies and the `lac_*` block were removed here). `lca_occupied_target`,
`lct_axis_exists_target` and `lte_sameSector_trans` are stated once in `AsyncCircleLockedGeom` (hub
task 6477).
New lemmas carry the prefix `tre`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane


/-! ## New helpers (`tre_*`): sectors, the correspondence `σ`, the no-axis target -/

/-- Sector data of `x, y` seen from the external point `e0`. -/
def treR (c e0 : P) (E : Finset P) (x y : P) : Prop :=
  ∀ e ∈ E, cw c e0 e ≠ cw c e0 x ∧ cw c e0 e ≠ cw c e0 y ∧
    (cw c e0 e < cw c e0 x ↔ cw c e0 e < cw c e0 y)

private theorem treR_symm {c e0 : P} {E : Finset P} {x y : P} (h : treR c e0 E x y) :
    treR c e0 E y x := fun e he =>
  ⟨(h e he).2.1, (h e he).1, (h e he).2.2.symm⟩

private theorem tre_sec_one {c e0 : P} {E : Finset P} (he0 : e0 ∈ E) {x y : P}
    (h : ∀ e ∈ E, cw c x y < cw c x e) : treR c e0 E x y := by
  have h0 : argAt c e0 ≠ argAt c x := by
    intro heq
    have h1 := h e0 he0
    rw [fr_cw_zero heq.symm] at h1
    linarith [(fc_cw_mem c x y).1]
  have hanti := fr_cw_anti h0
  have hab : cw c e0 x ≤ cw c e0 y := by
    by_contra hlt
    push_neg at hlt
    have h1 := (fr_cw_split c e0 x y).2 hlt
    have h2 := h e0 he0
    linarith [(fc_cw_mem c e0 y).1]
  have hxy := (fr_cw_split c e0 x y).1 hab
  intro e he
  have hd : cw c e0 e ≠ cw c e0 x := by
    intro hd
    have h1 := h e he
    rw [fr_cw_zero (fr_cw_right hd).symm] at h1
    linarith [(fc_cw_mem c x y).1]
  refine ⟨hd, ?_⟩
  rcases lt_or_ge (cw c e0 e) (cw c e0 x) with h1 | h1
  · exact ⟨by intro h2; linarith, ⟨fun _ => by linarith, fun _ => h1⟩⟩
  · have h2 := (fr_cw_split c e0 x e).1 h1
    have h3 := h e he
    rw [h2, hxy] at h3
    exact ⟨by intro h4; linarith, ⟨fun h4 => absurd h4 (not_lt.2 h1), fun h4 => by linarith⟩⟩

private theorem tre_sec_back {c e0 : P} {E : Finset P} {x y : P} (h : treR c e0 E x y)
    (hab : cw c e0 x ≤ cw c e0 y) : ∀ e ∈ E, cw c x y < cw c x e := by
  have hxy := (fr_cw_split c e0 x y).1 hab
  intro e he
  obtain ⟨-, hdb, hiff⟩ := h e he
  rw [hxy]
  rcases lt_or_ge (cw c e0 e) (cw c e0 x) with h1 | h1
  · rw [(fr_cw_split c e0 x e).2 h1]
    linarith [(fc_cw_mem c e0 y).2, (fc_cw_mem c e0 e).1]
  · rw [(fr_cw_split c e0 x e).1 h1]
    have h2 : ¬ cw c e0 e < cw c e0 y := fun h3 => not_lt.2 h1 (hiff.2 h3)
    have h3 : cw c e0 y < cw c e0 e := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hdb)
    linarith

private theorem tre_sec_iff {c e0 : P} {E : Finset P} (he0 : e0 ∈ E) {x y : P} :
    SameSector c E x y ↔ treR c e0 E x y := by
  unfold SameSector
  constructor
  · rintro (h | h)
    · exact tre_sec_one he0 h
    · exact treR_symm (tre_sec_one he0 h)
  · intro h
    rcases le_total (cw c e0 x) (cw c e0 y) with hab | hab
    · exact Or.inl (tre_sec_back h hab)
    · exact Or.inr (tre_sec_back (treR_symm h) hab)

private theorem tre_sec_symm {c : P} {E : Finset P} {x y : P} (h : SameSector c E x y) :
    SameSector c E y x := Or.symm h

private theorem tre_sec_rank {c e0 : P} {E : Finset P} (he0 : e0 ∈ E) {x y e : P} (he : e ∈ E)
    (h : SameSector c E x y) : cw c e0 x < cw c e0 e ↔ cw c e0 y < cw c e0 e := by
  rw [tre_sec_iff he0] at h
  obtain ⟨h1, h2, h3⟩ := h e he
  constructor
  · intro hx
    rcases lt_or_gt_of_ne h2 with h4 | h4
    · exact absurd (h3.2 h4) (not_lt.2 hx.le)
    · exact h4
  · intro hy
    rcases lt_or_gt_of_ne h1 with h4 | h4
    · exact absurd (h3.1 h4) (not_lt.2 hy.le)
    · exact h4

/-- The correspondence `σ : S → E(S) ∪ P` fixing `E(S)`: rank-matching from an external point. -/
private theorem tre_sigma {S : Finset P} (hS : IsValid S) :
    ∃ σ, IsOrderIso S (extPts S ∪ principalReloc S) σ ∧ (∀ x ∈ extPts S, σ x = x) ∧
      (extPts S ∪ principalReloc S).card = S.card := by
  have hSn : S.Nonempty := ft_valid_nonempty hS
  obtain ⟨f, hf, hRf⟩ := (std_principalReloc_spec hS).1
  obtain ⟨T, hT⟩ : ∃ T, T = extPts S ∪ principalReloc S := ⟨_, rfl⟩
  rw [← hT]
  have hon : ∀ t ∈ T, OnSEC S t := by rw [hT, hRf]; exact fc_union_onSEC hf
  have hcr := ft_center_radius hSn (by rw [hT]; exact Finset.subset_union_left) hon
  have hCS : ¬ IsCoRadial S := hS.2.1
  have hCT : ¬ IsCoRadial T := fc_noCoRad_onSEC hon
  have hdisj : Disjoint (extPts S) ((intPts S).image f) := by
    rw [Finset.disjoint_left]
    intro e he hf'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hf'
    exact fr_sameSector_ne (hf.2 x hx).2 he
  have hSsplit : extPts S ∪ intPts S = S := Finset.filter_union_filter_not_eq (OnSEC S) S
  have hdisjS : Disjoint (extPts S) (intPts S) := Finset.disjoint_filter_filter_not _ _ _
  have hcard : T.card = S.card := by
    rw [hT, hRf, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf.1,
      ← Finset.card_union_of_disjoint hdisjS, hSsplit]
  obtain ⟨e0, he0⟩ := fr_ext_ne hSn
  have he0S : e0 ∈ S := (fc_ext_mem he0).1
  have he0T : e0 ∈ T := by rw [hT]; exact Finset.mem_union_left _ he0
  refine ⟨_, acc_iso hCS hCT hcard he0S he0T, ?_, hcard⟩
  intro e he
  have heT : e ∈ T := by rw [hT]; exact Finset.mem_union_left _ he
  apply acc_seq_rank_eq hCT he0T heT
  rw [hcr.1]
  have hfc : ((intPts S).filter fun x => cw (center S) e0 (f x) < cw (center S) e0 e) =
      (intPts S).filter fun x => cw (center S) e0 x < cw (center S) e0 e :=
    Finset.filter_congr fun x hx => (tre_sec_rank he0 he (hf.2 x hx).2).symm
  have hS2 : (S.filter fun w => cw (center S) e0 w < cw (center S) e0 e) =
      (extPts S).filter (fun w => cw (center S) e0 w < cw (center S) e0 e) ∪
        (intPts S).filter (fun w => cw (center S) e0 w < cw (center S) e0 e) := by
    rw [← Finset.filter_union, hSsplit]
  rw [hS2, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjS), hT, hRf,
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Finset.filter_image, hfc,
    Finset.card_image_of_injOn (hf.1.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]

private theorem tre_heavy_ne {T : Finset P} (hT : T.Nonempty) (wt : Finset P → ℕ) :
    (heaviestClasses T wt).Nonempty := by
  obtain ⟨D, hD, hmax⟩ :=
    Finset.exists_max_image (T.image (concordanceClass T)) wt (hT.image _)
  refine ⟨D, ?_⟩
  unfold heaviestClasses
  exact Finset.mem_filter.2 ⟨hD, hmax⟩

private theorem tre_pool2_sub (S T : Finset P) :
    pool2 S T ⊆ heaviestClasses T fun C => (C ∩ extPts S).card := by
  unfold pool2
  dsimp only
  split_ifs
  · exact Finset.filter_subset _ _
  · exact subset_rfl

private theorem tre_pool2_ne (S : Finset P) {T : Finset P} (hT : T.Nonempty) :
    (pool2 S T).Nonempty := by
  unfold pool2
  dsimp only
  split_ifs with h
  · exact h
  · exact tre_heavy_ne hT _

private theorem tre_class_of_heavy {T C : Finset P} {wt : Finset P → ℕ}
    (h : C ∈ heaviestClasses T wt) : ∃ w ∈ T, C = concordanceClass T w := by
  unfold heaviestClasses at h
  obtain ⟨h1, -⟩ := Finset.mem_filter.1 h
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h1
  exact ⟨w, hw, rfl⟩

private theorem tre_chosen {S : Finset P} (hS : ∀ x ∈ S, OnSEC S x) {wt : Finset P → ℕ}
    {pool : Finset (Finset P)} (hsub : pool ⊆ heaviestClasses S wt) (hne : pool.Nonempty) :
    ∃ C, ChosenClass S pool C := by
  have hC := fc_noCoRad_onSEC hS
  obtain ⟨C0, hC0⟩ := hne
  obtain ⟨w, hw, hC0w⟩ := tre_class_of_heavy (hsub hC0)
  have hwU : w ∈ pool.biUnion id := by
    refine Finset.mem_biUnion.2 ⟨C0, hC0, ?_⟩
    show w ∈ C0
    rw [hC0w]
    exact Finset.mem_filter.2 ⟨hw, (acc_concordant_iff hC w hw hw).2 rfl⟩
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image _ (mu S) ⟨w, hwU⟩
  obtain ⟨C, hC, hx0C⟩ := Finset.mem_biUnion.1 hx0
  exact ⟨C, hC, x0, hx0C, fun D hD y hy => hmin y (Finset.mem_biUnion.2 ⟨D, hD, hy⟩)⟩

/-- A Valid set on its SEC: for any pool of heaviest concordance classes, the chosen class is
fixed by an order isomorphism onto a regular `n`-gon (adapted from `acc_exists_target`). -/
private theorem tre_noaxis {S : Finset P} (hv : IsValid S) (hS : ∀ x ∈ S, OnSEC S x)
    {wt : Finset P → ℕ} {pool : Finset (Finset P)} (hsub : pool ⊆ heaviestClasses S wt)
    (hne : pool.Nonempty) :
    ∃ (C : Finset P) (φ : ℝ) (τ' : P → P), ChosenClass S pool C ∧
      IsOrderIso S ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)) τ' ∧
      ∀ z ∈ C, τ' z = z := by
  have hr := ft_radius_pos hv
  have hn5 : 5 ≤ S.card := hv.1
  have hn0 : 0 < S.card := by omega
  have hnR : (0 : ℝ) < S.card := by exact_mod_cast hn0
  have hC : ¬ IsCoRadial S := fc_noCoRad_onSEC hS
  obtain ⟨C, hCh⟩ := tre_chosen hS hsub hne
  obtain ⟨x0, hx0C, -⟩ := hCh.2
  obtain ⟨w, hwS, hCw⟩ := tre_class_of_heavy (hsub hCh.1)
  have hx0S : x0 ∈ S := by
    have h := hx0C
    rw [hCw] at h
    exact (Finset.mem_filter.1 h).1
  have hcon : ∀ z ∈ C, z ∈ S ∧ ∃ k : ℕ, cw (center S) x0 z = 2 * k * Real.pi / S.card ∧
      (S.filter fun y => cw (center S) x0 y ≤ cw (center S) x0 z).card = k + 1 := by
    intro z hz
    have hz' := hz
    have hx0' := hx0C
    rw [hCw] at hz' hx0'
    obtain ⟨hzS, hwz⟩ := Finset.mem_filter.1 hz'
    obtain ⟨-, hwx⟩ := Finset.mem_filter.1 hx0'
    refine ⟨hzS, acc_of_res hC x0 hx0S hzS ?_⟩
    rw [← (acc_concordant_iff hC x0 hwS hx0S).1 hwx, (acc_concordant_iff hC x0 hwS hzS).1 hwz]
  have harg : argAt (center S)
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card 0) =
      argAt (center S) x0 := by
    unfold polyVertex
    rw [acc_arg_polar _ hr]
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [toIocMod_eq_self]
    constructor
    · exact Complex.neg_pi_lt_arg _
    · have := Complex.arg_le_pi
        (⟨(x0 - center S).ofLp 0, (x0 - center S).ofLp 1⟩ : ℂ)
      unfold argAt
      linarith
  have hV0 : polyVertex (center S) (radius S) (argAt (center S) x0) S.card 0 = x0 := by
    apply mlg_eq_of_cw (c := center S) (p := x0)
    · rw [acc_poly_norm _ hr.le, ← dist_eq_norm]
      exact (hS x0 hx0S).symm
    · unfold cw
      rw [harg]
  have hx0T : x0 ∈ (Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card) := by
    have h := Finset.mem_image_of_mem
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card) (Finset.mem_range.2 hn0)
    rw [hV0] at h
    exact h
  have hcT := (acc_poly_center (center S) hr (argAt (center S) x0) (by omega : 2 ≤ S.card)).1
  have hcardT := acc_poly_card (center S) hr (argAt (center S) x0) hn0
  have hCT := acc_poly_noCoRad (center S) hr (argAt (center S) x0) (by omega : 2 ≤ S.card)
  have hiso := acc_iso hC hCT hcardT hx0S hx0T
  have hfix : ∀ z ∈ C, cwSeq ((Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card)) x0
      ((S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card) = z := by
    intro z hz
    obtain ⟨hzS, k, hk1, hk2⟩ := hcon z hz
    have hk : k < S.card := by
      have h := (fc_cw_mem (center S) x0 z).2
      rw [hk1, div_lt_iff₀ hnR] at h
      have h3 : (k : ℝ) < S.card := by nlinarith [Real.pi_pos]
      exact_mod_cast h3
    have hrank : (S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card = k := by
      rw [acc_le_card hC hzS] at hk2
      omega
    rw [hrank]
    have hw := acc_poly_w (center S) hr (argAt (center S) x0) hn0 0 hk
    rw [hV0] at hw
    have hWz : polyVertex (center S) (radius S) (argAt (center S) x0) S.card
        ((0 + S.card - k) % S.card) = z := by
      apply mlg_eq_of_cw (c := center S) (p := x0)
      · rw [acc_poly_norm _ hr.le, ← dist_eq_norm]
        exact (hS z hzS).symm
      · rw [hw, hk1]
    have hWT : polyVertex (center S) (radius S) (argAt (center S) x0) S.card
        ((0 + S.card - k) % S.card) ∈ (Finset.range S.card).image
          (polyVertex (center S) (radius S) (argAt (center S) x0) S.card) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hn0))
    have hlt := acc_poly_card_lt (center S) hr (argAt (center S) x0) hn0 0 hk.le
    rw [hV0] at hlt
    rw [← hWz]
    apply acc_seq_rank_eq hCT hx0T hWT
    rw [hcT, hw]
    exact hlt
  exact ⟨C, argAt (center S) x0, _, hCh, hiso, hfix⟩

/-- Every Valid and Ready set (`n > 5`) has a point-target correspondence (§4.1 pp. 25-26). -/
theorem tre_exists_targetMap {S : Finset P} (hn : 5 < S.card) (hS : IsValid S) (hR : IsReady S) :
    ∃ τ, IsTargetMap S τ := by
  have hSn : S.Nonempty := ft_valid_nonempty hS
  obtain ⟨σ, hσ, hσE, hcard⟩ := tre_sigma hS
  obtain ⟨f, hf, hRf⟩ := (std_principalReloc_spec hS).1
  have hTv := std_relocation_valid hS (std_principalReloc_spec hS).1
  obtain ⟨T, hT⟩ : ∃ T, T = extPts S ∪ principalReloc S := ⟨_, rfl⟩
  rw [← hT] at hσ hcard hTv
  obtain ⟨hTv, hTsec⟩ := hTv
  have hP : primeSet S = T := by unfold primeSet; rw [if_pos hR, hT]
  have hon : ∀ t ∈ T, OnSEC S t := by rw [hT, hRf]; exact fc_union_onSEC hf
  have hcr := ft_center_radius hSn (by rw [hT]; exact Finset.subset_union_left) hon
  have hTn : T.Nonempty := (fr_ext_ne hSn).mono (by rw [hT]; exact Finset.subset_union_left)
  by_cases ha : HasAxis T
  · obtain ⟨τT, hτT⟩ := lct_axis_exists_target hTv hTsec ha
    unfold IsTargetMap at hτT
    obtain ⟨σT, φ, τ', hτT⟩ := hτT
    dsimp only at hτT
    rw [acc_primeSet (ft_radius_pos hTv) hTsec, hcr.1, hcr.2, hcard] at hτT
    obtain ⟨-, -, hτ', -, hcase⟩ := hτT
    refine ⟨fun x => τ' (σ x), σ, φ, τ', ?_⟩
    dsimp only
    rw [hP]
    refine ⟨hσ, hσE, hτ', fun x _ => rfl, ?_⟩
    rcases hcase with h | h | h | h
    · exact absurd ha h.1
    · exact absurd ha h.1
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨C, φ, τ', hCh, hτ', hfix⟩ :=
      tre_noaxis hTv hTsec (tre_pool2_sub S T) (tre_pool2_ne S hTn)
    rw [hcr.1, hcr.2, hcard] at hτ'
    refine ⟨fun x => τ' (σ x), σ, φ, τ', ?_⟩
    dsimp only
    rw [hP]
    exact ⟨hσ, hσE, hτ', fun x _ => rfl,
      Or.inr (Or.inl ⟨ha, hR, C, hCh, fun x hx => hfix x (Finset.mem_inter.1 hx).1⟩)⟩

/-- A point-target correspondence of `S` transports to `S'` when the internal points move within
their occupied sectors, keeping their clockwise order and the external points. -/
theorem tre_targetMap_transport {S S' : Finset P} (hn : 5 < S.card) (hcard : S'.card = S.card)
    (hS : IsValid S) (hR : IsReady S) (hS' : IsValid S') (hR' : IsReady S')
    (hE : extPts S' = extPts S) {g : P → P} (hg : IsOrderIso S S' g)
    (hgE : ∀ x ∈ extPts S, g x = x)
    (hgs : ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x))
    {τ : P → P} (hτ : IsTargetMap S τ) :
    ∃ τ₂, IsTargetMap S' τ₂ ∧ ∀ x ∈ S, τ₂ (g x) = τ x := by
  have hSn : S.Nonempty := ft_valid_nonempty hS
  have hSn' : S'.Nonempty := ft_valid_nonempty hS'
  have hc : center S' = center S ∧ radius S' = radius S := by
    have h1 := ft_sed_sub (isSED_center hSn) (Finset.filter_subset (OnSEC S) S)
      (fun x hx hd => Finset.mem_filter.2 ⟨hx, hd⟩)
    have h2 := ft_sed_sub (isSED_center hSn') (Finset.filter_subset (OnSEC S') S')
      (fun x hx hd => Finset.mem_filter.2 ⟨hx, hd⟩)
    change IsSED (extPts S') _ _ at h2
    change IsSED (extPts S) _ _ at h1
    rw [hE] at h2
    exact isSED_unique h2 h1
  have hon : ∀ x, OnSEC S' x ↔ OnSEC S x := fun x => by unfold OnSEC; rw [hc.1, hc.2]
  obtain ⟨gi, hgiS, hgig⟩ : ∃ gi : P → P, (∀ y ∈ S', gi y ∈ S ∧ g (gi y) = y) ∧
      ∀ x ∈ S, gi (g x) = x :=
    ⟨Function.invFunOn g S, fun y hy =>
      ⟨Function.invFunOn_mem (hg.1.surjOn hy), Function.invFunOn_eq (hg.1.surjOn hy)⟩,
      fun x hx => hg.1.injOn.leftInvOn_invFunOn hx⟩
  have hgS : ∀ x ∈ S, g x ∈ S' := fun x hx => hg.1.mapsTo hx
  have hint : ∀ x ∈ intPts S, g x ∈ intPts S' := by
    intro x hx
    obtain ⟨hxS, hxn⟩ := fc_int_mem hx
    refine Finset.mem_filter.2 ⟨hgS x hxS, fun hon' => hxn ?_⟩
    have hm : g x ∈ extPts S := by rw [← hE]; exact Finset.mem_filter.2 ⟨hgS x hxS, hon'⟩
    have hgx : g x = x := hg.1.injOn (fc_ext_mem hm).1 hxS (hgE (g x) hm)
    have h3 := (fc_ext_mem hm).2
    rwa [hgx] at h3
  have hint' : ∀ y ∈ intPts S', gi y ∈ intPts S := by
    intro y hy
    obtain ⟨hyS', hyn⟩ := fc_int_mem hy
    obtain ⟨h1, h2⟩ := hgiS y hyS'
    refine Finset.mem_filter.2 ⟨h1, fun hon' => hyn ?_⟩
    have hm : gi y ∈ extPts S := Finset.mem_filter.2 ⟨h1, hon'⟩
    have h3 := hgE _ hm
    rw [h2] at h3
    rw [h3]
    exact (hon _).2 hon'
  have hrel : ∀ R, IsRelocation S' R ↔ IsRelocation S R := by
    intro R
    constructor
    · rintro ⟨f, ⟨hfi, hfm⟩, rfl⟩
      refine ⟨fun x => f (g x), ⟨?_, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        exact hg.1.injOn (fc_int_mem hx).1 (fc_int_mem hy).1 (hfi (hint x hx) (hint y hy) hxy)
      · intro x hx
        obtain ⟨h1, h2⟩ := hfm (g x) (hint x hx)
        rw [hc.1, hE] at h2
        exact ⟨(hon _).1 h1, lte_sameSector_trans (hgs x hx) h2⟩
      · ext y
        constructor
        · intro hy
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨-, h2⟩ := hgiS y' (fc_int_mem hy').1
          exact Finset.mem_image.2 ⟨gi y', hint' y' hy', show f (g (gi y')) = f y' by rw [h2]⟩
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          exact Finset.mem_image.2 ⟨g x, hint x hx, rfl⟩
    · rintro ⟨f, ⟨hfi, hfm⟩, rfl⟩
      refine ⟨fun y => f (gi y), ⟨?_, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        have hx' := hgiS x (fc_int_mem hx).1
        have hy' := hgiS y (fc_int_mem hy).1
        have h3 : gi x = gi y := hfi (hint' x hx) (hint' y hy) hxy
        rw [← hx'.2, ← hy'.2, h3]
      · intro y hy
        obtain ⟨h1, h2⟩ := hfm (gi y) (hint' y hy)
        have h3 := hgs (gi y) (hint' y hy)
        rw [(hgiS y (fc_int_mem hy).1).2] at h3
        rw [hc.1, hE]
        exact ⟨(hon _).2 h1, lte_sameSector_trans (tre_sec_symm h3) h2⟩
      · ext z
        constructor
        · intro hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
          exact Finset.mem_image.2 ⟨g x, hint x hx,
            show f (gi (g x)) = f x by rw [hgig x (fc_int_mem hx).1]⟩
        · intro hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
          exact Finset.mem_image.2 ⟨gi y, hint' y hy, rfl⟩
  have hspec := std_principalReloc_spec hS
  have hPS' : IsPrincipalRelocation S' (principalReloc S) :=
    ⟨(hrel _).2 hspec.1, by rw [hE]; exact hspec.2⟩
  have hprinc : principalReloc S' = principalReloc S :=
    fr_principalReloc_unique hS' (std_principalReloc_spec hS') hPS'
  have hprime : primeSet S' = primeSet S := by
    unfold primeSet
    rw [if_pos hR', if_pos hR, hE, hprinc]
  have hpool : ∀ T, pool2 S' T = pool2 S T := by
    intro T
    unfold pool2
    simp only [hE, hrel]
  have hgiso : IsOrderIso S' S gi := by
    refine ⟨⟨fun y hy => (hgiS y hy).1, fun y hy y' hy' h => ?_,
      fun x hx => ⟨g x, hgS x hx, hgig x hx⟩⟩, ?_⟩
    · rw [← (hgiS y hy).2, ← (hgiS y' hy').2, h]
    · intro y hy
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ S, g x = y := ⟨gi y, (hgiS y hy).1, (hgiS y hy).2⟩
      rw [← hg.2 x hx, hgig _ (fc_next_mem hx), hgig x hx]
  unfold IsTargetMap at hτ
  obtain ⟨σ, φ, τ', hτ⟩ := hτ
  dsimp only at hτ
  obtain ⟨hσ, hσE, hτ', hτσ, hcase⟩ := hτ
  refine ⟨fun y => τ (gi y), ⟨fun y => σ (gi y), φ, τ', ?_⟩,
    fun x hx => show τ (gi (g x)) = τ x by rw [hgig x hx]⟩
  dsimp only
  rw [hprime, hc.1, hc.2, hcard, hpool, hE]
  refine ⟨mlg_iso_comp hgiso hσ, fun x hx => ?_, hτ', fun y hy => hτσ _ (hgiS y hy).1, ?_⟩
  · have h2 := hgig x (fc_ext_mem hx).1
    rw [hgE x hx] at h2
    rw [h2]
    exact hσE x hx
  · rcases hcase with h | h | h | h
    · exact absurd hR h.2.1
    · exact Or.inr (Or.inl ⟨h.1, hR', h.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
