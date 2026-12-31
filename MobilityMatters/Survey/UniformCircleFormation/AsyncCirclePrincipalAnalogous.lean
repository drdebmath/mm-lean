module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSecSymmetry

@[expose] public section

/-!
# Proposition 4.1.22, first part: the principal relocation is analogous

Source: [Flocchini2017Uniform] (arXiv version), §4.1, Proposition 4.1.22 and its proof, p. 31
(uses Prop. 4.1.9 p. 23 and Prop. 4.1.4). Subtask of #1100.

| Source | Lean name | Status |
| --- | --- | --- |
| Prop. 4.1.22 p. 31, principal relocation | `principal_analogous_of_ready` (any size), `tpa_principal_analogous` (n > 5) | PROVED (uses `tss_symm_of_mu`, `tss_principal_image` of `AsyncCircleSecSymmetry`, #1124, submitted) |

Proof route (differs from the paper's, which uses Prop. 4.1.9): with `A` the relocation given by
Ready (an analogy class of `S* = E(S) ∪ A`), each point `x` of `P` is matched with the point `a`
of `A` in the same main sector having the same number of points of its set before it and after
it in the sector (`tpa_match`; both sets hold as many points per sector as `I(S)`). For `x, y ∈ P`
with matches `a, a'`, Prop. 4.1.4 (`tss_symm_of_mu`) gives a symmetry `F` of `S*` with
`F a = a'`; it fixes the centre, the class `A`, `E(S)` and hence `P` (`tss_principal_image`). A
rotation keeps the before-counts and a reflection swaps them with the after-counts
(`tpa_nb_frame`), so `F x` is the point of `P` in the sector of `y` with the before-count of
`y`, that is `F x = y`, and `μ` is kept by `F` (`mu_frame`). Prop. 4.1.9 (one or two internal
points per occupied sector) is not needed; the hypothesis `5 < |S|` of the stub is unused.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- `z` is reached clockwise from `w` before any point of `E`. -/
def tpa_Bef (c : P) (E : Finset P) (w z : P) : Prop := ∀ e ∈ E, cw c w z < cw c w e

/-- The number of points of `X` before `z` in its main sector of `E`. -/
noncomputable def tpa_nb (c : P) (E X : Finset P) (z : P) : ℕ :=
  (X.filter fun w => w ≠ z ∧ tpa_Bef c E w z).card

/-- The number of points of `X` after `z` in its main sector of `E`. -/
noncomputable def tpa_na (c : P) (E X : Finset P) (z : P) : ℕ :=
  (X.filter fun w => w ≠ z ∧ tpa_Bef c E z w).card

/-- A point `z` of a relocation `R` of `S` (`IsRelocation S R`, via `hR`) is not an external point of `S`: `z` is `f w` for an internal point `w`, the relocation map puts `f w` in the same main sector of `extPts S` as `w` (`SameSector`), and a point in such a sector is not in `extPts S` (`fr_sameSector_ne`). -/
private theorem tpa_reloc_notE {S R : Finset P} (hR : IsRelocation S R) {z : P} (hz : z ∈ R) :
    z ∉ extPts S := by
  obtain ⟨f, hf, rfl⟩ := hR
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
  exact fr_sameSector_ne (hf.2 w hw).2

/-- If `S` is valid (`IsValid S`) and `R` is a relocation of `S`, then `R` satisfies the frame hypotheses `fr_Hyp` at `center S` and `radius S` with external points `extPts S`: the radius is positive, every external point is at that distance from the centre, `extPts S` is nonempty with at least two points, no point of `R` shares an argument with an external point, and points of `R` with the same argument are equal (proved from `fr_reloc_onSEC`, since every point of `R` lies on `SEC(S)`). -/
private theorem tpa_hyp {S R : Finset P} (hS : IsValid S) (hR : IsRelocation S R) :
    fr_Hyp (center S) (radius S) (extPts S) R :=
  ⟨ft_radius_pos hS, fun _ he => (fc_ext_mem he).2, fr_ext_ne (fr_valid_ne hS), fr_ext_two hS,
    fun _ hz => fr_gen_circ (fr_reloc_onSEC hR hz) (tpa_reloc_notE hR hz),
    fun _ hz _ hw h => fr_circ_eq (fr_reloc_onSEC hR hz) (fr_reloc_onSEC hR hw) h⟩

/-- For a valid `S` and a relocation `R`, the number `fr_k` of points of `R` in the main sector started by `a` equals the number `fr_k` of internal points `intPts S` in that sector: the relocation map is injective on `intPts S` and preserves the sector start (`fr_IsStart`) of each point. -/
private theorem tpa_k_eq {S R : Finset P} (hS : IsValid S) (hR : IsRelocation S R) (a : P) :
    fr_k (center S) (extPts S) R a = fr_k (center S) (extPts S) (intPts S) a := by
  obtain ⟨f, hf, rfl⟩ := hR
  unfold fr_k
  have h := Finset.card_image_of_injOn (f := f)
    (s := (intPts S).filter (fr_IsStart (center S) (extPts S) a))
    (hf.1.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
  rw [← h]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hs⟩
    exact ⟨z, ⟨hz, (fr_start_sector hS hf hz a).2 hs⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hs⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, (fr_start_sector hS hf hz a).1 hs⟩

/-- Under `fr_Hyp c ρ E X`, distinct points `u, v ∈ X` have positive clockwise angle `cw c u v`: the angle is nonnegative, and if it were zero then `u` and `v` would have the same argument, contradicting `H.inj` and `u ≠ v`. -/
private theorem tpa_cw_pos {c : P} {ρ : ℝ} {E X : Finset P} (H : fr_Hyp c ρ E X)
    {u v : P} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) : 0 < cw c u v := by
  rcases (fc_cw_mem c u v).1.lt_or_eq with h | h
  · exact h
  · exact absurd (H.inj u hu v hv (fc_cw_eq_zero h.symm)) huv

/-- Under `fr_Hyp c ρ E X`, with `u, v ∈ X` and `a ∈ E`, and assuming at least one of `u, v` starts the sector at `a` (`fr_IsStart c E a u ∨ fr_IsStart c E a v`), then `u ≠ v` and `u` is before `v` (`tpa_Bef c E u v`, i.e. `v` is reached clockwise from `u` before any point of `E`) hold exactly when both `u` and `v` start at `a` and `cw c a u < cw c a v`. -/
private theorem tpa_bef_iff {c : P} {ρ : ℝ} {E X : Finset P} (H : fr_Hyp c ρ E X)
    {u v a : P} (hu : u ∈ X) (hv : v ∈ X) (ha : a ∈ E)
    (hs : fr_IsStart c E a u ∨ fr_IsStart c E a v) :
    (u ≠ v ∧ tpa_Bef c E u v) ↔
      (fr_IsStart c E a u ∧ fr_IsStart c E a v ∧ cw c a u < cw c a v) := by
  constructor
  · rintro ⟨huv, hb⟩
    have hst : fr_IsStart c E a u ↔ fr_IsStart c E a v :=
      fr_sameSector_start H.onE H.two (H.gen u hu) (H.gen v hv) (Or.inl hb) a
    have hsu : fr_IsStart c E a u := hs.elim id hst.2
    refine ⟨hsu, hst.1 hsu, ?_⟩
    have h1 := hb a ha
    have h2 := fr_cw_anti (H.gen u hu a ha)
    have h3 := tpa_cw_pos H hu hv huv
    have h4 : cw c a v = cw c a u + cw c u v := fr_cw_add (by linarith)
    linarith
  · rintro ⟨-, hsv, hlt⟩
    refine ⟨fun h => by subst h; exact lt_irrefl _ hlt, ?_⟩
    exact fr_sameSector_of H.onE ha (H.two a ha) (H.gen u hu a ha) hlt.le
      ((fr_isStart_iff H.onE ha (H.two a ha) v).1 hsv)

/-- Under `fr_Hyp c ρ E X`, if `z ∈ X`, `a ∈ E`, and `z` starts the sector at `a` (`fr_IsStart c E a z`), then the number `tpa_nb c E X z` of points of `X` before `z` in its sector, plus one, is the rank `fr_rk c E X a z` of `z` among the points of `X` in the sector started by `a`. -/
private theorem tpa_nb_rk {c : P} {ρ : ℝ} {E X : Finset P} (H : fr_Hyp c ρ E X) {a z : P}
    (hz : z ∈ X) (ha : a ∈ E) (hza : fr_IsStart c E a z) :
    tpa_nb c E X z + 1 = fr_rk c E X a z := by
  unfold tpa_nb fr_rk
  congr 1
  congr 1
  ext w
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hw, h⟩
    obtain ⟨h1, -, h3⟩ := (tpa_bef_iff H hw hz ha (Or.inr hza)).1 h
    exact ⟨hw, h1, h3⟩
  · rintro ⟨hw, h1, h3⟩
    exact ⟨hw, (tpa_bef_iff H hw hz ha (Or.inr hza)).2 ⟨h1, hza, h3⟩⟩

/-- Under `fr_Hyp c ρ E X`, if `z ∈ X`, `a ∈ E`, and `z` starts the sector at `a` (`fr_IsStart c E a z`), then the number `tpa_na c E X z` of points of `X` after `z` in its sector, plus the rank `fr_rk c E X a z`, equals the sector count `fr_k c E X a`: the points starting at `a` split into those before `z`, `z` itself, and those after `z`. -/
private theorem tpa_na_rk {c : P} {ρ : ℝ} {E X : Finset P} (H : fr_Hyp c ρ E X) {a z : P}
    (hz : z ∈ X) (ha : a ∈ E) (hza : fr_IsStart c E a z) :
    tpa_na c E X z + fr_rk c E X a z = fr_k c E X a := by
  have h1 : tpa_na c E X z =
      (X.filter fun w => fr_IsStart c E a w ∧ cw c a z < cw c a w).card := by
    unfold tpa_na
    congr 1
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, hwz, hb⟩
      obtain ⟨-, h2, h3⟩ := (tpa_bef_iff H hz hw ha (Or.inl hza)).1 ⟨Ne.symm hwz, hb⟩
      exact ⟨hw, h2, h3⟩
    · rintro ⟨hw, h2, h3⟩
      obtain ⟨h4, h5⟩ := (tpa_bef_iff H hz hw ha (Or.inl hza)).2 ⟨hza, h2, h3⟩
      exact ⟨hw, Ne.symm h4, h5⟩
  have h2 : fr_rk c E X a z =
      (X.filter fun w => fr_IsStart c E a w ∧ cw c a w < cw c a z).card + 1 := by
    unfold fr_rk; rfl
  have h3 : fr_k c E X a = (X.filter (fr_IsStart c E a)).card := by
    unfold fr_k; rfl
  have key : X.filter (fr_IsStart c E a) =
      (X.filter fun w => fr_IsStart c E a w ∧ cw c a w < cw c a z) ∪
        insert z (X.filter fun w => fr_IsStart c E a w ∧ cw c a z < cw c a w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨hw, hs⟩
      rcases lt_trichotomy (cw c a w) (cw c a z) with h | h | h
      · exact Or.inl ⟨hw, hs, h⟩
      · exact Or.inr (Or.inl (H.inj w hw z hz (fr_cw_right h)))
      · exact Or.inr (Or.inr ⟨hw, hs, h⟩)
    · rintro (⟨hw, hs, -⟩ | rfl | ⟨hw, hs, -⟩)
      · exact ⟨hw, hs⟩
      · exact ⟨hz, hza⟩
      · exact ⟨hw, hs⟩
  have hdisj : Disjoint (X.filter fun w => fr_IsStart c E a w ∧ cw c a w < cw c a z)
      (insert z (X.filter fun w => fr_IsStart c E a w ∧ cw c a z < cw c a w)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hlt := (Finset.mem_filter.1 hw1).2.2
    rcases Finset.mem_insert.1 hw2 with rfl | hw2
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (Finset.mem_filter.1 hw2).2.2
  have hnot : z ∉ X.filter fun w => fr_IsStart c E a w ∧ cw c a z < cw c a w := fun h =>
    lt_irrefl _ (Finset.mem_filter.1 h).2.2
  rw [h1, h2, h3, key, Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hnot]
  omega

/-- For a valid `S` and two relocations `A` and `Q` of `S`, every `x ∈ Q` has a match in `A`: some `e ∈ extPts S` starts both `x` (`fr_IsStart (center S) (extPts S) e x`) and a point `a ∈ A`, and `a` and `x` have the same number of points before them (`tpa_nb`) and after them (`tpa_na`) in their sector. The match exists because both relocations have the same sector count `fr_k` at `e`, so the rank of `x` occurs in `A`. -/
private theorem tpa_match {S A Q : Finset P} (hS : IsValid S) (hA : IsRelocation S A)
    (hQ : IsRelocation S Q) {x : P} (hx : x ∈ Q) :
    ∃ e a, fr_IsStart (center S) (extPts S) e x ∧ a ∈ A ∧
      fr_IsStart (center S) (extPts S) e a ∧
      tpa_nb (center S) (extPts S) A a = tpa_nb (center S) (extPts S) Q x ∧
      tpa_na (center S) (extPts S) A a = tpa_na (center S) (extPts S) Q x := by
  have HA := tpa_hyp hS hA
  have HQ := tpa_hyp hS hQ
  have hex := fr_st_spec (c := center S) HQ.ne x
  generalize fr_st (center S) (extPts S) x = e at hex
  have heE : e ∈ extPts S := hex.1
  obtain ⟨hr1, hr2⟩ := fr_rk_bounds hx hex
  have hk : fr_k (center S) (extPts S) Q e = fr_k (center S) (extPts S) A e := by
    rw [tpa_k_eq hS hQ, tpa_k_eq hS hA]
  obtain ⟨a, ha, hea, hra⟩ := fr_rk_surj (a := e) HA hr1 (by omega)
  refine ⟨e, a, hex, ha, hea, ?_, ?_⟩
  · have h1 := tpa_nb_rk HA ha heE hea
    have h2 := tpa_nb_rk HQ hx heE hex
    omega
  · have h1 := tpa_na_rk HA ha heE hea
    have h2 := tpa_na_rk HQ hx heE hex
    omega

/-- If every point of `E` is at distance `ρ` from `c`, `E` has at least two points (each `E.erase a` is nonempty), `u` and `v` are not on the ray of `e` (`argAt c e ≠ argAt c u` and `≠ argAt c v`), and both start the sector at `e` (`fr_IsStart c E e u` and `fr_IsStart c E e v`), then `u` and `v` lie in the same main sector of `E` around `c` (`SameSector c E u v`): one of the two clockwise orders puts the other before every point of `E`. -/
private theorem tpa_same {c : P} {ρ : ℝ} {E : Finset P} (hE : ∀ e ∈ E, dist e c = ρ)
    (h2 : ∀ a ∈ E, (E.erase a).Nonempty) {e u v : P}
    (hu : argAt c e ≠ argAt c u) (hv : argAt c e ≠ argAt c v)
    (hsu : fr_IsStart c E e u) (hsv : fr_IsStart c E e v) : SameSector c E u v := by
  have he := hsu.1
  rcases le_total (cw c e u) (cw c e v) with h | h
  · exact Or.inl (fr_sameSector_of hE he (h2 e he) hu h
      ((fr_isStart_iff hE he (h2 e he) v).1 hsv))
  · exact Or.inr (fr_sameSector_of hE he (h2 e he) hv h
      ((fr_isStart_iff hE he (h2 e he) u).1 hsu))

/-- A frame `F` fixing the centre (`F.toLocal c = c`) and preserving `E` as a set (`E.image F.toLocal = E`), with every `e ∈ E` different from `c` and `w, z` different from `c`, preserves or reverses the before relation: `tpa_Bef c E (F.toLocal w) (F.toLocal z)` holds exactly when `tpa_Bef c E w z` holds if `0 < F.R.det` (orientation-preserving), and exactly when `tpa_Bef c E z w` holds otherwise. -/
private theorem tpa_bef_frame (F : Frame) {c : P} {E : Finset P} (hc : F.toLocal c = c)
    (hE : E.image F.toLocal = E) (hEc : ∀ e ∈ E, e ≠ c) {w z : P} (hw : w ≠ c) (hz : z ≠ c) :
    tpa_Bef c E (F.toLocal w) (F.toLocal z) ↔
      if 0 < F.R.det then tpa_Bef c E w z else tpa_Bef c E z w := by
  have key : tpa_Bef c E (F.toLocal w) (F.toLocal z) ↔ ∀ e ∈ E,
      cw (F.toLocal c) (F.toLocal w) (F.toLocal z) <
        cw (F.toLocal c) (F.toLocal w) (F.toLocal e) := by
    rw [hc]
    constructor
    · intro h e he
      exact h _ (by rw [← hE]; exact Finset.mem_image_of_mem _ he)
    · intro h e' he'
      rw [← hE] at he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
      exact h e he
  rw [key]
  by_cases hd : 0 < F.R.det
  · rw [ite_eq_left hd]
    constructor
    · intro h e he
      have := h e he
      rwa [frame_cw F c w z hw hz, frame_cw F c w e hw (hEc e he), ite_eq_left hd, ite_eq_left hd] at this
    · intro h e he
      rw [frame_cw F c w z hw hz, frame_cw F c w e hw (hEc e he), ite_eq_left hd, ite_eq_left hd]
      exact h e he
  · rw [ite_eq_right hd]
    constructor
    · intro h e he
      have := h e he
      rw [frame_cw F c w z hw hz, frame_cw F c w e hw (hEc e he), ite_eq_right hd, ite_eq_right hd] at this
      exact (fc_lt_iff c z w e).2 this
    · intro h e he
      rw [frame_cw F c w z hw hz, frame_cw F c w e hw (hEc e he), ite_eq_right hd, ite_eq_right hd]
      exact (fc_lt_iff c z w e).1 (h e he)

/-- If `F.toLocal` preserves `X` as a set (`X.image F.toLocal = X`), then filtering `X` by `y ≠ F.toLocal z` and a predicate `R` gives the same cardinality as filtering by `w ≠ z` and the pulled-back predicate `Q`, provided `R (F.toLocal w) ↔ Q w` for all `w ∈ X`: the image of the second filter under the injective map `F.toLocal` is the first filter. -/
private theorem tpa_card_frame (F : Frame) {X : Finset P} (hX : X.image F.toLocal = X) (z : P)
    (R Q : P → Prop) (hQ : ∀ w ∈ X, (R (F.toLocal w) ↔ Q w)) :
    (X.filter fun y => y ≠ F.toLocal z ∧ R y).card = (X.filter fun w => w ≠ z ∧ Q w).card := by
  rw [← Finset.card_image_of_injective (X.filter fun w => w ≠ z ∧ Q w) (frame_injective F)]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hy, hyz, hb⟩
    rw [← hX] at hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨w, ⟨hw, fun h => hyz (by rw [h]), (hQ w hw).1 hb⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hwz, hq⟩, rfl⟩
    refine ⟨?_, fun h => hwz (frame_injective F h), (hQ w hw).2 hq⟩
    rw [← hX]
    exact Finset.mem_image_of_mem _ hw

/-- A frame `F` fixing the centre and preserving `E` and `X` as sets, with no point of `E` or `X` equal to `c`, transports the before-count: for `z ∈ X`, `tpa_nb c E X (F.toLocal z)` equals `tpa_nb c E X z` when `0 < F.R.det` (orientation-preserving) and `tpa_na c E X z` otherwise, since a reflection swaps before and after. -/
private theorem tpa_nb_frame (F : Frame) {c : P} {E X : Finset P} (hc : F.toLocal c = c)
    (hE : E.image F.toLocal = E) (hEc : ∀ e ∈ E, e ≠ c) (hX : X.image F.toLocal = X)
    (hXc : ∀ x ∈ X, x ≠ c) {z : P} (hz : z ∈ X) :
    tpa_nb c E X (F.toLocal z) = if 0 < F.R.det then tpa_nb c E X z else tpa_na c E X z := by
  unfold tpa_nb tpa_na
  by_cases hd : 0 < F.R.det
  · rw [ite_eq_left hd]
    exact tpa_card_frame F hX z _ _ fun w hw => by
      rw [tpa_bef_frame F hc hE hEc (hXc w hw) (hXc z hz), ite_eq_left hd]
  · rw [ite_eq_right hd]
    exact tpa_card_frame F hX z _ _ fun w hw => by
      rw [tpa_bef_frame F hc hE hEc (hXc w hw) (hXc z hz), ite_eq_right hd]

private theorem tpa_image_eq (F : Frame) {X : Finset P} (h : ∀ z ∈ X, F.toLocal z ∈ X) :
    X.image F.toLocal = X :=
  Finset.eq_of_subset_of_card_le
    (fun w hw => by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw; exact h z hz)
    (Finset.card_image_of_injective _ (frame_injective F)).ge

/-- Prop. 4.1.22, first part: the points of the principal relocation `P` are analogous in
`E(S) ∪ P`. The proof uses no bound on the number of robots. -/
theorem principal_analogous_of_ready {S : Finset P} (hS : IsValid S)
    (hR : IsReady S) :
    ∀ x ∈ principalReloc S, ∀ y ∈ principalReloc S,
      mu (extPts S ∪ principalReloc S) x = mu (extPts S ∪ principalReloc S) y := by
  intro x hx y hy
  have hP := (std_principalReloc_spec hS).1
  obtain ⟨A, hA, x0, -, hAcl⟩ := hR.2
  have hSne : S.Nonempty := fr_valid_ne hS
  have hr := ft_radius_pos hS
  have HA := tpa_hyp hS hA
  have HP := tpa_hyp hS hP
  obtain ⟨e, a, hex, ha, hea, hnb, hna⟩ := tpa_match hS hA hP hx
  obtain ⟨e', a', hey, ha', hea', hnb', -⟩ := tpa_match hS hA hP hy
  obtain ⟨hV, hsec⟩ := std_relocation_valid hS hA
  have hAsub : A ⊆ extPts S ∪ A := Finset.subset_union_right
  have hmuA : ∀ z ∈ A, mu (extPts S ∪ A) z = mu (extPts S ∪ A) x0 := by
    intro z hz
    rw [hAcl] at hz
    exact (Finset.mem_filter.1 hz).2
  obtain ⟨F, hF, hFa⟩ := tss_symm_of_mu hV hsec (hAsub ha) (hAsub ha')
    (by rw [hmuA a ha, hmuA a' ha'])
  have hTne : (extPts S ∪ A).Nonempty := ⟨a, hAsub ha⟩
  have hTnc : ¬ IsCoRadial (extPts S ∪ A) := fc_noCoRad_onSEC hsec
  have hcen : center (extPts S ∪ A) = center S := by
    refine (fr_center_radius hSne Finset.subset_union_left fun t ht => ?_).1
    rcases Finset.mem_union.1 ht with h | h
    · exact (fc_ext_mem h).2
    · exact fr_reloc_onSEC hA h
  have hFc : F.toLocal (center S) = center S := by
    have := center_frame F hTne
    rw [hF, hcen] at this
    exact this.symm
  have hAF : A.image F.toLocal = A := tpa_image_eq F fun z hz => by
    have hzT : F.toLocal z ∈ extPts S ∪ A := by
      rw [← hF]; exact Finset.mem_image_of_mem _ (hAsub hz)
    have hmu := mu_frame F hTne hTnc (hAsub hz)
    rw [hF] at hmu
    rw [hAcl]
    exact Finset.mem_filter.2 ⟨hzT, by rw [hmu, hmuA z hz]⟩
  have hEF : (extPts S).image F.toLocal = extPts S := tpa_image_eq F fun z hz => by
    have hzT : F.toLocal z ∈ extPts S ∪ A := by
      rw [← hF]; exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hz)
    rcases Finset.mem_union.1 hzT with h | h
    · exact h
    · exfalso
      rw [← hAF] at h
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.1 h
      exact tpa_reloc_notE hA hw (by rw [frame_injective F hwz]; exact hz)
  have hPF : (principalReloc S).image F.toLocal = principalReloc S :=
    tss_principal_image hS F hEF hA (by rw [hAF]; exact hA)
  have hEc : ∀ z ∈ extPts S, z ≠ center S := fun z hz => fc_sec_ne hr (fc_ext_mem hz).2
  have hAc : ∀ z ∈ A, z ≠ center S := fun z hz => fc_sec_ne hr (fr_reloc_onSEC hA hz)
  have hPc : ∀ z ∈ principalReloc S, z ≠ center S := fun z hz =>
    fc_sec_ne hr (fr_reloc_onSEC hP hz)
  have hnbP := tpa_nb_frame F hFc hEF hEc hPF hPc hx
  have hnbA := tpa_nb_frame F hFc hEF hEc hAF hAc ha
  rw [hFa] at hnbA
  have hcount : tpa_nb (center S) (extPts S) (principalReloc S) (F.toLocal x) =
      tpa_nb (center S) (extPts S) (principalReloc S) y := by
    rw [hnbP, ← hnb', hnbA]
    by_cases hd : 0 < F.R.det
    · rw [ite_eq_left hd, ite_eq_left hd]; exact hnb.symm
    · rw [ite_eq_right hd, ite_eq_right hd]; exact hna.symm
  have hFxP : F.toLocal x ∈ principalReloc S := by
    rw [← hPF]; exact Finset.mem_image_of_mem _ hx
  have hss := tpa_same HP.onE HP.two (HP.gen x hx e hex.1) (HA.gen a ha e hex.1) hex hea
  have hss' : SameSector (center S) (extPts S) (F.toLocal x) a' := by
    have := (sameSector_frame F (center S) (extPts S) x a (hPc x hx) (hAc a ha) hEc).2 hss
    rwa [hFc, hEF, hFa] at this
  have hstart : fr_IsStart (center S) (extPts S) e' (F.toLocal x) :=
    (fr_sameSector_start HP.onE HP.two (HP.gen _ hFxP) (HA.gen a' ha') hss' e').2 hea'
  have hFxy : F.toLocal x = y := by
    apply fr_rk_inj HP hFxP hy hstart hey
    have h1 := tpa_nb_rk HP hFxP hey.1 hstart
    have h2 := tpa_nb_rk HP hy hey.1 hey
    omega
  have hTP : (extPts S ∪ principalReloc S).image F.toLocal = extPts S ∪ principalReloc S := by
    rw [Finset.image_union, hEF, hPF]
  have hT2 : ∀ t ∈ extPts S ∪ principalReloc S, OnSEC S t := fun t ht => by
    rcases Finset.mem_union.1 ht with h | h
    · exact (fc_ext_mem h).2
    · exact fr_reloc_onSEC hP h
  have hmu := mu_frame F ⟨x, Finset.mem_union_right _ hx⟩ (fc_noCoRad_onSEC hT2)
    (Finset.mem_union_right _ hx)
  rw [hTP, hFxy] at hmu
  exact hmu.symm

/-- Prop. 4.1.22, first part, for `n > 5` (instance of `principal_analogous_of_ready`). -/
theorem tpa_principal_analogous {S : Finset P} (hn : 5 < S.card) (hS : IsValid S)
    (hR : IsReady S) :
    ∀ x ∈ principalReloc S, ∀ y ∈ principalReloc S,
      mu (extPts S ∪ principalReloc S) x = mu (extPts S ∪ principalReloc S) y := by
  exact (fun _ => principal_analogous_of_ready hS hR) hn

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
