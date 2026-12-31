module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousEntry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseMoveAllStart

@[expose] public section

/-!
# Uniform circle formation in ASYNC: one class move of Move All to SEC

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.9 pp. 64-65, pp. 35-36. Subtask of #1268.

| Source | Lean name | Status |
| --- | --- | --- |
| p. 35, `selectC` holds an internal point whenever there is one | `masStep_select_int` | PROVED |
| Lemma 5.3.9, one class move of Move All to SEC | `moveAll_step_geometry` | PROVED |

Proof notes. `cautious_job_cases` gives that `S` is not Central, Half-disk or Co-radial and has no
point inside `SED/3`. Every point of `S` moves along its own ray by a positive factor (the class to
its foot, the rest stays), so `S'` keeps distinct rays, is not Co-radial or Half-disk, and keeps
`SED` (`ft_sed_super`: `E(S) ⊆ S'` since a point on `SEC` is its own foot). If `I(S')` is empty,
`S'` is Waiting and Valid. Otherwise the footprint set has one analogy class (the first disjunct of
`hgap` empties `I(S')`), so a Valid Waiting `S'` has no walkers (`walker_foot`, `walker_none` on
`F(S') = F(S)`); a Ready `S'` with every internal point on its finish line is Waiting
(`ready_finished_waiting`); so the algorithm runs Move All to SEC on `S'`, and `selectC S'` holds an
internal point (`masStep_select_int`).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- If positive multiples `a • u` and `b • v` (with `0 < a`, `0 < b`) lie on the same ray, then `u` and `v` lie on the same ray. -/
private theorem masStepSameRay {u v : P} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : SameRay ℝ (a • u) (b • v)) : SameRay ℝ u v := by
  rcases h with hu | hv | ⟨r, s, hr, hs, he⟩
  · exact Or.inl ((smul_eq_zero.mp hu).resolve_left ha.ne')
  · exact Or.inr (Or.inl ((smul_eq_zero.mp hv).resolve_left hb.ne'))
  · exact Or.inr (Or.inr ⟨r * a, s * b, mul_pos hr ha, mul_pos hs hb,
      by simpa only [smul_smul] using he⟩)

/-- If `g` moves every point of `S` along its own ray from `center S` by a positive factor and `S` is not Co-radial, then `g` is injective on `S`. -/
private theorem masStepRayInj {S : Finset P} {g : P → P}
    (hray : ∀ x ∈ S, ∃ a : ℝ, 0 < a ∧ g x - center S = a • (x - center S))
    (hco : ¬ IsCoRadial S) : Set.InjOn g (S : Set P) := by
  intro x hx y hy he
  by_contra hxy
  obtain ⟨a, ha, hax⟩ := hray x hx
  obtain ⟨b, hb, hby⟩ := hray y hy
  apply hco
  refine ⟨x, hx, y, hy, hxy, Or.inr (Or.inr ⟨a, b, ha, hb, ?_⟩)⟩
  rw [← hax, ← hby, he]

/-- If `T = S.image g` has the same center as `S` and `g` moves each point of `S` radially by a positive factor, then `T` is neither Co-radial nor Half-disk whenever `S` is neither. -/
private theorem masStepRadialImage {S T : Finset P} {g : P → P}
    (hc : center T = center S) (himg : S.image g = T)
    (hray : ∀ x ∈ S, ∃ a : ℝ, 0 < a ∧ g x - center S = a • (x - center S))
    (hco : ¬ IsCoRadial S) (hh : ¬ IsHalfDisk S) :
    ¬ IsCoRadial T ∧ ¬ IsHalfDisk T := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, huv, hs⟩
    rw [← himg] at hu hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, ha, hax⟩ := hray x hx
    obtain ⟨b, hb, hby⟩ := hray y hy
    change SameRay ℝ (g x - center T) (g y - center T) at hs
    rw [hc, hax, hby] at hs
    exact hco ⟨x, hx, y, hy, fun hxy => huv (congrArg g hxy), masStepSameRay ha hb hs⟩
  · rintro ⟨v, hv, hside⟩
    apply hh
    refine ⟨v, hv, fun x hx => ?_⟩
    obtain ⟨a, ha, hax⟩ := hray x hx
    have hhx := hside (g x) (himg ▸ Finset.mem_image_of_mem g hx)
    rw [hc, hax, ft_cross_smul] at hhx
    exact nonpos_of_mul_nonpos_right hhx ha

open Classical in
/-- If some analogy class of `T` satisfies `Q` and every class satisfying `Q` has a point off `SEC`, then the class chosen by `pickClass T Q` contains an internal point of `T`. -/
private theorem masStep_pick {T : Finset P} {Q : Finset P → Prop}
    (hQ : ∀ C, Q C → ∃ y ∈ C, ¬ OnSEC T y) (hex : ∃ x ∈ T, Q (analogyClass T x)) :
    (intPts T ∩ pickClass T Q).Nonempty := by
  obtain ⟨x0, hx0, hq0⟩ := hex
  have hne : (T.filter fun x => Q (analogyClass T x)).Nonempty :=
    ⟨x0, Finset.mem_filter.2 ⟨hx0, hq0⟩⟩
  unfold pickClass
  rw [dite_eq_left hne]
  obtain ⟨x1, hx1, hm⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hne.image (mu T)))
  obtain ⟨y, hy, hyo⟩ := hQ _ (Finset.mem_filter.1 hx1).2
  obtain ⟨hyI, hym⟩ := Finset.mem_filter.1 hy
  exact ⟨y, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hyI, hyo⟩,
    Finset.mem_filter.2 ⟨hyI, hym.trans hm⟩⟩⟩

open Classical in
/-- The class of Move All to SEC holds an internal point whenever the set has one (p. 35). -/
theorem masStep_select_int {T : Finset P} (hint : (intPts T).Nonempty) :
    (intPts T ∩ selectC T).Nonempty := by
  have hext : ∀ (cls : P → Finset P), (∀ e, cls e ⊆ T) → ∀ C, extClass cls T = some C →
      (intPts T ∩ C).Nonempty := by
    intro cls hcls C hC
    obtain ⟨⟨e, -, he⟩, -, y, hy, hyo⟩ := cj_extClass_spec hC
    have hyT : y ∈ T := hcls e (he ▸ hy)
    exact ⟨y, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hyT, hyo⟩, hy⟩⟩
  unfold selectC
  rcases hb : (if IsBiangular T then extClass (strongClass T) T else none) with _ | C
  · rcases hd : (if IsDoubleBiangular T then extClass (analogyClass T) T else none) with _ | D
    · dsimp only
      obtain ⟨x0, hx0⟩ := hint
      obtain ⟨hx0I, hx0o⟩ := Finset.mem_filter.1 hx0
      have hT : (T.filter fun z => ∃ y ∈ analogyClass T z, ¬ OnSEC T y).Nonempty :=
        ⟨x0, Finset.mem_filter.2 ⟨hx0I, x0, Finset.mem_filter.2 ⟨hx0I, rfl⟩, hx0o⟩⟩
      obtain ⟨z0, hz0, hmin⟩ := Finset.exists_min_image _ (fun z => (analogyClass T z).card) hT
      obtain ⟨hz0I, hz0y⟩ := Finset.mem_filter.1 hz0
      exact masStep_pick (Q := fun C => (∃ y ∈ C, ¬ OnSEC T y) ∧
          ∀ z ∈ T, (∃ y ∈ analogyClass T z, ¬ OnSEC T y) → C.card ≤ (analogyClass T z).card)
        (fun C hC => hC.1)
        ⟨z0, hz0I, hz0y, fun z hz hzy => hmin z (Finset.mem_filter.2 ⟨hz, hzy⟩)⟩
    · dsimp only
      split_ifs at hd
      exact hext (analogyClass T) (fun e => Finset.filter_subset _ _) D hd
  · dsimp only
    split_ifs at hb
    exact hext (strongClass T) (fun e => Finset.filter_subset _ _) C hb

/-- One completed class move of Move All to SEC (Lemma 5.3.9): the class `selectC S` moved
radially to `SEC` keeps `SED` and the footprint set, adds its internal robots to `E` at their
feet, and the new configuration is Regular, Pre-regular, Valid and Waiting with every robot on
`SEC`, Valid and Ready with an internal robot off its finish line, or again on Move All to SEC
with an internal robot to move (the footprint set still having one analogy class). -/
theorem moveAll_step_geometry {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) {S : Finset P} (hcard : S.card = n)
    (hjob : cautiousJob W Fs S = some (true, selectC S))
    (hgap : intPts S ⊆ selectC S ∨ numClasses (footSet S) = 1) :
    let S' := (S \ selectC S) ∪ (selectC S).image (foot S)
    S'.card = n ∧ center S' = center S ∧ radius S' = radius S ∧ footSet S' = footSet S ∧
      ¬ IsCentral S' ∧
      extPts S' = extPts S ∪ (intPts S ∩ selectC S).image (foot S) ∧
      intPts S' = intPts S \ selectC S ∧
      (IsRegular S' ∨ IsPreRegular S' ∨
        (IsValid S' ∧ IsWaiting S' ∧ ∀ x ∈ S', OnSEC S' x) ∨
        (IsValid S' ∧ IsReady S' ∧ ∃ x ∈ intPts S', ¬ OnFinishLine Fs S' x) ∨
        (cautiousJob W Fs S' = some (true, selectC S') ∧ (intPts S' ∩ selectC S').Nonempty ∧
          numClasses (footSet S') = 1)) := by
  classical
  intro S'
  obtain ⟨-, -, hNC, hNH, hNCo, hno, -⟩ := cautious_job_cases hn hR hcard hjob
  have hSn : S.Nonempty := Finset.card_pos.1 (by omega)
  have hr : 0 < radius S := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
    exact radius_pos hx hy hxy
  have hne : ∀ x ∈ S, x ≠ center S := fun x hx h => hNC (by
    show center S ∈ S
    rw [← h]; exact hx)
  have hfoot_ext : ∀ x, OnSEC S x → foot S x = x := by
    intro x hx
    have h1 : dist x (center S) = radius S := hx
    unfold foot
    rw [h1, div_self hr.ne', one_smul]; abel
  have hfoot_on : ∀ x ∈ S, OnSEC S (foot S x) := fun x hx => ft_foot_onSEC hr.le (hne x hx)
  have hmemS' : ∀ y, y ∈ S' ↔ (y ∈ S ∧ y ∉ selectC S) ∨ ∃ x ∈ selectC S, foot S x = y := by
    intro y
    simp only [S', Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  let g : P → P := fun x => if x ∈ selectC S then foot S x else x
  have hS' : S' = S.image g := by
    ext y
    rw [hmemS', Finset.mem_image]
    constructor
    · rintro (⟨hy, hyC⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨y, hy, by simp only [g, ite_eq_right hyC]⟩
      · exact ⟨x, selectC_subset S hx, by simp only [g, ite_eq_left hx]⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases hxC : x ∈ selectC S
      · simp only [g, ite_eq_left hxC]; exact Or.inr ⟨x, hxC, rfl⟩
      · simp only [g, ite_eq_right hxC]; exact Or.inl ⟨hx, hxC⟩
  have hray : ∀ x ∈ S, ∃ a : ℝ, 0 < a ∧ g x - center S = a • (x - center S) := by
    intro x hx
    by_cases hxC : x ∈ selectC S
    · refine ⟨radius S / dist x (center S), div_pos hr (dist_pos.2 (hne x hx)), ?_⟩
      simp only [g, ite_eq_left hxC]
      exact ft_foot_sub (S := S) x
    · exact ⟨1, one_pos, by simp only [g, ite_eq_right hxC, one_smul]⟩
  have hS'n : S'.Nonempty := by
    obtain ⟨x, hx⟩ := hSn
    exact ⟨g x, hS' ▸ Finset.mem_image_of_mem g hx⟩
  have hE : extPts S ⊆ S' := by
    intro e he
    obtain ⟨heS, heo⟩ := fc_ext_mem he
    rw [hmemS']
    by_cases heC : e ∈ selectC S
    · exact Or.inr ⟨e, heC, hfoot_ext e heo⟩
    · exact Or.inl ⟨heS, heC⟩
  have hT : ∀ t ∈ S', dist t (center S) ≤ radius S := by
    intro t ht
    rcases (hmemS' t).1 ht with ⟨htS, -⟩ | ⟨x, hxC, rfl⟩
    · exact (isSED_center hSn).1 t htS
    · exact (hfoot_on x (selectC_subset S hxC)).le
  have hcr := isSED_unique (isSED_center hS'n) (ft_sed_super hSn hE hT)
  have hinj := masStepRayInj hray hNCo
  obtain ⟨hco', hhd'⟩ := masStepRadialImage hcr.1 hS'.symm hray hNCo hNH
  have hcardS' : S'.card = n := by
    rw [hS', Finset.card_image_of_injOn hinj, hcard]
  have hNC' : ¬ IsCentral S' := by
    intro h
    change center S' ∈ S' at h
    rw [hcr.1, hS'] at h
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.1 h
    obtain ⟨a, ha, hax⟩ := hray x hx
    rw [hgx, sub_self] at hax
    exact hne x hx (sub_eq_zero.1 ((smul_eq_zero.1 hax.symm).resolve_left ha.ne'))
  have honS' : ∀ y, OnSEC S' y ↔ OnSEC S y := by
    intro y
    unfold OnSEC
    rw [hcr.1, hcr.2]
  have hfootS' : foot S' = foot S := by
    funext y
    unfold foot
    rw [hcr.1, hcr.2]
  have hfs : footSet S' = footSet S := by
    unfold footSet
    rw [hfootS', hS', Finset.image_image]
    apply Finset.image_congr
    intro x hx
    by_cases hxC : x ∈ selectC S
    · simp only [Function.comp, g, ite_eq_left hxC]
      exact hfoot_ext _ (hfoot_on x hx)
    · simp only [Function.comp, g, ite_eq_right hxC]
  have hext : extPts S' = extPts S ∪ (intPts S ∩ selectC S).image (foot S) := by
    ext y
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨hyS', hon⟩ := fc_ext_mem hy
      have hon' := (honS' y).1 hon
      rcases (hmemS' y).1 hyS' with ⟨hyS, -⟩ | ⟨x, hxC, rfl⟩
      · exact Or.inl (Finset.mem_filter.2 ⟨hyS, hon'⟩)
      · have hxS := selectC_subset S hxC
        by_cases hxo : OnSEC S x
        · left
          rw [hfoot_ext x hxo]
          exact Finset.mem_filter.2 ⟨hxS, hxo⟩
        · exact Or.inr ⟨x, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hxS, hxo⟩, hxC⟩, rfl⟩
    · rintro (hy | ⟨x, hx, rfl⟩)
      · obtain ⟨hyS, hyo⟩ := fc_ext_mem hy
        refine Finset.mem_filter.2 ⟨(hmemS' y).2 ?_, (honS' y).2 hyo⟩
        by_cases hyC : y ∈ selectC S
        · exact Or.inr ⟨y, hyC, hfoot_ext y hyo⟩
        · exact Or.inl ⟨hyS, hyC⟩
      · obtain ⟨hxI, hxC⟩ := Finset.mem_inter.1 hx
        have hxS := (fc_int_mem hxI).1
        exact Finset.mem_filter.2 ⟨(hmemS' _).2 (Or.inr ⟨x, hxC, rfl⟩),
          (honS' _).2 (hfoot_on x hxS)⟩
  have hint' : intPts S' = intPts S \ selectC S := by
    ext y
    rw [Finset.mem_sdiff]
    constructor
    · intro hy
      obtain ⟨hyS', hno'⟩ := fc_int_mem hy
      rcases (hmemS' y).1 hyS' with ⟨hyS, hyC⟩ | ⟨x, hxC, rfl⟩
      · exact ⟨Finset.mem_filter.2 ⟨hyS, fun h => hno' ((honS' y).2 h)⟩, hyC⟩
      · exact absurd ((honS' _).2 (hfoot_on x (selectC_subset S hxC))) hno'
    · rintro ⟨hy, hyC⟩
      obtain ⟨hyS, hyo⟩ := fc_int_mem hy
      exact Finset.mem_filter.2 ⟨(hmemS' y).2 (Or.inl ⟨hyS, hyC⟩), fun h => hyo ((honS' y).1 h)⟩
  have hno' : ∀ x ∈ S', ¬ InInt3 S' x := by
    intro x hx h
    unfold InInt3 at h
    rw [hcr.1, hcr.2] at h
    rcases (hmemS' x).1 hx with ⟨hxS, -⟩ | ⟨y, hyC, rfl⟩
    · exact hno x hxS h
    · have h1 : dist (foot S y) (center S) = radius S := hfoot_on y (selectC_subset S hyC)
      rw [h1] at h
      linarith
  refine ⟨hcardS', hcr.1, hcr.2, hfs, hNC', hext, hint', ?_⟩
  by_cases hreg : IsRegular S'
  · exact Or.inl hreg
  by_cases hpre : IsPreRegular S'
  · exact Or.inr (Or.inl hpre)
  have h5 : 5 ≤ S'.card := by rw [hcardS']; exact hn
  rcases Finset.eq_empty_or_nonempty (intPts S') with he | hne'
  · have hall : ∀ x ∈ S', OnSEC S' x := fun x hx => by
      by_contra h
      have hxi : x ∈ intPts S' := Finset.mem_filter.2 ⟨hx, h⟩
      rw [he] at hxi
      simp at hxi
    have hW : IsWaiting S' := ⟨hno', fun x hx => by rw [he] at hx; simp at hx⟩
    exact Or.inr (Or.inr (Or.inl ⟨⟨h5, hco', hhd', Or.inr hW⟩, hW, hall⟩))
  · have hnum : numClasses (footSet S) = 1 := by
      rcases hgap with h | h
      · exfalso
        obtain ⟨y, hy⟩ := hne'
        rw [hint', Finset.mem_sdiff] at hy
        exact hy.2 (h hy.1)
      · exact h
    have hcF : (footSet S').card = n := by
      rw [hfs]
      unfold footSet
      rw [Finset.card_image_of_injOn (masStepRayInj (g := foot S) (fun x hx =>
        ⟨radius S / dist x (center S), div_pos hr (dist_pos.2 (hne x hx)),
          ft_foot_sub (S := S) x⟩) hNCo), hcard]
    have hWe : IsValid S' → IsWaiting S' → W S' = ∅ := by
      intro hV hWt
      have hFV := std_footSet_valid hV
      have hrF : 0 < radius (footSet S') := ft_radius_pos hFV.1
      have hFW : IsWaiting (footSet S') := ft_waiting hrF hFV.2 ⟨rfl, rfl⟩
      have hnumF : numClasses (footSet S') = 1 := by rw [hfs]; exact hnum
      rw [hR.walker_foot S' hcardS' hV hWt, hR.walker_none _ hcF hFV.1 hFW hnumF]
      simp
    have hn3 : ¬ ∃ x ∈ S', InInt3 S' x := fun ⟨x, hx, h⟩ => hno' x hx h
    have hsubW : IsValid S' → IsWaiting S' → ¬ intPts S' ⊆ W S' := by
      intro hV hWt hs
      rw [hWe hV hWt] at hs
      obtain ⟨y, hy⟩ := hne'
      have := hs hy
      simp at this
    have hjob' : cautiousJob W Fs S' = some (true, selectC S') ∨
        (IsValid S' ∧ IsReady S' ∧ ∃ x ∈ intPts S', ¬ OnFinishLine Fs S' x) := by
      unfold cautiousJob
      dsimp only
      rw [ite_eq_right hreg, ite_eq_right hpre, ite_eq_right hNC', ite_eq_right hhd', ite_eq_right hco']
      by_cases hVR : IsValid S' ∧ IsReady S'
      · rw [ite_eq_left hVR, ite_eq_right hn3]
        by_cases hoff : ∃ x ∈ intPts S', ¬ OnFinishLine Fs S' x
        · exact Or.inr ⟨hVR.1, hVR.2, hoff⟩
        · rw [ite_eq_right hoff]
          have hWt := ready_finished_waiting hR hcardS' hVR.1 hVR.2 hno'
            (fun x hx => by by_contra h; exact hoff ⟨x, hx, h⟩)
          rw [ite_eq_right (hsubW hVR.1 hWt), ite_eq_right hn3]
          exact Or.inl rfl
      · rw [ite_eq_right hVR]
        by_cases hVW : IsValid S' ∧ IsWaiting S'
        · rw [ite_eq_left hVW, ite_eq_right (hsubW hVW.1 hVW.2), ite_eq_right hn3]
          exact Or.inl rfl
        · rw [ite_eq_right hVW, ite_eq_right hn3]
          exact Or.inl rfl
    rcases hjob' with hj | h4
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hj, masStep_select_int hne',
        by rw [hfs]; exact hnum⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
