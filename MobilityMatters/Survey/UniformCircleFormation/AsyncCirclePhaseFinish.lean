module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseStart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinishRun
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupCoradialSedOfExt

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the internal robots reach their finish lines

Source: [Flocchini2017Uniform] (arXiv version), §5.3 Lemma 5.3.10 p. 66 and the second paragraph
of the proof of Lemma 5.3.13 p. 70. Subtask of #964 (part C of #751, shared with #731).

`finishCfg Fs S` is `S` with its internal robots moved onto their finish lines on `SEC/3`.

| Source | Lean name | Status |
| --- | --- | --- |
| proof of Lemma 5.3.13, second paragraph (p. 70), with `walker_foot` | `link_footSet` | PROVED |
| the points on `SEC` fix `SED` (used with Observation 4.1.1) | `sed_of_ext` | PROVED |
| Lemma 5.3.10 (pp. 65-66) | `finish_phase` | PROVED assuming collision freedom (`hI`, part A #962), via `finish_phase_run` (#993) and Theorem 5.2.5 (#992), both proved |

`link_footSet` needs no Pre-regular argument: a Ready configuration has internal points
(`WellOccupied` asks for an analogy class made of relocated internal points), and the internal
points of a `LinkAt` configuration are its walkers, whose footprints are walkers of the footprint
set by `RulesOk.walker_foot`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- `S` with its internal robots moved onto their finish lines, on `SEC/3`. -/
noncomputable def finishCfg (Fs : FinishRule) (S : Finset P) : Finset P :=
  extPts S ∪ ((intPts S).image (Fs S)).image (antiFoot S)

/-- The points of `S` on `SEC(S)` fix the smallest enclosing disk: a set inside `SED(S)` that
contains them has the same smallest enclosing disk. Thin application of
`dupCoradial_sed_of_ext` (Shared/DupCoradialSedOfExt). -/
theorem sed_of_ext {S T : Finset P} (hS : S.Nonempty) (hT : T.Nonempty)
    (hcov : ∀ x ∈ T, dist x (center S) ≤ radius S) (hE : extPts S ⊆ T) :
    center T = center S ∧ radius T = radius S := dupCoradial_sed_of_ext hS hT hcov hE

/-- The footprint `foot` depends on `S` only through `center S` and `radius S`: if `A` and `B` have the same centre and the same radius, then `foot A` and `foot B` are the same function. -/
private theorem foot_congr {A B : Finset P} (hc : center A = center B) (hr : radius A = radius B) :
    foot A = foot B := by
  funext y; simp only [foot, hc, hr]

/-- The anti-footprint `antiFoot` depends on `S` only through `center S` and `radius S`: if `A` and `B` have the same centre and the same radius, then `antiFoot A` and `antiFoot B` are the same function. -/
private theorem antiFoot_congr {A B : Finset P} (hc : center A = center B) (hr : radius A = radius B) :
    antiFoot A = antiFoot B := by
  funext y; simp only [antiFoot, hc, hr]

/-- A point `x` already on `SEC S`, i.e. with `dist x (center S) = radius S`, is its own footprint: the scaling factor `radius S / dist x (center S)` is `1`, provided `radius S ≠ 0`. -/
private theorem foot_self {S : Finset P} {x : P} (hr : 0 < radius S) (h : OnSEC S x) : foot S x = x := by
  have h' : dist x (center S) = radius S := h
  unfold foot
  rw [h', div_self hr.ne', one_smul, add_sub_cancel]

/-- The footprint `foot S x` lies on `SEC S`: its distance from `center S` is `radius S`. This uses `0 < dist x (center S)` to divide by that distance and `0 ≤ radius S` for the scaling factor. -/
private theorem dist_foot {S : Finset P} {x : P} (hr : 0 ≤ radius S) (hx : 0 < dist x (center S)) :
    dist (foot S x) (center S) = radius S := by
  unfold foot
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr dist_nonneg), ← dist_eq_norm, div_mul_cancel₀ _ hx.ne']

/-- The anti-footprint `antiFoot S x` lies on `SEC/3 S`: its distance from `center S` is `radius S / 3`. This uses `0 < dist x (center S)` to divide by that distance and `0 ≤ radius S` for the scaling factor. -/
theorem dist_antiFoot {S : Finset P} {x : P} (hr : 0 ≤ radius S) (hx : 0 < dist x (center S)) :
    dist (antiFoot S x) (center S) = radius S / 3 := by
  unfold antiFoot
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (div_nonneg hr (by norm_num)) dist_nonneg), ← dist_eq_norm,
    div_mul_cancel₀ _ hx.ne']

/-- `antiFoot S` inverts `foot S` on `SEC/3 S`: if `dist x (center S) = radius S / 3`, then `foot S x` is on `SEC S` and `antiFoot S (foot S x)` returns `x`. Requires `0 < radius S` so the two scaling factors cancel. -/
private theorem antiFoot_foot {S : Finset P} {x : P} (hr : 0 < radius S)
    (hx : dist x (center S) = radius S / 3) : antiFoot S (foot S x) = x := by
  have hx0 : 0 < dist x (center S) := by rw [hx]; positivity
  have hf := dist_foot (S := S) hr.le hx0
  unfold antiFoot
  rw [hf]
  unfold foot
  rw [add_sub_cancel_left, smul_smul, hx]
  have : radius S / 3 / radius S * (radius S / (radius S / 3)) = 1 := by
    field_simp
  rw [this, one_smul, add_sub_cancel]

/-- `foot S` inverts `antiFoot S` on `SEC S`: if `dist q (center S) = radius S`, then `antiFoot S q` is on `SEC/3 S` and `foot S (antiFoot S q)` returns `q`. Requires `0 < radius S` so the two scaling factors cancel. -/
private theorem foot_antiFoot {S : Finset P} {q : P} (hr : 0 < radius S)
    (hq : dist q (center S) = radius S) : foot S (antiFoot S q) = q := by
  have hq0 : 0 < dist q (center S) := by rw [hq]; exact hr
  have ha := dist_antiFoot (S := S) hr.le hq0
  unfold foot
  rw [ha]
  unfold antiFoot
  rw [add_sub_cancel_left, smul_smul, hq]
  have : radius S / (radius S / 3) * (radius S / 3 / radius S) = 1 := by
    field_simp
  rw [this, one_smul, add_sub_cancel]

/-- The cross product is homogeneous in its second argument: scaling `w` by the real scalar `k` scales `cross u w` by `k`. -/
private theorem cross_smul_right' (k : ℝ) (u w : P) : cross u (k • w) = k * cross u w := by
  simp [cross]
  ring

/-- Second paragraph of the proof of Lemma 5.3.13 (p. 70) with `walker_foot`: at a time `t_i` the
footprint set is Valid, of `n` points on `SEC`, with walkers, and `nextS` of it is the footprint set
of `R(t_i)` with the internal robots on their finish lines. -/
theorem link_footSet {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) :
    (footSet (cfgAt r t)).card = n ∧ IsValid (footSet (cfgAt r t)) ∧
      (∀ x ∈ footSet (cfgAt r t), OnSEC (footSet (cfgAt r t)) x) ∧
      (W (footSet (cfgAt r t))).Nonempty ∧
      nextS W Fs (footSet (cfgAt r t)) = footSet (finishCfg Fs (cfgAt r t)) := by
  classical
  obtain ⟨_, hcard, hV, hWt, hRd, hpos⟩ := hL
  set R := cfgAt r t with hRdef
  set S := footSet R with hSdef
  have hRne : R.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < R.card by omega)
  have hρ : 0 < radius R := radius_pos ha hb hab
  have hdist : ∀ x ∈ R, dist x (center R) = radius R ∨ dist x (center R) = radius R / 3 := by
    intro x hx
    by_cases hw : x ∈ W R
    · exact Or.inr ((hpos x hx).1 hw)
    · exact Or.inl ((hpos x hx).2 hw)
  have hdpos : ∀ x ∈ R, 0 < dist x (center R) := by
    intro x hx
    rcases hdist x hx with h | h <;> rw [h] <;> positivity
  -- the footprints lie on `SEC(R)` and contain the external points
  have hSd : ∀ y ∈ S, dist y (center R) = radius R := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact dist_foot hρ.le (hdpos x hx)
  have hES : extPts R ⊆ S := by
    intro e he
    obtain ⟨heR, heS⟩ := Finset.mem_filter.1 he
    exact Finset.mem_image.2 ⟨e, heR, foot_self hρ heS⟩
  have hSne : S.Nonempty := hRne.image _
  obtain ⟨hcS, hrS⟩ := sed_of_ext hRne hSne (fun y hy => (hSd y hy).le) hES
  have hSon : ∀ y ∈ S, OnSEC S y := by
    intro y hy
    show dist y (center S) = radius S
    rw [hcS, hrS]; exact hSd y hy
  -- footprints are injective (no co-radial points)
  have hVcr : ¬ IsCoRadial R := hV.2.1
  have hinj : Set.InjOn (foot R) (R : Set P) := by
    intro x hx y hy hxy
    by_contra hne
    apply hVcr
    refine ⟨x, hx, y, hy, hne, Or.inr (Or.inr ⟨radius R / dist x (center R),
      radius R / dist y (center R), div_pos hρ (hdpos x hx), div_pos hρ (hdpos y hy), ?_⟩)⟩
    exact add_left_cancel hxy
  have hScard : S.card = n := by
    rw [hSdef, footSet, Finset.card_image_of_injOn hinj, hcard]
  -- validity of the footprint set
  have hSwait : IsWaiting S := by
    refine ⟨fun x hx hx3 => ?_, fun x hx => ?_⟩
    · have h1 : dist x (center S) = radius S := hSon x hx
      have h2 : dist x (center S) < radius S / 3 := hx3
      rw [hrS] at h1 h2
      linarith
    · exact absurd (hSon x (Finset.mem_filter.1 hx).1) (Finset.mem_filter.1 hx).2
  have hSval : IsValid S := by
    refine ⟨by omega, ?_, ?_, Or.inr hSwait⟩
    · rintro ⟨x, hx, y, hy, hxy, hray⟩
      apply hxy
      have hx' : ‖x - center S‖ = ‖y - center S‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, hSon x hx, hSon y hy]
      exact sub_left_inj.1 (hray.eq_of_norm_eq hx')
    · rintro ⟨v, hv0, hv⟩
      apply hV.2.2.1
      refine ⟨v, hv0, fun x hx => ?_⟩
      have h1 := hv (foot R x) (Finset.mem_image.2 ⟨x, hx, rfl⟩)
      rw [hcS] at h1
      unfold foot at h1
      rw [add_sub_cancel_left, cross_smul_right'] at h1
      have hk : 0 < radius R / dist x (center R) := div_pos hρ (hdpos x hx)
      by_contra hc
      push Not at hc
      have := mul_pos hk hc
      linarith
  -- the internal points of `R` are its walkers, and they exist since `R` is Ready
  have hWfoot := hR.walker_foot R hcard hV hWt
  have hmemW : ∀ x, x ∈ W R ↔ x ∈ R ∧ foot R x ∈ W S := by
    intro x; rw [hWfoot]; exact Finset.mem_filter
  have hint : ∀ x ∈ R, x ∈ intPts R ↔ x ∈ W R := by
    intro x hx
    constructor
    · intro hxi
      by_contra hw
      exact (Finset.mem_filter.1 hxi).2 ((hpos x hx).2 hw)
    · intro hw
      refine Finset.mem_filter.2 ⟨hx, fun hon => ?_⟩
      have h1 : dist x (center R) = radius R := hon
      have h3 : dist x (center R) = radius R / 3 := (hpos x hx).1 hw
      rw [h1] at h3; linarith
  obtain ⟨R', ⟨f, _, hR'f⟩, ⟨x0, hx0, hR'⟩⟩ := hRd.2
  have hx0R' : x0 ∈ R' := by
    rw [hR']; exact Finset.mem_filter.2 ⟨hx0, rfl⟩
  rw [hR'f] at hx0R'
  obtain ⟨xi, hxi, _⟩ := Finset.mem_image.1 hx0R'
  have hxiR := (Finset.mem_filter.1 hxi).1
  have hxiW : xi ∈ W R := (hint xi hxiR).1 hxi
  have hWne : (W S).Nonempty := ⟨foot R xi, ((hmemW xi).1 hxiW).2⟩
  have hWS : W S ⊆ S := by
    rw [hR.walker_foot S hScard hSval hSwait]; exact Finset.filter_subset _ _
  -- the set `S'` of `nextS` is `R` itself
  have hS' : (S \ W S) ∪ (W S).image (antiFoot S) = R := by
    rw [antiFoot_congr hcS hrS]
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro (⟨hyS, hyW⟩ | ⟨z, hzW, rfl⟩)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hyS
        have hxW : x ∉ W R := fun h => hyW ((hmemW x).1 h).2
        rw [foot_self hρ ((hpos x hx).2 hxW)]; exact hx
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hWS hzW)
        have hxW : x ∈ W R := (hmemW x).2 ⟨hx, hzW⟩
        rw [antiFoot_foot hρ ((hpos x hx).1 hxW)]; exact hx
    · intro hy
      by_cases hyW : y ∈ W R
      · exact Or.inr ⟨foot R y, ((hmemW y).1 hyW).2, antiFoot_foot hρ ((hpos y hy).1 hyW)⟩
      · left
        have hf := foot_self hρ ((hpos y hy).2 hyW)
        refine ⟨Finset.mem_image.2 ⟨y, hy, hf⟩, fun h => hyW ((hmemW y).2 ⟨hy, ?_⟩)⟩
        rw [hf]; exact h
  have hnext : nextS W Fs S = extPts R ∪ (intPts R).image (Fs R) := by
    unfold nextS
    dsimp only
    rw [hS']
  -- the footprints of `finishCfg`
  have hFon : ∀ x ∈ intPts R, dist (Fs R x) (center R) = radius R :=
    (hR.finish_corr R hcard hV hRd).2
  have hGcov : ∀ y ∈ finishCfg Fs R, dist y (center R) ≤ radius R := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact (show dist y (center R) = radius R from (Finset.mem_filter.1 h).2).le
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      rw [dist_antiFoot hρ.le (by rw [hFon x hx]; exact hρ)]; linarith
  have hGne : (finishCfg Fs R).Nonempty :=
    ⟨antiFoot R (Fs R xi), Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hxi))⟩
  obtain ⟨hcG, hrG⟩ := sed_of_ext hRne hGne hGcov Finset.subset_union_left
  have hfG : footSet (finishCfg Fs R) = extPts R ∪ (intPts R).image (Fs R) := by
    unfold footSet
    rw [foot_congr hcG hrG]
    simp only [finishCfg, Finset.image_union, Finset.image_image]
    congr 1
    · exact (Finset.image_congr (g := id)
        (fun e he => foot_self hρ (Finset.mem_filter.1 he).2)).trans Finset.image_id
    · exact Finset.image_congr (fun x hx => foot_antiFoot hρ (hFon x hx))
  refine ⟨hScard, hSval, hSon, hWne, ?_⟩
  rw [hnext, hfG]

/-- Lemma 5.3.10: from a time `t_i` the internal robots reach their finish lines (finish set
unchanged) and the swarm is frozen there. -/
theorem finish_phase {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) :
    ∃ t1 ≥ t, FrozenAt r t1 ∧ cfgAt r t1 = finishCfg Fs (cfgAt r t) :=
  finish_phase_run hn hR hC hT r h0 hI hF hG hL

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
