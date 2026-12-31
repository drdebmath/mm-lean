module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule

@[expose] public section

/-!
# Uniform circle formation in ASYNC: fixed parts of `sixRule` along a cautious move

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1134 (envelope of `sixRule`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31: still points, non-companion and chain points fixed along the move | `sixRule_fixed_envelope` | PROVED |

Proof: take `B` to be the value at `t = start`. Along a cautious prefix the centre, the radius and
the non-movers are fixed and every mover stays on its initial ray (`pcrit_ray`), so the radial
completions are constant (`pcrit_rc_eq`), the still points are constant (injectivity,
`sfe_sdiff`), hence the non-companion and companion completions (`sfe_nc`, `sfe_comp`), the
levels of each mover (`sfe_levels`, rays are unchanged by a positive rescaling `sfe_onRay`),
`sixLow`, `sixHigh`, `sixRatio`, the chain levels and the chain points (`sfe_parts`).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- For an injective placement `a` and a placement `b` that agrees with `a` off `movers`, the still points of `b` (its points minus the images of `movers`) are among the still points of `a`. -/
theorem sfe_sdiff_sub {n : ℕ} {a b : Fin n → P} (ha : Function.Injective a)
    (movers : Finset (Fin n)) (hst : ∀ i ∉ movers, b i = a i) :
    Finset.univ.image b \ movers.image b ⊆ Finset.univ.image a \ movers.image a := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx1
  have hi : i ∉ movers := fun h => hx2 (Finset.mem_image_of_mem _ h)
  rw [hst i hi]
  refine Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), fun h => ?_⟩
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
  exact hi (ha hji ▸ hj)

/-- For injective placements `a` and `b` that agree off `movers`, the sets of still points (all points minus the images of `movers`) are equal. -/
theorem sfe_sdiff {n : ℕ} {a b : Fin n → P} (ha : Function.Injective a)
    (hb : Function.Injective b) (movers : Finset (Fin n)) (hst : ∀ i ∉ movers, b i = a i) :
    Finset.univ.image b \ movers.image b = Finset.univ.image a \ movers.image a :=
  Finset.Subset.antisymm (sfe_sdiff_sub ha movers hst)
    (sfe_sdiff_sub hb movers fun i hi => (hst i hi).symm)

/-- `sixNonCompanion` depends only on the radial completions and the still points: if both agree for `(S, M)` and `(S', M')`, so do the non-companion completions. -/
theorem sfe_nc {S M S' M' : Finset P} (hrc : radialCompletions S M = radialCompletions S' M')
    (hsd : S \ M = S' \ M') : sixNonCompanion S M = sixNonCompanion S' M' := by
  unfold sixNonCompanion
  rw [hrc, hsd]

/-- `sixCompanion` depends only on the radial completions and the still points: if both agree for `(S, M)` and `(S', M')`, so do the companion completions. -/
theorem sfe_comp {S M S' M' : Finset P} (hrc : radialCompletions S M = radialCompletions S' M')
    (hsd : S \ M = S' \ M') : sixCompanion S M = sixCompanion S' M' := by
  unfold sixCompanion
  rw [hrc, hsd]

/-- If `y - c` is a positive multiple of `x - c`, then a point lies on the ray from `c` through `y` exactly when it lies on the ray from `c` through `x`. -/
theorem sfe_onRay {c x y : P} {κ : ℝ} (hκ : 0 < κ) (e : y - c = κ • (x - c)) (p : P) :
    OnRay c y p ↔ OnRay c x p := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s * κ, mul_nonneg hs hκ.le, by rw [e, smul_smul]⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s / κ, div_nonneg hs hκ.le, ?_⟩
    rw [e, smul_smul, div_mul_cancel₀ _ hκ.ne']

/-- `sixLevels` is the same for `(S, M, m)` and `(S', M', m')` when the companion completions, the still points and the centre agree and `m`, `m'` define the same rays from the centre. -/
theorem sfe_levels {S M S' M' : Finset P} {m m' : P}
    (hcomp : sixCompanion S M = sixCompanion S' M') (hsd : S \ M = S' \ M')
    (hc : center S = center S') (hray : ∀ p, OnRay (center S') m p ↔ OnRay (center S') m' p) :
    sixLevels S M m = sixLevels S' M' m' := by
  unfold sixLevels
  rw [hcomp, hsd, hc]
  ext u
  constructor
  · rintro ⟨T, hT, p, hp, h1, h2, h3⟩
    exact ⟨T, hT, p, hp, h1, (hray p).1 h2, h3⟩
  · rintro ⟨T, hT, p, hp, h1, h2, h3⟩
    exact ⟨T, hT, p, hp, h1, (hray p).2 h2, h3⟩

/-- Rescaling `x` about `c` to `y` by a positive factor does not change the point at distance `l` from `c` on the ray through it: both normalised points coincide. -/
theorem sfe_pt {c x y : P} {κ : ℝ} (hκ : 0 < κ) (e : y - c = κ • (x - c)) (l : ℝ) :
    c + (l / dist y c) • (y - c) = c + (l / dist x c) • (x - c) := by
  rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hκ.le, smul_smul,
    mul_comm κ, ← div_div, div_mul_cancel₀ _ hκ.ne']

/-- The still points, the non-companion completions and the chain points agree for two
placements related as along a cautious prefix. -/
theorem sfe_parts {n : ℕ} {a b : Fin n → P} (ha : Function.Injective a)
    (hb : Function.Injective b) (movers : Finset (Fin n))
    (hc : center (Finset.univ.image b) = center (Finset.univ.image a))
    (hR : radius (Finset.univ.image b) = radius (Finset.univ.image a))
    (hst : ∀ i ∉ movers, b i = a i)
    (hray : ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
      b i - center (Finset.univ.image a) = κ • (a i - center (Finset.univ.image a))) :
    Finset.univ.image b \ movers.image b = Finset.univ.image a \ movers.image a ∧
      sixNonCompanion (Finset.univ.image b) (movers.image b) =
        sixNonCompanion (Finset.univ.image a) (movers.image a) ∧
      sixChainPts (Finset.univ.image b) (movers.image b) =
        sixChainPts (Finset.univ.image a) (movers.image a) := by
  have hsd := sfe_sdiff ha hb movers hst
  have hrc := pcrit_rc_eq hb ha movers hc hR hst hray
  have hcomp := sfe_comp hrc hsd
  have hlev : ∀ i ∈ movers, sixLevels (Finset.univ.image b) (movers.image b) (b i) =
      sixLevels (Finset.univ.image a) (movers.image a) (a i) := by
    intro i hi
    obtain ⟨κ, hκ, e⟩ := hray i hi
    exact sfe_levels hcomp hsd hc (sfe_onRay hκ e)
  have himg : ∀ Φ : Set ℝ → ℝ,
      (fun m => Φ (sixLevels (Finset.univ.image b) (movers.image b) m)) ''
          ↑(movers.image b) =
        (fun m => Φ (sixLevels (Finset.univ.image a) (movers.image a) m)) ''
          ↑(movers.image a) := by
    intro Φ
    rw [Finset.coe_image, Finset.coe_image, Set.image_image, Set.image_image]
    refine Set.image_congr ?_
    intro i hi
    rw [hlev i hi]
  have hlow : sixLow (Finset.univ.image b) (movers.image b) =
      sixLow (Finset.univ.image a) (movers.image a) := by
    unfold sixLow
    rw [himg sInf]
  have hhigh : sixHigh (Finset.univ.image b) (movers.image b) =
      sixHigh (Finset.univ.image a) (movers.image a) := by
    unfold sixHigh
    rw [himg sSup]
  have hratio : sixRatio (Finset.univ.image b) (movers.image b) =
      sixRatio (Finset.univ.image a) (movers.image a) := by
    unfold sixRatio
    rw [himg sInf, hlow]
  have hchain : sixChainLevels (Finset.univ.image b) (movers.image b) =
      sixChainLevels (Finset.univ.image a) (movers.image a) := by
    unfold sixChainLevels
    rw [hlow, hhigh, hratio, hR]
  refine ⟨hsd, sfe_nc hrc hsd, ?_⟩
  unfold sixChainPts
  rw [hchain, hc]
  ext q
  constructor
  · rintro ⟨m, hm, l, hl, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨κ, hκ, e⟩ := hray i hi
    exact ⟨a i, Finset.mem_image_of_mem _ hi, l, hl, sfe_pt hκ e l⟩
  · rintro ⟨m, hm, l, hl, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨κ, hκ, e⟩ := hray i hi
    exact ⟨b i, Finset.mem_image_of_mem _ hi, l, hl, (sfe_pt hκ e l).symm⟩

/-- Along a cautious prefix, the still points, the non-companion completions and the chain points
of `sixRule` lie in one finite set (they are constant along the prefix). -/
theorem sixRule_fixed_envelope {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (start : ℕ) (dir : Bool)
    (movers : Finset (Fin n)) :
    ∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
      (∀ s ≤ t, Function.Injective (r.posAt s)) →
      (cfgAt r t \ movers.image (r.posAt t)) ∪
          sixFinSup (sixNonCompanion (cfgAt r t) (movers.image (r.posAt t))) ∪
          sixFinPts (sixChainPts (cfgAt r t) (movers.image (r.posAt t))) ⊆ B := by
  refine ⟨(cfgAt r start \ movers.image (r.posAt start)) ∪
      sixFinSup (sixNonCompanion (cfgAt r start) (movers.image (r.posAt start))) ∪
      sixFinPts (sixChainPts (cfgAt r start) (movers.image (r.posAt start))), ?_⟩
  intro t hP hI
  have h1 : start ≤ t := hP.1
  have hPt := hP.2 t h1 le_rfl
  dsimp only at hPt
  obtain ⟨-, hcen, hrad, -, hstill⟩ := hPt
  obtain ⟨e1, e2, e3⟩ := sfe_parts (hI start h1) (hI t le_rfl) movers hcen hrad hstill
    fun i hi => pcrit_ray hP h1 le_rfl hi
  show (Finset.univ.image (r.posAt t) \ movers.image (r.posAt t)) ∪
      sixFinSup (sixNonCompanion (Finset.univ.image (r.posAt t)) (movers.image (r.posAt t))) ∪
      sixFinPts (sixChainPts (Finset.univ.image (r.posAt t)) (movers.image (r.posAt t))) ⊆ _
  rw [e1, e2, e3]
  exact Finset.Subset.refl _

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
