module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeSixNormal
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeSixPair
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeSixSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeSixLarge

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 completions of six robots are not Pre-regular

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.26 p. 51 (n = 6). Subtask of #1145 (`pt3_core`, Lemma 5.2.26).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.26 p. 51 (n = 6) | `pt3_six` | PROVED (from `p6_normal` #1214, `p6_pair` #1215, `p6_small` #1216, `p6_large` #1217, all sorry-free) |

Proof notes. `p6_normal` (Obs. 5.2.25 for n = 6) puts `T` in normal form around `c = center S`:
the `n/3` class `b, e` antipodal on SEC, the other four points on the rays at `θ ± α`,
`θ + π ± α`, radii in `[R/3, R]`, `α ≠ π/3`. `p6_pair` (Lemma 5.2.7) makes the companions on the
three marked edges consecutive, in ccw edge order. The circle argument of p. 51 then refutes
`α < π/3` (`p6_small`) and `α > π/3` (`p6_large`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem pt3_six {S M T : Finset P} {g : P → P} {o : P} {ρ φ : ℝ} {p : ℕ} (h6 : S.card = 6) (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 3)
    (hM : 3 * M.card = 2 * S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hcT : center T = center S) (hrT : radius T = radius S) (hCT : ¬ IsCoRadial T)
    (hα : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x)
    (hsup : IsMarkedSupporting T o ρ φ p) :
    False := by
  obtain ⟨c, R, θ, α, r1, r2, r3, r4, xa, xb, xc, xd, xe, xf, hR, hα0, hα1, hα3,
    hr1, hr1', hr2, hr2', hr3, hr3', hr4, hr4', hxa, hxb, hxc, hxd, hxe, hxf, hTe, hTc⟩ :=
    p6_normal h6 h5 hC h3 hp hM hMS hF hinj hT hfix hray hcT hrT hCT hα
  have hpair := p6_pair hR hα0 hα1 hr1 hr1' hr2 hr2' hr3 hr3' hr4 hr4'
    hxa hxb hxc hxd hxe hxf hTe hTc hsup
  rcases lt_or_gt_of_ne hα3 with h | h
  · exact p6_small hR hα0 hα1 h hr1 hr1' hr2 hr2' hr3 hr3' hr4 hr4'
      hxa hxb hxc hxd hxe hxf hTe hTc hsup hpair
  · exact p6_large hR hα0 hα1 h hr1 hr1' hr2 hr2' hr3 hr3' hr4 hr4'
      hxa hxb hxc hxd hxe hxf hTe hTc hsup hpair

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
