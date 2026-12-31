module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs

@[expose] public section

/-!
# Uniform circle formation: equal angle sequences give equal first angles

Shared proof of the lemma that was copied as `bas_theta0`, `p4e_theta0`, `p4s_theta0`,
`p3e_theta0`, `p3s_theta0` in the Async pre-regular cover files (cleanup #5008).
Source: [Flocchini2017Uniform] §4.1 (angle sequences). No new survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (equal angle sequences have equal first angle `theta S y (cwNext S y)`) | `ucf_theta0` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- For a nonempty set `S`, equal angle sequences `alphaSeq S z = alphaSeq S y` imply equal initial angles to the clockwise next points: `theta S z (cwNext S z) = theta S y (cwNext S y)`. -/
theorem ucf_theta0 {S : Finset P} (hpos : 0 < S.card) {z y : P}
    (hal : alphaSeq S z = alphaSeq S y) :
    theta S z (cwNext S z) = theta S y (cwNext S y) := by
  have e := congrArg (fun l : List ℝ => l[0]?) hal
  simp only [alphaSeq, List.getElem?_ofFn] at e
  simpa [hpos, cwSeq] using e

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
