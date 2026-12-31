module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePrincipalAnalogous

@[expose] public section

/-!
# Five robots: the principal relocation is analogous

Source: Flocchini2017Uniform.arxiv.pdf, Prop. 4.1.22 pp. 31-32 (used for n = 5 by Thm. 5.4.3
p. 74).

| source | Lean name | status |
|---|---|---|
| Prop. 4.1.22 first part, Valid and Ready sets of any size | `five_principal_analogous` | PROVED (via the size-independent `principal_analogous_of_ready` in `AsyncCirclePrincipalAnalogous`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem five_principal_analogous {S : Finset P} (hS : IsValid S) (hR : IsReady S) :
    ∀ x ∈ principalReloc S, ∀ y ∈ principalReloc S,
      mu (extPts S ∪ principalReloc S) x = mu (extPts S ∪ principalReloc S) y := by
  exact principal_analogous_of_ready hS hR

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
