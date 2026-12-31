module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# Toy models checking that the shapes are not vacuous

Split from `Formalization/Framework.lean` on 12 Nov 2026 so that a family depends only on the
shapes it uses; `Framework.lean` imports every part.  A new shape goes into a new small file,
never into `Framework/Core.lean`.
-/

namespace MobilityMatters.Formalization

/-- A model in which the goal is never met: every claim about it is false.  (Used to check
that the interface is not vacuous.) -/
def impossibleModel : Model where
  assumptions := []
  World := Unit
  Algo := Unit
  goal _ _ := True
  Solves _ _ := False
  team _ := 0
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0

/-- **A model whose measure is a real one**: the single robot of the linear-search family
walks on the line and its competitive ratio is the constant `9` [BaezaYates1993Searching,
Theorem 2.1].  It is used to check that the real shapes are not vacuous. -/
def ratioModel : Model where
  assumptions := []
  World := Unit
  Algo := Unit
  goal _ _ := True
  Solves _ _ := True
  team _ := 1
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time _ _ := 9

/-- **The real measure of the model of the constant ratio is the constant `9`**: the real
measure is, by default, the time of the algorithm read as a real number. -/
theorem ratioModel_cost (alg : ratioModel.Algo) (w : ratioModel.World) :
    ratioModel.cost alg w = 9 := by
  rfl

/-- **The real claim is not vacuous**: in the model of the constant ratio, some algorithm
meets the goal in every instance and its real measure is exactly `9`. -/
theorem ratioModel_rclaim :
    RClaim ratioModel (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact 9) := by
  refine ⟨(), trivial, trivial, trivial, ?_, ⟨(), trivial⟩, ?_⟩
  · intro w
    rfl
  · intro w _
    trivial

/-- **The real lower bound is not vacuous either**: in the model of the constant ratio, no
algorithm that meets the goal in every instance has a real measure below `9`. -/
theorem ratioModel_rneeds : RNeeds ratioModel 9 := by
  intro alg hsol ε hε
  refine ⟨(), ?_⟩
  show 9 - ε ≤ ratioModel.cost alg ()
  have hcost : ratioModel.cost alg () = 9 := ratioModel_cost alg _
  linarith

/-- **The attained reading is not vacuous either**: in the model of the constant ratio, the
real measure `9` is attained in the only instance of the family. -/
theorem ratioModel_rneeds_attained : RNeeds.attained ratioModel 9 := by
  intro alg hsol
  refine ⟨(), ?_⟩
  show 9 ≤ ratioModel.cost alg ()
  have hcost : ratioModel.cost alg () = 9 := ratioModel_cost alg _
  exact hcost.ge

end MobilityMatters.Formalization
