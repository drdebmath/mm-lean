module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Shared: symmetry of `SameSector`

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 (helper) | `sameSector_comm` | PROVED |

Replaces the identical proofs `fa_comm` (AsyncCircleFinishAngles),
`frt_comm` (AsyncCircleFinishReachTwo), `fg_fa_comm`
(AsyncCirclePhaseFinishGeom) and `mht_comm`
(AsyncManyLinkLockedBiPairHalfTurn), which are now thin applications of
`sameSector_comm`. `SameSector` is a disjunction of the two clockwise-order
alternatives, so symmetry is `or_comm` after unfolding.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Being in the same main sector is symmetric: `SameSector c E x y` holds exactly when `SameSector c E y x` holds, since the definition is a disjunction of the two clockwise-order alternatives and `or_comm` swaps them. -/
theorem sameSector_comm {c : P} {E : Finset P} {x y : P} :
    SameSector c E x y ↔ SameSector c E y x := by
  unfold SameSector
  exact or_comm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
