module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Shared fact (fat robots, [Bhagat2024Fat]): the side of an alignment move is `±1`

Status: PROVED.  One reusable lemma replacing three identical copies
(`PhaseCertPostLookOff.d_alignSide_pm1`, `PrefreeGeo.al_align_pm`, `SafetyOffAlign.oa_side`).
The old names stay as thin applications.  New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| (rule level) `alignSide p O = 1 ∨ alignSide p O = -1` | `alignSide_pm1` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.DAlignsidePm1

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The side `alignSide p O` of an alignment move is `1` or `-1`, for every position and view. -/
theorem alignSide_pm1 (p : P) (O : Finset (P × Col)) :
    alignSide p O = 1 ∨ alignSide p O = -1 := by
  unfold alignSide
  split_ifs with h1 h2
  · have h := h1.1
    unfold sgn at h ⊢
    split_ifs at h ⊢ <;> simp_all
  · exact Or.inl rfl
  · exact Or.inr rfl

end MobilityMatters.Survey.MutualVisibility.Shared.DAlignsidePm1
