module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookMv
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLookArrS1Mv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1Mv (piece of #3814)

**To prove** `look_arr_s1_mv`: on every admitted run of case S1, an idle *Look* of a robot showing `mv1`, `mv2` or `mv3`,
given the prefix certificate (`Inv` and `PhaseQ (G inst r Y a b)` up to `t`), keeps its new
reservation separated from every other one ([Bhagat2024Fat] §3.4–3.5, Lemma 3.8).

Proof: before the first ready time the S1 clause `G` gives every robot a colour among
`off`/`mid` (non-ends) or `off`/`cand`/`vmove`/`hmove`/`amove`/`pivot` (ends), so no robot shows
`mv1`–`mv3`; after it, `PhaseQ` gives `PostQ` and the case-free post-ready piece
`PhaseCertPostLookMv.post_look_mv` (#3989) applies.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5, Lemma 3.8 (case S1, arranged phase) | `look_arr_s1_mv` | PROVED (from `post_look_mv`, #3989) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Mv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- ***Look*s of a dodging robot** (`mv1`–`mv3`: moves to `h2`, `h3`, `u_k`) are safe given the prefix certificate.** -/
theorem look_arr_s1_mv :
    LookSafeS1 (fun c => c = cMv1 ∨ c = cMv2 ∨ c = cMv3) :=
  DupLookArrS1Mv.look_arr_s1_mv_shared

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Mv
