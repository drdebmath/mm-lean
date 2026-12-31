module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Align1
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookMv

public import MobilityMatters.Survey.MutualVisibility.Shared.DupLookArrS1Mv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1Arr (piece of #3798)

**To prove** `look_arr_s1`: on every admitted run of case S1, an idle *Look* of a robot showing `align 1`, `mv1`–`mv3`, `expansion` or `vertex`, given the prefix certificate, keeps its new reservation separated from every other one ([Bhagat2024Fat] §3.4–3.7, Lemmas 3.8, 3.11).

The proof is a case split by colour; each case is a piece of #3814 with the same premises. The
dodging case is the helper `look_arr_s1_mv'`, an application of the shared
`DupLookArrS1Mv.look_arr_s1_mv_shared` (as #3938), which keeps the import closure small
(`PhaseCertPostLookMv` already imports the `expansion` and `vertex` pieces).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.8, 3.11 (case S1, arranged phase) | `look_arr_s1` | PROVED from `look_arr_s1_align1` (#3937), `look_arr_s1_mv'` (as #3938, via `post_look_mv` #3989), `look_arr_s1_exp` (#3939), `look_arr_s1_vertex` (#3940); MCP build PASSED, standard axioms only |
| (helper) case `mv1`–`mv3` | `look_arr_s1_mv'` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Arr

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- ***Look*s of a dodging robot** (`mv1`–`mv3`), as `PhaseCertLookS1Mv.look_arr_s1_mv` (#3938). -/
theorem look_arr_s1_mv' :
    LookSafeS1 (fun c => c = cMv1 ∨ c = cMv2 ∨ c = cMv3) :=
  DupLookArrS1Mv.look_arr_s1_mv_shared

/-- ***Look*s of the arranged phase of case S1** (aligning, dodging, expansion, vertex robots) are
safe given the prefix certificate. -/
theorem look_arr_s1 :
    LookSafeS1 (fun c => (c = cAlign1 ∨ c = cAlign1o) ∨ (c = cMv1 ∨ c = cMv2 ∨ c = cMv3) ∨ c = cExpansion ∨
      c = cVertex) := by
  intro k inst hk hinj hfat r d hadm Y a b hS t i hP hev hidle hC
  rcases hC with h | h | h | h
  · exact PhaseCertLookS1Align1.look_arr_s1_align1 k inst hk hinj hfat r d hadm Y a b hS t i hP
      hev hidle h
  · exact look_arr_s1_mv' k inst hk hinj hfat r d hadm Y a b hS t i hP hev hidle h
  · exact PhaseCertLookS1Exp.look_arr_s1_exp k inst hk hinj hfat r d hadm Y a b hS t i hP hev
      hidle h
  · exact PhaseCertLookS1Vertex.look_arr_s1_vertex k inst hk hinj hfat r d hadm Y a b hS t i hP
      hev hidle h

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Arr
