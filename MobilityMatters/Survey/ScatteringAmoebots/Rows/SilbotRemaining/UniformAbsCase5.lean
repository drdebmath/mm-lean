module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCheck
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCase1

@[expose] public section

/-!
# The uniform SILBOT candidate: the abstract graph for two frame cases (hub #3156 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #3156 split, brief (b) | `graphOK_CC`, `graphOK_CD` | PROVED |

Kernel-checked certificates (`decide +kernel`, no `native_decide`), reusing the layered checker
`checkL`, its soundness and the start codes of `UniformAbsCase1` (`graphOK_of_codes`, `all_codes`).
Every interacting start passes with fuel 16 in both frame cases (CC: frames `⟨0, false⟩`,
`⟨1, false⟩`, `⟨1, false⟩`; CD: frames `⟨0, false⟩`, `⟨1, false⟩`, `⟨1, true⟩`).
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes0` of frame case CC. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, false⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes0`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCC_0 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, false⟩ codes0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes1` of frame case CC. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, false⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes1`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCC_1 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, false⟩ codes1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes2` of frame case CC. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, false⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes2`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCC_2 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, false⟩ codes2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes3` of frame case CC. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, false⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes3`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCC_3 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, false⟩ codes3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes4` of frame case CC. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, false⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes4`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCC_4 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, false⟩ codes4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes0` of frame case CD. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, true⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes0`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCD_0 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, true⟩ codes0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes1` of frame case CD. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, true⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes1`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCD_1 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, true⟩ codes1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes2` of frame case CD. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, true⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes2`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCD_2 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, true⟩ codes2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes3` of frame case CD. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, true⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes3`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCD_3 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, true⟩ codes3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk `codes4` of frame case CD. The orientations are `⟨0, false⟩`, `⟨1, false⟩` and `⟨1, true⟩`; `caseOK` runs `checkL` with fuel 16 on the singleton start `[startC (decP c)]` for every code `c ∈ codes4`, and this theorem states that the resulting Boolean test is `true` for all of them. -/
theorem caseCD_4 : caseOK ⟨0, false⟩ ⟨1, false⟩ ⟨1, true⟩ codes4 = true := by decide +kernel

/-- Abstract-graph certificate for frame case CC. If the three local orientations are `⟨0, false⟩`, `⟨1, false⟩`, `⟨1, false⟩`, the start `h0` places robot 0 at node 0, `h0` is a `Start` and `Interacting`, then `GraphOK o h0` holds. The proof substitutes the orientations and applies `graphOK_of_codes` to the five kernel-checked start-code certificates `caseCC_0` to `caseCC_4`. -/
theorem graphOK_CC (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨1, false⟩) (ho2 : o 2 = ⟨1, false⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have ho : o = ![⟨0, false⟩, ⟨1, false⟩, ⟨1, false⟩] := by
    funext i
    fin_cases i
    · exact ho0
    · exact ho1
    · exact ho2
  subst ho
  exact graphOK_of_codes _ _ _ h0 h00 hs hi
    (all_codes caseCC_0 caseCC_1 caseCC_2 caseCC_3 caseCC_4)

/-- Abstract-graph certificate for frame case CD. If the three local orientations are `⟨0, false⟩`, `⟨1, false⟩`, `⟨1, true⟩`, the start `h0` places robot 0 at node 0, `h0` is a `Start` and `Interacting`, then `GraphOK o h0` holds. The proof substitutes the orientations and applies `graphOK_of_codes` to the five kernel-checked start-code certificates `caseCD_0` to `caseCD_4`. -/
theorem graphOK_CD (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨1, false⟩) (ho2 : o 2 = ⟨1, true⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have ho : o = ![⟨0, false⟩, ⟨1, false⟩, ⟨1, true⟩] := by
    funext i
    fin_cases i
    · exact ho0
    · exact ho1
    · exact ho2
  subst ho
  exact graphOK_of_codes _ _ _ h0 h00 hs hi
    (all_codes caseCD_0 caseCD_1 caseCD_2 caseCD_3 caseCD_4)

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
