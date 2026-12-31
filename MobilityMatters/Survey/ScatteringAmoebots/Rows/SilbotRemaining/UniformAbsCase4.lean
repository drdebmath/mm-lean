module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCheck
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCase1

@[expose] public section

/-!
# The uniform SILBOT candidate: the abstract graph for two frame cases (hub #3156 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #3156 split, brief (b) | `graphOK_BC`, `graphOK_BD` | PROVED |

Kernel-checked certificates (`decide +kernel`, no `native_decide`), reusing the layered checker
`checkL`, its soundness and the start codes of `UniformAbsCase1` (`graphOK_of_codes`, `all_codes`).
Every interacting start passes with fuel 16 in both frame cases (BC: frames `⟨0, false⟩`,
`⟨0, true⟩`, `⟨1, false⟩`; BD: frames `⟨0, false⟩`, `⟨0, true⟩`, `⟨1, true⟩`).
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BC, part 0 of the start-code partition: `caseOK BC codes0 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes0`. Used, together with the other four parts of the same frame case, by `graphOK_BC` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBC_0 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, false⟩ codes0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BC, part 1 of the start-code partition: `caseOK BC codes1 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes1`. Used, together with the other four parts of the same frame case, by `graphOK_BC` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBC_1 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, false⟩ codes1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BC, part 2 of the start-code partition: `caseOK BC codes2 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes2`. Used, together with the other four parts of the same frame case, by `graphOK_BC` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBC_2 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, false⟩ codes2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BC, part 3 of the start-code partition: `caseOK BC codes3 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes3`. Used, together with the other four parts of the same frame case, by `graphOK_BC` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBC_3 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, false⟩ codes3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BC, part 4 of the start-code partition: `caseOK BC codes4 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes4`. Used, together with the other four parts of the same frame case, by `graphOK_BC` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBC_4 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, false⟩ codes4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BD, part 0 of the start-code partition: `caseOK BD codes0 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes0`. Used, together with the other four parts of the same frame case, by `graphOK_BD` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBD_0 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, true⟩ codes0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BD, part 1 of the start-code partition: `caseOK BD codes1 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes1`. Used, together with the other four parts of the same frame case, by `graphOK_BD` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBD_1 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, true⟩ codes1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BD, part 2 of the start-code partition: `caseOK BD codes2 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes2`. Used, together with the other four parts of the same frame case, by `graphOK_BD` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBD_2 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, true⟩ codes2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BD, part 3 of the start-code partition: `caseOK BD codes3 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes3`. Used, together with the other four parts of the same frame case, by `graphOK_BD` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBD_3 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, true⟩ codes3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for frame case BD, part 4 of the start-code partition: `caseOK BD codes4 = true`, i.e. `checkL` with fuel 16 succeeds on `startC (decP c)` for every start code `c` in `codes4`. Used, together with the other four parts of the same frame case, by `graphOK_BD` through `all_codes` and `graphOK_of_codes`. -/
theorem caseBD_4 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨1, true⟩ codes4 = true := by decide +kernel

/-- Frame case BC of the abstract graph. For three robots whose local orientations are `⟨0, false⟩`, `⟨0, true⟩` and `⟨1, false⟩`, robot 0 starting at node 0, any start configuration `h0` that is a `Start` and is `Interacting` satisfies `GraphOK o h0`. Proof: the orientation function is reduced to the explicit triple, then `graphOK_of_codes` is applied to the certificates `caseBC_0`–`caseBC_4`, one per start code, combined by `all_codes`. -/
theorem graphOK_BC (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨0, true⟩) (ho2 : o 2 = ⟨1, false⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have ho : o = ![⟨0, false⟩, ⟨0, true⟩, ⟨1, false⟩] := by
    funext i
    fin_cases i
    · exact ho0
    · exact ho1
    · exact ho2
  subst ho
  exact graphOK_of_codes _ _ _ h0 h00 hs hi
    (all_codes caseBC_0 caseBC_1 caseBC_2 caseBC_3 caseBC_4)

/-- Frame case BD of the abstract graph. For three robots whose local orientations are `⟨0, false⟩`, `⟨0, true⟩` and `⟨1, true⟩`, robot 0 starting at node 0, any start configuration `h0` that is a `Start` and is `Interacting` satisfies `GraphOK o h0`. Proof: the orientation function is reduced to the explicit triple, then `graphOK_of_codes` is applied to the certificates `caseBD_0`–`caseBD_4`, one per start code, combined by `all_codes`. -/
theorem graphOK_BD (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨0, true⟩) (ho2 : o 2 = ⟨1, true⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have ho : o = ![⟨0, false⟩, ⟨0, true⟩, ⟨1, true⟩] := by
    funext i
    fin_cases i
    · exact ho0
    · exact ho1
    · exact ho2
  subst ho
  exact graphOK_of_codes _ _ _ h0 h00 hs hi
    (all_codes caseBD_0 caseBD_1 caseBD_2 caseBD_3 caseBD_4)

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
