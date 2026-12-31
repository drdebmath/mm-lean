module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCheck
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCase1

@[expose] public section

/-!
# The uniform SILBOT candidate: the abstract graph for two frame cases (hub #3156 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #3156 split, brief (b) | `graphOK_AC`, `graphOK_BB` | PROVED |

Kernel-checked certificates (`decide +kernel`, no `native_decide`), reusing the layered checker
`checkL`, its soundness and the start codes of `UniformAbsCase1` (`graphOK_of_codes`, `all_codes`).
Every interacting start passes with fuel 16 in both frame cases (AC: frames `⟨0, false⟩`,
`⟨0, false⟩`, `⟨1, false⟩`; BB: frames `⟨0, false⟩`, `⟨0, true⟩`, `⟨0, true⟩`).
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 0 of frame case AC: the orientations `⟨0, false⟩`, `⟨0, false⟩` and `⟨1, false⟩` pass `caseOK` on `codes0`. That is, for every code `c ∈ codes0`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_AC` through `all_codes`. -/
theorem caseAC_0 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨1, false⟩ codes0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 1 of frame case AC: the orientations `⟨0, false⟩`, `⟨0, false⟩` and `⟨1, false⟩` pass `caseOK` on `codes1`. That is, for every code `c ∈ codes1`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_AC` through `all_codes`. -/
theorem caseAC_1 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨1, false⟩ codes1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 2 of frame case AC: the orientations `⟨0, false⟩`, `⟨0, false⟩` and `⟨1, false⟩` pass `caseOK` on `codes2`. That is, for every code `c ∈ codes2`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_AC` through `all_codes`. -/
theorem caseAC_2 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨1, false⟩ codes2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 3 of frame case AC: the orientations `⟨0, false⟩`, `⟨0, false⟩` and `⟨1, false⟩` pass `caseOK` on `codes3`. That is, for every code `c ∈ codes3`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_AC` through `all_codes`. -/
theorem caseAC_3 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨1, false⟩ codes3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 4 of frame case AC: the orientations `⟨0, false⟩`, `⟨0, false⟩` and `⟨1, false⟩` pass `caseOK` on `codes4`. That is, for every code `c ∈ codes4`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_AC` through `all_codes`. -/
theorem caseAC_4 : caseOK ⟨0, false⟩ ⟨0, false⟩ ⟨1, false⟩ codes4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 0 of frame case BB: the orientations `⟨0, false⟩`, `⟨0, true⟩` and `⟨0, true⟩` pass `caseOK` on `codes0`. That is, for every code `c ∈ codes0`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_BB` through `all_codes`. -/
theorem caseBB_0 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨0, true⟩ codes0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 1 of frame case BB: the orientations `⟨0, false⟩`, `⟨0, true⟩` and `⟨0, true⟩` pass `caseOK` on `codes1`. That is, for every code `c ∈ codes1`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_BB` through `all_codes`. -/
theorem caseBB_1 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨0, true⟩ codes1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 2 of frame case BB: the orientations `⟨0, false⟩`, `⟨0, true⟩` and `⟨0, true⟩` pass `caseOK` on `codes2`. That is, for every code `c ∈ codes2`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_BB` through `all_codes`. -/
theorem caseBB_2 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨0, true⟩ codes2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 3 of frame case BB: the orientations `⟨0, false⟩`, `⟨0, true⟩` and `⟨0, true⟩` pass `caseOK` on `codes3`. That is, for every code `c ∈ codes3`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_BB` through `all_codes`. -/
theorem caseBB_3 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨0, true⟩ codes3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Kernel-checked certificate for chunk 4 of frame case BB: the orientations `⟨0, false⟩`, `⟨0, true⟩` and `⟨0, true⟩` pass `caseOK` on `codes4`. That is, for every code `c ∈ codes4`, the layered search `checkL` with fuel 16 succeeds from the concrete start `startC (decP c)`. Proved by `decide +kernel`; used by `graphOK_BB` through `all_codes`. -/
theorem caseBB_4 : caseOK ⟨0, false⟩ ⟨0, true⟩ ⟨0, true⟩ codes4 = true := by decide +kernel

/-- Frame case AC of the abstract graph. If the three local orientations are `⟨0, false⟩`, `⟨0, false⟩`, `⟨1, false⟩`, robot 0 starts at node 0, and the start `h0` is a `Start` that is `Interacting`, then `GraphOK o h0` holds. The orientations are rewritten to the explicit vector, then `graphOK_of_codes` is applied to the five kernel-checked certificates `caseAC_0` to `caseAC_4` (combined by `all_codes`). -/
theorem graphOK_AC (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨0, false⟩) (ho2 : o 2 = ⟨1, false⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have ho : o = ![⟨0, false⟩, ⟨0, false⟩, ⟨1, false⟩] := by
    funext i
    fin_cases i
    · exact ho0
    · exact ho1
    · exact ho2
  subst ho
  exact graphOK_of_codes _ _ _ h0 h00 hs hi
    (all_codes caseAC_0 caseAC_1 caseAC_2 caseAC_3 caseAC_4)

/-- Frame case BB of the abstract graph. If the three local orientations are `⟨0, false⟩`, `⟨0, true⟩`, `⟨0, true⟩`, robot 0 starts at node 0, and the start `h0` is a `Start` that is `Interacting`, then `GraphOK o h0` holds. The orientations are rewritten to the explicit vector, then `graphOK_of_codes` is applied to the five kernel-checked certificates `caseBB_0` to `caseBB_4` (combined by `all_codes`). -/
theorem graphOK_BB (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node)
    (ho0 : o 0 = ⟨0, false⟩) (ho1 : o 1 = ⟨0, true⟩) (ho2 : o 2 = ⟨0, true⟩) (h00 : h0 0 = 0)
    (hs : Start h0) (hi : Interacting h0) : GraphOK o h0 := by
  have ho : o = ![⟨0, false⟩, ⟨0, true⟩, ⟨0, true⟩] := by
    funext i
    fin_cases i
    · exact ho0
    · exact ho1
    · exact ho2
  subst ho
  exact graphOK_of_codes _ _ _ h0 h00 hs hi
    (all_codes caseBB_0 caseBB_1 caseBB_2 caseBB_3 caseBB_4)

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
