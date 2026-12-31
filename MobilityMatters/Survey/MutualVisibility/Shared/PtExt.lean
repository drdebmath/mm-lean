module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Shared extensionality of plane points (mutual visibility)

Hub task 7054.  One reusable lemma for the identical `pt_ext` proofs of
`MobilityAsync.RepairedSteering.pt_ext`,
`Crash.Aljohani2018Faults.ProgramTwo.pt_ext` and
`Fat.Bhagat2024Fat.PhaseCertificate.point_ext`; each keeps its old name as a thin
application of `PtExt.pt_ext`.  New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| (geometry) extensionality of plane points | `pt_ext` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.PtExt

open MobilityMatters.Plane

/-- Two plane points with equal coordinates `0` and `1` are equal. -/
theorem pt_ext {u v : P} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

end MobilityMatters.Survey.MutualVisibility.Shared.PtExt
