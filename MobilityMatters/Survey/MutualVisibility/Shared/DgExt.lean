module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Shared fact (fat robots, [Bhagat2024Fat]): extensionality of plane points

Status: PROVED.  One reusable lemma applied by `PhaseCertArrDodge.dg_ext`,
`PhaseCertS1Step.p1_pt_eq`, `PivotsS1Inv.iv_pt_eq` and `PrefreeGeo.al_ext`.  It replaces
the inline proofs of `p1_pt_eq` and `iv_pt_eq`; the other two applied
`Shared.DupDgSrc.dup_ext`, which states the same fact and still has its own proof.
New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| (geometry) extensionality of plane points | `dg_ext` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.DgExt

open MobilityMatters.Plane

/-- Two plane points with equal coordinates `0` and `1` are equal. -/
theorem dg_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext m
  fin_cases m
  · exact h0
  · exact h1

end MobilityMatters.Survey.MutualVisibility.Shared.DgExt
