module

public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TriangleTwoF2f
public import MobilityMatters.Survey.Evacuation.Lemmas.TriangleTwoF2fPursuit
public import MobilityMatters.Survey.Evacuation.Lemmas.TriangleTwoF2fTwoVee

@[expose] public section

/-!
# Two face-to-face robots evacuating the equilateral triangle: the upper bound `2.3367`

Hub task #439, over the generated model `Models.model_triangle_two_f2f` (audit #230, accepted at
commit `eceae534`; its rulings are the reading below). Source: [Chuangpishit2020Triangles]
(arXiv 1812.10162v1 numbering, as the survey reads it), §3.2.2, Thm 3.3 and Thm 3.4, PDF pp. 12-15.

| Source | Lean name | Status |
|---|---|---|
| [Chuangpishit2020Triangles] Thm 3.4 p. 15, `E(T,2) ≤ 2.3367` | `obligation_Chuangpishit2020Triangles_triangle_two_f2f_0` | PROVED (subtasks #633, #634) |

**The proof.** `upper_of_triangle_plan` (subtask #633, `Lemmas/TriangleTwoF2fPursuit.lean`): any
`TrianglePlan T` (exit-independent unit-speed baselines from the centroid inside the triangle, and
for every boundary exit a finder and a meeting time on the other robot's baseline) gives the
row's `RClaim … (atMost T)` through the face-to-face pursuit-and-return protocol of the paper's
Equal-Travel with Detours strategy. `two_vee_plan` (subtask #634,
`Lemmas/TriangleTwoF2fTwoVee.lean`) is such a plan for `T = 2.3367`.

**Not the paper's own detours.** The plan of #634 is a variant of the paper's two-detour
algorithm with V-shaped detours (parameters `|Bq| = 5/8`, `λ = 21/25`, `|Bq₂| = 7/8`, `μ = 3/20`),
whose exact worst case is numerically about `2.310`. With the paper's own detours and its printed
parameters (`|Bq1| = 0.666`, `|Bq1'| = 0.9023`), the parent's numerical reading of §3.2.2 gives
about `2.3377`, slightly above the printed `2.3367` (a reading-dependent numerical observation, not
a claimed error of the paper). The row states only the existence of an algorithm with time at most
`2.3367`, which is what the paper and the survey claim.

**Declared deviations of audit #230 that the proof relies on.** The declared EF2 deviation is relied
upon: the deadline scored is the absolute time `alg.T` (the `RBound.atMost T` of `RClaim`, proved
here through `expect_const`), not the realised evacuation time. The model is otherwise FAITHFUL
(items 6-8 of the contract); with two robots the one-hop face-to-face rule (SE-f2f-hop) does not
bind.
-/

namespace MobilityMatters.Survey.Evacuation.RowsTriangleTwoF2f

open Models TriangleTwoF2f

/-- **[Chuangpishit2020Triangles] Thm 3.4**: two face-to-face robots evacuate the unit
equilateral triangle from its centroid by the time `2.3367`, over the generated model. -/
theorem obligation_Chuangpishit2020Triangles_triangle_two_f2f_0 :
    Claims.evacuation.obligation_Chuangpishit2020Triangles_triangle_two_f2f_0
      model_triangle_two_f2f model_triangle_two_f2f_assumptions :=
  upper_of_triangle_plan (Classical.choice two_vee_plan)

end MobilityMatters.Survey.Evacuation.RowsTriangleTwoF2f
