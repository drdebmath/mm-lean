module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.CrashOneAxisOpaque
public import MobilityMatters.Formalization.Claims.Gathering.CrashOneAxisOpaque
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxis

@[expose] public section

/-!
# Gathering, variant `crash_one_axis_opaque`: the two audited rows

Hub task #772 (rows of `gathering/crash_one_axis_opaque` over `model_crash_one_axis_opaque`),
after the accepted audit #256 (commit `09c7f1af`; model FAITHFUL: ASYNC as event runs, PE3;
one-axis frames; non-rigid `.nonRigid 1`; opaque points; crash faults with budget `k - 1`;
unrestricted starts, PE1, which the source also allows).

Both rows rest on one theorem, `BhagatCrashOneAxis.claim`
(`Survey/Gathering/BhagatCrashOneAxis.lean`, subtask #1164 of this task): a 0-colour program of
the generated model solves every admitted instance ([Bhagat2016Faulttolerant] Theorem 3,
Algorithm GatheringObstructed, §4.2-4.3).  Row 1 *is* that theorem; the colours-optimality row
is it together with the trivial lower half `0 ≤ coloursAt`.  Declared deviations relied on:
PE3 (ASYNC read as event runs) and PE1 (unrestricted start), both FAITHFUL here per #256.

| source | Lean name | status |
|---|---|---|
| [Bhagat2016Faulttolerant] Thm 3 (`obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0`) | `obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0` | PROVED (via subtask #1164, `BhagatCrashOneAxis.claim`, sorry-free) |
| survey optimality "colours tight, no colours" (`obligation_optimal_colours_crash_one_axis_opaque`) | `obligation_optimal_colours_crash_one_axis_opaque` | PROVED (upper half via #1164; lower half proved here) |

**Limits.**  The time optimality ("unknown") has no proposition.
-/

namespace MobilityMatters.Survey.Gathering.RowsCrashOneAxisOpaque

open MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models

/-- **[Bhagat2016Faulttolerant] Theorem 3** over the generated model. -/
theorem obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0 :
    Claims.gathering.obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0
      model_crash_one_axis_opaque model_crash_one_axis_opaque_assumptions :=
  BhagatCrashOneAxis.claim

/-- **Colours optimality**: 0 colours suffice (Theorem 3), and `0 ≤ coloursAt` always. -/
theorem obligation_optimal_colours_crash_one_axis_opaque :
    Claims.gathering.obligation_optimal_colours_crash_one_axis_opaque
      model_crash_one_axis_opaque model_crash_one_axis_opaque_assumptions :=
  ⟨BhagatCrashOneAxis.claim, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end MobilityMatters.Survey.Gathering.RowsCrashOneAxisOpaque
