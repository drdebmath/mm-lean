module

public import MobilityMatters.Survey.Gathering.FstaSsyncTerai
public import MobilityMatters.Survey.Gathering.FstaSsyncOtakaUpper
public import MobilityMatters.Survey.Gathering.FstaSsyncOtakaLower
public import MobilityMatters.Survey.Gathering.FstaSsyncWitnesses

@[expose] public section

/-!
# gathering/fsta_ssync: the outstanding rows (hub task 917)

Rows of the variant "Gathering, internal light (FSTA), SSYNC, non-rigid", stated as their bound
statements over the generated model `model_fsta_ssync` (`Formalization/Bound/Gathering/FstaSsync.lean`,
credited through `accept.py`). Audit: hub task 258. Contract: notes of hub task 917.

| source | Lean name | status |
|---|---|---|
| [Terai2023Gathering] Theorem 8 (p.32): for `D ≤ 2δ`, 2 colours gather `D`-distant starts | `obligation_Terai2023Gathering_fsta_ssync_0` (from `FstaSsyncTerai.terai_fsta_two_colours`, hub subtask 1696) | PROVED |
| class witness of the row above | `obligation_Terai2023Gathering_fsta_ssync_0_inhabited` (from `FstaSsyncWitnesses.terai_inhabited`, subtask 1699) | PROVED |
| [Otaka2026TwoState] Theorem 3 (p.14), scope read as `ε < d`, `4d < δ`: 2 colours gather all but two excluded configurations | `obligation_Otaka2026TwoState_fsta_ssync_1` (from `FstaSsyncOtakaUpper.otaka_fsta_two_colours`, subtask 1697) | PROVED (in the scope `4d < δ`, see below) |
| class witness of the row above | `obligation_Otaka2026TwoState_fsta_ssync_1_inhabited` (from `FstaSsyncWitnesses.otaka_inhabited`, subtask 1699) | PROVED |
| [Otaka2026TwoState] Theorem 1 (p.7-8): 2 colours do not suffice | `obligation_lb_Otaka2026TwoState_fsta_ssync_0` (from `FstaSsyncOtakaLower.otaka_fsta_lower`, subtask 1698) | PROVED |

Scope of Theorem 3: the source prints `d < 4δ`; the generated row reads it as a typo for `4d < δ`
(user decision, 14 Dec 2026, hub task 1697; reasons at the row in
`Formalization/Claims/Gathering/FstaSsync.lean`). Nothing is proved here for `δ ≤ 4d`.

The programs of the two upper bounds are not the sources' algorithms: `FstaSsyncOtakaUpper` has its
own oblivious phase before the coloured phase of [Otaka2026TwoState] Algorithm 4, and
`FstaSsyncTerai` uses that program with `(d, ε) = (D/16, D/32)`.

Model deviations (audit #258): δ = 1 known (Non-Rigid(+δ=)); the adversary's chirality frames may
change every round. For the lower bound both only widen the adversary's options compared with
Otaka Theorem 1 (rigid, shared unit), so the impossibility proved here is not stronger than the
source's.
-/

namespace MobilityMatters.Survey.Gathering.RowsFstaSsync

/-- **Row `obligation_Terai2023Gathering_fsta_ssync_0`** ([Terai2023Gathering] Theorem 8). -/
theorem obligation_Terai2023Gathering_fsta_ssync_0 :
    Claims.gathering.obligation_Terai2023Gathering_fsta_ssync_0_at_model :=
  FstaSsyncTerai.terai_fsta_two_colours

/-- Non-vacuity of the `D`-distant class. -/
theorem obligation_Terai2023Gathering_fsta_ssync_0_inhabited :
    Claims.gathering.obligation_Terai2023Gathering_fsta_ssync_0_at_model_inhabited :=
  FstaSsyncWitnesses.terai_inhabited

/-- **Row `obligation_Otaka2026TwoState_fsta_ssync_1`** ([Otaka2026TwoState] Theorem 3, in the
scope `4d < δ`). -/
theorem obligation_Otaka2026TwoState_fsta_ssync_1 :
    Claims.gathering.obligation_Otaka2026TwoState_fsta_ssync_1_at_model :=
  FstaSsyncOtakaUpper.otaka_fsta_two_colours

/-- Non-vacuity of the class of non-excluded starts. -/
theorem obligation_Otaka2026TwoState_fsta_ssync_1_inhabited :
    Claims.gathering.obligation_Otaka2026TwoState_fsta_ssync_1_at_model_inhabited :=
  FstaSsyncWitnesses.otaka_inhabited

/-- **Row `obligation_lb_Otaka2026TwoState_fsta_ssync_0`** ([Otaka2026TwoState] Theorem 1). -/
theorem obligation_lb_Otaka2026TwoState_fsta_ssync_0 :
    Claims.gathering.obligation_lb_Otaka2026TwoState_fsta_ssync_0_at_model :=
  FstaSsyncOtakaLower.otaka_fsta_lower

end MobilityMatters.Survey.Gathering.RowsFstaSsync
