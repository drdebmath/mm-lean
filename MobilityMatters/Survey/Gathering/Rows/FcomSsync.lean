module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.FcomSsync
public import MobilityMatters.Survey.Gathering.FcomSsyncTerai
public import MobilityMatters.Survey.Gathering.FcomSsyncOtakaLower
public import MobilityMatters.Survey.Gathering.TeamClass

@[expose] public section

/-!
# gathering/fcom_ssync: the audited rows (hub task 701, accepted in `3ae28c9b`)

Rows of the variant "Gathering, external light (FCOM), SSYNC, rigid", stated over the generated
model `model_fcom_ssync` (`LocalUnawareLook.composeT`: only local-unaware programs are admitted).
The audit is hub task 257 (accepted, commit `2ef92d7f`).

| source | Lean name | status |
|---|---|---|
| [Terai2023Gathering] Theorem 6 (Algorithm 2): 3 colours suffice | `obligation_Terai2023Gathering_fcom_ssync_0` (from `FcomSsyncTerai.terai_three_colours`, hub task 705, accepted in `3d98cfee`) | PROVED |
| [Otaka2026TwoState] Theorem 2(1) (from Thm 1, n > 2 extension p.7): 2 colours do not suffice (local-unaware) | `obligation_lb_Otaka2026TwoState_fcom_ssync_0` (from `FcomSsyncOtakaLower.otaka_two_colours_impossible`, hub task 706, accepted in `8aced2b5`) | PROVED |
| exactly 3 colours | `obligation_optimal_colours_fcom_ssync` | PROVED from the two rows above (upper half and lower half) |

Declared deviations of the audit (#257, ruling (6)) the proofs rely on: the frames of the model
change every round and the unit varies (frames are similarities with chirality), so the
impossibility over this model is WEAKER than Otaka Theorem 1 (fixed frames, shared unit); starts
are unrestricted (plane finding PE1); the local-unaware view is the engine's view with the lights at
the robot's own point erased (`LocalUnawareLook.view_unaware_eq_erase`).
-/

namespace MobilityMatters.Survey.Gathering.RowsFcomSsync

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- **Row `obligation_Terai2023Gathering_fcom_ssync_0`**: three colours suffice
([Terai2023Gathering] Theorem 6). -/
theorem obligation_Terai2023Gathering_fcom_ssync_0 :
    Claims.gathering.obligation_Terai2023Gathering_fcom_ssync_0 model_fcom_ssync
      model_fcom_ssync_assumptions :=
  FcomSsyncTerai.terai_three_colours

/-- **Row `obligation_lb_Otaka2026TwoState_fcom_ssync_0`**: no local-unaware program with at most
two colours gathers every admitted instance ([Otaka2026TwoState] Theorem 2(1)). -/
theorem obligation_lb_Otaka2026TwoState_fcom_ssync_0 :
    Claims.gathering.obligation_lb_Otaka2026TwoState_fcom_ssync_0 model_fcom_ssync
      model_fcom_ssync_assumptions :=
  FcomSsyncOtakaLower.otaka_two_colours_impossible

/-- **Row `obligation_optimal_colours_fcom_ssync`**: exactly three colours. -/
theorem obligation_optimal_colours_fcom_ssync :
    Claims.gathering.obligation_optimal_colours_fcom_ssync model_fcom_ssync
      model_fcom_ssync_assumptions :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 2) FcomSsyncTerai.terai_three_colours
    FcomSsyncOtakaLower.otaka_two_colours_impossible

end MobilityMatters.Survey.Gathering.RowsFcomSsync
