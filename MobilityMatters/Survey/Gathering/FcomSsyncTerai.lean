module

public import MobilityMatters.Survey.Gathering.Models.FcomSsync
public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Survey.Gathering.FcomSsyncTeraiRun

@[expose] public section

/-!
# gathering/fcom_ssync: Terai2023 Algorithm 2 (3 colours), subtask of hub task 701

| Source item | Lean declaration | Status |
|---|---|---|
| [Terai2023Gathering] Lemmas 15-20 (Algorithm 2 on its forms) | `FcomSsyncTeraiAlg2.alg2_gathers` (hub #711) | PROVED |
| [Terai2023Gathering] Lemma 8, p.21 (lightless phase to a form) | `FcomSsyncTeraiElect.exists_electRule` (hub #712) | PROVED |
| assembly over the engine | `FcomSsyncTeraiRun.terai_claim` (hub #713) | PROVED |
| [Terai2023Gathering] Theorem 6 over `model_fcom_ssync` | `terai_three_colours` | PROVED (from `terai_claim`) |

Model reading: `LocalUnawareLook.composeT` (local-unaware), FCOM with preset colour A, fair
SSYNC, rigid moves, chirality frames per round, set-view, unrestricted starts, team >= 3.
FCOM computes always write a colour: Algorithm 2's implicit "no action" is colour A and stay,
used only on waiting endpoint robots of colour A (see `FcomSsyncTeraiAlg2`).
-/

namespace MobilityMatters.Survey.Gathering.FcomSsyncTerai

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- [Terai2023Gathering] Theorem 6 (Algorithm 2): three colours suffice for local-unaware FCOM
robots, SSYNC, rigid, chirality, over the generated model. -/
theorem terai_three_colours :
    ClaimT model_fcom_ssync Bound.finite (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite :=
  MobilityMatters.Survey.Gathering.FcomSsyncTeraiRun.terai_claim

end MobilityMatters.Survey.Gathering.FcomSsyncTerai
