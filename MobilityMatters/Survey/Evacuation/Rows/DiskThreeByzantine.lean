module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Formalization.Claims.Evacuation.DiskThreeByzantine
public import MobilityMatters.Survey.Evacuation.Models.DiskThreeByzantine
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskThreeByzantine
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskThreeByzantineAlgorithm1

@[expose] public section

/-!
# Three wireless robots, one Byzantine: the rows of `disk_three_byzantine`

Hub task 430 uses the generated model `Models.model_disk_three_byzantine` (audit #222,
accepted at commit `cb14ee3f`). The source is [Czyzowicz2017Faulty].

| Source | Lean name | Status |
|---|---|---|
| Theorem 2, Algorithm 1, pp. 167–169, time `1 + 4π/3 + √3` | `obligation_Czyzowicz2017Faulty_disk_three_byzantine_0` | PROVED |
| Theorem 3(b), pp. 169–171, lower bound `1 + 13√3/7 + √3` | `Claims.evacuation.obligation_lb_Czyzowicz2017Faulty_disk_three_byzantine_0` | STATED ONLY (NOT FORMALISED, SE-byz-adaptive, hub task #576 cancelled) |

The upper row uses `algorithm1_upper` (#574), which implements Algorithm 1 with decisions
at `1 + 2π/3` and `1 + 4π/3` from the wireless message transcripts. Every non-faulty robot
visits the exit by the deadline `alg.T`, which is the model's score (EF2). The canonical
one-exit instance witnesses the nonemptiness of the instances admitted by the algorithm.

The model fixes the fault budget at one (SE-budget). The Byzantine robot follows the
strategy's trajectory and can lie or stay silent in its messages (SE-fault-motion, matching
[Czyzowicz2017Faulty], pp. 159–160). The survey's listed assumptions omit `faults` because
`byzantine` is the family default (audit #222, C3).

For the lower row, the generated bound `5947/1000` rounds down `1 + 13√3/7 + √3`.
Lemma 4, property `P(1 + 13√3/7)`, is proved in `Lemmas/DiskThreeByzantineLemma4.lean`
(#575). The argument of Lemma 5 case 1 works with silent Byzantine faults (see the notes
on #576). In case 2 (p. 171), the lies must track the robots' visits in two runs. The
instance supplies fixed schedules `w.lies`, and `CommOk` does not guarantee that a pair
of schedules realising those adaptive lies exists (SE-byz-adaptive, coordinator ruling
of 21 Nov 2026).
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskThreeByzantine

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Survey.Evacuation

/-- Every algorithm of `disk_three_byzantine` admits the canonical one-exit instance
of its team of three. -/
theorem admits_some (A : Models.model_disk_three_byzantine.Algo) :
    ∃ w, Models.model_disk_three_byzantine.admits A w := by
  have hk : A.1.k = 3 := A.2.1
  exact admits_instanceOf_one _ _ A .disk A.2.1 (by omega) rfl
    (disk_ok_instanceOf _ _) trivial (fun h => nomatch h)

/-- **[Czyzowicz2017Faulty] Theorem 2**, exactly as generated: three wireless robots, with
at most one Byzantine fault, evacuate the disk by `1 + 4π/3 + √3`. -/
theorem obligation_Czyzowicz2017Faulty_disk_three_byzantine_0 :
    Claims.evacuation.obligation_Czyzowicz2017Faulty_disk_three_byzantine_0
      Models.model_disk_three_byzantine Models.model_disk_three_byzantine_assumptions := by
  obtain ⟨A, hcost, hsol⟩ := Lemmas.DiskThreeByzantineAlgorithm1.algorithm1_upper
  exact ⟨A, trivial, trivial, trivial, hcost, admits_some A, hsol⟩

end MobilityMatters.Survey.Evacuation.RowsDiskThreeByzantine
