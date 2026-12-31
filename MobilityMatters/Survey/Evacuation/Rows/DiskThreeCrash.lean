module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.Evacuation.Models.DiskThreeCrash
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskThreeCrash
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskThreeCrashPersistent

@[expose] public section

/-!
# Three wireless robots, one crash fault: the upper row of `disk_three_crash`

Hub task 431, over the generated model `Models.model_disk_three_crash` (audit #222, accepted at
commit `cb14ee3f`; its rulings are the reading below). Source: [Czyzowicz2017Faulty]
(papers/Czyzowicz2017Faulty.pdf), Theorem 1, Lemmas 2-3 p. 163-166 (Fig. 3, `γ = 0`).

| Source | Lean name | Status |
|---|---|---|
| [Czyzowicz2017Faulty] Thm 1 (Lemma 3), time `≈ 6.30946` (`atMost 6310/1000`) | `obligation_Czyzowicz2017Faulty_disk_three_crash_0` | PROVED |

**The proof.** `persistent_upper` (subtask 578, `Lemmas/DiskThreeCrashPersistent.lean`) gives an
admissible algorithm of cost at most `6.310` that solves every instance it admits: the source's
asymmetric-persistent algorithm with `γ = 0` and `β = 2.966`, whose value `≈ 6.30946` is the
paper's Lemma 3 bound, not a counting argument. The measures `agents`, `colours`, `bits` are
`Bound.finite` because they are fixed by the team of three, and every algorithm admits the
canonical one-exit instance of its team (`admits_some`,
`ComposeFacts.admits_instanceOf_one`), so the row's `RClaim` holds for every model of the
variant's assumptions. The variant's lower row has its own file and tracker row:
`EvacuationRows/DiskThreeCrashLower.lean`, Thm 3(a) `1 + 4π/3` (row 73a).

**Declared deviations of audit #222 that the proof relies on.** The fault model (engine finding
SE-fault-motion): a crash-faulty robot follows the strategy's trajectory and is silent from
time 0, exact for [Czyzowicz2017Faulty] (p. 159-160: it "moves like a non-faulty robot").
Fault budget `f = 1` (SE-budget). The score is the absolute time `alg.T` (EF2). The survey's
`≈ 6.309` is rounded up to `6.310`, as generated.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskThreeCrash

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Survey.Evacuation

/-- Every algorithm of `disk_three_crash` admits an instance: the canonical one-exit instance
of its team of three. -/
theorem admits_some (A : Models.model_disk_three_crash.Algo) :
    ∃ w, Models.model_disk_three_crash.admits A w := by
  have hk : A.1.k = 3 := A.2.1
  exact admits_instanceOf_one _ _ A .disk A.2.1 (by omega) rfl
    (disk_ok_instanceOf _ _) trivial (fun h => nomatch h)

/-- **[Czyzowicz2017Faulty] Theorem 1**, exactly as generated: three wireless robots, one crash
fault, evacuate the disk by `6.310` (the asymmetric-persistent algorithm of Lemma 3). -/
theorem obligation_Czyzowicz2017Faulty_disk_three_crash_0 :
    Claims.evacuation.obligation_Czyzowicz2017Faulty_disk_three_crash_0
      Models.model_disk_three_crash Models.model_disk_three_crash_assumptions := by
  obtain ⟨A, hcost, hsol⟩ := Lemmas.DiskThreeCrashPersistent.persistent_upper
  exact ⟨A, trivial, trivial, trivial, hcost, admits_some A, hsol⟩

end MobilityMatters.Survey.Evacuation.RowsDiskThreeCrash
