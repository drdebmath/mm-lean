module

public import MobilityMatters.Common.Schedule
public import MobilityMatters.Assemble.ObliviousGraphGathering

@[expose] public section

/-!
# The round-robin schedule of an order, proved once

Shared by `mn_sched`, `cv_sched`, `ia_sched` and `fec_sched` (hub task 6770): the four
definitions were identical (`fun t => {π ⟨t % k, _⟩}`) and the four `*_sched_ok` proofs were
copies.  Each local schedule is now an abbreviation for `rr_sched` and each local
`*_sched_ok` a thin application of `rr_sched_ok`.

| source | Lean name | status |
|---|---|---|
| helper (no survey claim) | `rr_sched`, `rr_sched_ok` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The round-robin schedule of the order `π`: at time `t` exactly the robot `π ⟨t % k, _⟩` is active. -/
def rr_sched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    MobilityMatters.Schedule.RoundSchedule (Fin k) :=
  fun t => {π ⟨t % k, Nat.mod_lt _ hk⟩}

/-- The schedule `rr_sched k hk π` is sequential and round-robin. -/
theorem rr_sched_ok (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    MobilityMatters.Schedule.IsSequential (rr_sched k hk π) ∧
      RoundRobin (rr_sched k hk π) := by
  refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ?_⟩, ⟨π, fun t j htj => ?_⟩⟩
  · refine ⟨(π.symm a).val + t * k, ?_, ?_⟩
    · have : t ≤ t * k := Nat.le_mul_of_pos_right t hk
      omega
    · show a ∈ ({π _} : Set (Fin k))
      rw [Set.mem_singleton_iff, show (⟨((π.symm a).val + t * k) % k, Nat.mod_lt _ hk⟩ : Fin k)
        = π.symm a from Fin.ext (show ((π.symm a).val + t * k) % k = (π.symm a).val by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (π.symm a).isLt]),
        Equiv.apply_symm_apply]
  · unfold rr_sched
    rw [show (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) = j from Fin.ext htj]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
