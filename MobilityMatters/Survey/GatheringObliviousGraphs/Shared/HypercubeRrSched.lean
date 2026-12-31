module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# The round-robin schedule `0, 1, …, k - 1` is allowed by the hypercube round-robin axes

One copy of `actId`, `schedId` and `schedId_ok`, which the hypercube `P3` files had each proved
word for word (hub task #6766).  Source: [Cicerone2025Gathering] §3 p.4 (round-robin scheduler).  No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| the robot activated in round `t` | `actId` | DEFINED |
| the singleton round schedule | `schedId` | DEFINED |
| `schedId` is allowed by `axes_hypercube_rr` | `schedId_ok` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HypercubeRrSched

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def actId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

open MobilityMatters.Schedule in
/-- The round robin `0, 1, …, k - 1`: the singleton `{actId k hk t}` at round `t`. -/
def schedId (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) := fun t => {actId k hk t}

open MobilityMatters.Schedule in
/-- The schedule `schedId k hk` is allowed by the hypercube round-robin axes: it is sequential
and round robin with the identity permutation as witness. -/
theorem schedId_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (schedId k hk) := by
  show IsSequential (schedId k hk) ∧ RoundRobin (schedId k hk)
  refine ⟨⟨fun t => ⟨actId k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({actId k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [actId, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({actId k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [actId, hj]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HypercubeRrSched
