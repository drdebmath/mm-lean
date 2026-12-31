module

public import MobilityMatters.Assemble.ObliviousGraphGathering

@[expose] public section

/-!
# A round-robin schedule from an activation index of period three

Shared helper of the three-robot round-robin adversaries of the hypercube rows
(`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn`, `...WOut`): activating
the single robot `act t`, where `(act t).val = t % 3`, is a sequential round-robin
schedule (the cyclic order is the identity permutation).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `activeIndexSchedule_of_val` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexschedule

open MobilityMatters.Schedule MobilityMatters.Assemble.ObliviousGraphGathering

/-- Activating the single robot `act t`, with `(act t).val = t % 3`, is sequential and
round robin (cyclic order `1`). -/
theorem activeIndexSchedule_of_val (act : ℕ → Fin 3) (h : ∀ t : ℕ, (act t).val = t % 3) :
    IsSequential (fun t => ({act t} : Set (Fin 3))) ∧
      RoundRobin (fun t => ({act t} : Set (Fin 3))) := by
  refine ⟨⟨fun t => ⟨act t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + a.val, by omega, ?_⟩
    show a ∈ ({act (t * 3 + a.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    rw [h, Nat.add_comm (t * 3), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({act t} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) j}
    have he : act t = j := Fin.ext ((h t).trans hj)
    rw [he]
    rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexschedule
