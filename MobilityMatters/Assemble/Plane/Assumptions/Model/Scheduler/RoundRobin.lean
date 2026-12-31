module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler

@[expose] public section

/-!
# The fixed-cycle round-robin scheduler

| Source | Lean declaration | Status |
| --- | --- | --- |
| Frei2026Byzantine §2 p. 4, cyclic activation | `meaning` | DEFINED |
| One activation per turn and fairness | `round_isSequential` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.RoundRobin

open MobilityMatters.Schedule MobilityMatters.Assemble.Plane

/-- One fixed cyclic order of all robots, including the Byzantine robots. -/
def meaning : Meaning where
  round := fun {_} {k} {_} e => ∃ (hk : 0 < k) (π : Equiv.Perm (Fin k)),
    ∀ t, e.sched t = {π ⟨t % k, Nat.mod_lt t hk⟩}
  eventGuard := (PlaneScheduler.sequential = .async)
  eventDec := inferInstance

theorem eventGuard_iff : meaning.eventGuard ↔ False := by
  simp [meaning]

/-- Fixed cyclic activation is fair and activates exactly one robot per turn. -/
theorem round_isSequential {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) (h : meaning.round e) : IsSequential e.sched := by
  obtain ⟨hk, π, hπ⟩ := h
  refine ⟨fun t => ⟨_, hπ t⟩, ?_⟩
  intro i t
  obtain ⟨j, hj⟩ : ∃ j : Fin k, π j = i := ⟨π.symm i, by simp⟩
  refine ⟨k * t + j.val, by nlinarith [j.isLt], ?_⟩
  rw [hπ]
  have hmod : (k * t + j.val) % k = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [Set.mem_singleton_iff, ← hj]
  congr 1
  exact Fin.ext hmod.symm

end MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.RoundRobin
