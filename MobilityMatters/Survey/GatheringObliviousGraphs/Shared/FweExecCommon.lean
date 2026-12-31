module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MnSchedOkCommon

@[expose] public section

/-!
# Executions of the no-multiplicity sequential round robin from an invariant

Shared by `fwe_exec`, `mfh_exec`, `mfei_exec`, `mfes_exec`, `msf_exec` and `fr_exec` (the
5-ring tower start and the three-consecutive start on `ZMod 4`), which were copies.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Theorem III.2, III.3 (proof device) | `fec_exec` | PROVED |
| round-robin schedule of an order | `fec_sched_ok` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- One activation of robot `r` with orientation `o` (no multiplicity detection). -/
def fec_step (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (r : Fin alg.robots)
    (o : Bool) : Fin alg.robots → ZMod n :=
  Function.update c r (dest .none alg c o r)

/-- The configurations of a run that keeps an invariant, choosing the orientation each round. -/
noncomputable def fec_seq (alg : RingProgram) {n : ℕ}
    (Inv : ℕ → (Fin alg.robots → ZMod n) → Prop) (act : ℕ → Fin alg.robots)
    (c0 : Fin alg.robots → ZMod n) (h0 : Inv 0 c0)
    (hstep : ∀ t c, Inv t c → ∃ o, Inv (t + 1) (fec_step alg c (act t) o)) :
    (t : ℕ) → {c // Inv t c}
  | 0 => ⟨c0, h0⟩
  | t + 1 => ⟨fec_step alg (fec_seq alg Inv act c0 h0 hstep t).1 (act t)
      (Classical.choose (hstep t _ (fec_seq alg Inv act c0 h0 hstep t).2)),
      Classical.choose_spec (hstep t _ (fec_seq alg Inv act c0 h0 hstep t).2)⟩

/-- The round-robin schedule of the order `π`. -/
abbrev fec_sched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  Shared.rr_sched k hk π

/-- The schedule `fec_sched k hk π` is sequential and round-robin. Here `hk` gives `0 < k`, so the index `t % k` is valid, and `π` is the cyclic order: at time `t` exactly the robot `π ⟨t % k, _⟩` is active. The proof exhibits, for each robot `a` and time `t`, a later time at which `a` is active, and identifies the schedule with the round-robin order `π`. -/
theorem fec_sched_ok (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    Schedule.IsSequential (fec_sched k hk π) ∧ RoundRobin (fec_sched k hk π) :=
  Shared.rr_sched_ok k hk π

/-- An invariant kept round by round under the round robin of `π` gives an execution. -/
theorem fec_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots))
    (Inv : ℕ → (Fin alg.robots → ZMod w.n) → Prop) (h0 : Inv 0 (w.start alg.robots))
    (hstep : ∀ t c, Inv t c →
      ∃ o, Inv (t + 1) (fec_step alg c (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) o))
    (hng : ∀ t c, Inv t c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  let S := fec_seq alg Inv (fun t => π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) _ h0 hstep
  refine ⟨{ pos := fun t => (S t).1
            active := fec_sched alg.robots hk π
            orient := fun t _ => Classical.choose (hstep t _ (S t).2)
            start := rfl
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := Set.mem_singleton_iff.mp hj
    subst hj'
    rw [hm]
    show Function.update (S t).1 _ _ _ = _
    rw [Function.update_self]
  · have hj' : j ≠ π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := fun h =>
      hj (Set.mem_singleton_iff.mpr h)
    show Function.update (S t).1 _ _ j = _
    rw [Function.update_of_ne hj']
  · rw [hs, ho]
    exact fec_sched_ok alg.robots hk π
  · exact not_gathers_of_forall fun t => hng t _ (S t).2

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
