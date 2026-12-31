module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Hypercubes, round robin: the round robin `0, 1, …, k - 1` is an admitted schedule

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (shared helper of the three-robot
executions over `Models.axes_hypercube_rr`; no new survey claim).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (cleanup #5070) | `Shared.TcSchedidOk.schedId_ok` | PROVED |

The proof was repeated in `HypercubeUPath3EndOutHighCOutTNCycle.lean` and
`HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.lean` (`tc_schedId_ok`); both now apply this lemma.
It is stated for any activation function `act` with `(act t).val = t % k`, so it does not depend
on the files' local `tc_actId`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcSchedidOk

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Schedule

/-- The round robin `t ↦ {act t}` with `act t = t % k` is sequential and round robin (cyclic
order `1`), hence admitted by `Models.axes_hypercube_rr`. -/
theorem schedId_ok (k : ℕ) (act : ℕ → Fin k) (hact : ∀ t, (act t).val = t % k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({act t} : Set (Fin k))) := by
  show IsSequential (fun t => ({act t} : Set (Fin k))) ∧
    RoundRobin (fun t => ({act t} : Set (Fin k)))
  refine ⟨⟨fun t => ⟨act t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact a.elim0)
    refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({act (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [hact, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({act t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [hact, hj]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcSchedidOk
