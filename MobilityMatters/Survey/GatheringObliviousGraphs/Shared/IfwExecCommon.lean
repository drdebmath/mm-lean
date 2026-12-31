module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# Never-gathered round-robin runs give executions (shared)

Shared by `FiveFourEitoFrIFwd`, `FiveFourEitoFrSMove` and `FiveFourEitoFrWStay`
(Navarra2025Oblivious, Corollary III.1, pp. 5–6), which each had a copy of this argument.

| Source | Lean | Status |
|---|---|---|
| Cor. III.1 (plumbing: a never-gathered run is an execution) | `exec_of_run` | PROVED |

For no multiplicity detection, a sequential scheduler and a round-robin order, a run that
follows the round-robin order `π` with orientation `o t` in round `t` and is never gathered
is an `Execution` whose positions never gather.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IfwExecCommon

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

/-- A run `run` that starts at `start`, follows the round-robin order `π` with orientation
`o t` in round `t`, and is never `Gathered`, gives an execution that never gathers. -/
theorem exec_of_run (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) {n : ℕ} (hn : 3 ≤ n) (start : (k : ℕ) → Fin k → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (o : ℕ → Bool)
    (run : ℕ → Fin alg.robots → ZMod n) (h0 : run 0 = start alg.robots)
    (hsucc : ∀ t, run (t + 1) = Function.update (run t) (ta_act alg.robots hk π t)
      (dest .none alg (run t) (o t) (ta_act alg.robots hk π t)))
    (hng : ∀ t, ¬ Gathered (run t)) :
    ∃ e : Execution axes ⟨n, hn, start⟩ alg, ¬ Gathers e.pos := by
  refine ⟨{
    pos := run
    active := cv_sched alg.robots hk π
    orient := fun t _ => o t
    start := h0
    step_active := ?_
    step_idle := ?_
    sched := ?_
  }, not_gathers_of_forall hng⟩
  · intro t j hj
    change j = ta_act alg.robots hk π t at hj
    subst hj
    rw [hm, hsucc, Function.update_self]
  · intro t j hj
    change j ≠ ta_act alg.robots hk π t at hj
    rw [hsucc, Function.update_of_ne hj]
  · rw [hs, ho]
    exact cv_sched_ok _ hk π

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IfwExecCommon
