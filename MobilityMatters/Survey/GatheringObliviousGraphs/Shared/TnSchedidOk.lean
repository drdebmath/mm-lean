module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcSchedidOk

@[expose] public section

/-!
# Hypercubes, round robin: the `tn_` round robin `0, 1, …, k - 1` is an admitted schedule

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (shared helper of the
three-robot executions over `Models.axes_hypercube_rr`; no survey claim).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (cleanup #5089) | `Shared.TnSchedidOk.roundRobin_schedId_ok` | PROVED |

The proof was repeated as `tn_schedId_ok` in `HypercubeUPath3EndOutHighCOutTNSafety.lean` and
`HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.lean`; both now apply this lemma. The proof is
identical to that of `Shared.TcSchedidOk.schedId_ok` (cleanup #5070), so this lemma is a one-line
application of it rather than another copy. It is stated for any activation function `act` with
`(act t).val = t % k`, so it does not depend on the files' local `tn_actId`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TnSchedidOk

open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The round robin `t ↦ {act t}` with `act t = t % k` is sequential and round robin (cyclic
order `1`), hence admitted by `Models.axes_hypercube_rr`. -/
theorem roundRobin_schedId_ok (k : ℕ) (act : ℕ → Fin k) (hact : ∀ t, (act t).val = t % k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({act t} : Set (Fin k))) :=
  Shared.TcSchedidOk.schedId_ok k act hact

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TnSchedidOk
