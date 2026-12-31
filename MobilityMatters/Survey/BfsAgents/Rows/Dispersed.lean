module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Bridge
public import MobilityMatters.Survey.BfsAgents.Dispersed.Algorithm

@[expose] public section

/-!
# bfs-agents / dispersed: the audited row (hub task 398)

The row `obligation_Chand2025Trees_dispersed_0` ([Chand2025Trees] §5: BFS tree from a dispersed
start, root unknown, `k = n`, `O(log n)` bits, `O(min(diam·Δ, m log n) + n log n + Δ log² n)`
rounds), over the generated model `model_dispersed`, statement unchanged.  Proof: the engine bridge
`row_of_absSpec` (`Dispersed/Bridge.lean`, #2988: any abstract rule meeting `AbsSpec` of
`Dispersed/Abstract.lean`, #2987, is executed by one `GraphUniformProgram` and proves the row) applied
to `exists_absSpec` (`Dispersed/Algorithm.lean`, #2989: neighbour meeting Alg. 1, terminating leader
election Alg. 2–6 by doubling the identifier length, the `O(diam·Δ)` BFS with the `O(m log n)` cutoff
and the level-propagation BFS Alg. 7, composed in `Dispersed/Assembly.lean`).

Declared deviations relied on (audit #168 and its rulings): `Model.degree` is the instance bound
`D` (≥ every degree, possibly larger than `Δ`), and the time slot carries the source's bound with
that `D` (generator note of 6 Nov 2026, §10).  The proof does not use a known `λ`: the agents are
not told the identifier length (the paper assumes it in Alg. 1); `exists_absSpec` guesses it by
doubling, so the row is proved without that assumption.  The goal is stabilisation
(`bfsAgentsHoldsAt` from the time bound on), as in the model.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §5, dispersed start, root unknown | `obligation_Chand2025Trees_dispersed_0` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.RowsDispersed

open MobilityMatters.Survey.BfsAgents.DispersedAbs in
/-- **[Chand2025Trees]** §5, dispersed start, root unknown, over `model_dispersed`. -/
theorem obligation_Chand2025Trees_dispersed_0 :
    Claims.bfs_agents.obligation_Chand2025Trees_dispersed_0 Models.model_dispersed
      Models.model_dispersed_assumptions := by
  obtain ⟨step, out, C, h⟩ := exists_absSpec
  exact row_of_absSpec step out C h

end MobilityMatters.Survey.BfsAgents.RowsDispersed
