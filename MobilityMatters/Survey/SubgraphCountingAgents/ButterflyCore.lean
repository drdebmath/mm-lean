module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflySpec
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflySetup
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyDiscovery
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoy
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPairIdentity
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyCompose

@[expose] public section

/-!
# A rule that counts the butterflies at every node from a dispersed start (hub task 900)

The research core of the row `obligation_Chand2025Butterfly_butterflies_0`:
[Chand2025Butterfly] Theorem 3.5 p. 5 (leader, bipartition and spanning tree in `O(n log λ)`
rounds) and Theorem 4.4 (1) p. 6 (the butterflies through every node in `O(Δ)` further rounds
with `O(Δ log λ)` bits), as one rule whose every synchronous run from a dispersed start on a
bipartite graph meets `BflyCert`.  λ known is NOT MODELLED: the rule knows only `D ≥ Δ`.

| source | Lean name | status |
|---|---|---|
| [Chand2025Butterfly] Thm 3.5 + Thm 4.4 (1) (research half) | `exists_bflyCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyCore

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflySpec

/-- **The research core**: some rule, with some initial light, some output and some constant
`C`, keeps registers of `O(D log n)` bits and, on every synchronous run from a dispersed start
on a connected bipartite graph with `k = n` agents and labels below `k + k²`, has every node
occupied and every agent reporting the butterflies through its node within
`C·(n·log₂ n + D) + C` rounds. -/
theorem exists_bflyCert :
    ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
      (out : ∀ D, TMem ds D → Option ℕ) (C : ℕ), BflyCert ds rule init out C := by
  exact ButterflyCompose.bflyCert_of_phases ButterflySetup.exists_bsetup
    ButterflyDiscovery.exists_bdiscovery ButterflyConvoy.exists_bcounting
    ButterflyPairIdentity.bflyPairFormula

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyCore
