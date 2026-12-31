module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetup
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCounting
public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePairIdentity
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCompose

@[expose] public section

/-!
# A rule that counts the triangles at every node from an arbitrary start (hub task 899)

The research core of the row `obligation_Chand2026Triangle_triangles_0`: [Chand2026Triangle]
Theorem 2 p. 9, parts 1-2 (dispersion, a spanning tree and the parameters in `O(n log² n)`
rounds, Theorem 1; then the triangles through every node in `O(Δ log λ)` rounds with
`O(Δ log λ)` bits, §IV-V), as one rule whose every synchronous run meets `TriCert`.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] Thm 2 parts 1-2 (research half) | `exists_triCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleCore

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec

/-- **The research core**: some rule, with some initial light, some output and some constant
`C`, keeps registers of `O(D log n)` bits and, on every synchronous run from an arbitrary start
with `k = n` agents and labels below `k + k²`, has every node occupied and every agent reporting
the triangles through its node within `C·(n·log₂² n + D·log₂ n) + C` rounds. -/
theorem exists_triCert :
    ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
      (out : ∀ D, TMem ds D → Option ℕ) (C : ℕ), TriCert ds rule init out C := by
  exact TriangleCompose.triCert_of_phases TriangleSetup.exists_setup
    TriangleDiscovery.exists_discovery TriangleCounting.exists_counting
    TrianglePairIdentity.trianglePairFormula

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleCore
