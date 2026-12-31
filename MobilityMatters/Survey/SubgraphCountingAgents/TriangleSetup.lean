module

public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupCompose
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupTree
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupWidth

@[expose] public section

/-!
# detectable arbitrary-start dispersion and a common ID width

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] Thm 1, §IV and cited [20] (setup part) | `exists_setup` | PROVED |

One uniform local rule takes `k = n ≥ 2` agents from an arbitrary start to a dispersed
configuration in which all agents become ready in one common first round, after at most
`C·(n·log₂²n) + C` rounds, with a common label width `B` and registers of at most
`C·(D·log₂n) + C` bits in every round, also after readiness. The rule of [20] is not transcribed:
the dispersion phase uses the library's own token-head rule (`TriangleKKMSRule`).

`exists_setup` composes three results over the contracts of `TriangleSetupPhases`:
`TriangleSetupTree.exists_treeCert` (#2187, termination-detecting dispersion with a leader and a
spanning tree), `TriangleSetupWidth.exists_widthCert` (#2188, convergecast of the label width and
a timed broadcast with a common activation round) and `TriangleSetupCompose.setupCert_of_phases`
(#2186, sequential composition). The triangle count itself is not part of this file.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetup

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

theorem exists_setup :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      SetupCert rule ready C := by
  exact TriangleSetupCompose.setupCert_of_phases TriangleSetupTree.exists_treeCert
    TriangleSetupWidth.exists_widthCert

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetup
