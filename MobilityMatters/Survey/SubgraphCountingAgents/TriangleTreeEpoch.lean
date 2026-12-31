module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeEpochs
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochBuild
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochVerify

@[expose] public section

/-!
# one guess epoch of the tree wave (hub task #2206 split)

[Chand2026Triangle] §IV and its cited [20] (near-linear time leader election): for the size
guess `N = 2 ^ j`, from zero registers at dispersed homes, one rule elects the minimum label,
builds a BFS tree from its home, counts children, verifies the tree and broadcasts a common
verdict, all in exactly `len j ≤ C·(2^j·j²) + C` rounds, with every agent home at the end.

The epoch is the sequential composition of the build phase (`TriangleEpochBuild.exists_buildCert`:
election and tree growth) and the verify phase (`TriangleEpochVerify.exists_verifyCert`: local
check, convergecast and broadcast), glued by `TriangleEpochParts.epochCert_of_parts`.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV, [20] | `exists_epochCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeEpoch

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeEpochs

/-- **One guess epoch** ([Chand2026Triangle] §IV, [20]): for the size guess `N = 2 ^ j`, elect
the minimum label, build the BFS tree from its home, count children, check the tree locally and
by convergecast, and broadcast the common verdict, all within `len j ≤ C·(2^j·j²) + C` rounds. -/
theorem exists_epochCert :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ)
      (out : ∀ D, TMem 1 D → Option (Option (Fin D) × ℕ)) (C : ℕ),
      EpochCert rule len out C := by
  obtain ⟨ruleA, lenA, CA, hA⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochBuild.exists_buildCert
  obtain ⟨ruleB, lenB, outB, CB, hB⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochVerify.exists_verifyCert
  exact MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts.epochCert_of_parts
    hA hB

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeEpoch
