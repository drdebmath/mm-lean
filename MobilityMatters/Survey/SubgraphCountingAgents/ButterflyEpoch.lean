module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochs
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochParts
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochBuild
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochVerify

@[expose] public section

/-!
# One guess epoch of the butterfly setup (hub task #2425 split)

[Chand2025Butterfly] Thm 3.5 p. 5 (leader, bipartition, spanning tree in `O(n log λ)` rounds
with `λ` known), run with the size guess `N = 2 ^ j` instead of `λ`: from zero registers at
dispersed homes, elect the minimum label, build a rooted spanning tree with depth-parity sides
from its home, verify it (soundly for every guess) and broadcast a common verdict, all in
exactly `len j ≤ C·(2^j·j) + C` rounds, every agent home at the end.

| source | Lean name | status |
|---|---|---|
| Thm 3.5 p. 5, one guess epoch | `exists_bepochCert` | PROVED (from the split pieces #2482-#2484: `bepochCert_of_parts`, `exists_bbuildCert`, `exists_bverifyCert`) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpoch

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochs

/-- **One guess epoch** ([Chand2025Butterfly] Thm 3.5 p. 5, with the guess `N = 2 ^ j` in place of
the known `λ`): elect the minimum label, build a rooted spanning tree with depth-parity sides
from its home, verify it and broadcast a common verdict, within `len j ≤ C·(2^j·j) + C`
rounds, every agent home at the end. -/
theorem exists_bepochCert :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ)
      (out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)) (C : ℕ),
      BEpochCert rule len out C := by
  obtain ⟨ruleA, lenA, CA, hA⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochBuild.exists_bbuildCert
  obtain ⟨ruleB, lenB, outB, CB, hB⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochVerify.exists_bverifyCert
  exact MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochParts.bepochCert_of_parts
    hA hB

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpoch
