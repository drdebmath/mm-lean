module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochFloodTime
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochFlood
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochElection

@[expose] public section

/-!
# the build phase of one guess epoch: leader and tree data (hub task #2219 split)

[Chand2026Triangle] §IV and its cited [20] (near-linear time leader election): for the size
guess `N = 2 ^ j`, from zero registers at dispersed homes, one rule elects a leader and grows a
tree from its home in exactly `len j ≤ C·(2^j·j²) + C` rounds; every agent ends at home with
build data satisfying `EpInv`, and with one common leader once `n ≤ 2 ^ j`.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV, [20] | `exists_buildCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochBuild

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

/-- **The build phase** ([Chand2026Triangle] §IV, [20]): leader election and tree growth for
the guess `N = 2 ^ j` within `len j ≤ C·(2^j·j²) + C` rounds. -/
theorem exists_buildCert :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ) (C : ℕ), BuildCert rule len C := by
  obtain ⟨flood, C, hFlood⟩ := TriangleEpochFlood.exists_localFloodCert
  apply TriangleEpochElection.buildCert_of_globalFlood (flood := flood) (CF := C)
  intro j w k R seed hn hhome hstart
  obtain ⟨hBits, hHome, dat, hInv, hData, hKeep, hRoot,
    reach, hSeed, hMono, hStep, hFinish⟩ := hFlood j w k R seed hn hhome hstart
  refine ⟨hBits, hHome, dat, hInv, hData, hKeep, hRoot, ?_⟩
  intro hGuess hSource i
  obtain ⟨s, hs⟩ := hSource
  apply hFinish i
  exact TriangleEpochFloodTime.reached_by_deadline w R.hconn (3 * 2 ^ j)
    reach hMono hStep (Nat.mul_le_mul_left 3 hGuess) (hSeed s hs) (R.pos 0 i)

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochBuild
