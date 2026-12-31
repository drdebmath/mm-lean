module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpoch

@[expose] public section

/-!
# Leader, spanning tree and sides from a dispersed start (hub task #2393 split)

The setup runs as guess epochs `j = 0, 1, …` (size guess `N = 2 ^ j`, `n` and `λ` unknown):
`ButterflyEpoch.exists_bepochCert` (one epoch of length `O(2^j·j)`, subtask #2443) composed by
`ButterflyEpochs.bsetup_of_bepochCert` (doubling, `O(n log n)` in total, subtask #2442).

| source | Lean name | status |
|---|---|---|
| [Chand2025Butterfly] Thm 3.5 p. 5 (λ unknown) | `exists_bsetup` | PROVED (via subtasks #2442 `bsetup_of_bepochCert`, #2443 `exists_bepochCert`, both sorry-free) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflySetup

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

/-- From a dispersed start, without knowing `n` or `λ`, a rooted spanning tree with sides on the
homes in `O(n log n + D)` rounds with `O(D log n)`-bit registers, in one common ready round. -/
theorem exists_bsetup :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ), BSetupCert rule ready C := by
  obtain ⟨rule, len, out, C, h⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpoch.exists_bepochCert
  exact MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochs.bsetup_of_bepochCert h

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflySetup
