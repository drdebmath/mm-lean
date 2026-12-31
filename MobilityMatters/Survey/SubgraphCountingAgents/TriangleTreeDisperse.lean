module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleDisperseBroadcast

@[expose] public section

/-!
# termination-detecting dispersion from an arbitrary start (hub task #2187)

[Chand2026Triangle] §IV, citing [20] (Kshemkalyani, Kumar, Molla and Sharma, near-linear time
leader election in multiagent networks): the first half of the tree phase of the setup.

From an arbitrary start (the agents begin anywhere, many of them possibly co-located) with
`phaseLight D 0`, one uniform local rule disperses the `k = n` agents onto the `n` nodes within
`C·(n·log₂²n) + C` rounds and, in one common round, every agent signals readiness.  No agent
knows `n` or the actual maximum degree; `D` is only an upper bound, so the rule uses the degree
of the node it receives and never sweeps `D` ports.  The register stays within
`C·(D·log₂n) + C` bits in every round, including the rounds after the signal.

The signal carries no payload (`some 0`): the tree extraction phase that follows overwrites the
register.

The proof composes two contracts (hub task #2195 split): `TriangleDisperseTree.exists_treeDone`
(arbitrary-start dispersion with a stored spanning tree and a leader flag, subtask #2399) and
`TriangleDisperseBroadcast.detect_of_treeDone` (from that certificate, a common ready round,
subtask #2400).

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV, cited [20] | `exists_disperseDetect` | PROVED from the contracts `exists_treeDone` and `detect_of_treeDone` (subtasks #2399, #2400) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeDisperse

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases

/-- Arbitrary-start dispersion with a common termination-detecting ready round. -/
theorem exists_disperseDetect :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k), 2 ≤ w.n →
        (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
        Bounded R C ∧
        ∃ r ≤ C * (w.n * Nat.log2 w.n ^ 2) + C,
          Function.Bijective (R.pos r) ∧
          (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
          (∀ i, ready w.D (R.lt r i) = some 0) := by
  obtain ⟨rule, parOf, kidsOf, done, C, h⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.TriangleDisperseTree.exists_treeDone
  exact MobilityMatters.Survey.SubgraphCountingAgents.TriangleDisperseBroadcast.detect_of_treeDone h

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeDisperse
