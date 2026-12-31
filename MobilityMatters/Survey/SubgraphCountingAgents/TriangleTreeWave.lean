module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeEpoch

@[expose] public section

/-!
# the tree wave: leader, distances, parent ports, child counts (hub task #2196 split)

[Chand2026Triangle] §IV: the first half of the tree extraction from dispersed homes.  From one
agent on every node (`Function.Bijective (R.pos 0)`) with `phaseLight D 0`, one uniform local
rule elects the smallest label as the leader, gives every agent its distance to the leader's
home and a parent port to a neighbour one level closer, counts each agent's children, detects
that the whole tree is complete, and reports that fact in one common round in which every agent
is back at its home.  `D` is only an upper bound on the degree: the rule uses the degree of the
node it visits and the aligned visit schedule, never all `D` ports.

The wave runs as epochs `j = 0, 1, 2, …` with the size guess `N = 2 ^ j` (two subtasks):

* `TriangleTreeEpoch.exists_epochCert`: one guess epoch of fixed length `len j ≤ C·(2^j·j²) + C`
  with a common verdict (`EpochCert`), successful once `n ≤ 2 ^ j`;
* `TriangleTreeEpochs.wave_of_epochCert`: the doubling composition, then the stationary round
  that writes `Nat.pair (0 or q + 1) children` and fires `ready = some 0`.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV, [20] | `TriangleTreeEpoch.exists_epochCert` (imported) | PROVED |
| [Chand2026Triangle] §IV | `TriangleTreeEpochs.wave_of_epochCert` (imported) | PROVED |
| [Chand2026Triangle] §IV | `exists_treeWave` | PROVED: registers `C·(D·log₂n) + C`, time `C·(n·log₂²n) + C` |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeWave

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases

/-- The parent port (`none` at the root, `q + 1` for port `q`) and the number of children, read
off the register handed over at the common round of the wave. -/
def splitState {D : ℕ} (l : TMem 1 D) : Option (Fin D) × ℕ :=
  let c := Nat.unpair l.reg
  ((if h : c.1 = 0 then none
    else if h2 : c.1 - 1 < D then some ⟨c.1 - 1, h2⟩ else none), c.2)

/-- The wave: leader, distance, parent port and child count, complete in one common round with
every agent back at its home, signalled by `ready` carrying `0`. -/
theorem exists_treeWave :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k), 2 ≤ w.n →
        Function.Bijective (R.pos 0) →
        (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
        Bounded R C ∧
        ∃ r ≤ C * (w.n * Nat.log2 w.n ^ 2) + C,
          (∀ i, R.pos r i = R.pos 0 i) ∧
          (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
          (∀ i, ready w.D (R.lt r i) = some 0) ∧
          ∃ (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ),
            SpanTree w (R.pos 0) par nch ∧
            ∀ i, splitState (R.lt r i) = (par i, nch i) := by
  obtain ⟨rule, len, out, C, h⟩ := MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeEpoch.exists_epochCert
  obtain ⟨rule', ready, C', hw⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeEpochs.wave_of_epochCert h
  refine ⟨rule', ready, C', fun w k R hn hb h0 => ?_⟩
  obtain ⟨hB, r, hr, hh, hbef, hrd, par, nch, ht, hs⟩ := hw w k R hn hb h0
  exact ⟨hB, r, hr, hh, hbef, hrd, par, nch, ht, hs⟩

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeWave
