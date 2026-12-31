module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases

@[expose] public section

/-!
# bfs-agents / dispersed: interfaces of the O(diam·Δ) BFS with a cutoff (subtask of hub task 3007)

Definitions only (sorry-free), shared by the pieces of hub task 3007 (`exists_degBfs`,
[Chand2025Trees] §5, Alg. 8 lines 2-3, after [8]):

* `LevelsBfs`: the graph fact behind every level-synchronous BFS: levels that start at `0` on
  the root, grow by one from each node's parent, and grow by at most one along every edge, are
  the distances from the root, so the parents form a BFS tree (`Specs.IsBFSTree`);
* `CoreBfsSpec`: **the BFS of [8] with the cutoff**, with the time bounds in the convenient
  forms `C m log n + C` (the cutoff) and `C (diam+1)(D+1)` (the run of [8]); the wrapper
  `degBfs_of_core` turns it into `DegBfsExists` (Phases.lean) by arithmetic only.

| source | Lean name | status |
|---|---|---|
| level-synchronous BFS gives distances | `LevelsBfs` | definition |
| [8] O(diam·Δ) BFS with the O(m log n) cutoff | `CoreBfsSpec` | definition |
| the input configuration | `homeConf_encInfo` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- **Levels of a level-synchronous BFS are distances**: if `lev r = 0`, the root has no parent,
every other node has a neighbour as parent with level one less, and levels grow by at most one
along every edge, then `parent` is a BFS tree from `r`. -/
def LevelsBfs : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (r : V) (lev : V → ℕ) (parent : V → Option V),
    lev r = 0 → parent r = none →
    (∀ v, v ≠ r → ∃ u, parent v = some u ∧ G.Adj u v ∧ lev v = lev u + 1) →
    (∀ u v, G.Adj u v → lev v ≤ lev u + 1) →
    Specs.IsBFSTree G r parent

/-- **The BFS of [8] with the cutoff** ([Chand2025Trees] Alg. 8 lines 2-3), with the bounds in
the forms a level-synchronous run gives: from the start nodes with the records
`encInfo (info i)` of a `LeaderPost`, by a round `T ≤ C m log n + C` either (success) a BFS tree
is known by ports from `T` on, `T ≤ C (diam+1)(D+1)`, no record is ever `done` and every record
has `O(log n)` bits, or (failure) all agents switch in round `T`, on their start nodes, `back`
returns their input record, `m log n ≤ C (diam+1)(D+1)` and the records up to `T` have
`O(log n)` bits. -/
def CoreBfsSpec : Prop :=
  ∃ step : Step, ∃ out : Out, ∃ done : ℕ → Bool, ∃ back : ℕ → ℕ, ∃ C : ℕ,
    ∀ w : GraphAgentInstance, Admitted w → ∀ info : Fin w.team → LeaderInfo, LeaderPost w info →
      ∃ T, T ≤ C * (instanceEdges w * Nat.log2 (instanceSize w)) + C ∧
        (((∀ t i, done (runFrom step w (homeConf w fun i => encInfo (info i)) t i).2 = false) ∧
            BfsFrom step out w (homeConf w fun i => encInfo (info i)) T ∧
            T ≤ C * ((graphDiameter w.H + 1) * (w.D + 1)) ∧
            RecBoundAll step w (homeConf w fun i => encInfo (info i)) (C * Nat.log2 w.n + C)) ∨
          (PhaseEnds step done w (homeConf w fun i => encInfo (info i)) T ∧
            (∀ i, (runFrom step w (homeConf w fun i => encInfo (info i)) T i).1 = w.start i) ∧
            (∀ i, back (runFrom step w (homeConf w fun i => encInfo (info i)) T i).2 =
              encInfo (info i)) ∧
            instanceEdges w * Nat.log2 (instanceSize w) ≤
              C * ((graphDiameter w.H + 1) * (w.D + 1)) ∧
            RecBound step w (homeConf w fun i => encInfo (info i)) T (C * Nat.log2 w.n + C)))

/-- The input configuration of the BFS phase: agent `i` on its start node with the record
`encInfo (info i)`. -/
theorem homeConf_encInfo (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo)
    (i : Fin w.team) :
    homeConf w (fun i => encInfo (info i)) i = (w.start i, encInfo (info i)) := rfl

end MobilityMatters.Survey.BfsAgents.DispersedAbs
