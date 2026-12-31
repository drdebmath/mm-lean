module

public import MobilityMatters.Survey.BfsAgents.Models.Dispersed

@[expose] public section

/-!
# bfs-agents / dispersed: the abstract synchronous run (subtask of hub task 398)

Definitions only (all proofs are `rfl`): the abstract run `absRun step w` of a rule `step` from the
dispersed start, the output `absOut`, the row's time bound `timeBound`, the admitted instances
`Admitted` (well formed for `parts_dispersed`, `k = n`) and the specification `AbsSpec step out C`.
`Bridge.lean` turns any rule meeting `AbsSpec` into the row
`obligation_Chand2025Trees_dispersed_0`; `Algorithm.lean` states that such a rule exists
([Chand2025Trees]).  Pattern: `Survey/Dispersion/TreeRootedLogN/Abstract.lean`.

| source | Lean name | status |
|---|---|---|
| synchronous abstract run, dispersed start | `absRun`, `absRun_zero`, `absRun_succ` | PROVED (definitional) |
| specification of the row on the abstract run | `AbsSpec` | definition |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A **rule** of the abstract run: from the degree of the node, its arrival ports (`arr q` is the
port at the other end of port `q`), the agent's own label, its own record and the multiset of the
labels and records of the co-located agents, the new record and the port to leave by (`none`: stay). -/
abbrev Step : Type := ℕ → (ℕ → ℕ) → ℕ → ℕ → Multiset (ℕ × ℕ) → ℕ × Option ℕ

/-- An **output map**: from the degree of the node, the agent's label and its record, the BFS
output of the agent. -/
abbrev Out : Type := ℕ → ℕ → ℕ → Option MobilityMatters.Assemble.GraphAgents.BFSOutput

/-- The labels and records of the agents co-located with agent `i` in the configuration `c`. -/
def absObs (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × ℕ) (i : Fin w.team) :
    Multiset (ℕ × ℕ) :=
  (Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)).val.map
    (fun j => (w.labels j, (c j).2))

/-- One synchronous round of agent `i`: it applies the rule at its node and leaves by the port it
chose when that port is a real port of the node (it stays otherwise). -/
def absNext (step : Step) (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × ℕ)
    (i : Fin w.team) : Fin w.n × ℕ :=
  let out := step (w.G.degree (c i).1)
    (fun q => if h : q < w.D then (w.G.rev (c i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (c i).2 (absObs w c i)
  (match out.2 with
    | some q => if h : q < w.D ∧ q < w.G.degree (c i).1 then w.G.nbr (c i).1 ⟨q, h.1⟩ else (c i).1
    | none => (c i).1,
    out.1)

/-- **The abstract run**: every agent starts on its own start node (the dispersed start) with the
record `0`, and all agents apply the rule synchronously in every round. -/
def absRun (step : Step) (w : GraphAgentInstance) : ℕ → Fin w.team → Fin w.n × ℕ
  | 0 => fun i => (w.start i, 0)
  | t + 1 => fun i => absNext step w (absRun step w t) i

/-- The BFS output of agent `i` in round `t` of the abstract run. -/
def absOut (step : Step) (out : Out) (w : GraphAgentInstance) (t : ℕ) (i : Fin w.team) :
    Option MobilityMatters.Assemble.GraphAgents.BFSOutput :=
  out (w.G.degree (absRun step w t i).1) (w.labels i) (absRun step w t i).2

/-- The time bound of the row, read on the instance (`Model.diameter`, `Model.degree`,
`Model.edges`, `Model.size` of `model_dispersed`). -/
noncomputable def timeBound (w : GraphAgentInstance) : ℕ :=
  min (graphDiameter w.H * w.D) (instanceEdges w * Nat.log2 (instanceSize w)) +
    instanceSize w * Nat.log2 (instanceSize w) + w.D * Nat.log2 (instanceSize w) ^ 2

/-- The instances of the row: well formed for the variant, with `k = n`. -/
def Admitted (w : GraphAgentInstance) : Prop :=
  Models.parts_dispersed.instanceOk Models.axes_dispersed w ∧ w.team = w.n

/-- **The specification of the abstract run**: on every admitted instance, from some round
`T ≤ C · timeBound + C` on, one BFS tree is known by ports (`BfsPortsAt`, the goal of the family),
and every record ever held has at most `C · log₂ n + C` bits. -/
def AbsSpec (step : Step) (out : Out) (C : ℕ) : Prop :=
  ∀ w : GraphAgentInstance, Admitted w →
    (∃ T, T ≤ C * timeBound w + C ∧ ∃ r : Fin w.n, ∃ parent : Fin w.n → Option (Fin w.n),
      Specs.IsBFSTree w.H r parent ∧
        ∀ t ≥ T, BfsPortsAt w (fun i => (absRun step w t i).1) (absOut step out w t) r parent) ∧
    ∀ t (i : Fin w.team), Nat.size (absRun step w t i).2 ≤ C * Nat.log2 w.n + C

/-- One round of the abstract run, unfolded. -/
theorem absRun_succ (step : Step) (w : GraphAgentInstance) (t : ℕ) (i : Fin w.team) :
    absRun step w (t + 1) i = absNext step w (absRun step w t) i := rfl

/-- Round `0` of the abstract run: the dispersed start with the record `0`. -/
theorem absRun_zero (step : Step) (w : GraphAgentInstance) (i : Fin w.team) :
    absRun step w 0 i = (w.start i, 0) := rfl

end MobilityMatters.Survey.BfsAgents.DispersedAbs
