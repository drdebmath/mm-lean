module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# Per-node colours of a node-memory model (task #58, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #58, decision Q1 and change C1, 15 Nov 2026; corrected by
FOLLOW-UP #58 (a), 16 Nov 2026).  The abstract `Model` knows the maximum degree of an instance
(`Model.degree`) and the palette of an algorithm (`Model.colours`, `Model.coloursAt`), but not the
nodes of the instance, their degrees, or the number of node states an algorithm has **at a node of
a given degree**.  The colour bounds of the variant `exploration-recolourable/rotor_router` are
per node: [Menc2017Rotor] p.2, "Memory size on each node can depend on the node degree", and
Observation 1.1 (p.2): "If an oblivious agent explores all graphs in the model with unknown
inport, then `M_w ≥ log₂ d` holds for any node with degree `d`", i.e. `2^{M_w} ≥ d`
(`S_w = {0, …, 2^{M_w} - 1}` the node states, p.2).

`ModelWithNodeColours` **extends** `Model` with these quantities, as `ModelWithDelta0` and
`Model.WithNat` do: no field of `Model` changes, `M.toModel` is the model the existing statements
are about, and every existing model and statement stays as it is.  A generated row that needs the
quantities takes `(M : ModelWithNodeColours)` in place of `(M : Model)`.  The quantities are part
of the model, not a separate argument: `states alg d` is the size of the program's own state space
at a node of degree `d` ([Menc2017Rotor] p.2: `|S_w| = 2^{M_w}`).  A model that sets it otherwise
(for example to `d` regardless of the program) is not a model of the family.

The quantity is the algorithm's **state budget at a node of degree `d`**, not the colours used at
a node in one run (change C1: in a given graph the agent need not leave a node by every port, so a
per-run bound would overclaim).

| field | meaning | status |
|---|---|---|
| `ModelWithNodeColours` | a model with nodes, node degrees and per-degree node-state budgets | DEFINED |
| `Node w` | the nodes of the instance `w` | DEFINED |
| `deg w v` | the degree of the node `v` of `w` | DEFINED |
| `states alg d` | the size of `alg`'s own node-state space (colours) at a node of degree `d` | DEFINED |
| `deg_le` | no node's degree exceeds the instance's maximum degree `M.degree w` | LAW |
| `degree_attained` | a nonempty instance has a node of degree `M.degree w` | LAW |

The two laws anchor `deg` to the model's own `degree`.  They do **not** anchor `states`: no field
of `Model` describes the program's node states, so `states` is fixed only by the definition above
(the program's own state space), and its faithfulness is an obligation on each model of the
family, not something the structure enforces.
-/

namespace MobilityMatters.Formalization

/-- **A model with per-node colours** (task #58, APPROVAL Q1, C1; FOLLOW-UP (a)): a model of the
framework together with the nodes of each instance, their degrees, and, for each program, the size
of its own node-state space at a node of degree `d`. -/
structure ModelWithNodeColours extends Model where
  /-- the nodes of the instance -/
  Node : World → Type
  /-- the degree of a node of the instance -/
  deg : (w : World) → Node w → ℕ
  /-- the size of the program's own node-state space (its colours) at a node of degree `d`
  ([Menc2017Rotor] p.2: `|S_w| = 2^{M_w}`, and the memory may depend on the degree) -/
  states : Algo → ℕ → ℕ
  /-- no node's degree exceeds the maximum degree of the instance -/
  deg_le : ∀ w v, deg w v ≤ degree w
  /-- a nonempty instance has a node of the maximum degree -/
  degree_attained : ∀ w, 0 < size w → ∃ v, deg w v = degree w

end MobilityMatters.Formalization
