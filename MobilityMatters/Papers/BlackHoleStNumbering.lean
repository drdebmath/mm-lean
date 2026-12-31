module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# st-numberings of a port-labelled graph (the interface)

An **st-numbering** of a graph from the node `h` lists the other nodes
`seq = [v₂, …, vₙ]` so that, with `v₁ = h`, every node of the list has a neighbour
**earlier** (`h` or a node before it) and a neighbour **later** (a node after it, or `h` for
the last one).  Lempel, Even and Cederbaum: every 2-connected graph has one, for every edge
`{h, vₙ}`.

It is the interface between two proofs:
* `BlackHoleStNumberingExists.lean`: every 2-connected graph has an st-numbering from any
  node;
* `BlackHoleMapTwoAgents.lean`: with an st-numbering (the map), two agents locate the black
  hole: one explores `v₂, v₃, …`, the other `vₙ, vₙ₋₁, …`, as the two sides of a ring.

`Adj G x y`: some port of `x` leads to `y` (`BlackHoleModel.Adj`).
-/

namespace MobilityMatters.Papers.BlackHoleStNumbering

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {V : Type*} {D : ℕ}

/-- An **st-numbering** of `G` from `h`: the other nodes, each once, each with an earlier
and a later neighbour (`h` counting as earlier than every node, and as later than the last
one). -/
structure StNumbering (G : PortGraph V D) (h : V) where
  /-- the nodes other than `h`, in order -/
  seq : List V
  /-- each node once -/
  nodup : seq.Nodup
  /-- exactly the nodes other than `h` -/
  mem : ∀ x, x ∈ seq ↔ x ≠ h
  /-- every node has an earlier neighbour: `h`, or a node before it -/
  earlier : ∀ j (hj : j < seq.length),
    Adj G h (seq[j]'hj) ∨ ∃ i, ∃ hi : i < j, Adj G (seq[i]'(hi.trans hj)) (seq[j]'hj)
  /-- every node has a later neighbour: a node after it, or `h` for the last node -/
  later : ∀ j (hj : j < seq.length),
    (j + 1 = seq.length ∧ Adj G h (seq[j]'hj)) ∨
      ∃ i, ∃ hi : i < seq.length, j < i ∧ Adj G (seq[i]'hi) (seq[j]'hj)

end MobilityMatters.Papers.BlackHoleStNumbering
