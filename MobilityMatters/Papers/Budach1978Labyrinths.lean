module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Automata and labyrinths (Budach, 1978)

Lothar Budach, *Automata and labyrinths*, Mathematische Nachrichten 86:195–282, 1978.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
* `Maze.symm : dirOf v w = some d → dirOf w v = some d` gives an edge the **same** direction at
  both ends; north should become south.
* The agent cannot sense which directions exist at its node, and `Agent.run` freezes forever
  when it chooses a missing direction.
* There is no finiteness or connectivity of the maze, and the maze need not be a subgraph of
  the grid.
So the Lean model is not the model of mazes (WRONG MODEL), and the theorem has no Lean
statement.

**The original was not read.**  There is no copy of the paper in
`MobilityMatters/papers`, and the note of the library's
`data/references.json` for this reference says: "Original not read; the statement used here
is as cited by [Disser2019Pebbles]".  This file therefore records the **model** as it is
described in the survey and in [Disser2019Pebbles], and states the result the survey
attributes to the paper; the theorem itself is **not** proved here, and the correspondence
table says so.

## The model

The model is the one of the survey (the family `exploration`, the variant `stop`) and the one
[Disser2019Pebbles] (Section 1, and its footnote 9) describes:

* **Mazes.**  A maze is a finite anonymous subgraph of the two-dimensional grid whose
  edges are labelled with their cardinal direction (north, east, south, west).  The nodes
  carry no labels; the agent only sees the direction of the edge by which it enters a node
  (the "compass" of the maze is local to the edge, not to the node).
* **The agent.**  An agent with finite memory is a deterministic state machine with a
  finite set of states: on entering a node along an edge of direction `d`, the agent reads
  `d` and moves to a new state and along an incident edge.
* **The goal.**  The agent explores the maze when it has visited every node of it.

The lower bound the survey records for this reference is that **no finite automaton
explores all the mazes**; it is the first of the two "earlier" results quoted by
[Fraigniaud2005Automaton] (the second one being [Rollik1980Planar]).

## The statement

The statement is recorded in prose only (there is no Lean statement).  It is **not** proved:
the proof of Budach is not available in this library.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| the model of a maze and of an agent with finite memory | `Maze`, `Agent`, `Agent.run`, `Agent.Explores` | DEFINED, WRONG MODEL (see the audit note above) |
| the theorem: no finite automaton explores all the mazes | — | NOT STATED (no Lean object; the original was not read; the statement is as cited by [Disser2019Pebbles] and by the survey, and the proof is not available in this library) |

## Gaps and errors found in the paper

* None: the paper was not read.  The only remark that can be made is about the citation:
  the result is quoted as "no agent with finite memory can explore any finite maze" by
  [Disser2019Pebbles] (p. 1, the paragraph on the history of maze exploration), which is
  slightly stronger in its wording than "no finite automaton explores all the mazes"; the
  two readings differ on whether the claim is about a single maze or about the family of
  all mazes.

-/

namespace MobilityMatters.Papers.Budach1978Labyrinths

universe u

variable {V : Type} {S : Type}

set_option autoImplicit false

/-! ## The model -/

/-- The four cardinal directions, the labels the edges of a maze carry. -/
inductive Dir
  | north | east | south | west
  deriving DecidableEq, Repr

/-- A **maze**: a finite anonymous subgraph of the grid, whose edges are labelled by their
cardinal direction.  The nodes carry no label; the agent sees only the direction of the
edge by which it enters a node. -/
structure Maze where
  /-- the nodes of the maze -/
  V : Type
  /-- the neighbour of `v` in the direction `d`, if any -/
  neighbor : V → Dir → Option V
  /-- the direction of the edge between `v` and `w`, if any -/
  dirOf : V → V → Option Dir
  /-- the two descriptions agree -/
  consistent : ∀ v w d, neighbor v d = some w → dirOf v w = some d
  /-- the edge relation is symmetric.  **Audit (22 Oct 2026):** wrong — the reverse edge
      should carry the opposite direction (north ↔ south, east ↔ west). -/
  symm : ∀ v w (d : Dir), dirOf v w = some d → dirOf w v = some d

/-- An **agent with finite memory** exploring a maze: a deterministic state machine whose
input, at every step, is the cardinal direction of the edge by which the agent entered the
node it occupies. -/
structure Agent (S : Type) where
  /-- the initial state -/
  init : S
  /-- the direction by which the agent leaves the node, as a function of its state and of the
      direction of the edge by which it entered -/
  step : S → Dir → Dir
  /-- the new state, as a function of the state and of the direction of the edge by which
      the agent entered -/
  next : S → Dir → S
  /-- the states are finite -/
  finite : Fintype S

/-- The run of the agent on the maze, started at the node `v₀`: the node it occupies, the
direction of the edge by which it entered it, and its state. -/
def Agent.run (A : Agent S) (M : Maze) (v₀ : M.V) : ℕ → M.V × Dir × S
  | 0 => (v₀, Dir.north, A.init)
  | t + 1 =>
    let (v, d, s) := A.run M v₀ t
    match M.neighbor v (A.step s d) with
    | some w => (w, (M.dirOf v w).getD Dir.north, A.next s d)
    | none => (v, d, s)

/-- The agent **explores** the maze when it has visited every node of it. -/
def Agent.Explores (A : Agent S) (M : Maze) (v₀ : M.V) : Prop :=
  ∀ v : M.V, ∃ t : ℕ, (A.run M v₀ t).1 = v

end MobilityMatters.Papers.Budach1978Labyrinths
