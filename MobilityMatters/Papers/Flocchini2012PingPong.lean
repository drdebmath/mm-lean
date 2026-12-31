module

public import Mathlib.Tactic

@[expose] public section

/-!
# Ping pong in dangerous graphs: optimal black-hole search with pebbles

Paola Flocchini, David Ilcinkas, and Nicola Santoro, *Ping Pong in Dangerous Graphs:
Optimal Black Hole Search with Pebbles*, Algorithmica 62(3–4) (2012), pp. 1006–1033.

This file formalises the safety argument following the two ring metarules in §3.1: on an
unknown edge an agent must have placed its own pebble at the source, and it must not cross an
unknown edge from a source marked by another agent's pebble. Thus, once an agent enters the
black hole from an edge and is destroyed, the pebble it left at the source prevents the other
agent from entering from that same edge while it remains unknown. This captures the local
proof step, not the full asynchronous algorithm or its correctness and complexity proofs.

## Model

The paper assumes a known biconnected graph, two identical asynchronous agents starting at a
homebase, and one identical pebble per agent. Pebbles may be placed only at nodes, with at
most one at each node; links are not FIFO. A black hole destroys each entering agent without
leaving a trace. The BHS goal is that at least one agent survives and every survivor learns
the black-hole location. The declarations below isolate the pebble condition at the source
of an unknown edge; they do not encode the scheduler or the full graph execution.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| ring metarules 1–2, §3.1, p. 6: the agents do not enter the black hole from the same edge | `MayCrossUnknown`, `owner_may_probe`, `foreign_marker_blocks_probe` | PROVED (local metarule consequence, while the marker remains) |
| Lemma 1, Theorems 1–2 (ring algorithm correctness and move bound), pp. 10–14 | — | STATED ONLY |
| Theorems 3–4 (general graph algorithm correctness and move bound), pp. 17–20 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Papers.Flocchini2012PingPong

/-- The two agents in the paper. -/
abbrev Agent := Fin 2

/-- The condition for traversing an unknown edge under metarules 1 and 2: the pebble at
the source was placed there by the acting agent. -/
def MayCrossUnknown (agent : Agent) (pebbleOwner : Option Agent) : Prop :=
  pebbleOwner = some agent

/-- Once an agent is destroyed in the black hole, its pebble remains at the source of the
unknown edge. Since the other agent did not drop that pebble, metarule 2 prevents it from
traversing the same edge into the black hole. -/
theorem owner_may_probe (agent : Agent) :
    MayCrossUnknown agent (some agent) := by
  rfl

/-- A different agent cannot use the unknown edge while the first agent's marker remains at
its source. This is the local safety step of the paper's metarule argument. -/
theorem foreign_marker_blocks_probe (first second : Agent) (hne : first ≠ second) :
    ¬ MayCrossUnknown second (some first) := by
  simp [MayCrossUnknown, hne]

end MobilityMatters.Papers.Flocchini2012PingPong
