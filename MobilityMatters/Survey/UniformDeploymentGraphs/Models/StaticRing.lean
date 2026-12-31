module

public import MobilityMatters.Assemble.UniformDeployment
public import MobilityMatters.Assemble.UniformDeploymentAsync
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Common

@[expose] public section

/-!
# The model of the variant `static_ring` of the family `uniform-deployment-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment

/-- The **axes** of the variant "Asynchronous unidirectional rings" of the
family `uniform-deployment-graphs`, as the survey records them:
`direction = directed`, `dynamics = static`, `faults = none`, `goal = exact`,
`initial = dispersed`, `topology = ring`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_static_ring : UDAxes where
  direction := .directed
  dynamics := .static
  faults := .none
  goal := .exact
  initial := .dispersed
  timing := .async
  topology := .ring

/-- The **model** of the variant "Asynchronous unidirectional rings" of the
family `uniform-deployment-graphs`: in every admissible run (fair schedule,
static unidirectional ring) the agents reach, and stop on, distinct nodes that
are evenly spread -- every two consecutive agents at distance floor(n/k) or
ceil(n/k) ([Shibata2018Uniform], §2.2, Definition 1, p. 11).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 325 (23 Nov 2026): the assumptions of [Shibata2018Uniform]
and their Lean reading.** Source: the authors' accepted manuscript, JPDC 2018
(page numbers of the manuscript).

(i) Source model (§2.1, pp. 7-8): a unidirectional ring ("agents staying at
v_i can move only to v_{i+1}", p. 8) of n nodes; k <= n anonymous agents, one
token each, released on a visited node and never removed; messages to the
agents staying at the same node; FIFO links; one atomic action (arrive or
start, receive, compute, broadcast, leave) at a time, with finite but
unbounded delays; at the start the agents stay on distinct nodes. Two Lean
engines read it, both unidirectional (the graph-agent engine and its finding
GA-bidirected do not apply): `model_static_ring` is the atomic ring engine
(`Assemble/UniformDeployment.lean`; a move against the direction is blocked)
and `model_static_ring_fifo` is the event engine
(`Assemble/UniformDeploymentAsync.lean`; departures toward p+1 only), the
source's own event model. The rows
`obligation_Shibata2018Uniform_static_ring_1` and `_1_moves` (Theorem 4, p.
22) need messages and are proved over `model_static_ring_fifo` only (SIBLING
MODEL, decision of 15 Nov 2026).

(ii) Knowledge: the source gives the agents k "(or n since k and n can be
easily obtained if one of them is given)" (p. 8, footnote 2 p. 13); both
engines give n and k. One tour counting tokens obtains the other value within
n moves per agent, O(n) time and O(log n) bits, so the bounds of the rows are
those of the source, and the survey's "k or n known" is read as knowing both.

(iii) Team and start: the source has k >= 2 (§2.2, p. 10) and every n;
`InstanceOk` requires 3 <= n, 1 <= k <= n and an injective start. k = 1 adds
the trivial instance where the agent halts at once; n <= 2 removes finitely
many instances, each uniform at the start. Neither changes an O, Omega or
Theta row.

(iv) Views: the atomic engine shows an agent the token, the exact number of
agents at its node (strong multiplicity) and a blocked flag, and has no
messages; the event engine shows the token, whether some other agent stays and
the inbox, as the source's tests and messages. In both engines the tokens lie
on the homes from the start; the source may release a token later, which in
the event engine is equivalent to releasing it at the first action.

(v) Time: the source measures ideal time (p. 13); the rows count rounds
(atomic: rounds of a fair schedule; event: rounds of services). A bound of T
rounds gives an ideal time of at most T + 1, and the witnesses of the lower
bounds are ideal-timed executions (the synchronous schedule; in the event
engine the alternating one). Moves are the total moves (atomic: node changes;
event: departures). Faults: none. Termination: every agent halted, and in the
event engine no agent in transit (Definition 1, p. 11). Memory: ceil(log2
states), plus ceil(log2 messages) for one stored message in the event engine.

(vi) Caveat on what the lower-bound rows say
(`obligation_lb_Shibata2018Uniform_static_ring_0`, `_1`, and the optimality
rows built on them): the algorithms of both engines are a sub-class of the
source's (tokens only on the homes; the atomic engine has no messages), so an
Omega proved over a model is stated over fewer algorithms than Theorems 1 and
2 (pp. 12-13). The arguments of those theorems are distance arguments that use
no capability of the algorithm. -/
noncomputable def model_static_ring : Model :=
  assemble axes_static_ring familyGoal

/-- The team belongs to the instance (the assembler reads it there). -/
theorem model_static_ring_teamAt (u : model_static_ring.Algo) (w : model_static_ring.World) :
    model_static_ring.teamAt u w = model_static_ring.team w := rfl

/-- The **event model** of the variant "Asynchronous unidirectional rings" of
the family `uniform-deployment-graphs`: FIFO links, one atomic action at a
time and messages to the agents staying at the same node, as
[Shibata2018Uniform] assumes (§2.1) for its algorithm with memory `O(log n)`
(§3.2). It is the event engine
`MobilityMatters.Assemble.UniformDeploymentAsync` (one atomic action at a
time, scheduled by a fair adversary; rounds of services as the ideal time;
departures as moves) with the variant's axes. The variant's own model,
`model_static_ring`, is the atomic engine. -/
noncomputable def model_static_ring_fifo : Model :=
  MobilityMatters.Assemble.UniformDeploymentAsync.assemble axes_static_ring familyGoal

/-- The team belongs to the instance (the assembler reads it there). -/
theorem model_static_ring_fifo_teamAt (u : model_static_ring_fifo.Algo) (w : model_static_ring_fifo.World) :
    model_static_ring_fifo.teamAt u w = model_static_ring_fifo.team w := rfl

end MobilityMatters.Survey.UniformDeploymentGraphs.Models
