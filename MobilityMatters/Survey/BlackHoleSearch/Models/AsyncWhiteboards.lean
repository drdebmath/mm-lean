module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BlackHoleSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `async_whiteboards` of the family `black-hole-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole

/-- The **axes** of the variant "Asynchronous agents with whiteboards" of the
family `black-hole-search`, as the survey records them:
`appearance = initial`, `direction = undirected`, `dynamics = static`,
`faults = none`, `marking = whiteboards`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_async_whiteboards : BlackHoleAxes where
  appearance := .initial
  direction := .undirected
  dynamics := .static
  faults := .none
  knowledge := .none
  marking := .whiteboards
  timing := .async
  topology := .arbitrary

/-- The **model** of the variant "Asynchronous agents with whiteboards" of the
family `black-hole-search`: starting at a safe home base, some agent survives
and every survivor terminates with a walk from its node that avoids the black
hole and passes through every other node, in every fair asynchronous
execution, wherever the black hole is; the reading is `SolvedCover` of
`Papers/BlackHoleModel.lean`, selected by `coverGoal` of
`Assemble/BlackHole.lean` ([Dobrev2006Searching], §1.1, p. 2).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 170 (18 Nov 2026): the assumptions of
[Dobrev2006Searching] and their Lean reading.**

Graph: "Let G be a simple 2-connected graph" (§2.1, p. 4):
`topology := .arbitrary`, simple 2-connected port graphs with a home base (E7
of hub task 169), port labels `0..deg x - 1` (E1).

Agents: "Initially, all agents are at the same node h" (p. 4) and "we assume
the agents have distinct Ids" (p. 5): one team co-located at the home base,
distinct identifiers (`Papers/BlackHoleModel.lean:203,240`; E3). The agents'
"limited amount of storage" (p. 4) and the whiteboard size are in this text
only: states and whiteboards are unbounded naturals and memory is not measured
(`bits := 0`; E2).

Knowledge: "algorithms that know n and an upper bound Δ on the maximum degree
of G, and work on all 2-connected graphs of maximal degree at most Δ" (§3.1.1,
p. 6; p. 3: "Δ+1 agents that know Δ and n"): a `KnownAlgo` is told `n` and the
port bound `D` (`Assemble/BlackHole.lean:286-293`; E4), and the rows are
stated per degree class `d`, so the algorithm is chosen per class and also
knows the bound `d ≥ Δ`. No map and no sense of direction.

Synchrony and cost: asynchronous agents under every fair schedule; the cost is
the number of moves, moves into the black hole included, worst case over the
black hole and the schedules ("the total number of moves ... the cost", p. 5;
E6).

Goal: the covering walk (`SolvedCover`, `Papers/BlackHoleModel.lean:400`;
`coverGoal`, `Assemble/BlackHole.lean:412-415` ), the node reading of §1.1 (p.
2: "at least one agent survives and knows the location of the black hole"): a
covering walk names the black hole (`coversSafe_decodes`). It is weaker than
the per-edge goal of §2.1 (p. 5: "all surviving agents know, for each edge,
whether it leads to the Bh"). Reason: no protocol and no team meets the
per-edge goal (`Solved`) on the 5-node wheel and its two chord variants
(Theorem U, `Papers/BlackHoleNoLinkCertificate.lean:274`,
`no_protocol_knows_a_link` ). That Lean instance has Δ = n - 1 = 4, inside the
range n - 4 < Δ < n where the paper itself relaxes the goal (footnote 1, p.
5); the in-range instance (an 8-cycle plus the black hole: n = 9, Δ = 4 ≤ n -
4) is proved in Lean as `no_protocol_knows_a_link_in_range`
(`Papers/BlackHoleNoLinkCertificateInRange.lean:221`, class form
`no_link_certificate_in_range`, hub task #344; argued in
`proof/bhs-ignorance-repair.md` ). So the proved upper bounds are for the node
goal, and the proved lower bounds, being for the weaker goal, imply the
per-edge ones.

Not modelled: a graph that is not 2-connected or agents that do not know n
(Corollaries 2.3 and 2.4, p. 6, where the problem is impossible): outside the
variant's instances and knowledge. -/
noncomputable def model_async_whiteboards : Model :=
  assemble axes_async_whiteboards familyGoal

end MobilityMatters.Survey.BlackHoleSearch.Models
