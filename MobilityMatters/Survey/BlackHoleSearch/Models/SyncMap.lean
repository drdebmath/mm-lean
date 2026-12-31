module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BlackHoleSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `sync_map` of the family `black-hole-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole

/-- The **axes** of the variant "Synchronous agents with a map" of the family
`black-hole-search`, as the survey records them: `appearance = initial`,
`direction = undirected`, `dynamics = static`, `faults = none`,
`knowledge = map`, `timing = sync`. The axes the variant does not record are
the defaults of the family. The **fault budget** of the variant is `f = 0`:
the number of agents that may misbehave is a parameter of the variant and not
of the instance. -/
def axes_sync_map : BlackHoleAxes where
  appearance := .initial
  direction := .undirected
  dynamics := .static
  faults := .none
  knowledge := .map
  marking := .none
  timing := .sync
  topology := .arbitrary

/-- The **model** of the variant "Synchronous agents with a map" of the family
`black-hole-search`: starting at a safe home base, some agent survives and
every survivor terminates reporting a port path to the black hole, wherever
the black hole is (it is never the home base), in the synchronous run, the
cost being the number of rounds; the reading is `SSolves` of
`Papers/BlackHoleSyncModel.lean` ([Czyzowicz2006Complexity], p. 231;
[Klasing2007Hardness], p. 203).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 173 (18 Nov 2026): the assumptions of
[Czyzowicz2006Complexity] and [Klasing2007Hardness] and their Lean reading.**

Graph: [Czyzowicz2006Complexity] takes any graph with a start node `s` and a
safe set `S` containing it (p. 230), trees included; [Klasing2007Hardness] a
"connected undirected graph ... without multiple edges or self-loops" with
`Ŝ = {s}` (p. 203). Lean: `topology := .arbitrary`, a **simple 2-connected**
`GraphInst` (`Assemble/BlackHole.lean:174-189`; E7 of hub task 169), whose
only safe node is the home base (`SolvesAt`, `b ≠ h`, `:439-447` ): Klasing's
`Ŝ = {s}`, not Czyzowicz's general safe set `S`.

Black hole: the papers allow **at most one** black hole, "or its absence,
whichever is worse" (Czyzowicz p. 231; Klasing p. 203, `|B| ≤ 1` ), and the
worst case is often the black-hole-free graph. DEVIATION: Lean always has one
black hole, `b ≠ h` (`Assemble/BlackHole.lean:439-447, 465-473`); the
black-hole-free instance, the papers' worst case, is excluded.

Agents: two agents starting together at `s`, with the complete map,
communicating "only when they are in the same node (and not, e.g., by leaving
messages at nodes)" (Klasing p. 203; Czyzowicz p. 232). Lean: a `MapAlgo`
(`Assemble/BlackHole.lean:296-303`; the protocol may depend on the whole
instance), with distinct identifiers (`Papers/BlackHoleModel.lean:203,240`; E3
of hub task 169) and memory that is not counted (`bits := 0`,
`Assemble/BlackHole.lean:539`; E2 of hub task 169); the co-located agents see
each other's states (`SView.mates`, `Papers/BlackHoleSyncModel.lean:60`;
terminated mates are not shown, E8 of hub task 172), and there are no messages
at nodes (`marking := .none`, `unmark`, `Assemble/BlackHole.lean:336-345` ).
FAITHFUL.

Synchrony and time: "each move takes one time unit" (Czyzowicz p. 230): one
synchronous round per move (`Papers/BlackHoleSyncModel.lean:114-148`). The
papers' time is "the number of time units until the completion of the scheme,
assuming the worst-case location of the black hole" (Czyzowicz p. 231), and
the surviving agents "must return to s" (p. 231; Klasing p. 205). DEVIATION:
the Lean cost is the number of rounds until every survivor has terminated with
a port path to the black hole, worst over `b ≠ h` (`CostBoundWith .sync`,
`Assemble/BlackHole.lean:471-473` ), with no return to `s`; so the Lean time
is at most the papers'.

Goal: "at least one surviving agent ... either knows the location of the black
hole or knows that there is no black hole in the graph" (Czyzowicz p. 231).
Lean: `SSolves` / `SSolved` (`Papers/BlackHoleSyncModel.lean:157-163`): some
agent alive, every alive agent terminated with a port path to the black hole.
NOT MODELLED: the computation of the schedule. The papers' approximation
results are **polynomial-time** algorithms (Czyzowicz Theorem 5.1, p. 241;
Klasing Theorem 2, p. 218, and p. 220); the model does not count computation,
and the instance-wise optimal protocol is a ratio-1 algorithm
(`GeneratedSyncOptimal.optimal_spec`), so an approximation ratio stated over
this model would certify nothing: those rows are recorded NOT STATED. -/
noncomputable def model_sync_map : Model :=
  assemble axes_sync_map familyGoal

end MobilityMatters.Survey.BlackHoleSearch.Models
