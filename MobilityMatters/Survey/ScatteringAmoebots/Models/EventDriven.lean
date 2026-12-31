module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.EventDriven
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Any
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Free
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ScatteringAmoebots
public import MobilityMatters.Assemble.Matter.Silbot
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.ScatteringAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `event_driven` of the family `scattering-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "SILBOT with event-driven activation" of the
family `scattering-amoebots`, as the survey records them:
`activation = event-driven`, `memory = oblivious`, `scheduler = weak`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_event_driven : MatterAxes where
  activation := .eventDriven
  orientation := .none
  scheduler := .weak
  memory := .oblivious
  algorithm := .deterministic
  shape := .any
  connectivity := .free
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "SILBOT with
event-driven activation" of the family `scattering-amoebots`: one value file
per assumption of the amoebot assembler
(`scripts/matter_assumption_files.json`). The model below is the SILBOT
engine's (hub task 145), which reads
`Assemble.Matter.Silbot.eventDrivenReading` instead; the orientation, start
shape and connectivity of that reading are these files'
(`model_event_driven_readings_agree`) and its goal is this goal
(`model_event_driven_goal_bridge`). -/
def parts_event_driven : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Weak.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.EventDriven.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Any.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Free.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.ScatteringAmoebots.meaning

/-- The **model** of the variant "SILBOT with event-driven activation" of the
family `scattering-amoebots`: the particles scatter ([Navarra2025Scattering]),
scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Navarra2025Scattering] and their Lean reading** (hub
task 134, contract of 17 Nov 2026; SILBOT engine of hub task 145, routed 29
Nov 2026).

Reading `Silbot.eventDrivenReading`: as `Silbot.scatteringReading` (one hop,
no orientation, any contracted start, no connectivity condition,
`Specs.ScattersParticles` by `Silbot.scatter_bridge` ), with the scheduler
`Silbot.EDAtOnce` and time on its epochs (`Silbot.EDAtOnceEpoch`); coordinator
rulings of 29 and 30 Dec 2026, hub task 7790.

Activation (ED-Async, §4.1, PDF p. 6: "activated as soon as it is (or becomes)
neighboring to at least another particle"): the scheduler reads the state only
(`Silbot.Triggered`). A contracted particle looks only while it has a
neighbour; when a batch of moves starts, no inactive contracted particle has a
neighbour; an inactive contracted particle with a neighbour looks later or
loses its neighbours; an inactive expanded particle is activated; every
pending decision is executed. Consecutive Move events are read as simultaneous
moves (`Silbot.BatchStart`). The delays and the order of the moves are the
adversary's. Declared reading: neighbours are adjacent occupied (head) nodes;
an expansion makes no new neighbour, the contraction into a node does. The
stale view (D5) is `Silbot.stale_lifecycle`.

The "later" reading, which may serve an owed activation after the neighbour
has left, is `Silbot.eventDrivenLaterReading` (`Silbot.EventDriven`,
`Silbot.EDEpoch` ); no row is bound to it, and hub task 6100 proves that no
program scatters every start under it.

Time: epochs (`Silbot.EDAtOnceEpoch`): every inactive particle that has a
neighbour or is expanded completes a Look and a Move, or is at some time of
the epoch contracted, inactive and without a neighbour; every held decision is
executed. Only the time-finite component of the source's claim is carried: the
source gives no round bound and no lower bound for ED-Async (its optimality of
time is unknown), and the row's time slot is `Bound.finite`.

Rows: Navarra2025Scattering_event_driven_0 (Thm 6, Cor. 2) STATED ONLY over
this model, with the time `Bound.finite` (one program scatters every admitted
instance under every admitted ED run). The row is FALSE at this model
(`EventDrivenAlternating.ea_row_false`, hub task 7996): every program fails on
some contracted start of at most 18 particles; the starts used are not
connected. open_event_driven_scattering_amoebots_0 (round and move bounds) and
_1 (obstacles) are text only.

Engine (hub task 145, accepted 29 Nov 2026, Lean b113b1df3; routed by the
coordinator's 2b of 29 Nov 2026): `Assemble.Matter.Silbot.model` with the
reading `Silbot.eventDrivenReading` (`Assemble/Matter/Silbot.lean`). A SILBOT
particle occupies its head node and, when expanded, the edge toward its tail;
it is anonymous, oblivious and silent: the algorithm is one rule
`View → Action` (stay, or expand in a local direction), so `colours` is 1 and
`bits` 0.

Moves (DAngelo2020Silent pp. 207622-3, rules 1-2; Navarra2023Line PDF p. 3;
Navarra2025Scattering §2 PDF p. 2): a contracted particle expands along a free
edge toward a node that may be occupied; an expanded particle contracts into
its tail as soon as that node is free, whatever it decides, and cannot revoke
the expansion (`moveShape`, `expand_on_free_edge`, `contract_forced`,
`contract_blocked` ). Semi-occupied nodes (tails) count with the occupied ones
for connectivity and the goal (`support`, `support_eq_occupiedNodes` ).

Scheduler: non-atomic Look and Move events; the decision is fixed at the Look
and executed on the configuration current at the Move (stale views,
`State.step`, `stale_lifecycle` ); simultaneous conflicts are the order of the
Move events. Orientations are fixed per particle for the whole run
(`Run.orient`).

Measures: `time` is the least uniform bound, over the admitted runs, on the
greedy rounds of the reading's epoch until success; `moves` the least uniform
bound on `work`, the expansions plus contractions; `team` and `teamAt` are the
number of particles of the instance. Admitted instances: a positive team, the
reading's start shape, a valid start (one head per node, one particle per
edge) and the reading's input.

IN/OUT (exterior awareness), where a reading senses it, is read on the holes
of the occupied (head) nodes: a semi-occupied node counts as empty (declared
deviation of hub task 145; DAngelo2020Silent Def. 3, p. 207629). -/
-- Routed to the SILBOT engine (hub task 145, coordinator 2b of 29 Nov 2026;
-- `Assemble/Matter/Silbot.lean` ): the reading `eventDrivenReading`. It is not
-- the old engine's model (its programs are SILBOT programs), so it has no
-- equality in `Assemble/Matter/SplitCheckVariants.lean`.
noncomputable def model_event_driven : Model :=
  Assemble.Matter.Silbot.model (axesToAssumptions axes_event_driven familyGoal) Assemble.Matter.Silbot.eventDrivenReading

/-- **The SILBOT reading agrees with the variant's assumption files** (hub
task 145 2b): the orientation, the start shape and the connectivity condition
of `eventDrivenReading` are those of `parts_event_driven`. -/
theorem model_event_driven_readings_agree :
    (∀ {n : ℕ} (o : Fin n → MobilityMatters.Matter.LocalOrientation),
      Assemble.Matter.Silbot.eventDrivenReading.orient o ↔ parts_event_driven.orientation.holds o) ∧
    (∀ S, Assemble.Matter.Silbot.eventDrivenReading.shape S ↔ parts_event_driven.shape.holds S) ∧
    (∀ S T, Assemble.Matter.Silbot.eventDrivenReading.conn S T ↔ parts_event_driven.connectivity.holds T S) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **The goal of the routed model** (hub task 145 2b): on the shapes `c` of
an amoebot execution `e` (`Silbot.Traces`), the reading's `taskAt`, `task` and
`input` are those of the variant's goal `parts_event_driven.goal`
(`Silbot.scatter_bridge`). -/
theorem model_event_driven_goal_bridge {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : MobilityMatters.Common.Execution (MobilityMatters.Matter.amoebaSystem (Fin w.n))
      (p.toAlgorithm w.n))
    (c : ℕ → Fin w.n → Assemble.Matter.Silbot.Shape) (h : Assemble.Matter.Silbot.Traces e c) :
    (∀ T, parts_event_driven.goal.taskAt p w e T ↔ Assemble.Matter.Silbot.eventDrivenReading.taskAt w c T) ∧
    (parts_event_driven.goal.task p w e ↔ Assemble.Matter.Silbot.eventDrivenReading.task w c) ∧
    (parts_event_driven.goal.input w ↔ Assemble.Matter.Silbot.eventDrivenReading.input w) :=
  Assemble.Matter.Silbot.scatter_bridge p w e c h

/-- The team belongs to the instance. -/
theorem model_event_driven_teamAt (u : model_event_driven.Algo) (w : model_event_driven.World) :
    model_event_driven.teamAt u w = model_event_driven.team w := by
  rfl

end MobilityMatters.Survey.ScatteringAmoebots.Models
